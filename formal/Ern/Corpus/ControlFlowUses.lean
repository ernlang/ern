import Ern.Corpus.ControlFlowItems
import Ern.ControlFlow.Substitution

/-!
# Control flow corpus: the verification of a function of leaves (test module)

What the witnesses with the contracts `wΘ []` share:

* `Within`: the relation on the prefixes: an operation acts on no old leaf outside a set;
* `uses`, `u_op`, `u_call`: the domain of a use of a contract, the conditions on an operation, and those on a nested call, which is judged against its contract;
* `enters`, `delivers`, `leaves`: the state after the O6, after the delivery and after the O7;
* `implemented`: the obligations of a function from the derivation of its code and these facts;
* `tops`, `t_op`, `t_call`: the same for the entry of a program.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Items

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet Facts

/-! ## Prefixes -/

/-- Each operation of the history acts on no leaf below `n` outside `T`. -/
def Within (n : Nat) (T : Nat → Prop) (h : Past Θc Empty) : Prop := ∀ r ∈ h, ∀ d o, r.demand = some (d, o) → ∀ l < n, ActsOn r.pre.S d l → T l

theorem Within.nil {n : Nat} {T : Nat → Prop} : Within n T [] := fun _ h => nomatch h

/-- The operations of a nested call only, seen from an older state. -/
theorem Within.weaken {n n' : Nat} {T T' : Nat → Prop} {h : Past Θc Empty} (hh : Within n' T' h) (hn : n ≤ n') (hT : ∀ l < n, T' l → T l) : Within n T h :=
  fun r hr d o e l hl ha => hT l hl (hh r hr d o e l (Nat.lt_of_lt_of_le hl hn) ha)

theorem Within.snoc {n : Nat} {T : Nat → Prop} {h : Past Θc Empty} (hh : Within n T h) {c : Nat} {d : Demand Θc} {o : Obs} {st st' : Shared} (hd : ∀ l < n, ActsOn st.S d l → T l) :
    Within n T (h ++ [Rec.of c d o st st']) := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact hh r hr
  · rw [List.mem_singleton.1 hr]; intro d' o' e; cases e; exact hd

/-- The operations of a nested call, seen from an older state. -/
theorem Within.join {n n' : Nat} {T T' : Nat → Prop} {h h' : Past Θc Empty} (hh : Within n T h) (hh' : Within n' T' h') (hn : n ≤ n') (hT : ∀ l < n, T' l → T l) :
    Within n T (h ++ h') := by
  intro r hr d o e l hl ha
  rcases List.mem_append.1 hr with hr | hr
  · exact hh r hr d o e l hl ha
  · exact hT l hl (hh' r hr d o e l (Nat.lt_of_lt_of_le hl hn) ha)

/-! ## The domain of a use -/

/-- The facts on the points of a use `e` of a contract, with the table `pacts`. -/
abbrev uses (pacts : Nat → Option (Pact Θc Empty)) (e : Engaged Θc Empty) : Dom Θc Empty :=
  domOf pacts (fun L => ∃ h, L = [.entered h] ∧ e.During h) (fun L => ∀ h, .entered h ∈ L → e.During h) (fun L i => ∀ h, .entered h ∈ L → e.Halts h i)
    fun k Rs c pt => ∀ d ∈ e.args.dest, Disciplined d.1 (pt.st.S.view c) pt.env k Rs

section
variable {pacts : Nat → Option (Pact Θc Empty)} {e : Engaged Θc Empty} {m : Mach} {c : Nat} {A B : Point → Prop} {T : Nat → Prop}

theorem u_op {h : Head Θc Empty} {x : Option Nat} {Rs : Routes} (hd : ∀ h, e.During h ↔ Within e.st.S.P.length T h)
    (H : ∀ pt, A pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal c d pt.st ∧ (∀ l < e.st.S.P.length, ActsOn pt.st.S d l → T l) ∧
      (∀ t ∈ e.args.dest, Disciplined t.1 (pt.st.S.view c) pt.env (.head h) Rs) ∧
      ∀ o w st', Adm m d pt.st o → Succ c d pt.st o w st' → w.1 = .normal ∧ B ⟨bind pt.env x w.2, pt.pay, st'⟩) :
    Derives (uses pacts e) (Ext.empty Θc) m c A (.run (op1 h x)) (one B) [] := by
  refine .core (O := []) (O' := []) (post := fun e => match e with | .normal => some B | .casFailure => none) (kept A) (fun _ => ⟨?_, ?_, Rs, fun L pt hp => ?_⟩)
    (fun B' hB => by cases hB; exact ⟨kept B, rfl⟩) fun B' hB => by cases hB
  · rintro L pt ⟨⟨hs, rfl, hh⟩, hA⟩
    obtain ⟨d, h₁, h₂, h₃, -, h₅⟩ := H pt hA
    refine ⟨d, h₁, h₂, fun o w st' ho hsu => ?_⟩
    obtain ⟨hw, hB⟩ := h₅ o w st' ho hsu
    exact ⟨B, by rw [hw], ⟨hs ++ [Rec.of c d o pt.st st'], rfl, (hd _).2 (((hd _).1 hh).snoc h₃)⟩, hB⟩
  · rintro env st - r hr o w st' - -
    cases r with
    | transfer a src a' dst => exact fun l _ => ordinary l
    | install x a p => exact ordinary p
    | launch => exact fun _ _ l _ => ordinary l
    | _ => trivial
  · obtain ⟨d, -, -, -, h₄, -⟩ := H pt hp.2
    exact h₄

/-- The call names a function whose contract is `K`. -/
def HasPact (pacts : Nat → Option (Pact Θc Empty)) : Callee → Pact Θc Empty → Prop
  | .code f, K => pacts f = some K
  | .held _ _, _ => False

theorem named_presented {D : Dom Θc Empty} {fn : Callee} {K : Pact Θc Empty} (h : HasPact D.pacts fn K) : Presented D fn K := by
  cases fn with
  | code => exact h
  | held => exact h.elim

theorem named_target {pacts : Nat → Option (Pact Θc Empty)} {fn : Callee} {K : Pact Θc Empty} (h : HasPact pacts fn K) {env : Env} : ∃ f, fn.target env = some f ∧ pacts f = some K ∧ True := by
  cases fn with
  | code f => exact ⟨f, rfl, h, trivial⟩
  | held => exact h.elim

/-- A nested call, against its contract (B4.3): what the caller owes before the O6, the prefixes and the outcome that it relies on, and the discipline of its own result authority. -/
theorem u_call {cl : Call} {K : Pact Θc Empty} (hK : HasPact pacts cl.fn K) (hd : ∀ h, e.During h ↔ Within e.st.S.P.length T h)
    (H : ∀ pt, A pt → ∃ t lam, cl.bound pt.env = some t ∧ Admits (Θ := Θc) K.sig c t pt.st ∧ K.pre lam c t pt.st ∧ (∀ h, K.during lam c t pt.st h → Within e.st.S.P.length T h) ∧
      (∀ h, ¬ K.halts lam c t pt.st h .trap) ∧ (∀ i h st', K.sig.Gives t st' i → K.post lam c t pt.st i h st' → K.Settles {} lam c t pt.st i h st' → Paced (fun s s' => s' = s) pt.st h st' → Within e.st.S.P.length T h ∧ B ⟨pt.env, pt.pay, st'⟩) ∧
      ∀ d ∈ e.args.dest, d.1 ∉ t.ceded K.sig) :
    Derives (uses pacts e) (Ext.empty Θc) m c A (.run (.call cl)) (one B) [] := by
  refine .call (K := K) (B := B) (kept _) (kept _) (named_presented hK) rfl fun _ => ⟨?_, fun s => ⟨[], fun L pt hp => ?_⟩⟩
  · rintro L pt ⟨⟨hs, rfl, hh⟩, hA⟩
    obtain ⟨t, lam, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := H pt hA
    have join : ∀ {h}, Within e.st.S.P.length T h → e.During (hs ++ h) := fun hw => (hd _).2 (((hd _).1 hh).join hw (Nat.le_refl _) fun _ _ h => h)
    refine ⟨t, h₁, named_target hK, h₂, lam, h₃, fun h _ _ hh' h' hm => ?_, fun h hi => absurd hi (h₅ h), fun i h st' hg hp hc hpc => ?_⟩
    · cases List.mem_singleton.1 hm; exact join (h₄ h hh')
    · obtain ⟨g₁, g₂⟩ := h₆ i h st' hg hp hc hpc; exact ⟨⟨_, rfl, join g₁⟩, g₂⟩
  · intro d hd'
    obtain ⟨t, lam, h₁, h₂, -, -, -, -, h₇⟩ := H pt hp.2
    refine ⟨[], rfl, fun dm hdm => ⟨nofun, nofun, ?_⟩⟩
    replace hdm : (cl.bound pt.env).bind (fun t => if t.Fits K.sig then some (.core (.enter (t.ceded K.sig) s)) else none) = some (.core dm : Req Θc Empty) := hdm
    rw [h₁, Option.bind_some, ite_eq_left h₂.fits] at hdm
    cases hdm
    exact fun h => h.elim (h₇ d hd') id

/-- The disciplined use of an item (B4.6.2). -/
theorem Item.uses {st : Shared} {f r : Nat} {i : It} (h : Item st f i) (hL : i.L = []) (hs : Calm st) (ht : (st.S.view c).top = f) {k : Ask Θc Empty} {env : Env} {m' : Mode} (hm : m'.le i.m)
    (hn : k.needs env = some [.access i.a [i.p] m']) (hr : i.a ≠ r) (hcite : ∀ d, k.request env = some (.core d) → ¬ d.Cites r) : Disciplined r (st.S.view c) env k [[]] :=
  disciplined_one hs.kernel h.cell (h.grip hL) ht hm hn hr hcite

/-- The disciplined O4 between two items. -/
theorem Item.usesBoth {st : Shared} {f r : Nat} {i j : It} (h : Item st f i) (h' : Item st f j) (hL : i.L = []) (hL' : j.L = []) (hm : i.m = .modify) (hm' : j.m = .modify) (hs : Calm st)
    (ht : (st.S.view c).top = f) {k : Ask Θc Empty} {env : Env} (hn : k.needs env = some [.access i.a [i.p] .modify, .access j.a [j.p] .modify]) (hr : i.a ≠ r ∧ j.a ≠ r)
    (hcite : ∀ d, k.request env = some (.core d) → ¬ d.Cites r) : Disciplined r (st.S.view c) env k [[], []] := by
  have one : ∀ {i : It}, Item st f i → i.L = [] → i.m = .modify → i.a ≠ r → Use.Agrees (st.S.view c) ⟨.access i.a [i.p] .modify, []⟩ ∧ r ∉ i.a :: [] := fun {i} h hL hm hr => by
    have hg : Grip st.S f i.a .modify i.p := hm ▸ h.grip hL
    obtain ⟨y, hy, ya, ym, yh, -⟩ := hg.get
    refine ⟨⟨.base hy ya (by rw [ym]; decide) (by rw [yh, ht]), fun q hq l hl => ?_⟩, fun hm' => hr (List.mem_singleton.1 hm').symm⟩
    rw [List.mem_singleton.1 hq] at hl
    rw [h.cell.mem.1 hl, show effective (st.S.view c) i.a i.p = _ from hg.eff hs.kernel]; decide
  obtain ⟨a₁, b₁⟩ := one h hL hm hr.1
  obtain ⟨a₂, b₂⟩ := one h' hL' hm' hr.2
  refine ⟨[⟨.access i.a [i.p] .modify, []⟩, ⟨.access j.a [j.p] .modify, []⟩], by unfold Ask.uses; rw [hn]; rfl, fun d hd => ⟨fun u hu => ?_, fun u hu => ?_, hcite d hd⟩⟩ <;>
    (rcases List.mem_cons.1 hu with rfl | hu
     · first | exact a₁ | exact b₁
     · rw [List.mem_singleton.1 hu]; first | exact a₂ | exact b₂)

end

/-! ## The entry and the exit of an activation -/

section
variable {st₀ st st' : Shared} {c : Nat} {ps : List Nat} {T : Nat → Prop} {o : Obs} {w : Edge × Option LVal}

/-- The state after the O6 of a function whose frame has `n` leaves (S1 §72; B4.5.1): its own places are blank, and it has the items that its caller has yielded. -/
theorem enters {F : Func Θc Empty} (hF : F.Formed) {n : Nat} (hfr : F.frame = List.replicate n (none, 0)) (hlen : F.parts.length = n) (hpl : ∀ k < n, F.place k = k) (h₀ : Calm st₀)
    (hs : Succ c (.enter ps F.frame : Demand Θc) st₀ o w st) : Since Θc st₀ c ps T st ∧
      (∀ k < n, Item st st₀.S.nF ⟨st₀.S.A.length + k, st₀.S.P.length + k, .modify, [], none⟩ ∧ Lodged st.S st₀.S.nF (st₀.S.A.length + k) (st₀.S.P.length + k)) ∧
      ∀ (g : Nat) (i : It), Item st₀ g i → i.L = [] → i.a ∈ ps → Item st st₀.S.nF i := by
  have hsi := since_enter (wΘ_dd _) h₀ hs
  have hpre : EnterPreC st₀.S c ps (F.frame.at st₀.S.P.length) := (kout_ok hs.1 hs.2.2.1).1
  have hS : st.S = enterEffC st₀.S c ps (F.frame.at st₀.S.P.length) := by rw [(succ_effect hs).2.2.2]; rfl
  have hat : F.frame.at st₀.S.P.length = List.replicate n (none, 0) := by rw [hfr]; simp [UnitShape.at]
  have placed := fun k (hk : k < n) => frame_placed (F := F) hF h₀.kernel hpre (k := k) (by rw [hlen]; exact hk)
  rw [← hS] at placed
  refine ⟨⟨hsi.calm, hsi.stack, hsi.others, hsi.next, hsi.grown, hsi.places, hsi.fresh, hsi.dead, hsi.auths, hsi.old, hsi.ceded, hsi.news, fun l h₁ h₂ h₃ _ => hsi.cells l h₁ h₂ h₃ id⟩,
    fun k hk => ?_, fun g i hi hL hm => ?_⟩
  · obtain ⟨h₁, h₂⟩ := placed k hk
    rw [hpl k hk] at h₁ h₂
    have hc : Cell st.S (st₀.S.P.length + k) := cell_enter (st := st) h₀.kernel (ls := F.frame.at st₀.S.P.length) (by
      intro e he; rw [hat] at he; rw [(List.mem_replicate.1 he).2]) hS (i := k) (by rw [hat]; simpa using hk)
    refine ⟨⟨(local_grip h₁ hc).lent, hc, ?_⟩, h₁.lodged⟩
    show st.S.I _ ≠ .init
    rw [(h₂ _ (hc.mem.2 rfl)).2]; nofun
  · have hl := (grip_enter hpre hS (hi.grip hL) hm).lent
    have hu := Lent.usable hi.lent h₀.kernel hi.cell
    obtain ⟨g₁, g₂⟩ := hsi.cells i.p hi.cell.lt hi.cell.leaf hu id
    refine ⟨by rw [hL]; exact hl, hi.cell.grown hsi.grown, ?_⟩
    have := hi.leaf
    cases hiu : i.u with
    | none => rw [hiu] at this; exact fun e => this (g₁ ▸ e)
    | some v => rw [hiu] at this; exact ⟨g₁.trans this.1, (g₂ (ordinary _)).trans this.2⟩

/-- The O7 of an activation is legal, and its public effect keeps what the old leaves contain (S1 §73; B4.6.1, steps 4 and 5). -/
theorem leaves (h₀ : Calm st₀) (h : Since Θc st₀ c ps T st) (hi : Idle st₀.S ps) (hc : st₀.S.stk c ≠ []) : Legal c (.exit : Demand Θc) st ∧
    ∀ o w st', Succ c (.exit : Demand Θc) st o w st' → Settled Θc st₀ c ps T st' ∧ ∀ (l : Nat) (u : Option Nat), Cell st₀.S l → st₀.S.flat.Usable l → Leaf st l u → Leaf st' l u := by
  refine ⟨since_exit_legal h₀ h hi hc (fun _ h => h.elim) fun q => trivial, fun o w st' hs => ?_⟩
  have hset := settled_exit (wΘ_dd _) h₀ h hi hs
  exact ⟨hset, fun l u hcl hu hl => hl.keep h.calm.kernel hs (hcl.grown h.grown) (hset.usable h₀.quiet hu) id⟩

/-- The final O4 of an activation (B4.6.1, step 3): from its place of result to the destination, through the result authority. -/
theorem delivers (h₀ : Calm st₀) {r D v : Nat} {i : It} (h : Since Θc st₀ c ps T st) (hp : Item st st₀.S.nF i) (hL : i.L = []) (hm : i.m = .modify) (hu : i.u = some v)
    (hr : Lodged st.S st₀.S.nF i.a i.p) (hip : st₀.S.P.length ≤ i.p) (hd : Destined st.S r st₀.S.nF D) (hD : Cell st₀.S D) (hb : Leaf st D none) (hT : T D) :
    Legal c (.transfer i.a i.p r D : Demand Θc) st ∧ (∀ l < st₀.S.P.length, ActsOn st.S (.transfer i.a i.p r D : Demand Θc) l → T l) ∧
      ∀ o w st', Succ c (.transfer i.a i.p r D : Demand Θc) st o w st' → Since Θc st₀ c ps T st' ∧ Leaf st' D (some v) ∧
        ∀ (l : Nat) (u : Option Nat), l ≠ D → l ≠ i.p → Cell st.S l → st.S.flat.Usable l → Leaf st l u → Leaf st' l u := by
  have hk := h.calm.kernel
  have htop := h.top
  have hf : st₀.S.nF ∈ st.S.frames := h.frames.2 (.inl rfl)
  have hDc : Cell st.S D := hD.grown h.grown
  have hg : Grip st.S st₀.S.nF i.a .modify i.p := hm ▸ hp.grip hL
  have hl := hp.leaf; rw [hu] at hl
  have hacts : ∀ l < st₀.S.P.length, ActsOn st.S (.transfer i.a i.p r D : Demand Θc) l → T l := fun l hl' ha => by
    rcases ha with ha | ha
    · have := hp.cell.mem.1 ha; omega
    · rw [hDc.mem.1 ha]; exact hT
  refine ⟨(delivery_legal (Θ := Θc) hk h.calm.lib htop hf hr (root_alone hk hr hg hp.cell) (fun l hl' => by rw [hp.cell.mem.1 hl']; exact hl.1)
    (fun l _ => ⟨fun h : False => h, h.calm.quiet.pin l⟩) (h.calm.quiet.plain _) hd (fun l hl' => by rw [hDc.mem.1 hl']; exact hb)
    (same_leaf hp.cell.leaf hDc.leaf hp.cell.lt) (hxfer_leaf hk hp.cell hDc (ordinary _) (ordinary _) rfl) (fun l _ => unsynced l) fun l _ => unsynced l).1, hacts, fun o w st' hs => ?_⟩
  have hsi := since_step (wΘ_dd _) h₀.quiet h hs trivial hacts nofun nofun
  obtain ⟨g₁, g₂, -⟩ := delivered hk hs (hsi.frames.2 (.inl rfl)) hd
  refine ⟨hsi, ⟨g₁ D ((hDc.grown (succ_extends hs)).mem.2 rfl), ((g₂ _ (hp.cell.mem.2 rfl)).2 D (corr_src ..) (ordinary _)).trans hl.2⟩, fun l u h₁ h₂ hc hul hlf => ?_⟩
  refine hlf.keep hk hs hc ?_ fun ha => ?_
  · obtain ⟨pl, g, k₁, k₂, k₃, k₄⟩ := h.calm.quiet.usable.1 hul
    obtain ⟨-, e₂, e₃, e₄, -⟩ := local_effect h.calm.quiet hs trivial
    refine hsi.calm.quiet.usable.2 ⟨pl, g, by rw [e₂]; exact k₁, by rw [e₃]; exact k₂, k₃, ?_⟩
    obtain ⟨d, hd⟩ := SC.mem_frames.1 k₄
    exact SC.mem_frames.2 ⟨d, by rw [e₄]; exact hd⟩
  · rcases ha with ha | ha
    · exact h₂ (hp.cell.mem.1 ha)
    · exact h₁ (hDc.mem.1 ha)

end

/-! ## The entry of a program -/

/-- The domain of an entry that permits no stop. -/
abbrev tops (pacts : Nat → Option (Pact Θc Empty)) : Dom Θc Empty := domOf pacts (· = []) (fun _ => True) (fun _ _ => False) fun _ _ _ _ => True

section
variable {pacts : Nat → Option (Pact Θc Empty)} {m : Mach} {A B : Point → Prop}

theorem t_op {h : Head Θc Empty} {x : Option Nat} (H : ∀ pt, A pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal 0 d pt.st ∧
      ∀ o w st', Adm m d pt.st o → Succ 0 d pt.st o w st' → w.1 = .normal ∧ B ⟨bind pt.env x w.2, pt.pay, st'⟩) :
    Derives (tops pacts) (Ext.empty Θc) m 0 A (.run (op1 h x)) (one B) [] := by
  refine .core (O := []) (O' := []) (post := fun e => match e with | .normal => some B | .casFailure => none) (kept A) (fun _ => ⟨?_, ?_, [], fun _ _ _ => trivial⟩)
    (fun B' hB => by cases hB; exact ⟨kept B, rfl⟩) fun B' hB => by cases hB
  · rintro L pt ⟨rfl, hA⟩
    obtain ⟨d, h₁, h₂, h₅⟩ := H pt hA
    refine ⟨d, h₁, h₂, fun o w st' ho hsu => ?_⟩
    obtain ⟨hw, hB⟩ := h₅ o w st' ho hsu
    exact ⟨B, by rw [hw], rfl, hB⟩
  · rintro env st - r hr o w st' - -
    cases r with
    | transfer a src a' dst => exact fun l _ => ordinary l
    | install x a p => exact ordinary p
    | launch => exact fun _ _ l _ => ordinary l
    | _ => trivial

theorem t_call {cl : Call} {K : Pact Θc Empty} (hK : HasPact pacts cl.fn K)
    (H : ∀ pt, A pt → ∃ t lam, cl.bound pt.env = some t ∧ Admits (Θ := Θc) K.sig 0 t pt.st ∧ K.pre lam 0 t pt.st ∧ (∀ h, ¬ K.halts lam 0 t pt.st h .trap) ∧
      ∀ i h st', K.sig.Gives t st' i → K.post lam 0 t pt.st i h st' → K.Settles {} lam 0 t pt.st i h st' → Paced (fun s s' => s' = s) pt.st h st' → B ⟨pt.env, pt.pay, st'⟩) :
    Derives (tops pacts) (Ext.empty Θc) m 0 A (.run (.call cl)) (one B) [] := by
  refine .call (K := K) (B := B) (kept _) (kept _) (named_presented hK) rfl fun _ => ⟨?_, fun s => ⟨[], fun _ _ _ => trivial⟩⟩
  rintro L pt ⟨rfl, hA⟩
  obtain ⟨t, lam, h₁, h₂, h₃, h₅, h₆⟩ := H pt hA
  exact ⟨t, h₁, named_target hK, h₂, lam, h₃, fun _ _ _ _ => trivial, fun h hi => absurd hi (h₅ h), fun i h st' hg hp hc hpc => ⟨rfl, h₆ i h st' hg hp hc hpc⟩⟩

end

end Ern.Corpus.ControlFlow.Items
