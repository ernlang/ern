import Ern.Corpus.ControlFlowBased

/-!
# Control flow corpus: a global right that two calls transmit (test module)

* `setter`: a function that writes 5 in a global leaf, through an implicit access that its signature declares;
* `relay`: a function that has the same implicit access and only calls `setter` with a fresh reborrow of it;
* `sets`: their public contract, with the declared effect on the global;
* `global_accepted`: a program whose entry has the right from the base and calls `relay` is accepted (B4.3; B4.8, "Require lawful rights transmitted from the base frame for global access").

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Items

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet Facts

/-! ## The functions and their contract -/

/-- No parameter and no result: one implicit access that modifies. -/
def global : Sig := { implicit := [.modify] }

/-- The site that calls the function 2 with a reborrow of the access named 10. -/
def passes : Site Θc Empty where
  fn := 2
  implicit := [⟨.var 10, 13⟩]

def setter : Func Θc Empty where
  name := 2
  sig := global
  schema := { implicit := [10] }
  body := op1 (.write (.var 10) (num 5))

def relay : Func Θc Empty where
  name := 1
  sig := global
  schema := { implicit := [10] }
  body := passes.plan global

/-- The precondition: a calm state, a yielded authority that is the origin of no active one, and a leaf of a known content. -/
structure Owed (t : Entering) (st : Shared) (b G : Nat) (u : Option Nat) : Prop where
  args : t = ⟨[], [(b, G)], none⟩
  calm : Calm st
  idle : Idle st.S [b]
  cell : Cell st.S G
  leaf : Leaf st G u

/-- **The contract of a declared global effect** (B4.3): on every prefix the operations act on no old leaf but the global one; after the return this leaf contains 5, and the rest of
the state of the caller is as before. No stop is permitted. -/
def sets : Pact Θc Empty where
  sig := global
  Param := Unit
  pre _ _ t st := ∃ b G u, Owed t st b G u
  during _ _ t st h := ∀ d ∈ t.implicit, Within st.S.P.length (· = d.2) h
  halts _ _ _ _ _ _ := False
  post _ c t st _ h st' := ∀ d ∈ t.implicit, Within st.S.P.length (· = d.2) h ∧ Settled Θc st c [d.1] (· = d.2) st' ∧ Leaf st' d.2 (some 5)

/-- Both functions have this contract. -/
def pacts₂ (f : Nat) : Option (Pact Θc Empty) := if f = 1 ∨ f = 2 then some sets else none
abbrev table₂ : Table Θc Empty := { pacts := pacts₂, rely := fun _ s s' => s' = s }

/-- The use of the contract by a call that yields `b` on the leaf `G`. -/
abbrev use₂ (c b G : Nat) (st₀ : Shared) : Engaged Θc Empty := ⟨sets, (), c, ⟨[], [(b, G)], none⟩, st₀⟩

section
variable {st₀ : Shared} {c b G : Nat} {u : Option Nat} {m : Mach}

theorem during₂ (h : Past Θc Empty) : (use₂ c b G st₀).During h ↔ Within (use₂ c b G st₀).st.S.P.length (· = G) h :=
  ⟨fun hh => hh (b, G) (.head _), fun hh d hd => by rw [List.mem_singleton.1 hd]; exact hh⟩

/-- What the public condition of the O6 gives. -/
structure Had (st₀ : Shared) (c b G : Nat) (u : Option Nat) : Prop where
  owed : Owed ⟨[], [(b, G)], none⟩ st₀ b G u
  item : Item st₀ (st₀.S.view c).top ⟨b, G, .modify, [], u⟩
  stack : st₀.S.stk c ≠ []

/-- The public condition of the O6 of these functions from a calm state (B4.4.2, phases 4 and 6). -/
theorem admits_global {st : Shared} {f b' o : Nat} (hs : Calm st) (hstk : st.S.stk c ≠ []) (htop : (st.S.view c).top = f) (hG : Cell st.S G)
    (h₁ : st.S.A[b']? = some ⟨.modify, some o, [G], .frame f, true⟩) (ho : o ≠ b') : Admits (Θ := Θc) global c ⟨[], [(b', G)], none⟩ st := by
  refine ⟨⟨.refl _, nofun, rfl, rfl⟩, fun k hk => ?_, nofun, ?_, fun s hp => encap_of_no_entry hs.lib hp⟩
  · rw [List.mem_singleton.1 (show k ∈ [(⟨b', G, .modify, none⟩ : ReborrowBinding)] from hk)]
    exact ⟨⟨[G], ⟨_, h₁, rfl, nofun, congrArg _ htop.symm, rfl, rfl⟩, fun l => by rw [hG.mem]; simp⟩, hG.lt, nofun⟩
  · refine enter_check (ps := [b']) hs hstk htop fun a ha => ?_
    rw [List.mem_singleton.1 ha]
    exact ⟨_, o, h₁, rfl, rfl, rfl, fun _ hm => ho (List.mem_singleton.1 hm)⟩

/-- The facts of an activation: its bindings, the effect that it has had, its provider and the global leaf. -/
def G₀ (st₀ : Shared) (c b G : Nat) (u : Option Nat) (pt : Point) : Prop := pt.env 10 = some (.desig b G) ∧ Since Θc st₀ c [b] (· = G) pt.st ∧
  Item pt.st st₀.S.nF ⟨st₀.S.A.length + 0, st₀.S.P.length + 0, .modify, [], none⟩ ∧ Item pt.st st₀.S.nF ⟨b, G, .modify, [], u⟩
def G₁ (st₀ : Shared) (c b G : Nat) (u : Option Nat) (pt : Point) : Prop := pt.env 10 = some (.desig b G) ∧ Since Θc st₀ c [b] (· = G) pt.st ∧ Item pt.st st₀.S.nF ⟨b, G, .modify, [], u⟩
def G₂ (st₀ : Shared) (c b G : Nat) (u : Option Nat) (pt : Point) : Prop := Since Θc st₀ c [b] (· = G) pt.st ∧ ∃ b', pt.env 13 = some (.desig b' G) ∧ st₀.S.A.length ≤ b' ∧ b ≠ b' ∧
  Item pt.st st₀.S.nF ⟨b, G, .modify, [b'], u⟩ ∧ Item pt.st st₀.S.nF ⟨b', G, .modify, [], u⟩ ∧ pt.st.S.A[b']? = some ⟨.modify, some b, [G], .frame st₀.S.nF, true⟩
def G₃ (st₀ : Shared) (c b G : Nat) (pt : Point) : Prop := Since Θc st₀ c [b] (· = G) pt.st ∧ Leaf pt.st G (some 5)

theorem G_provider (hG : Had st₀ c b G u) (v : Nat) (hv : v = 0) : Derives (uses pacts₂ (use₂ c b G st₀)) (Ext.empty Θc) m c (G₀ st₀ c b G u)
    (.run (op1 (.write (.lit (.desig st₀.S.A.length st₀.S.P.length)) (.lit (.data [v]))))) (one (G₁ st₀ c b G u)) [] := by
  subst hv
  refine u_op (Rs := []) during₂ fun pt ⟨h10, hsi, hp, hi⟩ => ?_
  have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
  have hGlt := hG.owed.cell.lt
  have hact : ∀ l < st₀.S.P.length, ActsOn pt.st.S (.write st₀.S.A.length st₀.S.P.length [0] : Demand Θc) l → l = G := fun l hl ha => by have := hp.cell.mem.1 ha; simp only at this; omega
  refine ⟨_, rfl, hp.write rfl rfl hsi.calm hsi.top hf (by decide), hact, nofun, fun o w st' _ hs => ?_⟩
  have hsi' := since_step (wΘ_dd _) hG.owed.calm.quiet hsi hs trivial hact nofun nofun
  obtain ⟨rfl, -⟩ := hp.written hsi.calm hs
  exact ⟨rfl, h10, hsi', hi.keep hsi.calm hsi'.calm.kernel hs trivial nofun nofun fun ha => by have := hp.cell.mem.1 ha; simp only at this; omega⟩

theorem setter_codes (hG : Had st₀ c b G u) : Derives (uses pacts₂ (use₂ c b G st₀)) (Ext.empty Θc) m c (G₀ st₀ c b G u)
    (.run (setter.code st₀.S.A.length st₀.S.P.length ⟨[], [(b, G)], none⟩)) (one (G₃ st₀ c b G)) [] := by
  refine d_seq (d_seq (G_provider hG 0 rfl) d_skip) (d_block (u_op (Rs := []) during₂ fun pt ⟨h10, hsi, hi⟩ => ?_))
  have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
  have hreq : (Head.write (.var 10) (num 5) : Head Θc Empty).request pt.env = some (.core (.write b G [5])) := by simp [Head.request, Opd.eval, h10, LVal.desig?, LVal.data?]
  have hact : ∀ l < st₀.S.P.length, ActsOn pt.st.S (.write b G [5] : Demand Θc) l → l = G := fun l _ ha => hi.cell.mem.1 ha
  refine ⟨_, hreq, hi.write rfl rfl hsi.calm hsi.top hf (by decide), hact, nofun, fun o w st' _ hs => ?_⟩
  obtain ⟨rfl, hi'⟩ := hi.written hsi.calm hs
  exact ⟨rfl, since_step (wΘ_dd _) hG.owed.calm.quiet hsi hs trivial hact nofun nofun, hi'.leaf⟩

theorem relay_codes (hG : Had st₀ c b G u) : Derives (uses pacts₂ (use₂ c b G st₀)) (Ext.empty Θc) m c (G₀ st₀ c b G u)
    (.run (relay.code st₀.S.A.length st₀.S.P.length ⟨[], [(b, G)], none⟩)) (one (G₃ st₀ c b G)) [] := by
  have hblt : b < st₀.S.A.length := by obtain ⟨y, hy, -⟩ := hG.item.lent.get; exact lt_of_getElem? hy
  refine d_seq (d_seq (G_provider hG 0 rfl) d_skip) (d_block (d_seq d_skip (d_seq (B := G₂ st₀ c b G u) (u_op (Rs := []) during₂ fun pt ⟨h10, hsi, hi⟩ => ?_) ?_)))
  · -- the reborrow of the implicit access
    have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
    have hreq : (Head.derive (.var 10) .modify : Head Θc Empty).request pt.env = some (.core (.derive b G .modify)) := by simp [Head.request, Opd.eval, h10, LVal.desig?]
    refine ⟨_, hreq, hi.derive rfl hsi.calm hsi.top hf (.inr rfl), fun _ _ ha => ha.elim, nofun, fun o w st' _ hs => ?_⟩
    have hsi' := since_step (wΘ_dd _) hG.owed.calm.quiet hsi hs trivial (fun _ _ ha => ha.elim) (fun _ _ _ e => by cases e; exact .inl (.head _)) nofun
    obtain ⟨rfl, g₁, g₂, g₃⟩ := hi.derived hsi.calm hsi'.calm.kernel hsi.top hs
    have hle := hsi.auths
    exact ⟨rfl, hsi', pt.st.S.A.length, rfl, hle, by omega, g₁, g₂, g₃⟩
  · -- the nested call
    refine u_call (K := sets) rfl during₂ fun pt ⟨hsi, b', h13, hb', hne, hi, hi', hr⟩ => ?_
    have hstk : pt.st.S.stk c ≠ [] := by rw [hsi.stack]; nofun
    refine ⟨⟨[], [(b', G)], none⟩, (), by show Call.bound pt.env (passes.call global) = _; simp [Call.bound, Site.call, passes, capture, desigsOf, Opd.eval, h13, LVal.desig?],
      admits_global hsi.calm hstk hsi.top hi.cell hr hne, ⟨b', G, u, rfl, hsi.calm, fun p hp => by rw [List.mem_singleton.1 hp]; exact (hi'.grip rfl).idle, hi.cell, hi'.leaf⟩,
      fun h hh => ?_, fun _ h => h, fun i h st' _ hp _ _ => ?_, nofun⟩
    · exact (hh (b', G) (.head _)).weaken hsi.grown.len fun _ _ h => h
    · obtain ⟨g₁, g₂, g₃⟩ := hp (b', G) (.head _)
      exact ⟨g₁.weaken hsi.grown.len fun _ _ h => h, since_call hG.owed.calm.quiet hsi g₂ (fun j hj => by rw [List.mem_singleton.1 hj]; exact hb') fun _ _ h => h, g₃⟩

/-- A function of this signature is verified when its code leads from the state of its O6 to the state where the global leaf contains 5. -/
theorem global_verified {F : Func Θc Empty} (hsig : F.sig = global) (hF : F.Formed) (hfr : F.frame = [(none, 0)]) (hlen : F.parts.length = 1) (hpl : F.place 0 = 0)
    (hsi : Sited table₂.sigs F.body) (henv : ∀ a p b G, F.env a p ⟨[], [(b, G)], none⟩ 10 = some (.desig b G))
    (H : ∀ {st₀ : Shared} {c b G : Nat} {u : Option Nat}, Had st₀ c b G u → Derives (uses pacts₂ (use₂ c b G st₀)) (Ext.empty Θc) m c (G₀ st₀ c b G u)
      (.run (F.code st₀.S.A.length st₀.S.P.length ⟨[], [(b, G)], none⟩)) (one (G₃ st₀ c b G)) []) : Verified table₂ (Ext.empty Θc) m sets F := by
  refine ⟨hsig, hF, hsi, nofun, fun c lam t st had hpre _ hk => ?_⟩
  obtain ⟨b, G, u, hO⟩ := hpre
  obtain rfl := hO.args
  have hG : Had st c b G u := by
    obtain ⟨⟨ls, ⟨y, hy, ya, yo, yh, ym, yl⟩, hls⟩, -, -⟩ := had.bindings ⟨b, G, .modify, none⟩ (.head _)
    have hg : Grip st.S (st.S.view c).top b .modify G := ⟨⟨y, hy, ya, ym, yh, by rw [yl]; exact (hls G).2 (hO.cell.mem.2 rfl)⟩, hO.idle b (.head _)⟩
    exact ⟨hO, ⟨hg.lent, hO.cell, hO.leaf⟩, had.check.callerLive⟩
  have hced : (⟨[], [(b, G)], none⟩ : Entering).ceded F.sig = [b] := by rw [hsig]; rfl
  have hdel : ∀ a p, F.delivery a p ⟨[], [(b, G)], none⟩ = none := fun a p => by unfold Func.delivery; rw [hsig]; rfl
  refine ⟨uses pacts₂ (use₂ c b G st), G₀ st c b G u, one (G₃ st c b G), [], ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => h, H hG, settled_nil _, fun _ => rfl, fun o w st' _ hs => ?_, ?_, fun L h hm hd => hd h hm,
    fun L h hm hd => hd h hm, fun _ _ _ _ ht => absurd ht (Crew.mayTrap_bare fun _ => rfl), fun d hd k Rs pt hg => hg d hd, fun B hB h pt hp hpc => ?_⟩
  · replace hs : Succ c (.enter [b] F.frame : Demand Θc) st o w st' := by unfold Engaged.enter at hs; rw [← hced]; exact hs
    obtain ⟨g₁, g₂, g₃⟩ := enters (T := (· = G)) hF (n := 1) (by rw [hfr]; rfl) hlen (fun k hk => by
      have hk : k = 0 := by omega
      rw [hk]; exact hpl) hO.calm hs
    refine ⟨⟨_, rfl, (during₂ _).2 (Within.snoc .nil fun _ _ ha => ha.elim)⟩, henv _ _ _ _, g₁, (g₂ 0 (by decide)).1, g₃ _ _ hG.item rfl (.head _)⟩
  · rintro B L pt ⟨⟨h, rfl, hh⟩, -⟩ h' hm
    cases List.mem_singleton.1 hm; exact hh
  · cases hB
    rw [hdel]
    obtain ⟨⟨h₁, he, hh⟩, hsi, hl⟩ := hp
    cases he
    obtain ⟨g₁, g₂⟩ := leaves hO.calm hsi hO.idle hG.stack
    refine ⟨g₁, fun o w st' hs => ?_⟩
    obtain ⟨k₁, k₂⟩ := g₂ o w st' hs
    refine ⟨.returned, rfl, fun d hd => ?_, k₁.settles undue (hpc.op hs) rfl⟩
    rw [List.mem_singleton.1 hd]
    exact ⟨((during₂ _).1 hh).snoc fun _ _ ha => ha.elim, k₁, k₂ G _ hO.cell (Lent.usable hG.item.lent hO.calm.kernel hO.cell) hl⟩

end

theorem setter_verified (m : Mach) : Verified table₂ (Ext.empty Θc) m sets setter :=
  global_verified rfl (by decide) rfl rfl rfl (.op .skip .skip) (fun _ _ _ _ => rfl) setter_codes

/-- The intermediate function is judged against the contract of the one that it calls. -/
theorem relay_verified (m : Mach) : Verified table₂ (Ext.empty Θc) m sets relay :=
  global_verified rfl (by decide) rfl rfl rfl (.site (s := passes) (g := global) rfl (by decide) (by decide) nofun) (fun _ _ _ _ => rfl) relay_codes

/-! ## The program -/

/-- The entry reborrows its right for `relay`, reads the global leaf, and stops by `trap` if it contains less than 5. The name 10 is the global leaf through the authority of the base. -/
def transmits : Plan Θc Empty :=
  .seq ({ passes with fn := 1 }.plan global) (.seq (op1 (.readV (.var 10)) (some 16)) (.seq (op1 (.pure (.below 5) [.var 16]) (some 17)) (.cond (.var 17) .trap .skip)))

def transmitted : Program Θc Empty := based 1 0 (fun x => if x = 10 then some (.desig 1 0) else none) transmits [relay, setter]

section
variable {m : Mach}

def H₀ (pt : Point) : Prop := pt.env 10 = some (.desig 1 0) ∧ Since Θc (b₁ 1) 0 [1] (· = 0) pt.st ∧ Item pt.st 1 ⟨1, 0, .modify, [], some 1⟩
def H₁ (pt : Point) : Prop := pt.env 10 = some (.desig 1 0) ∧ Since Θc (b₁ 1) 0 [1] (· = 0) pt.st ∧ ∃ b, pt.env 13 = some (.desig b 0) ∧ 2 ≤ b ∧
  Item pt.st 1 ⟨1, 0, .modify, [b], some 1⟩ ∧ Item pt.st 1 ⟨b, 0, .modify, [], some 1⟩ ∧ pt.st.S.A[b]? = some ⟨.modify, some 1, [0], .frame 1, true⟩
def H₂ (pt : Point) : Prop := pt.env 10 = some (.desig 1 0) ∧ Since Θc (b₁ 1) 0 [1] (· = 0) pt.st ∧ Item pt.st 1 ⟨1, 0, .modify, [], some 5⟩
def H₃ (pt : Point) : Prop := pt.env 16 = some (.data [5]) ∧ Since Θc (b₁ 1) 0 [1] (· = 0) pt.st
def H₄ (pt : Point) : Prop := pt.env 17 = some (.data [0]) ∧ Since Θc (b₁ 1) 0 [1] (· = 0) pt.st
def H₅ (pt : Point) : Prop := Since Θc (b₁ 1) 0 [1] (· = 0) pt.st

theorem transmits_derived : Derives (tops pacts₂) (Ext.empty Θc) m 0 H₀ (.run transmits) (one H₅) [] := by
  have hq := (b₁_calm (v := 1) (by decide)).quiet
  have mem : ∀ {st : Shared}, Since Θc (b₁ 1) 0 [1] (· = 0) st → (st.S.view 0).top = 1 ∧ 1 ∈ st.S.frames := fun h => ⟨h.top, h.frames.2 (.inl rfl)⟩
  refine d_seq (B := H₂) (d_seq d_skip (d_seq (B := H₁) (t_op fun pt ⟨h10, hsi, hi⟩ => ?_) (t_call (K := sets) rfl fun pt ⟨h10, hsi, b, h13, hb, hi, hi', hr⟩ => ?_)))
    (d_seq (B := H₃) (t_op fun pt ⟨h10, hsi, hi⟩ => ?_) (d_seq (B := H₄) (t_op fun pt ⟨h16, hsi⟩ => ?_)
      (d_cond (A₁ := fun _ => False) (A₂ := H₅) (fun pt hp => ⟨false, by simp [testOf, Opd.eval, hp.1, LVal.one?], hp.2⟩)
        (.conseq (fun _ _ h => h) (.trap (Out := one H₅) (kept _) fun _ _ h => h.2.elim) (.refl _) fun _ h => h) d_skip)))
  · obtain ⟨htop, hf⟩ := mem hsi
    have hreq : (Head.derive (.var 10) .modify : Head Θc Empty).request pt.env = some (.core (.derive 1 0 .modify)) := by simp [Head.request, Opd.eval, h10, LVal.desig?]
    refine ⟨_, hreq, hi.derive rfl hsi.calm htop hf (.inr rfl), fun o w st' _ hs => ?_⟩
    have hsi' := since_step (wΘ_dd _) hq hsi hs trivial (fun _ _ ha => ha.elim) (fun _ _ _ e => by cases e; exact .inl (.head _)) nofun
    obtain ⟨rfl, g₁, g₂, g₃⟩ := hi.derived hsi.calm hsi'.calm.kernel htop hs
    exact ⟨rfl, h10, hsi', pt.st.S.A.length, rfl, hsi.auths, g₁, g₂, g₃⟩
  · obtain ⟨htop, hf⟩ := mem hsi
    have hstk : pt.st.S.stk 0 ≠ [] := by rw [hsi.stack]; nofun
    refine ⟨⟨[], [(b, 0)], none⟩, (), by show Call.bound pt.env ({ passes with fn := 1 }.call global) = _; simp [Call.bound, Site.call, passes, capture, desigsOf, Opd.eval, h13, LVal.desig?],
      admits_global hsi.calm hstk htop hi.cell hr (by omega), ⟨b, 0, _, rfl, hsi.calm, fun p hp => by rw [List.mem_singleton.1 hp]; exact (hi'.grip rfl).idle, hi.cell, hi'.leaf⟩, fun _ h => h, fun i h st' _ hp _ _ => ?_⟩
    obtain ⟨-, g₂, g₃⟩ := hp (b, 0) (.head _)
    refine ⟨h10, since_call hq hsi g₂ (fun j hj => by rw [List.mem_singleton.1 hj]; exact hb) fun _ _ h => h, ?_⟩
    have := hi.settled (u := some 5) hsi.calm.kernel g₂ (by simp; omega) (.inr g₃)
    simpa using this
  · obtain ⟨htop, hf⟩ := mem hsi
    have hreq : (Head.readV (.var 10) : Head Θc Empty).request pt.env = some (.core (.readV 1 0)) := by simp [Head.request, Opd.eval, h10, LVal.desig?]
    refine ⟨_, hreq, hi.read rfl hsi.calm htop hf rfl (by decide), fun o w st' ho hs => ?_⟩
    obtain ⟨rfl, rfl⟩ := hi.seen rfl ho hs
    exact ⟨rfl, rfl, hsi⟩
  · have hreq : (Head.pure (.below 5) [.var 16] : Head Θc Empty).request pt.env = some (.core (.pure (.below 5) [.data [5]])) := by simp [Head.request, evalAll, Opd.eval, h16]
    refine ⟨_, hreq, legal_of_check hsi.calm.lib ⟨by decide, by decide, projects_data⟩, fun o w st' _ hs => ?_⟩
    obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
    exact ⟨rfl, rfl, hsi⟩

/-- **A global right that two calls transmit** (B4.3, B4.8; CF-T58): the entry has it from the base, `relay` has it from its declared access, and `setter` writes. The entry knows the new content by the
contract of `relay` alone, and `relay` by that of `setter`. -/
theorem global_accepted (m : Mach) : SafeAccepted (tops pacts₂) (Ext.empty Θc) m transmitted := by
  obtain ⟨r₁, r₂⟩ := based_resolve (v := 1) (n := 0) (env := fun x => if x = 10 then some (.desig 1 0) else none) (p := transmits) (F := relay) (G := setter) rfl rfl (by decide) (by decide)
  have s₁ : transmitted.sigs 1 = some global := by show Option.map _ (transmitted.resolve 1) = _; rw [show transmitted.resolve 1 = _ from r₁]; rfl
  have s₂ : transmitted.sigs 2 = some global := by show Option.map _ (transmitted.resolve 2) = _; rw [show transmitted.resolve 2 = _ from r₂]; rfl
  obtain ⟨g₁, g₂, -, g₄⟩ := based_items (v := 1) (n := 0) (T := (· = 0)) (by decide) (by decide) rfl rfl (by decide)
  refine based_accepted (A := H₀) (C := H₅) (by decide) ⟨?_, fun F hF => ?_⟩ (fun f K hK => ?_) g₁ ⟨rfl, g₂, g₄⟩ transmits_derived fun pt hp => ⟨_, hp⟩
  · exact .seq (.site (s := { passes with fn := 1 }) (g := global) s₁ (by decide) (by decide) nofun) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.cond .trap .skip)))
  · rcases List.mem_cons.1 hF with rfl | hF
    · exact .site (s := passes) (g := global) s₂ (by decide) (by decide) nofun
    · rw [List.mem_singleton.1 hF]; exact .op .skip .skip
  · unfold pacts₂ at hK
    split at hK
    · cases hK
      rcases ‹f = 1 ∨ f = 2› with rfl | rfl
      · exact ⟨relay, r₁, relay_verified m⟩
      · exact ⟨setter, r₂, setter_verified m⟩
    · cases hK

end

end Ern.Corpus.ControlFlow.Items
