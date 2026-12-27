import Ern.Corpus.ControlFlowRecursive

/-!
# Control flow corpus: accepted programs with an unbounded recursion (test module)

* `asking F`: a program that calls the function `F` of the contract `answers`, reads the result, and stops by `trap` if it is below 7;
* `asking_accepted`: it is accepted for every function that is verified against the contract. The `trap` is not permitted, and the contract excludes it;
* `probe_accepted`: so for the recursive function;
* `direct_accepted`, `private_apart`: and for another function of the same contract, whose private frame is different, by replacement;
* `eight_unverified`: a function that delivers 8 violates the contract on an execution, so it has no verification;
* `calls_reported`: the computed verdict reports the call as outside its fragment, for a program that is accepted.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Recursive

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet

/-- The entry: 10 names the observed leaf through the authority that the boot has yielded, 11 the place of the result. -/
def asked : Plan Θa Empty :=
  .seq ((again 10 11).plan asks) (.seq (op1 (.readV (.var 11)) (some 16)) (.seq (op1 (.pure (.below 7) [.var 16]) (some 17)) (.cond (.var 17) .trap .skip)))

/-- One shared leaf, whose observation the boot derives and yields, and one place in the frame of the entry. -/
def asking (F : Func Θa Empty) : Program Θa Empty where
  statics := [((none, none, 0), true)]
  initV := fun _ => none
  prep := [(0, [0], .observe)]
  params := [1]
  locals := [(none, 0)]
  entryEnv := fun n => if n = 10 then some (.desig 1 0) else if n = 11 then some (.desig 2 1) else none
  entry := asked
  funs := [F]

theorem asking_init (F : Func Θa Empty) : InitContract (asking F) where
  disjoint := wΘ_dd _
  statics := by show StaticsOK [((none, none, 0), true)]; decide
  sources l := by
    refine ⟨fun h => absurd rfl h, fun h => ?_⟩
    have hl : l < 1 := h.2.1.lt
    obtain rfl : l = 0 := by omega
    exact absurd h.2.2.2 (by decide)
  valid _ _ h := by cases h
  holders a q h := absurd h (init_no_holder _ a q)

/-- The states of the start: the initial one, after the preparation, and after the O6 of the entry. -/
def s₀ : Shared := (asking probe).initShared
def s₁ : Shared := effect 0 (.bootDerive 0 [0] .observe : Demand Θa) .none s₀
def s₂ : Shared := effect 0 (.bootEnter [1] [(none, 0)] : Demand Θa) .none s₁

theorem s₀_calm : Calm s₀ := by
  refine ⟨(init_contentInv (asking_init probe)).1.kernel, rfl, fun j y hy => ?_, fun q pl hq => ?_, fun _ => rfl, rfl⟩
  · have : j < 1 := lt_of_getElem? hy
    obtain rfl : j = 0 := by omega
    cases hy; exact ⟨0, rfl⟩
  · have : q < 1 := lt_of_getElem? hq
    obtain rfl : q = 0 := by omega
    cases hq; exact ⟨0, rfl⟩

theorem prep_legal : Legal 0 (.bootDerive 0 [0] .observe : Demand Θa) s₀ := legal_of_check rfl (by decide +kernel : Check 0 (.bootDerive 0 [0] .observe) s₀.S s₀.V)
theorem enter_legal : Legal 0 (.bootEnter [1] [(none, 0)] : Demand Θa) s₁ := legal_of_check rfl (by decide +kernel : Check 0 (.bootEnter [1] [(none, 0)]) s₁.S s₁.V)

theorem succ_of_legal {c : Nat} {d : Demand Θa} {st : Shared} (hl : Legal c d st) (he : Enabled d st) (hf : ¬ Fails c d st) (ho : Adm .raw d st .none) :
    Succ c d st .none (result st.S d .none) (effect c d .none st) := ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 hf _).2 rfl, rfl, rfl, rfl⟩

theorem prep_succ : Succ 0 (.bootDerive 0 [0] .observe : Demand Θa) s₀ .none (result s₀.S (.bootDerive 0 [0] .observe : Demand Θa) .none) s₁ :=
  succ_of_legal prep_legal trivial id ⟨rfl, trivial⟩
theorem enter_succ : Succ 0 (.bootEnter [1] [(none, 0)] : Demand Θa) s₁ .none (result s₁.S (.bootEnter [1] [(none, 0)] : Demand Θa) .none) s₂ :=
  succ_of_legal enter_legal trivial id ⟨rfl, trivial⟩

theorem s₁_calm : Calm s₁ := calm_step (wΘ_dd _) s₀_calm prep_succ trivial

/-- The entry stands on the state before its O6 as an activation does. -/
theorem s₂_since : Since Θa s₁ 0 [1] (fun _ => False) s₂ :=
  since_entered (calm_step (wΘ_dd _) s₁_calm enter_succ trivial) enter_legal.1 (succ_extends enter_succ) (succ_stk s₁_calm.kernel enter_succ).2 rfl rfl

/-- What the entry knows of the state. -/
structure Main (L : List Nat) (u : Option Nat) (st : Shared) : Prop where
  since : Since Θa s₁ 0 [1] (fun _ => False) st
  room : Lodged st.S 1 2 1
  cell : Cell st.S 1
  lent : Lent st.S 1 2 .modify 1 L
  holds : match u with
    | none => st.S.I 1 ≠ .init
    | some v => st.S.I 1 = .init ∧ st.V 1 = some v

/-! ## The derivation of the entry -/

/-- The domain of the entry: no invocation, and no permitted stop. -/
abbrev top : Dom Θa Empty := domOf (· = []) (fun _ => True) (fun _ _ => False) fun _ _ _ _ => True

section
variable {m : Mach} {st st' : Shared} {L : List Nat} {u : Option Nat} {d : Demand Θa} {o : Obs} {w : Edge × Option LVal}

theorem Main.mem (h : Main L u st) : (st.S.view 0).top = 1 ∧ 1 ∈ st.S.frames := ⟨h.since.top, h.since.frames.2 (.inl rfl)⟩

theorem Main.look (h : Main L u st) : Cell st.S 0 ∧ st.S.I 0 = .init := by
  have hc : Cell s₁.S 0 := by show region s₁.S 0 = [0]; decide
  have hu : s₁.S.flat.Usable 0 := by decide
  exact ⟨hc.grown h.since.grown, (h.since.cells 0 hc.lt hc.leaf hu id).1.trans (by decide)⟩

theorem Main.step (h : Main L u st) (hs : Succ 0 d st o w st') (hd : Local? d) (hact : ∀ l < 1, ¬ ActsOn st.S d l) (hder : ∀ a p m, d = .derive a p m → a = 1 ∨ 2 ≤ a)
    (hrel : ∀ a, d = .release a → 2 ≤ a) : Since Θa s₁ 0 [1] (fun _ => False) st' ∧ Lodged st'.S 1 2 1 ∧ Cell st'.S 1 := by
  have hs' := since_step (wΘ_dd _) s₁_calm.quiet h.since hs hd (fun l hl ha => absurd ha (hact l hl)) (fun a p m e => by
    rcases hder a p m e with h | h
    · exact .inl (h ▸ .head _)
    · exact .inr h) hrel
  exact ⟨hs', lodged_step h.since.calm.kernel hs h.room (hs'.frames.2 (.inl rfl)), h.cell.grown (succ_extends hs)⟩

/-- One operation of the entry: it is formed and legal, and it leads to the next fact. -/
theorem m_op {A B : Point → Prop} {h : Head Θa Empty} {x : Option Nat} (hcov : ∀ d : Demand Θa, (∃ env, h.request env = some (.core d)) → ∀ S, Covered Θa S d)
    (H : ∀ pt, A pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal 0 d pt.st ∧
      ∀ o w st', Adm m d pt.st o → Succ 0 d pt.st o w st' → w.1 = .normal ∧ B ⟨bind pt.env x w.2, pt.pay, st'⟩) :
    Derives top (Ext.empty Θa) m 0 A (.run (op1 h x)) (one B) [] := by
  refine .core (O := []) (O' := []) (post := fun e => match e with | .normal => some B | .casFailure => none) (kept A) (fun _ => ⟨?_, ?_, [], fun _ _ _ => trivial⟩)
    (fun B' hB => by cases hB; exact ⟨kept B, rfl⟩) fun B' hB => by cases hB
  · rintro L pt ⟨rfl, hA⟩
    obtain ⟨d, h₁, h₂, h₅⟩ := H pt hA
    refine ⟨d, h₁, h₂, fun o w st' ho hsu => ?_⟩
    obtain ⟨hw, hB⟩ := h₅ o w st' ho hsu
    exact ⟨B, by rw [hw], rfl, hB⟩
  · rintro env st - r hr o w st' - -
    exact hcov r ⟨env, hr⟩ st.S

/-- The facts at the points of the entry: at its start, after each derivation of the site, after the call, after the read, and after the test. -/
def M₀ (pt : Point) : Prop := pt.env 10 = some (.desig 1 0) ∧ pt.env 11 = some (.desig 2 1) ∧ Main [] none pt.st ∧ Grip pt.st.S 1 1 .observe 0
def M₁ (pt : Point) : Prop := pt.env 11 = some (.desig 2 1) ∧ Main [] none pt.st ∧
  ∃ b, pt.env 13 = some (.desig b 0) ∧ 2 < b ∧ Grip pt.st.S 1 b .observe 0 ∧ pt.st.S.A[b]? = some ⟨.observe, some 1, [0], .frame 1, true⟩
def M₂ (pt : Point) : Prop := pt.env 11 = some (.desig 2 1) ∧ ∃ b r, pt.env 13 = some (.desig b 0) ∧ pt.env 15 = some (.desig r 1) ∧ 2 < b ∧ b < r ∧ Main [r] none pt.st ∧
  Grip pt.st.S 1 b .observe 0 ∧ Grip pt.st.S 1 r .modify 1 ∧ pt.st.S.A[b]? = some ⟨.observe, some 1, [0], .frame 1, true⟩ ∧
  pt.st.S.A[r]? = some ⟨.modify, some 2, [1], .frame 1, true⟩ ∧ Destined pt.st.S r 1 1
def M₃ (pt : Point) : Prop := pt.env 11 = some (.desig 2 1) ∧ Main [] (some 7) pt.st
def M₄ (pt : Point) : Prop := pt.env 16 = some (.data [7]) ∧ Main [] (some 7) pt.st
def M₅ (pt : Point) : Prop := pt.env 17 = some (.data [0]) ∧ Main [] (some 7) pt.st
def M₆ (pt : Point) : Prop := Main [] (some 7) pt.st

theorem m_reserve : Derives top (Ext.empty Θa) m 0 M₀ (.run (op1 (.derive (.var 10) .observe) (some 13))) (one M₁) [] := by
  refine m_op (fun d ⟨_, h⟩ S => by obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; trivial) fun pt ⟨h10, h11, hB, hb⟩ => ?_
  obtain ⟨htop, hf⟩ := hB.mem
  obtain ⟨hc, -⟩ := hB.look
  have hreq : (Head.derive (.var 10) .observe : Head Θa Empty).request pt.env = some (.core (.derive 1 0 .observe)) := by simp [Head.request, Opd.eval, h10, LVal.desig?]
  refine ⟨_, hreq, derive_legal hB.since.calm htop hf hc hb (by decide), fun o w st' _ hs => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hB.step hs trivial (fun _ _ => id) (fun _ _ _ e => by cases e; exact .inl rfl) nofun
  obtain ⟨rfl, hg⟩ := grip_derive hB.since.calm.kernel hs hc htop
  have hA := record_derive hs hc htop
  have hI := untouched_step hB.since.calm.kernel hs hB.cell.lt hB.cell.leaf (h₂.usable (h₁.frames.2 (.inl rfl))) id
  have hlt : 2 < pt.st.S.A.length := by obtain ⟨y, hy, -⟩ := hB.room.root; exact lt_of_getElem? hy
  exact ⟨rfl, h11, ⟨h₁, h₂, h₃, (lent_derive hs hB.lent).2 (by decide), by rw [hI.1]; exact hB.holds⟩, pt.st.S.A.length, rfl, hlt, hg, by rw [hA]; simp⟩

theorem m_target : Derives top (Ext.empty Θa) m 0 M₁ (.run (op1 (.derive (.var 11) .modify) (some 15))) (one M₂) [] := by
  refine m_op (fun d ⟨_, h⟩ S => by obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; trivial) fun pt ⟨h11, hB, b', h13, hb', hg', hr'⟩ => ?_
  obtain ⟨htop, hf⟩ := hB.mem
  have hreq : (Head.derive (.var 11) .modify : Head Θa Empty).request pt.env = some (.core (.derive 2 1 .modify)) := by simp [Head.request, Opd.eval, h11, LVal.desig?]
  have hlt' : b' < pt.st.S.A.length := lt_of_getElem? hr'
  refine ⟨_, hreq, derive_legal hB.since.calm htop hf hB.cell hB.lent.grip (by decide), fun o w st' _ hs => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hB.step hs trivial (fun _ _ => id) (fun _ _ _ e => by cases e; exact .inr (Nat.le_refl _)) nofun
  obtain ⟨rfl, hg⟩ := grip_derive hB.since.calm.kernel hs hB.cell htop
  have hA := record_derive hs hB.cell htop
  have hI := untouched_step hB.since.calm.kernel hs hB.cell.lt hB.cell.leaf (h₂.usable (h₁.frames.2 (.inl rfl))) id
  have hd := (destined_fresh hB.since.calm.kernel h₁.calm.kernel hs hB.cell.lt).1
  rw [htop] at hd
  exact ⟨rfl, h11, b', pt.st.S.A.length, h13, rfl, hb', hlt', ⟨h₁, h₂, h₃, (lent_derive hs hB.lent).1, by rw [hI.1]; exact hB.holds⟩,
    ((lent_derive hs hg'.lent).2 (by omega)).grip, hg, by rw [hA, List.getElem?_append_left hlt']; exact hr', by rw [hA]; simp, hd⟩

/-- The call of the entry, against the contract. -/
theorem m_call : Derives top (Ext.empty Θa) m 0 M₂ (.run (.call ((again 10 11).call asks))) (one M₃) [] := by
  refine .call (K := answers) (B := M₃) (kept _) (kept _) rfl rfl fun _ => ⟨?_, fun s => ⟨[], fun _ _ _ => trivial⟩⟩
  rintro L ⟨env, pay, st⟩ ⟨rfl, h11, b', r', h13, h15, hb', hr', hB, hg₁, hg₂, hA₁, hA₂, hd⟩
  simp only at h11 h13 h15 hB hg₁ hg₂ hA₁ hA₂ hd
  obtain ⟨htop, hf⟩ := hB.mem
  obtain ⟨hc, hi⟩ := hB.look
  have hstk : st.S.stk 0 ≠ [] := by rw [hB.since.stack]; nofun
  refine ⟨⟨[(0, .desig b' 0)], [], some (r', 1)⟩, ?_, admits_pair hB.since.calm hstk htop hc hB.cell hA₁ hA₂ ⟨by omega, by omega⟩ hd, (),
    ⟨b', 0, r', 1, rfl, hB.since.calm, ?_, hc, hB.cell, hi, rfl, by decide, hB.holds⟩, fun _ _ => trivial, fun h i hi => hi.elim, ?_⟩
  · show Call.bound env ((again 10 11).call asks) = _
    simp [Call.bound, Site.call, again, Site.yielded, Site.modeOf, asks, capture, desigsOf, Opd.eval, h13, h15, LVal.desig?]
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hg₁.idle
    · rw [List.mem_singleton.1 hq]; exact hg₂.idle
  · intro i h st' hpost
    obtain ⟨-, hset, hI, hV⟩ := hpost _ rfl
    have hset : Settled Θa st 0 [b', r'] (· = 1) st' := hset
    refine ⟨rfl, h11, since_call s₁_calm.quiet hB.since hset ?_ fun l hl e => ?_, lodged_settled hB.room hset ?_, hB.cell.grown hset.grown, ?_, hI, hV⟩
    · intro j hj
      show 2 ≤ j
      simp at hj; omega
    · have hl : l < 1 := hl
      omega
    · simp; omega
    · have := lent_settled hB.lent hset (by simp; omega)
      simpa using this

theorem m_read : Derives top (Ext.empty Θa) m 0 M₃ (.run (op1 (.readV (.var 11)) (some 16))) (one M₄) [] := by
  refine m_op (fun d ⟨_, h⟩ S => by obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; trivial) fun pt ⟨h11, hB⟩ => ?_
  obtain ⟨htop, hf⟩ := hB.mem
  have hreq : (Head.readV (.var 11) : Head Θa Empty).request pt.env = some (.core (.readV 2 1)) := by simp [Head.request, Opd.eval, h11, LVal.desig?]
  refine ⟨_, hreq, read_legal hB.since.calm htop hf hB.cell hB.lent.grip hB.holds.1 (ordinary (by decide)) (by rw [hB.holds.2]; decide), fun o w st' ho hs => ?_⟩
  have hcell := hB.cell
  obtain ⟨hsh, hadm⟩ := ho
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  cases o with
  | content vs =>
    have hlen : vs.length = 1 := by have : vs.length = (region pt.st.S 1).length := hsh; rw [show region pt.st.S 1 = [1] from hcell] at this; exact this
    have hv := (hadm 1 (hcell.mem.2 rfl)).1 (ordinary (by decide))
    rw [show region pt.st.S 1 = [1] from hcell, hB.holds.2] at hv
    match vs, hlen with
    | [v], _ =>
      have : v = 7 := by simpa [assoc] using hv
      subst this
      exact ⟨rfl, rfl, hB⟩
  | _ => exact hsh.elim

theorem m_test : Derives top (Ext.empty Θa) m 0 M₄ (.run (op1 (.pure (.below 7) [.var 16]) (some 17))) (one M₅) [] := by
  refine m_op (fun d ⟨_, h⟩ S => by obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; trivial) fun pt ⟨h16, hB⟩ => ?_
  have hreq : (Head.pure (.below 7) [.var 16] : Head Θa Empty).request pt.env = some (.core (.pure (.below 7) [.data [7]])) := by simp [Head.request, evalAll, Opd.eval, h16]
  refine ⟨_, hreq, legal_of_check hB.since.calm.lib (by constructor <;> decide), fun o w st' _ hs => ?_⟩
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  exact ⟨rfl, rfl, hB⟩

/-- The derivation of the entry. The `trap` has no represented point: the contract of the callee excludes it. -/
theorem asked_derived : Derives top (Ext.empty Θa) m 0 M₀ (.run asked) (one M₆) [] := by
  refine d_seq (d_seq d_skip (d_seq m_reserve (d_seq d_skip (d_seq m_target m_call)))) (d_seq m_read (d_seq m_test (d_cond (A₁ := fun _ => False) (A₂ := M₆) (fun pt hp => ?_) ?_ d_skip)))
  · exact ⟨false, by simp [testOf, Opd.eval, hp.1, LVal.one?], hp.2⟩
  · exact .conseq (fun _ _ h => h) (.trap (Out := one M₆) (kept _) fun _ _ h => h.2.elim) (.refl _) fun _ h => h

end

/-! ## The acceptance -/

/-- **A caller of the contract is accepted for every verified function** (B1.7, B4.3): its derivation does not read the function. -/
theorem asking_accepted {m : Mach} {F : Func Θa Empty} (hn : F.name = 1) (hV : Verified table (Ext.empty Θa) m answers F) : SafeAccepted top (Ext.empty Θa) m (asking F) := by
  have hres : (asking F).resolve 1 = some F := by
    unfold Program.resolve
    have hf : ((asking F).funs.filter fun g => decide (g.name = 1)) = [F] := by simp [asking, hn]
    rw [hf]
    exact ite_eq_left hV.formed
  have hsig : (asking F).sigs 1 = some asks := by unfold Program.sigs; rw [hres]; exact congrArg some hV.sig
  refine ⟨asking_init F, ⟨?_, fun G hG => ?_⟩, fun f K hK => ?_, fun n pt => pt = ⟨fun _ => none, none, if n = 0 then s₀ else s₁⟩, M₀, M₆, one M₆, [], ⟨⟨rfl, rfl⟩, fun n pt st' h hr => (by have hr : st' = pt.st := hr; subst hr; exact h), ?_, ?_, ?_⟩,
    asked_derived, fun _ h => by cases h; rfl, fun _ => rfl, settled_nil _⟩
  · exact .seq (.site (s := again 10 11) (g := asks) hsig (by decide) fun w hw => by rw [List.mem_singleton.1 hw]; exact .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.cond .trap .skip)))
  · rw [List.mem_singleton.1 hG]
    refine hV.sited.mono fun f g h => ?_
    obtain ⟨K, hK, rfl⟩ := Option.map_eq_some_iff.1 h
    replace hK : (if f = 1 then some answers else none) = some K := hK
    split at hK
    · subst f; cases hK; exact hsig
    · cases hK
  · replace hK : (if f = 1 then some answers else none) = some K := hK
    split at hK
    · subst f; cases hK; exact ⟨F, hres, hV⟩
    · cases hK
  · rintro n src rg md hn pt ⟨-, rfl⟩
    cases n with
    | zero =>
      cases hn
      refine ⟨prep_legal, fun o w st' hs => ⟨rfl, ?_⟩⟩
      have ho : o = .none := hs.1
      subst ho
      obtain ⟨-, -, -, rfl⟩ := succ_effect hs
      rfl
    | succ n => cases hn
  · rintro pt ⟨-, rfl⟩
    refine ⟨enter_legal, fun o w st' hs => ⟨rfl, ?_⟩⟩
    have ho : o = .none := hs.1
    subst ho
    obtain ⟨-, -, -, rfl⟩ := succ_effect hs
    have hc : Cell s₂.S 1 := by show region s₂.S 1 = [1]; decide +kernel
    have hr : Local s₂.S 1 2 1 := ⟨⟨_, rfl, rfl, rfl⟩, rfl, ⟨_, rfl, rfl, rfl, rfl, rfl, by intro l; show l ∈ [1] ↔ l ∈ region s₂.S 1; rw [show region s₂.S 1 = [1] from hc]⟩, ?_⟩
    · refine ⟨rfl, rfl, ⟨s₂_since, hr.lodged, hc, (local_grip hr hc).lent, (by decide +kernel : s₂.S.I 1 ≠ .init)⟩, ⟨⟨_, rfl, rfl, rfl, rfl, .head _⟩, fun j z hz _ ho => ?_⟩⟩
      have : j < 3 := lt_of_getElem? hz
      match j, this with
      | 0, _ => cases hz; cases ho
      | 1, _ => cases hz; cases ho
      | 2, _ => cases hz; cases ho
    · intro j z hz ho
      have : j < 3 := lt_of_getElem? hz
      match j, this with
      | 0, _ => cases hz; cases ho
      | 1, _ => cases hz; cases ho
      | 2, _ => cases hz; cases ho
  · rintro pt ⟨-, hB⟩
    exact since_exit_legal s₁_calm hB.since (by
      intro p hp j z hz _ ho
      rw [List.mem_singleton.1 hp] at ho
      have : j < 2 := lt_of_getElem? hz
      match j, this with
      | 0, _ => cases hz; cases ho
      | 1, _ => cases hz; cases ho) (by decide) (fun _ h => h.elim) fun _ => trivial

/-- **The unbounded recursion is accepted** (B4.3, B4.5.1; B4-O13, O14), on both machines. -/
theorem probe_accepted (m : Mach) : SafeAccepted top (Ext.empty Θa) m (asking probe) := asking_accepted rfl (probe_verified m)

end Ern.Corpus.ControlFlow.Recursive
