import Ern.Corpus.ControlFlowBased

/-!
# Control flow corpus: a site with every mode and a nested call (test module)

* `gives`: a function without parameter whose result is 5;
* `mixes`: a function with a parameter for each mode by value or by exclusive access: it stores the moved content in the place that it modifies, and delivers the copied one;
* `fiving`, `mixing`: their public contracts. The second one has the received contents as logical parameters;
The program that calls them from one site is in `ControlFlowTogether`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Items

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet Facts

/-! ## The functions and their contracts -/

def produces : Sig := { result := some leaf1 }
def blends : Sig := { params := [⟨.move, leaf1⟩, ⟨.copy, leaf1⟩, ⟨.modify, leaf1⟩], result := some leaf1 }

def gives : Func Θc Empty where
  name := 2
  sig := produces
  schema := { result := 11 }
  body := op1 (.write (.var 11) (num 5))

def mixes : Func Θc Empty where
  name := 1
  sig := blends
  schema := { params := [20, 21, 22], result := 23 }
  body := .seq (op1 (.readV (.var 20)) (some 30)) (.seq (op1 (.write (.var 22) (.var 30))) (.seq (op1 (.readV (.var 21)) (some 31)) (op1 (.write (.var 23) (.var 31)))))

/-- The leaves that a call can change: those that its operands and its destination designate. -/
def Touched (t : Entering) (l : Nat) : Prop := (∃ v ∈ t.args, ∃ a, v.2 = .desig a l) ∨ ∃ d ∈ t.dest, d.2 = l

/-- What the caller owes to `gives`. -/
structure Blank (t : Entering) (st : Shared) (r D : Nat) : Prop where
  args : t = ⟨[], [], some (r, D)⟩
  calm : Calm st
  idle : Idle st.S [r]
  cell : Cell st.S D
  leaf : Leaf st D none

/-- The contract of `gives`: a result of 5, and no other effect on the state of the caller. -/
def fiving : Pact Θc Empty where
  sig := produces
  Param := Unit
  pre _ _ t st := ∃ r D, Blank t st r D
  during _ _ t st h := Within st.S.P.length (Touched t) h
  halts _ _ _ _ _ _ := False
  post _ c t st _ h st' := Within st.S.P.length (Touched t) h ∧ Settled Θc st c (t.ceded produces) (Touched t) st' ∧ ∀ d ∈ t.dest, Leaf st' d.2 (some 5)

/-- What the caller owes to `mixes`, for the contents `x` and `k`: a moved source that contains `x`, a copied content `k`, a place to modify, and a blank destination, each apart from the others. -/
structure Served (t : Entering) (st : Shared) (x k a X b Y r D : Nat) (u : Option Nat) : Prop where
  args : t = ⟨[(0, .desig a X), (1, .data [k]), (2, .desig b Y)], [], some (r, D)⟩
  calm : Calm st
  idle : Idle st.S [a, b, r]
  cells : Cell st.S X ∧ Cell st.S Y ∧ Cell st.S D
  apart : X ≠ Y ∧ X ≠ D ∧ Y ≠ D
  leaves : Leaf st X (some x) ∧ Leaf st Y u ∧ Leaf st D none
  valid : x < 100 ∧ k < 100

/-- The contract of `mixes` (B4.3): its logical parameters are the received contents. After the return, the source is consumed, the modified place contains what the source contained, and the
destination contains the copied content. -/
def mixing : Pact Θc Empty where
  sig := blends
  Param := Nat × Nat
  pre v _ t st := ∃ a X b Y r D u, Served t st v.1 v.2 a X b Y r D u
  during _ _ t st h := Within st.S.P.length (Touched t) h
  halts _ _ _ _ _ _ := False
  post v c t st _ h st' := Within st.S.P.length (Touched t) h ∧ Settled Θc st c (t.ceded blends) (Touched t) st' ∧
    (∀ a X, (0, LVal.desig a X) ∈ t.args → Leaf st' X none) ∧ (∀ b Y, (2, LVal.desig b Y) ∈ t.args → Leaf st' Y (some v.1)) ∧ ∀ d ∈ t.dest, Leaf st' d.2 (some v.2)

def pacts₃ (f : Nat) : Option (Pact Θc Empty) := if f = 1 then some mixing else if f = 2 then some fiving else none
abbrev table₃ : Table Θc Empty := { pacts := pacts₃, rely := fun _ s s' => s' = s }

/-! ## The verification of `gives` -/

abbrev use₅ (c r D : Nat) (st₀ : Shared) : Engaged Θc Empty := ⟨fiving, (), c, ⟨[], [], some (r, D)⟩, st₀⟩

theorem touched₅ {r D l : Nat} : Touched ⟨[], [], some (r, D)⟩ l ↔ l = D :=
  ⟨fun h => h.elim (fun ⟨_, h, _⟩ => nomatch h) fun ⟨d, hd, h⟩ => by cases hd; exact h.symm, fun h => .inr ⟨_, rfl, h.symm⟩⟩

section
variable {st₀ st st' : Shared} {c r D : Nat} {m : Mach} {ps : List Nat} {T : Nat → Prop} {d : Demand Θc} {o : Obs} {w : Edge × Option LVal}

/-- An operation of an activation that neither derives nor releases, and does not act on its destination, keeps its result authority and its other items. -/
theorem act_step (h₀ : Calm st₀) (h : Since Θc st₀ c ps T st) (hd : Destined st.S r st₀.S.nF D) (hD : Cell st₀.S D) (hb : Leaf st D none) (hs : Succ c d st o w st') (hl : Local? d)
    (hn₁ : ∀ a p m, d ≠ .derive a p m) (hn₂ : ∀ a, d ≠ .release a) (hact : ∀ l < st₀.S.P.length, ActsOn st.S d l → T l) (hDa : ¬ ActsOn st.S d D) :
    Since Θc st₀ c ps T st' ∧ Destined st'.S r st₀.S.nF D ∧ Leaf st' D none ∧ (∀ i, Item st st₀.S.nF i → ¬ ActsOn st.S d i.p → Item st' st₀.S.nF i) ∧
      ∀ a p, Lodged st.S st₀.S.nF a p → Lodged st'.S st₀.S.nF a p := by
  have hsi := since_step (wΘ_dd _) h₀.quiet h hs hl hact (fun a p m e => absurd e (hn₁ a p m)) fun a e => absurd e (hn₂ a)
  have hf : st₀.S.nF ∈ st'.S.frames := hsi.frames.2 (.inl rfl)
  have hDc : Cell st.S D := hD.grown h.grown
  have hname : ¬ d.Names r := by cases d <;> first | exact id | exact hl.elim | exact absurd rfl (hn₁ _ _ _) | exact absurd rfl (hn₂ _)
  obtain ⟨g₁, g₂⟩ := destined_step h.calm.kernel hsi.calm.kernel hs hd hf hname fun l hl' =>
    ⟨fun p a e => by subst e; exact hl.elim, by rw [hDc.mem.1 hl']; exact hDa⟩
  exact ⟨hsi, g₁, by show st'.S.I D ≠ .init; rw [(g₂ D (hDc.mem.2 rfl)).2.1]; exact hb,
    fun i hi ha => hi.keep h.calm hsi.calm.kernel hs hl (hn₁ i.a) (hn₂ i.a) ha, fun a p hp => lodged_step h.calm.kernel hs hp hf⟩

/-- What the public condition of the O6 gives to `gives`. -/
structure Given₅ (st₀ : Shared) (c r D : Nat) : Prop where
  blank : Blank ⟨[], [], some (r, D)⟩ st₀ r D
  dest : Destined st₀.S r (st₀.S.view c).top D
  stack : st₀.S.stk c ≠ []

theorem Given₅.lt (h : Given₅ st₀ c r D) : r < st₀.S.A.length := by obtain ⟨_, ⟨z, hz, -⟩, -⟩ := h.dest.auth; exact lt_of_getElem? hz

/-- The facts of `gives`: its place of result, with its content, and its destination. -/
structure Five (st₀ : Shared) (c r D : Nat) (u : Option Nat) (st : Shared) : Prop where
  since : Since Θc st₀ c [r] (Touched ⟨[], [], some (r, D)⟩) st
  room : Item st st₀.S.nF ⟨st₀.S.A.length + 1, st₀.S.P.length + 1, .modify, [], u⟩ ∧ Lodged st.S st₀.S.nF (st₀.S.A.length + 1) (st₀.S.P.length + 1)
  dest : Destined st.S r st₀.S.nF D
  blank : Leaf st D none

def F₀ (st₀ : Shared) (c r D : Nat) (pt : Point) : Prop := pt.env 11 = some (.desig (st₀.S.A.length + 1) (st₀.S.P.length + 1)) ∧ Five st₀ c r D none pt.st ∧
  Item pt.st st₀.S.nF ⟨st₀.S.A.length + 0, st₀.S.P.length + 0, .modify, [], none⟩
def F₁ (st₀ : Shared) (c r D : Nat) (pt : Point) : Prop := pt.env 11 = some (.desig (st₀.S.A.length + 1) (st₀.S.P.length + 1)) ∧ Five st₀ c r D none pt.st
def F₂ (st₀ : Shared) (c r D : Nat) (pt : Point) : Prop := Five st₀ c r D (some 5) pt.st

theorem gives_codes (hG : Given₅ st₀ c r D) : Derives (uses pacts₃ (use₅ c r D st₀)) (Ext.empty Θc) m c (F₀ st₀ c r D)
    (.run (gives.code st₀.S.A.length st₀.S.P.length ⟨[], [], some (r, D)⟩)) (one (F₂ st₀ c r D)) [] := by
  have hrl := hG.lt
  have hDl := hG.blank.cell.lt
  have hc₀ := hG.blank.calm
  refine d_seq (d_seq (B := F₁ st₀ c r D) (u_op (Rs := [[]]) (fun _ => .rfl) fun pt ⟨h11, hF, hp⟩ => ?_) d_skip) (d_block (u_op (Rs := [[]]) (fun _ => .rfl) fun pt ⟨h11, hF⟩ => ?_))
  · have hsi := hF.since
    have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
    have hac : ∀ l, ActsOn pt.st.S (.write st₀.S.A.length st₀.S.P.length [0] : Demand Θc) l → l = st₀.S.P.length := fun l ha => hp.cell.mem.1 ha
    have hact : ∀ l < st₀.S.P.length, ActsOn pt.st.S (.write st₀.S.A.length st₀.S.P.length [0] : Demand Θc) l → Touched ⟨[], [], some (r, D)⟩ l := fun l hl ha => by have := hac l ha; omega
    refine ⟨_, rfl, hp.write rfl rfl hsi.calm hsi.top hf (by decide), hact, fun t ht => ?_, fun o w st' _ hs => ?_⟩
    · cases ht
      exact hp.uses rfl hsi.calm hsi.top (.inr rfl) rfl (by show st₀.S.A.length + 0 ≠ r; omega) fun d hd => by cases hd; exact fun h => h.elim id id
    · obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := act_step hc₀ hsi hF.dest hG.blank.cell hF.blank hs trivial nofun nofun hact fun ha => by have := hac D ha; omega
      obtain ⟨rfl, -⟩ := hp.written hsi.calm hs
      exact ⟨rfl, h11, g₁, ⟨g₄ _ hF.room.1 fun ha => by have := hac _ ha; simp only at this; omega, g₅ _ _ hF.room.2⟩, g₂, g₃⟩
  · have hsi := hF.since
    have hp := hF.room.1
    have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
    have hreq : (Head.write (.var 11) (num 5) : Head Θc Empty).request pt.env = some (.core (.write (st₀.S.A.length + 1) (st₀.S.P.length + 1) [5])) := by
      simp [Head.request, Opd.eval, h11, LVal.desig?, LVal.data?]
    have hac : ∀ l, ActsOn pt.st.S (.write (st₀.S.A.length + 1) (st₀.S.P.length + 1) [5] : Demand Θc) l → l = st₀.S.P.length + 1 := fun l ha => hp.cell.mem.1 ha
    have hact : ∀ l < st₀.S.P.length, ActsOn pt.st.S (.write (st₀.S.A.length + 1) (st₀.S.P.length + 1) [5] : Demand Θc) l → Touched ⟨[], [], some (r, D)⟩ l := fun l hl ha => by
      have := hac l ha; omega
    refine ⟨_, hreq, hp.write rfl rfl hsi.calm hsi.top hf (by decide), hact, fun t ht => ?_, fun o w st' _ hs => ?_⟩
    · cases ht
      exact hp.uses (m' := .modify) rfl hsi.calm hsi.top (.inr rfl) (by show (Head.write (.var 11) (num 5) : Head Θc Empty).needs pt.env = _; simp [Head.needs, Opd.eval, h11, LVal.desig?]) (by show st₀.S.A.length + 1 ≠ r; omega) fun d hd => by
        cases hreq.symm.trans hd; exact fun h => h.elim id id
    · obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := act_step hc₀ hsi hF.dest hG.blank.cell hF.blank hs trivial nofun nofun hact fun ha => by have := hac D ha; omega
      obtain ⟨rfl, hp'⟩ := hp.written hsi.calm hs
      exact ⟨rfl, g₁, ⟨hp', g₅ _ _ hF.room.2⟩, g₂, g₃⟩

/-- `gives` is verified against its contract. -/
theorem gives_verified (m : Mach) : Verified table₃ (Ext.empty Θc) m fiving gives := by
  refine ⟨rfl, by decide, .op .skip .skip, nofun, fun c lam t st had hpre _ hk => ?_⟩
  obtain ⟨r, D, hB⟩ := hpre
  obtain rfl := hB.args
  have hG : Given₅ st c r D := ⟨hB, had.result _ rfl, had.check.callerLive⟩
  have hDl := hB.cell.lt
  refine ⟨uses pacts₃ (use₅ c r D st), F₀ st c r D, one (F₂ st c r D), [], ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => h, gives_codes hG, settled_nil _, fun _ => rfl, fun o w st' _ hs => ?_, ?_, fun L h hm hd => hd h hm,
    fun L h hm hd => hd h hm, fun _ _ _ _ ht => absurd ht (Crew.mayTrap_bare fun _ => rfl), fun d hd k Rs pt hg => hg d hd, fun B hB' h pt hp _ => ?_⟩
  · replace hs : Succ c (.enter [r] gives.frame : Demand Θc) st o w st' := hs
    obtain ⟨g₁, g₂, -⟩ := enters (T := Touched ⟨[], [], some (r, D)⟩) (F := gives) (by decide) (n := 2) rfl rfl (by decide) hB.calm hs
    obtain ⟨i₁, i₂⟩ := (since_enter (wΘ_dd _) hB.calm hs).cells D hDl hB.cell.leaf (hG.dest.usable hk).1 id
    refine ⟨⟨_, rfl, Within.snoc .nil fun _ _ ha => ha.elim⟩, rfl, ⟨g₁, g₂ 1 (by decide), destined_enter hk hs (.head _) hG.dest, ?_⟩, (g₂ 0 (by decide)).1⟩
    show st'.S.I D ≠ .init
    rw [i₁]; exact hB.leaf
  · rintro B L pt ⟨⟨h, rfl, hh⟩, -⟩ h' hm
    cases List.mem_singleton.1 hm; exact hh
  · cases hB'
    obtain ⟨⟨h₁, he, hh⟩, hF⟩ := hp
    cases he
    have hF : Five st c r D (some 5) pt.st := hF
    obtain ⟨g₁, g₂, g₃⟩ := delivers hB.calm hF.since hF.room.1 rfl rfl rfl hF.room.2 (by show st.S.P.length ≤ st.S.P.length + 1; omega) hF.dest hB.cell hF.blank (touched₅.2 rfl)
    refine ⟨g₁, fun pt => Since Θc st c [r] (Touched ⟨[], [], some (r, D)⟩) pt.st ∧ Leaf pt.st D (some 5), kept _, fun o w st' _ hs => ?_, ?_⟩
    · obtain ⟨k₁, k₂, -⟩ := g₃ o w st' hs
      exact ⟨⟨_, rfl, Within.snoc hh g₂⟩, k₁, k₂⟩
    · rintro h' pt' ⟨⟨h₂, he, hh'⟩, hsi, hl⟩ hpc
      cases he
      obtain ⟨k₁, k₂⟩ := leaves hB.calm hsi hB.idle hG.stack
      refine ⟨k₁, fun o w st' hs => ?_⟩
      obtain ⟨k₃, k₄⟩ := k₂ o w st' hs
      refine ⟨.returned, rfl, ?_, k₃.settles undue (hpc.op hs)⟩
      exact ⟨Within.snoc hh' fun _ _ ha => ha.elim, k₃, fun d hd => by cases hd; exact k₄ D _ hB.cell (hG.dest.usable hk).1 hl⟩

/-! ## The verification of `mixes` -/

abbrev useₘ (c x k a X b Y r D : Nat) (st₀ : Shared) : Engaged Θc Empty := ⟨mixing, (x, k), c, ⟨[(0, .desig a X), (1, .data [k]), (2, .desig b Y)], [], some (r, D)⟩, st₀⟩

section
variable {x k a X b Y : Nat} {u u₁ u₂ u₃ uX uY : Option Nat}

theorem touchedₘ {l : Nat} : Touched ⟨[(0, .desig a X), (1, .data [k]), (2, .desig b Y)], [], some (r, D)⟩ l ↔ l = X ∨ l = Y ∨ l = D := by
  constructor
  · rintro (⟨v, hv, a', h⟩ | ⟨d, hd, h⟩)
    · simp at hv
      rcases hv with rfl | rfl | rfl <;> cases h
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · cases hd; exact .inr (.inr h.symm)
  · rintro (rfl | rfl | rfl)
    · exact .inl ⟨_, .head _, _, rfl⟩
    · exact .inl ⟨_, .tail _ (.tail _ (.head _)), _, rfl⟩
    · exact .inr ⟨_, rfl, rfl⟩

/-- What the public condition of the O6 gives to `mixes`. -/
structure Givenₘ (st₀ : Shared) (c x k a X b Y r D : Nat) (u : Option Nat) : Prop where
  served : Served ⟨[(0, .desig a X), (1, .data [k]), (2, .desig b Y)], [], some (r, D)⟩ st₀ x k a X b Y r D u
  source : Item st₀ (st₀.S.view c).top ⟨a, X, .modify, [], some x⟩
  place : Item st₀ (st₀.S.view c).top ⟨b, Y, .modify, [], u⟩
  dest : Destined st₀.S r (st₀.S.view c).top D
  stack : st₀.S.stk c ≠ []

theorem Givenₘ.lt (h : Givenₘ st₀ c x k a X b Y r D u) : a < st₀.S.A.length ∧ b < st₀.S.A.length ∧ r < st₀.S.A.length ∧ X < st₀.S.P.length ∧ Y < st₀.S.P.length ∧ D < st₀.S.P.length ∧
    a ≠ r ∧ b ≠ r := by
  obtain ⟨y, hy, -, -, -, yX⟩ := h.source.lent.get
  obtain ⟨y', hy', -, -, -, yY⟩ := h.place.lent.get
  obtain ⟨ls, ⟨z, hz, -, -, -, -, zl⟩, hls⟩ := h.dest.auth
  have hD : ∀ l, l ∈ z.footprint → l = D := fun l hl => h.served.cells.2.2.mem.1 ((hls l).1 (zl ▸ hl))
  refine ⟨lt_of_getElem? hy, lt_of_getElem? hy', lt_of_getElem? hz, h.served.cells.1.lt, h.served.cells.2.1.lt, h.served.cells.2.2.lt, fun e => ?_, fun e => ?_⟩
  · subst e; cases hy.symm.trans hz; exact h.served.apart.2.1 (hD X yX)
  · subst e; cases hy'.symm.trans hz; exact h.served.apart.2.2 (hD Y yY)

/-- The facts of `mixes`: its bindings, its places with their contents, the yielded source and place, and its destination. -/
structure Mix (st₀ : Shared) (c x k a X b Y r D : Nat) (u₁ u₂ u₃ uX uY : Option Nat) (pt : Point) : Prop where
  names : pt.env 20 = some (.desig (st₀.S.A.length + 1) (st₀.S.P.length + 1)) ∧ pt.env 21 = some (.desig (st₀.S.A.length + 2) (st₀.S.P.length + 2)) ∧ pt.env 22 = some (.desig b Y) ∧
    pt.env 23 = some (.desig (st₀.S.A.length + 3) (st₀.S.P.length + 3))
  since : Since Θc st₀ c [a, b, r] (Touched ⟨[(0, .desig a X), (1, .data [k]), (2, .desig b Y)], [], some (r, D)⟩) pt.st
  one : Item pt.st st₀.S.nF ⟨st₀.S.A.length + 1, st₀.S.P.length + 1, .modify, [], u₁⟩
  two : Item pt.st st₀.S.nF ⟨st₀.S.A.length + 2, st₀.S.P.length + 2, .modify, [], u₂⟩
  three : Item pt.st st₀.S.nF ⟨st₀.S.A.length + 3, st₀.S.P.length + 3, .modify, [], u₃⟩
  source : Item pt.st st₀.S.nF ⟨a, X, .modify, [], uX⟩
  place : Item pt.st st₀.S.nF ⟨b, Y, .modify, [], uY⟩
  room : Lodged pt.st.S st₀.S.nF (st₀.S.A.length + 3) (st₀.S.P.length + 3)
  dest : Destined pt.st.S r st₀.S.nF D
  blank : Leaf pt.st D none

end

/-- An operation on the leaves of `mixes`: what it does not act on is as before. -/
theorem Mix.act {pt : Point} (hG : Givenₘ st₀ c x k a X b Y r D u) (h : Mix st₀ c x k a X b Y r D u₁ u₂ u₃ uX uY pt) (hs : Succ c d pt.st o w st') (hl : Local? d)
    (hn₁ : ∀ a p m, d ≠ .derive a p m) (hn₂ : ∀ a, d ≠ .release a) (hact : ∀ l < st₀.S.P.length, ActsOn pt.st.S d l → l = X ∨ l = Y) {v₁ v₂ v₃ vX vY : Option Nat}
    (h₁ : (¬ ActsOn pt.st.S d (st₀.S.P.length + 1) ∧ v₁ = u₁) ∨ Item st' st₀.S.nF ⟨st₀.S.A.length + 1, st₀.S.P.length + 1, .modify, [], v₁⟩)
    (h₂ : (¬ ActsOn pt.st.S d (st₀.S.P.length + 2) ∧ v₂ = u₂) ∨ Item st' st₀.S.nF ⟨st₀.S.A.length + 2, st₀.S.P.length + 2, .modify, [], v₂⟩)
    (h₃ : (¬ ActsOn pt.st.S d (st₀.S.P.length + 3) ∧ v₃ = u₃) ∨ Item st' st₀.S.nF ⟨st₀.S.A.length + 3, st₀.S.P.length + 3, .modify, [], v₃⟩)
    (hX : (¬ ActsOn pt.st.S d X ∧ vX = uX) ∨ Item st' st₀.S.nF ⟨a, X, .modify, [], vX⟩) (hY : (¬ ActsOn pt.st.S d Y ∧ vY = uY) ∨ Item st' st₀.S.nF ⟨b, Y, .modify, [], vY⟩)
    {pay : Option LVal} : Mix st₀ c x k a X b Y r D v₁ v₂ v₃ vX vY ⟨pt.env, pay, st'⟩ := by
  have hS := hG.served
  have hD : ¬ ActsOn pt.st.S d D := fun ha => (hact D hG.lt.2.2.2.2.2.1 ha).elim (fun e => hS.apart.2.1 e.symm) fun e => hS.apart.2.2 e.symm
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := act_step hS.calm h.since h.dest hS.cells.2.2 h.blank hs hl hn₁ hn₂ (fun l hl' ha => touchedₘ.2 ((hact l hl' ha).imp_right .inl)) hD
  have pick : ∀ {a p : Nat} {u v : Option Nat}, Item pt.st st₀.S.nF ⟨a, p, .modify, [], u⟩ → (¬ ActsOn pt.st.S d p ∧ v = u) ∨ Item st' st₀.S.nF ⟨a, p, .modify, [], v⟩ →
      Item st' st₀.S.nF ⟨a, p, .modify, [], v⟩ := fun hi hc => hc.elim (fun ⟨ha, e⟩ => e ▸ g₄ _ hi ha) id
  exact ⟨h.names, g₁, pick h.one h₁, pick h.two h₂, pick h.three h₃, pick h.source hX, pick h.place hY, g₅ _ _ h.room, g₂, g₃⟩

/-- The write of `v` in an item of `mixes`. -/
theorem mix_puts {A B : Point → Prop} {e e' : Opd} {i : Point → It} {v : Nat} (hv : v < 100)
    (H : ∀ pt, A pt → e.eval pt.env = some (.desig (i pt).a (i pt).p) ∧ e'.eval pt.env = some (.data [v]) ∧ (i pt).L = [] ∧ (i pt).m = .modify ∧ Item pt.st st₀.S.nF (i pt) ∧ (i pt).a ≠ r ∧
      Since Θc st₀ c [a, b, r] (Touched ⟨[(0, .desig a X), (1, .data [k]), (2, .desig b Y)], [], some (r, D)⟩) pt.st ∧ (∀ l < st₀.S.P.length, l = (i pt).p → l = X ∨ l = Y) ∧
      ∀ o w st', Succ c (.write (i pt).a (i pt).p [v] : Demand Θc) pt.st o w st' → Item st' st₀.S.nF { i pt with u := some v } → B ⟨pt.env, pt.pay, st'⟩) :
    Derives (uses pacts₃ (useₘ c x k a X b Y r D st₀)) (Ext.empty Θc) m c A (.run (op1 (.write e e'))) (one B) [] := by
  refine u_op (Rs := [[]]) (fun _ => .rfl) fun pt hp => ?_
  obtain ⟨he, he', hL, hm, hi, hr, hsi, hold, hB⟩ := H pt hp
  have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
  have hreq : (Head.write e e' : Head Θc Empty).request pt.env = some (.core (.write (i pt).a (i pt).p [v])) := by
    show ((e.eval pt.env).bind LVal.desig?).bind _ = _
    rw [he]; show ((e'.eval pt.env).bind LVal.data?).map _ = _
    rw [he']; rfl
  refine ⟨_, hreq, hi.write hL hm hsi.calm hsi.top hf hv, fun l hl ha => touchedₘ.2 ((hold l hl (hi.cell.mem.1 ha)).imp_right .inl), fun t ht => ?_, fun o w st' _ hs => ?_⟩
  · cases ht
    exact hi.uses (m' := .modify) hL hsi.calm hsi.top (.inr hm) (by show ((e.eval pt.env).bind LVal.desig?).map _ = _; rw [he]; rfl) hr fun d hd => by
      cases hreq.symm.trans hd; exact fun h => h.elim id id
  · obtain ⟨rfl, hi'⟩ := hi.written hsi.calm hs
    exact ⟨rfl, hB o _ st' hs hi'⟩

/-- The read of an item of `mixes`. -/
theorem mix_looks {A B : Point → Prop} {y : Nat} {n : Nat} {i : It} {v : Nat} (hv : v < 100) (hL : i.L = []) (hu : i.u = some v)
    (H : ∀ pt, A pt → pt.env n = some (.desig i.a i.p) ∧ Item pt.st st₀.S.nF i ∧ i.a ≠ r ∧
      Since Θc st₀ c [a, b, r] (Touched ⟨[(0, .desig a X), (1, .data [k]), (2, .desig b Y)], [], some (r, D)⟩) pt.st ∧ B ⟨bind pt.env (some y) (some (.data [v])), pt.pay, pt.st⟩) :
    Derives (uses pacts₃ (useₘ c x k a X b Y r D st₀)) (Ext.empty Θc) m c A (.run (op1 (.readV (.var n)) (some y))) (one B) [] := by
  refine u_op (Rs := [[]]) (fun _ => .rfl) fun pt hp => ?_
  obtain ⟨he, hi, hr, hsi, hB⟩ := H pt hp
  have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
  have hreq : (Head.readV (.var n) : Head Θc Empty).request pt.env = some (.core (.readV i.a i.p)) := by simp [Head.request, Opd.eval, he, LVal.desig?]
  refine ⟨_, hreq, hi.read hL hsi.calm hsi.top hf hu hv, fun l hl ha => ha.elim, fun t ht => ?_, fun o w st' ho hs => ?_⟩
  · cases ht
    exact hi.uses (m' := .observe) hL hsi.calm hsi.top (.inl rfl) (by show (Head.readV (.var n) : Head Θc Empty).needs pt.env = _; simp [Head.needs, Opd.eval, he, LVal.desig?]) hr fun d hd => by
      cases hreq.symm.trans hd; exact fun h => h.elim id id
  · obtain ⟨rfl, rfl⟩ := hi.seen hu ho hs
    exact ⟨rfl, hB⟩

/-- The bindings that a read adds do not touch those of the function. -/
theorem Mix.names' {pt : Point} (h : Mix st₀ c x k a X b Y r D u₁ u₂ u₃ uX uY pt) {n : Nat} (hn : n = 30 ∨ n = 31) (v : LVal) :
    Mix st₀ c x k a X b Y r D u₁ u₂ u₃ uX uY ⟨bind pt.env (some n) (some v), pt.pay, pt.st⟩ := by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩ := h
  refine ⟨?_, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩
  rcases hn with rfl | rfl <;> exact ⟨h₁, h₂, h₃, h₄⟩

/-- **The code of `mixes`** (B4.4.1; B4.5.1–3): the provider, the O4 of the moved operand to its local, the O10 of the copied one, then the body. -/
theorem mixes_codes (hG : Givenₘ st₀ c x k a X b Y r D u) : Derives (uses pacts₃ (useₘ c x k a X b Y r D st₀)) (Ext.empty Θc) m c
    (fun pt => Mix st₀ c x k a X b Y r D none none none (some x) u pt ∧ Item pt.st st₀.S.nF ⟨st₀.S.A.length + 0, st₀.S.P.length + 0, .modify, [], none⟩)
    (.run (mixes.code st₀.S.A.length st₀.S.P.length ⟨[(0, .desig a X), (1, .data [k]), (2, .desig b Y)], [], some (r, D)⟩))
    (one (Mix st₀ c x k a X b Y r D (some x) (some k) (some k) none (some x))) [] := by
  obtain ⟨la, lb, lr, lX, lY, lD, har, hbr⟩ := hG.lt
  have hS := hG.served
  obtain ⟨hx, hk⟩ := hS.valid
  have wr : ∀ {S : SC} {a p v l : Nat}, Cell S p → ActsOn S (.write a p [v] : Demand Θc) l → l = p := fun hc ha => hc.mem.1 ha
  refine d_seq (d_seq (B := Mix st₀ c x k a X b Y r D none none none (some x) u)
      (mix_puts (v := 0) (i := fun _ => ⟨st₀.S.A.length + 0, st₀.S.P.length + 0, .modify, [], none⟩) (by decide) fun pt ⟨hM, hp⟩ => ⟨rfl, rfl, rfl, rfl, hp, by show st₀.S.A.length + 0 ≠ r; omega, hM.since,
        fun l hl e => by simp only at e; omega, fun o w st' hs hi' => ?_⟩)
      (d_seq (B := Mix st₀ c x k a X b Y r D (some x) none none none u) (u_op (Rs := [[], []]) (fun _ => .rfl) fun pt hM => ?_)
        (d_seq (B := Mix st₀ c x k a X b Y r D (some x) (some k) none none u) (mix_puts (v := k) (i := fun _ => ⟨st₀.S.A.length + 2, st₀.S.P.length + 2, .modify, [], none⟩) hk
          fun pt hM => ⟨rfl, rfl, rfl, rfl, hM.two, by show st₀.S.A.length + 2 ≠ r; omega, hM.since, fun l hl e => by simp only at e; omega, fun o w st' hs hi' => ?_⟩) (d_seq d_skip d_skip))))
    (d_block (d_seq (B := fun pt => Mix st₀ c x k a X b Y r D (some x) (some k) none none u pt ∧ pt.env 30 = some (.data [x]))
      (mix_looks (y := 30) (n := 20) (i := ⟨st₀.S.A.length + 1, st₀.S.P.length + 1, .modify, [], some x⟩) (v := x) hx rfl rfl
        fun pt hM => ⟨hM.names.1, hM.one, by show st₀.S.A.length + 1 ≠ r; omega, hM.since, hM.names' (.inl rfl) _, rfl⟩)
      (d_seq (B := Mix st₀ c x k a X b Y r D (some x) (some k) none none (some x)) (mix_puts (v := x) (i := fun _ => ⟨b, Y, .modify, [], u⟩) hx
          fun pt ⟨hM, h30⟩ => ⟨hM.names.2.2.1, h30, rfl, rfl, hM.place, hbr, hM.since, fun l _ e => .inr e, fun o w st' hs hi' => ?_⟩)
        (d_seq (B := fun pt => Mix st₀ c x k a X b Y r D (some x) (some k) none none (some x) pt ∧ pt.env 31 = some (.data [k]))
          (mix_looks (y := 31) (n := 21) (i := ⟨st₀.S.A.length + 2, st₀.S.P.length + 2, .modify, [], some k⟩) (v := k) hk rfl rfl
            fun pt hM => ⟨hM.names.2.1, hM.two, by show st₀.S.A.length + 2 ≠ r; omega, hM.since, hM.names' (.inr rfl) _, rfl⟩)
          (mix_puts (v := k) (i := fun _ => ⟨st₀.S.A.length + 3, st₀.S.P.length + 3, .modify, [], none⟩) hk
            fun pt ⟨hM, h31⟩ => ⟨hM.names.2.2.2, h31, rfl, rfl, hM.three, by show st₀.S.A.length + 3 ≠ r; omega, hM.since, fun l hl e => by simp only at e; omega, fun o w st' hs hi' => ?_⟩)))))
  · have ac := fun l => wr (l := l) (a := st₀.S.A.length + 0) (v := 0) hp.cell
    exact hM.act hG hs trivial nofun nofun (fun l hl ha => by have := ac l ha; simp only at this; omega) (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩)
      (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩) (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩)
      (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩) (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩)
  · -- the O4 of the moved operand
    have hsi := hM.since
    have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
    have ac : ∀ l, ActsOn pt.st.S (.transfer a X (st₀.S.A.length + 1) (st₀.S.P.length + 1) : Demand Θc) l → l = X ∨ l = st₀.S.P.length + 1 := fun l ha =>
      ha.imp hM.source.cell.mem.1 hM.one.cell.mem.1
    refine ⟨_, rfl, hM.source.move hM.one rfl rfl rfl rfl hsi.calm hsi.top hf rfl rfl, fun l hl ha => touchedₘ.2 ((ac l ha).elim .inl fun e => by have hl : l < st₀.S.P.length := hl; omega), fun t ht => ?_, fun o w st' _ hs => ?_⟩
    · cases ht
      exact hM.source.usesBoth hM.one rfl rfl rfl rfl hsi.calm hsi.top rfl ⟨har, by show st₀.S.A.length + 1 ≠ r; omega⟩ fun d hd => by cases hd; exact fun h => h.elim id id
    · obtain ⟨rfl, i₁, i₂⟩ := hM.source.moved hM.one hsi.calm rfl (by show X ≠ st₀.S.P.length + 1; omega) hs
      exact ⟨rfl, hM.act hG hs trivial nofun nofun (fun l hl ha => .inl ((ac l ha).elim id fun e => by omega)) (.inr i₂)
        (.inl ⟨fun ha => by have := ac _ ha; omega, rfl⟩) (.inl ⟨fun ha => by have := ac _ ha; omega, rfl⟩) (.inr i₁) (.inl ⟨fun ha => by have := ac _ ha; have := hS.apart.1; omega, rfl⟩)⟩
  · have ac := fun l => wr (l := l) (a := st₀.S.A.length + 2) (v := k) hM.two.cell
    exact hM.act hG hs trivial nofun nofun (fun l hl ha => by have := ac l ha; simp only at this; omega) (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩)
      (.inr hi') (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩)
      (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩) (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩)
  · have ac := fun l => wr (l := l) (a := b) (v := x) hM.place.cell
    exact hM.act hG hs trivial nofun nofun (fun l hl ha => .inr (ac l ha)) (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩)
      (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩) (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩)
      (.inl ⟨fun ha => hS.apart.1 (ac _ ha), rfl⟩) (.inr hi')
  · have ac := fun l => wr (l := l) (a := st₀.S.A.length + 3) (v := k) hM.three.cell
    exact hM.act hG hs trivial nofun nofun (fun l hl ha => by have := ac l ha; simp only at this; omega) (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩)
      (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩) (.inr hi')
      (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩) (.inl ⟨fun ha => by have := ac _ ha; simp only at this; omega, rfl⟩)

end

/-- **`mixes` is verified against its contract** (B4.5.2, B4.6.1; B4-O04, O13), for every state and every received contents that the contract admits. -/
theorem mixes_verified (m : Mach) : Verified table₃ (Ext.empty Θc) m mixing mixes := by
  refine ⟨rfl, by decide, .seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.op .skip .skip))), nofun, fun c lam t st had hpre _ hk => ?_⟩
  obtain ⟨a, X, b, Y, r, D, u, hS⟩ := hpre
  obtain ⟨x, k⟩ := lam
  obtain rfl := hS.args
  have grip : ∀ {a' p : Nat} {u : Option Nat}, ReborrowBinding.Holds st.S c ⟨a', p, .modify, some leaf1⟩ → (∀ (j : Nat) (z : Authority), st.S.A[j]? = some z → z.active = true → z.origin ≠ some a') →
      Cell st.S p → Leaf st p u → Item st (st.S.view c).top ⟨a', p, .modify, [], u⟩ := fun {a' p u} h hi hc hl => by
    obtain ⟨⟨ls, ⟨y, hy, ya, yo, yh, ym, yl⟩, hls⟩, -, -⟩ := h
    have hg : Grip st.S (st.S.view c).top a' .modify p := ⟨⟨y, hy, ya, ym, yh, by rw [yl]; exact (hls p).2 (hc.mem.2 rfl)⟩, hi⟩
    exact ⟨hg.lent, hc, hl⟩
  have hG : Givenₘ st c x k a X b Y r D u := ⟨hS, grip (had.bindings ⟨a, X, .modify, some leaf1⟩ (.head _)) (hS.idle a (.head _)) hS.cells.1 hS.leaves.1,
    grip (had.bindings ⟨b, Y, .modify, some leaf1⟩ (.tail _ (.head _))) (hS.idle b (.tail _ (.head _))) hS.cells.2.1 hS.leaves.2.1, had.result _ rfl, had.check.callerLive⟩
  obtain ⟨la, lb, lr, lX, lY, lD, har, hbr⟩ := hG.lt
  have hc₀ := hS.calm
  have uX := Lent.usable hG.source.lent hk hS.cells.1
  have uY := Lent.usable hG.place.lent hk hS.cells.2.1
  have uD := (hG.dest.usable hk).1
  refine ⟨uses pacts₃ (useₘ c x k a X b Y r D st), _, one (Mix st c x k a X b Y r D (some x) (some k) (some k) none (some x)), [], ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => h, mixes_codes hG, settled_nil _, fun _ => rfl,
    fun o w st' _ hs => ?_, ?_, fun L h hm hd => hd h hm, fun L h hm hd => hd h hm, fun _ _ _ _ ht => absurd ht (Crew.mayTrap_bare fun _ => rfl), fun d hd k Rs pt hg => hg d hd, fun B hB' h pt hp _ => ?_⟩
  · replace hs : Succ c (.enter [a, b, r] mixes.frame : Demand Θc) st o w st' := hs
    obtain ⟨g₁, g₂, g₃⟩ := enters (T := Touched ⟨[(0, .desig a X), (1, .data [k]), (2, .desig b Y)], [], some (r, D)⟩) (F := mixes) (by decide) (n := 4) rfl rfl (by decide) hc₀ hs
    obtain ⟨i₁, -⟩ := (since_enter (wΘ_dd _) hc₀ hs).cells D lD hS.cells.2.2.leaf uD id
    refine ⟨⟨_, rfl, Within.snoc .nil fun _ _ ha => ha.elim⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, g₁, (g₂ 1 (by decide)).1, (g₂ 2 (by decide)).1, (g₂ 3 (by decide)).1, g₃ _ _ hG.source rfl (.head _),
      g₃ _ _ hG.place rfl (.tail _ (.head _)), (g₂ 3 (by decide)).2, destined_enter hk hs (.tail _ (.tail _ (.head _))) hG.dest, ?_⟩, (g₂ 0 (by decide)).1⟩
    show st'.S.I D ≠ .init
    rw [i₁]; exact hS.leaves.2.2
  · rintro B L pt ⟨⟨h, rfl, hh⟩, -⟩ h' hm
    cases List.mem_singleton.1 hm; exact hh
  · cases hB'
    obtain ⟨⟨h₁, he, hh⟩, hM⟩ := hp
    cases he
    have hM : Mix st c x k a X b Y r D (some x) (some k) (some k) none (some x) pt := hM
    obtain ⟨g₁, g₂, g₃⟩ := delivers hc₀ hM.since hM.three rfl rfl rfl hM.room (by show st.S.P.length ≤ st.S.P.length + 3; omega) hM.dest hS.cells.2.2 hM.blank (touchedₘ.2 (.inr (.inr rfl)))
    refine ⟨g₁, fun pt => Since Θc st c [a, b, r] (Touched ⟨[(0, .desig a X), (1, .data [k]), (2, .desig b Y)], [], some (r, D)⟩) pt.st ∧ Leaf pt.st D (some k) ∧ Leaf pt.st X none ∧
      Leaf pt.st Y (some x), kept _, fun o w st' _ hs => ?_, ?_⟩
    · obtain ⟨k₁, k₂, k₃⟩ := g₃ o w st' hs
      exact ⟨⟨_, rfl, Within.snoc hh g₂⟩, k₁, k₂, k₃ X _ hS.apart.2.1 (by show X ≠ st.S.P.length + 3; omega) hM.source.cell (Lent.usable hM.source.lent hM.since.calm.kernel hM.source.cell) hM.source.leaf,
        k₃ Y _ hS.apart.2.2 (by show Y ≠ st.S.P.length + 3; omega) hM.place.cell (Lent.usable hM.place.lent hM.since.calm.kernel hM.place.cell) hM.place.leaf⟩
    · rintro h' pt' ⟨⟨h₂, he, hh'⟩, hsi, lfD, lfX, lfY⟩ hpc
      cases he
      obtain ⟨k₁, k₂⟩ := leaves hc₀ hsi hS.idle hG.stack
      refine ⟨k₁, fun o w st' hs => ?_⟩
      obtain ⟨k₃, k₄⟩ := k₂ o w st' hs
      refine ⟨.returned, rfl, ?_, k₃.settles undue (hpc.op hs)⟩
      refine ⟨Within.snoc hh' fun _ _ ha => ha.elim, k₃, fun a' X' hm => ?_, fun b' Y' hm => ?_, fun d hd => by cases hd; exact k₄ D _ hS.cells.2.2 uD lfD⟩
      · simp at hm; obtain ⟨-, rfl⟩ := hm; exact k₄ _ _ hS.cells.1 uX lfX
      · simp at hm; obtain ⟨-, rfl⟩ := hm; exact k₄ _ _ hS.cells.2.1 uY lfY

end Ern.Corpus.ControlFlow.Items
