import Ern.Corpus.ControlFlowQuiet
import Ern.Corpus.ControlFlowBase
import Ern.ControlFlow.Substitution

/-!
# Control flow corpus: a verified recursion with a result (test module)

* `probe`: a function that observes a shared Atomic leaf through an `ObserveAccess` parameter. For a nonzero value it reborrows the leaf and calls itself, with its own place of
  result as the destination; for zero it writes 7 there. It delivers what this place holds;
* `answers`: its public contract. It names the parameter and the destination only, and says what an activation does on every prefix, that it never stops, and what it
  leaves when it returns;
* `probe_verified`: the verification, for every state that the contract admits, on both machines. The nested call is judged against the contract.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Recursive

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet

/-! ## The function and its contract -/

/-- The leaf 0 is Atomic and shared, the others are ordinary. -/
abbrev Θa : Contracts := wΘ [0]
abbrev op1 (h : Head Θa Empty) (x : Option Nat := none) : Plan Θa Empty := .op h x .skip .skip
abbrev leaf1 : UnitShape := [(none, 0)]
abbrev num (n : Nat) : Opd := .lit (.data [n])

/-- One parameter that observes a leaf, and a result of one leaf. -/
def asks : Sig := { params := [⟨.observe, leaf1⟩], result := some leaf1 }

/-- The site that calls the function 1 on the leaf named `x`, with the destination named `y`. -/
def again (x y : Nat) : Site Θa Empty where
  fn := 1
  args := [{ param := 0, opd := .var x, held := 13, taken := 14 }]
  dest := some ⟨.var y, 15⟩

/-- The recursive function: 10 names its parameter, 11 the place of its result, 12 the observed value. -/
def probe : Func Θa Empty where
  name := 1
  sig := asks
  schema := { params := [10], result := 11, ret := 9 }
  body := .seq (op1 (.observe (.var 10) .acquire) (some 12)) (.cond (.var 12) ((again 10 11).plan asks) (op1 (.write (.var 11) (num 7))))

/-- What the caller owes before the O6 (B4.3), on the received designations and the public state: a calm state, an initialized Atomic leaf, a distinct ordinary destination that is not
initialized, and yielded authorities that are the origin of no active one. -/
structure Asked (c : Nat) (t : Entering) (st : Shared) (b x r D : Nat) : Prop where
  args : t = ⟨[(0, .desig b x)], [], some (r, D)⟩
  calm : Calm st
  idle : Idle st.S [b, r]
  observed : Cell st.S x
  target : Cell st.S D
  init : st.S.I x = .init
  atomic : x = 0
  plain : D ≠ 0
  blank : st.S.I D ≠ .init

/-- Each operation of the history acts on no old leaf but `D`: the callee makes no other effect on what its caller can see, whether it returns or not (B4.3, "Prefix effects"). -/
def Confined (n D : Nat) (h : Past Θa Empty) : Prop := ∀ r ∈ h, ∀ d o, r.demand = some (d, o) → ∀ l < n, ActsOn r.pre.S d l → l = D

/-- **The public contract** (B4.3): no logical parameter; the precondition `Asked`; every prefix is confined to the destination, the complete history too; no stop is permitted; after the return the
effect on the state of the caller is `Settled`, and the destination holds 7. -/
def answers : Pact Θa Empty where
  sig := asks
  Param := Unit
  pre _ c t st := ∃ b x r D, Asked c t st b x r D
  during _ _ t st h := ∀ d ∈ t.dest, Confined st.S.P.length d.2 h
  halts _ _ _ _ _ _ := False
  post _ c t st _ h st' := ∀ d ∈ t.dest, Confined st.S.P.length d.2 h ∧ Settled Θa st c (t.ceded asks) (· = d.2) st' ∧ st'.S.I d.2 = .init ∧ st'.V d.2 = some 7

/-- The table of the program: one contract, and no interference. -/
def table : Table Θa Empty where
  pacts f := if f = 1 then some answers else none
  rely _ s s' := s' = s

/-! ## Facts on a use of the contract -/

/-- The domains of the facts on the bindings and the state, on the layers that satisfy `I`, with the relation on the prefixes `du`, the permitted stops `S` and the condition `G` on the
requests. -/
abbrev domOf (I : List (Layer Θa Empty) → Prop) (du : List (Layer Θa Empty) → Prop) (S : List (Layer Θa Empty) → Halt → Prop) (G : Ask Θa Empty → Routes → Nat → Point → Prop) :
    Dom Θa Empty where
  Fact := Point → Prop
  γ A _ L pt := I L ∧ A pt
  rely := table.rely
  Ob := Unit
  Holds _ := True
  Duty _ _ _ _ _ := True
  pacts := table.pacts
  due := du
  stops := S
  guard := G

/-- The domain for one use `e` of a contract in the table: every point satisfies the relation of the contract on its history. -/
abbrev dom (e : Engaged Θa Empty) : Dom Θa Empty :=
  domOf (fun L => ∃ h, L = [.entered h] ∧ e.During h) (fun L => ∀ h, .entered h ∈ L → e.During h) (fun L i => ∀ h, .entered h ∈ L → e.Halts h i)
    fun k Rs c pt => ∀ d ∈ e.args.dest, Disciplined d.1 (pt.st.S.view c) pt.env k Rs

section
variable {I du : List (Layer Θa Empty) → Prop} {S : List (Layer Θa Empty) → Halt → Prop} {G : Ask Θa Empty → Routes → Nat → Point → Prop} {m : Mach} {c : Nat}
  {A B C : Point → Prop} {p q : Plan Θa Empty}

/-- The normal exit alone, with the fact `B`. -/
def one (B : Point → Prop) : Outs (domOf I du S G)
  | none => some B
  | some _ => none

theorem kept (A : Point → Prop) : Kept (domOf I du S G) c A := fun _ _ st' h hr => by
  have hr : st' = _ := hr
  subst hr; exact h

theorem d_skip : Derives (domOf I du S G) (Ext.empty Θa) m c A (.run .skip) (one A) [] := .skip (kept A) rfl

theorem d_seq (h : Derives (domOf I du S G) (Ext.empty Θa) m c A (.run p) (one B) []) (h' : Derives (domOf I du S G) (Ext.empty Θa) m c B (.run q) (one C) []) :
    Derives (domOf I du S G) (Ext.empty Θa) m c A (.run (.seq p q)) (one C) [] :=
  .seq (o₁ := []) (o₂ := []) (kept A) h (fun B' hB => by cases hB; exact h') fun w B' hB => by cases hB

theorem d_block {ℓ : Nat} (h : Derives (domOf I du S G) (Ext.empty Θa) m c A (.run p) (one B) []) :
    Derives (domOf I du S G) (Ext.empty Θa) m c A (.run (.block ℓ none p)) (one B) [] :=
  .block (kept A) h (fun B' hB => ⟨B, rfl, kept B, by cases hB; exact .refl _⟩) (fun w B' _ hB => by cases hB) fun w B' _ hB => by cases hB

theorem d_cond {t : Opd} {A₁ A₂ : Point → Prop} (h : ∀ pt, A pt → ∃ b, testOf pt.env t = some b ∧ if b then A₁ pt else A₂ pt)
    (h₁ : Derives (domOf I du S G) (Ext.empty Θa) m c A₁ (.run p) (one B) []) (h₂ : Derives (domOf I du S G) (Ext.empty Θa) m c A₂ (.run q) (one B) []) :
    Derives (domOf I du S G) (Ext.empty Θa) m c A (.run (.cond t p q)) (one B) [] := by
  refine .cond (O := []) (o₁ := []) (o₂ := []) (side := fun b => some (if b then A₁ else A₂)) (kept A) (fun _ L pt hp => ?_) (fun B' hB => by cases hB; exact h₁) fun B' hB => by cases hB; exact h₂
  obtain ⟨b, hb, hA⟩ := h pt hp.2
  exact ⟨b, _, hb, rfl, hp.1, by cases b <;> exact hA⟩

end

section
variable {e : Engaged Θa Empty} {m : Mach} {c : Nat} {A B : Point → Prop}

/-- The conditions on one operation of an activation: it is formed, legal and disciplined, it is confined, and it leads to the next fact. -/
theorem d_op {h : Head Θa Empty} {x : Option Nat} {Rs : Routes} (hcov : ∀ d : Demand Θa, (∃ env, h.request env = some (.core d)) → ∀ S, Covered Θa S d)
    (H : ∀ pt, A pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal c d pt.st ∧ (∀ t ∈ e.args.dest, ∀ l < e.st.S.P.length, ActsOn pt.st.S d l → l = t.2) ∧
      (∀ t ∈ e.args.dest, Disciplined t.1 (pt.st.S.view c) pt.env (.head h) Rs) ∧
      ∀ o w st', Adm m d pt.st o → Succ c d pt.st o w st' → w.1 = .normal ∧ B ⟨bind pt.env x w.2, pt.pay, st'⟩)
    (hd : ∀ h, e.During h ↔ ∀ t ∈ e.args.dest, Confined e.st.S.P.length t.2 h) :
    Derives (dom e) (Ext.empty Θa) m c A (.run (op1 h x)) (one B) [] := by
  refine .core (O := []) (O' := []) (post := fun e => match e with | .normal => some B | .casFailure => none) (kept A) (fun _ => ⟨?_, ?_, Rs, fun L pt hp => ?_⟩)
    (fun B' hB => by cases hB; exact ⟨kept B, rfl⟩) fun B' hB => by cases hB
  · rintro L pt ⟨⟨hs, rfl, hh⟩, hA⟩
    obtain ⟨d, h₁, h₂, h₃, -, h₅⟩ := H pt hA
    refine ⟨d, h₁, h₂, fun o w st' ho hsu => ?_⟩
    obtain ⟨hw, hB⟩ := h₅ o w st' ho hsu
    refine ⟨B, by rw [hw], ⟨hs ++ [Rec.of c d o pt.st st'], rfl, (hd _).2 fun t ht r hr => ?_⟩, hB⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact (hd _).1 hh t ht r hr
    · rw [List.mem_singleton.1 hr]
      intro d' o' hdo
      cases hdo
      exact h₃ t ht
  · rintro env st - r hr o w st' - -
    exact hcov r ⟨env, hr⟩ st.S
  · obtain ⟨d, -, -, -, h₄, -⟩ := H pt hp.2
    exact h₄

end

/-! ## The state of an activation of `probe` -/

/-- What an activation knows of the state, whatever its caller is: the effect that it has had, its result authority on the destination, which is still blank, and the place of its
result, with the derivatives `L` that it has lent on it, and its content `u`. -/
structure Body (st₀ : Shared) (c b r D : Nat) (L : List Nat) (u : Option Nat) (st : Shared) : Prop where
  since : Since Θa st₀ c [b, r] (· = D) st
  dest : Destined st.S r st₀.S.nF D
  blank : st.S.I D ≠ .init
  room : Lodged st.S st₀.S.nF (st₀.S.A.length + 1) (st₀.S.P.length + 1)
  cell : Cell st.S (st₀.S.P.length + 1)
  lent : Lent st.S st₀.S.nF (st₀.S.A.length + 1) .modify (st₀.S.P.length + 1) L
  holds : match u with
    | none => st.S.I (st₀.S.P.length + 1) ≠ .init
    | some v => st.S.I (st₀.S.P.length + 1) = .init ∧ st.V (st₀.S.P.length + 1) = some v

section
variable {st₀ st st' : Shared} {c b x r D : Nat} {L : List Nat} {u : Option Nat} {d : Demand Θa} {o : Obs} {w : Edge × Option LVal}

theorem discipline {l : Nat} (h : l ≠ 0) : Θa.ks.SharedDiscipline l = none := by
  show (if l ∈ [0] then some _ else none) = none
  exact ite_eq_right (by simpa using h)

theorem ordinary {l : Nat} (h : l ≠ 0) : Ordinary Θa l := by
  constructor
  · unfold AtomicLeaf; rw [discipline h]; exact nofun
  · rw [discipline h]; nofun

theorem unsynced (l : Nat) : Θa.ks.SharedDiscipline l ≠ some .synchronized := by
  by_cases h : l = 0
  · subst h; show (if 0 ∈ [0] then some _ else none) ≠ _; simp
  · rw [discipline h]; nofun

theorem Asked.lt {t : Entering} (h : Asked c t st₀ b x r D) : x < st₀.S.P.length ∧ D < st₀.S.P.length := ⟨h.observed.lt, h.target.lt⟩

theorem Asked.ceded {t : Entering} (h : Asked c t st₀ b x r D) : t.ceded asks = [b, r] ∧ t.dest = some (r, D) := by rw [h.args]; exact ⟨rfl, rfl⟩

/-- An operation of the activation that neither uses its result authority nor acts on an old place keeps what it knows, but the content of its own place. -/
theorem Body.step (h₀ : Calm st₀) (hD : Cell st₀.S D) (h : Body st₀ c b r D L u st) (hs : Succ c d st o w st') (hd : Local? d) (hact : ∀ l < st₀.S.P.length, ¬ ActsOn st.S d l)
    (hn : ¬ d.Names r) (hder : ∀ a p m, d = .derive a p m → a ∈ [b, r] ∨ st₀.S.A.length ≤ a) (hrel : ∀ a, d = .release a → st₀.S.A.length ≤ a) :
    Since Θa st₀ c [b, r] (· = D) st' ∧ Destined st'.S r st₀.S.nF D ∧ st'.S.I D ≠ .init ∧ Lodged st'.S st₀.S.nF (st₀.S.A.length + 1) (st₀.S.P.length + 1) ∧
      Cell st'.S (st₀.S.P.length + 1) := by
  have hs' := since_step (wΘ_dd _) h₀.quiet h.since hs hd (fun l hl ha => absurd ha (hact l hl)) hder hrel
  have hf : st₀.S.nF ∈ st'.S.frames := hs'.frames.2 (.inl rfl)
  have hreg : region st.S D = [D] := (h.since.grown.region_eq hD.lt).trans hD
  have hk := h.since.calm.kernel
  obtain ⟨h₁, h₂⟩ := destined_step hk hs'.calm.kernel hs h.dest hf hn fun l hl =>
    ⟨fun p a e => by subst e; exact hd.elim, by rw [hreg, List.mem_singleton] at hl; subst hl; exact hact _ hD.lt⟩
  exact ⟨hs', h₁, by rw [(h₂ D (by rw [hreg]; exact .head _)).2.1]; exact h.blank, lodged_step hk hs h.room hf, h.cell.grown (succ_extends hs)⟩

theorem Body.lt (h : Body st₀ c b r D L u st) : st₀.S.P.length + 1 < st.S.P.length ∧ st₀.S.A.length + 1 < st.S.A.length := by
  obtain ⟨y, hy, -⟩ := h.room.root; exact ⟨h.room.lt, lt_of_getElem? hy⟩

/-- What the callee knows of the leaf that it observes. -/
theorem looked {t : Entering} (hA : Asked c t st₀ b x r D) (h : Since Θa st₀ c [b, r] (· = D) st) (hb : ∃ y, st₀.S.A[b]? = some y ∧ y.active = true ∧ x ∈ y.footprint) :
    Cell st.S x ∧ st.S.I x = .init := by
  obtain ⟨y, hy, ya, yx⟩ := hb
  have hu : st₀.S.flat.Usable x := Decidable.byContradiction fun hn => hA.calm.kernel.1.2.1.2.2 b y hy ya x hn x (by rw [show footprint st₀.S.flat.P x = [x] from hA.observed]; exact .head _) yx
  exact ⟨hA.observed.grown h.grown, (h.cells x hA.observed.lt hA.observed.leaf hu (by rw [hA.atomic]; exact fun e => hA.plain e.symm)).1.trans hA.init⟩

end

/-! ## The verification -/

/-- The bindings of the body: its parameter and the place of its result. -/
def Env0 (st₀ : Shared) (b x : Nat) (env : Env) : Prop := env 10 = some (.desig b x) ∧ env 11 = some (.desig (st₀.S.A.length + 1) (st₀.S.P.length + 1))

/-- The use of the contract by a call with these operands. -/
abbrev use (c b x r D : Nat) (st₀ : Shared) : Engaged Θa Empty := ⟨answers, (), c, ⟨[(0, .desig b x)], [], some (r, D)⟩, st₀⟩

/-- The facts at the points of the code: at the start of the frame, before and after the observation, after each derivation of the site, and at the end of the body. -/
def P₀ (st₀ : Shared) (c b x r D : Nat) (pt : Point) : Prop :=
  Env0 st₀ b x pt.env ∧ Body st₀ c b r D [] none pt.st ∧ Grip pt.st.S st₀.S.nF b .observe x ∧ Grip pt.st.S st₀.S.nF st₀.S.A.length .modify st₀.S.P.length ∧ Cell pt.st.S st₀.S.P.length
def P₁ (st₀ : Shared) (c b x r D : Nat) (pt : Point) : Prop := Env0 st₀ b x pt.env ∧ Body st₀ c b r D [] none pt.st ∧ Grip pt.st.S st₀.S.nF b .observe x
def P₂ (st₀ : Shared) (c b x r D : Nat) (pt : Point) : Prop := P₁ st₀ c b x r D pt ∧ ∃ v, pt.env 12 = some (.data [v])
def P₃ (st₀ : Shared) (c b x r D : Nat) (pt : Point) : Prop := Env0 st₀ b x pt.env ∧ Body st₀ c b r D [] none pt.st ∧
  ∃ b', pt.env 13 = some (.desig b' x) ∧ st₀.S.A.length + 1 < b' ∧ Grip pt.st.S st₀.S.nF b' .observe x ∧ pt.st.S.A[b']? = some ⟨.observe, some b, [x], .frame st₀.S.nF, true⟩
def P₄ (st₀ : Shared) (c b x r D : Nat) (pt : Point) : Prop := ∃ b' r', pt.env 13 = some (.desig b' x) ∧ pt.env 15 = some (.desig r' (st₀.S.P.length + 1)) ∧
  st₀.S.A.length + 1 < b' ∧ b' < r' ∧ Body st₀ c b r D [r'] none pt.st ∧ Grip pt.st.S st₀.S.nF b' .observe x ∧ Grip pt.st.S st₀.S.nF r' .modify (st₀.S.P.length + 1) ∧
  pt.st.S.A[b']? = some ⟨.observe, some b, [x], .frame st₀.S.nF, true⟩ ∧
  pt.st.S.A[r']? = some ⟨.modify, some (st₀.S.A.length + 1), [st₀.S.P.length + 1], .frame st₀.S.nF, true⟩ ∧
  Destined pt.st.S r' st₀.S.nF (st₀.S.P.length + 1)
def P₅ (st₀ : Shared) (c b r D : Nat) (pt : Point) : Prop := Body st₀ c b r D [] (some 7) pt.st

section
variable {st₀ : Shared} {c b x r D : Nat} {m : Mach}

theorem during_iff (h : Past Θa Empty) : (use c b x r D st₀).During h ↔ ∀ t ∈ (use c b x r D st₀).args.dest, Confined (use c b x r D st₀).st.S.P.length t.2 h := .rfl

/-- What the public condition of the O6 gives on the two yielded authorities. -/
structure Given (st₀ : Shared) (c b x r D : Nat) : Prop where
  asked : Asked c ⟨[(0, .desig b x)], [], some (r, D)⟩ st₀ b x r D
  seen : Grip st₀.S (st₀.S.view c).top b .observe x
  dest : Destined st₀.S r (st₀.S.view c).top D
  stack : st₀.S.stk c ≠ []

theorem Given.lt (h : Given st₀ c b x r D) : b < st₀.S.A.length ∧ r < st₀.S.A.length := by
  obtain ⟨y, hy, -⟩ := h.seen.get
  obtain ⟨_, ⟨z, hz, -⟩, -⟩ := h.dest.auth
  exact ⟨lt_of_getElem? hy, lt_of_getElem? hz⟩

theorem Given.look (h : Given st₀ c b x r D) {st : Shared} (hs : Since Θa st₀ c [b, r] (· = D) st) : Cell st.S x ∧ st.S.I x = .init :=
  looked h.asked hs (by obtain ⟨y, hy, ya, -, -, yp⟩ := h.seen.get; exact ⟨y, hy, ya, yp⟩)

theorem Body.mem (h : Body st₀ c b r D L u st) : (st.S.view c).top = st₀.S.nF ∧ st₀.S.nF ∈ st.S.frames := ⟨h.since.top, h.since.frames.2 (.inl rfl)⟩

/-- An operation that acts on the own place at most is confined. -/
theorem confined {S : SC} {d : Demand Θa} (h : ∀ l < st₀.S.P.length, ¬ ActsOn S d l) : ∀ t ∈ (use c b x r D st₀).args.dest, ∀ l < (use c b x r D st₀).st.S.P.length, ActsOn S d l → l = t.2 :=
  fun _ _ l hl ha => absurd ha (h l hl)

/-- The initialization of the local provider. -/
theorem fills (hG : Given st₀ c b x r D) (a : Nat) (ha : a = 0) : Derives (dom (use c b x r D st₀)) (Ext.empty Θa) m c (P₀ st₀ c b x r D)
    (.run (op1 (.write (.lit (.desig st₀.S.A.length st₀.S.P.length)) (.lit (.data [a]))))) (one (P₁ st₀ c b x r D)) [] := by
  subst ha
  refine d_op (Rs := [[]]) (fun d ⟨_, h⟩ S => by cases h; trivial) (fun pt ⟨hE, hB, hb, hg, hc⟩ => ?_) during_iff
  obtain ⟨htop, hf⟩ := hB.mem
  have hact : ∀ l < st₀.S.P.length, ¬ ActsOn pt.st.S (.write st₀.S.A.length st₀.S.P.length [0] : Demand Θa) l := fun l hl ha => by
    have := hc.mem.1 ha; omega
  refine ⟨_, rfl, write_legal hB.since.calm htop hf hc hg (by decide : (0 : Nat) < 100) (unsynced _), confined hact, fun t ht => ?_, fun o w st' _ hs => ?_⟩
  · cases ht
    exact disciplined_one hB.since.calm.kernel hc hg htop (by decide) rfl (fun e => absurd hG.lt.2 (by omega)) fun d hd => by cases hd; exact fun h => h.elim id id
  · obtain ⟨-, -, rfl, -⟩ := succ_effect hs
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hB.step hG.asked.calm hG.asked.target hs trivial hact id nofun nofun
    have hA := (local_effect hB.since.calm.quiet hs trivial).2.2.2.2 nofun nofun
    have hne : ¬ ActsOn pt.st.S (.write st₀.S.A.length st₀.S.P.length [0] : Demand Θa) (st₀.S.P.length + 1) := fun ha => by have := hc.mem.1 ha; omega
    have hI := untouched_step hB.since.calm.kernel hs hB.cell.lt hB.cell.leaf (h₄.usable (h₁.frames.2 (.inl rfl))) hne
    exact ⟨rfl, hE, ⟨h₁, h₂, h₃, h₄, h₅, (hB.lent.grip.same hA).lent, by rw [hI.1]; exact hB.holds⟩, hb.same hA⟩

/-- The observation of the shared leaf: any value that the machine admits. -/
theorem observes (hG : Given st₀ c b x r D) : Derives (dom (use c b x r D st₀)) (Ext.empty Θa) m c (P₁ st₀ c b x r D)
    (.run (op1 (.observe (.var 10) .acquire) (some 12))) (one (P₂ st₀ c b x r D)) [] := by
  refine d_op (Rs := [[]]) (fun d ⟨_, h⟩ S => by obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; trivial) (fun pt ⟨hE, hB, hb⟩ => ?_) during_iff
  obtain ⟨htop, hf⟩ := hB.mem
  obtain ⟨hc, hi⟩ := hG.look hB.since
  have hx := hG.asked.atomic
  have hreq : (Head.observe (.var 10) .acquire : Head Θa Empty).request pt.env = some (.core (.observe b x .acquire)) := by simp [Head.request, Opd.eval, hE.1, LVal.desig?]
  refine ⟨_, hreq, observe_legal hB.since.calm htop hf hc hb hi (by subst hx; exact .head _) ⟨4, 4, by subst hx; rfl⟩ (by subst hx; decide) (by decide), fun _ _ _ _ ha => ha.elim,
    fun t ht => ?_, fun o w st' ho hs => ?_⟩
  · cases ht
    refine disciplined_one (m' := .observe) hB.since.calm.kernel hc hb htop (by decide) (by simp [Ask.needs, Head.needs, Opd.eval, hE.1, LVal.desig?]) (fun e => ?_) fun d hd => ?_
    · have h₁ := hB.dest; obtain ⟨_, ⟨y, hy, -, -, -, ym, -⟩, -⟩ := h₁.auth
      obtain ⟨z, hz, -, zm, -⟩ := hb.get
      rw [e, hy] at hz; cases hz; rw [ym] at zm; cases zm
    · cases hreq.symm.trans hd; exact fun h => h.elim id id
  · have hsh := ho.1
    obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
    cases o with
    | val v =>
      refine ⟨rfl, ⟨⟨?_, ?_⟩, hB, hb⟩, v, ?_⟩
      · exact hE.1
      · exact hE.2
      · rfl
    | _ => exact hsh.elim

/-- The reservation of the operand: a fresh reborrow of the observed leaf. -/
theorem reserves (hG : Given st₀ c b x r D) : Derives (dom (use c b x r D st₀)) (Ext.empty Θa) m c (P₂ st₀ c b x r D)
    (.run (op1 (.derive (.var 10) .observe) (some 13))) (one (P₃ st₀ c b x r D)) [] := by
  refine d_op (Rs := [[]]) (fun d ⟨_, h⟩ S => by obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; trivial) (fun pt ⟨⟨hE, hB, hb⟩, _⟩ => ?_) during_iff
  obtain ⟨htop, hf⟩ := hB.mem
  obtain ⟨hc, hi⟩ := hG.look hB.since
  have hreq : (Head.derive (.var 10) .observe : Head Θa Empty).request pt.env = some (.core (.derive b x .observe)) := by simp [Head.request, Opd.eval, hE.1, LVal.desig?]
  have hbr : b ≠ r := fun e => by
    obtain ⟨_, ⟨y, hy, -, -, -, ym, -⟩, -⟩ := hB.dest.auth
    obtain ⟨z, hz, -, zm, -⟩ := hb.get
    rw [e, hy] at hz; cases hz; rw [ym] at zm; cases zm
  refine ⟨_, hreq, derive_legal hB.since.calm htop hf hc hb (by decide), fun _ _ _ _ ha => ha.elim, fun t ht => ?_, fun o w st' ho hs => ?_⟩
  · cases ht
    refine disciplined_one (m' := .observe) hB.since.calm.kernel hc hb htop (by decide) (by simp [Ask.needs, Head.needs, Opd.eval, hE.1, LVal.desig?]) hbr fun d hd => ?_
    cases hreq.symm.trans hd; exact fun h => h.elim hbr id
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hB.step hG.asked.calm hG.asked.target hs trivial (fun _ _ => id) hbr (fun _ _ _ e => by cases e; exact .inl (.head _)) nofun
    obtain ⟨rfl, hg⟩ := grip_derive hB.since.calm.kernel hs hc htop
    have hA := record_derive hs hc htop
    have hI := untouched_step hB.since.calm.kernel hs hB.cell.lt hB.cell.leaf (h₄.usable (h₁.frames.2 (.inl rfl))) id
    have hne : st₀.S.A.length + 1 ≠ b := by have := hG.lt.1; omega
    refine ⟨rfl, ⟨hE.1, hE.2⟩, ⟨h₁, h₂, h₃, h₄, h₅, (lent_derive hs hB.lent).2 hne, by rw [hI.1]; exact hB.holds⟩, pt.st.S.A.length, rfl, hB.lt.2, hg, by rw [hA]; simp⟩

/-- The authority of the result of the nested call: a fresh reborrow of the own place. -/
theorem targets (hG : Given st₀ c b x r D) : Derives (dom (use c b x r D st₀)) (Ext.empty Θa) m c (P₃ st₀ c b x r D)
    (.run (op1 (.derive (.var 11) .modify) (some 15))) (one (P₄ st₀ c b x r D)) [] := by
  refine d_op (Rs := [[]]) (fun d ⟨_, h⟩ S => by obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; trivial) (fun pt ⟨hE, hB, b', h13, hb', hg', hr'⟩ => ?_) during_iff
  obtain ⟨htop, hf⟩ := hB.mem
  have hreq : (Head.derive (.var 11) .modify : Head Θa Empty).request pt.env = some (.core (.derive (st₀.S.A.length + 1) (st₀.S.P.length + 1) .modify)) := by
    simp [Head.request, Opd.eval, hE.2, LVal.desig?]
  have hne : st₀.S.A.length + 1 ≠ r := by have := hG.lt.2; omega
  have hlt' : b' < pt.st.S.A.length := lt_of_getElem? hr'
  refine ⟨_, hreq, derive_legal hB.since.calm htop hf hB.cell hB.lent.grip (by decide), fun _ _ _ _ ha => ha.elim, fun t ht => ?_, fun o w st' ho hs => ?_⟩
  · cases ht
    refine disciplined_one (m' := .modify) hB.since.calm.kernel hB.cell hB.lent.grip htop (by decide) (by simp [Ask.needs, Head.needs, Opd.eval, hE.2, LVal.desig?]) hne fun d hd => ?_
    cases hreq.symm.trans hd; exact fun h => h.elim hne id
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hB.step hG.asked.calm hG.asked.target hs trivial (fun _ _ => id) hne (fun _ _ _ e => by cases e; exact .inr (by omega)) nofun
    obtain ⟨rfl, hg⟩ := grip_derive hB.since.calm.kernel hs hB.cell htop
    have hA := record_derive hs hB.cell htop
    have hI := untouched_step hB.since.calm.kernel hs hB.cell.lt hB.cell.leaf (h₄.usable (h₁.frames.2 (.inl rfl))) id
    have hd := (destined_fresh hB.since.calm.kernel h₁.calm.kernel hs hB.cell.lt).1
    rw [htop] at hd
    refine ⟨rfl, b', pt.st.S.A.length, h13, rfl, hb', hlt', ⟨h₁, h₂, h₃, h₄, h₅, (lent_derive hs hB.lent).1, by rw [hI.1]; exact hB.holds⟩,
      ((lent_derive hs hg'.lent).2 (by omega)).grip, hg, by rw [hA, List.getElem?_append_left hlt']; exact hr', by rw [hA]; simp, hd⟩

/-- The write of 7 in the own place, by its name. -/
theorem writes_at (hG : Given st₀ c b x r D) {pt : Point} (hE : pt.env 11 = some (.desig (st₀.S.A.length + 1) (st₀.S.P.length + 1))) (hB : Body st₀ c b r D [] none pt.st) :
    ∃ d, (Head.write (.var 11) (num 7) : Head Θa Empty).request pt.env = some (.core d) ∧ Legal c d pt.st ∧
      (∀ t ∈ (use c b x r D st₀).args.dest, ∀ l < (use c b x r D st₀).st.S.P.length, ActsOn pt.st.S d l → l = t.2) ∧
      (∀ t ∈ (use c b x r D st₀).args.dest, Disciplined t.1 (pt.st.S.view c) pt.env (.head (.write (.var 11) (num 7)) : Ask Θa Empty) [[]]) ∧
      ∀ o w st', Adm m d pt.st o → Succ c d pt.st o w st' → w.1 = .normal ∧ P₅ st₀ c b r D ⟨bind pt.env none w.2, pt.pay, st'⟩ := by
  obtain ⟨htop, hf⟩ := hB.mem
  have hreq : (Head.write (.var 11) (num 7) : Head Θa Empty).request pt.env = some (.core (.write (st₀.S.A.length + 1) (st₀.S.P.length + 1) [7])) := by
    simp [Head.request, Opd.eval, hE, LVal.desig?, LVal.data?]
  have hne : st₀.S.A.length + 1 ≠ r := by have := hG.lt.2; omega
  have hact : ∀ l < st₀.S.P.length, ¬ ActsOn pt.st.S (.write (st₀.S.A.length + 1) (st₀.S.P.length + 1) [7] : Demand Θa) l := fun l hl ha => by
    have := hB.cell.mem.1 ha; omega
  refine ⟨_, hreq, write_legal hB.since.calm htop hf hB.cell hB.lent.grip (by decide : (7 : Nat) < 100) (unsynced _), confined hact, fun t ht => ?_, fun o w st' ho hs => ?_⟩
  · cases ht
    refine disciplined_one (m' := .modify) hB.since.calm.kernel hB.cell hB.lent.grip htop (by decide) (by simp [Ask.needs, Head.needs, Opd.eval, hE, LVal.desig?]) hne fun d hd => ?_
    cases hreq.symm.trans hd; exact fun h => h.elim id id
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hB.step hG.asked.calm hG.asked.target hs trivial hact id nofun nofun
    have hA := (local_effect hB.since.calm.quiet hs trivial).2.2.2.2 nofun nofun
    have hcell := hB.cell
    obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
    refine ⟨rfl, h₁, h₂, h₃, h₄, h₅, (hB.lent.grip.same hA).lent, ?_, ?_⟩
    · show (if st₀.S.P.length + 1 ∈ region pt.st.S (st₀.S.P.length + 1) then InitSt.init else _) = _
      exact ite_eq_left (hcell.mem.2 rfl)
    · show setContents Θa pt.st.V (region pt.st.S (st₀.S.P.length + 1)) [7] (st₀.S.P.length + 1) = some 7
      unfold setContents
      rw [ite_eq_left (ordinary (by omega)), show region pt.st.S (st₀.S.P.length + 1) = [st₀.S.P.length + 1] from hcell]
      simp [assoc]

/-- The base case: the result is written in the own place. -/
theorem writes (hG : Given st₀ c b x r D) : Derives (dom (use c b x r D st₀)) (Ext.empty Θa) m c (P₂ st₀ c b x r D)
    (.run (op1 (.write (.var 11) (num 7)))) (one (P₅ st₀ c b r D)) [] :=
  d_op (Rs := [[]]) (fun d ⟨env, h⟩ S => by
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; trivial)
    (fun _ ⟨⟨hE, hB, _⟩, _⟩ => writes_at hG hE.2 hB) during_iff

/-- The public condition of a call of `probe` from a calm state (B4.4.2, phases 5 and 6): two fresh authorities of the current frame, one on the observed leaf and one on the
destination, whose origins are not yielded. -/
theorem admits_pair {st : Shared} {f b' o r' o' y : Nat} (hs : Calm st) (hstk : st.S.stk c ≠ []) (htop : (st.S.view c).top = f) (hx : Cell st.S x) (hy : Cell st.S y)
    (h₁ : st.S.A[b']? = some ⟨.observe, some o, [x], .frame f, true⟩) (h₂ : st.S.A[r']? = some ⟨.modify, some o', [y], .frame f, true⟩) (ho : o' ≠ b' ∧ o' ≠ r')
    (hd : Destined st.S r' f y) : Admits (Θ := Θa) asks c ⟨[(0, .desig b' x)], [], some (r', y)⟩ st := by
  have shaped : ∀ {q : Nat}, Cell st.S q → ∀ s ∈ some leaf1, Shaped st.S.P q s := fun h s hs => by cases hs; exact shaped_leaf h.leaf h.lt
  refine ⟨⟨show [0].Perm [0] from .refl _, fun v hv => ?_, rfl, rfl⟩, fun k hk => ?_, fun d hd' => ?_, ?_, fun s hp => encap_of_no_entry hs.lib hp⟩
  · rw [List.mem_singleton.1 hv]; exact rfl
  · rcases List.mem_cons.1 (show k ∈ [(⟨b', x, .observe, some leaf1⟩ : ReborrowBinding), ⟨r', y, .modify, some leaf1⟩] from hk) with rfl | hk
    · exact ⟨⟨[x], ⟨_, h₁, rfl, nofun, congrArg _ htop.symm, rfl, rfl⟩, fun l => by rw [hx.mem]; simp⟩, hx.lt, shaped hx⟩
    · rw [List.mem_singleton.1 hk]
      exact ⟨⟨[y], ⟨_, h₂, rfl, nofun, congrArg _ htop.symm, rfl, rfl⟩, fun l => by rw [hy.mem]; simp⟩, hy.lt, shaped hy⟩
  · cases hd'; rw [htop]; exact hd
  · refine enter_check (ps := [b', r']) hs hstk htop fun a ha => ?_
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, o, h₁, rfl, rfl, rfl, nofun⟩
    · rw [List.mem_singleton.1 ha]
      exact ⟨_, o', h₂, rfl, rfl, rfl, fun _ hm => by simp at hm; exact hm.elim ho.1 ho.2⟩

/-- **The recursive call is judged against the contract** (B4.3; B4.5.1): the body of `probe` is not read. -/
theorem recurs (hG : Given st₀ c b x r D) : Derives (dom (use c b x r D st₀)) (Ext.empty Θa) m c (P₄ st₀ c b x r D)
    (.run (.call ((again 10 11).call asks))) (one (P₅ st₀ c b r D)) [] := by
  refine .call (K := answers) (B := P₅ st₀ c b r D) (kept _) (kept _) rfl rfl fun _ => ⟨?_, fun s => ⟨[], fun L pt hp => ?_⟩⟩
  · rintro L ⟨env, pay, st⟩ ⟨⟨hs, rfl, hh⟩, b', r', h13, h15, hb', hr', hB, hg₁, hg₂, hA₁, hA₂, hd⟩
    simp only at h13 h15 hB hg₁ hg₂ hA₁ hA₂ hd
    obtain ⟨htop, hf⟩ := hB.mem
    obtain ⟨hc, hi⟩ := hG.look hB.since
    -- the operations of the callee act on no place of the caller of this activation
    have joined : ∀ {h : Past Θa Empty}, Confined st.S.P.length (st₀.S.P.length + 1) h → (use c b x r D st₀).During (hs ++ h) := by
      intro h hd' t ht rc hrc d o hdo l hl hact
      rcases List.mem_append.1 hrc with hrc | hrc
      · exact (during_iff _).1 hh t ht rc hrc d o hdo l hl hact
      · have := hd' rc hrc d o hdo l (Nat.lt_of_lt_of_le hl hB.since.grown.len) hact
        have hl : l < st₀.S.P.length := hl
        omega
    have hstk : st.S.stk c ≠ [] := by rw [hB.since.stack]; nofun
    refine ⟨⟨[(0, .desig b' x)], [], some (r', st₀.S.P.length + 1)⟩, ?_, admits_pair hB.since.calm hstk htop hc hB.cell hA₁ hA₂ ⟨by omega, by omega⟩ hd, (),
      ⟨b', x, r', st₀.S.P.length + 1, rfl, hB.since.calm, ?_, hc, hB.cell, hi, hG.asked.atomic, by omega, hB.holds⟩, ?_, fun h i hi => hi.elim, ?_⟩
    · show Call.bound env ((again 10 11).call asks) = _
      simp [Call.bound, Site.call, again, Site.yielded, Site.modeOf, asks, capture, desigsOf, Opd.eval, h13, h15, LVal.desig?]
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hg₁.idle
      · rw [List.mem_singleton.1 hq]; exact hg₂.idle
    · -- the prefixes of the callee
      intro h hd' h' hm
      have hm : Layer.entered h' = Layer.entered (hs ++ h) := List.mem_singleton.1 hm
      cases hm
      exact joined (hd' _ rfl)
    · -- its return
      intro i h st' hpost
      obtain ⟨hcf, hset, hI, hV⟩ := hpost _ rfl
      have hset : Settled Θa st c [b', r'] (· = st₀.S.P.length + 1) st' := hset
      have hnb : b' ≠ r' := by omega
      refine ⟨⟨hs ++ h, rfl, (during_iff _).2 fun t ht rc hrc => ?_⟩, since_call hG.asked.calm.quiet hB.since hset ?_ fun l hl e => by omega, destined_settled hB.dest hset ?_, ?_,
        lodged_settled hB.room hset ?_, hB.cell.grown hset.grown, ?_, hI, hV⟩
      · exact (during_iff _).1 (joined hcf) t ht rc hrc
      · intro j hj; simp at hj; omega
      · have := hG.lt.2; simp; omega
      · have hDl := hB.dest.place
        have hDc : Cell st.S D := hG.asked.target.grown hB.since.grown
        rw [(hset.cells D hDl hDc.leaf (hB.dest.usable hB.since.calm.kernel).1 (by have := hG.asked.target.lt; omega)).1]; exact hB.blank
      · simp; omega
      · have := lent_settled hB.lent hset (by simp; omega)
        simpa using this
  · -- the discipline of the O6
    intro t ht
    cases ht
    obtain ⟨-, b', r', h13, h15, hb', hr', -⟩ := hp
    refine ⟨[], rfl, fun d hd => ⟨nofun, nofun, ?_⟩⟩
    have hbound : Call.bound pt.env ((again 10 11).call asks) = some ⟨[(0, .desig b' x)], [], some (r', st₀.S.P.length + 1)⟩ := by
      simp [Call.bound, Site.call, again, Site.yielded, Site.modeOf, asks, capture, desigsOf, Opd.eval, h13, h15, LVal.desig?]
    replace hd : (Call.bound pt.env ((again 10 11).call asks)).bind (fun t => if t.Fits asks then some (.core (.enter (t.ceded asks) s)) else none) = some (.core d : Req Θa Empty) := hd
    rw [hbound] at hd
    simp only [Option.bind_some] at hd
    split at hd
    · cases hd
      have := hG.lt.2
      rintro (h | h)
      · have h : r ∈ [b', r'] := h; simp at h; omega
      · exact h
    · cases hd

/-- The derivation of the whole code: the prologue, then the body with its two alternatives (B4.3; B4.5.1). -/
theorem codes (hG : Given st₀ c b x r D) : Derives (dom (use c b x r D st₀)) (Ext.empty Θa) m c (P₀ st₀ c b x r D)
    (.run (probe.code st₀.S.A.length st₀.S.P.length ⟨[(0, .desig b x)], [], some (r, D)⟩)) (one (P₅ st₀ c b r D)) [] := by
  refine d_seq (d_seq (fills hG 0 rfl) (d_seq d_skip d_skip)) (d_block (d_seq (observes hG) (d_cond (A₁ := P₂ st₀ c b x r D) (A₂ := P₂ st₀ c b x r D) (fun pt hp => ?_) ?_ (writes hG))))
  · obtain ⟨v, hv⟩ := hp.2
    refine ⟨decide (v ≠ 0), by show testOf pt.env (.var 12) = _; simp [testOf, Opd.eval, hv, LVal.one?], ?_⟩
    split <;> exact hp
  · exact d_seq d_skip (d_seq (reserves hG) (d_seq d_skip (d_seq (targets hG) (recurs hG))))

/-- **The state after the O6 of a function of this signature** (S1 §72; B4.5.1, B4.6.2), if its frame has `n` leaves and the second one is the place of its result: what an activation knows
of the state, and its other places. -/
theorem opens (hG : Given st₀ c b x r D) {F : Func Θa Empty} (hF : F.Formed) {n : Nat} (hn : 1 < n) (hfr : F.frame = List.replicate n (none, 0)) (hlen : F.parts.length = n)
    (hpl : ∀ k < n, F.place k = k) {o : Obs} {w : Edge × Option LVal} {st : Shared} (hs : Succ c (.enter [b, r] F.frame : Demand Θa) st₀ o w st) :
    Body st₀ c b r D [] none st ∧ Grip st.S st₀.S.nF b .observe x ∧
      ∀ k < n, Grip st.S st₀.S.nF (st₀.S.A.length + k) .modify (st₀.S.P.length + k) ∧ Cell st.S (st₀.S.P.length + k) := by
  have h₀ := hG.asked.calm
  have hsi := since_enter (wΘ_dd _) h₀ hs
  have hpre : EnterPreC st₀.S c [b, r] (F.frame.at st₀.S.P.length) := (kout_ok hs.1 hs.2.2.1).1
  have hS : st.S = enterEffC st₀.S c [b, r] (F.frame.at st₀.S.P.length) := by rw [(succ_effect hs).2.2.2]; rfl
  have hat : F.frame.at st₀.S.P.length = List.replicate n (none, 0) := by rw [hfr]; simp [UnitShape.at]
  have placed := fun k (hk : k < n) => frame_placed (F := F) hF h₀.kernel hpre (k := k) (by rw [hlen]; exact hk)
  have cells := fun i (hi : i < n) => cell_enter (st := st) h₀.kernel (ls := F.frame.at st₀.S.P.length) (by
    intro e he
    rw [hat] at he; rw [(List.mem_replicate.1 he).2]) hS (i := i) (by rw [hat]; simpa using hi)
  rw [← hS] at placed
  have place : ∀ k < n, Local st.S st₀.S.nF (st₀.S.A.length + k) (st₀.S.P.length + k) := fun k hk => by have := (placed k hk).1; rwa [hpl k hk] at this
  have hl₁ := place 1 hn
  have hu₁ := (placed 1 hn).2
  rw [hpl 1 hn] at hu₁
  have hD := hG.asked.target
  have hdu : st₀.S.flat.Usable D := (hG.dest.usable h₀.kernel).1
  have hwide : Since Θa st₀ c [b, r] (· = D) st := ⟨hsi.calm, hsi.stack, hsi.others, hsi.next, hsi.grown, hsi.places, hsi.fresh, hsi.dead, hsi.auths, hsi.old, hsi.ceded, hsi.news,
    fun l h₁ h₂ h₃ _ => hsi.cells l h₁ h₂ h₃ id⟩
  refine ⟨⟨hwide, destined_enter h₀.kernel hs (by simp) hG.dest, ?_, hl₁.lodged, cells 1 hn, (local_grip hl₁ (cells 1 hn)).lent, ?_⟩,
    grip_enter hpre hS hG.seen (by simp), fun k hk => ⟨local_grip (place k hk) (cells k hk), cells k hk⟩⟩
  · rw [(hsi.cells D hD.lt hD.leaf hdu id).1]; exact hG.asked.blank
  · have := (hu₁ (st₀.S.P.length + 1) ((cells 1 hn).mem.2 rfl)).2
    show st.S.I (st₀.S.P.length + 1) ≠ .init
    rw [this]; nofun

/-- The state after the O6 of `probe` satisfies the first fact. -/
theorem starts (hG : Given st₀ c b x r D) {o : Obs} {w : Edge × Option LVal} {st : Shared} (hs : Succ c (.enter [b, r] probe.frame : Demand Θa) st₀ o w st) :
    P₀ st₀ c b x r D ⟨probe.env st₀.S.A.length st₀.S.P.length ⟨[(0, .desig b x)], [], some (r, D)⟩, none, st⟩ := by
  obtain ⟨h₁, h₂, h₃⟩ := opens hG (F := probe) (by decide) (n := 2) (by decide) rfl rfl (by decide) hs
  exact ⟨⟨rfl, rfl⟩, h₁, h₂, h₃ 0 (by decide)⟩

/-- What the delivery leaves: the destination holds 7. -/
def P₆ (st₀ : Shared) (c b r D : Nat) (pt : Point) : Prop := Since Θa st₀ c [b, r] (· = D) pt.st ∧ pt.st.S.I D = .init ∧ pt.st.V D = some 7

/-- **The delivery and the O7 are legal, and give the relation of the outcome** (B4.6.1, steps 3 to 5). -/
theorem ends (hG : Given st₀ c b x r D) (h : Past Θa Empty) (pt : Point) (hp : (dom (use c b x r D st₀)).γ (P₅ st₀ c b r D) c [.entered h] pt) :
    Legal c (Delivery.demand ⟨st₀.S.A.length + 1, st₀.S.P.length + 1, r, D⟩ : Demand Θa) pt.st ∧ ∃ M, Kept (dom (use c b x r D st₀)) c M ∧
      (∀ o w st', Adm m (Delivery.demand ⟨st₀.S.A.length + 1, st₀.S.P.length + 1, r, D⟩ : Demand Θa) pt.st o →
        Succ c (Delivery.demand ⟨st₀.S.A.length + 1, st₀.S.P.length + 1, r, D⟩ : Demand Θa) pt.st o w st' → (dom (use c b x r D st₀)).γ M c
          [.entered (h ++ [Rec.of c (Delivery.demand ⟨st₀.S.A.length + 1, st₀.S.P.length + 1, r, D⟩) o pt.st st'])] ⟨pt.env, pt.pay, st'⟩) ∧
      ∀ h' pt', (dom (use c b x r D st₀)).γ M c [.entered h'] pt' → (use c b x r D st₀).Leaves h' pt'.st := by
  obtain ⟨⟨h₁, he, hh⟩, hB⟩ := hp
  cases he
  have hB : Body st₀ c b r D [] (some 7) pt.st := hB
  have h₀ := hG.asked.calm
  obtain ⟨htop, hf⟩ := hB.mem
  have hk := hB.since.calm.kernel
  have hDl : D < st₀.S.P.length := hG.asked.target.lt
  have hDc : Cell pt.st.S D := hG.asked.target.grown hB.since.grown
  have hDo : Ordinary Θa D := ordinary hG.asked.plain
  have hPo : Ordinary Θa (st₀.S.P.length + 1) := ordinary (by omega)
  have hx := hxfer_leaf hk hB.cell hDc hPo hDo rfl
  have hlegal := (delivery_legal (Θ := Θa) hk hB.since.calm.lib htop hf hB.room (root_alone hk hB.room hB.lent.grip hB.cell) (fun l hl => by rw [hB.cell.mem.1 hl]; exact hB.holds.1)
    (fun l _ => ⟨fun h : False => h, hB.since.calm.quiet.pin l⟩) (hB.since.calm.quiet.plain _) hB.dest (fun l hl => by rw [hDc.mem.1 hl]; exact hB.blank)
    (same_leaf hB.cell.leaf hDc.leaf hB.cell.lt) hx (fun l _ => unsynced l) fun l _ => unsynced l).1
  refine ⟨hlegal, P₆ st₀ c b r D, kept _, fun o w st' _ hs => ?_, ?_⟩
  · have hsi := since_step (wΘ_dd _) h₀.quiet hB.since hs trivial (fun l hl ha => by
      rcases ha with ha | ha
      · have := hB.cell.mem.1 ha; omega
      · exact hDc.mem.1 ha) nofun nofun
    obtain ⟨g₁, g₂, -⟩ := delivered hk hs (hsi.frames.2 (.inl rfl)) hB.dest
    refine ⟨⟨_, rfl, (during_iff _).2 fun t ht => ?_⟩, hsi, g₁ D ((hDc.grown (succ_extends hs)).mem.2 rfl), ?_⟩
    · intro rc hrc
      rcases List.mem_append.1 hrc with hrc | hrc
      · exact (during_iff _).1 hh t ht rc hrc
      · rw [List.mem_singleton.1 hrc]
        intro d o' hdo l hl ha
        cases hdo; cases ht
        have hl : l < st₀.S.P.length := hl
        rcases ha with ha | ha
        · have := hB.cell.mem.1 ha; omega
        · exact hDc.mem.1 ha
    · have := (g₂ _ (hB.cell.mem.2 rfl)).2 D (corr_src ..) hDo
      exact this.trans hB.holds.2
  · rintro h' pt' ⟨⟨h₂, he, hh'⟩, hsi, hI, hV⟩
    cases he
    have hidle : Idle st₀.S [b, r] := hG.asked.idle
    refine ⟨since_exit_legal h₀ hsi hidle hG.stack (fun _ h => h.elim) fun q => trivial, fun o w st' hs => ?_⟩
    have hset := settled_exit (wΘ_dd _) h₀ hsi hidle hs
    have hdu : st₀.S.flat.Usable D := (hG.dest.usable h₀.kernel).1
    have hDc' : Cell pt'.st.S D := hG.asked.target.grown hsi.grown
    have hT := untouched_step hsi.calm.kernel hs hDc'.lt hDc'.leaf (hset.usable h₀.quiet hdu) id
    intro t ht
    cases ht
    refine ⟨fun rc hrc => ?_, hset, hT.1.trans hI, (hT.2.1 hDo).trans hV⟩
    rcases List.mem_append.1 hrc with hrc | hrc
    · exact (during_iff _).1 hh' _ rfl rc hrc
    · rw [List.mem_singleton.1 hrc]
      intro d o' hdo l _ ha
      cases hdo; exact ha.elim

end

/-- The calls of the body come from a formed site, for the signatures of the table (B4.4.1–2). -/
theorem probe_sited : Sited table.sigs probe.body :=
  .seq (.op .skip .skip) (.cond (.site (s := again 10 11) (g := asks) rfl (by decide) fun w hw => by rw [List.mem_singleton.1 hw]; exact .skip) (.op .skip .skip))

/-- **A function of this signature is verified against the contract** (B4.3) when it is formed, its calls are sited, its delivery is that of its second place, and its code has a derivation from the
state of its O6 to the state where this place holds 7. The delivery, the O7 and the relation of the outcome are the same for each one. -/
theorem verified_of {m : Mach} {F : Func Θa Empty} (hsig : F.sig = asks) (hF : F.Formed) (hsi : Sited table.sigs F.body)
    (hdel : ∀ a p t, F.delivery a p t = t.dest.map fun d => ⟨a + 1, p + 1, d.1, d.2⟩)
    (H : ∀ {st₀ : Shared} {c b x r D : Nat}, Given st₀ c b x r D → ∃ A : Point → Prop,
      Derives (dom (use c b x r D st₀)) (Ext.empty Θa) m c A (.run (F.code st₀.S.A.length st₀.S.P.length ⟨[(0, .desig b x)], [], some (r, D)⟩)) (one (P₅ st₀ c b r D)) [] ∧
      ∀ o w st, Succ c (.enter [b, r] F.frame : Demand Θa) st₀ o w st → A ⟨F.env st₀.S.A.length st₀.S.P.length ⟨[(0, .desig b x)], [], some (r, D)⟩, none, st⟩) :
    Verified table (Ext.empty Θa) m answers F := by
  refine ⟨hsig, hF, hsi, fun c lam t st had hpre hk => ?_⟩
  obtain ⟨b, x, r, D, hA⟩ := hpre
  obtain rfl := hA.args
  have hG : Given st c b x r D := by
    have hstk := had.check.callerLive
    obtain ⟨⟨ls, ⟨y, hy, ya, yo, yh, ym, yl⟩, hls⟩, -, -⟩ := had.bindings ⟨b, x, .observe, some leaf1⟩ (.head _)
    refine ⟨hA, ⟨⟨y, hy, ya, ym, yh, ?_⟩, hA.idle b (.head _)⟩, had.result _ rfl, hstk⟩
    rw [yl]; exact (hls x).2 (hA.observed.mem.2 rfl)
  obtain ⟨A, hj, hst⟩ := H hG
  have hced : (⟨[(0, .desig b x)], [], some (r, D)⟩ : Entering).ceded F.sig = [b, r] := by rw [hsig]; rfl
  refine ⟨dom (use c b x r D st), A, one (P₅ st c b r D), [], rfl, fun _ _ h => h, hj, settled_nil _, fun _ => rfl, fun o w st' _ hs => ?_, ?_, fun L h hm hd => hd h hm,
    fun L h i hm hd => hd h hm, fun d hd k Rs pt hg => hg d hd, fun B hB h pt hp => ?_⟩
  · refine ⟨⟨_, rfl, (during_iff _).2 fun t _ rc hrc => ?_⟩, hst o w st' (by unfold Engaged.enter at hs; rw [← hced]; exact hs)⟩
    rw [List.mem_singleton.1 hrc]
    intro d o' hdo l _ ha
    cases hdo; exact ha.elim
  · rintro B L pt ⟨⟨h, rfl, hh⟩, -⟩ h' hm
    cases List.mem_singleton.1 hm; exact hh
  · cases hB
    rw [hdel]
    exact ends hG h pt hp

/-- **The recursive function is verified against its contract** (B4.3; B4-O13, O14), on both machines, for every context and every state that the contract admits. The nested call is
judged by the contract, and no execution is supposed to end. -/
theorem probe_verified (m : Mach) : Verified table (Ext.empty Θa) m answers probe :=
  verified_of rfl (by decide) probe_sited (fun a p t => by cases t with | mk _ _ d => cases d <;> rfl) fun hG => ⟨_, codes hG, fun _ _ _ hs => starts hG hs⟩

end Ern.Corpus.ControlFlow.Recursive
