import Ern.Corpus.ControlFlowHired
import Ern.Corpus.ControlFlowContracted
import Ern.ControlFlow.Attributed

/-!
# Control flow corpus: programs with several contexts, by public contracts (test module)

* `Hire`: a function that a launch starts, with its public contract; `concert`: the public terms of the program: the contracts, the common invariant that no mutex is registered, the guarantee of the entry (`Aside`), and what it tolerates, which is what the contracts guarantee;
* `Front.Weaves`: what is computed for the entry: its execution on the data (`Loom.exec`) and the conditions of its O7;
* `Front.concurrent`: such a program is accepted with its concurrent terms (`SafeConcurrent`), on both machines.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

/-- A function that a launch starts, with its public contract (B7.1). -/
structure Hire where
  F : Func Θf Empty
  K : Errand
  fuel : Nat := 60

/-- The contract of the function that a name designates, if it designates one only. -/
def hired (hs : List Hire) (f : Nat) : Option Errand := match hs.filter fun h => decide (h.F.name = f) with
  | [h] => some h.K
  | _ => none

/-- **The public terms of a program** (B7.1): the contracts of its tasks; no mutex is registered; the entry touches its own things only; and it tolerates what the contracts of the created contexts guarantee. -/
def concertOf (tasks : Nat → Option (Task Θf Empty)) : Concert Θf Empty where
  tasks := tasks
  inv := fun _ s => s.L = ⟨[], []⟩
  gives := fun _ s s' => Aside 0 [] [] s s'
  takes := fun ρ s s' => ∃ a u K, a ≠ 0 ∧ s.S.Live a ∧ ρ a = some u ∧ tasks u.fn = some K ∧ K.gives (K.Lam u) u.creator u.args u.before s s'

def concert (hs : List Hire) : Concert Θf Empty := concertOf fun f => (hired hs f).map Errand.task

/-- What is computed for one function. -/
def Hire.Holds (h : Hire) : Prop := h.F.sig = h.K.sig ∧ h.F.Formed ∧ (h.K.sig.result = none ∧ h.K.sig.channel = none ∧ h.K.sig.endSelf = false) ∧ h.K.Serves h.F h.fuel

instance Hire.decHolds (h : Hire) : Decidable h.Holds := by unfold Hire.Holds; infer_instance

section
variable {hs : List Hire} {P : Program Θf Empty} {m : Mach} {ρ : Roster}

theorem hired_some {f : Nat} {K : Errand} (h : hired hs f = some K) : ∃ x ∈ hs, x.F.name = f ∧ x.K = K ∧ hs.filter (fun h => decide (h.F.name = f)) = [x] := by
  unfold hired at h
  split at h
  · rename_i x hx
    cases h
    have : x ∈ hs.filter fun h => decide (h.F.name = f) := by rw [hx]; exact .head _
    exact ⟨x, (List.mem_filter.1 this).1, by simpa using (List.mem_filter.1 this).2, rfl, hx⟩
  · cases h

theorem hired_resolve (hP : P.funs = hs.map (·.F)) (ha : ∀ x ∈ hs, x.F.Formed) (f : Nat) : P.resolve f = match hs.filter fun h => decide (h.F.name = f) with
    | [x] => some x.F
    | _ => none := by
  unfold Program.resolve
  rw [hP, List.filter_map]
  rw [show ((fun g : Func Θf Empty => decide (g.name = f)) ∘ fun x : Hire => x.F) = fun x => decide (x.F.name = f) from rfl]
  cases h : hs.filter fun x => decide (x.F.name = f) with
  | nil => rfl
  | cons x l =>
    cases l with
    | nil =>
      have : x ∈ hs.filter fun x => decide (x.F.name = f) := by rw [h]; exact .head _
      exact ite_eq_left (ha x (List.mem_filter.1 this).1)
    | cons => rfl

/-- A step of another context, in the interference that the terms allow (B7.1). -/
theorem concert_step {c : Nat} {s s' : Shared} (h : (concert hs).rely m ρ c s s') : s' = s ∨ (IdsBound s'.S ∧ (∃ (b : Nat) (d : Demand Θf) (o : Obs) (w : Edge × Option LVal), b ≠ c ∧ Succ b d s o w s') ∧ (concert hs).Takes ρ c s s' ∧ (concert hs).Staffed ρ s' ∧ s.S.Live c) := by
  rcases h with e | ⟨hl, -, -, hst, ht, a, ha, hop⟩
  · exact .inl e
  · obtain ⟨d, o, w, -, -, hs, -⟩ := hop.op
    exact .inr ⟨succ_idsBound (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hop.kernel hs hop.ids, ⟨a, d, o, w, ha, hs⟩, ht, hst, hl⟩

/-- The contracts tolerate what the terms allow around a created context. -/
theorem ringed {T : Table Θf Empty} (hT : T.rely = (concert hs).rely m ρ ∧ T.cast = ρ) {u : TaskUse} (hu : ρ u.ctx = some u) {K : Errand} (hK : hired hs u.fn = some K) (hk : KInvCA u.before.S) : Ringed T u := fun s s' h => by
  rw [hT.1] at h
  have hc : u.ctx ≠ 0 := fun e => by
    have := hk.1.1.1.initial
    have e : u.before.S.C.length = 0 := e
    rw [List.getElem?_eq_none (by omega)] at this; exact this
  rcases concert_step h with e | ⟨h₁, h₂, h₃, -⟩
  · exact .inl e
  · refine .inr ⟨h₁, h₂, ?_⟩
    unfold Concert.Takes at h₃
    rw [ite_eq_right hc] at h₃
    exact h₃ u K.task hu (by show (hired hs u.fn).map _ = _; rw [hK]; rfl)

/-- The guarantee of each participant keeps the common invariant, and each other one tolerates it (B7.1). -/
theorem concert_agrees : (∀ ρ c s s', (concert hs).inv ρ s → (concert hs).Operates m ρ c s s' → (concert hs).Gives ρ c s s' → (concert hs).inv ρ s') ∧
    ∀ ρ a c s s', a ≠ c → s.S.Live c → (concert hs).Operates m ρ a s s' → (concert hs).Gives ρ a s s' → (concert hs).Takes ρ c s s' := by
  have key : ∀ {ρ : Roster} {c : Nat} {s s' : Shared}, c ≠ 0 → (concert hs).Operates m ρ c s s' → (concert hs).Gives ρ c s s' → ∃ u K, ρ c = some u ∧ u.ctx = c ∧ (concert hs).tasks u.fn = some K ∧ K.gives (K.Lam u) u.creator u.args u.before s s' ∧ ∃ L Y, Aside c L Y s s' := fun {ρ c s s'} hc hop hg => by
    obtain ⟨u, K, h₁, h₂, h₃, -⟩ := hop.staffed c hc (by rw [live_iff_life.1 hop.live]; nofun)
    unfold Concert.Gives at hg
    rw [ite_eq_right hc] at hg
    have hg := hg u K h₁ h₃.task
    refine ⟨u, K, h₁, h₂, h₃.task, hg, ?_⟩
    obtain ⟨K', hK', e⟩ := Option.map_eq_some_iff.1 (show (hired hs u.fn).map Errand.task = some K from h₃.task)
    subst e
    have hA := (show K'.Gives _ _ _ _ _ from hg).1
    rw [show u.before.S.C.length = c from h₂] at hA
    exact ⟨_, _, hA⟩
  refine ⟨fun ρ c s s' hi hop hg => ?_, fun ρ a c s s' hac hl hop hg => ?_⟩
  · show s'.L = _
    by_cases hc : c = 0
    · subst hc; exact (show Aside 0 [] [] s s' from hg).lib.trans hi
    · obtain ⟨-, -, -, -, -, -, _, _, hA⟩ := key hc hop hg; exact hA.lib.trans hi
  · by_cases hc : c = 0
    · subst hc
      obtain ⟨u, K, h₁, -, h₂, h₃, -⟩ := key hac hop hg
      exact ⟨a, u, K, hac, hop.live, h₁, h₂, h₃⟩
    · unfold Concert.Takes
      rw [ite_eq_right hc]
      intro u K hu hK
      obtain ⟨K', hK', e⟩ := Option.map_eq_some_iff.1 (show (hired hs u.fn).map Errand.task = some K from hK)
      subst e
      obtain ⟨u', -, h₁, h₂, -⟩ := hop.staffed c hc (by rw [live_iff_life.1 hl]; nofun)
      cases hu.symm.trans h₁
      show Tolerates u.before s s'
      by_cases ha : a = 0
      · subst ha; exact ⟨0, [], [], fun e => hac (e.trans h₂), hg⟩
      · obtain ⟨-, -, -, -, -, -, L, Y, hA⟩ := key ha hop hg
        exact ⟨a, L, Y, fun e => hac (e.trans h₂), hA⟩

/-- The contract of each task permits no `trap`. -/
theorem concert_silent {ρ : Roster} {h : Past Θf Empty} : ¬ ((concert hs).crew ρ).MayTrap h := fun ⟨_, u, K, _, ⟨_, _, hK⟩, ht⟩ => by
  obtain ⟨K', -, e⟩ := Option.map_eq_some_iff.1 (show (hired hs u.fn).map Errand.task = some K from hK)
  subst e; exact ht

/-! ## The entry (B1.6; B7.13) -/

/-- The data of the entry at its start: its frame alone, and other contexts can come. -/
def Front.woven (E : Front) : Pass where
  p := { E.start.p with solo := false }
  V := E.start.V
  env := E.names

/-- What is fixed for the entry. -/
def Front.loom (E : Front) (hs : List Hire) : Loom where
  n := (tops E.shape).length
  errands := hired hs
  hints := E.sheet.hints

/-- The conditions of the O7 of the entry (B7.9; B7.13): whichever created contexts have ended, it has yielded nothing any more, and no content of its frame owes its end. -/
def Pass.closes (R : Pass) : Prop := ∀ E ∈ endings R.kids.length, (R.p.quit E).ending ∧ ∀ k < R.p.P.length, R.p.s.pframe k = some 1 → R.content E k ≠ some 49

instance Pass.decCloses (R : Pass) : Decidable R.closes := by unfold Pass.closes; infer_instance

/-- **What is computed for the entry**: its execution on the data, by the public contracts of what it launches, ends normally, in data from which its O7 is legal. -/
def Front.Weaves (E : Front) (P : Program Θf Empty) (hs : List Hire) : Prop :=
  (Upward E.shape ∧ P.locals = E.shape.at 0 ∧ (∀ e ∈ E.names, inside (tops E.shape).length e.2 = true ∧ plainLit e.2 = true)) ∧ ((E.loom hs).simple (·.isNone) P.entry = true ∧ planAll plainLit P.entry = true) ∧ (E.loom hs).settled E.woven ∧
  match (E.loom hs).exec E.sheet.fuel P.entry [E.woven] with
  | some O => ∀ x ∈ O, x.1 = none ∧ x.2.closes
  | none => False

instance Front.decWeaves (E : Front) (P : Program Θf Empty) (hs : List Hire) : Decidable (E.Weaves P hs) := by
  unfold Front.Weaves Upward
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_))
  split <;> infer_instance

/-- The judgment of the entry: each prefix satisfies the guarantee and the discipline. -/
def entryWeave (hs : List Hire) (m : Mach) (ρ : Roster) : Weave Θf where
  ctx := 0
  rely := (concert hs).rely m ρ
  tasks := (concert hs).tasks
  cast := ρ
  owed h := (∀ y ∈ h, Aside 0 [] [] y.pre y.post) ∧ ((concert hs).crew ρ).Governed 0 h

def entryGround (hs : List Hire) (ρ : Roster) (P : Program Θf Empty) : Ground := { ctx := 0, tasks := (concert hs).tasks, cast := ρ, frame := some (P.initShared.S.nF, [0]) }

theorem Aside.empty {a : Nat} {s s' : Shared} {L Y : List Nat} (h : Aside a L Y s s') (hL : L = []) (hY : Y = []) : Aside a [] [] s s' := by subst hL; subst hY; exact h

theorem Front.tends {E : Front} (hst : P.statics = []) : Tends (entryWeave hs m ρ) (E.loom hs) (entryGround hs ρ P) (entrySense P) := by
  obtain ⟨hra, hrq⟩ : (∀ i, (entrySense P).a i = i) ∧ ∀ i, (entrySense P).q i = i := entrySense_same hst
  refine ⟨rfl, ⟨plainCodes_reads, nofun, fun q i _ => by rw [hrq, hrq]⟩, rfl, nofun, fun s s' h => ?_, fun _ => rfl, fun _ _ => Nat.zero_le _, fun h => absurd rfl h, ⟨rfl, rfl, fun f K h => by show (hired hs f).map _ = _; rw [show hired hs f = some K from h]; rfl⟩, fun _ _ _ => trivial, fun _ => ⟨rfl, rfl⟩, fun {l d o s s'} hl ho => ?_⟩
  · rcases concert_step h with e | ⟨h₁, h₂, h₃, -⟩
    · exact .inl e
    · exact .inr ⟨h₁, h₂, h₃⟩
  · refine ⟨fun y hy => ?_, Crew.governed_snoc hl.2 (fun d' o' e => ?_) (confinedF _)⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hl.1 y hy
      · cases List.mem_singleton.1 hy; exact ho.aside
    · cases (show (⟨.op _ (.core d) _ _ _, s, s'⟩ : Rec Θf Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); exact ho.orderly

/-- A pattern without external role is one beside other contexts. -/
theorem Here.opened {p : Pat} {α π : Nat → Nat} {st : Shared} {c : Nat} (h : Here p α π st c) (hsolo : p.solo = true) (he : p.ext = 0) : Here { p with solo := false } α π st c := by
  have hf := h.fit
  have no : ∀ {i}, ¬ p.Lent i := fun {i} hl => by have := hl.1; rw [hsolo] at this; cases this
  exact ⟨{ hf with
    base := fun _ o ho => absurd (he ▸ ho : o < 0) (Nat.not_lt_zero _)
    row := fun i y hi hy => by
      obtain ⟨z, h₁, h₂, h₃⟩ := hf.row i y hi hy
      refine ⟨z, h₁, h₂, fun ya => ?_⟩
      obtain ⟨k₁, k₂, k₃, k₄⟩ := h₃ ya
      exact ⟨k₁, k₂, fun n hn => .inl ((k₃ n hn).resolve_right fun h => by rw [hsolo] at h; cases h.1), k₄⟩
    shut := fun b y hy ya ho => let ⟨h₁, h₂⟩ := hf.shut b y hy ya ho; ⟨fun o e i hi e' => absurd (h₁ o e i hi e') no, h₂⟩
    apart := fun r z hz hn => let ⟨h₁, h₂, h₃⟩ := hf.apart r z hz hn; ⟨h₁, h₂, fun x hx i hi e => absurd (h₃ x hx i hi e) no⟩ },
    h.kernel, h.lib, h.live, nofun, h.stored, ⟨h.pinned.1, nofun⟩, h.known⟩

/-- **The state after the O6 of the entry is that of its data**, for a program with several contexts. -/
theorem Front.starts {E : Front} (hP : InitContract P) (h₀ : P.statics = [] ∧ P.params = [] ∧ ∀ x, P.entryEnv x = look E.names x) (hE : E.Weaves P hs) {o : Obs} {w : Edge × Option LVal} {st : Shared} (hsu : Succ 0 (.bootEnter P.params P.locals : Demand Θf) P.initShared o w st) :
    ∃ α, Stands (E.loom hs) (entryGround hs ρ P) (entrySense P) E.woven (fun _ => false) α ⟨P.entryEnv, none, st⟩ := by
  obtain ⟨⟨hu, hl, hn⟩, -, hset, -⟩ := hE
  obtain ⟨hra, hrq⟩ : (∀ i, (entrySense P).a i = i) ∧ ∀ i, (entrySense P).q i = i := entrySense_same h₀.1
  obtain ⟨hpay, α, a₁, a₂, hH, hV, henv, hin, -, hserv, -⟩ := front_at hP h₀ hu hl hn hsu
  have hS₀ : P.initShared.S = SC.ofS3 (S3.init []) := by unfold Program.initShared; rw [h₀.1]
  have hP₀ : P.initShared.S.P.length = 0 := by rw [hS₀]; rfl
  have lA : E.start.p.A.length = (tops E.shape).length := by simp [Front.start, Pat.extend, alone₀]
  have hα : ∀ i < E.start.p.A.length, α i = (entrySense P).a i := fun i hi => a₁ i (lA ▸ hi)
  have hS : st.S = enterEffC P.initShared.S 0 P.params P.locals := (kout_ok hsu.1 hsu.2.2.1).2.2.2
  have hD : ∀ r, st.S.D r = [] := fun r => by
    rw [hS]
    show (if P.initShared.S.P.length ≤ r then _ else _) = _
    rw [hP₀, ite_eq_left (Nat.zero_le _)]
  have hH' := (hH.opened rfl rfl)
  have hC : st.S.C.length = 1 := by rw [hS]; show (P.initShared.S.C.modify _ _).length = 1; rw [List.length_modify, hS₀]; rfl
  have hs₂ := hset.2
  rw [ite_eq_right (show ¬ (E.loom hs).sent = true from nofun)] at hs₂
  obtain ⟨hs₂, ⟨-, hhome⟩, -⟩ := hs₂
  have hs₂ := hs₂ _ (mem_endings (n := 0) (E := fun _ => false) fun _ _ => rfl)
  rw [Pat.quit_none] at hs₂
  refine ⟨α, rfl, ⟨a₁, a₂⟩, ?_, fun k hk hlf => ?_, henv, hin, fun _ _ => rfl, nofun, fun _ => ⟨hC, rfl⟩, fun l hl => ?_, fun _ i j hij hj => ?_, Nat.zero_le _⟩
  · rw [Pat.quit_none]
    refine ⟨hH', fun i y n hi hy ya hh => ?_, fun k hk hne => absurd (hhome k hk) hne, fun o ho => absurd (show o < 0 from ho) (Nat.not_lt_zero _), fun r _ _ => hD r⟩
    have := hs₂.2.1 i (lt_of_getElem? hy) hi y hy ya
    rw [hh] at this; exact absurd this (Nat.not_lt_zero _)
  · rw [Pass.fills_at hk, Pass.content_free (E := fun _ => false) fun j kd _ _ e => (by cases e)]; exact hV k hk hlf
  · cases hl
    have := (hserv _ rfl).within.stacks 0
    rw [ite_eq_left rfl, show P.initShared.S.stk 0 = [0] by rw [hS₀]; rfl] at this
    exact this
  · rw [hα i (Nat.lt_trans hij hj), hα j hj, hra, hra]; exact hij

/-- The public signatures of the terms are those of the functions of the program. -/
theorem hired_sigs (hfun : P.funs = hs.map (·.F)) (hh : ∀ x ∈ hs, x.Holds) : (weaving (entryWeave hs m ρ)).table.sigs = P.sigs := by
  funext f
  show ((none : Option (Pact Θf Empty)).map (·.sig)).or (((hired hs f).map Errand.task).map (·.pact.sig)) = (P.resolve f).map (·.sig)
  rw [hired_resolve hfun (fun x hx => (hh x hx).2.1)]
  unfold hired
  cases h : hs.filter fun x => decide (x.F.name = f) with
  | nil => rfl
  | cons x l =>
    cases l with
    | nil =>
      have : x ∈ hs.filter fun x => decide (x.F.name = f) := by rw [h]; exact .head _
      exact congrArg some (hh x (List.mem_filter.1 this).1).1.symm
    | cons => rfl

/-- What the entry owes on the empty history. -/
theorem entry_owed : (entryWeave hs m ρ).owed [] := ⟨fun _ h => absurd h List.not_mem_nil, Crew.governed_nil⟩

/-- Nothing changes at the start of the program: no other context lives (B1.6). -/
theorem initial_rests (hst : P.statics = []) {s' : Shared} (h : (concert hs).rely m ρ 0 P.initShared s') : s' = P.initShared := by
  rcases h with e | ⟨-, -, -, -, -, a, ha, hop⟩
  · exact e
  · have hS₀ : P.initShared.S = SC.ofS3 (S3.init []) := by unfold Program.initShared; rw [hst]
    have := hop.live
    rw [hS₀] at this
    have hl := lifeOf_ne_none.1 (show lifeOf (SC.ofS3 (S3.init [])) a ≠ none by rw [live_iff_life.1 this]; nofun)
    exact absurd (show a < 1 from hl) (by omega)

/-- **A program whose tasks keep their public contracts, and whose entry passes its check against them, is accepted with its concurrent terms** (B1.7; B7.1), on each machine: the acceptance covers every interleaving. -/
theorem Front.concurrent {E : Front} (hh : ∀ x ∈ hs, x.Holds) (hP : InitContract P) (hsi : P.Sited) (hfun : P.funs = hs.map (·.F)) (h₀ : (P.statics = [] ∧ P.params = [] ∧ ∀ x, P.entryEnv x = look E.names x) ∧ P.prep = [] ∧ P.status = none) (hE : E.Weaves P hs) :
    SafeConcurrent (concert hs) (fun ρ => weaving (entryWeave hs m ρ)) (Ext.empty Θf) m P := by
  obtain ⟨h₀, hprep, hstat⟩ := h₀
  have hE' := hE
  obtain ⟨⟨hu, hl, hn⟩, ⟨hsim, hplain⟩, hset, hex⟩ := hE
  split at hex
  · rename_i O hO
    obtain ⟨hra, hrq⟩ : (∀ i, (entrySense P).a i = i) ∧ ∀ i, (entrySense P).q i = i := entrySense_same h₀.1
    have hT : ∀ ρ, Tends (entryWeave hs m ρ) (E.loom hs) (entryGround hs ρ P) (entrySense P) := fun ρ => Front.tends h₀.1
    have hsame : onPlan (LVal.on (entrySense P)) P.entry = P.entry := by
      rw [plan_agree (φ := LVal.on (entrySense P)) (ψ := id) (P := plainLit) (fun v hv => ?_) _ hplain, plan_same]
      cases v with
      | data vs => exact congrArg LVal.data ((List.map_congr_left fun v hm => plainCodes_reads.lit (of_decide_eq_true (List.all_eq_true.1 hv v hm))).trans (List.map_id' vs))
      | desig a q => show LVal.desig _ _ = .desig a q; rw [hra, hrq]
      | desigs l => exact congrArg LVal.desigs ((List.map_congr_left fun t _ => Prod.ext (hra t.1) (hrq t.2)).trans (List.map_id' l))
    have hW : ∀ (b : Bool) (ρ : Roster), Derives (weaving (entryWeave hs m ρ)) (Ext.empty Θf) m 0 (under (entryWeave hs m ρ) b [] ((E.loom hs).facts (entryGround hs ρ P) (entrySense P) (hT ρ) [E.woven])) (.run P.entry)
        (outs (entryWeave hs m ρ) b [] (·.isNone) fun w => (E.loom hs).facts (entryGround hs ρ P) (entrySense P) (hT ρ) (leaving O w)) [] := fun b ρ => by
      have h₁ := Loom.exec_sound (m := m) (b := b) (hT := hT ρ) (ds := []) _ hO (fun w => w.isNone) (Loom.simple_frag (hT ρ).tasks.2.2 _ _ hsim)
      rw [hsame] at h₁; exact h₁
    -- the preparation
    let S₀ : ∀ ρ, Sure (entryWeave hs m ρ) := fun ρ => ⟨fun l pt => l = [] ∧ pt = ⟨fun _ => none, none, P.initShared⟩, fun l pt s' h hr => by
      obtain ⟨rfl, rfl⟩ := h
      rw [initial_rests h₀.1 hr]; exact ⟨rfl, rfl⟩⟩
    have henter : ∀ ρ, Legal 0 (.bootEnter P.params P.locals : Demand Θf) P.initShared ∧ ∀ o w st', Succ 0 (.bootEnter P.params P.locals : Demand Θf) P.initShared o w st' →
        ((E.loom hs).facts (entryGround hs ρ P) (entrySense P) (hT ρ) [E.woven]).holds [] ⟨P.entryEnv, none, st'⟩ ∧ st'.L = ⟨[], []⟩ := fun ρ => by
      obtain ⟨⟨hk, -, -⟩, -⟩ := init_contentInv hP
      have hstk : P.initShared.S.stk 0 = [0] := by unfold Program.initShared; rw [h₀.1]; rfl
      have hzero : P.initShared.S.P.length = 0 := by unfold Program.initShared; rw [h₀.1]; rfl
      have hpre : EnterPreC P.initShared.S 0 P.params P.locals := by
        rw [h₀.2.1, hl]
        exact ⟨by rw [hstk]; nofun, nofun, by rw [hzero]; exact upward_ok hu 0, nofun, enter_anchored hk (by rw [hstk]; nofun) nofun⟩
      refine ⟨⟨hpre, encap_of_no_entry rfl hpre, trivial⟩, fun o w st' hx => ?_⟩
      obtain ⟨α, hst⟩ := Front.starts (hs := hs) (ρ := ρ) hP h₀ hE' hx
      exact ⟨⟨_, .head _, hset, _, α, hst⟩, hst.among.here.lib⟩
    -- the end
    have hexit : ∀ ρ l pt, ((E.loom hs).facts (entryGround hs ρ P) (entrySense P) (hT ρ) (leaving O none)).holds l pt → Legal 0 (.bootExit : Demand Θf) pt.st ∧ ∀ o w st', Succ 0 (.bootExit : Demand Θf) pt.st o w st' → Aside 0 [] [] pt.st st' := fun ρ l pt ⟨R, hR, hset, E₁, α, hst⟩ => by
      obtain ⟨-, hcl⟩ := hex _ (mem_leaving.1 hR)
      obtain ⟨c₁, c₂⟩ := hcl E₁ (mem_endings hst.few)
      have hstk : pt.st.S.stk 0 = P.initShared.S.nF :: 0 :: [] := hst.lone _ rfl
      have hd : ∀ k < R.p.P.length, R.p.s.pframe k = some 1 → isLeaf R.p.P k → pt.st.V ((entrySense P).q k) ≠ some 49 := fun k hk hp hlf e => by
        have h₁ := hst.contents k hk hlf
        have h₂ := c₂ k hk hp
        rw [Pass.fills_at hk] at h₁
        cases hv : R.content E₁ k with
        | none => rw [hv] at h₁; exact h₁ e
        | some v =>
          rw [hv] at h₁ h₂
          exact h₂ (congrArg some (plainCodes_reads.due.1 (Option.some.inj (h₁.symm.trans e))))
      have hd' : ∀ k < (R.p.quit E₁).P.length, (R.p.quit E₁).s.pframe k = some 1 → isLeaf (R.p.quit E₁).P k → pt.st.V ((entrySense P).q k) ≠ some 49 := fun k hk hp hlf => hd k hk ((S3.pframe_congr (s := R.p.s) (s' := (R.p.quit E₁).s) rfl k).symm.trans hp) hlf
      refine ⟨boot_exits (hst.among.exits c₁ hstk hd') hst.among.here.lib, fun o w st' hsu => ?_⟩
      exact (hst.among.leaves (L := []) c₁ (SC.view_top hstk) (exit_pops hst.among.here.kernel hsu hstk).1 hd' nofun).1
    let A : ∀ (_ : Bool) ρ, (weaving (entryWeave hs m ρ)).Fact := fun b ρ => under (entryWeave hs m ρ) b [] ((E.loom hs).facts (entryGround hs ρ P) (entrySense P) (hT ρ) [E.woven])
    let C : ∀ (_ : Bool) ρ, (weaving (entryWeave hs m ρ)).Fact := fun b ρ => under (entryWeave hs m ρ) b [] ((E.loom hs).facts (entryGround hs ρ P) (entrySense P) (hT ρ) (leaving O none))
    let Q : ∀ (_ : Bool) ρ, Outs (weaving (entryWeave hs m ρ)) := fun b ρ => outs (entryWeave hs m ρ) b [] (·.isNone) fun w => (E.loom hs).facts (entryGround hs ρ P) (entrySense P) (hT ρ) (leaving O w)
    have hQ : ∀ b ρ C', Q b ρ none = some C' → C' = C b ρ := fun b ρ C' hC => (Option.some.inj ((outs_at (w := none) rfl).symm.trans hC)).symm
    refine ⟨fun ρ => ⟨rfl, rfl, rfl⟩, fun ρ => ⟨hP, hsi, nofun, fun f K hK => ?_, ⟨fun _ => under (entryWeave hs m ρ) false [] (S₀ ρ), A false ρ, C false ρ, Q false ρ, [], ⟨⟨[], rfl, entry_owed, rfl, rfl⟩, fun n => ?_, fun n src rg md h => ?_, fun pt hp => ?_, ?_⟩, hW false ρ, hQ false ρ, fun w => rfl, fun _ h => absurd h List.not_mem_nil⟩, ?_, ?_⟩,
      fun ρ => ⟨fun _ => under (entryWeave hs m ρ) true [] (S₀ ρ), A true ρ, C true ρ, Q true ρ, [], ?_⟩, fun ρ c s s' hi hop hg _ => concert_agrees.1 ρ c s s' hi hop hg, fun ρ a c s s' hac hl _ _ hop hg => concert_agrees.2 ρ a c s s' hac hl hop hg⟩
    · -- the functions that a launch starts
      obtain ⟨K', hK', e⟩ := Option.map_eq_some_iff.1 (show (hired hs f).map Errand.task = some K from hK)
      subst e
      obtain ⟨x, hx, hxn, hxK, hfl⟩ := hired_some hK'
      obtain ⟨g₁, g₂, g₃, g₄⟩ := hh x hx
      refine ⟨x.F, by rw [hired_resolve hfun (fun x hx => (hh x hx).2.1), hfl], ?_⟩
      subst hxK
      refine Errand.undertaken g₄ g₁ g₂ ?_ g₃ (fun u hu hun hk => ringed (hs := hs) (m := m) (ρ := ρ) ⟨rfl, rfl⟩ hu (by rw [hun, hxn]; exact hK') hk) fun _ _ _ _ => trivial
      rw [hired_sigs hfun hh]
      exact hsi.2 x.F (by rw [hfun]; exact List.mem_map_of_mem hx)
    · exact fun pt st' h hr => kept (W := entryWeave hs m ρ) _ [] pt st' h hr
    · rw [hprep] at h; cases h
    · obtain ⟨l, -, -, hp⟩ := hp
      obtain ⟨-, rfl⟩ := hp
      obtain ⟨h₁, h₂⟩ := henter ρ
      exact ⟨h₁, fun o w st' hx => ⟨[], rfl, entry_owed, (h₂ o w st' hx).1⟩⟩
    · rw [hstat]
      rintro pt ⟨l, -, -, hp⟩
      exact (hexit ρ l pt hp).1
    · rw [hstat]; exact nofun
    · unfold Program.Channeled; rw [hstat]; exact nofun
    · refine ⟨⟨[], rfl, entry_owed, rfl, rfl⟩, fun n src rg md h => (by rw [hprep] at h; cases h), fun pt hp => ?_, hW true ρ, hQ true ρ, fun w => rfl, fun _ h => absurd h List.not_mem_nil, ?_, fun B L pt h => B.2.1 L pt h, fun L h hm hD => (hD h hm).1, fun L h hm hD => (hD h hm).2, fun L h _ _ ht => absurd ht concert_silent⟩
      · obtain ⟨l, hL, -, hp⟩ := hp
        obtain ⟨-, rfl⟩ := hp
        obtain ⟨h₁, h₂⟩ := henter ρ
        exact ⟨h₁, fun o w st' hx => ⟨⟨[], rfl, entry_owed, (h₂ o w st' hx).1⟩, (h₂ o w st' hx).2, confinedF _⟩⟩
      · unfold Concert.Closes
        rw [hstat]
        rintro h pt ⟨l, -, -, hp⟩
        obtain ⟨g₁, g₂⟩ := hexit ρ l pt hp
        exact ⟨g₁, fun o w st' hx => ⟨g₂ o w st' hx, confinedF _⟩⟩
  · exact hex.elim

end

end Ern.Corpus.ControlFlow.Roles
