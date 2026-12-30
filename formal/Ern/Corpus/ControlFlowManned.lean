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

/-- The public contracts of the tasks of a program, by the names of their functions (B7.1). It says nothing of the functions. -/
abbrev Roll := List (Nat × Errand)

/-- The contract of the function that a name designates, if it designates one only. -/
def hired (ts : Roll) (f : Nat) : Option Errand := match ts.filter fun h => decide (h.1 = f) with
  | [h] => some h.2
  | _ => none

/-- A function that a launch starts, with its contract: what an implementation gives, and no client sees. -/
structure Hire (Φ : List Nat) where
  F : Func (Θo Φ) Empty
  K : Errand
  fuel : Nat := 60

/-- The contracts of these functions. -/
def roll (hs : List (Hire Φ)) : Roll := hs.map fun h => (h.F.name, h.K)

/-- **The public terms of a program** (B7.1): the contracts of its tasks; no mutex is registered; the entry touches its own things only; and it tolerates what the contracts of the created contexts guarantee. -/
def concertOf (tasks : Nat → Option (Task (Θo Φ) Empty)) : Concert (Θo Φ) Empty where
  tasks := tasks
  inv := fun _ s => s.L = ⟨[], []⟩
  gives := fun _ s s' => Aside 0 [] [] s s'
  takes := fun ρ s s' => ∃ a u K, a ≠ 0 ∧ s.S.Live a ∧ ρ a = some u ∧ tasks u.fn = some K ∧ K.gives (K.Lam u) u.creator u.args u.before s s'

def concert (ts : Roll) : Concert (Θo Φ) Empty := concertOf fun f => (hired ts f).map (·.task Φ)

/-- What is computed for one function. -/
def Hire.Holds (h : Hire Φ) : Prop := h.F.sig = h.K.sig ∧ h.F.Formed ∧ (h.K.sig.result = none ∧ h.K.sig.channel = none ∧ h.K.sig.endSelf = false) ∧ h.K.Serves h.F h.fuel

instance Hire.decHolds (h : Hire Φ) : Decidable h.Holds := by unfold Hire.Holds; infer_instance

section
variable {hs : List (Hire Φ)} {ts : Roll} {P : Program (Θo Φ) Empty} {m : Mach} {ρ : Roster}

theorem hired_some {f : Nat} {K : Errand} (h : hired (roll hs) f = some K) : ∃ x ∈ hs, x.F.name = f ∧ x.K = K ∧ hs.filter (fun h => decide (h.F.name = f)) = [x] := by
  unfold hired roll at h
  rw [List.filter_map, show ((fun h : Nat × Errand => decide (h.1 = f)) ∘ fun h : Hire Φ => (h.F.name, h.K)) = fun x => decide (x.F.name = f) from rfl] at h
  cases hx : hs.filter fun h => decide (h.F.name = f) with
  | nil => rw [hx] at h; cases h
  | cons x l =>
    cases l with
    | nil =>
      rw [hx] at h
      cases h
      have : x ∈ hs.filter fun h => decide (h.F.name = f) := by rw [hx]; exact .head _
      exact ⟨x, (List.mem_filter.1 this).1, by simpa using (List.mem_filter.1 this).2, rfl, rfl⟩
    | cons => rw [hx] at h; cases h

theorem hired_resolve (hP : P.funs = hs.map (·.F)) (ha : ∀ x ∈ hs, x.F.Formed) (f : Nat) : P.resolve f = match hs.filter fun h => decide (h.F.name = f) with
    | [x] => some x.F
    | _ => none := by
  unfold Program.resolve
  rw [hP, List.filter_map]
  rw [show ((fun g : Func (Θo Φ) Empty => decide (g.name = f)) ∘ fun x : Hire Φ => x.F) = fun x => decide (x.F.name = f) from rfl]
  cases h : hs.filter fun x => decide (x.F.name = f) with
  | nil => rfl
  | cons x l =>
    cases l with
    | nil =>
      have : x ∈ hs.filter fun x => decide (x.F.name = f) := by rw [h]; exact .head _
      exact ite_eq_left (ha x (List.mem_filter.1 this).1)
    | cons => rfl

/-- A step of another context, in the interference that the terms allow (B7.1). -/
theorem concert_step {c : Nat} {s s' : Shared} (h : (concert (Φ := Φ) ts).rely m ρ c s s') : s' = s ∨ ((IdsBound s'.S ∧ s'.L = ⟨[], []⟩) ∧ (∃ (b : Nat) (d : Demand (Θo Φ)) (o : Obs) (w : Edge × Option LVal), b ≠ c ∧ Succ b d s o w s') ∧ (concert (Φ := Φ) ts).Takes ρ c s s' ∧ (concert (Φ := Φ) ts).Staffed ρ s' ∧ s.S.Live c) := by
  rcases h with e | ⟨hl, -, hi', hst, ht, a, ha, hop⟩
  · exact .inl e
  · obtain ⟨d, o, w, -, -, hs, -⟩ := hop.op
    exact .inr ⟨⟨succ_idsBound (show DDSound (Θo Φ).ks.toK from fun _ _ h => h.elim) hop.kernel hs hop.ids, hi'⟩, ⟨a, d, o, w, ha, hs⟩, ht, hst, hl⟩

/-- The contracts tolerate what the terms allow around a created context. -/
theorem ringed {T : Table (Θo Φ) Empty} (hT : T.rely = (concert (Φ := Φ) ts).rely m ρ ∧ T.cast = ρ) {u : TaskUse} (hu : ρ u.ctx = some u) {K : Errand} (hK : hired ts u.fn = some K) (hk : KInvCA u.before.S) : Ringed T u := fun s s' h => by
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
    exact h₃ u (K.task Φ) hu (by show (hired ts u.fn).map _ = _; rw [hK]; rfl)

/-- The guarantee of each participant keeps the common invariant, and each other one tolerates it (B7.1). -/
theorem concert_agrees : (∀ ρ c s s', (concert (Φ := Φ) ts).inv ρ s → (concert (Φ := Φ) ts).Operates m ρ c s s' → (concert (Φ := Φ) ts).Gives ρ c s s' → (concert (Φ := Φ) ts).inv ρ s') ∧
    ∀ ρ a c s s', a ≠ c → s.S.Live c → (concert (Φ := Φ) ts).Operates m ρ a s s' → (concert (Φ := Φ) ts).Gives ρ a s s' → (concert (Φ := Φ) ts).Takes ρ c s s' := by
  have key : ∀ {ρ : Roster} {c : Nat} {s s' : Shared}, c ≠ 0 → (concert (Φ := Φ) ts).Operates m ρ c s s' → (concert (Φ := Φ) ts).Gives ρ c s s' → ∃ u K, ρ c = some u ∧ u.ctx = c ∧ (concert (Φ := Φ) ts).tasks u.fn = some K ∧ K.gives (K.Lam u) u.creator u.args u.before s s' ∧ ∃ L Y, Aside c L Y s s' := fun {ρ c s s'} hc hop hg => by
    obtain ⟨u, K, h₁, h₂, h₃, -⟩ := hop.staffed c hc (by rw [live_iff_life.1 hop.live]; nofun)
    unfold Concert.Gives at hg
    rw [ite_eq_right hc] at hg
    have hg := hg u K h₁ h₃.task
    refine ⟨u, K, h₁, h₂, h₃.task, hg, ?_⟩
    obtain ⟨K', hK', e⟩ := Option.map_eq_some_iff.1 (show (hired ts u.fn).map (·.task Φ) = some K from h₃.task)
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
      obtain ⟨K', hK', e⟩ := Option.map_eq_some_iff.1 (show (hired ts u.fn).map (·.task Φ) = some K from hK)
      subst e
      obtain ⟨u', -, h₁, h₂, -⟩ := hop.staffed c hc (by rw [live_iff_life.1 hl]; nofun)
      cases hu.symm.trans h₁
      show Tolerates u.before s s'
      by_cases ha : a = 0
      · subst ha; exact ⟨0, [], [], fun e => hac (e.trans h₂), hg⟩
      · obtain ⟨-, -, -, -, -, -, L, Y, hA⟩ := key ha hop hg
        exact ⟨a, L, Y, fun e => hac (e.trans h₂), hA⟩

/-- The contract of each task permits no `trap`. -/
theorem concert_silent {ρ : Roster} {h : Past (Θo Φ) Empty} : ¬ ((concert (Φ := Φ) ts).crew ρ).MayTrap h := fun ⟨_, u, K, _, ⟨_, _, hK⟩, ht⟩ => by
  obtain ⟨K', -, e⟩ := Option.map_eq_some_iff.1 (show (hired ts u.fn).map (·.task Φ) = some K from hK)
  subst e; exact ht

/-- The literals of a plan are plain, those of its deferred actions included. -/
def planLit : Plan (Θo Φ) Empty → Bool
  | .register a p => (a.prep.all fun e => Opd.All plainLit e.2) && a.region.unit.isNone && a.region.ends.all (fun e => endAll plainLit e.2) && planLit p
  | .scope d p => d.unit.isNone && d.ends.all (fun e => endAll plainLit e.2) && planLit p
  | .op h _ p q => headAll plainLit h && planLit p && planLit q
  | .seq p q | .edge _ p q => planLit p && planLit q
  | .cond t p q => Opd.All plainLit t && planLit p && planLit q
  | .loop p => planLit p
  | .block _ _ p => planLit p
  | .exit _ e => e.all (Opd.All plainLit)
  | .intro _ e => Opd.All plainLit e
  | .call c | .launch c _ => callAll plainLit c
  | .skip | .trap => true

/-- The identity on the literals does not change a head, for any contracts. -/
theorem head_kept {Θ : Contracts} {X : Type} (h : Head Θ X) : onHead id h = h := by
  cases h with
  | split d rs => simp only [onHead, opd_same]; congr 1; exact (List.map_congr_left fun l _ => opds_same l).trans (List.map_id' rs)
  | mutex o => cases o <;> simp [onHead, MutexOp.map, opd_same]
  | _ => simp [onHead, opd_same, end_same, opds_same]

/-- An interpretation of the literals that changes no plain one does not change such a plan. -/
theorem plan_literal {φ : LVal → LVal} (h : ∀ v, plainLit v = true → φ v = v) : ∀ {p : Plan (Θo Φ) Empty}, planLit p = true → onPlan φ p = p := by
  have hh : ∀ v, plainLit v = true → φ v = id v := h
  have scp : ∀ {d : ScopeDecl}, d.unit.isNone = true → d.ends.all (fun e => endAll plainLit e.2) = true → onScope φ d = d := fun {d} h₁ h₂ => by
    obtain ⟨i, r, u, ns, es⟩ := d
    cases u with
    | some => cases h₁
    | none =>
      have fine : ∀ {e : EndOp}, endAll plainLit e = true → onEnd φ e = e := fun {e} he => by
        cases e with
        | release o | endV o => exact congrArg _ ((opd_agree hh he).trans (opd_same o))
      have : (es.map fun e => (e.1, onEnd φ e.2)) = es := by
        refine (List.map_congr_left (g := id) fun e he => ?_).trans (List.map_id es)
        exact Prod.ext rfl (fine (List.all_eq_true.1 h₂ e he))
      simp [onScope, this]
  intro p
  induction p with
  | skip | trap => exact fun _ => rfl
  | op hd x p q ih₁ ih₂ =>
    intro h; simp only [planLit, Bool.and_eq_true] at h
    simp only [onPlan, ih₁ h.1.2, ih₂ h.2, (head_agree hh h.1.1).trans (head_kept hd)]
  | seq p q ih₁ ih₂ | edge _ p q ih₁ ih₂ =>
    intro h; simp only [planLit, Bool.and_eq_true] at h
    simp only [onPlan, ih₁ h.1, ih₂ h.2]
  | cond t p q ih₁ ih₂ =>
    intro h; simp only [planLit, Bool.and_eq_true] at h
    simp only [onPlan, ih₁ h.1.2, ih₂ h.2, (opd_agree hh h.1.1).trans (opd_same t)]
  | loop p ih | block _ _ p ih => intro h; simp only [onPlan, ih h]
  | exit w e => intro h; simp only [onPlan, (opt_agree hh h).trans (opt_same e)]
  | intro x e => intro h; simp only [onPlan, (opd_agree hh h).trans (opd_same e)]
  | call c | launch c _ => intro h; simp only [onPlan, (call_agree hh h).trans (call_same c)]
  | scope d p ih => intro h; simp only [planLit, Bool.and_eq_true] at h; simp only [onPlan, ih h.2, scp h.1.1 h.1.2]
  | register a p ih =>
    intro h; simp only [planLit, Bool.and_eq_true] at h
    obtain ⟨s, e, ps, d⟩ := a
    have h₁ : (ps.map fun e => (e.1, onOpd φ e.2)) = ps := by
      refine (List.map_congr_left (g := id) fun e he => ?_).trans (List.map_id ps)
      exact Prod.ext rfl ((opd_agree hh (List.all_eq_true.1 h.1.1.1 e he)).trans (opd_same e.2))
    simp only [onPlan, ih h.2]
    simp [onAct, h₁, scp h.1.1.2 h.1.2]

/-! ## The entry (B1.6; B7.13) -/

/-- The data of the entry at its start: its frame alone, and other contexts can come. -/
def Front.woven (E : Front) : Pass where
  p := { E.start.p with solo := false }
  V := E.start.V
  env := E.names

/-- The start of the program, for the ordinary contracts: its statics, its contents, and the frame of its entry. -/
def _root_.Ern.ControlFlow.Program.plain {Φ : List Nat} (P : Program (Θo Φ) Empty) : Program Θf Empty := { statics := P.statics, initV := P.initV, params := P.params, locals := P.locals, entryEnv := P.entryEnv, entry := .skip }

/-- The sums of small literals, which the entry can compute (B1.4.6). -/
def plainSums : List (Nat × Nat × Nat) := (List.range 25).flatMap fun a => (List.range 24).map fun b => (a, b, a + b)

theorem plain_sums {ν : Nat → Nat} (h : Reads ν) : ∀ t ∈ plainSums, ν t.2.2 = ν t.1 + ν t.2.1 ∧ ν t.2.2 < 49 := fun t ht => by
  obtain ⟨a, ha, ht⟩ := List.mem_flatMap.1 ht
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
  have ha := List.mem_range.1 ha
  have hb := List.mem_range.1 hb
  show ν (a + b) = ν a + ν b ∧ ν (a + b) < 49
  rw [h.lit (by omega), h.lit (by omega), h.lit (by omega)]; exact ⟨rfl, by omega⟩

/-- What is fixed for the entry. -/
def Front.loom (E : Front) (ts : Roll) (acts : List (ActDecl × Plan (Θo Φ) Empty) := []) : Loom Φ where
  K := { sums := plainSums }
  n := (tops E.shape).length
  errands := hired ts
  hints := E.sheet.hints
  acts := acts
  flags := Φ

/-- The conditions of the O7 of the entry (B7.9; B7.13): whichever created contexts have ended, it has yielded nothing any more, and no content of its frame owes its end. -/
def Pass.closes (R : Pass) : Prop := ∀ E ∈ R.endings, (R.p.quit E).ending ∧ ∀ k < R.p.P.length, R.p.s.pframe k = some 1 → R.content E k ≠ some 49

instance Pass.decCloses (R : Pass) : Decidable R.closes := by unfold Pass.closes; infer_instance

/-- **What is computed for the entry**: its execution on the data, by the public contracts of what it launches, ends normally, in data from which its O7 is legal. -/
def Front.Weaves (E : Front) (P : Program (Θo Φ) Empty) (ts : Roll) (acts : List (ActDecl × Plan (Θo Φ) Empty) := []) : Prop :=
  (Upward E.shape ∧ P.locals = E.shape.at 0 ∧ (∀ e ∈ E.names, inside (tops E.shape).length e.2 = true ∧ plainLit e.2 = true) ∧ ∀ l ∈ Φ, l < E.shape.length) ∧ ((E.loom ts acts).simple (·.isNone) P.entry = true ∧ planLit P.entry = true) ∧ ((E.loom ts acts).settled E.woven ∧ ∀ k < E.woven.p.P.length, E.woven.p.s.pframe k = some 1) ∧
  match (E.loom ts acts).exec E.sheet.fuel false P.entry [{ R := E.woven }] with
  | some O => ∀ x ∈ O, x.1 = none ∧ x.2.R.closes
  | none => False

instance Front.decWeaves (E : Front) (P : Program (Θo Φ) Empty) (ts : Roll) (acts : List (ActDecl × Plan (Θo Φ) Empty)) : Decidable (E.Weaves P ts acts) := by
  unfold Front.Weaves Upward
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_))
  split <;> infer_instance

/-- The judgment of the entry: each prefix satisfies the guarantee and the discipline, and the code respects the authorities `ds`. -/
def entryWeave (ts : Roll) (m : Mach) (ρ : Roster) (ds : List Nat := []) : Weave (Θo Φ) where
  ctx := 0
  rely := (concert (Φ := Φ) ts).rely m ρ
  tasks := (concert (Φ := Φ) ts).tasks
  cast := ρ
  owed h := (∀ y ∈ h, Aside 0 [] [] y.pre y.post) ∧ ((concert (Φ := Φ) ts).crew ρ).Governed 0 h
  dest := ds

def entryGround (ts : Roll) (ρ : Roster) (P : Program (Θo Φ) Empty) : Ground Φ := { ctx := 0, tasks := (concert (Φ := Φ) ts).tasks, cast := ρ, frame := some (P.initShared.S.nF, [0]), based := List.range P.statics.length }

theorem Aside.empty {a : Nat} {s s' : Shared} {L Y : List Nat} (h : Aside a L Y s s') (hL : L = []) (hY : Y = []) : Aside a [] [] s s' := by subst hL; subst hY; exact h

/-- Data of a creator that has these functions fit the terms of the entry, if the interpretation of the roles is the identity. -/
theorem entry_tends {G : Loom Φ} {r : Sense} (hr : ((∀ i, r.a i = i) ∧ ∀ i, r.q i = i) ∧ Reads r.v) (hG : ((∀ t ∈ G.K.sums, t ∈ plainSums) ∧ G.K.out = []) ∧ G.sent = false ∧ G.L = [] ∧ G.Y = [] ∧ G.errands = hired ts ∧ (∀ x ∈ G.dest, x < G.n) ∧ G.flags = Φ) : Tends (entryWeave (Φ := Φ) ts m ρ G.dest) G (entryGround ts ρ P) r := by
  obtain ⟨⟨hra, hrq⟩, hrv⟩ := hr
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := hG
  refine ⟨rfl, ⟨hrv, fun t ht => plain_sums hrv t (g₁.1 t ht), fun q i _ => by rw [hrq, hrq]⟩, g₁.2, by rw [g₄]; nofun, fun k => by rw [hrq, g₇], fun s s' h => ?_, fun _ => rfl, fun _ _ => Nat.zero_le _, fun h => absurd rfl h, ⟨rfl, rfl, fun f K h => by rw [g₅] at h; show (hired ts f).map _ = _; rw [h]; rfl⟩, fun _ _ _ => trivial, fun _ => ⟨g₃, g₄⟩, ⟨(List.map_congr_left fun x _ => hra x).trans (List.map_id' _) |>.symm, g₆⟩, fun {l d o s s'} hl ho => ?_⟩
  · rw [g₂]
    rcases concert_step h with e | ⟨h₁, h₂, h₃, -⟩
    · exact .inl e
    · exact .inr ⟨h₁, h₂, h₃⟩
  · refine ⟨fun y hy => ?_, Crew.governed_snoc hl.2 (fun d' o' e => ?_) (confined_free _)⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hl.1 y hy
      · cases List.mem_singleton.1 hy
        have := ho.aside
        rw [g₃, g₄] at this
        exact this
    · cases (show (⟨.op _ (.core d) _ _ _, s, s'⟩ : Rec (Θo Φ) Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); exact ho.orderly

theorem Front.tends {E : Front} {acts : List (ActDecl × Plan (Θo Φ) Empty)} (hst : P.statics = []) : Tends (entryWeave (Φ := Φ) ts m ρ) (E.loom ts acts) (entryGround ts ρ P) (entrySense P.plain) :=
  entry_tends (G := E.loom ts acts) ⟨entrySense_same hst, plainCodes_reads⟩ ⟨⟨fun _ h => h, rfl⟩, rfl, rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩

/-- A pattern without external role is one beside other contexts. -/
theorem Here.opened {p : Pat} {α π : Nat → Nat} {st : Shared} {c : Nat} (h : Here p α π st c) (hsolo : p.solo = true) (he : p.ext = 0) : Here { p with solo := false } α π st c := by
  have hf := h.fit
  have no : ∀ {i}, ¬ p.Lent i := fun {i} hl => by have := hl.1; rw [hsolo] at this; cases this
  exact ⟨{ hf with
    spot := fun q r hr => let ⟨z, h₁, h₂, h₃⟩ := hf.spot q r hr; ⟨z, h₁, .inl (h₂.resolve_right fun h => by rw [hsolo] at h; cases h.1), h₃⟩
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
theorem Front.starts {E : Front} {acts : List (ActDecl × Plan (Θo Φ) Empty)} (hP : InitContract P) (h₀ : P.statics = [] ∧ P.params = [] ∧ ∀ x, P.entryEnv x = look E.names x) (hl : Upward E.shape ∧ P.locals = E.shape.at 0 ∧ (∀ e ∈ E.names, inside (tops E.shape).length e.2 = true ∧ plainLit e.2 = true) ∧ ∀ l ∈ Φ, l < E.shape.length) (hset : (E.loom ts acts).settled E.woven ∧ ∀ k < E.woven.p.P.length, E.woven.p.s.pframe k = some 1) {o : Obs} {w : Edge × Option LVal} {st : Shared} (hsu : Succ 0 (.bootEnter P.params P.locals : Demand (Θo Φ)) P.initShared o w st) :
    ∃ α V, Sane Φ st ∧ Overlay Φ st V ∧ Stands (E.loom ts acts) (entryGround ts ρ P) (entrySense P.plain) E.woven (fun _ => false) α ⟨P.entryEnv, none, st.over V⟩ := by
  obtain ⟨hu, hl, hn, hΦ⟩ := hl
  obtain ⟨hset, hhome⟩ := hset
  -- the start is that of an ordinary program
  have hv₀ : ∀ l, P.initV l = none := fun l => Classical.byContradiction fun hv => by
    have hc : l < P.initShared.S.P.length := ((hP.sources l).1 hv).2.1.lt
    unfold Program.initShared at hc; rw [h₀.1] at hc; exact absurd hc (Nat.not_lt_zero _)
  have hP' : InitContract P.plain := init_of h₀.1 hv₀
  obtain ⟨⟨hk₀, hat₀, hst₀⟩, -⟩ := init_contentInv hP
  obtain ⟨⟨-, -, hst₁⟩, -⟩ := init_contentInv hP'
  have hV₀ : Overlay Φ P.initShared P.initV := ⟨fun _ _ => rfl, fun l _ => by rw [hv₀]; nofun, hst₁, fun l v e => by rw [hv₀] at e; cases e⟩
  have hsu₀ := hsu
  obtain ⟨V, hV', hsu, hL'⟩ := dry_step (F := Φ) (d := .bootEnter P.params P.locals) trivial hV₀ (fun _ _ _ e => by cases e) hk₀ hat₀ hsu₀
  have hsa : Sane Φ st := let ⟨h₁, h₂⟩ := storedInv_preserved hk₀ hat₀ hst₀ hsu₀; ⟨h₁, h₂, hL', valid_succ hsu₀ fun l v (e : P.initV l = some v) => by rw [hv₀] at e; cases e⟩
  obtain ⟨hra, hrq⟩ : (∀ i, (entrySense P.plain).a i = i) ∧ ∀ i, (entrySense P.plain).q i = i := entrySense_same h₀.1
  obtain ⟨hpay, α, a₁, a₂, hH, hV, henv, hin, -, hserv, -⟩ := front_at (P := P.plain) hP' h₀ hu hl hn hsu
  have hS₀ : P.initShared.S = SC.ofS3 (S3.init []) := by unfold Program.initShared; rw [h₀.1]
  have hP₀ : P.initShared.S.P.length = 0 := by rw [hS₀]; rfl
  have lA : E.start.p.A.length = (tops E.shape).length := by simp [Front.start, Pat.extend, alone₀]
  have hα : ∀ i < E.start.p.A.length, α i = (entrySense P.plain).a i := fun i hi => a₁ i (lA ▸ hi)
  have hS : st.S = enterEffC P.initShared.S 0 P.params P.locals := (kout_ok hsu₀.1 hsu₀.2.2.1).2.2.2
  have hD : ∀ r, st.S.D r = [] := fun r => by
    rw [hS]
    show (if P.initShared.S.P.length ≤ r then _ else _) = _
    rw [hP₀, ite_eq_left (Nat.zero_le _)]
  have hH' := (hH.opened rfl rfl)
  have hC : st.S.C.length = 1 := by rw [hS]; show (P.initShared.S.C.modify _ _).length = 1; rw [List.length_modify, hS₀]; rfl
  have hs₂ := hset.2
  rw [ite_eq_right (show ¬ (E.loom ts acts).sent = true from nofun)] at hs₂
  obtain ⟨hs₂, -⟩ := hs₂
  have hs₂ := hs₂ _ (mem_endings (n := 0) (E := fun _ => false) fun _ _ => rfl)
  rw [Pat.quit_none] at hs₂
  have hPl : st.S.P.length = E.shape.length := by rw [hS]; show (enterP P.initShared.S.flat P.locals).length = _; rw [Frames.enterP_len, show P.initShared.S.flat.P.length = 0 from hP₀, hl]; simp [UnitShape.at]
  refine ⟨α, V, hsa, hV', rfl, ⟨a₁, a₂⟩, ?_, fun k hk hlf => ?_, henv, hin, fun _ _ => rfl, nofun, fun _ => ⟨hC, rfl⟩, fun l hl => ?_, fun _ i j hij hj => ?_, ⟨Nat.zero_le _, fun q hq => (by have hq : q ∈ List.range P.statics.length := hq; rw [h₀.1] at hq; cases hq), fun l hl => by show l < st.S.P.length; rw [hPl]; exact hΦ l hl, nofun⟩⟩
  · rw [Pat.quit_none]
    refine ⟨hH', fun i y n hi hy ya hh => ?_, fun k hk hne => absurd (hhome k hk) hne, fun o ho => absurd (show o < 0 from ho) (Nat.not_lt_zero _), fun r _ _ => hD r, fun e => absurd (show false = true from e) nofun⟩
    have := hs₂.2.1 i (lt_of_getElem? hy) hi y hy ya
    rw [hh] at this; exact absurd this (Nat.not_lt_zero _)
  · rw [Pass.fills_at hk, Pass.content_free (E := fun _ => false) fun j kd _ _ e => (by cases e)]; exact hV k hk hlf
  · cases hl
    have := (hserv _ rfl).within.stacks 0
    rw [ite_eq_left rfl] at this
    refine this.trans ?_
    show _ :: P.initShared.S.stk 0 = _
    rw [show P.initShared.S.stk 0 = [0] by rw [hS₀]; rfl]; rfl
  · rw [hα i (Nat.lt_trans hij hj), hα j hj, hra, hra]; exact hij

/-- The public signatures of the terms are those of the functions of the program. -/
theorem hired_sigs (hfun : P.funs = hs.map (·.F)) (hh : ∀ x ∈ hs, x.Holds) (hts : ts = roll hs) : (weaving (entryWeave (Φ := Φ) ts m ρ)).table.sigs = P.sigs := by
  subst hts
  funext f
  show ((none : Option (Pact (Θo Φ) Empty)).map (·.sig)).or (((hired (roll hs) f).map (·.task Φ)).map (·.pact.sig)) = (P.resolve f).map (·.sig)
  rw [hired_resolve hfun (fun x hx => (hh x hx).2.1)]
  unfold hired roll
  rw [List.filter_map, show ((fun h : Nat × Errand => decide (h.1 = f)) ∘ fun h : Hire Φ => (h.F.name, h.K)) = fun x => decide (x.F.name = f) from rfl]
  cases h : hs.filter fun x => decide (x.F.name = f) with
  | nil => rfl
  | cons x l =>
    cases l with
    | nil =>
      have : x ∈ hs.filter fun x => decide (x.F.name = f) := by rw [h]; exact .head _
      exact congrArg some (hh x (List.mem_filter.1 this).1).1.symm
    | cons => rfl

/-- What the entry owes on the empty history. -/
theorem entry_owed {ds : List Nat} : (entryWeave (Φ := Φ) ts m ρ ds).owed [] := ⟨fun _ h => absurd h List.not_mem_nil, Crew.governed_nil⟩

/-- Nothing changes while the entry is the only context (B1.6). -/
theorem alone_rests {st s' : Shared} (hst : st.S.C.length = 1) (h : (concert (Φ := Φ) ts).rely m ρ 0 st s') : s' = st := by
  rcases h with e | ⟨-, -, -, -, -, a, ha, hop⟩
  · exact e
  · have hl := lifeOf_ne_none.1 (show lifeOf st.S a ≠ none by rw [live_iff_life.1 hop.live]; nofun)
    omega

/-- What the end of the code of the entry must give, from the fact `C` (B1.6; B4.6.1; B5.9.1; B7.13): its O7 is legal and touches its own things only; before it, the O4 of its status, if it has one, which is then autonomous in the base. -/
def Epilogue {W : Weave (Θo Φ)} (P : Program (Θo Φ) Empty) (C : Guise W) : Prop := match P.status with
  | none => ∀ as l pt, C.holds as l pt → Legal 0 (.bootExit : Demand (Θo Φ)) pt.st ∧ ∀ o w st', Succ 0 (.bootExit : Demand (Θo Φ)) pt.st o w st' → Aside 0 [] [] pt.st st'
  | some t => ∃ M : Guise W, (∀ as l pt, W.owed l → C.holds as l pt → Legal 0 (t.demand : Demand (Θo Φ)) pt.st ∧
      ∀ o w st', Succ 0 (t.demand : Demand (Θo Φ)) pt.st o w st' → W.owed (l ++ [Rec.of 0 t.demand o pt.st st']) ∧ M.holds as (l ++ [Rec.of 0 t.demand o pt.st st']) { pt with st := st' }) ∧
      ∀ as l pt, M.holds as l pt → Legal 0 (.bootExit : Demand (Θo Φ)) pt.st ∧ ∀ o w st', Succ 0 (.bootExit : Demand (Θo Φ)) pt.st o w st' → Aside 0 [] [] pt.st st' ∧ Autonomous (Θ := Θo Φ) st' t.d ∧ ∃ x, t.Carries st' x

/-- The judgment of the entry of a program whose functions have the contracts `R`, for each family of created contexts (B4.3; B7.1). -/
def manned (R : Roster → Nat → Option (Pact (Θo Φ) Empty)) (ts : Roll) (m : Mach) (ds : List Nat) (ρ : Roster) : Weave (Θo Φ) := { entryWeave (Φ := Φ) ts m ρ ds with pacts := R ρ }

/-- **A program whose functions and whose tasks keep their public contracts, and whose entry is derived against them, is accepted with its concurrent terms** (B1.7; B4.3; B7.1), on each machine: the acceptance covers every interleaving. The start of the entry (`S₀`, B1.6) and its end (`Epilogue`) are those of its statics and of its status. -/
theorem _root_.Ern.ControlFlow.Program.composed {R : Roster → Nat → Option (Pact (Θo Φ) Empty)} {ds : List Nat} {A₀ : ∀ ρ, Guise (manned R ts m ds ρ)} {Q₀ : ∀ ρ, Option Way → Guise (manned R ts m ds ρ)} (hh : ∀ x ∈ hs, x.Holds) (hP : InitContract P) (hsi : P.Sited) (hfun : ∀ f K, hired ts f = some K → ∃ x ∈ hs, x.F.name = f ∧ x.K = K ∧ P.resolve f = some x.F)
    (hsg : ∀ ρ, (weaving (manned R ts m ds ρ)).table.sigs = P.sigs) (hver : ∀ ρ f K, R ρ f = some K → ∃ F, P.resolve f = some F ∧ Verified (weaving (manned R ts m ds ρ)).table (Ext.empty (Θo Φ)) m K F)
    (hW : ∀ (b : Bool) (ρ : Roster), Derives (weaving (manned R ts m ds ρ)) (Ext.empty (Θo Φ)) m 0 (under (manned R ts m ds ρ) b [] (A₀ ρ)) (.run P.entry) (outs (manned R ts m ds ρ) b [] (·.isNone) (Q₀ ρ)) [])
    (S₀ : ∀ ρ, Nat → Guise (manned R ts m ds ρ)) (b₀ : ∀ ρ, (S₀ ρ 0).holds [] [] ⟨fun _ => none, none, P.initShared⟩)
    (b₁ : ∀ ρ n src rg md, P.prep[n]? = some (src, rg, md) → ∀ as l pt, (S₀ ρ n).holds as l pt → Legal 0 (.bootDerive src rg md : Demand (Θo Φ)) pt.st ∧ ∀ o w st', Succ 0 (.bootDerive src rg md : Demand (Θo Φ)) pt.st o w st' → (S₀ ρ (n + 1)).holds as l { pt with st := st' })
    (b₂ : ∀ ρ as l pt, (S₀ ρ P.prep.length).holds as l pt → Legal 0 (.bootEnter P.params P.locals : Demand (Θo Φ)) pt.st ∧ ∀ o w st', Succ 0 (.bootEnter P.params P.locals : Demand (Θo Φ)) pt.st o w st' → (A₀ ρ).holds as l ⟨P.entryEnv, none, st'⟩ ∧ st'.L = ⟨[], []⟩)
    (he : ∀ ρ, Epilogue P (Q₀ ρ none)) (hds : (∀ t ∈ P.status, t.r ∈ ds) ∧ P.Channeled) :
    SafeConcurrent (concert (Φ := Φ) ts) (fun ρ => weaving (manned R ts m ds ρ)) (Ext.empty (Θo Φ)) m P := by
  let A : ∀ (_ : Bool) ρ, (weaving (manned R ts m ds ρ)).Fact := fun b ρ => under (manned R ts m ds ρ) b [] (A₀ ρ)
  let C : ∀ (_ : Bool) ρ, (weaving (manned R ts m ds ρ)).Fact := fun b ρ => under (manned R ts m ds ρ) b [] (Q₀ ρ none)
  let Q : ∀ (_ : Bool) ρ, Outs (weaving (manned R ts m ds ρ)) := fun b ρ => outs (manned R ts m ds ρ) b [] (·.isNone) (Q₀ ρ)
  have hQ : ∀ b ρ C', Q b ρ none = some C' → C' = C b ρ := fun b ρ C' hC => (Option.some.inj ((outs_at (w := none) rfl).symm.trans hC)).symm
  refine ⟨fun ρ => ⟨rfl, rfl, rfl⟩, fun ρ => ⟨hP, hsi, hver ρ, fun f K hK => ?_, ⟨fun n => under (manned R ts m ds ρ) false [] (S₀ ρ n), A false ρ, C false ρ, Q false ρ, [], ⟨⟨[], [], ⟨rfl, rfl⟩, entry_owed (m := m) (ρ := ρ) (ds := ds), b₀ ρ⟩, fun n => ?_, fun n src rg md h pt hp => ?_, fun pt hp => ?_, ?_⟩, hW false ρ, hQ false ρ, fun w => rfl, fun _ h => absurd h List.not_mem_nil⟩, fun t ht k Rs pt hg => hg t.r (hds.1 t ht), hds.2⟩,
    fun ρ => ⟨fun n => under (manned R ts m ds ρ) true [] (S₀ ρ n), A true ρ, C true ρ, Q true ρ, [], ?_⟩, fun ρ c s s' hi hop hg _ => concert_agrees.1 ρ c s s' hi hop hg, fun ρ a c s s' hac hl _ _ hop hg => concert_agrees.2 ρ a c s s' hac hl hop hg⟩
  · -- the functions that a launch starts
    obtain ⟨K', hK', e⟩ := Option.map_eq_some_iff.1 (show (hired ts f).map (·.task Φ) = some K from hK)
    subst e
    obtain ⟨x, hx, hxn, hxK, hfl⟩ := hfun f K' hK'
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hh x hx
    refine ⟨x.F, hfl, ?_⟩
    subst hxK
    refine Errand.undertaken g₄ g₁ g₂ ?_ g₃ (fun u hu hun hk => ringed (ts := ts) (m := m) (ρ := ρ) ⟨rfl, rfl⟩ hu (by rw [hun, hxn]; exact hK') hk) fun _ _ _ _ => trivial
    rw [hsg ρ]
    exact hsi.2 x.F (resolve_some hfl).1
  · exact fun pt st' h hr => kept (W := manned R ts m ds ρ) _ [] pt st' h hr
  · obtain ⟨as, l, hL, ho, hp⟩ := hp
    obtain ⟨h₁, h₂⟩ := b₁ ρ n src rg md h as l pt hp
    exact ⟨h₁, fun o w st' hx => ⟨as, l, hL, ho, h₂ o w st' hx⟩⟩
  · obtain ⟨as, l, hL, ho, hp⟩ := hp
    obtain ⟨h₁, h₂⟩ := b₂ ρ as l pt hp
    exact ⟨h₁, fun o w st' hx => ⟨as, l, hL, ho, (h₂ o w st' hx).1⟩⟩
  · have he := he ρ
    unfold Epilogue at he
    split at he
    · rename_i hst; rw [hst]
      rintro pt ⟨as, l, -, -, hp⟩
      exact (he as l pt hp).1
    · rename_i t hst; rw [hst]
      obtain ⟨M, m₁, m₂⟩ := he
      refine ⟨under (manned R ts m ds ρ) false [] M, fun pt st' h hr => kept (W := manned R ts m ds ρ) _ [] pt st' h hr, ?_, ?_⟩
      · rintro pt ⟨as, l, hL, ho, hp⟩
        obtain ⟨g₁, g₂⟩ := m₁ as l pt ho hp
        exact ⟨g₁, fun o w st' hx => ⟨as, _, hL.extend, g₂ o w st' hx⟩⟩
      · rintro pt ⟨as, l, -, -, hp⟩
        obtain ⟨g₁, g₂⟩ := m₂ as l pt hp
        exact ⟨g₁, fun o w st' hx => (g₂ o w st' hx).2⟩
  · refine ⟨⟨[], [], ⟨rfl, rfl⟩, entry_owed (m := m) (ρ := ρ) (ds := ds), b₀ ρ⟩, fun n src rg md h pt hp => ?_, fun pt hp => ?_, hW true ρ, hQ true ρ, fun w => rfl, fun _ h => absurd h List.not_mem_nil, ?_, fun B L pt h => B.2.1 L pt h, fun L h hm hD => (hD h hm).1, fun L h hm hD => (hD h hm).2, fun L h _ _ ht => absurd ht concert_silent⟩
    · obtain ⟨as, l, hL, ho, hp⟩ := hp
      obtain ⟨h₁, h₂⟩ := b₁ ρ n src rg md h as l pt hp
      exact ⟨h₁, fun o w st' hx => ⟨as, l, hL, ho, h₂ o w st' hx⟩⟩
    · obtain ⟨as, l, hL, ho, hp⟩ := hp
      obtain ⟨h₁, h₂⟩ := b₂ ρ as l pt hp
      exact ⟨h₁, fun o w st' hx => ⟨⟨as, l, hL, ho, (h₂ o w st' hx).1⟩, (h₂ o w st' hx).2, confined_free _⟩⟩
    · have he := he ρ
      unfold Epilogue at he
      unfold Concert.Closes
      split at he
      · rename_i hst; rw [hst]
        rintro h pt ⟨as, l, -, -, hp⟩
        obtain ⟨g₁, g₂⟩ := he as l pt hp
        exact ⟨g₁, fun o w st' hx => ⟨g₂ o w st' hx, confined_free _⟩⟩
      · rename_i t hst; rw [hst]
        obtain ⟨M, m₁, m₂⟩ := he
        refine ⟨under (manned R ts m ds ρ) true [] M, kept (W := manned R ts m ds ρ) _, ?_, ?_⟩
        · rintro h pt ⟨as, l, hL, ho, hp⟩
          obtain ⟨g₁, g₂⟩ := m₁ as l pt ho hp
          exact ⟨g₁, fun o w st' hx => ⟨as, _, hL.extend, g₂ o w st' hx⟩⟩
        · rintro h pt ⟨as, l, -, -, hp⟩
          obtain ⟨g₁, g₂⟩ := m₂ as l pt hp
          exact ⟨g₁, fun o w st' hx => ⟨⟨(g₂ o w st' hx).1, confined_free _⟩, (g₂ o w st' hx).2⟩⟩

/-- **A program whose tasks keep their public contracts, and whose entry passes its check on data against them, is accepted with its concurrent terms** (B1.7; B7.1). The start of the entry (`S₀`, B1.6) and its end (`Epilogue`) are those of its statics and of its status. -/
theorem Front.composed {G : Loom Φ} {r : Sense} {R₀ : Pass} {n : Nat} {O : List (Option Way × Branch)} (hh : ∀ x ∈ hs, x.Holds) (hP : InitContract P) (hsi : P.Sited) (hfun : P.funs = hs.map (·.F) ∧ ts = roll hs)
    (hr : ((∀ i, r.a i = i) ∧ ∀ i, r.q i = i) ∧ r.v = plainCodes) (hT : ∀ ρ, Tends (entryWeave (Φ := Φ) ts m ρ G.dest) G (entryGround ts ρ P) r)
    (hsim : G.simple (·.isNone) P.entry = true ∧ planLit P.entry = true) (hd : G.Drawn P.entry) (hO : G.exec n false P.entry [{ R := R₀ }] = some O)
    (S₀ : ∀ ρ, Nat → Guise (entryWeave (Φ := Φ) ts m ρ G.dest)) (b₀ : ∀ ρ, (S₀ ρ 0).holds [] [] ⟨fun _ => none, none, P.initShared⟩)
    (b₁ : ∀ ρ n src rg md, P.prep[n]? = some (src, rg, md) → ∀ as l pt, (S₀ ρ n).holds as l pt → Legal 0 (.bootDerive src rg md : Demand (Θo Φ)) pt.st ∧ ∀ o w st', Succ 0 (.bootDerive src rg md : Demand (Θo Φ)) pt.st o w st' → (S₀ ρ (n + 1)).holds as l { pt with st := st' })
    (b₂ : ∀ ρ as l pt, (S₀ ρ P.prep.length).holds as l pt → Legal 0 (.bootEnter P.params P.locals : Demand (Θo Φ)) pt.st ∧ ∀ o w st', Succ 0 (.bootEnter P.params P.locals : Demand (Θo Φ)) pt.st o w st' →
      (G.facts (entryGround ts ρ P) r (hT ρ) [{ R := R₀ }]).holds as l ⟨P.entryEnv, none, st'⟩ ∧ st'.L = ⟨[], []⟩)
    (he : ∀ ρ, Epilogue P (G.facts (entryGround ts ρ P) r (hT ρ) (leaving O none))) (hds : (∀ t ∈ P.status, t.r ∈ G.dest) ∧ P.Channeled) :
    SafeConcurrent (concert (Φ := Φ) ts) (fun ρ => weaving (entryWeave (Φ := Φ) ts m ρ G.dest)) (Ext.empty (Θo Φ)) m P := by
  obtain ⟨⟨hra, hrq⟩, hrv⟩ := hr
  obtain ⟨hfun, hts⟩ := hfun
  have hsame : onPlan (LVal.on r) P.entry = P.entry := by
    refine plan_literal (fun v hv => ?_) hsim.2
    cases v with
    | data vs => exact congrArg LVal.data ((List.map_congr_left fun v hm => (by rw [hrv]; exact plainCodes_reads.lit (of_decide_eq_true (List.all_eq_true.1 hv v hm)))).trans (List.map_id' vs))
    | desig a q => show LVal.desig _ _ = .desig a q; rw [hra, hrq]
    | desigs l => exact congrArg LVal.desigs ((List.map_congr_left fun t _ => Prod.ext (hra t.1) (hrq t.2)).trans (List.map_id' l))
  have hW : ∀ (b : Bool) (ρ : Roster), Derives (weaving (entryWeave (Φ := Φ) ts m ρ G.dest)) (Ext.empty (Θo Φ)) m 0 (under (entryWeave (Φ := Φ) ts m ρ G.dest) b [] (G.facts (entryGround ts ρ P) r (hT ρ) [{ R := R₀ }])) (.run P.entry)
      (outs (entryWeave (Φ := Φ) ts m ρ G.dest) b [] (·.isNone) fun w => G.facts (entryGround ts ρ P) r (hT ρ) (leaving O w)) [] := fun b ρ => by
    have h₁ := Loom.exec_sound (m := m) (b := b) (hT := hT ρ) (ds := []) hd.2 _ (fun e => by cases e) hd.1 hO (fun w => w.isNone) (Loom.simple_frag (hT ρ).tasks.2.2 _ _ hsim.1)
    rw [hsame] at h₁; exact h₁
  exact Program.composed (R := fun _ _ => none) (ds := G.dest) hh hP hsi (fun f K hK => by
    obtain ⟨x, hx, hxn, hxK, hfl⟩ := hired_some (hs := hs) (hts ▸ hK)
    exact ⟨x, hx, hxn, hxK, by rw [hired_resolve hfun (fun x hx => (hh x hx).2.1), hfl]⟩) (fun ρ => hired_sigs (m := m) (ρ := ρ) hfun hh hts) (fun _ _ _ h => by cases h) hW S₀ b₀ b₁ b₂ he hds

/-- **The O7 of an entry whose data are closed** (B7.9; B7.13), whichever created contexts have ended: it is legal, and it touches its own things only. -/
theorem Loom.quits {G : Loom Φ} {U : Ground Φ} {W : Weave (Θo Φ)} {r : Sense} {hT : Tends W G U r} {R : Pass} (hr : Reads r.v) (hU : U.ctx = 0 ∧ ∃ f g l, U.frame = some (f, g :: l)) (hc : R.closes) {l : Past (Θo Φ) Empty} {pt : Point} (hp : (G.fact U r hT R).holds l pt) :
    Legal 0 (.bootExit : Demand (Θo Φ)) pt.st ∧ ∀ o w st', Succ 0 (.bootExit : Demand (Θo Φ)) pt.st o w st' → Aside 0 [] [] pt.st st' := by
  obtain ⟨-, E₁, α, V, hsa, hV, hst⟩ := hp
  obtain ⟨h0, f, g, l', hf⟩ := hU
  obtain ⟨c₁, c₂⟩ := hc E₁ (hst.ending)
  have hstk : pt.st.S.stk 0 = f :: g :: l' := h0 ▸ hst.lone _ hf
  have hA := h0 ▸ hst.among
  have hd : ∀ k < R.p.P.length, R.p.s.pframe k = some 1 → isLeaf R.p.P k → V (r.q k) ≠ some 49 := fun k hk hp hlf e => by
    have h₁ := hst.contents k hk hlf
    have h₂ := c₂ k hk hp
    rw [Pass.fills_at hk] at h₁
    cases hv : R.content E₁ k with
    | none => rw [hv] at h₁; exact h₁ e
    | some v =>
      rw [hv] at h₁ h₂
      exact h₂ (congrArg some (hr.due.1 (Option.some.inj (h₁.symm.trans e))))
  have hd' : ∀ k < (R.p.quit E₁).P.length, (R.p.quit E₁).s.pframe k = some 1 → isLeaf (R.p.quit E₁).P k → V (r.q k) ≠ some 49 := fun k hk hp hlf => hd k hk ((S3.pframe_congr (s := R.p.s) (s' := (R.p.quit E₁).s) rfl k).symm.trans hp) hlf
  have hdry : (.bootExit : Demand (Θo Φ)).Dry Φ pt.st 0 := trivial
  have hleg : Legal 0 (.bootExit : Demand Θf) (pt.st.over V) := boot_exits (hA.exits c₁ hstk hd') hA.here.lib
  have hk : KInvCA pt.st.S := hA.here.kernel
  refine ⟨dry_legal hdry hV hsa.stored (encap_of_no_entry hsa.lib ((dry_kpre hdry).1 hleg.1)) hleg, fun o w s₁ hsu₀ => ?_⟩
  obtain ⟨V', hV', hsu, hL'⟩ := dry_step hdry hV (fun _ _ _ e => by cases e) hk hsa.held hsu₀
  exact (hA.leaves (L := []) c₁ (SC.view_top hstk) (exit_pops hA.here.kernel hsu hstk).1 hd' nofun).1.raw hV hV' ⟨hsa.stored, (storedInv_preserved hk hsa.held hsa.stored hsu₀).1⟩ hL'

/-- The same for an entry that has no static storage, no preparation and no status. -/
theorem Front.concurrent {E : Front} {acts : List (ActDecl × Plan (Θo Φ) Empty)} (hh : ∀ x ∈ hs, x.Holds) (hP : InitContract P) (hsi : P.Sited) (hfun : P.funs = hs.map (·.F) ∧ ts = roll hs) (h₀ : (P.statics = [] ∧ P.params = [] ∧ ∀ x, P.entryEnv x = look E.names x) ∧ P.prep = [] ∧ P.status = none) (hE : E.Weaves P ts acts) (hd : (E.loom ts acts).Drawn P.entry) :
    SafeConcurrent (concert (Φ := Φ) ts) (fun ρ => weaving (entryWeave (Φ := Φ) ts m ρ)) (Ext.empty (Θo Φ)) m P := by
  obtain ⟨h₀, hprep, hstat⟩ := h₀
  have hE' := hE
  obtain ⟨⟨hu, hl, hn⟩, hsim, ⟨hset, -⟩, hex⟩ := hE
  split at hex
  · rename_i O hO
    have hT : ∀ ρ, Tends (entryWeave (Φ := Φ) ts m ρ) (E.loom ts acts) (entryGround ts ρ P) (entrySense P.plain) := fun ρ => Front.tends h₀.1
    have hC : P.initShared.S.C.length = 1 := by unfold Program.initShared; rw [h₀.1]; rfl
    refine Front.composed (G := E.loom ts acts) hh hP hsi hfun ⟨entrySense_same h₀.1, rfl⟩ hT hsim hd hO
      (fun ρ _ => ⟨fun as l pt => as = [] ∧ l = [] ∧ pt = ⟨fun _ => none, none, P.initShared⟩, fun as l pt s' h hr => by
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [alone_rests hC hr]; exact ⟨rfl, rfl, rfl⟩⟩)
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun ρ n src rg md h => by rw [hprep] at h; cases h) (fun ρ as l pt hp => ?_) (fun ρ => ?_) ⟨by rw [hstat]; exact nofun, by unfold Program.Channeled; rw [hstat]; exact nofun⟩
    · obtain ⟨rfl, rfl, rfl⟩ := hp
      obtain ⟨⟨hk, -, -⟩, -⟩ := init_contentInv hP
      have hstk : P.initShared.S.stk 0 = [0] := by unfold Program.initShared; rw [h₀.1]; rfl
      have hzero : P.initShared.S.P.length = 0 := by unfold Program.initShared; rw [h₀.1]; rfl
      have hpre : EnterPreC P.initShared.S 0 P.params P.locals := by
        rw [h₀.2.1, hl]
        exact ⟨by rw [hstk]; nofun, nofun, by rw [hzero]; exact upward_ok hu 0, nofun, enter_anchored hk (by rw [hstk]; nofun) nofun⟩
      refine ⟨⟨hpre, encap_of_no_entry rfl hpre, trivial⟩, fun o w st' hx => ?_⟩
      obtain ⟨α, V, hsa, hV, hst⟩ := Front.starts (ts := ts) (ρ := ρ) hP h₀ hE'.1 hE'.2.2.1 hx
      exact ⟨⟨_, .head _, rfl, _, .refl, hset, _, α, V, hsa, hV, hst⟩, hsa.lib⟩
    · unfold Epilogue
      rw [hstat]
      rintro as l pt ⟨R, hR, -, env₀, -, hp⟩
      exact Loom.quits (pt := { pt with env := env₀ }) plainCodes_reads ⟨rfl, _, _, _, rfl⟩ (hex _ (mem_leaving.1 hR)).2 hp
  · exact hex.elim

/-! ### The formation of these programs -/

/-- Plans in sequence. -/
def series {Θ : Contracts} : List (Plan Θ Empty) → Plan Θ Empty
  | [] => .skip
  | [p] => p
  | p :: q :: l => .seq p (series (q :: l))

theorem series_sited {Θ : Contracts} {S : Nat → Option Sig} : ∀ {l : List (Plan Θ Empty)}, (∀ p ∈ l, Sited S p) → Sited S (series l)
  | [], _ => .skip
  | [p], h => h p (.head _)
  | p :: q :: l, h => .seq (h p (.head _)) (series_sited (l := q :: l) fun x hx => h x (.tail _ hx))

/-- The literals of the entry and its bindings designate what its O6 creates (B4.5.1). -/
theorem series_grounded {P : Program (Θo Φ) Empty} {names : Names} (hP : ∀ x, P.entryEnv x = look names x) (hfun : ∀ g ∈ P.funs, g.Local) {n m : Nat} (hle : (upTo n m).Le P.scope) (hE : P.entry.Inside (upTo n m) .none) (hn : ∀ t ∈ names, t.2.Inside (upTo n m)) : P.Grounded := by
  refine ⟨hfun, Plan.Inside.mono hle hE, fun y v hv => ?_⟩
  rw [hP] at hv
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hv
  exact LVal.Inside.mono hle (hn t (List.mem_of_find?_eq_some ht))

end

end Ern.Corpus.ControlFlow.Roles
