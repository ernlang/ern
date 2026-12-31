import Ern.ControlFlow.Composition
import Ern.Corpus.ControlFlowPremises
import Ern.Corpus.ControlFlowReordered

/-!
# Control flow corpus: the composition on the accepted programs, and a common witness (test module)

`B1-R09`; B8.4. One program, `Loaned.crossed`, with the same contracts, identities and correspondence for everything that is said of it.

* `Suited.whole`: what the composition gives for a program that satisfies its premises, all at once; `launch_whole`, `loan_whole`, `batch_whole`, `counter_whole`, `cancelled_whole`, `asking_whole`, `detached_whole`, `handled_whole`, `crossed_whole`: for each accepted program;
* `valued_run`: a schedule with a source for each atomic read gives an element of `Exec_val(P)`;
* `Transit`, `transits`: a C5 moves an ordinary content 7 from a place to another one, the created context reads it there, and a third context acts; in `crossed`, before the creation (`crossed_first`), between the creation and the read (`crossed_between`), and after the read (`crossed_last`). The source of the read is the write of the creation, in the graph and in the machine.

The loss of all the contents alone is no step of the machine: `Loaned.erased_excluded`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Combined

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Premises

/-! ## The composition for a program (B8.4) -/

/-- **What the composition says of one program** (B8.4, points 1 to 5), for one realization: each statement on its own domain. -/
structure Whole {Θ : Contracts} (Γ : Judging Θ) (P : Program Θ Empty) (ρ : Realization Θ) : Prop where
  local_ : ∀ t, TypedPre P (Ext.empty Θ) t → ∀ h σ, t.Cut h (.running σ) → LocalObligations Γ P h σ ∧ ∀ c, ¬ Pending P (Ext.empty Θ) σ c .reject
  displaces : Aim.Displaces P
  meets : Aim.Meet P
  translated : Aim.Translated P ρ
  valued : Aim.Valued P ρ
  stepped : Aim.Stepped P
  typed : Aim.Typed P ρ
  covers : Aim.Covers P ρ
  safe : Aim.Safe P ρ
  projects : Aim.Projects P ρ
  adequate : ∀ e : Exec (side P ρ), ExecType P (Ext.empty Θ) (side P ρ) e → Adequate ρ e.G e.ρ
  raceless : ∀ e : Exec (side P ρ), ExecType P (Ext.empty Θ) (side P ρ) e → ∀ a b, ¬ e.G.Race a b

theorem Suited.whole {Θ : Contracts} {Γ : Judging Θ} {B : Bounds} {P : Program Θ Empty} {ρ : Realization Θ} (h : Suited Γ B P) (hE : Aim.Established ρ) : Whole Γ P ρ where
  local_ := (composes _ _ _ _ _ h.accepted h.fragment hE).1
  displaces := Ern.ControlFlow.displaces h.accepted h.fragment hE.blind
  meets := Ern.ControlFlow.meets h.accepted h.fragment hE.blind
  translated := Ern.ControlFlow.translated h.accepted h.fragment hE
  valued := Ern.ControlFlow.valued h.accepted h.fragment hE
  stepped := Ern.ControlFlow.stepped
  typed := typed_covered h.accepted
  covers := covered h.accepted
  safe := (composes _ _ _ _ _ h.accepted h.fragment hE).2
  projects := Ern.ControlFlow.projects h.accepted h.fragment h.single hE
  adequate := composes_contents h.accepted h.fragment hE
  raceless := race_free h.accepted h.fragment hE

theorem launch_whole : Whole ⟨concert Launched.terms, fun ρ => Woven.weaving (entryWeave Launched.terms .typed ρ)⟩ Launched.program (reference _) := Suited.whole launch_fits caps_established
theorem loan_whole {n : Nat} (hn : Loaned.Tried n) : Whole ⟨concert Loaned.terms, fun ρ => Woven.weaving (entryWeave Loaned.terms .typed ρ)⟩ (Loaned.program n) (reference _) := Suited.whole (loan_fits hn) caps_established
theorem crossed_whole : Whole ⟨concert Loaned.terms₂, fun ρ => Woven.weaving (entryWeave Loaned.terms₂ .typed ρ)⟩ Loaned.crossed (reference _) := Suited.whole crossed_fits caps_established
theorem batch_whole {n x : Nat} (h : Batched.Tried n x) : Whole ⟨concert (Φ := Batched.Φ) Batched.terms, fun ρ => Woven.weaving (entryWeave (Φ := Batched.Φ) Batched.terms .typed ρ)⟩ (Batched.program n x) (reference _) := Suited.whole (batch_fits h) caps_established
theorem counter_whole : Whole ⟨Yard.terms, fun ρ => Woven.weaving (Yard.deskWeave .typed ρ)⟩ Yard.program (reference _) := Suited.whole counter_fits caps_established
theorem cancelled_whole {n : Nat} (hn : Cancelled.Tried n) : Whole ⟨concert (Φ := Cancelled.Φ) Cancelled.terms, fun ρ => Woven.weaving (entryWeave (Φ := Cancelled.Φ) Cancelled.terms .typed ρ)⟩ (Cancelled.program n) (reference _) := Suited.whole (cancelled_fits hn) caps_established
theorem asking_whole : Whole ⟨concert (Φ := Peeking.Φ) Peeking.terms, fun ρ => Woven.weaving (entryWeave (Φ := Peeking.Φ) Peeking.terms .typed ρ)⟩ Peeking.asking (reference _) := Suited.whole asking_fits caps_established
theorem detached_whole {n : Nat} (hn : Detached.Tried n) : Whole ⟨concert Detached.terms, fun ρ => Woven.weaving (entryWeave Detached.terms .typed ρ [1])⟩ (Detached.program n) (reference _) := Suited.whole (detached_fits hn) caps_established
theorem handled_whole {v : Nat} (hv : v < 49) : Whole ⟨concert (Φ := []) Handled.terms, fun ρ => Woven.weaving (manned (Φ := []) Handled.offers Handled.terms .typed [] ρ)⟩ (Handled.program v) (reference _) := Suited.whole (handled_fits hv) caps_established

/-! ## An element of `Exec_val(P)` from a schedule (B1.8) -/

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {ρ : Realization (capΘ at4 sat ends)}

/-- The graph of a finite execution, with the choice `last` of its sources. -/
abbrev ended (ρ : Realization (capΘ at4 sat ends)) (P : Program (capΘ at4 sat ends) Empty) (h : Trail (capΘ at4 sat ends)) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Exec (side P ρ) :=
  Aim.triple P ρ (.fin h (.running σ)) (cfgOf h σ) (actOf h) (fun _ => none) ((ρ.chronicle _).last ρ.bytes).rf ((ρ.chronicle _).last ρ.bytes).mo

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

/-- **A schedule of the machine with a source for each atomic read gives an element of `Exec_val(P)`** (B1.8), and the list of its operations, for a program that declares no observed content (B1.6). -/
theorem valued_run (hP : InitContract P) (ho : P.founds = []) (cs : List (Nat × Nat × Nat)) {φ : List (Nat × Happening (capΘ at4 sat ends)) → Prop} [DecidablePred φ] (h : (roam P .typed (phrases cs) P.init []).isSome = true)
    (hg : gather P 0 (phrases cs) P.init [] (fun ys => decide (FedIn ρ (fun _ => none) ys) && decide (φ ys)) = true) :
    ∃ h σ ys, ExecVal P (Ext.empty _) (side P ρ) (ended ρ P h σ) ∧ Lists ys (annals (cfgOf h σ) (actOf h) fun _ => none) ∧ φ ys := by
  obtain ⟨⟨l', σ'⟩, h₁⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h₃, -, -⟩ := roam_spec h₁
  have hr := runs_run (runs_any .raw h₃)
  rw [gather_eq, List.reverse_nil, List.nil_append, Bool.and_eq_true] at hg
  have hU := run_unfolding hP hr
  obtain ⟨c₁, c₂, -⟩ := chart_lists (P := P) (ts := tread P (phrases cs) P.init) (n := 0) (σ := P.init)
  have hL : Lists _ _ := ⟨fun i x => by have := c₁ i x; rwa [Nat.zero_add] at this, c₂⟩
  have hc := ((of_decide_eq_true hg.1 : FedIn ρ _ _).sources hL).consistent hU
  rw [← Reordered.annals_recorded] at hc hL
  refine ⟨_, _, _, ⟨⟨hr, .mk (Reordered.recorded ho) _ _ ?_, hc.1, hc.2⟩, .mk fun r l v _ hs hn => ?_⟩, hL, of_decide_eq_true hg.2⟩
  · rintro a b u ⟨_, _, _, _, _, -, -, ha⟩ ⟨_, _, _, _, _, -, -, hb⟩ hab
    exact ⟨hab, u, ha, hb⟩
  · exact absurd (caps_unit hs) hn

end

/-! ## A content that a creation moves, beside a third context (B1-R09; B7.1; B7.5; HC-14) -/

section
variable {Θ : Contracts}

/-- What is computed: a creation at the entry `i` writes `v` on the leaf `l`; the created context reads it at the entry `j`; no operation between them writes this leaf; and a third context writes `v'` on another leaf `l'`, at the entry `k`, and leaves the content of `l`. -/
def Transit (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (i j k l v l' v' : Nat) : Prop := i < j ∧ (∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ ∃ z ∈ ys, z.1 = k ∧ (∃ e ∈ ρ.events x.2, e.2 = .write l v) ∧ (∃ e ∈ ρ.events y.2, e.2 = .read l v) ∧
    (match x.2, y.2, z.2 with
      | .done c (.launch _ _ _) _ st _, .done d _ _ _ _, .done n _ _ s s' => (d = st.S.C.length ∧ n ≠ c ∧ n ≠ d) ∧ (s.V l' ≠ some v' ∧ s'.V l' = some v') ∧ s'.V l = s.V l
      | _, _, _ => False)) ∧ ∀ w ∈ ys, i < w.1 → w.1 < j → ∀ e ∈ ρ.events w.2, (tag e.2).1 = 1 → (tag e.2).2 ≠ l

instance (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (i j k l v l' v' : Nat) : Decidable (Transit ρ ys i j k l v l' v') := by
  unfold Transit
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ (@List.decidableBEx _ _ (fun x => @instDecidableAnd _ _ _ (@List.decidableBEx _ _ (fun y => @instDecidableAnd _ _ _ (@List.decidableBEx _ _ (fun z => @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_))) _)) _)) _) _)
  split <;> infer_instance

end

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {ρ : Realization (capΘ at4 sat ends)}

/-- **An element of `Exec_val(P)` where a C5 moves an ordinary content beside a third context** (B1-R09; B7.1; B7.5; P36): the creation, at the entry `i`, has values of corresponding types (`HXfer`), and writes `v` on the leaf `l` of the new frame; the created context reads `v` there at the entry `j`; the write `a` of the creation supplies this read, and it is the only one that does; and a third context writes `v'` on another leaf at the entry `k`, which leaves the content that has moved. -/
def Common (ρ : Realization (capΘ at4 sat ends)) (P : Program (capΘ at4 sat ends) Empty) (i j k l v l' v' : Nat) : Prop := ∃ (h : Trail (capΘ at4 sat ends)) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) (a b : (ρ.chronicle (annals (cfgOf h σ) (actOf h) fun _ => none)).Ev),
  ExecVal P (Ext.empty _) (side P ρ) (ended ρ P h σ) ∧ (a.1 = i ∧ b.1 = j) ∧ traitAt ρ _ b = some (.read l v) ∧ (cfgOf h σ j).st.V l = some v ∧ Supplies ρ _ ((ρ.chronicle _).last ρ.bytes) l v a b ∧ (∀ w u, Supplies ρ _ ((ρ.chronicle _).last ρ.bytes) l u w b → w = a) ∧
    ∃ c ps s vs o st st' n d o' st₁ st₁', annals (cfgOf h σ) (actOf h) (fun _ => none) i = some (.done c (.launch ps s vs) o st st') ∧ (∀ x ∈ boards st.S vs, HXfer (capΘ at4 sat ends) (spawnCreate st.S c (s.at st.S.P.length)).P x.1 x.2) ∧
      annals (cfgOf h σ) (actOf h) (fun _ => none) k = some (.done n d o' st₁ st₁') ∧ (n ≠ c ∧ n ≠ st.S.C.length) ∧ (st₁.V l' ≠ some v' ∧ st₁'.V l' = some v') ∧ st₁'.V l = st₁.V l

theorem transits {Γ : Judging (capΘ at4 sat ends)} {B : Bounds} (hS : Suited Γ B P) (hf : P.founds = []) (hE : Aim.Established ρ) {h : Trail (capΘ at4 sat ends)} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} {ys : List (Nat × Happening (capΘ at4 sat ends))} (he : ExecVal P (Ext.empty _) (side P ρ) (ended ρ P h σ))
    (hL : Lists ys (annals (cfgOf h σ) (actOf h) fun _ => none)) {i j k l v l' v' : Nat} (ho : Ordinary (capΘ at4 sat ends) l) (hy : Transit ρ ys i j k l v l' v') : Common ρ P i j k l v l' v' := by
  have E := Enacted.of hS.accepted hS.fragment hE (Reordered.recorded hf) (Ern.ControlFlow.valued hS.accepted hS.fragment hE _ he)
  obtain ⟨hij, ⟨⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, ⟨_, z⟩, hz, rfl, ⟨e, hme, het⟩, ⟨e', hme', het'⟩, hm⟩, hno⟩ := hy
  replace hx := (hL.mem _ _).2 hx
  replace hy := (hL.mem _ _).2 hy
  replace hz := (hL.mem _ _).2 hz
  obtain ⟨p, hp, ep⟩ := List.getElem_of_mem hme
  obtain ⟨p', hp', ep'⟩ := List.getElem_of_mem hme'
  have hta := (traitAt_some (ρ := ρ) (e := produced hx p hp) hx hp).trans (congrArg (fun z => some z.2) ep)
  have htb := (traitAt_some (ρ := ρ) (e := produced hy p' hp') hy hp').trans (congrArg (fun z => some z.2) ep')
  rw [het] at hta; rw [het'] at htb
  dsimp only at hij hm hno
  have hs := E.sourced htb ho
  cases hs with
  | initial hn => exact absurd (.inr ⟨produced hx p hp, rfl, v, hta⟩) (hn _ hij)
  | fixed a hj hw hv hu =>
    have ha : a.1 = (produced hx p hp).1 := by
      rcases Nat.lt_trichotomy a.1 (produced hx p hp).1 with hlt | heq | hlt
      · exact absurd (.inr ⟨produced hx p hp, rfl, v, hta⟩) (hj.last _ hlt hij)
      · exact heq
      · exfalso
        obtain ⟨w, hw', hk, -⟩ := Realization.event a
        have htw := hw.writes
        rw [traitAt_some hw' hk] at htw
        have := hno (a.1, w) ((hL.mem _ _).1 hw') hlt hj.before _ (List.getElem_mem hk)
        rw [Option.some.inj htw] at this
        exact this rfl rfl
    split at hm
    · rename_i c ps s vs o st st' d r o₁ s₁ s₁' n r' o' st₁ st₁'
      obtain ⟨⟨rfl, h₁, h₂⟩, h₃, h₄⟩ := hm
      obtain ⟨-, -, -, w, hs⟩ := E.unfolding.done _ _ _ _ _ _ hx
      exact ⟨h, σ, a, _, he, ⟨ha, rfl⟩, htb, hv, hw, hu, c, ps, s, vs, o, st, st', n, r', o', st₁, st₁', hx, hs.2.1.2.1, hz, ⟨h₁, h₂⟩, h₃, h₄⟩
    · exact hm.elim

end

/-! ### `crossed`, with the neighbour at three points (B1-R09; B7.1) -/

/-- One pass of the schedule, and what is computed on it. -/
theorem crossed_common {cs : List (Nat × Nat × Nat)} {i j k : Nat} (h : (roam Loaned.crossed .typed (phrases cs) Loaned.crossed.init []).isSome = true)
    (hg : gather Loaned.crossed 0 (phrases cs) Loaned.crossed.init [] (fun ys => decide (FedIn (reference _) (fun _ => none) ys) && decide (Transit (reference _) ys i j k 6 7 3 7)) = true) : Common (reference _) Loaned.crossed i j k 6 7 3 7 := by
  obtain ⟨_, _, _, he, hL, hy⟩ := valued_run Loaned.crossed_formed rfl cs h hg
  exact transits crossed_fits rfl caps_established he hL (ordinaryF 6) hy

/-- The neighbour writes before the creation that moves the content. -/
theorem crossed_first : Common (reference _) Loaned.crossed 66 83 35 6 7 3 7 := by
  refine crossed_common (cs := [(0, 29, 0), (1, 9, 0), (0, 38, 0), (2, 12, 0), (0, 11, 0)]) ?_ ?_ <;> decide +kernel

/-- It writes between this creation and the read of the content that has moved. -/
theorem crossed_between : Common (reference _) Loaned.crossed 57 83 73 6 7 3 7 := by
  refine crossed_common (cs := [(0, 67, 0), (1, 9, 0), (2, 12, 0), (0, 11, 0)]) ?_ ?_ <;> decide +kernel

/-- It writes after this read. -/
theorem crossed_last : Common (reference _) Loaned.crossed 57 74 85 6 7 3 7 := by
  refine crossed_common (cs := [(0, 67, 0), (2, 12, 0), (1, 9, 0), (0, 11, 0)]) ?_ ?_ <;> decide +kernel

end Ern.Corpus.ControlFlow.Combined
