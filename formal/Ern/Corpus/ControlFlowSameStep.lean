import Ern.Corpus.ControlFlowScripted
import Ern.Corpus.ControlFlowSources

/-!
# Control flow corpus: an access and the loss of its right in one step (test module)

B7.5; B7.23–25; B8.3; P37; S2 C5, C27, C43–C47, case `r = i` of C46. `let mut x = 5; let y = &mut x; launch use(move *y, move y); join`, and `use(v, r)`: `*r = 8`.

The creation reads `x` through the authority `y`, then moves `y` itself to the created context: it ends the capability of the creator on `x` in the step of this read. The created context writes `x`.

* `lost_at_once`: in an execution of `Exec_val(P)`, the read and this write are in conflict; the capability of the creator ends in the step of the read; the event of the loss is another one of this step, after the read in the order of the creator, and before the write in `hb`, by the publication of the creation;
* `unmarked_fails`: without the event of a loss, `HandsOver` fails, for any history: neither the access, nor `spawn`, nor another event of the step stands for it.

The task reads an authority in a storage: this program is outside of `Fragment` (`handing_outside`), and no acceptance of it is claimed. In the fragment, `loss_strict` and `safe_events` give the same order for each step.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.SameStep

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Seeded Ern.Corpus.ControlFlow.Sources

/-- **No loss, no handoff** (S2 C45, L1; C46): if no event of the entries from the access on, up to the later one, is a loss, the condition fails. -/
theorem unmarked_fails {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {Inc : Option Mode → Mode → Prop} {a b : (ρ.chronicle H).Ev} {c l : Nat} {m : Mode}
    (hn : ∀ w : (ρ.chronicle H).Ev, a.1 ≤ w.1 → w.1 < b.1 → traitAt ρ H w ≠ some .loss) : ¬ HandsOver ρ H s rf mo Inc a b c l m := fun ⟨r, h₁, h₂, _, _, w, hw, ht, _⟩ => hn w (by omega) (by omega) ht

/-- `use(v, r)`: `*r = 8`. -/
def use : Func Θf Empty where
  name := 11
  sig := { params := [⟨.move, leaf⟩, ⟨.move, leaf⟩] }
  schema := { params := [10, 11] }
  body := .seq (once (.follow (.var 11) leaf) (some 30)) (once (.write (.var 30) (datum 8)))

/-- `x` is the place 0, and `y` is in the place 1. -/
def handing : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0), (2, .desig 1 1)]
  entry := series [once (.write (.var 1) (datum 5)), once (.derive (.var 1) .modify) (some 20), once (.install (.var 20) (.var 2)), .launch { fn := .code 11, site := 1, args := [(0, .var 20), (1, .var 2)] } (some 22), once (.join (.var 22))]
  funs := [use]

theorem handing_outside : ¬ handing.Discreet { tasks := [11], moves := true, reads := true } := by decide +kernel

abbrev R := reference Θf

/-- The operation is a creation by the context 0, while it is alone, which ends its capability on the leaf 0 for a later access with `Modify`. -/
def Parts : Happening Θf → Prop
  | .done 0 (.launch _ _ _) _ st st' => st.S.C.length = 1 ∧ IncompatModify (cap st.S st.L.reg 0 0) .modify ∧ ¬ IncompatModify (cap st'.S st'.L.reg 0 0) .modify
  | _ => False

instance (x : Happening Θf) : Decidable (Parts x) := by unfold Parts; split <;> infer_instance

/-- The operation is a write by the context 1. -/
def Writes : Happening Θf → Prop
  | .done 1 (.write _ _ _) _ _ _ => True
  | _ => False

instance (x : Happening Θf) : Decidable (Writes x) := by unfold Writes; split <;> infer_instance

theorem Parts.shape {x : Happening Θf} (h : Parts x) : ∃ ps sh vs o st st', x = .done 0 (.launch ps sh vs) o st st' ∧ st.S.C.length = 1 ∧ IncompatModify (cap st.S st.L.reg 0 0) .modify ∧ ¬ IncompatModify (cap st'.S st'.L.reg 0 0) .modify := by
  unfold Parts at h
  split at h
  · exact ⟨_, _, _, _, _, _, rfl, h⟩
  · exact h.elim

theorem Writes.shape {x : Happening Θf} (h : Writes x) : ∃ q p vs o st st', x = .done 1 (.write q p vs) o st st' := by
  unfold Writes at h
  split at h
  · exact ⟨_, _, _, _, _, _, rfl⟩
  · exact h.elim

/-- **The loss is another event of the step, after the access** (S2 C45, L1; C46). -/
theorem lost_at_once : ∃ h σ, ExecVal handing (Ext.empty _) (side handing R) (grown R handing h σ) ∧ ∃ a w b : (R.chronicle (told handing h σ)).Ev, (a.1 = w.1 ∧ w.1 < b.1) ∧ (traitAt R _ a = some (.read 0 5) ∧ traitAt R _ w = some .loss ∧ traitAt R _ b = some (.write 0 8)) ∧
    Clash R _ ((R.chronicle (told handing h σ)).last R.bytes).rf ((R.chronicle (told handing h σ)).last R.bytes).mo a b 0 1 0 .modify ∧
    HandsOver R _ (fun i => (cfgNext h σ i).st) ((R.chronicle (told handing h σ)).last R.bytes).rf ((R.chronicle (told handing h σ)).last R.bytes).mo IncompatModify a b 0 0 .modify ∧
    (a ≠ w ∧ ((R.chronicle (told handing h σ)).last R.bytes).po a w ∧ ((R.chronicle (told handing h σ)).last R.bytes).HB w b) ∧ ∀ w', w'.1 = a.1 → traitAt R _ w' = some .loss → w' = w := by
  have hP : InitContract handing := init_of rfl fun _ => rfl
  obtain ⟨h, σ, ys, he, hL, h₁, h₂, h₃, ⟨⟨_, x⟩, hx, rfl, hp⟩, ⟨⟨_, y⟩, hy, rfl, hw⟩, hone⟩ := valued_run (P := handing) (ρ := R) hP [(0, 13, 0), (1, 10, 0)]
    (φ := fun ys => Bears R ys 12 3 0 (.read 0 5) ∧ Bears R ys 12 7 0 .loss ∧ Bears R ys 23 0 1 (.write 0 8) ∧ (∃ y ∈ ys, y.1 = 12 ∧ Parts y.2) ∧ (∃ y ∈ ys, y.1 = 23 ∧ Writes y.2) ∧ ∀ y ∈ ys, y.1 = 12 → ∀ e ∈ (R.events y.2).zipIdx, e.1.2 = .loss → e.2 = 7) (by decide +kernel) (by decide +kernel)
  obtain ⟨a, ea, ta, ca⟩ := h₁.event hL ((R.chronicle (told handing h σ)).last R.bytes).rf ((R.chronicle (told handing h σ)).last R.bytes).mo
  obtain ⟨w, ew, tw, cw⟩ := h₂.event hL ((R.chronicle (told handing h σ)).last R.bytes).rf ((R.chronicle (told handing h σ)).last R.bytes).mo
  obtain ⟨b, eb, tb, cb⟩ := h₃.event hL ((R.chronicle (told handing h σ)).last R.bytes).rf ((R.chronicle (told handing h σ)).last R.bytes).mo
  have hU := told_unfolding hP he.1.pre
  replace hx := (hL.mem _ _).2 hx
  replace hy := (hL.mem _ _).2 hy
  obtain ⟨ps, sh, vs, o, st, st', rfl, hC, hc₁, hc₂⟩ := hp.shape
  obtain ⟨q, p, vs', o', st₁, st₁', rfl⟩ := hw.shape
  obtain ⟨rfl, rfl, -⟩ := hU.done _ _ _ _ _ _ hx
  have hap : ((R.chronicle (told handing h σ)).last R.bytes).po a w := ⟨ca.trans cw.symm, .inr ⟨ea.1.trans ew.1.symm, by rw [ea.2, ew.2]; decide⟩⟩
  have hb : ((R.chronicle (told handing h σ)).last R.bytes).HB w b := hb_launch hU hx cw (Nat.le_of_eq ew.1) (cb.trans hC.symm)
  have hlt : a.1 < b.1 := by rw [ea.1, eb.1]; decide
  have hov : Scripted.Overlapping R (.read 0 5) (.write 0 8) := by decide
  refine ⟨h, σ, he, a, w, b, ⟨ea.1.trans ew.1.symm, by rw [ew.1, eb.1]; decide⟩, ⟨ta, tw, tb⟩, ⟨⟨_, _, _, by rw [ea.1]; exact hx, id, ta, rfl, rfl, ca, rfl⟩, ⟨_, _, by rw [eb.1]; exact hy, id, tb, rfl, rfl, cb, rfl⟩, by decide, .inl hlt, (hov.conflict ta tb (fun e => absurd (ca.symm.trans (e.trans cb)) (by decide))).1⟩,
    ⟨12, Nat.le_of_eq ea.1, by rw [eb.1]; decide, fun k h₁ h₂ => ?_, hc₂, w, ew.1, tw, cw, hap, hb⟩, ⟨fun e => (by rw [e, tw] at ta; cases ta), hap, hb⟩, fun w' h₁ h₂ => ?_⟩
  · obtain rfl : k = 12 := by have := ea.1; omega
    exact hc₁
  · obtain ⟨z, hz, hk, -⟩ := Realization.event w'
    rw [traitAt_some hz hk] at h₂
    have := hone (w'.1, z) ((hL.mem _ _).1 hz) (h₁.trans ea.1) ((R.events z)[w'.2.1], w'.2.1) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk)) (Option.some.inj h₂)
    exact ev_ext ((h₁.trans ea.1).trans ew.1.symm) (this.trans ew.2.symm)

end Ern.Corpus.ControlFlow.SameStep
