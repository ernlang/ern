import Ern.ControlFlow.Sequential
import Ern.Corpus.ControlFlowPointers
import Ern.ControlFlow.Selection

/-!
# Control flow corpus: the hidden requirement and the hidden effect (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.12.3 (CF-T44) and B6.13.3, on both machines. The global is the place 3, and the interface is fixed: one `Modify` parameter, and no other place.

* `Silent`: a contract whose prefixes write, outside the frame of the function, only what the authorities of its operands cover;
* `prefix_refused`: an actual prefix inside a function refutes the acceptance if it does not satisfy the relation of the contract. No return is needed, and the contracts of the table are any;
* `ambient_refused`: the global through its root: the kernel refuses the write;
* `captured_silent`, `hanging_silent`, `selected_silent`: the global through a capture that is legally established. The kernel accepts each request, with a return, without one, and through a selected function; no table that gives a silent contract to the function accepts the program;
* `dormant_*`: the same write in a branch that is not taken gives no such prefix.

The declared twin, whose contract names the capture and its effect, is verified in `ControlFlowCounter`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Silences

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Refused

/-- The leaves that an operation writes by an O10. -/
def writtenBy (r : Rec Θk Empty) : List Nat := match r.act with
  | .op _ (.core (.write _ p _)) _ _ _ => region r.pre.S p
  | _ => []

/-- The leaf is covered by an authority that the operands yield. -/
def lentLeaf (st : Shared) (xs : List Nat) (l : Nat) : Bool := xs.any fun a => (st.S.A[a]?).any fun y => decide (l ∈ y.footprint)

/-- **A silent interface** (B6.12.1, "Global and administrative requirements", "Prefix effects"): on each prefix that the contract permits, a leaf that existed before the entry is written only if an authority of the operands covers it. Neither a provider nor an effect elsewhere is declared. -/
def Silent (K : Pact Θk Empty) : Prop := ∀ lam c t st h, K.during lam c t st h → ∀ r ∈ h, ∀ l ∈ writtenBy r, l < st.S.P.length → lentLeaf st (t.ceded K.sig) l = true

/-- An operation of the history writes a leaf that is not covered. -/
def strays (xs : List Nat) (st : Shared) (l : List (Rec Θk Empty)) : Bool := (l.filter (·.ownOp 0)).any fun r => (writtenBy r).any fun x => decide (x < st.S.P.length) && !lentLeaf st xs x

/-- `n` transitions reach a configuration inside the function `f`, opened in the frame `g` with the authorities `xs`, whose history since the O6 has such an operation. -/
def straying (P : Program Θk Empty) (f g n : Nat) (xs : List Nat) : Bool := match sweep P (sinceEnter g) n [] P.init none with
  | some (some (some (st, l)), σ) => (match σ.Q 0 with
      | some q => (match framesOf q.kont with
        | I :: _ => decide (I.fn = f ∧ I.frame = g ∧ I.ceded = xs)
        | _ => false) && decide (q.phase = .entry)
      | none => false) && strays xs st l
  | _ => false

/-- **An actual prefix that the contract does not permit refutes the acceptance** (B4.3; B6.12.3; B6.13.3), whether the function returns or not, for each domain of facts and each table that gives a silent contract to the function. -/
theorem prefix_refused {P : Program Θk Empty} {f g n : Nat} {xs : List Nat} (h : straying P f g n xs = true) (m : Mach) {D : Dom Θk Empty} (hK : ∀ K, D.pacts f = some K → Silent K) (hbars : P.Bars false true := by decide) : ¬ SafeAccepted D (Ext.empty Θk) m P := by
  intro hS
  unfold straying at h
  split at h
  case h_2 => cases h
  rename_i st l σ hw
  obtain ⟨h₁, h₂, h₃⟩ := sweep_spec hw
  have hr := runs_run (runs_any m h₁)
  rw [h₂] at hr
  simp only [Bool.and_eq_true] at h
  obtain ⟨hq, hs⟩ := h
  cases hq₀ : σ.Q 0 with
  | none => rw [hq₀] at hq; cases hq
  | some q =>
    rw [hq₀] at hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨hk', hph⟩ := hq
    split at hk'
    case h_2 => cases hk'
    rename_i I ks hk
    obtain ⟨h₄, h₅, h₆⟩ := of_decide_eq_true hk'
    obtain ⟨h₀, h₁', os, hh, hm, -⟩ := accepted_calls hS hr (hbars.unlaunched hr) hq₀ (by rw [hph]; trivial)
    have hn := hm.contracts
    rw [hk] at hn
    match os, hn, hm with
    | (e, he) :: _, hn, hm =>
      obtain ⟨hf, hpc, hced⟩ := hn.1
      obtain ⟨rs₁, r₀, rs₂, hrs, ⟨F, o, hr₀⟩, -, -, hhe⟩ := hm.actual _ (.head _)
      obtain ⟨rs₀, hrs₀⟩ := records_tail h₁' σ.st h₀
      rw [hh, hrs₀, hrs, ← List.append_assoc] at h₃
      have hent : isEnter g r₀ = true := by rw [hr₀]; exact decide_eq_true (hf.symm.trans h₅)
      obtain ⟨hst, hl⟩ := since_split (rs₀ ++ rs₁) hent h₃.symm
      have hst : e.st = st := by rw [hr₀] at hst; exact hst
      have hd := hm.during _ (.head _)
      simp only at hhe hd hced hpc
      obtain ⟨r, hr', hx⟩ := List.any_eq_true.1 hs
      obtain ⟨x, hx₁, hx₂⟩ := List.any_eq_true.1 hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hx₂
      have := hK _ (h₄ ▸ hpc) _ _ _ _ _ hd r (by rw [hhe, ← hl]; exact hr') x hx₁ (by rw [hst]; exact hx₂.1)
      rw [hst, ← hced, h₆] at this
      exact Bool.false_ne_true (hx₂.2.symm.trans this)

/-! ## The four lines of B6.12.3 -/

/-- `mark(mut e)`, which writes the global through its root, the authority 3. -/
def ambient : FuncK where
  name := 57
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := once (.write (.lit (.desig 3 3)) (datum 9))

/-- `mark(mut e)`, which writes what `e` holds, then goes on with `p`. -/
def through (p : PlanK) : FuncK where
  name := 57
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := .seq (once (.follow (.var 10) leaf) (some 30)) (.seq (once (.write (.var 30) (datum 9))) p)

/-- The entry gives the global 3 its value, stores a `Modify` on it in the environment 4, and calls `F`, named or selected by a designation of code. -/
def capturing (sel : Bool) (F : FuncK) : Program Θk Empty := scene [leaf, leaf] [F] (steps [once (.write (.var 3) (datum 1)), once (.derive (.var 3) .modify) (some 50), once (.install (.var 50) (.var 4)), once (.value (some 1) (.data [57])) (some 40),
  ({ fn := if sel then .held (.var 40) F.sig else 57, args := [{ param := 0, opd := .var 4, held := 52, taken := 53 }] } : SiteK).plan F.sig])

/-- The first line: no ambient access (S1 §28, §43, §90). -/
theorem ambient_refused (m : Mach) : Walked (capturing false ambient) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .install 5 4, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [7] 1,
      .write 8 5 [0]] (Refuses (capturing false ambient) (.write 11 8 [9]) (67, 1, 2)) := by
  refine walked 41 [] ?_
  decide +kernel

/-- The second line: the kernel accepts the whole execution, -/
theorem captured_runs (m : Mach) : Walked (capturing false (through .skip)) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .install 5 4, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [7] 1,
      .write 8 5 [0], .read 7 4, .write 5 3 [9], .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 51 [] ?_
  decide +kernel

/-- and no table that keeps the interface silent accepts the program. -/
theorem captured_silent (m : Mach) {D : Dom Θk Empty} (hK : ∀ K, D.pacts 57 = some K → Silent K) : ¬ SafeAccepted D (Ext.empty Θk) m (capturing false (through .skip)) := prefix_refused (f := 57) (g := 2) (n := 48) (xs := [7]) (by decide +kernel) m hK

/-- **Without a return** (B6.13.3): the function writes, then does not end. The relations of the outcomes would hold without any outcome; the prefix refutes the contract. -/
theorem hanging_silent (m : Mach) {D : Dom Θk Empty} (hK : ∀ K, D.pacts 57 = some K → Silent K) : ¬ SafeAccepted D (Ext.empty Θk) m (capturing false (through (.loop .skip))) := prefix_refused (f := 57) (g := 2) (n := 48) (xs := [7]) (by decide +kernel) m hK

/-- **Through a selected function** (B4-T17; B6.14.1): the effect is that of the function that the designation of code selects. -/
theorem selected_silent (m : Mach) {D : Dom Θk Empty} (hK : ∀ K, D.pacts 57 = some K → Silent K) : ¬ SafeAccepted D (Ext.empty Θk) m (capturing true (through .skip)) := prefix_refused (f := 57) (g := 2) (n := 48) (xs := [7]) (by decide +kernel) m hK

/-- The same write in a branch that this function never takes. -/
def dormant : FuncK where
  name := 57
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := .seq (once (.follow (.var 10) leaf) (some 30)) (.cond (.lit (.data [0])) (once (.write (.var 30) (datum 9))) .skip)

/-- The code that is not executed has no effect on a prefix: this execution writes nothing outside the operands, up to its end. -/
theorem dormant_runs (m : Mach) : Walked (capturing false dormant) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .install 5 4, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [7] 1,
      .write 8 5 [0], .read 7 4, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 49 [] ?_
  decide +kernel

theorem dormant_quiet : ∀ n < 60, straying (capturing false dormant) 57 2 n [7] = false := by decide +kernel

end Ern.Corpus.ControlFlow.Silences
