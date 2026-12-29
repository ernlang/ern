import Ern.ControlFlow.Callable

/-!
# The dependences that leave a call (B6.9–B6.10)

* `accepted_exposed`: at each resumption of an accepted program, each dependence of the destination and of what the operands designate was there before the call, is declared, or is an anchor that the O7 has renewed;
* `accepted_retains_nothing`: without a declaration, no surviving place has a new dependence, whatever the path of the operations was: a transfer between parts, a store in the reached place, a dependence attached to it, or a nested call;
* `views_reanchored`, `anchors_reanchored`: after the O7, each surviving view and each anchor go to the first authority of their previous chain that survives, whether a frame or a place holds it (B6.10.3).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {D : Dom Θ Empty} {m : Mach} {P : Program Θ Empty}

/-- **The dependences of a result at a resumption** (B6.9.4; B6.10.1; B4.7.2), for the actual outcome, in the state after the O7: `modular_exposed`, from the initial configuration of an accepted program. -/
theorem accepted_exposed (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty}
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty} (hK : D.pacts I.fn = some K) :
    ∃ (lam : K.Param) (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧
      ∃ i, K.sig.Gives t σ'.st i ∧ ∀ s, Exposed K.sig t st σ'.st s → (∀ q, s = .place q → σ'.st.S.flat.Usable q) → ∀ x, Actual Θ σ'.st s x →
        Actual Θ st s x ∨ K.bound i lam 0 t st s x ∨ (∃ q, s = .place q ∧ (K.bound i lam 0 t st).Within σ'.st.S q x) ∨
          ∃ q r x₀ x₁, s = .place q ∧ x = .anchor x₁ ∧ Belongs st.S q r ∧ x₀ ∈ st.S.D r ∧ x₀ ≠ x₁ ∧ Renewed st σ'.st x₀ x₁ := by
  obtain ⟨B, A, C, Out, O, hB, hj, -, -, hO⟩ := hS.checked
  rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr with ⟨n, st, rfl, -, -⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₁⟩
  · obtain ⟨-, rfl⟩ := lone_own hq
    cases hk
  · have ha := (alone_run hr hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd).1
    obtain ⟨lam, t, st, g₁, g₂, -, g₃⟩ := modular_exposed hS.formed.disjoint hL hr₁ (respects_alone fun x hx => ha x (List.mem_append_right _ hx)) hone.right.enrolled hs hq hk hK
    exact ⟨lam, t, st, g₁, g₂, g₃⟩

/-- **Without a permission nothing is retained** (B6.9.4; B4.7.2; S1 §64): if the contract declares no dependence for the actual outcome, each dependence of each surviving place, read on the part or on the storage that bears it, was borne there before the call, up to the renewal of an anchor. The coverage reads
the state after the O7: an access that was moved through one local or through two, one that a nested call has stored, and a dependence that was attached and then moved with its value are in it; one that has ended is not. -/
theorem accepted_retains_nothing (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θ Empty}
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) {K : Pact Θ Empty} (hK : D.pacts I.fn = some K) (hB : ∀ i lam t st s x, K.sig.Gives t σ'.st i → ¬ K.bound i lam 0 t st s x) :
    ∃ (t : Entering) (st : Shared), st.S.nF = I.frame ∧ t.ceded K.sig = I.ceded ∧ (∀ q r x, Outlives st σ'.st (.place q) → Belongs σ'.st.S q r → OwnDep Θ σ'.st r x → Belongs st.S q r ∧ SameDep Θ st σ'.st r x) ∧
      ∀ d x, Outlives st σ'.st (.context d) → Actual Θ σ'.st (.context d) x → Actual Θ st (.context d) x := by
  obtain ⟨lam, t, st, g₁, g₂, -, -, i, hi, hc⟩ := accepted_covered hS hr hone hs hq hk hK
  refine ⟨t, st, g₁, g₂, fun q r x h₁ h₂ h₃ => (hc.place q r x h₁ h₂ h₃).resolve_right ?_, fun d x h₁ h₂ => (hc.context d x h₁ h₂).resolve_right (hB i lam t st _ _ hi)⟩
  rintro ⟨u, -, -, x', -, h⟩
  exact hB i lam t st _ _ hi h

end

/-! ## The reanchoring (B6.10.3; S1 §73.4) -/

variable {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

/-- The renewal is the first authority of the chain that is active after the O7: it is active, and each one before it in the chain has ended. A survivor that a place holds is not passed over. -/
theorem Renewed.first {x₀ x : Nat} (h : Renewed st st' x₀ x) : st'.S.flat.Active x ∧ ∃ l l', x₀ :: st.S.flat.ancs x₀ = l ++ x :: l' ∧ ∀ y ∈ l, ¬ st'.S.flat.Active y := by
  obtain ⟨h₁, l, l', h₂, h₃⟩ := List.find?_eq_some_iff_append.1 h
  exact ⟨of_decide_eq_true h₁, l, l', h₂, fun y hy => by have := h₃ y hy; simpa using this⟩

/-- An authority is active after the O7 exactly if it survives (S1 §73, effect). -/
theorem exit_active (hs : Succ c (.exit : Demand Θ) st o w st') (a : Nat) : st'.S.flat.Active a ↔ Survives (st.S.view c) (st.S.view c).F.tail a := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = exitEffC st.S c := hS
  have hget : st'.S.A[a]? = ((st.S.view c).A[a]?).map (exitG (st.S.view c) (st.S.view c).F.tail a) := by rw [hS]; exact exit_A_get _ _
  constructor
  · rintro ⟨y, hy, ya⟩
    have hy : st'.S.A[a]? = some y := hy
    rw [hget] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact exitG_active ya
  · intro h
    cases hy : (st.S.view c).A[a]? with
    | none => unfold Survives at h; rw [hy] at h; exact h.elim
    | some y => exact ⟨_, by show st'.S.A[a]? = _; rw [hget, hy]; rfl, exitG_surv hy h⟩

/-- **The views after an O7** (B6.10.3; S1 §73.4): each surviving derived authority has as its origin the first of its previous chain that is active after the O7. The transfer that delivers the value is another operation, with its own conditions. -/
theorem views_reanchored (hs : Succ c (.exit : Demand Θ) st o w st') {j x : Nat} {y y' : Authority} (hy : st.S.A[j]? = some y) (hx : y.origin = some x) (hy' : st'.S.A[j]? = some y') (ya' : y'.active = true) :
    ∃ z, y'.origin = some z ∧ (st.S.flat.ancs j).find? (fun a => decide (st'.S.flat.Active a)) = some z := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = exitEffC st.S c := hS
  have hget : st'.S.A[j]? = some (exitG (st.S.view c) (st.S.view c).F.tail j y) := by
    rw [hS]; show (exitEff (st.S.view c)).A[j]? = _
    rw [exit_A_get, show (st.S.view c).A[j]? = some y from hy]; rfl
  cases Option.some.inj (hget.symm.trans hy')
  have hsv := exitG_active ya'
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (hpre.origins j (List.mem_range.2 (lt_of_getElem? hy)) hsv (by simp [S3.org, show (st.S.view c).A[j]? = some y from hy, hx]))
  refine ⟨z, by unfold exitG; rw [ite_eq_left hsv, hx]; exact hz, ?_⟩
  rw [← hz]; unfold firstSurv
  exact congrArg (fun p => (st.S.flat.ancs j).find? p) (funext fun a => decide_eq_decide.2 (exit_active hs a))

/-- **The anchors after an O7** (B6.10.3; S1 §73.4–5): the anchors of a surviving place are those that it had, each renewed to the first of its chain that is active after the O7. -/
theorem anchors_reanchored (hk : KInvCA st.S) (hs : Succ c (.exit : Demand Θ) st o w st') {q : Nat} (hu : st'.S.flat.Usable q) :
    (∀ x' ∈ st'.S.D q, ∃ x ∈ st.S.D q, Renewed st st' x x') ∧ ∀ x ∈ st.S.D q, ∃ x' ∈ st'.S.D q, Renewed st st' x x' := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = exitEffC st.S c := hS
  have hD : st'.S.D q = (st.S.D q).map fun x => (firstSurv (st.S.view c) (st.S.view c).F.tail (x :: (st.S.view c).ancs x)).getD x := by rw [hS]; rfl
  have hlt : q < st.S.P.length := by have := hu.lt; rw [hS] at this; exact this
  have hn : st.S.frames.Nodup := hk.1.1.1.nodup
  have hu₀ : ({ st.S.view c with F := (st.S.view c).F.tail } : S3).Usable q :=
    S3.Usable.mono (by rw [hS]; rfl) (fun f hf => ((exitEffC_pop hn hpre.hasCaller).view_tail hn).2 (hS ▸ hf)) (fun q h => by rw [hS] at h; exact h) hu
  have key : ∀ x ∈ st.S.D q, ∃ x', firstSurv (st.S.view c) (st.S.view c).F.tail (x :: (st.S.view c).ancs x) = some x' ∧ Renewed st st' x x' := fun x hx => by
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 (hpre.anchors q (List.mem_range.2 hlt) hu₀ x hx)
    refine ⟨x', hx', ?_⟩
    unfold Renewed; rw [← hx']; unfold firstSurv
    exact congrArg (fun p => (x :: st.S.flat.ancs x).find? p) (funext fun a => decide_eq_decide.2 (exit_active hs a))
  refine ⟨fun x' hx' => ?_, fun x hx => ?_⟩
  · rw [hD] at hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨z, hz, h⟩ := key x hx
    exact ⟨x, hx, by rw [hz]; exact h⟩
  · obtain ⟨z, hz, h⟩ := key x hx
    exact ⟨z, by rw [hD]; exact List.mem_map.2 ⟨x, hx, by rw [hz]; rfl⟩, h⟩

end Ern.ControlFlow
