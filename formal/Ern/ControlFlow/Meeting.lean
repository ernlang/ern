import Ern.ControlFlow.Displacement

/-!
# Two steps that the history does not order meet in one configuration (B7.22; B7.26–29; B8.4; S2 C43–C46)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.22, B7.26–29 and B8.4. No graph is there.

* `meets`: **`Aim.Meet`**: the two contexts have their controls in one configuration that the machine reaches, and their requests are both legal there;
* `Displaced.rank`: the capability of the first context on a leaf is there at least what it was.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)}

/-- Who acts at an entry has a control there: for a transition, for an attempt and for an interrupted operation (B7.14; B7.23–25). -/
theorem Records.doer_control {t : Trace Θ Empty} (hP : InitContract P) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) {i c : Nat} (hw : doer acts more i = some c) : ∃ q, (cfg i).Q c = some q := by
  have hu := h.unrolled hP ht
  cases hm : more i with
  | some x =>
    unfold doer at hw; rw [hm] at hw
    cases x with
    | initial => cases hw
    | done => exact absurd hm (h.added.only i _ _ _ _ _)
    | tried c' d v st => cases hw; obtain ⟨-, q, hq, -⟩ := h.added.tried i _ _ _ _ hm; exact ⟨q, hq⟩
    | begun c' d o st st' n => cases hw; obtain ⟨-, ⟨q, hq, -⟩, -⟩ := h.added.begun i _ _ _ _ _ _ hm; exact ⟨q, hq⟩
  | none =>
    unfold doer at hw; rw [hm] at hw
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hw
    obtain ⟨hp, -⟩ := h.proceeds hP ht
    obtain ⟨τ, hτ⟩ := h.time
    obtain ⟨k, σ, rfl, hk⟩ := hτ.only i a ha
    rw [(hτ.takes k σ a hk).1]
    rcases ht.at_rank hk with ⟨-, σ', hs, -⟩ | ⟨hs, -, -⟩
    · exact acting_control hs
    · have : ∃ s, Step P (Ext.empty Θ) .typed σ a s := by
        cases t with
        | fin l s => obtain ⟨s₁, h₁, -⟩ := (run_at ht).2.2 k σ a hk; exact ⟨s₁, h₁⟩
        | inf f g => cases hk; exact ⟨_, ht.2 k⟩
      obtain ⟨s, hs'⟩ := this
      cases hs' with
      | tau h | op h | failed h | complete h | trap h | exhausted h => exact ⟨_, h⟩

/-- Two contexts that act at two entries that the history does not order: a second context exists at the first entry (B7.3; B7.26). -/
theorem Unrolled.crowded (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) {i j c d : Nat} (hij : i < j) (hi : doer acts more i = some c) (hj : doer acts more j = some d) (hci : ∃ q, (cfg i).Q c = some q) (hdj : ∃ q, (cfg j).Q d = some q) (hcd : c ≠ d)
    (hn : ¬ Earlier (doer acts more) (annals cfg acts more) i j) : 2 ≤ (cfg i).st.S.C.length := by
  have live : ∀ {k e}, (∃ q, (cfg k).Q e = some q) → e < (cfg k).st.S.C.length := fun {k e} ⟨q, hq⟩ => by
    have : (cfg k).st.S.Live e := (((h.arrives k).soundly hA hB).live e).1 (by rw [hq]; nofun)
    exact Classical.byContradiction fun hge => not_live_of_ge (Nat.le_of_not_lt hge) this
  have h₁ := live hci
  have h₂ := live hdj
  refine Classical.byContradiction fun hC => hn ?_
  obtain ⟨t, h₃, h₄, c', ps, s, vs, o, st, st', h₅, e⟩ := h.birth (c := d) (by omega) (Nat.le_of_lt hij) h₂
  have h₆ : Tie (doer acts more) (annals cfg acts more) t j := by subst e; exact .created h₄ h₅ hj
  obtain ⟨⟨l, n, ha⟩, -⟩ := h.logged _ _ _ _ _ _ h₅
  obtain ⟨q, w, hq, hr, -⟩ := h.asked ha
  have h₇ : c' = 0 := ((h.arrives t).soundly hA hB).worded.asks hB.discreet hq hr
  have hwt := h.who t _ ha
  rcases Nat.lt_or_eq_of_le h₃ with hlt | rfl
  · exact .trans (.single (.own hlt hi (by rw [hwt]; show some c' = _; rw [h₇]; exact congrArg some (by omega)))) (.single h₆)
  · exact .single h₆

/-- **The capability of the context of the first entry is, where the two steps meet, at least what it was** (B7.2.2; B8.4; S2 C45, L1). It can come from another authority. -/
theorem Displaced.rank (hA : Accepted Γ P) (h : Unrolled P cfg acts more) {K : Nat → Prop} {i n c : Nat} {φ : Relabel} {R : IdSet} {σ : Config (Ctl Θ Empty)} (hD : Displaced P cfg acts more K i n φ R σ) (hc : ∀ k, i ≤ k → k < n → K k → doer acts more k ≠ some c) (l : Nat) :
    capRank (cap (cfg i).st.S (cfg i).st.L.reg c l) ≤ capRank (cap σ.st.S σ.st.L.reg c l) :=
  (hD.replay.foreign hA.contract (h.arrives i) (c := c) fun k a h₁ h₂ h₃ h₄ e => hc k h₁ h₂ h₃ (e ▸ h.who k a h₄)).2.2.2 l

/-- **Two steps of two contexts that the history does not order meet** (B7.22; B7.26–29; B8.4; S2 C44–C46): the configuration `σ` before both, where each context has its control, with a legal request; the places that remain keep their whole structure, and their owners but for a step that is left out. -/
theorem Records.meeting (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) {t : Trace Θ Empty} (ht : Progress P (Ext.empty Θ) .typed P.init t) (hrec : Records P t cfg acts more) {i j c d : Nat} (hij : i < j) (hi : doer acts more i = some c) (hj : doer acts more j = some d) (hcd : c ≠ d) (hn : ¬ Earlier (doer acts more) (annals cfg acts more) i j) :
    ∃ φ R σ, Displaced P cfg acts more (fun k => Earlier (doer acts more) (annals cfg acts more) k j) i j φ R σ ∧ Trees φ.place R.place (cfg j).st.S.P σ.st.S.P ∧ Housed φ R.place (Unspoiled cfg acts (fun k => Earlier (doer acts more) (annals cfg acts more) k j) (fun d S p => d.Reowns S p) i j) (cfg j).st.S σ.st.S ∧ (∀ k, i ≤ k → k < j → Earlier (doer acts more) (annals cfg acts more) k j → doer acts more k ≠ some c) ∧
      σ.Q c = (cfg i).Q c ∧ σ.Q d = ((cfg j).Q d).map (·.over φ) ∧ (P.epilogue : Demand Θ).over φ = P.epilogue ∧ 2 ≤ (cfg i).st.S.C.length := by
  have h := hrec.unrolled hA.contract ht
  have hci := hrec.doer_control hA.contract ht hi
  have hdj := hrec.doer_control hA.contract ht hj
  have hC := h.crowded hA hB hij hi hj hci hdj hcd hn
  obtain ⟨φ, R, σ, hD, hT, hH⟩ := h.displaces hA hB hbl _ i j (fun k => Earlier (doer acts more) (annals cfg acts more) k j) rfl (Nat.le_of_lt hij) fun _ _ _ _ h₁ h₂ => h₁.trans h₂
  have away : ∀ k, i ≤ k → k < j → Earlier (doer acts more) (annals cfg acts more) k j → doer acts more k ≠ some c := fun k hik _ he hw => by
    rcases Nat.lt_or_eq_of_le hik with hlt | rfl
    · exact hn (.trans (.single (.own hlt hi hw)) he)
    · exact hn he
  have hso := (h.arrives i).soundly hA hB
  have hst : σ.Q c = (cfg i).Q c := hD.still c fun k hik hkj hK => ⟨away k hik hkj hK, by
    rintro ⟨c', ps, s, vs, o', st, st', hb, e⟩
    obtain ⟨-, rfl, -⟩ := h.logged k _ _ _ _ _ hb
    obtain ⟨q, hq⟩ := hci
    have h₁ : (cfg i).st.S.Live c := (hso.live c).1 (by rw [hq]; nofun)
    have h₂ := h.contexts hik
    have h₃ : c < (cfg i).st.S.C.length := Classical.byContradiction fun hge => not_live_of_ge (Nat.le_of_not_lt hge) h₁
    omega⟩
  have hct := (hD.control d fun k hik hkj hw => by
    rcases hw with hw | ⟨c', ps, s, vs, o', st, st', hb, e⟩
    · exact .single (.own hkj hw hj)
    · subst e; exact .single (.created hkj hb hj)).1
  have hfix : φ.Fixes (idsOf (cfg i).st.S) (cfg i).st.S.nF := ⟨hD.fixed.1, hD.fixed.2.1, hD.fixed.2.2⟩
  have hep := epilogue_fixed hA hB (hso.scope fun q hq => hso.begun (by omega) hq) hfix
  exact ⟨φ, R, σ, hD, hT, hH, away, hst, hct, hep, hC⟩

/-- **`Aim.Meet`** (B7.22; B7.26–29; B8.4; S2 C44–C46), under the acceptance, the fragment, and the contract of the declared operations. -/
theorem meets (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) : Aim.Meet P := fun t cfg acts more ht hrec i j c d hij hi hj hcd hn => by
  obtain ⟨φ, R, σ, hD, -, -, away, hst, hct, hep, -⟩ := hrec.meeting hA hB hbl ht hij hi hj hcd hn
  have hsσ := (show Arrives P σ from hD.reached).soundly hA hB
  refine ⟨φ, R, σ, hD, away, hst, hct, fun q r hq hr => hsσ.legal c q r (hst.trans hq) hr, fun q r hq hr => ?_⟩
  have hr' : request P (q.over φ) = some (.core (r.over φ)) := by rw [request_over hep, hr]; rfl
  exact ⟨hr', hsσ.legal d _ _ (by rw [hct, hq]; rfl) hr'⟩

end Ern.ControlFlow
