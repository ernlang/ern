import Ern.ControlFlow.Projected

/-!
# The absence of races on the graphs of an accepted program (B7.28; B8.4; S2 C30, C33, C50–C52)

`specs/ERN_Control_Flow_Specification_v0.md`, B7.28 and B8.4, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C30, C33 and C50–C52. These are statements on the graphs that correspond to the executions of the machine. They say nothing of the accesses of a target, which need their own correspondence (OB-C12, OB-C19, OB-C20).

* `race_free`: at the grain of the phases, no two events of an element of `Exec_type(P)` are a race: each pair in conflict has a producer on both sides, those of an O4, of an O8, of a C5, of an attempt and of an interrupted phase included. The disposition of the storage is a premise (`Realization.Lawful.apart`): two distinct leaves have no byte in common, so a pair in conflict is on one leaf, and there is no reuse to order;
* `Pictured`: a history where each access event is the one of a step that the classification of S2 covers; `projected_race_free`: there, and only there, the premises of the conditional theorem of S2 C52 hold of the projection, and give the same conclusion. With a transfer, an O8, a creation that moves values or an attempt, `CorrQ1` fails, and this theorem does not apply.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds}

section
variable {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop}

namespace Enacted

/-- The bytes of an access event are those of its leaf (S2 C30, C38, C50). -/
theorem _root_.Ern.ControlFlow.range_leaf {H : Nat → Option (Happening Θ)} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {e : (ρ.chronicle H).Ev} {r : Range} (h : (ρ.graph H rf mo).range? e = some r) : ∃ l t', traitAt ρ H e = some t' ∧ t'.leaf = some l ∧ r = ρ.bytes l := by
  obtain ⟨x, hx, hk, -⟩ := Realization.event e
  have ht := traitAt_some (ρ := ρ) hx hk
  unfold Graph.range? at h
  rw [trait_acc ht] at h
  generalize ((ρ.events x)[e.2.1]).2 = m at h ht
  cases m with
  | read l v | write l v => refine ⟨l, _, ht, rfl, ?_⟩; by_cases ha : AtomicLeaf Θ.ks l <;> simp [Realization.mark, ha, accOf] at h <;> exact h.symm
  | load l o v | store l o v | update l o v v' => exact ⟨l, _, ht, rfl, (Option.some.inj h).symm⟩
  | _ => cases h

/-- **Two events in conflict access one leaf** (S2 C30, C50), where the bytes of distinct leaves do not meet. -/
theorem one_leaf (E : Enacted Γ P B t cfg acts more ρ rf mo) {a b : (ρ.chronicle (annals cfg acts more)).Ev} (h : (ρ.graph (annals cfg acts more) rf mo).Conflict a b) : ∃ l x y, Accessing ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo a l x ∧ Accessing ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo b l y := by
  obtain ⟨ra, rb, h₁, h₂, -, hi, -⟩ := h
  obtain ⟨l, t₁, ht₁, hl₁, rfl⟩ := range_leaf h₁
  obtain ⟨l', t₂, ht₂, hl₂, rfl⟩ := range_leaf h₂
  obtain rfl : l = l' := Classical.byContradiction fun hn => E.lawful.apart l l' hn hi
  obtain ⟨x, hx⟩ := E.accesses (rf := rf) (mo := mo) ht₁ hl₁
  obtain ⟨y, hy⟩ := E.accesses (rf := rf) (mo := mo) ht₂ hl₂
  exact ⟨l, x, y, hx, hy⟩

/-- **No two events of the graph are a race** (S2 C33), at the grain of the phases. -/
theorem no_races (E : Enacted Γ P B t cfg acts more ρ rf mo) (a b : (ρ.chronicle (annals cfg acts more)).Ev) : ¬ (ρ.graph (annals cfg acts more) rf mo).Race a b := by
  rintro ⟨hc, hcf, hna, hab, hba⟩
  obtain ⟨l, x, y, hx, hy⟩ := E.one_leaf hcf
  obtain ⟨-, -, -, -, -, -, hw⟩ := hcf
  have hne : x.source.1 ≠ y.source.1 := by rw [← hx.ctx, ← hy.ctx]; exact hc
  have hs := hna.imp (fun h h' => h (hx.atomic.2 h')) fun h h' => h (hy.atomic.2 h')
  rcases Nat.lt_trichotomy a.1 b.1 with hlt | heq | hlt
  · exact hab (E.clashes hx hy hlt hne hw hs)
  · have := hx.entry; rw [heq, hy.entry] at this; cases this; exact hne rfl
  · exact hba (E.clashes hy hx hlt (Ne.symm hne) hw.symm hs.symm)

end Enacted

/-- **No element of `Exec_type(P)` has a race** (B7.28; B8.4; S2 C33, C51, C52), for an accepted program of the fragment under the contracts of others, that of the disposition of the storage included. -/
theorem race_free (hA : Accepted Γ P) (hB : Fragment B P) (hE : Aim.Established ρ) (e : Exec (side P ρ)) (he : ExecType P (Ext.empty Θ) (side P ρ) e) : ∀ a b, ¬ e.G.Race a b := by
  obtain ⟨t, Ev, G, d⟩ := e
  have hcorr : Mirrors P ρ t G d := he.1.corr
  cases hcorr with
  | mk h rf mo hmo => exact (Enacted.of hA hB hE h he).no_races

/-! ## The conditional theorem of S2 C52 -/

/-- **Each access event is the one of a step that the classification covers** (S2 C36, C52, Q1): the main one of an operation other than an O4, an O8 or a C5. -/
def Pictured (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) : Prop := ∀ (e : (ρ.chronicle H).Ev) (t : Trait), traitAt ρ H e = some t → t.leaf ≠ none → ∃ c d o st st', H e.1 = some (.done c d o st st') ∧ ¬ d.Moves ∧ e.2.1 = (ρ.beat c st st' d o).before.length

/-- **The premises of S2 C52 hold of the projection of such a history** (B8.4; S2 C29–C31, C48, C50, C52), and its conclusion with them. -/
theorem projected_race_free (hA : Accepted Γ P) (hB : Fragment B P) (hS : Single P) (hE : Aim.Established ρ) {N : Nat} {K : StepEvents (ρ.chronicle (annals cfg acts more)).Ev} (h : Records P t cfg acts more) (he : ExecType P (Ext.empty Θ) (side P ρ) (Aim.triple P ρ t cfg acts more rf mo)) (hK : Depicts ρ (annals cfg acts more) N K)
    (hfin : ∀ i, N ≤ i → annals cfg acts more i = none) (hr : Pictured ρ (annals cfg acts more)) :
    ∃ D : AccessData (ρ.graph (annals cfg acts more) rf mo) ((publics (annals cfg acts more) N).map (·.2)) K, CorrQ1 (ρ.graph (annals cfg acts more) rf mo) ((publics (annals cfg acts more) N).map (·.2)) K D ∧ CorrQ2 Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) (ρ.graph (annals cfg acts more) rf mo) K D ∧ CorrQ3 D ∧
      CorrQ4 Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) K ∧ CtlAtomic Θ.ks Θ.L (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) ∧ ∀ a b, ¬ (ρ.graph (annals cfg acts more) rf mo).Race a b := by
  have E := Enacted.of hA hB hE h he
  obtain ⟨D, hD, -, -, hsafe⟩ := projects hA hB hS hE t cfg acts more rf mo h he N K hK
  have hsafe := hsafe hfin
  have hU := E.unfolding
  -- an access event has a leaf, and is one of a step
  have acc : ∀ {e}, (ρ.graph (annals cfg acts more) rf mo).IsAcc e → ∃ t' l, traitAt ρ (annals cfg acts more) e = some t' ∧ t'.leaf = some l := fun {e} ha => by
    obtain ⟨x, hx, hk, -⟩ := Realization.event e
    have ht := traitAt_some (ρ := ρ) hx hk
    obtain ⟨l, k, ord, hl, -⟩ := mark_acc (ρ := ρ) (t := ((ρ.events x)[e.2.1]).2) (by unfold Graph.IsAcc at ha; rwa [trait_acc ht] at ha)
    exact ⟨_, l, ht, hl⟩
  have still : ∀ {e}, (ρ.graph (annals cfg acts more) rf mo).IsAcc e → ∀ c d o st st', annals cfg acts more e.1 = some (.done c d o st st') → ¬ d.Moves := fun {e} ha c d o st st' hx => by
    obtain ⟨t', l, ht, hl⟩ := acc ha
    obtain ⟨c', d', o', s, s', hx', hm, -⟩ := hr e t' ht (by rw [hl]; nofun)
    rw [hx] at hx'; cases hx'; exact hm
  have q1 : CorrQ1 (ρ.graph (annals cfg acts more) rf mo) ((publics (annals cfg acts more) N).map (·.2)) K D := fun e ha => by
    obtain ⟨t', l, ht, hl⟩ := acc ha
    obtain ⟨c, d, o, st, st', hx, -, hp⟩ := hr e t' ht (by rw [hl]; nofun)
    have hN : e.1 < N := Nat.lt_of_not_le fun hle => by rw [hfin _ hle] at hx; cases hx
    obtain ⟨rfl, rfl, -⟩ := hU.done _ _ _ _ _ _ hx
    obtain ⟨k, hk⟩ := (projected (rf := rf) (mo := mo) hU hK ha hN).2 ⟨c, d, o, hx, hp⟩
    obtain ⟨hkl, -⟩ := E.step_event hK hk
    exact .inl ⟨k, by simpa using hkl, hk⟩
  have isacc : ∀ {e r}, (ρ.graph (annals cfg acts more) rf mo).range? e = some r → (ρ.graph (annals cfg acts more) rf mo).IsAcc e := fun h => isAcc_of_range h
  have q2 : CorrQ2 Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) (ρ.graph (annals cfg acts more) rf mo) K D := fun i j a b ha hb hc hs => by
    obtain ⟨ra, rb, h₁, h₂, -⟩ := hc
    obtain ⟨x, t₁, hx, ht₁, hl₁, -, hx'⟩ := depicts_typed (rf := rf) (mo := mo) hU hK ha (isacc h₁) (still (isacc h₁))
    obtain ⟨y, t₂, hy, ht₂, hl₂, -, hy'⟩ := depicts_typed (rf := rf) (mo := mo) hU hK hb (isacc h₂) (still (isacc h₂))
    exact ⟨x, y, hx, hy, by rw [← hD a t₁ _ ht₁ hl₁, ← hD b t₂ _ ht₂ hl₂]; exact hs, hx', hy'⟩
  have q3 : CorrQ3 D := fun a b hc hne => by
    exfalso
    obtain ⟨ra, rb, h₁, h₂, -, hi, -⟩ := hc
    obtain ⟨l, t₁, ht₁, hl₁, rfl⟩ := range_leaf h₁
    obtain ⟨l', t₂, ht₂, hl₂, rfl⟩ := range_leaf h₂
    rw [hD a t₁ _ ht₁ hl₁, hD b t₂ _ ht₂ hl₂] at hne
    exact E.lawful.apart l l' hne hi
  have hctl : CtlAtomic Θ.ks Θ.L (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) := fun k hk ctl hc => by
    have hk' : k < (publics (annals cfg acts more) N).length := by simpa using hk
    obtain ⟨c, d, o, w, -, hx, hs, hl⟩ := publics_at hU hk'
    rw [publicState_at hk', List.getElem_map] at hc
    suffices ha : AtomicLeaf Θ.ks ctl by
      have hz := hS.sized ctl
      unfold AtomicLeaf at ha; unfold ZeroAtomic at hz
      cases hd : Θ.ks.SharedDiscipline ctl with
      | none => rw [hd] at ha; cases ha
      | some x => cases x with
        | atomic sz al => exact ⟨sz, al, rfl, fun h => hz ⟨al, by rw [hd, h]⟩⟩
        | _ => rw [hd] at ha; cases ha
    -- the controller is the one of the operation
    generalize (publics (annals cfg acts more) N)[k].1 = i at hx hs hl hc
    generalize (publics (annals cfg acts more) N)[k].2 = lbl at hl hc
    suffices hu : ∃ op, d = .mutex op ∧ controllerAt Θ.L (cfg i).st.S op.value.2 = some ctl by
      obtain ⟨op, rfl, hu⟩ := hu; exact E.controls i _ hx op rfl ctl hu
    have entry : ∀ {m e}, lockAt Θ.L (cfg i).st.S (cfg i).st.L.reg m = some e → ctlOf Θ.L (cfg i).st.kern e = some ctl → controllerAt Θ.L (cfg i).st.S m = some ctl := fun {m e} he h => by
      obtain ⟨y, hy, hg⟩ := lockAt_some he
      unfold ctlOf at h
      rw [show (cfg i).st.kern.2.1[e]? = some y from hy] at h
      exact (controller_of hg).symm.trans h
    cases d with
    | mutex op =>
      refine ⟨op, rfl, ?_⟩
      cases op with
      | create m => obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl; exact (controller_of (e := ⟨g, none⟩) (Option.mem_toList.1 hg)).symm.trans hc
      | acquire m sh | unlock m g | recover m => obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl; exact entry (Option.mem_toList.1 hz) hc
    | observe | cas => cases o <;> first | (obtain ⟨z, -, rfl⟩ := List.mem_map.1 hl; cases hc) | cases hl
    | rmw => cases o <;> first | (cases List.mem_singleton.1 hl; cases hc) | cases hl
    | launch ps sh vs => have := List.mem_singleton.1 hl; subst this; unfold launchLabel at hc; split at hc <;> cases hc
    | value | pure => cases hl
    | _ => cases List.mem_singleton.1 hl; cases hc
  have h₀ : publicState (annals cfg acts more) (fun i => (cfg i).st) N 0 = (SC.ofS3 (S3.init P.statics), [], []) := (publicState_zero hU).trans (by show (cfg 0).st.kern = _; rw [E.unrolled.start]; rfl)
  exact ⟨D, q1, q2, q3, depicts_present hU hK ρ.orders, hctl, no_race hU.disjoint hA.contract.statics h₀ (corresponds hU hfin hK rf mo) hsafe q1 q2 q3 hctl⟩

end

end Ern.ControlFlow
