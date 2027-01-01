import Ern.ControlFlow.Realized

/-!
# The validity intervals of the storage in a history (B7.28–29; S2 C50, C51)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.26–29, last row of the table, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C27, C50, C51.

* `trait_usable`: an operation accesses leaves that are usable in the state where it starts, but for the constructions of a creation, in the frame that it has just made;
* `within_life`: in the order of the history, each access comes after the birth of its leaf and before its end, the constructions being after the births of the same step, and the ends that a C7 causes before its `complete`;
* `storageOf`: the data that the inherited conditions of C51 ask for, with the initial writes (B1.6).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ρ : Realization Θ}

/-- The leaves of the accesses of a transfer (S1 §63). -/
theorem copies_leaf {P : List Place} {V : Content} {src dst l : Nat} {m : Trait} (h : m ∈ copies P V src dst) (hl : m.leaf = some l) : l ∈ footprint P src ∨ ∃ l₀ ∈ footprint P src, corr P src dst l₀ = some l := by
  obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
  split at h
  · rename_i l' hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · cases hl; exact .inl hx
    · cases hl; exact .inr ⟨x, hx, hc⟩
  · cases h

/-- The sources and the destinations of the transfers of a legal creation are usable when the new frame has been made (S2 C5.2). -/
theorem phases_usable {k : K} {fin : S3} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin c T vs → TransferPreserveAux.KBase T → (∀ v ∈ vs, TransferPreserveAux.FrameOwned T.P v.2) → ∀ v ∈ vs, T.flat.Usable v.1 ∧ T.flat.Usable v.2
  | [], _, _, _, _, _, hv => by cases hv
  | u :: vs, T, ⟨hp, hrest⟩, hk, hown, v, hv => by
    have hlive := SC.live_of_hasRight hp.srcRight
    have hsu : T.flat.Usable u.1 := PreservationAux.view_usable_flat hlive hp.srcUsable
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨hsu, PreservationAux.view_usable_flat hlive hp.dstUsable⟩
    · obtain ⟨h₁, h₂⟩ := phases_usable (T := transferEffC T c u.1 u.2) hrest (valTransfer_base hk hp (hown u (.head _))) (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) v hv
      exact ⟨transfer_usable_back (s := T.flat) hk.2.1 hsu h₁, transfer_usable_back (s := T.flat) hk.2.1 hsu h₂⟩

/-- **The accesses of an operation reach storage that is valid when it starts**, or that this very step has made (B7.28; S2 C51): the constructions of a creation, after its births. -/
theorem trait_usable (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') {m : Trait} (hm : m ∈ (ρ.beat c st st' d o).all) {l : Nat} (hml : m.leaf = some l) :
    st.S.flat.Usable l ∨ st.S.P.length ≤ l ∧ l < st'.S.P.length ∧ isLeaf st'.S.P l ∧ ∃ ps s vs, d = .launch ps s vs := by
  have hw : WF3 st.S.flat := hk.1.1.2
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have eff : ∀ {a x : Nat}, effective st.S.flat a x ≠ none → st.S.flat.Usable x := fun h => by
    obtain ⟨y, hy, ya, yl, -⟩ := eff_present h
    exact (covered_usable hk hy ya yl).2.2
  have of_ : ∀ {ls : List Trait}, (∀ x ∈ ls, ∀ l, x.leaf = some l → st.S.flat.Usable l) → m ∈ (Beat.of ls).all → st.S.flat.Usable l := fun h hm => by
    rcases Beat.of_mem hm with hm | rfl
    · exact h m hm l hml
    · cases hml
  have part : ∀ {p x : Nat}, st.S.flat.Usable p → x ∈ footprint st.S.P p → st.S.flat.Usable x := fun hp hx => usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 hx).2.2 hp
  have ends : ∀ {ls : List Trait} {t : Trait}, t.leaf = none → (∀ x ∈ ls, x.leaf = none) → m ∈ ls ++ [t] → False := fun ht h hm => by
    rcases List.mem_append.1 hm with hm | hm
    · rw [h m hm] at hml; cases hml
    · cases List.mem_singleton.1 hm; rw [ht] at hml; cases hml
  cases d with
  | readV a p | follow a p s =>
    left
    cases o with
    | content vs => exact of_ (fun x hx l hxl => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; cases hxl; exact eff ((hpre : Read3Pre _ _ _).effectivePresent _ hy)) (Beat.mem_on.1 hm)
    | _ => exact (ends (ls := []) rfl nofun hm).elim
  | write a p vs =>
    refine .inl (of_ (fun x hx l hxl => ?_) (Beat.mem_on.1 hm))
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain rfl : y = l := Option.some.inj hxl
    exact eff (by rw [show effective st.S.flat a y = _ from (hpre : Write3Pre _ _ _).effectiveModify _ hy]; nofun)
  | store a p ord vs =>
    refine .inl (of_ (fun x hx l hxl => ?_) hm)
    have hy : ∃ y ∈ region st.S p, ∃ v, x = stores Θ ord y v := by
      rcases List.mem_append.1 hx with hx | hx <;> · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨y, (List.mem_filter.1 hy).1, _, rfl⟩
    obtain ⟨y, hy, v, rfl⟩ := hy
    have : y = l := by unfold stores at hxl; split at hxl <;> cases hxl <;> rfl
    subst this
    exact eff ((hpre : WriteSharedCPre _ _ _ _ _ _ _).o11.effectivePresent _ hy)
  | observe a p ord =>
    left
    cases o with
    | val v =>
      have h₀ : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l ord) False := hpre
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        rw [hu] at h₀
        cases List.mem_singleton.1 hm; cases hml
        exact eff (h₀.read.effectivePresent _ (.head _))
      · cases List.mem_singleton.1 hm; cases hml
    | _ => exact (ends (ls := []) rfl nofun hm).elim
  | rmw a p ord f args =>
    left
    cases o with
    | val v =>
      have h₀ : ∀ v, WriteSharedCPre Θ.ks st.S c a (region st.S p) (some ord) (.rmw v) := hpre
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        cases List.mem_singleton.1 hm; cases hml
        exact eff ((h₀ 0).o11.effectivePresent _ (by rw [unitOf_eq hu]; exact .head _))
      · cases List.mem_singleton.1 hm; cases hml
    | _ => exact (ends (ls := []) rfl nofun hm).elim
  | cas a p sc fl q e n =>
    left
    cases o with
    | cas v b =>
      have h₀ : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l fl) False := (hpre : CasOrdersOK sc fl ∧ _).2
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        rw [hu] at h₀
        cases List.mem_singleton.1 hm
        have : u = l := by cases b <;> cases hml <;> rfl
        subst this
        exact eff (h₀.read.effectivePresent _ (.head _))
      · cases List.mem_singleton.1 hm; cases hml
    | _ => exact (ends (ls := []) rfl nofun hm).elim
  | transfer a src a' dst =>
    have hp : TransferPreC Θ.ks.toK st.S c src dst := hpre
    have hlive := SC.live_of_hasRight hp.srcRight
    have h₁ := PreservationAux.view_usable_flat hlive hp.srcUsable
    have h₂ := PreservationAux.view_usable_flat hlive hp.dstUsable
    refine .inl (of_ (fun x hx l hxl => ?_) ((Realization.transfer_mem hm).resolve_right fun e => by rw [e] at hml; cases hml))
    rcases copies_leaf hx hxl with h | ⟨l₀, h, hc⟩
    · exact part h₁ h
    · exact part h₂ (SyncInitAux.corr_leaf' (t := st.S.flat) hw h₂.lt hp.sameShape h hc).1
  | install x a p =>
    have hp : StorePreC st.S c x p := hpre
    rcases Realization.install_mem.1 hm with rfl | rfl <;> cases hml
    exact .inl (PreservationAux.view_usable_flat (SC.live_of_hasRight hp.right) hp.usable)
  | endV | free | exit | bootExit => exact (ends rfl (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl) hm).elim
  | alloc | enter | bootEnter => exact (ends rfl (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl) hm).elim
  | finish =>
    have hm : m ∈ shuts st st' ++ [.loss, .role (.complete c)] := hm
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; cases hml
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> cases hml
  | join e => cases List.mem_singleton.1 (show m ∈ [Trait.role (.join e)] from hm); cases hml
  | mutex op =>
    left
    -- the leaf is the controller, which every operation of a mutex reaches
    have ctl : ∀ {u}, controllerAt Θ.L st.S op.value.2 = some u → st.S.flat.Usable u := fun hu => by
      obtain ⟨_, _, _, -, -, -, he⟩ := mutex_reaches (hpre : KPre c (.mutex op : Demand Θ) st) hu
      exact eff he
    cases op with
    | create | acquire | unlock | recover =>
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        have hu := ctl hu
        simp [Beat.all] at hm
        first | (subst hm; cases hml; exact hu) | (rcases hm with rfl | rfl <;> first | (cases hml; done) | (cases hml; exact hu))
      · cases List.mem_singleton.1 hm; cases hml
  | launch ps s vs =>
    have hm : m ∈ opens st st' ++ (vs.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [.loss] ++ [.role (.spawn st.S.C.length)] := hm
    rcases List.mem_append.1 hm with h | h
    · replace h := (List.mem_append.1 h).resolve_right fun h => by cases List.mem_singleton.1 h; cases hml
      rcases List.mem_append.1 h with h | h
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; cases hml
      · obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
        have hp : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := hpre
        obtain ⟨hb₁, hb₂⟩ := hp.loaded.base hk
        obtain ⟨fin, htr⟩ := hp.loaded.transfers
        have hvb : (v.2.1, st.S.P.length + v.2.2) ∈ boards st.S vs := List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) hv
        have hu := phases_usable htr hb₁ hb₂ _ hvb
        obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
        have hfp : ∀ q, footprint st'.S.P q = footprint (spawnCreate st.S c (s.at st.S.P.length)).P q := fun q => by rw [hS]; exact footprint_congr hp₁ hp₂ q
        have hlen : st'.S.P.length = (spawnCreate st.S c (s.at st.S.P.length)).P.length := by rw [hS]; exact hp₁
        have hdst : st.S.P.length + v.2.2 < st'.S.P.length := by rw [hlen]; exact hu.2.lt
        -- a leaf of a source or of a destination was there and usable, or is new
        have either : ∀ {q x}, (spawnCreate st.S c (s.at st.S.P.length)).flat.Usable q → x ∈ footprint st'.S.P q → st.S.flat.Usable x ∨ st.S.P.length ≤ x ∧ x < st'.S.P.length ∧ isLeaf st'.S.P x := fun {q x} hq hx => by
          by_cases hold : x < st.S.P.length
          · rw [hfp] at hx
            exact .inl (created_back hk hp.loaded.live (usable_of_partOf hb₁.2.1 _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 hx).2.2 hq) hold)
          · exact .inr ⟨Nat.le_of_not_lt hold, (mem_footprint.1 hx).1, (mem_footprint.1 hx).2.1⟩
        rcases copies_leaf h hml with h | ⟨l₀, h, hc⟩
        · exact (either hu.1 h).imp id fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃, ps, s, vs, rfl⟩
        · exact (either hu.2 (SyncInitAux.corr_leaf' (t := st'.S.flat) hk'.1.1.2 hdst (launch_shape hs hv) h hc).1).imp id fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h₃, ps, s, vs, rfl⟩
    · cases List.mem_singleton.1 h; cases hml
  | _ => exact (ends (ls := []) rfl nofun hm).elim

end

/-! ## In a history (B7.28–29; S2 C51) -/

section
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ}

/-- The trait of an event of the chronicle. -/
def traitAt (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (e : (ρ.chronicle H).Ev) : Option Trait := (H e.1).bind fun x => ((ρ.events x)[e.2.1]?).map (·.2)

theorem traitAt_some {e : (ρ.chronicle H).Ev} {x : Happening Θ} (hx : H e.1 = some x) (hk : e.2.1 < (ρ.events x).length) : traitAt ρ H e = some ((ρ.events x)[e.2.1]).2 := by
  unfold traitAt; rw [hx, Option.bind_some, List.getElem?_eq_getElem hk]; rfl

/-- The places only grow in number (S1 §40). -/
theorem Unfolding.places (h : Unfolding H s) {i j : Nat} (hij : i ≤ j) : (s i).S.P.length ≤ (s j).S.P.length := by
  induction hij with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rcases h.step j with ⟨c, d, o, w, -, hs⟩ | ⟨e, -⟩
    · exact Nat.le_trans ih (succ_extends hs).len
    · rw [e]; exact ih

/-- The registries keep their invariant (S2 C21, C23). -/
theorem Unfolding.library (h : Unfolding H s) (h₀ : LibInv Θ.L (s 0).kern) : ∀ i, LibInv Θ.L (s i).kern
  | 0 => h₀
  | i + 1 => by
    rcases h.step i with ⟨c, d, o, w, -, hs⟩ | ⟨e, -⟩
    · exact (trace_inv h.disjoint (succ_trace hs).restricted (h.kernels i) (h.library h₀ i)).2
    · rw [e]; exact h.library h₀ i

/-- An existing leaf that is not usable any more stays so: its identity is not used again (S1 §40; S2 C50). -/
theorem Unfolding.gone (h : Unfolding H s) {i j l : Nat} (hij : i ≤ j) (hl : l < (s i).S.P.length) (hu : (s j).S.flat.Usable l) : (s i).S.flat.Usable l := by
  induction hij with
  | refl => exact hu
  | @step j hij ih =>
    refine ih ?_
    rcases h.step j with ⟨c, d, o, w, -, hs⟩ | ⟨e, -⟩
    · exact ((succ_usable (h.kernels j) hs (Nat.lt_of_lt_of_le hl (h.places hij))).1 hu).1
    · rw [← e]; exact hu

/-- The copies are accesses only. -/
theorem copies_access {P : List Place} {V : Content} {src dst : Nat} {m : Trait} (h : m ∈ copies P V src dst) (l : Nat) : m ≠ .begins l ∧ m ≠ .ends l := by
  obtain ⟨x, -, h⟩ := List.mem_flatMap.1 h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨nofun, nofun⟩
  · cases h

/-- What a birth and an end say of the two states of their operation (S2 C27, C51), and which operations have them. -/
theorem trait_validity {c : Nat} {st st' : Shared} {d : Demand Θ} {o : Obs} {m : Trait} (hm : m ∈ (ρ.beat c st st' d o).all) {l : Nat} :
    (m = .begins l → l ∈ born st st') ∧ (m = .ends l → l ∈ dying st st' ∧ ∀ t ∈ (ρ.beat c st st' d o).all, t.leaf = none) := by
  -- an operation whose events are neither births nor ends
  have plain : (∀ x ∈ (ρ.beat c st st' d o).all, ∀ l, x ≠ .begins l ∧ x ≠ .ends l) → (m = .begins l → l ∈ born st st') ∧ (m = .ends l → l ∈ dying st st' ∧ ∀ t ∈ (ρ.beat c st st' d o).all, t.leaf = none) := fun h => ⟨fun e => absurd e (h m hm l).1, fun e => absurd e (h m hm l).2⟩
  have of_ : ∀ {ls : List Trait}, (∀ x ∈ ls, ∀ l, x ≠ .begins l ∧ x ≠ .ends l) → ∀ x ∈ (Beat.of ls).all, ∀ l, x ≠ .begins l ∧ x ≠ .ends l := fun h x hx => by
    rcases Beat.of_mem hx with hx | rfl
    · exact h x hx
    · exact fun l => ⟨nofun, nofun⟩
  have opened : (ρ.beat c st st' d o).all = opens st st' ++ [.loss] → (m = .begins l → l ∈ born st st') ∧ (m = .ends l → l ∈ dying st st' ∧ ∀ t ∈ (ρ.beat c st st' d o).all, t.leaf = none) := fun h => by
    rw [h] at hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm; exact ⟨fun e => by cases e; exact hy, nofun⟩
    · cases List.mem_singleton.1 hm; exact ⟨nofun, nofun⟩
  have shut : ∀ {tl : List Trait}, (∀ x ∈ tl, x = .loss ∨ ∃ r, x = .role r) → (ρ.beat c st st' d o).all = shuts st st' ++ tl → (m = .begins l → l ∈ born st st') ∧ (m = .ends l → l ∈ dying st st' ∧ ∀ t ∈ (ρ.beat c st st' d o).all, t.leaf = none) := fun htl h => by
    have hall : ∀ t ∈ (ρ.beat c st st' d o).all, t.leaf = none := fun t ht => by
      rw [h] at ht
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 ht; rfl
      · rcases htl t ht with rfl | ⟨r, rfl⟩ <;> rfl
    rw [h] at hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm; exact ⟨nofun, fun e => by cases e; exact ⟨hy, hall⟩⟩
    · rcases htl m hm with rfl | ⟨r, rfl⟩ <;> exact ⟨nofun, nofun⟩
  cases d with
  | alloc | enter | bootEnter => exact opened rfl
  | endV | free | exit | bootExit => exact shut (tl := [.loss]) (fun x hx => .inl (List.mem_singleton.1 hx)) rfl
  | finish => exact shut (tl := [.loss, .role (.complete c)]) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; exact hx.imp id fun h => ⟨_, h⟩) rfl
  | launch ps sh vs =>
    have hm : m ∈ opens st st' ++ (vs.flatMap fun v => copies st'.S.P ((Demand.launch ps sh vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [.loss] ++ [.role (.spawn st.S.C.length)] := hm
    rcases List.mem_append.1 hm with h | h
    · by_cases hx : m = .loss
      · subst hx; exact ⟨nofun, nofun⟩
      replace h := (List.mem_append.1 h).resolve_right fun h => hx (List.mem_singleton.1 h)
      rcases List.mem_append.1 h with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact ⟨fun e => by cases e; exact hy, nofun⟩
      · obtain ⟨v, -, h⟩ := List.mem_flatMap.1 h
        have := copies_access h
        exact ⟨fun e => absurd e (this l).1, fun e => absurd e (this l).2⟩
    · cases List.mem_singleton.1 h; exact ⟨nofun, nofun⟩
  | write a p vs => exact plain fun t ht => of_ (fun x hx l => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact ⟨nofun, nofun⟩) t (Beat.mem_on.1 ht)
  | readV a p | follow a p =>
    cases o with
    | content vs => exact plain fun t ht => of_ (fun x hx l => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact ⟨nofun, nofun⟩) t (Beat.mem_on.1 ht)
    | _ => exact plain fun x hx l => by cases List.mem_singleton.1 hx; exact ⟨nofun, nofun⟩
  | store a p ord vs =>
    refine plain (of_ fun x hx l => ?_)
    rcases List.mem_append.1 hx with hx | hx <;> · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; unfold stores; split <;> exact ⟨nofun, nofun⟩
  | transfer a src a' dst => exact plain fun x hx => (Realization.transfer_mem hx).elim (of_ (fun x hx l => copies_access hx l) x) fun e l => by rw [e]; exact ⟨nofun, nofun⟩
  | observe a p ord =>
    refine plain fun x hx l => ?_
    cases o with
    | val v => unfold Realization.beat at hx; dsimp only at hx; split at hx <;> · cases List.mem_singleton.1 hx; exact ⟨nofun, nofun⟩
    | _ => cases List.mem_singleton.1 hx; exact ⟨nofun, nofun⟩
  | rmw a p ord f args =>
    refine plain fun x hx l => ?_
    cases o with
    | val v => unfold Realization.beat at hx; dsimp only at hx; split at hx <;> · cases List.mem_singleton.1 hx; exact ⟨nofun, nofun⟩
    | _ => cases List.mem_singleton.1 hx; exact ⟨nofun, nofun⟩
  | cas a p sc fl q e n =>
    refine plain fun x hx l => ?_
    cases o with
    | cas v b => unfold Realization.beat at hx; dsimp only at hx; split at hx <;> · cases List.mem_singleton.1 hx; cases b <;> exact ⟨nofun, nofun⟩
    | _ => cases List.mem_singleton.1 hx; exact ⟨nofun, nofun⟩
  | mutex op =>
    refine plain fun x hx l => ?_
    cases op with
    | create | acquire | unlock | recover =>
      unfold Realization.beat at hx; dsimp only at hx
      split at hx <;> simp [Beat.all] at hx <;> first | (subst hx; exact ⟨nofun, nofun⟩) | (rcases hx with rfl | rfl <;> exact ⟨nofun, nofun⟩)
  | install => exact plain fun x hx l => by rcases Realization.install_mem.1 hx with rfl | rfl <;> exact ⟨nofun, nofun⟩
  | _ => exact plain fun x hx l => by cases List.mem_singleton.1 hx; exact ⟨nofun, nofun⟩

/-- The operation of an entry, with the state that it gives: a successful one, or one that the program stops in its private phases, which ends the history. -/
def Operates (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (i c : Nat) (d : Demand Θ) (o : Obs) (st' : Shared) : Prop :=
  H i = some (.done c d o (s i) st') ∧ st' = s (i + 1) ∨ ∃ n, H i = some (.begun c d o (s i) st' n) ∧ ∀ j, i < j → H j = none

theorem Operates.unique {i c c' : Nat} {d d' : Demand Θ} {o o' : Obs} {t t' : Shared} (h : Operates H s i c d o t) (h' : Operates H s i c' d' o' t') : c = c' ∧ d = d' ∧ o = o' ∧ t = t' := by
  rcases h with ⟨h, -⟩ | ⟨n, h, -⟩ <;> rcases h' with ⟨h', -⟩ | ⟨n', h', -⟩ <;> cases h.symm.trans h' <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- An operation that is not the last thing that happens is a successful one. -/
theorem Operates.next {i j c : Nat} {d : Demand Θ} {o : Obs} {t : Shared} (h : Operates H s i c d o t) (hij : i < j) (hj : H j ≠ none) : t = s (i + 1) := by
  rcases h with ⟨-, h⟩ | ⟨n, -, h⟩
  · exact h
  · exact absurd (h j hij) hj

/-- An event is one of an attempt, one of an operation, the first one of a created context, or an initial write (B1.6). -/
theorem trait_cases (h : Unfolding H s) {a : (ρ.chronicle H).Ev} {t : Trait} (ha : traitAt ρ H a = some t) :
    H a.1 ≠ none ∧ ((∃ c d v, H a.1 = some (.tried c d v (s a.1)) ∧ t ∈ ρ.tests (s a.1) d v) ∨ (∃ c d o st' w, Operates H s a.1 c d o st' ∧ Succ c d (s a.1) o w st' ∧ (ρ.beat c (s a.1) st' d o).all[a.2.1]? = some t) ∨ (∃ n, t = .role (.start n)) ∨ ∃ ws l v, H a.1 = some (.initial ws (s a.1)) ∧ (l, v) ∈ ws ∧ ρ.Material l ∧ t = .write l v) := by
  obtain ⟨x, hx, hk, -⟩ := Realization.event a
  rw [traitAt_some hx hk] at ha
  refine ⟨by rw [hx]; nofun, ?_⟩
  cases x with
  | initial ws st =>
    obtain ⟨-, rfl, -⟩ := h.initial _ _ _ hx
    obtain ⟨⟨l, v⟩, hm, e⟩ := List.mem_map.1 (show _ ∈ (ws.filter fun w => decide (ρ.Material w.1)).map fun w => (0, Trait.write w.1 w.2) from List.getElem_mem hk)
    obtain ⟨hm, hM⟩ := List.mem_filter.1 hm
    rw [← e] at ha
    exact .inr (.inr (.inr ⟨ws, l, v, hx, hm, of_decide_eq_true hM, (Option.some.inj ha).symm⟩))
  | tried c d v st =>
    obtain ⟨rfl, -⟩ := h.tried _ _ _ _ _ hx
    refine .inl ⟨c, d, v, hx, ?_⟩
    obtain ⟨m, hm, e⟩ := List.mem_map.1 (show _ ∈ (ρ.tests (s a.1) d v).map (c, ·) from List.getElem_mem hk)
    rw [← e] at ha; cases ha; exact hm
  | begun c d o st st' n =>
    obtain ⟨rfl, -, -, ⟨w, hs⟩, hlast⟩ := h.begun _ _ _ _ _ _ _ hx
    have hk' : a.2.1 < (((ρ.beat c (s a.1) st' d o).before.take n).map (c, ·)).length := hk
    have ha : some ((((ρ.beat c (s a.1) st' d o).before.take n).map (c, ·))[a.2.1]'hk').2 = some t := ha
    rw [List.length_map, List.length_take] at hk'
    have hlt : a.2.1 < (ρ.beat c (s a.1) st' d o).before.length := by omega
    refine .inr (.inl ⟨c, d, o, st', w, .inr ⟨n, hx, hlast⟩, hs, ?_⟩)
    rw [List.getElem_map, List.getElem_take] at ha
    unfold Beat.all
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]; exact ha
  | done c d o st st' =>
    obtain ⟨e₁, e₂, -, w, hs⟩ := h.done _ _ _ _ _ _ hx
    subst e₁
    have hk' : a.2.1 < ((ρ.beat c (s a.1) st' d o).all.map (c, ·) ++ (d.fresh (s a.1).S).toList.map fun n => (n, Trait.role (.start n))).length := hk
    have ha : some (((ρ.beat c (s a.1) st' d o).all.map (c, ·) ++ (d.fresh (s a.1).S).toList.map fun n => (n, Trait.role (.start n)))[a.2.1]'hk').2 = some t := ha
    rcases Nat.lt_or_ge a.2.1 ((ρ.beat c (s a.1) st' d o).all).length with hlt | hge
    · rw [List.getElem_append_left (by rw [List.length_map]; exact hlt), List.getElem_map] at ha
      exact .inr (.inl ⟨c, d, o, st', w, .inl ⟨hx, e₂⟩, hs, by rw [List.getElem?_eq_getElem hlt]; exact ha⟩)
    · rw [List.getElem_append_right (by rw [List.length_map]; exact hge)] at ha
      have hm := List.getElem_mem (l := (d.fresh (s a.1).S).toList.map fun n => (n, Trait.role (.start n))) (n := a.2.1 - ((ρ.beat c (s a.1) st' d o).all.map (c, ·)).length) (by rw [List.length_append] at hk'; rw [List.length_map] at hk' ⊢; omega)
      obtain ⟨n, -, e⟩ := List.mem_map.1 hm
      rw [← e] at ha; cases ha
      exact .inr (.inr (.inl ⟨n, rfl⟩))

/-- **Each access lies within the life of its storage** (B7.28; S2 C51), in the order of the history: after the birth of its leaf, the constructions of a step included, and before its end. The attempts are asked to read storage that is valid. This is an order of the history; `lifetime_ordered` says what the graph still has to order. -/
theorem within_life (h : Unfolding H s) (htests : ∀ i c d v st, H i = some (.tried c d v st) → ∀ t ∈ ρ.tests st d v, ∀ l, t.leaf = some l → st.S.flat.Usable l) {a : (ρ.chronicle H).Ev} {t : Trait} {l : Nat} (ha : traitAt ρ H a = some t) (hl : t.leaf = some l) :
    (∀ b, traitAt ρ H b = some (.begins l) → (ρ.chronicle H).Before b a) ∧ ∀ e, traitAt ρ H e = some (.ends l) → (ρ.chronicle H).Before a e := by
  have hlt : ∀ {i l}, (s i).S.flat.Usable l → l < (s i).S.P.length := fun hu => hu.lt
  obtain ⟨hne, hacc⟩ := trait_cases h ha
  by_cases hin : ∃ ws st, H a.1 = some (.initial ws st)
  · -- an initial write is before every operation, on a leaf that was there
    obtain ⟨ws, st, hx⟩ := hin
    obtain ⟨h₀, rfl, -, -, hlen, -⟩ := h.initial _ _ _ hx
    have hll : l < (s 0).S.P.length := by
      rcases hacc with ⟨c, d, v, hx', -⟩ | ⟨c, d, o, st', w, hx', -⟩ | ⟨n, rfl⟩ | ⟨ws', l', v, hx', hm, -, rfl⟩
      · cases hx.symm.trans hx'
      · rcases hx' with ⟨hx', -⟩ | ⟨n, hx', -⟩ <;> cases hx.symm.trans hx'
      · cases hl
      · cases hx.symm.trans hx'; cases hl; rw [← h₀]; exact hlen _ hm
    have later : ∀ {b : (ρ.chronicle H).Ev} {t' : Trait}, traitAt ρ H b = some t' → t'.leaf = none → a.1 < b.1 := fun {b t'} hb ht' => by
      refine Nat.lt_of_le_of_ne (by omega) fun e => ?_
      rcases (trait_cases h hb).2 with ⟨c, d, v, hx', -⟩ | ⟨c, d, o, st', w, hx', -⟩ | ⟨n, rfl⟩ | ⟨ws', l', v, hx', hm, -, rfl⟩
      · rw [← e] at hx'; cases hx.symm.trans hx'
      · rw [← e] at hx'; rcases hx' with ⟨hx', -⟩ | ⟨n, hx', -⟩ <;> cases hx.symm.trans hx'
      · obtain ⟨x, hx', hk, -⟩ := Realization.event b
        rw [← e, hx] at hx'; cases hx'
        rw [traitAt_some (x := .initial ws (s a.1)) (by rw [← e]; exact hx) hk] at hb
        obtain ⟨w, -, e'⟩ := List.mem_map.1 (show _ ∈ (ws.filter fun w => decide (ρ.Material w.1)).map fun w => (0, Trait.write w.1 w.2) from List.getElem_mem hk)
        rw [← e'] at hb; cases hb
      · cases ht'
    refine ⟨fun b hb => ?_, fun e he => .inl (later he rfl)⟩
    exfalso
    rcases (trait_cases h hb).2 with ⟨c, d, v, -, ht⟩ | ⟨c, d, o, st', w, -, -, ht⟩ | ⟨n, e⟩ | ⟨_, _, _, -, -, -, e⟩
    · obtain ⟨u, o, e, -⟩ := ρ.loads _ _ _ _ ht; cases e
    · obtain ⟨-, g⟩ := List.mem_filter.1 ((trait_validity (List.mem_of_getElem? ht) (l := l)).1 rfl)
      have := (of_decide_eq_true g).1
      have := h.places (Nat.zero_le b.1)
      omega
    · cases e
    · cases e
  -- where an access is, and in which state its leaf is
  have hacc : ((s a.1).S.flat.Usable l ∨ (s a.1).S.P.length ≤ l ∧ ∃ c ps sh vs o st', Operates H s a.1 c (.launch ps sh vs) o st' ∧ l < st'.S.P.length) ∧
      ∀ c d o st', Operates H s a.1 c d o st' → (ρ.beat c (s a.1) st' d o).all[a.2.1]? = some t := by
    rcases hacc with ⟨c, d, v, hx, ht⟩ | ⟨c, d, o, st', w, hx, hs, ht⟩ | ⟨n, rfl⟩ | ⟨ws, _, _, hx, -⟩
    · exact ⟨.inl (htests _ _ _ _ _ hx t ht l hl), fun c' d' o' st' h' => by rcases h' with ⟨h', -⟩ | ⟨n, h', -⟩ <;> · rw [hx] at h'; cases h'⟩
    · refine ⟨?_, fun c' d' o' t' h' => by obtain ⟨rfl, rfl, rfl, rfl⟩ := hx.unique h'; exact ht⟩
      rcases trait_usable (h.kernels _) (lrun_kInvCA h.disjoint (succ_trace hs).restricted.run (h.kernels _)) hs (List.mem_of_getElem? ht) hl with hu | ⟨h₁, h₂, -, ps, sh, vs, rfl⟩
      · exact .inl hu
      · exact .inr ⟨h₁, c, ps, sh, vs, o, st', hx, h₂⟩
    · cases hl
    · exact absurd ⟨ws, _, hx⟩ hin
  -- the places that an operation has made are there once something follows it
  have grown : ∀ {i j c d o st'}, Operates H s i c d o st' → i < j → H j ≠ none → st'.S.P.length ≤ (s j).S.P.length := fun ho hij hj => by
    rw [ho.next hij hj]; exact h.places hij
  refine ⟨fun b hb => ?_, fun e he => ?_⟩
  · obtain ⟨hnb, hcb⟩ := trait_cases h hb
    rcases hcb with ⟨c, d, v, -, ht⟩ | ⟨c, d, o, st', w, hx, hs, ht⟩ | ⟨n, e⟩ | ⟨_, _, _, -, -, -, e⟩
    · obtain ⟨u, o, e, -⟩ := ρ.loads _ _ _ _ ht; cases e
    · have hb' := (trait_validity (List.mem_of_getElem? ht) (l := l)).1 rfl
      obtain ⟨g₁, g₂⟩ := List.mem_filter.1 hb'
      have g₂ : (s b.1).S.P.length ≤ l := (of_decide_eq_true g₂).1
      rcases hacc.1 with hu | ⟨h₁, c', ps, sh, vs, o', st'', hx', h₂⟩
      · refine .inl (Nat.lt_of_not_le fun hle => ?_)
        have := h.places hle
        have := hlt hu
        omega
      · rcases Nat.lt_trichotomy b.1 a.1 with hlt' | heq | hgt
        · exact .inl hlt'
        · refine .inr ⟨heq, ?_⟩
          -- the births of a creation come before its constructions
          have ht' := hacc.2 _ _ _ _ hx'
          obtain ⟨kb, hkb⟩ : ∃ kb, kb = b.2.1 := ⟨_, rfl⟩
          rw [← hkb] at ht ⊢
          rw [heq] at hx ht
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hx.unique hx'
          have hR : (ρ.beat c (s a.1) st' (.launch ps sh vs) o).all = opens (s a.1) st' ++ ((vs.flatMap fun v => copies st'.S.P ((Demand.launch ps sh vs : Demand Θ).conveyed (s a.1) o) v.2.1 ((s a.1).S.P.length + v.2.2)) ++ [.loss, .role (.spawn (s a.1).S.C.length)]) := by
            show opens (s a.1) st' ++ _ ++ [Trait.loss] ++ [Trait.role _] = _
            simp only [List.append_assoc]; rfl
          rw [hR] at ht ht'
          have hbl : kb < (opens (s a.1) st').length := Nat.lt_of_not_le fun hge => by
            rw [List.getElem?_append_right hge] at ht
            rcases List.mem_append.1 (List.mem_of_getElem? ht) with hm | hm
            · obtain ⟨v, -, hm⟩ := List.mem_flatMap.1 hm; exact (copies_access hm l).1 rfl
            · simp at hm
          have hal : (opens (s a.1) st').length ≤ a.2.1 := Nat.le_of_not_lt fun hlt => by
            rw [List.getElem?_append_left hlt] at ht'
            obtain ⟨y, -, e⟩ := List.mem_map.1 (List.mem_of_getElem? ht')
            rw [← e] at hl; cases hl
          exact Nat.lt_of_lt_of_le hbl hal
        · have := grown hx' hgt hnb
          omega
    · cases e
    · cases e
  · obtain ⟨hnb, hcb⟩ := trait_cases h he
    rcases hcb with ⟨c, d, v, -, ht⟩ | ⟨c, d, o, st', w, hx, hs, ht⟩ | ⟨n, e⟩ | ⟨_, _, _, -, -, -, e⟩
    · obtain ⟨u, o, e, -⟩ := ρ.loads _ _ _ _ ht; cases e
    · obtain ⟨hd, hnone⟩ := (trait_validity (List.mem_of_getElem? ht) (l := l)).2 rfl
      obtain ⟨g₁, g₂⟩ := List.mem_filter.1 hd
      have g₁ := List.mem_range.1 g₁
      obtain ⟨-, g₂, g₃⟩ := of_decide_eq_true g₂
      refine .inl (Nat.lt_of_not_le fun hle => ?_)
      rcases Nat.lt_or_eq_of_le hle with hlt' | heq
      · rw [hx.next hlt' hne] at g₃
        rcases hacc.1 with hu | ⟨h₁, -⟩
        · exact g₃ (h.gone hlt' (Nat.lt_of_lt_of_le g₁ (h.places (Nat.le_succ _))) hu)
        · have := h.places hle; omega
      · rw [heq] at hx
        have hmem : t ∈ (ρ.beat c (s e.1) st' d o).all := by
          have hh := hacc.2 _ _ _ _ hx
          obtain ⟨ka, hka⟩ : ∃ ka, ka = a.2.1 := ⟨_, rfl⟩
          rw [← hka] at hh
          rw [← heq] at hh; exact List.mem_of_getElem? hh
        have := hnone t hmem
        rw [hl] at this; cases this
    · cases e
    · cases e

/-! ## The condition of C51 (S2 C51, `LifetimeOrdered`) -/

/-- The event `a` is an initial write (B1.6). -/
def Opening (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (a : (ρ.chronicle H).Ev) : Prop := ∃ ws st, H a.1 = some (.initial ws st)

instance (T : Chronicle Nat Nat Nat) : DecidableEq T.Ev := inferInstanceAs (DecidableEq ((i : Nat) × Fin (T i).length))

/-- The entry gives the initial writes, and the access is a write that is not atomic. -/
def startsWith (x : Option (Happening Θ)) (a : Option (Acc Nat Nat)) : Bool := match x, a with
  | some (.initial _ _), some (.plain _ .write) | some (.initial _ _), some (.unit _ (.write _)) => true
  | _, _ => false

/-- The storage identity of each event, as the data of C51 ask it: that of the leaf of an access. The initial writes are those of the first entry (B1.6): they are writes, not atomic, and no step has them (`storageOf_init`). The contents that need no write, and those that a construction gives, are no initial write. -/
def storageOf (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (lbls : List Label) (G : Graph (ρ.chronicle H).Ev Nat Nat Nat Nat) (K : StepEvents (ρ.chronicle H).Ev) : AccessData G lbls K where
  sid e := ((traitAt ρ H e).bind Trait.leaf).getD 0
  init e := startsWith (H e.1) (G.acc? e) && (List.range lbls.length).all fun i => decide (K.ev i ≠ some e)
  init_writes e h := by
    have h := (Bool.and_eq_true _ _ ▸ h).1
    unfold startsWith at h
    split at h
    · rename_i h'; exact ⟨.write, by unfold Graph.kind?; rw [h'], trivial⟩
    · rename_i h'; exact ⟨.write, by unfold Graph.kind?; rw [h']; rfl, trivial⟩
    · cases h
  init_unstepped e h i hi := of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ h).2 i (List.mem_range.2 hi))
  init_origin e h := .inr fun ⟨u, o, k, h'⟩ => by
    have h := (Bool.and_eq_true _ _ ▸ h).1
    rw [h'] at h; unfold startsWith at h; split at h <;> first | (rename_i e; cases e; done) | cases h

/-- **The initial writes of the projection are exactly those of the history** (B1.6; S2 C31), where no public step has one. -/
theorem storageOf_init {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {lbls : List Label} {K : StepEvents (ρ.chronicle H).Ev} (hK : ∀ i e, K.ev i = some e → ¬ Opening ρ H e) (e : (ρ.chronicle H).Ev) :
    (storageOf ρ H lbls (ρ.graph H rf mo) K).init e = true ↔ Opening ρ H e := by
  show (startsWith (H e.1) ((ρ.graph H rf mo).acc? e) && (List.range lbls.length).all fun i => decide (K.ev i ≠ some e)) = true ↔ _
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h₁, -⟩
    unfold startsWith at h₁
    split at h₁
    · rename_i h' _; exact ⟨_, _, h'⟩
    · rename_i h' _; exact ⟨_, _, h'⟩
    · cases h₁
  · intro ho
    refine ⟨?_, List.all_eq_true.2 fun i _ => decide_eq_true fun he => hK i e he ho⟩
    obtain ⟨ws, st, hx⟩ := ho
    obtain ⟨x, hx', hk, he⟩ := Realization.event e
    cases hx.symm.trans hx'
    obtain ⟨w, -, e'⟩ := List.mem_map.1 (show (ρ.events (.initial ws st))[e.2.1] ∈ (ws.filter fun w => decide (ρ.Material w.1)).map fun w => (0, Trait.write w.1 w.2) from List.getElem_mem hk)
    have hm : ((ρ.graph H rf mo).ev e).attrs = ρ.mark (.write w.1 w.2) := by rw [show (.write w.1 w.2 : Trait) = ((ρ.events (.initial ws st))[e.2.1]).2 by rw [← e']]; exact congrArg Event.attrs he
    rw [hx]; unfold Graph.acc?; rw [hm]
    by_cases hu : OneUnit Θ w.1 <;> simp [Realization.mark, hu, startsWith]

end

end Ern.ControlFlow
