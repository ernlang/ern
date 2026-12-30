import Ern.ControlFlow.Realized

/-!
# The validity intervals of the storage in a history (B7.28–29; S2 C50, C51)

`specs/ERN_Control_Flow_Specification_v0.md`, B7.26–29, last row of the table, and `specs/ERN_Concurrency_Model_Specification_v0.md`, C27, C50, C51.

* `trait_usable`: an operation accesses leaves that are usable in the state where it starts, but for the constructions of a creation, in the frame that it has just made;
* `within_life`: in the order of the history, each access comes after the birth of its leaf and before its end, the constructions being after the births of the same step, and the ends that a C7 causes before its `complete`;
* `lifetime_ordered`: the condition `LifetimeOrdered` of C51 then reduces to the pairs of distinct contexts, which a protocol has to order: the identity of the storage, or its freshness, gives no edge.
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
theorem trait_usable (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hl : LibInv Θ.L st.kern) (hs : Succ c d st o w st') {m : Trait} (hm : m ∈ (ρ.beat c st st' d o).all) {l : Nat} (hml : m.leaf = some l) :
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
  have ends : ∀ {ls : List Trait}, (∀ x ∈ ls, x.leaf = none) → m ∈ ls ++ [.marker] → False := fun h hm => by
    rcases List.mem_append.1 hm with hm | hm
    · rw [h m hm] at hml; cases hml
    · cases List.mem_singleton.1 hm; cases hml
  cases d with
  | readV a p | follow a p s =>
    left
    cases o with
    | content vs => exact of_ (fun x hx l hxl => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; cases hxl; exact eff ((hpre : Read3Pre _ _ _).effectivePresent _ hy)) hm
    | _ => exact (ends (ls := []) nofun hm).elim
  | write a p vs =>
    refine .inl (of_ (fun x hx l hxl => ?_) hm)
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
    | _ => exact (ends (ls := []) nofun hm).elim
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
    | _ => exact (ends (ls := []) nofun hm).elim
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
    | _ => exact (ends (ls := []) nofun hm).elim
  | transfer a src a' dst =>
    have hp : TransferPreC Θ.ks.toK st.S c src dst := hpre
    have hlive := SC.live_of_hasRight hp.srcRight
    have h₁ := PreservationAux.view_usable_flat hlive hp.srcUsable
    have h₂ := PreservationAux.view_usable_flat hlive hp.dstUsable
    refine .inl (of_ (fun x hx l hxl => ?_) hm)
    rcases copies_leaf hx hxl with h | ⟨l₀, h, hc⟩
    · exact part h₁ h
    · exact part h₂ (SyncInitAux.corr_leaf' (t := st.S.flat) hw h₂.lt hp.sameShape h hc).1
  | install x a p =>
    have hp : StorePreC st.S c x p := hpre
    cases List.mem_singleton.1 (show m ∈ [Trait.write p (Θ.repr x)] from hm); cases hml
    exact .inl (PreservationAux.view_usable_flat (SC.live_of_hasRight hp.right) hp.usable)
  | endV | free | exit | bootExit => exact (ends (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl) hm).elim
  | alloc | enter | bootEnter => exact (ends (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl) hm).elim
  | finish =>
    have hm : m ∈ shuts st st' ++ [.marker, .role (.complete c)] := hm
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; cases hml
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> cases hml
  | join e => cases List.mem_singleton.1 (show m ∈ [Trait.role (.join e)] from hm); cases hml
  | mutex op =>
    left
    -- the controller of an entry is a usable leaf
    have ctl : ∀ {m' u}, OptP (lockAt Θ.L st.S st.L.reg m') (fun i => ∃ e, st.L.reg[i]? = some e ∧ e.Live st.S) False → controllerAt Θ.L st.S m' = some u → st.S.flat.Usable u := fun {m' u} h hu => by
      cases hi : lockAt Θ.L st.S st.L.reg m' with
      | none => rw [hi] at h; exact h.elim
      | some i =>
        rw [hi] at h
        obtain ⟨e, he, hv⟩ := h
        obtain ⟨e', he', hg⟩ := lockAt_some hi
        cases he.symm.trans he'
        have := hl.1.1.control e (List.mem_of_getElem? he) hv
        rw [show ControlOf Θ.L st.kern.1 e = some u from (controller_of hg).trans hu] at this
        exact this.1
    cases op with
    | create => exact (ends (ls := []) nofun hm).elim
    | acquire m' s' =>
      have h₀ : OptP (lockAt Θ.L st.S st.L.reg m'.2) (fun i => AcquireLegal Θ.L st.S st.L.reg c i) False := hpre
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        have : m = .update u ρ.orders.acq ρ.free ρ.busy ∨ m = .marker := by simpa [Beat.all] using hm
        rcases this with rfl | rfl
        · cases hml
          refine ctl (m' := m'.2) ?_ hu
          revert h₀; cases lockAt Θ.L st.S st.L.reg m'.2 with
          | none => exact id
          | some i => exact fun ⟨e, he, hv, _⟩ => ⟨e, he, hv⟩
        · cases hml
      · cases List.mem_singleton.1 hm; cases hml
    | unlock m' g =>
      have h₀ : OptP (lockAt Θ.L st.S st.L.reg m'.2) (fun i => UnlockPre Θ.L st.S st.L.reg c i ∧ (st.L.reg[i]?).bind (·.grant) = some g.1) False := hpre
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        have : m = .marker ∨ m = .store u ρ.orders.rel ρ.free := by simpa [Beat.all] using hm
        rcases this with rfl | rfl
        · cases hml
        · cases hml
          refine ctl (m' := m'.2) ?_ hu
          revert h₀; cases lockAt Θ.L st.S st.L.reg m'.2 with
          | none => exact id
          | some i => exact fun ⟨⟨e, _, he, hv, _⟩, _⟩ => ⟨e, he, hv⟩
      · cases List.mem_singleton.1 hm; cases hml
    | recover m' =>
      have h₀ : OptP (lockAt Θ.L st.S st.L.reg m'.2) (fun i => ResetLockPre Θ.L st.S st.L.reg c i) False := hpre
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        cases List.mem_singleton.1 hm; cases hml
        refine ctl (m' := m'.2) ?_ hu
        revert h₀; cases lockAt Θ.L st.S st.L.reg m'.2 with
        | none => exact id
        | some i =>
          -- the exercise of the `guarded` authority makes the entry live
          rintro ⟨e, he, hx, _⟩
          refine ⟨e, he, ?_⟩
          cases hx with
          | base h₁ h₂ => exact ⟨_, h₁, h₂⟩
          | held h₁ h₂ => exact ⟨_, h₁, h₂⟩
      · cases List.mem_singleton.1 hm; cases hml
  | launch ps s vs =>
    have hm : m ∈ (opens st st' ++ vs.flatMap fun v => copies st'.S.P st.V v.2.1 (st.S.P.length + v.2.2)) ++ [.role (.spawn st.S.C.length)] := hm
    rcases List.mem_append.1 hm with h | h
    · rcases List.mem_append.1 h with h | h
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
  | _ => exact (ends (ls := []) nofun hm).elim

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
  have opened : (ρ.beat c st st' d o).all = opens st st' ++ [.marker] → (m = .begins l → l ∈ born st st') ∧ (m = .ends l → l ∈ dying st st' ∧ ∀ t ∈ (ρ.beat c st st' d o).all, t.leaf = none) := fun h => by
    rw [h] at hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm; exact ⟨fun e => by cases e; exact hy, nofun⟩
    · cases List.mem_singleton.1 hm; exact ⟨nofun, nofun⟩
  have shut : ∀ {tl : List Trait}, (∀ x ∈ tl, x = .marker ∨ ∃ r, x = .role r) → (ρ.beat c st st' d o).all = shuts st st' ++ tl → (m = .begins l → l ∈ born st st') ∧ (m = .ends l → l ∈ dying st st' ∧ ∀ t ∈ (ρ.beat c st st' d o).all, t.leaf = none) := fun htl h => by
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
  | endV | free | exit | bootExit => exact shut (tl := [.marker]) (fun x hx => .inl (List.mem_singleton.1 hx)) rfl
  | finish => exact shut (tl := [.marker, .role (.complete c)]) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; exact hx.imp id fun h => ⟨_, h⟩) rfl
  | launch ps sh vs =>
    have hm : m ∈ (opens st st' ++ vs.flatMap fun v => copies st'.S.P st.V v.2.1 (st.S.P.length + v.2.2)) ++ [.role (.spawn st.S.C.length)] := hm
    rcases List.mem_append.1 hm with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact ⟨fun e => by cases e; exact hy, nofun⟩
      · obtain ⟨v, -, h⟩ := List.mem_flatMap.1 h
        have := copies_access h
        exact ⟨fun e => absurd e (this l).1, fun e => absurd e (this l).2⟩
    · cases List.mem_singleton.1 h; exact ⟨nofun, nofun⟩
  | write a p vs => exact plain (of_ fun x hx l => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact ⟨nofun, nofun⟩)
  | readV a p | follow a p =>
    cases o with
    | content vs => exact plain (of_ fun x hx l => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact ⟨nofun, nofun⟩)
    | _ => exact plain fun x hx l => by cases List.mem_singleton.1 hx; exact ⟨nofun, nofun⟩
  | store a p ord vs =>
    refine plain (of_ fun x hx l => ?_)
    rcases List.mem_append.1 hx with hx | hx <;> · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; unfold stores; split <;> exact ⟨nofun, nofun⟩
  | transfer a src a' dst => exact plain (of_ fun x hx l => copies_access hx l)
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
    | create => cases List.mem_singleton.1 hx; exact ⟨nofun, nofun⟩
    | acquire | unlock | recover =>
      unfold Realization.beat at hx; dsimp only at hx
      split at hx <;> simp [Beat.all] at hx <;> first | (subst hx; exact ⟨nofun, nofun⟩) | (rcases hx with rfl | rfl <;> exact ⟨nofun, nofun⟩)
  | _ => exact plain fun x hx l => by cases List.mem_singleton.1 hx; exact ⟨nofun, nofun⟩

/-- An event is one of an attempt, one of a successful operation, or the first one of a created context. -/
theorem trait_cases (h : Unfolding H s) {a : (ρ.chronicle H).Ev} {t : Trait} (ha : traitAt ρ H a = some t) :
    (∃ c d v, H a.1 = some (.tried c d v (s a.1)) ∧ t ∈ ρ.tests (s a.1) d v) ∨ ∃ c d o w, H a.1 = some (.done c d o (s a.1) (s (a.1 + 1))) ∧ Succ c d (s a.1) o w (s (a.1 + 1)) ∧ ((ρ.beat c (s a.1) (s (a.1 + 1)) d o).all[a.2.1]? = some t ∨ ∃ n, t = .role (.start n)) := by
  obtain ⟨x, hx, hk, -⟩ := Realization.event a
  rw [traitAt_some hx hk] at ha
  cases x with
  | tried c d v st =>
    obtain ⟨rfl, -⟩ := h.tried _ _ _ _ _ hx
    refine .inl ⟨c, d, v, hx, ?_⟩
    obtain ⟨m, hm, e⟩ := List.mem_map.1 (show _ ∈ (ρ.tests (s a.1) d v).map (c, ·) from List.getElem_mem hk)
    rw [← e] at ha; cases ha; exact hm
  | done c d o st st' =>
    obtain ⟨e₁, e₂, -, w, hs⟩ := h.done _ _ _ _ _ _ hx
    subst e₁; subst e₂
    refine .inr ⟨c, d, o, w, hx, hs, ?_⟩
    have hk' : a.2.1 < ((ρ.beat c (s a.1) (s (a.1 + 1)) d o).all.map (c, ·) ++ (d.fresh (s a.1).S).toList.map fun n => (n, Trait.role (.start n))).length := hk
    have ha : some (((ρ.beat c (s a.1) (s (a.1 + 1)) d o).all.map (c, ·) ++ (d.fresh (s a.1).S).toList.map fun n => (n, Trait.role (.start n)))[a.2.1]'hk').2 = some t := ha
    rcases Nat.lt_or_ge a.2.1 ((ρ.beat c (s a.1) (s (a.1 + 1)) d o).all).length with hlt | hge
    · rw [List.getElem_append_left (by rw [List.length_map]; exact hlt), List.getElem_map] at ha
      exact .inl (by rw [List.getElem?_eq_getElem hlt]; exact ha)
    · rw [List.getElem_append_right (by rw [List.length_map]; exact hge)] at ha
      have hm := List.getElem_mem (l := (d.fresh (s a.1).S).toList.map fun n => (n, Trait.role (.start n))) (n := a.2.1 - ((ρ.beat c (s a.1) (s (a.1 + 1)) d o).all.map (c, ·)).length) (by rw [List.length_append] at hk'; rw [List.length_map] at hk' ⊢; omega)
      obtain ⟨n, -, e⟩ := List.mem_map.1 hm
      rw [← e] at ha; cases ha
      exact .inr ⟨n, rfl⟩

/-- **Each access lies within the life of its storage** (B7.28; S2 C51), in the order of the history: after the birth of its leaf, the constructions of a step included, and before its end. The attempts are asked to read storage that is valid. This is an order of the history; `lifetime_ordered` says what the graph still has to order. -/
theorem within_life (h : Unfolding H s) (h₀ : LibInv Θ.L (s 0).kern) (htests : ∀ i c d v st, H i = some (.tried c d v st) → ∀ t ∈ ρ.tests st d v, ∀ l, t.leaf = some l → st.S.flat.Usable l) {a : (ρ.chronicle H).Ev} {t : Trait} {l : Nat} (ha : traitAt ρ H a = some t) (hl : t.leaf = some l) :
    (∀ b, traitAt ρ H b = some (.begins l) → (ρ.chronicle H).Before b a) ∧ ∀ e, traitAt ρ H e = some (.ends l) → (ρ.chronicle H).Before a e := by
  have hlib := h.library h₀
  have hlt : ∀ {i l}, (s i).S.flat.Usable l → l < (s i).S.P.length := fun hu => hu.lt
  -- where an access is, and in which state its leaf is
  have hacc : ((s a.1).S.flat.Usable l ∨ (s a.1).S.P.length ≤ l ∧ l < (s (a.1 + 1)).S.P.length ∧ ∃ c ps sh vs o, H a.1 = some (.done c (.launch ps sh vs) o (s a.1) (s (a.1 + 1)))) ∧
      ∀ c d o, H a.1 = some (.done c d o (s a.1) (s (a.1 + 1))) → (ρ.beat c (s a.1) (s (a.1 + 1)) d o).all[a.2.1]? = some t := by
    rcases trait_cases h ha with ⟨c, d, v, hx, ht⟩ | ⟨c, d, o, w, hx, hs, ht⟩
    · exact ⟨.inl (htests _ _ _ _ _ hx t ht l hl), fun c' d' o' h' => by rw [hx] at h'; cases h'⟩
    · rcases ht with ht | ⟨n, rfl⟩
      · refine ⟨?_, fun c' d' o' h' => by rw [hx] at h'; cases h'; exact ht⟩
        rcases trait_usable (h.kernels _) (h.kernels _) (hlib _) hs (List.mem_of_getElem? ht) hl with hu | ⟨h₁, h₂, -, ps, sh, vs, rfl⟩
        · exact .inl hu
        · exact .inr ⟨h₁, h₂, c, ps, sh, vs, o, hx⟩
      · cases hl
  refine ⟨fun b hb => ?_, fun e he => ?_⟩
  · rcases trait_cases h hb with ⟨c, d, v, -, ht⟩ | ⟨c, d, o, w, hx, hs, ht⟩
    · obtain ⟨u, o, e, -⟩ := ρ.loads _ _ _ _ ht; cases e
    · rcases ht with ht | ⟨n, e⟩
      · have hb' := (trait_validity (List.mem_of_getElem? ht) (l := l)).1 rfl
        obtain ⟨g₁, g₂⟩ := List.mem_filter.1 hb'
        have g₁ := List.mem_range.1 g₁
        have g₂ : (s b.1).S.P.length ≤ l := (of_decide_eq_true g₂).1
        rcases hacc.1 with hu | ⟨h₁, h₂, c', ps, sh, vs, o', hx'⟩
        · refine .inl (Nat.lt_of_not_le fun hle => ?_)
          have := h.places hle
          have := hlt hu
          omega
        · rcases Nat.lt_trichotomy b.1 a.1 with hlt' | heq | hgt
          · exact .inl hlt'
          · refine .inr ⟨heq, ?_⟩
            -- the births of a creation come before its constructions
            have ht' := hacc.2 _ _ _ hx'
            obtain ⟨kb, hkb⟩ : ∃ kb, kb = b.2.1 := ⟨_, rfl⟩
            rw [← hkb] at ht ⊢
            rw [heq] at hx ht
            cases hx.symm.trans hx'
            have hR : (ρ.beat c (s a.1) (s (a.1 + 1)) (.launch ps sh vs) o).all = opens (s a.1) (s (a.1 + 1)) ++ ((vs.flatMap fun v => copies (s (a.1 + 1)).S.P (s a.1).V v.2.1 ((s a.1).S.P.length + v.2.2)) ++ [.role (.spawn (s a.1).S.C.length)]) := List.append_assoc _ _ _
            rw [hR] at ht ht'
            have hbl : kb < (opens (s a.1) (s (a.1 + 1))).length := Nat.lt_of_not_le fun hge => by
              rw [List.getElem?_append_right hge] at ht
              rcases List.mem_append.1 (List.mem_of_getElem? ht) with hm | hm
              · obtain ⟨v, -, hm⟩ := List.mem_flatMap.1 hm; exact (copies_access hm l).1 rfl
              · cases List.mem_singleton.1 hm
            have hal : (opens (s a.1) (s (a.1 + 1))).length ≤ a.2.1 := Nat.le_of_not_lt fun hlt => by
              rw [List.getElem?_append_left hlt] at ht'
              obtain ⟨y, -, e⟩ := List.mem_map.1 (List.mem_of_getElem? ht')
              rw [← e] at hl; cases hl
            exact Nat.lt_of_lt_of_le hbl hal
          · have := h.places (show a.1 + 1 ≤ b.1 from hgt)
            omega
      · cases e
  · rcases trait_cases h he with ⟨c, d, v, -, ht⟩ | ⟨c, d, o, w, hx, hs, ht⟩
    · obtain ⟨u, o, e, -⟩ := ρ.loads _ _ _ _ ht; cases e
    · rcases ht with ht | ⟨n, e⟩
      · obtain ⟨hd, hnone⟩ := (trait_validity (List.mem_of_getElem? ht) (l := l)).2 rfl
        obtain ⟨g₁, g₂⟩ := List.mem_filter.1 hd
        have g₁ := List.mem_range.1 g₁
        obtain ⟨-, g₂, g₃⟩ := of_decide_eq_true g₂
        refine .inl (Nat.lt_of_not_le fun hle => ?_)
        rcases Nat.lt_or_eq_of_le hle with hlt' | heq
        · rcases hacc.1 with hu | ⟨h₁, -⟩
          · exact g₃ (h.gone hlt' (Nat.lt_of_lt_of_le g₁ (h.places (Nat.le_succ _))) hu)
          · have := h.places hle; omega
        · rw [heq] at hx
          have hmem : t ∈ (ρ.beat c (s e.1) (s (e.1 + 1)) d o).all := by
            have hh := hacc.2 _ _ _ hx
            obtain ⟨ka, hka⟩ : ∃ ka, ka = a.2.1 := ⟨_, rfl⟩
            rw [← hka] at hh
            rw [← heq] at hh; exact List.mem_of_getElem? hh
          have := hnone t hmem
          rw [hl] at this; cases this
      · cases e

/-! ## The condition of C51 (S2 C51, `LifetimeOrdered`) -/

/-- The storage identity of each event, as the data of C51 ask it: that of the leaf of an access. There is no initial write here: the contents before the first operation are those of the constructions. -/
def storageOf (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (lbls : List Label) (G : Graph (ρ.chronicle H).Ev Nat Nat Nat Nat) (K : StepEvents (ρ.chronicle H).Ev) : AccessData G lbls K where
  sid e := ((traitAt ρ H e).bind Trait.leaf).getD 0
  init _ := false
  init_writes := nofun
  init_unstepped := nofun
  init_origin := nofun

/-- **The condition of C51 on the lives of the storage, reduced to what a protocol has to give** (B7.28; S2 C51): within one context, the order of its events gives it; between two contexts, an edge has to be shown, for the birth as for the end. The history gives which one comes first, and no edge: neither a fresh identity nor the same address orders anything. -/
theorem lifetime_ordered (h : Unfolding H s) (h₀ : LibInv Θ.L (s 0).kern) (htests : ∀ i c d v st, H i = some (.tried c d v st) → ∀ t ∈ ρ.tests st d v, ∀ l, t.leaf = some l → st.S.flat.Usable l) {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {lbls : List Label} {K : StepEvents (ρ.chronicle H).Ev}
    (hcross : ∀ a v l t, traitAt ρ H a = some t → t.leaf = some l → (ρ.graph H rf mo).ctx a ≠ (ρ.graph H rf mo).ctx v → (traitAt ρ H v = some (.begins l) → (ρ.chronicle H).Before v a → (ρ.graph H rf mo).HB v a) ∧ (traitAt ρ H v = some (.ends l) → (ρ.chronicle H).Before a v → (ρ.graph H rf mo).HB a v)) :
    LifetimeOrdered (ρ.graph H rf mo) (storageOf ρ H lbls (ρ.graph H rf mo) K) := by
  have mark : ∀ e : (ρ.chronicle H).Ev, ∃ t, traitAt ρ H e = some t ∧ ((ρ.graph H rf mo).ev e).attrs = ρ.mark t := fun e => by
    obtain ⟨x, hx, hk, he⟩ := Realization.event e
    exact ⟨_, traitAt_some hx hk, congrArg Event.attrs he⟩
  have access : ∀ a : (ρ.chronicle H).Ev, (ρ.graph H rf mo).IsAcc a → ∃ t l, traitAt ρ H a = some t ∧ t.leaf = some l ∧ (storageOf ρ H lbls (ρ.graph H rf mo) K).sid a = l := fun a ha => by
    obtain ⟨t, ht, hm⟩ := mark a
    unfold Graph.IsAcc Graph.acc? at ha
    rw [hm] at ha
    have : ∃ l, t.leaf = some l := by cases t <;> first | exact ⟨_, rfl⟩ | exact absurd rfl ha
    obtain ⟨l, hl⟩ := this
    exact ⟨t, l, ht, hl, by show ((traitAt ρ H a).bind Trait.leaf).getD 0 = l; rw [ht]; show (t.leaf).getD 0 = l; rw [hl]; rfl⟩
  have bound : ∀ (v : (ρ.chronicle H).Ev) b x, ((ρ.graph H rf mo).ev v).attrs = .validity ⟨b, x⟩ → traitAt ρ H v = some (if b then .begins x else .ends x) := fun v b x hv => by
    obtain ⟨t, ht, hm⟩ := mark v
    rw [hm] at hv
    rw [ht]
    cases t with
    | begins l => cases hv; rfl
    | ends l => cases hv; rfl
    | read l v | write l v => by_cases h : AtomicLeaf Θ.ks l <;> simp [Realization.mark, h] at hv
    | _ => cases hv
  have within : ∀ {a b : (ρ.chronicle H).Ev}, (ρ.graph H rf mo).ctx a = (ρ.graph H rf mo).ctx b → (ρ.chronicle H).Before a b → (ρ.graph H rf mo).HB a b := fun hc hb => .single (.inl ⟨hc, hb⟩)
  refine ⟨fun a v ha hv => ?_, fun a v ha hv => ?_, nofun⟩
  · obtain ⟨t, l, ht, hl, hsid⟩ := access a ha
    have hb := bound v true _ hv
    rw [hsid] at hb
    have hbf := (within_life h h₀ htests ht hl).1 v hb
    by_cases hc : (ρ.graph H rf mo).ctx a = (ρ.graph H rf mo).ctx v
    · exact within hc.symm hbf
    · exact (hcross a v l t ht hl hc).1 hb hbf
  · obtain ⟨t, l, ht, hl, hsid⟩ := access a ha
    have hb := bound v false _ hv
    rw [hsid] at hb
    have hbf := (within_life h h₀ htests ht hl).2 v hb
    by_cases hc : (ρ.graph H rf mo).ctx a = (ρ.graph H rf mo).ctx v
    · exact within hc hbf
    · exact (hcross a v l t ht hl hc).2 hb hbf

end

end Ern.ControlFlow
