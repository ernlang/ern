import Ern.ControlFlow.Accept
import Ern.ControlFlow.Callable
import Ern.ControlFlow.Ferried
import Ern.ControlFlow.Outstanding

/-!
# The termination contract by types, and the transports of a duty (TS-054, TS-056)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-054 and TS-056.

* `ByTypedContents`: the condition of TS-056 on the termination contract, on the pairs of the type of a leaf and its optional content. It is a second condition beside the inherited `ByContents`, and replaces it nowhere;
* `byContents_dichotomy`: under the inherited condition, either no end of a place is refused, or every type that a leaf has may owe;
* `ByContents.typed`: the inherited condition implies the typed one. The converse fails, by an instance of the test modules;
* `moved_duty_typed`, `launch_duty_typed`: the transports `moved_duty` and `launch_duty` with the typed condition in place of the inherited one, their other premises and their conclusions unchanged. The equality of the types comes from `HXfer`, which the contract
  of the request requires (S3 B3.9.1).
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

variable {Θ : Contracts} {X : Type}

/-! ## The typed condition -/

/-- The projection `π_Θ` of TS-056: a leaf of a listed part is read by its type and its optional content. -/
def typedContent (Θ : Contracts) (x : Nat × Option Nat) : Nat × Option Nat := (Θ.ty x.1, x.2)

/-- **The typed condition of TS-056** on the termination contract: a permutation of the pairs of type and content does not change whether a place may end. The boundary is the same, and the endpoints, the places and the lists are arbitrary, repeated indices and invalid
combinations included. -/
def ByTypedContents (Θ : Contracts) : Prop := ∀ (e e' : EndPoint) (q q' : Nat) (ls ls' : List (Nat × Option Nat)) (k : Boundary), (ls.map (typedContent Θ)).Perm (ls'.map (typedContent Θ)) →
  (Θ.EndAdmissible e (.place q ls) k ↔ Θ.EndAdmissible e' (.place q' ls') k)

/-- **The inherited condition implies the typed one** (TS-056): the types are forgotten. -/
theorem ByContents.typed (h : ByContents Θ) : ByTypedContents Θ := fun e e' q q' ls ls' k hp => by
  refine h e e' q q' ls ls' k ?_
  have := hp.map (·.2)
  rw [List.map_map, List.map_map] at this
  exact this

/-! ## What the inherited condition forces (TS-056, first paragraph) -/

/-- **The scope of `ByContents`** (TS-056): with the laws `ends` and `mayOwe` of TS-051, either no end of a place is refused, or the type of every leaf index may owe. A refused list stays refused when each of its indices is replaced by any index `l`, so one of its contents is due at the type
of `l`. Nothing is asked of the list: it may have several elements, and repeat an index. -/
theorem byContents_dichotomy {G : Rules} (hT : ByContents Θ) (ends : ∀ pt q ls k, (∀ x ∈ ls, ∀ v, x.2 = some v → G.owes (Θ.ty x.1) v = false) → Θ.EndAdmissible pt (.place q ls) k)
    (mayOwe : ∀ t v, G.owes t v = true → G.mayOwe t = true) : (∀ pt q ls k, Θ.EndAdmissible pt (.place q ls) k) ∨ ∀ l, G.mayOwe (Θ.ty l) = true := by
  refine Classical.or_iff_not_imp_left.2 fun hn l => ?_
  simp only [Classical.not_forall] at hn
  obtain ⟨pt, q, ls, k, hn⟩ := hn
  have hn' : ¬ Θ.EndAdmissible pt (.place q (ls.map fun x => (l, x.2))) k := fun h => hn ((hT pt pt q q ls _ k (by rw [List.map_map]; exact .refl _)).2 h)
  refine Classical.byContradiction fun hm => hn' (ends _ _ _ _ fun x hx v _ => ?_)
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact Bool.eq_false_iff.2 fun ho => hm (mayOwe _ _ ho)

/-- The same for the rules of a plan that declares them (TS-051): the two laws are fields of `Declares`. -/
theorem Declares.dichotomy {G : Rules} {d : Plan Θ X} (hT : ByContents Θ) (h : G.Declares Θ d) : (∀ pt q ls k, Θ.EndAdmissible pt (.place q ls) k) ∨ ∀ l, G.mayOwe (Θ.ty l) = true :=
  byContents_dichotomy hT h.ends h.mayOwe

/-- So an instance that refuses an end and has a leaf whose type cannot owe does not have the inherited condition. -/
theorem not_byContents {G : Rules} {d : Plan Θ X} (h : G.Declares Θ d) {pt : EndPoint} {q l : Nat} {ls : List (Nat × Option Nat)} {k : Boundary} (hn : ¬ Θ.EndAdmissible pt (.place q ls) k) (hl : G.mayOwe (Θ.ty l) = false) : ¬ ByContents Θ := fun hT =>
  (Declares.dichotomy hT h).elim (fun h => hn (h _ _ _ _)) fun h => by rw [h l] at hl; cases hl

/-! ## The two transports (TS-056, last paragraph) -/

/-- The leaves of a part and those of the corresponding part are in bijection by the correspondence of the two places (S1 §63.2): an O4 or a phase of a C5 pairs them. -/
theorem corr_leaves {S : SC} (hw : WF3 S.flat) {src dst r r' : Nat} (hd : dst < S.P.length) (hsh : SameShape S.P src dst) (hr : partOf S.P r src) (hc : corr S.P src dst r = some r') :
    ∃ φ : Nat → Nat, (∀ l ∈ region S r, l ∈ region S src ∧ corr S.P src dst l = some (φ l)) ∧ ((region S r).map φ).Perm (region S r') := by
  have hr' : partOf S.P r' dst := corr_partOf (s := S.flat) hw hd _ _ _ (Nat.lt_succ_self _) hc
  have hin : ∀ {l}, l ∈ region S r → l ∈ region S src := fun hl => footprint_sub (s := S.flat) hw hr hl
  have hcorr : ∀ l ∈ region S r, ∃ l', corr S.P src dst l = some l' := fun l hl => by
    have := hsh.1 l (List.mem_range.2 (mem_footprint.1 hl).1) (mem_footprint.1 (hin hl)).2.2
    cases hc : corr S.P src dst l with
    | none => rw [hc] at this; exact this.elim
    | some r' => exact ⟨r', rfl⟩
  let φ : Nat → Nat := fun l => (corr S.P src dst l).getD 0
  have hφ : ∀ l ∈ region S r, corr S.P src dst l = some (φ l) := fun l hl => by obtain ⟨l', h⟩ := hcorr l hl; show _ = some ((corr S.P src dst l).getD 0); rw [h]; rfl
  refine ⟨φ, fun l hl => ⟨hin hl, hφ l hl⟩, (List.perm_ext_iff_of_nodup ?_ (region_nodup _ _)).2 fun l' => ?_⟩
  · refine List.pairwise_map.2 ((region_nodup _ _).imp_of_mem fun {l q} hl hq hne e => hne ?_)
    exact SyncInitAux.corr_inj (t := S.flat) hw hd (l + q + 1) l q (by omega) (by omega) (hφ l hl) (e ▸ hφ q hq) (mem_footprint.1 (hin hl)).2.2 (mem_footprint.1 (hin hq)).2.2
  · rw [List.mem_map]
    constructor
    · rintro ⟨l, hl, rfl⟩
      obtain ⟨h₁, h₂⟩ := SyncInitAux.corr_leaf' (t := S.flat) hw hd hsh (hin hl) (hφ l hl)
      exact mem_footprint.2 ⟨(mem_footprint.1 h₁).1, h₂, (corr_parts (s := S.flat) hw hd hr hc _ l _ (Nat.lt_succ_self _) (mem_footprint.1 (hin hl)).2.2 (hφ l hl)).1 (mem_footprint.1 hl).2.2⟩
    · intro hl'
      obtain ⟨l, e⟩ := sourceOf_dst hw hsh hd (footprint_sub (s := S.flat) hw hr' hl')
      obtain ⟨h₁, h₂⟩ := sourceOf_some e
      exact ⟨l, mem_footprint.2 ⟨(mem_footprint.1 h₁).1, (mem_footprint.1 h₁).2.1,
        (corr_parts (s := S.flat) hw hd hr hc _ l l' (Nat.lt_succ_self _) (mem_footprint.1 h₁).2.2 h₂).2 (mem_footprint.1 hl').2.2⟩, by show (corr S.P src dst l).getD 0 = l'; rw [h₂]; rfl⟩

/-- `HXfer` gives equal types to two corresponding leaves (S3 B3.9.1). -/
theorem hxfer_ty {P : List Place} {src dst l l' : Nat} (h : HXfer Θ P src dst) (hl : l ∈ footprint P src) (hc : corr P src dst l = some l') : Θ.ty l = Θ.ty l' := by
  have := h l hl; rw [hc] at this; exact this.2

/-- The typed contents of two parts are the same up to their order, if a bijection of their leaves keeps the types and the contents. -/
theorem typed_perm {ls ls' : List Nat} {V V' : Content} {φ : Nat → Nat} (hp : (ls.map φ).Perm ls') (hty : ∀ l ∈ ls, Θ.ty l = Θ.ty (φ l)) (hV : ∀ l ∈ ls, V' (φ l) = V l) :
    ((ls.map fun l => (l, V l)).map (typedContent Θ)).Perm ((ls'.map fun l => (l, V' l)).map (typedContent Θ)) := by
  rw [List.map_map, List.map_map]
  refine (List.Perm.of_eq ?_).trans (hp.map fun l => (Θ.ty l, V' l))
  rw [List.map_map]
  exact List.map_congr_left fun l hl => by simp only [Function.comp, typedContent, hty l hl, hV l hl]

variable {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

/-- **A duty goes with its value, under the typed condition** (TS-056; S3 B2.3.2, B5.6.4, B6.8.1): after a successful O4 it is due at the part of the destination exactly when it was at the part of the source. The premises are those of `moved_duty`, with `ByTypedContents` in place of
`ByContents`: the kernel invariant before the step, the part of the source, and its actual correspondent. -/
theorem moved_duty_typed {a src a' dst : Nat} (hk : KInvCA st.S) (hT : ByTypedContents Θ) (hs : Succ c (.transfer a src a' dst : Demand Θ) st o w st') {r r' : Nat} (hr : partOf st.S.P r src) (hc : corr st.S.P src dst r = some r') :
    Owing Θ st r ↔ Owing Θ st' r' := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hpre : TransferPreC Θ.ks.toK st.S c src dst := hpre
  have hS : st'.S = transferEffC st.S c src dst := hS
  have hw : WF3 st.S.flat := hk.1.1.2
  have hd : dst < st.S.P.length := hpre.dstUsable.lt
  obtain ⟨-, -, fR, fU, -, -⟩ := transfer_facts hk hpre
  have hlive : st.S.Live c := SC.live_of_hasRight hpre.srcRight
  have hr' : partOf st.S.P r' dst := corr_partOf hw hd _ _ _ (Nat.lt_succ_self _) hc
  have hu : st.S.flat.Usable r := usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) hr (PreservationAux.view_usable_flat hlive hpre.srcUsable)
  have hu' : st'.S.flat.Usable r' := by rw [hS, fU]; exact usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) hr' (PreservationAux.view_usable_flat hlive hpre.dstUsable)
  obtain ⟨φ, hφ, hperm⟩ := corr_leaves hw hd hpre.sameShape hr hc
  have hreg : (region st.S r').Perm (region st'.S r') := (List.perm_ext_iff_of_nodup (region_nodup _ _) (region_nodup _ _)).2 fun l => by rw [hS]; exact (fR r' l).symm
  have hsame := typed_perm (Θ := Θ) (V := st.V) (V' := st'.V) (hperm.trans hreg) (fun l hl => hxfer_ty hs.2.1.2.1 (hφ l hl).1 (hφ l hl).2) fun l hl => by
    rw [hs.2.2.2.1]; show moveContents st.S src dst st.V (φ l) = _
    unfold moveContents; rw [sourceOf_corr hw hd (hφ l hl).1 (hφ l hl).2]
  unfold Owing
  constructor
  · rintro ⟨-, c', k, h⟩; exact ⟨hu', c', k, fun h' => h ((hT _ _ _ _ _ _ k hsame).2 h')⟩
  · rintro ⟨-, c', k, h⟩; exact ⟨hu, c', k, fun h' => h ((hT _ _ _ _ _ _ k hsame).1 h')⟩

/-- **A duty goes with its value into the new frame, under the typed condition** (TS-056; S2 C5; S3 B7.5): after a successful creation it is due at the part of the destination of each transfer exactly when it was at the part of the source; the later transfers keep the correspondence, and
the creation neither discharges nor makes this duty. The premises are those of `launch_duty`, with `ByTypedContents` in place of `ByContents`. -/
theorem launch_duty_typed {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hT : ByTypedContents Θ) (hs : Succ c (.launch ps s vs : Demand Θ) st o w st') (hold : ∀ v ∈ vs, v.2.1 < st.S.P.length)
    (hroot : ∀ v ∈ vs, ∀ v' ∈ vs, v ≠ v' → v.2.2 ≠ v'.2.2) (hnd : vs.Nodup) {v : Nat × Nat × Nat} (hv : v ∈ vs) (hu₀ : st.S.flat.Usable v.2.1) (hu₁ : st'.S.flat.Usable (st.S.P.length + v.2.2)) {r r' : Nat} (hr : partOf st.S.P r v.2.1)
    (hc : corr st'.S.P v.2.1 (st.S.P.length + v.2.2) r = some r') : Owing Θ st r ↔ Owing Θ st' r' := by
  have hS : st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
  obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
  have hl : st'.S.P.length = (spawnCreate st.S c (s.at st.S.P.length)).P.length := by rw [hS]; exact hp₁
  have hpp : parentOf st'.S.P = parentOf (spawnCreate st.S c (s.at st.S.P.length)).P := by rw [hS]; exact hp₂
  have hw : WF3 st'.S.flat := hk'.1.1.2
  have he := succ_extends hs
  have hd : st.S.P.length + v.2.2 < st'.S.P.length := hu₁.lt
  have hreg : region st'.S r = region st.S r := he.region_eq hr.1
  have hr₀ : partOf st'.S.P r v.2.1 := (he.partOf hr.1).2 hr
  have hr' : partOf st'.S.P r' (st.S.P.length + v.2.2) := corr_partOf (s := st'.S.flat) hw hd _ _ _ (Nat.lt_succ_self _) hc
  have hu : st.S.flat.Usable r := usable_of_partOf hk.1.1.2 _ _ _ (Nat.lt_succ_self _) hr hu₀
  have hu' : st'.S.flat.Usable r' := usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) hr' hu₁
  obtain ⟨φ, hφ, hperm⟩ := corr_leaves hw hd (launch_shape hs hv) hr₀ hc
  have hF := (launch_ferries hk hs hold hroot hnd).2 v hv
  have hx : HXfer Θ (spawnCreate st.S c (s.at st.S.P.length)).P v.2.1 (st.S.P.length + v.2.2) := hs.2.1.2.1 (v.2.1, st.S.P.length + v.2.2) (List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) hv)
  have hfp : ∀ {x q}, x ∈ footprint st'.S.P q → x ∈ footprint (spawnCreate st.S c (s.at st.S.P.length)).P q := fun {x q} hm => by
    obtain ⟨h₁, h₂, h₃⟩ := mem_footprint.1 hm
    refine mem_footprint.2 ⟨hl ▸ h₁, ?_, ?_⟩
    · unfold isLeaf at h₂ ⊢; rw [← hl, ← hpp]; exact h₂
    · unfold partOf at h₃ ⊢; rw [← hl, ← hpp]; exact h₃
  have hsame := typed_perm (Θ := Θ) (V := st.V) (V' := st'.V) hperm
    (fun l hm => hxfer_ty hx (hfp (hφ l hm).1) (by rw [← corr_congr hl hpp]; exact (hφ l hm).2)) fun l hm => by
      have hl₀ : l ∈ region st.S r := by rw [← hreg]; exact hm
      exact ((hF l (φ l) (SyncInitAux.partOf_trans (t := st.S.flat) hk.1.1.2 (mem_footprint.1 hl₀).2.2 hr) (hφ l hm).2).leaf (mem_footprint.1 hl₀).2.1).2.1
  rw [hreg] at hsame
  unfold Owing
  constructor
  · rintro ⟨-, c', k, h⟩; exact ⟨hu', c', k, fun h' => h ((hT _ _ _ _ _ _ k hsame).2 h')⟩
  · rintro ⟨-, c', k, h⟩; exact ⟨hu, c', k, fun h' => h ((hT _ _ _ _ _ _ k hsame).1 h')⟩

end Ern.TypeSystem
