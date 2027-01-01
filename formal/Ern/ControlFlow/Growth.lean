import Ern.ControlFlow.Trees

/-!
# What each request creates (B1.5; S1 §60, §61, §71, §72; S2 C4, C5, C16)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5: the identities that an operation creates are the next ones, and their number is a function of the request alone. So the same request creates, in two states, blocks of the same size.

* `Demand.laid`, `Demand.mints`, `Demand.frames`: the shape of the storage, the authorities and the frames that a request creates;
* `succ_grows`: what a success adds to the state; `Demand.laid_over` and the like: they are the same for a renamed request.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- The shape of the storage that a request creates (S1 §71, §72; S2 C4). The O6 of the entry, whose shape is that of the declarations, is apart. -/
def Demand.laid : Demand Θ → UnitShape
  | .alloc _ _ s | .enter _ s | .launch _ s _ => s
  | _ => []

/-- The number of the authorities that a request creates (S1 §60, §61, §71, §72; S2 C16). -/
def Demand.mints : Demand Θ → Nat
  | .derive _ _ _ | .bootDerive _ _ _ | .mutex (.acquire _ _) => 1
  | .split _ _ rs => rs.length
  | .alloc _ _ s | .enter _ s | .launch _ s _ => (rootIdx (s.at 0).toShape).length
  | _ => 0

/-- The number of the frames that a request creates (S1 §72; S2 C4). -/
def Demand.frames : Demand Θ → Nat
  | .enter _ _ | .launch _ _ _ => 1
  | _ => 0

/-- The request is not the O6 of the entry. -/
def Demand.Unbooted : Demand Θ → Prop
  | .bootEnter _ _ => False
  | _ => True

theorem Demand.laid_over (φ : Relabel) (d : Demand Θ) : (d.over φ).laid = d.laid := by cases d <;> rfl
theorem Demand.frames_over (φ : Relabel) (d : Demand Θ) : (d.over φ).frames = d.frames := by cases d <;> rfl
theorem Demand.mints_over (φ : Relabel) (d : Demand Θ) : (d.over φ).mints = d.mints := by
  cases d with
  | split a p rs => exact List.length_map _
  | mutex o => cases o <;> rfl
  | _ => rfl
theorem Demand.unbooted_over (φ : Relabel) {d : Demand Θ} : (d.over φ).Unbooted ↔ d.Unbooted := by cases d <;> exact Iff.rfl

theorem shape_at_length (s : UnitShape) (n : Nat) : (s.at n).toShape.length = s.length := by simp [UnitShape.at, LocalShape.toShape]

/-- The roots of a shape do not depend on its base. -/
theorem roots_at (s : UnitShape) (n : Nat) : rootIdx (s.at n).toShape = rootIdx (s.at 0).toShape := by
  unfold rootIdx
  rw [shape_at_length, shape_at_length]
  refine List.filter_congr fun i _ => ?_
  simp only [UnitShape.at, LocalShape.toShape, List.getElem?_map]
  cases s[i]? with
  | none => rfl
  | some e => obtain ⟨a, b⟩ := e; cases a <;> rfl

theorem shapeP_length {P : List Place} {hd : Holder} {ls : List (Option Nat × Option Nat × Nat)} : (shapeP P hd ls).length = P.length + ls.length := by simp [shapeP]

theorem shapeP_parent {P : List Place} {hd : Holder} {s : UnitShape} {j : Nat} (hj : j < s.length) : parentOf (shapeP P hd (s.at P.length).toShape) (P.length + j) = (s.up j).map (P.length + ·) := by
  unfold parentOf shapeP UnitShape.up
  rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range (by rw [shape_at_length]; exact hj)]
  simp only [Option.map_some, Option.bind_some, UnitShape.at, LocalShape.toShape, List.getElem?_map]
  cases s[j]? <;> rfl

/-- **What a success adds to the state** (B1.5; S1 §60, §61, §71, §72; S2 C4, C5, C16): the numbers are those of the request, and the new storage has its shape, after all the places. -/
theorem succ_grows {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') (hd : d.Unbooted) :
    st'.S.A.length = st.S.A.length + d.mints ∧ st'.S.P.length = st.S.P.length + d.laid.length ∧ st'.S.nF = st.S.nF + d.frames ∧ ∀ j < d.laid.length, parentOf st'.S.P (st.S.P.length + j) = (d.laid.up j).map (st.S.P.length + ·) := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  rw [hS]
  cases d with
  | cas => cases o <;> first | exact ⟨rfl, rfl, rfl, nofun⟩ | (rename_i b; cases b <;> exact ⟨rfl, rfl, rfl, nofun⟩)
  | release a =>
    show (releaseEff _ _).A.length = _ ∧ (releaseEff _ _).P.length = _ ∧ (releaseEff _ _).nF = _ ∧ _
    unfold releaseEff; split
    · exact ⟨by simp [SC.view, SC.flat, Demand.mints], rfl, rfl, nofun⟩
    · exact ⟨rfl, rfl, rfl, nofun⟩
  | install =>
    show (storeEff _ _ _).A.length = _ ∧ (storeEff _ _ _).P.length = _ ∧ (storeEff _ _ _).nF = _ ∧ _
    unfold storeEff; split
    · exact ⟨by simp [SC.view, SC.flat, Demand.mints], rfl, rfl, nofun⟩
    · exact ⟨rfl, rfl, rfl, nofun⟩
  | transfer a src a' dst => exact ⟨by show ((st.S.view c).A.map _).length = _; rw [List.length_map]; rfl, by show ((st.S.view c).P.map _).length = _; rw [List.length_map]; rfl, rfl, nofun⟩
  | endV p => exact ⟨by show (((st.S.view c).A.map _).map _).length = _; rw [List.length_map, List.length_map]; rfl, rfl, rfl, nofun⟩
  | free p a => exact ⟨by show (((st.S.view c).A.map _).map _).length = _; rw [List.length_map, List.length_map]; rfl, rfl, rfl, nofun⟩
  | derive | bootDerive => exact ⟨by show (st.S.A ++ [_]).length = _; simp [Demand.mints], rfl, rfl, nofun⟩
  | split a p rs => exact ⟨by show (st.S.A ++ (splitRegions st.S rs).map _).length = _; simp [splitRegions, Demand.mints], rfl, rfl, nofun⟩
  | exit | bootExit | finish => exact ⟨by show (mapI _ 0 st.S.A).length = _; rw [length_mapI]; rfl, rfl, rfl, nofun⟩
  | alloc pr ow s =>
    refine ⟨by show (st.S.A ++ (rootIdx (s.at st.S.P.length).toShape).map _).length = _; rw [List.length_append, List.length_map, roots_at]; rfl, by show (shapeP st.S.P _ _).length = _; rw [shapeP_length, shape_at_length]; rfl, rfl, fun j hj => shapeP_parent hj⟩
  | bootEnter ps ls => exact hd.elim
  | enter ps s =>
    refine ⟨by show (mapI _ 0 st.S.A ++ (rootIdx (s.at st.S.P.length).toShape).map _).length = _; rw [List.length_append, List.length_map, length_mapI, roots_at]; rfl, by show (shapeP st.S.P _ _).length = _; rw [shapeP_length, shape_at_length]; rfl, rfl, fun j hj => shapeP_parent hj⟩
  | launch ps s vs =>
    obtain ⟨h₁, h₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
    refine ⟨by show (launchEff _ _ _ _ _).A.length = _; rw [launch_auths, roots_at]; rfl, by show (launchEff _ _ _ _ _).P.length = _; rw [launch_places]; simp [UnitShape.at, Demand.laid], ?_, fun j hj => by
      show parentOf (launchEff _ _ _ _ _).P _ = _; rw [h₂]; exact shapeP_parent hj⟩
    have sent : ∀ (vs : List (Nat × Nat)) (T : SC), (transfersEff c T vs).nF = T.nF := fun vs => by
      induction vs with
      | nil => exact fun _ => rfl
      | cons v vs ih => exact fun T => ih _
    show (launchEff st.S c ps _ _).nF = _
    cases boards st.S vs with
    | nil => rfl
    | cons v vs => exact sent (v :: vs) _
  | mutex op =>
    cases op with
    | create m => exact ⟨rfl, rfl, rfl, nofun⟩
    | recover m => exact ⟨rfl, rfl, rfl, nofun⟩
    | unlock m g =>
      show (releaseEff _ _).A.length = _ ∧ (releaseEff _ _).P.length = _ ∧ (releaseEff _ _).nF = _ ∧ _
      unfold releaseEff; split
      · exact ⟨by simp [SC.view, SC.flat, Demand.mints], rfl, rfl, nofun⟩
      · exact ⟨rfl, rfl, rfl, nofun⟩
    | acquire m s =>
      cases hl : lockAt Θ.L st.S st.L.reg m.2 with
      | none => simp only [KPre, hl] at hpre; exact hpre.elim
      | some i =>
        obtain ⟨e, -, hg⟩ := lockAt_some hl
        simp only [effS, hg]
        exact ⟨by show (st.S.A ++ [_]).length = _; simp [Demand.mints], rfl, rfl, nofun⟩
  | _ => exact ⟨rfl, rfl, rfl, nofun⟩

end Ern.ControlFlow
