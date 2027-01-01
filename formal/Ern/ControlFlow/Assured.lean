import Ern.ControlFlow.Ensured
import Ern.ControlFlow.Losses
import Ern.ControlFlow.Founding
import Ern.ControlFlow.Lending

/-!
# The conditions of S2 C51 that relate two entries (B7.26–30; B8.4, point 4; S2 C33, C43–C49, C51.2(c, d, f))

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.26–30 and B8.4, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C43–C49 and C51.2. Each order comes from the meeting of the two steps in one configuration, then from the links of the history, then from `hb` at their exact ends.

* `Enacted.clashes`: two accesses in conflict, one of which is not atomic, are ordered;
* `Enacted.hands`: the first loss of a capability that excludes a later access has its own event, of its context, strictly after the first access, that comes before the later one, whatever the step of the loss is;
* `Enacted.lives`: the birth of a leaf, its accesses and its end;
* `Enacted.opened`, `Enacted.founded`, `Enacted.covers`: the initial writes come first, in `hb` and on their units, and no other pair in conflict is left out;
* `safe_events`: **`Aim.Safe`**.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-- An access as an atomic unit is on an `Atomic` leaf (S2 C38, C48). -/
theorem Demand.Shares.atomic {d : Demand Θ} {l : Nat} (h : d.Shares Θ l) : AtomicLeaf Θ.ks l := by
  cases d with
  | mutex op => cases op <;> first | exact h | exact h.elim
  | observe | store | rmw | cas => exact h
  | _ => exact h.elim

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ρ : Realization Θ}

/-- The operations that can have an access after the event that stands for them (S2 C36, C42): the ordinary reads and writes, on a region with an `Atomic` leaf. -/
def Demand.Spreads : Demand Θ → Prop
  | .readV _ _ | .follow _ _ _ | .write _ _ _ => True
  | _ => False

/-- They change no capability (S2 C43). -/
theorem spreads_still (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hd : d.Spreads) (a l : Nat) : cap st'.S st'.L.reg a l = cap st.S st.L.reg a l := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hL := hs.2.2.2.2.1
  obtain ⟨hA, hP, hC, hR⟩ : st'.S.A = st.S.A ∧ st'.S.P = st.S.P ∧ st'.S.C = st.S.C ∧ st'.L.reg = st.L.reg := by
    cases d with
    | readV | follow | write => rw [hS, hL]; exact ⟨rfl, rfl, rfl, rfl⟩
    | _ => exact hd.elim
  have h₁ := cap_same (reg := st.L.reg) (reg' := st'.L.reg) hk.1.1.2 hA hP hC (fun e he => ⟨e, hR ▸ he, rfl⟩) a l
  have h₂ := cap_same (s := st'.S) (s' := st.S) (reg := st'.L.reg) (reg' := st.L.reg) hk'.1.1.2 hA.symm hP.symm hC.symm (fun e he => ⟨e, hR ▸ he, rfl⟩) a l
  have inj : ∀ {x y : Option Mode}, capRank x = capRank y → x = y := fun {x y} h => by
    rcases x with _ | x <;> rcases y with _ | y <;> first | rfl | (cases x <;> cases h) | (cases y <;> cases h) | (cases x <;> cases y <;> first | rfl | cases h)
  exact inj (Nat.le_antisymm h₂ h₁)

/-- **For the other operations, each access is the event that stands for it, or comes before it** (B7.23–25; S2 C29, C46). -/
theorem access_first (hd : ¬ d.Spreads) {k : Nat} {m : Trait} (hm : (ρ.beat c st st' d o).all[k]? = some m) (hl : m.leaf ≠ none) : k ≤ (ρ.beat c st st' d o).before.length := by
  have hof : ∀ {l : List Trait}, (Beat.of l).after = [] := by intro l; unfold Beat.of; split <;> rfl
  have hafter : ∀ m ∈ (ρ.beat c st st' d o).after, m.leaf = none := by
    intro m hm
    cases d with
    | readV | follow | write => exact absurd trivial hd
    | store => replace hm : m ∈ (Beat.of _).after := hm; rw [hof] at hm; cases hm
    | transfer => cases List.mem_singleton.1 hm; rfl
    | finish => cases List.mem_singleton.1 hm; rfl
    | observe | rmw | cas => cases o <;> first | cases hm | (unfold Realization.beat at hm; dsimp only at hm; split at hm <;> cases hm)
    | mutex op =>
      cases op with
      | acquire =>
        unfold Realization.beat at hm; dsimp only at hm
        split at hm
        · cases List.mem_singleton.1 hm; rfl
        · cases hm
      | create =>
        unfold Realization.beat at hm; dsimp only at hm
        split at hm
        · cases List.mem_singleton.1 hm; rfl
        · cases hm
      | unlock | recover => unfold Realization.beat at hm; dsimp only at hm; split at hm <;> cases hm
    | install =>
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · cases hm
      · cases List.mem_singleton.1 hm; rfl
    | _ => cases hm
  refine Nat.le_of_not_lt fun hlt => hl ?_
  unfold Beat.all at hm
  rw [List.getElem?_append_right (Nat.le_of_lt hlt)] at hm
  obtain ⟨n, hn⟩ : ∃ n, k - (ρ.beat c st st' d o).before.length = n + 1 := ⟨k - (ρ.beat c st st' d o).before.length - 1, by omega⟩
  rw [hn, List.getElem?_cons_succ] at hm
  exact hafter m (List.mem_of_getElem? hm)

end

section
variable {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop}

namespace Enacted

/-- An interrupted operation is the last thing that happens. -/
theorem not_begun (E : Enacted Γ P B t cfg acts more ρ rf mo) {i j : Nat} (hij : i < j) (hj : annals cfg acts more j ≠ none) {c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} {n : Nat} : annals cfg acts more i ≠ some (.begun c d o st st' n) := fun h => hj ((E.unfolding.begun _ _ _ _ _ _ _ h).2.2.2.2 j hij)

/-- An event other than the first one of a created context is one of the context that acts (S2 C28). -/
theorem own_event {e : (ρ.chronicle (annals cfg acts more)).Ev} {x : Happening Θ} {m : Trait} (hx : annals cfg acts more e.1 = some x) (hm : traitAt ρ (annals cfg acts more) e = some m) (hn : ∀ n, m ≠ .role (.start n)) : (ρ.graph (annals cfg acts more) rf mo).ctx e = x.source.1 := by
  obtain ⟨x', hx', hk, -⟩ := Realization.event e
  cases hx.symm.trans hx'
  rw [traitAt_some hx hk] at hm
  have hm := Option.some.inj hm
  rw [graph_ctx (rf := rf) (mo := mo) hx hk]
  have hg := List.getElem_mem hk
  generalize (ρ.events x)[e.2.1] = z at hg hm
  cases x with
  | initial ws st => obtain ⟨m, -, rfl⟩ := List.mem_map.1 (show z ∈ (ws.filter fun w => decide (ρ.Material w.1)).map fun w => (0, Trait.write w.1 w.2) from hg); rfl
  | tried c d v st => obtain ⟨m, -, rfl⟩ := List.mem_map.1 (show z ∈ (ρ.tests st d v).map (c, ·) from hg); rfl
  | begun c d o st st' n => obtain ⟨m, -, rfl⟩ := List.mem_map.1 (show z ∈ ((ρ.beat c st st' d o).before.take n).map (c, ·) from hg); rfl
  | done c d o st st' =>
    rcases List.mem_append.1 (show z ∈ (ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n)) from hg) with hg | hg
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hg; rfl
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hg; exact absurd hm.symm (hn n)

/-- **Two accesses of two contexts, in the order of the history, with one that can write and one that is not atomic, are in the order of `hb`** (B7.26–30; B8.4, point 4; S2 C33, C44–C46, C51.2(c, d, f)). -/
theorem clashes (E : Enacted Γ P B t cfg acts more ρ rf mo) {a b : (ρ.chronicle (annals cfg acts more)).Ev} {l : Nat} {x y : Happening Θ} (hx : Accessing ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo a l x) (hy : Accessing ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo b l y) (hab : a.1 < b.1) (hne : x.source.1 ≠ y.source.1)
    (hw : (ρ.graph (annals cfg acts more) rf mo).Writes a ∨ (ρ.graph (annals cfg acts more) rf mo).Writes b) (hs : ¬ x.source.2.1.Shares Θ l ∨ ¬ y.source.2.1.Shares Θ l) : (ρ.graph (annals cfg acts more) rf mo).HB a b := by
  have hl := hx.exists_ fun n c d o st st' e => E.not_begun hab (by rw [hy.entry]; nofun) (e ▸ hx.entry)
  have he := E.records.contest_earlier E.accepted E.fragment E.blind E.excludes E.run hab hx.entry hy.entry hne hx.touches hy.touches hl (hw.imp hx.writes hy.writes) hs
  refine E.conveyed he a b (Nat.le_refl _) ?_ (Nat.le_refl _) ?_
  · rw [hx.ctx]; exact (E.records.pending E.accepted.contract E.run hx.entry).2.1
  · rw [hy.ctx]; exact (E.records.pending E.accepted.contract E.run hy.entry).2.1

/-- What a pair in conflict gives (S2 C30, C33). -/
theorem clash_parts (E : Enacted Γ P B t cfg acts more ρ rf mo) {a b : (ρ.chronicle (annals cfg acts more)).Ev} {c d l : Nat} {m : Mode} (h : Clash ρ (annals cfg acts more) rf mo a b c d l m) :
    ∃ x y, Accessing ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo a l x ∧ Accessing ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo b l y ∧ x.source.1 = c ∧ y.source.1 = d ∧ x.source.1 ≠ y.source.1 ∧ m = y.source.2.1.exerts Θ l ∧ a.1 < b.1 ∧
      ((ρ.graph (annals cfg acts more) rf mo).Writes a ∨ (ρ.graph (annals cfg acts more) rf mo).Writes b) := by
  obtain ⟨m', x₀, t₁, h₁, ho, h₂, h₃, h₄, -, -⟩ := h.first
  obtain ⟨y₀, t₂, g₁, go, g₂, g₃, g₄, -, g₆⟩ := h.second
  have plain : ∀ {e : (ρ.chronicle (annals cfg acts more)).Ev} {x : Happening Θ}, annals cfg acts more e.1 = some x → ¬ x.Opens → ¬ Opening ρ (annals cfg acts more) e := fun hx ho ⟨_, _, h'⟩ => by cases hx.symm.trans h'; exact ho trivial
  obtain ⟨x, hx⟩ := (E.accesses (rf := rf) (mo := mo) h₂ h₃).resolve_right (plain h₁ ho)
  obtain ⟨y, hy⟩ := (E.accesses (rf := rf) (mo := mo) g₂ g₃).resolve_right (plain g₁ go)
  cases h₁.symm.trans hx.entry
  cases g₁.symm.trans hy.entry
  obtain ⟨-, -, -, -, -, -, hw⟩ := h.conflict
  refine ⟨_, _, hx, hy, h₄, g₄, by rw [h₄, g₄]; exact h.apart, g₆, ?_, hw⟩
  rcases h.before with hlt | ⟨heq, -⟩
  · exact hlt
  · have := hx.entry; rw [heq, hy.entry] at this; cases this; exact absurd (h₄.symm.trans g₄) h.apart

/-- An access event of a successful operation is at its position in the operation. -/
theorem access_at (E : Enacted Γ P B t cfg acts more ρ rf mo) {a : (ρ.chronicle (annals cfg acts more)).Ev} {t' : Trait} {l : Nat} (ht : traitAt ρ (annals cfg acts more) a = some t') (hl : t'.leaf = some l) {c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hx : annals cfg acts more a.1 = some (.done c d o st st')) :
    (ρ.beat c st st' d o).all[a.2.1]? = some t' := by
  obtain ⟨rfl, rfl, -⟩ := E.unfolding.done _ _ _ _ _ _ hx
  obtain ⟨-, ⟨c', d', v, h', -⟩ | ⟨c', d', o', s', w', hop, -, hm⟩ | ⟨n, rfl⟩ | ⟨_, _, _, h', -⟩⟩ := trait_cases E.unfolding ht
  · exact absurd (hx.symm.trans h') nofun
  · rcases hop with ⟨h', rfl⟩ | ⟨n, h', -⟩
    · cases hx.symm.trans h'; exact hm
    · exact absurd (hx.symm.trans h') nofun
  · cases hl
  · exact absurd (hx.symm.trans h') nofun

/-- **The loss of a capability that excludes a later access has its own event, strictly after the first access and before the later one** (B7.21; B7.23–30; S2 C43–C46, C51.2(c, f)), for the criterion of `Modify`, or for that of `Confined` on such a leaf. The leaf is the one of the two accesses: the step of the loss can access other leaves, or none. If it is the step of the first access, the loss has a later position in this step (`loss_strict`). -/
theorem hands (E : Enacted Γ P B t cfg acts more ρ rf mo) {a b : (ρ.chronicle (annals cfg acts more)).Ev} {l : Nat} {x y : Happening Θ} {t' : Trait} (ht : traitAt ρ (annals cfg acts more) a = some t') (htl : t'.leaf = some l) (hx : Accessing ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo a l x) (hy : Accessing ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo b l y)
    (hab : a.1 < b.1) (hne : x.source.1 ≠ y.source.1) (hl : l < (cfg a.1).st.S.P.length) (v : Option Mode → Mode → Prop) (hv : v = IncompatModify ∨ v = IncompatConfined ∧ Θ.ks.SharedDiscipline l = some .confined) (hi : v (cap (cfg a.1).st.S (cfg a.1).st.L.reg x.source.1 l) (y.source.2.1.exerts Θ l)) :
    HandsOver ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo v a b x.source.1 l (y.source.2.1.exerts Θ l) := by
  obtain ⟨r, z, h₁, h₂, h₃, h₄, hz, ⟨d, o, st, st', rfl⟩, he⟩ := E.records.loss_earlier E.accepted E.fragment E.blind E.run hab hy.entry hne hy.touches hl v hv hi
  refine ⟨r, h₁, h₂, h₃, h₄, ?_⟩
  obtain ⟨rfl, rfl, -, w', hs⟩ := E.unfolding.done _ _ _ _ _ _ hz
  -- the step lowers the capability, so it has the event of its loss
  have hlow : Lowers (cfg r).st (cfg (r + 1)).st x.source.1 l := by
    have h₃ := h₃ r h₁ (Nat.le_refl _)
    rcases hv with rfl | ⟨rfl, -⟩
    · exact rank_drop_modify h₃ h₄
    · exact rank_drop_confined h₃ h₄
  obtain ⟨k, hk, hkl⟩ := List.getElem_of_mem (loss_shown (ρ := ρ) (E.sound r).kernel hs hlow)
  have hkl := List.getElem?_eq_some_iff.2 ⟨hk, hkl⟩
  obtain ⟨e, rfl, hek, hte, hce⟩ := event_at (rf := rf) (mo := mo) hz hkl
  refine ⟨e, rfl, hte, hce, ⟨hx.ctx.trans hce.symm, ?_⟩, E.conveyed he e b (Nat.le_refl _) (by rw [hce]; exact (E.records.pending E.accepted.contract E.run hz).2.1) (Nat.le_refl _) (by rw [hy.ctx]; exact (E.records.pending E.accepted.contract E.run hy.entry).2.1)⟩
  rcases Nat.lt_or_eq_of_le h₁ with hlt | heq
  · exact .inl hlt
  · refine .inr ⟨heq, ?_⟩
    rw [hek]
    rw [← heq] at hs hlow hz hkl
    exact loss_strict (E.sound _).kernel (E.sound _).kernel (E.sound _).library hs hlow (E.access_at ht htl hz) htl hkl

/-- Each access is after the birth of its leaf, and before its end, in the order of the history (B7.28; S2 C51): `within_life`, where an attempt reads a valid controller. -/
theorem within (E : Enacted Γ P B t cfg acts more ρ rf mo) {a : (ρ.chronicle (annals cfg acts more)).Ev} {l : Nat} {t' : Trait} (ha : traitAt ρ (annals cfg acts more) a = some t') (hl : t'.leaf = some l) :
    (∀ v, traitAt ρ (annals cfg acts more) v = some (.begins l) → (ρ.chronicle (annals cfg acts more)).Before v a) ∧ ∀ v, traitAt ρ (annals cfg acts more) v = some (.ends l) → (ρ.chronicle (annals cfg acts more)).Before a v := by
  -- an attempt reads a valid controller
  have htests : ∀ i c d v st, annals cfg acts more i = some (.tried c d v st) → ∀ t ∈ ρ.tests st d v, ∀ l, t.leaf = some l → st.S.flat.Usable l := fun i c d v st h t ht l hl => by
    obtain ⟨m, sh, u, o, rfl, hu, rfl⟩ := E.lawful.probes _ _ _ _ ht
    cases hl
    obtain ⟨h₁, -, q, hq, hr⟩ := E.records.pending E.accepted.contract E.run h
    cases h₁
    exact (E.sound i).touched_usable hq hr hu (mem_kids.1 (List.mem_of_getElem? hu)).1
  exact within_life E.unfolding htests ha hl

/-- **The life of a leaf** (B3.9.2; B7.5; B7.28; S2 C27, C50, C51.2(f)): its birth comes before each access, and each access before its end, in the constructions and in the interrupted phases too. -/
theorem lives (E : Enacted Γ P B t cfg acts more ρ rf mo) {a v : (ρ.chronicle (annals cfg acts more)).Ev} {l : Nat} {t' : Trait} (ha : traitAt ρ (annals cfg acts more) a = some t') (hl : t'.leaf = some l) :
    (traitAt ρ (annals cfg acts more) v = some (.begins l) → (ρ.graph (annals cfg acts more) rf mo).HB v a) ∧ (traitAt ρ (annals cfg acts more) v = some (.ends l) → (ρ.graph (annals cfg acts more) rf mo).HB a v) := by
  have hU := E.unfolding
  rcases (E.accesses (rf := rf) (mo := mo) ha hl).symm with ⟨ws, st, ho⟩ | ⟨x, hx⟩
  · -- an initial write: its leaf was there, and its end is an operation
    have h₀ := (hU.initial _ _ _ ho).1
    have later : ∀ {m : Trait}, traitAt ρ (annals cfg acts more) v = some m → m.leaf = none → v.1 ≠ 0 := fun hm hn e => by
      obtain ⟨_, _, hw⟩ := (show Opening ρ (annals cfg acts more) v from ⟨ws, st, by rw [e, ← h₀]; exact ho⟩).write hU
      cases hm.symm.trans hw; cases hn
    refine ⟨fun hv => ?_, fun hv => hU.opens_first ho (later hv rfl)⟩
    have := later hv rfl
    rcases (E.within ha hl).1 v hv with g | ⟨g, -⟩ <;> omega
  have pend := fun {i z} (h : annals cfg acts more i = some z) (ho : ¬ z.Opens) => E.records.pending E.accepted.contract E.run h ho
  obtain ⟨hb₁, hb₂⟩ := E.within ha hl
  -- the producer of a birth or of an end
  have made : ∀ {m : Trait}, traitAt ρ (annals cfg acts more) v = some m → m.leaf = none → m.role? = none → ∃ c d o st' w z, annals cfg acts more v.1 = some z ∧ z.source = (c, d, (cfg v.1).st) ∧ Operates (annals cfg acts more) (fun i => (cfg i).st) v.1 c d o st' ∧ Succ c d (cfg v.1).st o w st' ∧ m ∈ (ρ.beat c (cfg v.1).st st' d o).all ∧ (ρ.graph (annals cfg acts more) rf mo).ctx v = c := fun {m} hm h₁ h₂ => by
    obtain ⟨-, ⟨c, d, v', h', hm'⟩ | ⟨c, d, o, st', w, hop, hs, hm'⟩ | ⟨n, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩⟩ := trait_cases hU hm
    · obtain ⟨u, o, rfl, -⟩ := ρ.loads _ d v' m hm'; cases h₁
    · obtain ⟨z, hz, hzs⟩ : ∃ z, annals cfg acts more v.1 = some z ∧ z.source = (c, d, (cfg v.1).st) := by
        rcases hop with ⟨h', -⟩ | ⟨n, h', -⟩ <;> exact ⟨_, h', rfl⟩
      exact ⟨c, d, o, st', w, z, hz, hzs, hop, hs, List.mem_of_getElem? hm', by rw [own_event hz hm (fun n e => by rw [e] at h₂; cases h₂), hzs]⟩
    · cases h₂
    · cases h₁
  constructor
  · intro hv
    have hb := hb₁ v hv
    obtain ⟨c, d, o, st', w, z, hz, hzs, hop, hs, hm, hc⟩ := made hv rfl rfl
    have hzo : ¬ z.Opens := by rcases hop with ⟨h', -⟩ | ⟨n, h', -⟩ <;> · cases hz.symm.trans h'; exact id
    rcases hb with hlt | ⟨heq, hpos⟩
    · -- the creation is earlier
      have hborn := (trait_validity (ρ := ρ) hm (l := l)).1 rfl
      obtain ⟨-, hborn⟩ := List.mem_filter.1 hborn
      obtain ⟨hl₀, hlf⟩ := of_decide_eq_true hborn
      have hst : st' = (cfg (v.1 + 1)).st := hop.next hlt (by rw [hx.entry]; nofun)
      subst hst
      have hl₁ : l < (cfg (v.1 + 1)).st.S.P.length := by
        have := (List.mem_filter.1 ((trait_validity (ρ := ρ) hm (l := l)).1 rfl)).1; exact List.mem_range.1 this
      have he := (E.records.birth_earlier E.accepted E.fragment E.blind E.run hz hx.entry hl₀ hl₁ hx.touches (Nat.lt_of_lt_of_le hl₁ (E.unrolled.widens (show v.1 + 1 ≤ a.1 + 1 by omega)).len)).resolve_left (by omega)
      exact E.conveyed he v a (Nat.le_refl _) (by rw [hc, (pend hz hzo).2.1, hzs]) (Nat.le_refl _) (by rw [hx.ctx]; exact (pend hx.entry hx.asked).2.1)
    · refine .single (.inl ⟨?_, .inr ⟨heq, hpos⟩⟩)
      have := hx.entry; rw [← heq, hz] at this; cases this
      show (ρ.graph (annals cfg acts more) rf mo).ctx v = (ρ.graph (annals cfg acts more) rf mo).ctx a
      rw [hc, hx.ctx, hzs]
  · intro hv
    have hb := hb₂ v hv
    obtain ⟨c, d, o, st', w, z, hz, hzs, hop, hs, hm, hc⟩ := made hv rfl rfl
    have hzo : ¬ z.Opens := by rcases hop with ⟨h', -⟩ | ⟨n, h', -⟩ <;> · cases hz.symm.trans h'; exact id
    obtain ⟨hdy, hnone⟩ := (trait_validity (ρ := ρ) hm (l := l)).2 rfl
    obtain ⟨hd₁, hd₂⟩ := List.mem_filter.1 hdy
    obtain ⟨hlf, hus, hnu⟩ := of_decide_eq_true hd₂
    have hlt : a.1 < v.1 := by
      rcases hb with hlt | ⟨heq, -⟩
      · exact hlt
      · -- an operation that ends a leaf has no access
        exfalso
        obtain ⟨-, ⟨c', d', v', h', -⟩ | ⟨c', d', o', s', w', hop', -, hm'⟩ | ⟨n, rfl⟩ | ⟨_, _, _, h', -⟩⟩ := trait_cases hU ha
        · rw [heq] at h'; rcases hop with ⟨h, -⟩ | ⟨n, h, -⟩ <;> exact absurd (h'.symm.trans h) nofun
        · rw [heq] at hop'
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hop.unique hop'
          have := List.mem_of_getElem? hm'
          rw [show (cfg a.1).st = (cfg v.1).st by rw [heq]] at this
          rw [hnone t' this] at hl; cases hl
        · cases hl
        · rw [heq] at h'; rcases hop with ⟨h, -⟩ | ⟨n, h, -⟩ <;> exact absurd (h'.symm.trans h) nofun
    have hdies : Dies (cfg v.1).st.S z.source.1 z.source.2.1 l := by
      rw [hzs]
      exact Classical.byContradiction fun hn => hnu ((succ_usable (E.sound v.1).kernel hs (List.mem_range.1 hd₁)).2 ⟨hus, hn⟩)
    obtain ⟨f, hf, -⟩ := hus.frameOf
    obtain ⟨n, hn⟩ := FrameOf.depth hf
    have he := E.records.end_deep E.accepted E.fragment E.blind E.excludes E.run hz n l hn hdies hlf a.1 x hlt hx.entry hx.touches (hx.exists_ fun n c d o st st' e => E.not_begun hlt (by rw [hz]; nofun) (e ▸ hx.entry))
    exact E.conveyed he a v (Nat.le_refl _) (by rw [hx.ctx]; exact (pend hx.entry hx.asked).2.1) (Nat.le_refl _) (by rw [hc, (pend hz hzo).2.1, hzs])

/-- A context that has ended has made its C7 (S2 C7). -/
theorem finished (E : Enacted Γ P B t cfg acts more ρ rf mo) {c : Nat} : ∀ {j : Nat}, lifeOf (cfg j).st.S c = some .done → ∃ i o, i < j ∧ annals cfg acts more i = some (.done c .finish o (cfg i).st (cfg (i + 1)).st)
  | 0, h => by
    rw [E.unrolled.start] at h
    exfalso
    match c with
    | 0 => cases h
    | c + 1 => cases h
  | j + 1, h => by
    rcases E.unfolding.step j with ⟨a, d, o, w, hH, hs⟩ | ⟨e, -⟩
    · rcases (ended_step (E.sound j).kernel hs c).2 (joinEnabled_iff.2 h) with h' | ⟨rfl, rfl⟩
      · obtain ⟨i, o, h₁, h₂⟩ := E.finished (joinEnabled_iff.1 h'); exact ⟨i, o, by omega, h₂⟩
      · exact ⟨j, o, by omega, hH⟩
    · replace e : (cfg (j + 1)).st = (cfg j).st := e
      rw [e] at h
      obtain ⟨i, o, h₁, h₂⟩ := E.finished h; exact ⟨i, o, by omega, h₂⟩

/-- **The acquisition reads the disposal** (B7.28, third row; S2 C48, C49). -/
theorem reads (E : Enacted Γ P B t cfg acts more ρ rf mo) {i j e u : Nat} (hi : Relinquishes (annals cfg acts more) i e u) (hj : Seizes (annals cfg acts more) j e u) (hij : i < j) (hno : ∀ k, i < k → k < j → ∀ u', ¬ Relinquishes (annals cfg acts more) k e u' ∧ ¬ Seizes (annals cfg acts more) k e u') :
    ∃ p q, p.1 = i ∧ q.1 = j ∧ (ρ.graph (annals cfg acts more) rf mo).RelCap p u ∧ (ρ.graph (annals cfg acts more) rf mo).AcqCap q u ∧ rf p q ∧ doer acts more i = some ((ρ.graph (annals cfg acts more) rf mo).ctx p) ∧ doer acts more j = some ((ρ.graph (annals cfg acts more) rf mo).ctx q) := by
  obtain ⟨p, ord, hp, hor, hpa, -, -, -, -, -, -, -, hpc⟩ := E.disposal_event hi
  obtain ⟨q, hq, hqa, -, -, -, -, -, -, -, hqc⟩ := E.acquisition_event hj
  have hpd := hp ▸ E.mod_ctx (acc_mod hpa trivial) hpc.apart
  have hqd := E.mod_ctx (acc_mod hqa trivial) hqc.apart
  refine ⟨p, q, hp, hq, ⟨ord, _, hpa, trivial, hor⟩, ⟨_, _, hqa, trivial, E.lawful.acquires⟩, E.reads_disposal hi hj hij hno hp hpc hq hqa hqc fun w _ hjw hwd _ hc => ?_, hpd, hq ▸ hqd⟩
  rcases hc with hc | hc
  · rw [← hq, hqd, hwd] at hc
    exact .single (.inl ⟨Option.some.inj hc, .inl (by omega)⟩)
  · exact E.conveyed hc q w (Nat.le_of_eq hq) (hq ▸ hqd) (Nat.le_refl _) hwd

/-- **An initial write comes before every other event but an initial one** (B1.6; S2 C28, C33). -/
theorem opened (E : Enacted Γ P B t cfg acts more ρ rf mo) {a b : (ρ.chronicle (annals cfg acts more)).Ev} (ha : Opening ρ (annals cfg acts more) a) (hb : ¬ Opening ρ (annals cfg acts more) b) : (ρ.graph (annals cfg acts more) rf mo).HB a b := by
  obtain ⟨ws, st, hx⟩ := ha
  refine E.unfolding.opens_first hx fun h₀ => hb ⟨ws, st, ?_⟩
  rw [h₀, ← (E.unfolding.initial _ _ _ hx).1]; exact hx

/-- **It is the first modification of its unit** (B1.6; S2 C31, C34): `mo` is total there, and follows `hb`. -/
theorem founded (E : Enacted Γ P B t cfg acts more ρ rf mo) {a w : (ρ.chronicle (annals cfg acts more)).Ev} {u : Nat} (ha : Opening ρ (annals cfg acts more) a) (hm : (ρ.graph (annals cfg acts more) rf mo).ModOn a u) (hw : (ρ.graph (annals cfg acts more) rf mo).ModOn w u) : w = a ∨ mo a w :=
  founds_unit E.unfolding E.consistent ha hm hw

/-- The bytes of an access event are those of its leaf (S2 C30, C38, C50). -/
theorem _root_.Ern.ControlFlow.range_leaf {H : Nat → Option (Happening Θ)} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {e : (ρ.chronicle H).Ev} {r : Range} (h : (ρ.graph H rf mo).range? e = some r) : ∃ l t', traitAt ρ H e = some t' ∧ t'.leaf = some l ∧ r = ρ.bytes l := by
  obtain ⟨x, hx, hk, -⟩ := Realization.event e
  have ht := traitAt_some (ρ := ρ) hx hk
  unfold Graph.range? at h
  rw [trait_acc ht] at h
  generalize ((ρ.events x)[e.2.1]).2 = m at h ht
  cases m with
  | read l v | write l v => refine ⟨l, _, ht, rfl, ?_⟩; by_cases ha : OneUnit Θ l <;> simp [Realization.mark, ha, accOf] at h <;> exact h.symm
  | load l o v | store l o v | update l o v v' => exact ⟨l, _, ht, rfl, (Option.some.inj h).symm⟩
  | _ => cases h

/-- **Two events in conflict access one leaf** (S2 C30, C50), where the bytes of distinct leaves do not meet. -/
theorem one_leaf (E : Enacted Γ P B t cfg acts more ρ rf mo) {a b : (ρ.chronicle (annals cfg acts more)).Ev} (h : (ρ.graph (annals cfg acts more) rf mo).Conflict a b) : ∃ l t₁ t₂, traitAt ρ (annals cfg acts more) a = some t₁ ∧ t₁.leaf = some l ∧ traitAt ρ (annals cfg acts more) b = some t₂ ∧ t₂.leaf = some l := by
  obtain ⟨ra, rb, h₁, h₂, -, hi, -⟩ := h
  obtain ⟨l, t₁, ht₁, hl₁, rfl⟩ := range_leaf h₁
  obtain ⟨l', t₂, ht₂, hl₂, rfl⟩ := range_leaf h₂
  obtain rfl : l = l' := Classical.byContradiction fun hn => E.lawful.apart l l' hn hi
  exact ⟨l, t₁, t₂, ht₁, hl₁, ht₂, hl₂⟩

/-- **No conflict of two contexts is left out** (B1.6; S2 C30, C33, C51): two such events are accesses of two requests, in one of the two orders of the history, or one of them is an initial write, and precedes the other. -/
theorem covers (E : Enacted Γ P B t cfg acts more ρ rf mo) {a b : (ρ.chronicle (annals cfg acts more)).Ev} (h : (ρ.graph (annals cfg acts more) rf mo).Conflict a b) :
    (∃ c d l m, Clash ρ (annals cfg acts more) rf mo a b c d l m ∨ Clash ρ (annals cfg acts more) rf mo b a c d l m) ∨
      (Opening ρ (annals cfg acts more) a ∧ ¬ Opening ρ (annals cfg acts more) b ∧ (ρ.graph (annals cfg acts more) rf mo).HB a b) ∨ (Opening ρ (annals cfg acts more) b ∧ ¬ Opening ρ (annals cfg acts more) a ∧ (ρ.graph (annals cfg acts more) rf mo).HB b a) := by
  have hne := h.choose_spec.choose_spec.2.2.1
  have zero : ∀ {e}, Opening ρ (annals cfg acts more) e → (ρ.graph (annals cfg acts more) rf mo).ctx e = 0 := fun ⟨_, _, h⟩ => (E.unfolding.opens_at h).2.1
  obtain ⟨l, t₁, t₂, ht₁, hl₁, ht₂, hl₂⟩ := E.one_leaf h
  by_cases ha : Opening ρ (annals cfg acts more) a
  · have hb : ¬ Opening ρ (annals cfg acts more) b := fun hb => hne ((zero ha).trans (zero hb).symm)
    exact .inr (.inl ⟨ha, hb, E.opened ha hb⟩)
  by_cases hb : Opening ρ (annals cfg acts more) b
  · exact .inr (.inr ⟨hb, ha, E.opened hb ha⟩)
  obtain ⟨x, hx⟩ := (E.accesses (rf := rf) (mo := mo) ht₁ hl₁).resolve_right ha
  obtain ⟨y, hy⟩ := (E.accesses (rf := rf) (mo := mo) ht₂ hl₂).resolve_right hb
  have rx : Reaching ρ (annals cfg acts more) rf mo a x.source.1 l (x.source.2.1.exerts Θ l) := ⟨x, t₁, hx.entry, hx.asked, ht₁, hl₁, rfl, hx.ctx, rfl⟩
  have ry : Reaching ρ (annals cfg acts more) rf mo b y.source.1 l (y.source.2.1.exerts Θ l) := ⟨y, t₂, hy.entry, hy.asked, ht₂, hl₂, rfl, hy.ctx, rfl⟩
  have hxy : x.source.1 ≠ y.source.1 := by rw [← hx.ctx, ← hy.ctx]; exact hne
  left
  rcases Nat.lt_trichotomy a.1 b.1 with hlt | heq | hlt
  · exact ⟨_, _, l, _, .inl ⟨⟨_, rx⟩, ry, hxy, .inl hlt, h⟩⟩
  · have := hx.entry; rw [heq, hy.entry] at this; cases this; exact absurd rfl hxy
  · exact ⟨_, _, l, _, .inr ⟨⟨_, ry⟩, rx, Ne.symm hxy, .inl hlt, Graph.conflict_symm _ h⟩⟩

end Enacted

end

/-! ## The statement -/

section
variable {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop}

/-- **The conditions of S2 C51 hold of the producing history** (B8.4, point 4; P37, `EventSafe`), finite or infinite, for any `rf` and `mo` of a corresponding graph. -/
theorem Enacted.safe (E : Enacted Γ P B t cfg acts more ρ rf mo) : EventSafe ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo where
  opened _ _ ha hb := E.opened ha hb
  founded _ _ ha hm _ hw := E.founded ha hm hw
  clashes _ _ h := E.covers h
  encapsulated _ := publics_run E.unfolding
  consistent := E.consistent
  past := E.past
  ordinary N := (E.steps_ensured N).1
  orders := E.orders
  atoms _ _ _ _ _ _ _ _ _ h hx := E.atomic_step h hx
  cut _ _ _ _ _ _ _ hx := E.cut_plain hx
  probes _ _ _ _ _ hx := E.probe hx
  units _ _ h := E.unit_atomic h
  confined i := (E.sound i).confined
  confinedHandoff a b c d l m h hd hl := by
    obtain ⟨x, y, hx, hy, rfl, rfl, hne, rfl, hab, -⟩ := E.clash_parts h
    obtain ⟨-, -, t₁, -, -, ht, htl, -⟩ := h.first
    obtain ⟨-, -, q, hq, hr⟩ := E.records.pending E.accepted.contract E.run hx.entry
    have hcap := (E.sound a.1).holds hq hr hx.touches hl
    exact E.hands ht htl hx hy hab hne hl _ (.inr ⟨rfl, hd⟩) fun e => by rw [e] at hcap; exact hcap
  synchronized a b c d l m h hd := by
    obtain ⟨x, y, hx, hy, rfl, rfl, hne, rfl, hab, hw⟩ := E.clash_parts h
    refine E.clashes hx hy hab hne hw (.inl fun hs => ?_)
    have := hs.atomic
    unfold AtomicLeaf at this; rw [hd] at this; cases this
  shared i c d o st st' c' a ls ord kind hx hl := by
    obtain ⟨-, -, -, w, hs⟩ := E.unfolding.done _ _ _ _ _ _ hx
    exact (label_ensured hs hl).2.2 _ _ _ _ _ rfl
  inherited N := (E.steps_ensured N).2
  ordered a b c d l m h hs := by
    obtain ⟨x, y, hx, hy, rfl, rfl, hne, rfl, hab, hw⟩ := E.clash_parts h
    exact E.clashes hx hy hab hne hw (hs.imp (fun h h' => h (hx.atomic.2 h')) fun h h' => h (hy.atomic.2 h'))
  handoff a b c d l m h _ hi := by
    obtain ⟨x, y, hx, hy, rfl, rfl, hne, rfl, hab, -⟩ := E.clash_parts h
    obtain ⟨-, -, t₁, -, -, ht, htl, -⟩ := h.first
    have hl : l < (cfg a.1).st.S.P.length := (cap_usable (E.sound a.1).kernel (fun e => by
      have hi : IncompatModify (cap (cfg a.1).st.S (cfg a.1).st.L.reg x.source.1 l) _ := hi
      rw [e] at hi; exact hi)).lt
    exact E.hands ht htl hx hy hab hne hl _ (.inl rfl) hi
  born a v l t ha hl hv := (E.lives ha hl).1 hv
  ended a v l t ha hl hv := (E.lives ha hl).2 hv
  spawned q c h := by
    obtain ⟨c', d, o, w, hH, -, h'⟩ := role_at E.unfolding (ρ := ρ) (e := q) h
    obtain ⟨ps, sh, vs, rfl, ⟨e, -⟩ | ⟨e, -⟩⟩ | ⟨-, e, -⟩ | ⟨_, -, e, -⟩ := h' <;> cases e
    obtain ⟨p, q', -, -, -, h₁, h₂, h₃, h₄, -⟩ := transmitted (rf := rf) (mo := mo) (ρ := ρ) E.unfolding hH rfl
    cases role_unique E.unfolding (ρ := ρ) h h₃ nofun
    exact ⟨h₁, p, h₂, h₄⟩
  started q c e h hc := by
    obtain ⟨c', d, o, w, hH, -, h'⟩ := role_at E.unfolding (ρ := ρ) (e := q) h
    obtain ⟨ps, sh, vs, rfl, ⟨e, -⟩ | ⟨e, -⟩⟩ | ⟨-, e, -⟩ | ⟨_, -, e, -⟩ := h' <;> cases e
    obtain ⟨p, q', -, -, -, -, -, h₃, -, -, h₄⟩ := transmitted (rf := rf) (mo := mo) (ρ := ρ) E.unfolding hH rfl
    cases role_unique E.unfolding (ρ := ρ) h h₃ nofun
    exact h₄ e hc
  awaited r c h := by
    obtain ⟨c', d, o, w, hH, hs, h'⟩ := role_at E.unfolding (ρ := ρ) (e := r) h
    obtain ⟨ps, sh, vs, rfl, ⟨e, -⟩ | ⟨e, -⟩⟩ | ⟨-, e, -⟩ | ⟨x, rfl, e, hpos⟩ := h' <;> cases e
    obtain ⟨i, o', -, hi⟩ := E.finished (joinEnabled_iff.1 (kout_ok hs.1 hs.2.2.1).2.1)
    obtain ⟨p, r', -, hr', -, -, h₁, h₂, h₃, -⟩ := restituted (rf := rf) (mo := mo) (ρ := ρ) E.unfolding hi hH
    have : r' = r := ev_ext hr' (by
      obtain ⟨c₂, d₂, o₂, w₂, hH₂, -, h''⟩ := role_at E.unfolding (ρ := ρ) (e := r') h₂
      obtain ⟨ps, sh, vs, rfl, ⟨e, -⟩ | ⟨e, -⟩⟩ | ⟨-, e, -⟩ | ⟨x', rfl, e, hpos'⟩ := h'' <;> cases e
      exact hpos'.trans hpos.symm)
    exact ⟨p, h₁, this ▸ h₃⟩
  completed p c e h := by
    obtain ⟨c', d, o, w, hH, -, h'⟩ := role_at E.unfolding (ρ := ρ) (e := p) h
    obtain ⟨ps, sh, vs, rfl, ⟨e', -⟩ | ⟨e', -⟩⟩ | ⟨rfl, e', -⟩ | ⟨_, -, e', -⟩ := h' <;> cases e'
    obtain ⟨p', -, h₁, h₂, h₃⟩ := completed_last (rf := rf) (mo := mo) (ρ := ρ) E.unfolding hH
    cases role_unique E.unfolding (ρ := ρ) h h₂ nofun
    exact ⟨h₁, h₃ e⟩
  locks i j e u hi hj hij hno := by
    obtain ⟨p, q, hp, hq, h₁, h₂, h₃, hpd, hqd⟩ := E.reads hi hj hij hno
    exact ⟨p, q, hp, hq, h₁, h₂, h₃, fun a b ha hai hb hbj => E.served j i e u hi hj hij hno a b hai (by rw [hpd, ha]) hbj (by rw [hqd, hb])⟩

/-- **`Aim.Safe`** (B8.4, point 4; S2 C51): the events are safe on all of `Exec_type(P)`, for an accepted program of the fragment, under the contracts of others. No premise is on the source of a value. -/
theorem safe_events (hA : Accepted Γ P) (hB : Fragment B P) (hE : Aim.Established ρ) : Aim.Safe P ρ := by
  rintro ⟨t, Ev, G, d⟩ he
  obtain ⟨⟨hpre, hcorr, hcons, hpast⟩, hobs⟩ := id he
  have hcorr : Mirrors P ρ t G d := hcorr
  cases hcorr with
  | mk h rf mo hmo => exact .mk (Enacted.of hA hB hE h he).safe

end

end Ern.ControlFlow
