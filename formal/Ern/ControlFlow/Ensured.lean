import Ern.ControlFlow.Conveyed

/-!
# The conditions of S2 C51 that one entry of the history gives (B8.4, point 4; S2 C22, C35–C42, C51.1, C51.2(a, b, e))

`specs/ERN_Control_Flow_Specification_v0.md`, B7.22–25 and B8.4, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C35–C42 and C51. The conditions on the atomic events, on their orders and on their units, and those on the public steps, come from the legality of the request of each producer.

* `Trait.Ruled`, `beat_ruled`: each atomic event has an order of the row of its kind;
* `before_plain`: the private phases of an operation, before its main event, have no atomic event: so an interrupted operation has none.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-- The order of an atomic event is in the row of its kind (S2 C40). -/
def Trait.Ruled : Trait → Prop
  | .load _ o _ => LoadOrderOK o
  | .store _ o _ => StoreOrderOK o
  | _ => True

/-- The event is no atomic access (S2 C27, C38). -/
def Trait.Still : Trait → Prop
  | .load _ _ _ | .store _ _ _ | .update _ _ _ _ => False
  | _ => True

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ρ : Realization Θ}

theorem Trait.Still.ruled {t : Trait} (h : t.Still) : t.Ruled := by cases t <;> first | exact h.elim | trivial

theorem copies_still {P : List Place} {V : Content} {src dst : Nat} {m : Trait} (h : m ∈ copies P V src dst) : m.Still := by
  obtain ⟨l, -, h⟩ := List.mem_flatMap.1 h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> trivial
  · cases h

theorem lives_still {m : Trait} (h : m ∈ opens st st' ∨ m ∈ shuts st st') : m.Still := by
  rcases h with h | h <;> · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; trivial

/-- **Each atomic event of an operation has an order of the row of its kind** (S2 C37–C40, C48), for a realization whose publications are stores. -/
theorem beat_ruled (hρ : ρ.Lawful) (hs : Succ c d st o w st') {m : Trait} (hm : m ∈ (ρ.beat c st st' d o).all) : m.Ruled := by
  obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
  have of_ : ∀ {ls : List Trait}, (∀ x ∈ ls, x.Ruled) → m ∈ (Beat.of ls).all → m.Ruled := fun h hm => (Beat.of_mem hm).elim (h m) fun e => e ▸ trivial
  have ends : ∀ {ls : List Trait} {t : Trait}, (∀ x ∈ ls, x.Still) → m ∈ ls ++ [t] → t.Ruled → m.Ruled := fun h hm ht => (List.mem_append.1 hm).elim (fun h' => (h m h').ruled) fun h' => by cases List.mem_singleton.1 h'; exact ht
  have two : ∀ {l : List Trait}, m ∈ l → (∀ x ∈ l, x.Ruled) → m.Ruled := fun h h' => h' m h
  cases d with
  | readV a p | follow a p s =>
    cases o with
    | content vs => exact of_ (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; trivial) (Beat.mem_on.1 hm)
    | _ => exact ends (ls := []) nofun hm trivial
  | write a p vs => exact of_ (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; trivial) (Beat.mem_on.1 hm)
  | store a p ord vs =>
    refine of_ (fun x hx => ?_) hm
    have hd := (show WriteSharedCPre _ _ _ _ _ _ _ from hpre).discipline
    obtain ⟨-, -, -, hd, -⟩ := hd
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := of_decide_eq_true (List.mem_filter.1 hy).2
      unfold stores; rw [ite_eq_right this]; trivial
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have ha := of_decide_eq_true (List.mem_filter.1 hy).2
      unfold stores; rw [ite_eq_left ha]
      have := hd ⟨y, (List.mem_filter.1 hy).1, ha⟩
      cases ord with
      | none => exact this.elim
      | some o' => exact this
  | observe a p ord =>
    cases o with
    | val v =>
      have h₀ : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l ord) False := hpre
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu; rw [hu] at h₀; cases List.mem_singleton.1 hm; exact h₀.order
      · cases List.mem_singleton.1 hm; trivial
    | _ => exact ends (ls := []) nofun hm trivial
  | rmw a p ord f args =>
    cases o with
    | val v => unfold Realization.beat at hm; dsimp only at hm; split at hm <;> cases List.mem_singleton.1 hm <;> trivial
    | _ => exact ends (ls := []) nofun hm trivial
  | cas a p sc fl q e n =>
    cases o with
    | cas v b =>
      have h₀ : CasOrdersOK sc fl := (hpre : CasOrdersOK sc fl ∧ _).1
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · cases List.mem_singleton.1 hm
        cases b
        · have := h₀.2; show LoadOrderOK fl; cases fl <;> exact this
        · trivial
      · cases List.mem_singleton.1 hm; trivial
    | _ => exact ends (ls := []) nofun hm trivial
  | transfer a src a' dst => exact (Realization.transfer_mem hm).elim (of_ fun x hx => (copies_still hx).ruled) fun e => e ▸ trivial
  | install x a p => rcases Realization.install_mem.1 hm with rfl | rfl <;> trivial
  | endV | free | exit | bootExit => exact ends (fun x hx => lives_still (.inr hx)) hm trivial
  | alloc | enter | bootEnter => exact ends (fun x hx => lives_still (.inl hx)) hm trivial
  | finish =>
    rcases List.mem_append.1 (show m ∈ shuts st st' ++ [.loss, .role (.complete c)] from hm) with h | h
    · exact (lives_still (.inr h)).ruled
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> trivial
  | join e => cases List.mem_singleton.1 (show m ∈ [Trait.role (.join e)] from hm); trivial
  | launch ps s vs =>
    by_cases he : m = .loss
    · rw [he]; trivial
    replace hm := (Realization.launch_mem hm).resolve_right he
    rcases List.mem_append.1 hm with h | h
    · rcases List.mem_append.1 h with h | h
      · exact (lives_still (.inl h)).ruled
      · obtain ⟨v, -, h⟩ := List.mem_flatMap.1 h; exact (copies_still h).ruled
    · cases List.mem_singleton.1 h; trivial
  | mutex op =>
    cases op with
    | create | acquire | unlock | recover =>
      unfold Realization.beat at hm; dsimp only at hm
      split at hm <;> simp [Beat.all] at hm <;> first | (subst hm; first | trivial | exact hρ.published.2) | (rcases hm with rfl | rfl <;> first | trivial | exact hρ.published.1)
  | _ => exact ends (ls := []) nofun hm trivial

theorem Beat.of_before {l : List Trait} : (Beat.of l).before = l.dropLast := by
  unfold Beat.of
  split
  · rename_i e; rw [List.reverse_eq_nil_iff.1 e]; rfl
  · rename_i x r e
    have hl : l = r.reverse ++ [x] := by rw [← List.reverse_reverse l, e]; simp
    rw [hl]; simp

theorem Beat.on_before {u : Trait → Bool} {l : List Trait} {m : Trait} (h : m ∈ (Beat.on u l).before) : m ∈ l := by
  unfold Beat.on at h
  split at h
  · rw [Beat.of_before] at h; exact List.dropLast_subset _ h
  · exact List.takeWhile_subset _ h

/-- **The private phases of an operation have no atomic event** (B7.5; B7.25; S2 C38, C48): the atomic unit of a composite store is its last leaf, and it has one at most. -/
theorem before_plain (hs : Succ c d st o w st') {m : Trait} (hm : m ∈ (ρ.beat c st st' d o).before) : m.Still := by
  obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
  cases d with
  | readV a p | follow a p s =>
    cases o with
    | content vs => obtain ⟨y, -, rfl⟩ := List.mem_map.1 (Beat.on_before hm); trivial
    | _ => cases hm
  | write a p vs => obtain ⟨y, -, rfl⟩ := List.mem_map.1 (Beat.on_before hm); trivial
  | store a p ord vs =>
    obtain ⟨-, -, h1, -⟩ := (show WriteSharedCPre _ _ _ _ _ _ _ from hpre).discipline
    replace hm : m ∈ (Beat.of _).before := hm
    rw [Beat.of_before] at hm
    have hA : ∀ x ∈ (((region st.S p).filter fun l => decide (¬ AtomicLeaf Θ.ks l)).map (fun l => stores Θ ord l ((assoc (region st.S p) vs l).getD 0))), x.Still := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      unfold stores; rw [ite_eq_right (of_decide_eq_true (List.mem_filter.1 hy).2)]; trivial
    generalize ((region st.S p).filter fun l => decide (AtomicLeaf Θ.ks l)) = B at h1 hm
    match B, h1 with
    | [], _ => rw [List.map_nil, List.append_nil] at hm; exact hA m (List.dropLast_subset _ hm)
    | [x], _ => rw [List.map_singleton, List.dropLast_concat] at hm; exact hA m hm
  | transfer a src a' dst => replace hm : m ∈ (Beat.of _).before := hm; rw [Beat.of_before] at hm; exact copies_still (List.dropLast_subset _ hm)
  | endV | free | exit | bootExit | finish => exact lives_still (.inr hm)
  | alloc | enter | bootEnter => exact lives_still (.inl hm)
  | launch ps s vs =>
    rcases List.mem_append.1 hm with h | h
    · rcases List.mem_append.1 h with h | h
      · exact lives_still (.inl h)
      · obtain ⟨v, -, h⟩ := List.mem_flatMap.1 h; exact copies_still h
    · cases List.mem_singleton.1 h; trivial
  | observe => cases o <;> first | cases hm | (unfold Realization.beat at hm; dsimp only at hm; split at hm <;> cases hm)
  | rmw => cases o <;> first | cases hm | (unfold Realization.beat at hm; dsimp only at hm; split at hm <;> cases hm)
  | cas => cases o <;> first | cases hm | (unfold Realization.beat at hm; dsimp only at hm; split at hm <;> cases hm)
  | install x a p =>
    rcases Realization.install_mem.1 (List.mem_append_left _ hm) with rfl | ⟨-, rfl⟩ <;> trivial
  | mutex op =>
    cases op with
    | create | acquire | recover => unfold Realization.beat at hm; dsimp only at hm; split at hm <;> cases hm
    | unlock =>
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · cases List.mem_singleton.1 hm; trivial
      · cases hm
  | _ => cases hm

/-- **What the public label of a successful operation satisfies** (S2 C35–C42, C51.2(b, e)): the rule of the ordinary accesses to an `Atomic` leaf, and the table of the shared stores. -/
theorem label_ensured (hs : Succ c d st o w st') {lbl : Label} (hl : lbl ∈ labels st c d o) : AtomicOrdinaryOK Θ.ks st.S lbl ∧ InheritedOK Θ.ks lbl ∧ ∀ c' a ls ord kind, lbl = .writeShared c' a ls ord kind → WriteDisciplineOK Θ.ks ls ord kind := by
  obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
  have hc := hs.2.1.2
  have one : ∀ {l : Label}, lbl ∈ [l] → lbl = l := fun h => List.mem_singleton.1 h
  cases d with
  | readV a p | follow a p s =>
    cases one hl
    exact ⟨fun l hl ha => hc.2.2.1 l hl ha, trivial, nofun⟩
  | write a p vs =>
    cases one hl
    exact ⟨fun l hl _ => ⟨(show Write3Pre _ _ _ from hpre).exercisable, (show Write3Pre _ _ _ from hpre).effectiveModify l hl⟩, trivial, nofun⟩
  | store a p ord vs =>
    cases one hl
    exact ⟨trivial, trivial, fun _ _ _ _ _ e => by cases e; exact (show WriteSharedCPre _ _ _ _ _ _ _ from hpre).discipline⟩
  | rmw a p ord f args =>
    cases o with
    | val v =>
      cases one hl
      exact ⟨trivial, trivial, fun _ _ _ _ _ e => by cases e; exact ((show ∀ v, WriteSharedCPre _ _ _ _ _ _ (.rmw v) from hpre) v).discipline⟩
    | _ => cases hl
  | observe | cas =>
    cases o <;> first | cases hl | (obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl; exact ⟨trivial, trivial, nofun⟩)
  | mutex op => cases op <;> · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl; exact ⟨trivial, trivial, nofun⟩
  | launch ps s vs =>
    cases one hl
    unfold launchLabel; split <;> exact ⟨trivial, trivial, nofun⟩
  | value | pure => cases hl
  | _ => cases one hl; exact ⟨trivial, trivial, nofun⟩

end

/-! ## On an execution with its graph -/

section
variable {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop}

namespace Enacted

/-- An atomic event, with its trait and its producer. -/
theorem atomic_trait {e : (ρ.chronicle (annals cfg acts more)).Ev} {u : Nat} {o : MemOrder} {k : UKind Nat} (h : (ρ.graph (annals cfg acts more) rf mo).acc? e = some (.atomic u o k)) : ∃ t, traitAt ρ (annals cfg acts more) e = some t ∧ t.leaf = some u ∧ t.class? = some (k.kind, some o) ∧ ¬ t.Still := by
  obtain ⟨x, hx, hk, -⟩ := Realization.event e
  have ht := traitAt_some (ρ := ρ) hx hk
  rw [trait_acc ht] at h
  refine ⟨_, ht, ?_⟩
  generalize (ρ.events x)[e.2.1].2 = t at h
  cases t with
  | read l v | write l v => by_cases ha : OneUnit Θ l <;> simp [Realization.mark, ha, accOf] at h
  | load l o' v | store l o' v | update l o' v v' => cases h; exact ⟨rfl, rfl, id⟩
  | _ => cases h

/-- **The orders of the atomic events are legal** (S2 C40, C48), those of the attempts and of the private phases included. -/
theorem orders (E : Enacted Γ P B t cfg acts more ρ rf mo) : (ρ.graph (annals cfg acts more) rf mo).OrderLegal := fun e u o k h => by
  obtain ⟨t', ht, -, hc, -⟩ := atomic_trait h
  have hr : t'.Ruled := by
    obtain ⟨-, ⟨c, d, v, -, hm⟩ | ⟨c, d, ob, st', w, -, hs, hm⟩ | ⟨n, rfl⟩ | ⟨_, _, _, -, -, -, rfl⟩⟩ := trait_cases E.unfolding ht
    · obtain ⟨l, o', rfl, hl⟩ := ρ.loads _ d v t' hm; exact hl
    · exact beat_ruled E.lawful hs (List.mem_of_getElem? hm)
    · trivial
    · trivial
  have two : ∀ {k' : Events.Kind} {o' : Option MemOrder}, some (k', o') = some (k.kind, some o) → k' = k.kind ∧ o' = some o := fun e => Prod.mk.inj (Option.some.inj e)
  cases t' with
  | load l o' v =>
    obtain ⟨h₁, h₂⟩ := two hc; cases h₂; rw [← h₁]
    show o = .relaxed ∨ o = .acquire ∨ o = .seqCst
    cases o <;> first | exact hr.elim | simp
  | store l o' v =>
    obtain ⟨h₁, h₂⟩ := two hc; cases h₂; rw [← h₁]
    show o = .relaxed ∨ o = .release ∨ o = .seqCst
    cases o <;> first | exact hr.elim | simp
  | update l o' v v' => rw [← (two hc).1]; trivial
  | read | write => cases (two hc).2
  | _ => cases hc

/-- **An interrupted operation has no atomic event** (B7.5; B7.25; S2 C48). -/
theorem cut_plain (E : Enacted Γ P B t cfg acts more ρ rf mo) {e : (ρ.chronicle (annals cfg acts more)).Ev} {c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} {n : Nat} (hx : annals cfg acts more e.1 = some (.begun c d o st st' n)) : ¬ (ρ.graph (annals cfg acts more) rf mo).Atomic e := fun ⟨u, o', k, h⟩ => by
  obtain ⟨t', ht, -, -, hn⟩ := atomic_trait h
  obtain ⟨x, hx', hk, -⟩ := Realization.event e
  cases hx.symm.trans hx'
  rw [traitAt_some hx hk] at ht; cases ht
  obtain ⟨-, -, -, ⟨w, hs⟩, -⟩ := E.unfolding.begun _ _ _ _ _ _ _ hx
  obtain ⟨m, hm, e₀⟩ := List.mem_map.1 (show _ ∈ ((ρ.beat c st st' d o).before.take n).map (c, ·) from List.getElem_mem hk)
  rw [← e₀] at hn
  exact hn (before_plain hs (List.mem_of_mem_take hm))

/-- **The events of an attempt read the controller of the lock that is asked for** (B7.14; B7.23–25; S2 C16, C48). -/
theorem probe (E : Enacted Γ P B t cfg acts more ρ rf mo) {e : (ρ.chronicle (annals cfg acts more)).Ev} {c v : Nat} {d : Demand Θ} {st : Shared} (hx : annals cfg acts more e.1 = some (.tried c d v st)) : ∃ m sh u o, d = .mutex (.acquire m sh) ∧ controllerAt Θ.L st.S m.2 = some u ∧ (ρ.graph (annals cfg acts more) rf mo).acc? e = some (.atomic u o (.read v)) := by
  obtain ⟨x, hx', hk, -⟩ := Realization.event e
  cases hx.symm.trans hx'
  have ht := traitAt_some (ρ := ρ) hx hk
  obtain ⟨m, hm, e₀⟩ := List.mem_map.1 (show _ ∈ (ρ.tests st d v).map (c, ·) from List.getElem_mem hk)
  obtain ⟨m', sh, u, o, hd, hu, rfl⟩ := E.lawful.probes _ _ _ _ hm
  exact ⟨m', sh, u, o, hd, hu, by rw [trait_acc ht, ← e₀]; rfl⟩

/-- **A unit is an `Atomic` leaf, and that of the access** (S2 C31, C38). -/
theorem unit_atomic (E : Enacted Γ P B t cfg acts more ρ rf mo) {e : (ρ.chronicle (annals cfg acts more)).Ev} {u : Nat} (h : (ρ.graph (annals cfg acts more) rf mo).unitOf e = some u) : AtomicLeaf Θ.ks u ∧ ∃ t, traitAt ρ (annals cfg acts more) e = some t ∧ t.leaf = some u := by
  obtain ⟨t', ht, hl⟩ := unit_leaf h
  refine ⟨?_, t', ht, hl⟩
  unfold Graph.unitOf at h
  rw [trait_acc ht] at h
  cases t' with
  | read l v | write l v => cases hl; by_cases ha : OneUnit Θ u <;> first | exact ha.1 | simp [Realization.mark, ha, accOf] at h
  | load l o v | store l o v | update l o v v' =>
    obtain ⟨x, hx⟩ := (E.accesses (rf := rf) (mo := mo) ht hl).resolve_right fun ho => by obtain ⟨_, _, e⟩ := ho.write E.unfolding; cases ht.symm.trans e
    have hat : (ρ.graph (annals cfg acts more) rf mo).Atomic e := (access_attrs ht rfl).2.1.2 rfl
    have hs := hx.atomic.1 hat
    generalize x.source.2.1 = d at hs
    cases d with
    | mutex op => cases op <;> first | exact hs | exact hs.elim
    | observe | store | rmw | cas => exact hs
    | _ => exact hs.elim
  | _ => cases hl

/-- **An atomic event of a successful operation is the one that the classification gives to its public step** (S2 C37–C39, C48; C51.2(b)). -/
theorem atomic_step (E : Enacted Γ P B t cfg acts more ρ rf mo) {e : (ρ.chronicle (annals cfg acts more)).Ev} {u : Nat} {o : MemOrder} {k : UKind Nat} {c : Nat} {d : Demand Θ} {ob : Obs} {st st' : Shared} (h : (ρ.graph (annals cfg acts more) rf mo).acc? e = some (.atomic u o k)) (hx : annals cfg acts more e.1 = some (.done c d ob st st')) :
    ∃ lbl acc, labels st c d ob = [lbl] ∧ classify Θ.ks Θ.L ρ.orders st.kern lbl = some acc ∧ ∃ x ∈ acc, x.leaf = u ∧ x.order = some o ∧ x.kind = k.kind := by
  obtain ⟨t', ht, hl, hc, hn⟩ := atomic_trait h
  obtain ⟨rfl, rfl, -, w, hs⟩ := E.unfolding.done _ _ _ _ _ _ hx
  have hm : t' ∈ (ρ.beat c (cfg e.1).st (cfg (e.1 + 1)).st d ob).all := by
    obtain ⟨-, ⟨c', d', v, h', -⟩ | ⟨c', d', o', st', w', hop, -, hm⟩ | ⟨n, rfl⟩ | ⟨_, _, _, h', -⟩⟩ := trait_cases E.unfolding ht
    · exact absurd (hx.symm.trans h') nofun
    · rcases hop with ⟨h', rfl⟩ | ⟨n, h', -⟩
      · cases hx.symm.trans h'; exact List.mem_of_getElem? hm
      · exact absurd (hx.symm.trans h') nofun
    · exact absurd trivial hn
    · exact absurd (hx.symm.trans h') nofun
  have hmv : ¬ d.Moves := fun hmv => by
    obtain ⟨x, hx'⟩ := (E.accesses (rf := rf) (mo := mo) ht hl).resolve_right fun ⟨_, _, h'⟩ => absurd (hx.symm.trans h') nofun
    cases hx.symm.trans hx'.entry
    have := hx'.atomic.1 ⟨_, _, _, h⟩
    cases d <;> first | exact hmv.elim | exact this.elim
  rcases classed (ρ := ρ) hs hmv with ⟨-, h₀⟩ | ⟨lbl, acc, h₁, h₂, h₃, -⟩
  · rw [h₀ t' hm] at hl; cases hl
  · obtain ⟨x, hx₁, hx₂, hx₃⟩ := h₃ t' hm u hl
    have hx₃ := Prod.mk.inj (Option.some.inj (hc.symm.trans hx₃))
    exact ⟨lbl, acc, h₁, h₂, x, hx₁, hx₂, hx₃.2.symm, hx₃.1.symm⟩

/-- The rules of the public steps of each prefix (S2 C35, C42; C51.2(b, e)). -/
theorem steps_ensured (E : Enacted Γ P B t cfg acts more ρ rf mo) (N : Nat) : OrdinaryAtomicOK Θ.ks (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) ∧ InheritedLegal Θ.ks ((publics (annals cfg acts more) N).map (·.2)) := by
  have key : ∀ i (h : i < ((publics (annals cfg acts more) N).map (·.2)).length), AtomicOrdinaryOK Θ.ks (publicState (annals cfg acts more) (fun i => (cfg i).st) N i).1 ((publics (annals cfg acts more) N).map (·.2))[i] ∧ InheritedOK Θ.ks ((publics (annals cfg acts more) N).map (·.2))[i] := fun i h => by
    have hk : i < (publics (annals cfg acts more) N).length := by simpa using h
    obtain ⟨c, d, o, w, -, -, hs, hl⟩ := publics_at E.unfolding hk
    rw [List.getElem_map, publicState_at hk]
    obtain ⟨h₁, h₂, -⟩ := label_ensured hs hl
    exact ⟨h₁, h₂⟩
  exact ⟨fun i h => (key i h).1, fun i h => (key i h).2⟩

end Enacted

end

end Ern.ControlFlow
