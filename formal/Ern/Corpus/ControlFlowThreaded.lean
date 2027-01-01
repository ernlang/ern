import Ern.Corpus.ControlFlowWoven

/-!
# Control flow corpus: the execution of a plan on roles beside other contexts (test module)

As `ControlFlowActed`, for a context that has neighbours (B7.1): the data say which created contexts it has, what each one has received, and what its end leaves; a created context that has not been awaited can have ended or not, so each request is followed in every case.

* `next_beside`: what a request on roles leaves of the rest of the state;
* `Pass`, `Loom`: the data; `Stands`: the states that they stand for;
* `Loom.act`, `Loom.send`, `Loom.await`: a request, a launch and an awaiting on the data.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-! ## What a request leaves around it -/

/-- What a request on roles leaves: no frame nor context changes, no storage ends, what is no role is the same, and each new active authority is a role. -/
structure Beside (p : Pat) (α π : Nat → Nat) (p' : Pat) (α' : Nat → Nat) (d : Demand Θf) (s s' : Shared) : Prop where
  stays : ¬ d.Pops ∧ (∀ u b, d ≠ .free u b) ∧ s'.S.P.length = s.S.P.length ∧ s'.S.C = s.S.C
  fresh : ∀ b, s.S.A.length ≤ b → s'.S.flat.Active b → ∃ j, p'.Inner j ∧ p.A.length ≤ j ∧ b = α' j
  above : ∀ j < p'.A.length, p.A.length ≤ j → s.S.A.length ≤ α' j
  spares : Spares p α π s s'
  clean : Clean s.S → Clean s'.S

section
variable {K : Known} {p : Pat} {V : List (Option Nat)} {α α' π ν : Nat → Nat} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

theorem clean_same (hu : ∀ q, st.S.flat.Usable q → st'.S.flat.Usable q) (hP : st'.S.P.length = st.S.P.length) (hD : ∀ r, ∀ x ∈ st'.S.D r, x ∈ st.S.D r) (h : Clean st.S) : Clean st'.S := fun r hr hn =>
  List.eq_nil_iff_forall_not_mem.2 fun x hx => by have := hD r x hx; rw [h r (hP ▸ hr) fun hu' => hn (hu r hu')] at this; cases this

theorem next_beside (h : Here p α π st c) {d : Demand Θf} {R : Move} (hn : next K p V d = some R) (hg : if d.grows then α' p.A.length + 1 = st'.S.A.length else st'.S.A.length = st.S.A.length)
    (hs : Succ c (d.on ⟨α, π, ν⟩) st o w st') : Beside p α π R.p α' (d.on ⟨α, π, ν⟩) st st' := by
  obtain ⟨z₁, z₂⟩ := next_sizes hn
  obtain ⟨z₃, z₄⟩ := succ_sizes hn hs
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have quiet : d.grows = false → (∀ b, st.S.A.length ≤ b → st'.S.flat.Active b → ∃ j, R.p.Inner j ∧ p.A.length ≤ j ∧ b = α' j) ∧ ∀ j < R.p.A.length, p.A.length ≤ j → st.S.A.length ≤ α' j := fun e => by
    rw [e] at z₂ z₄
    simp at z₂ z₄
    exact ⟨fun b hb ⟨y, hy, _⟩ => absurd (lt_of_getElem? (show st'.S.A[b]? = some y from hy)) (by omega), fun j h₁ h₂ => by omega⟩
  have same : ∀ {t : S3}, st'.S = st.S.set t → t.P = st.S.P → t.dead = st.S.dead → ∀ q, st.S.flat.Usable q → st'.S.flat.Usable q := fun e h₁ h₂ q hq => by
    rw [e]; exact (S3.Usable.congr (s := st.S.flat) (s' := (st.S.set _).flat) h₁ rfl h₂).2 hq
  cases d with
  | pure f vs =>
    have hv : st'.V = st.V := hs.2.2.2.1
    have hS : st'.S = st.S := hS
    obtain ⟨q₁, q₂⟩ := quiet rfl
    exact ⟨⟨id, nofun, z₃, by rw [hS]⟩, q₁, q₂, ⟨fun b y hy _ => ⟨y, by rw [hS]; exact hy, rfl, fun _ => rfl⟩, fun _ _ => by rw [hS], fun r _ _ => by rw [hS]; exact ⟨rfl, rfl, rfl, congrFun hv r⟩, by rw [hS]⟩, fun hc => by rw [hS]; exact hc⟩
  | readV i q =>
    have hv : st'.V = st.V := hs.2.2.2.1
    have hS : st'.S = st.S := hS
    obtain ⟨q₁, q₂⟩ := quiet rfl
    exact ⟨⟨id, nofun, z₃, by rw [hS]⟩, q₁, q₂, ⟨fun b y hy _ => ⟨y, by rw [hS]; exact hy, rfl, fun _ => rfl⟩, fun _ _ => by rw [hS], fun r _ _ => by rw [hS]; exact ⟨rfl, rfl, rfl, congrFun hv r⟩, by rw [hS]⟩, fun hc => by rw [hS]; exact hc⟩
  | follow i q s =>
    have hv : st'.V = st.V := hs.2.2.2.1
    have hS : st'.S = st.S := hS
    obtain ⟨q₁, q₂⟩ := quiet rfl
    exact ⟨⟨id, nofun, z₃, by rw [hS]⟩, q₁, q₂, ⟨fun b y hy _ => ⟨y, by rw [hS]; exact hy, rfl, fun _ => rfl⟩, fun _ _ => by rw [hS], fun r _ _ => by rw [hS]; exact ⟨rfl, rfl, rfl, congrFun hv r⟩, by rw [hS]⟩, fun hc => by rw [hS]; exact hc⟩
  | write i q vs =>
    match vs with
    | [] | _ :: _ :: _ => cases hn
    | [v] =>
      simp only [next] at hn
      split at hn
      · rename_i hp
        cases hn
        obtain ⟨q₁, q₂⟩ := quiet rfl
        have hS : st'.S = st.S.set (write3Eff (st.S.view c) (region st.S (π q))) := hS
        exact ⟨⟨id, nofun, z₃, by rw [hS]; rfl⟩, q₁, q₂, h.write_spares hp.1.2.1 hp.1.2.2.2.1 hs, clean_same (same hS rfl rfl) z₃ fun r x hx => by rw [hS] at hx; exact hx⟩
      · cases hn
  | derive i q m =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      cases hn
      have hS : st'.S = st.S.set (deriveEff (st.S.view c) (α i) (region st.S (π q)) m) := hS
      have hg : α' p.A.length + 1 = st'.S.A.length := hg
      have z₄ : st'.S.A.length = st.S.A.length + 1 := z₄
      refine ⟨⟨id, nofun, z₃, by rw [hS]; rfl⟩, fun b hb ⟨y, hy, _⟩ => ?_, fun j h₁ h₂ => ?_, derive_spares hs, clean_same (same hS rfl rfl) z₃ fun r x hx => by rw [hS] at hx; exact hx⟩
      · have := lt_of_getElem? (show st'.S.A[b]? = some y from hy)
        exact ⟨p.A.length, ⟨Nat.le_trans hp.1.1 (Nat.le_of_lt hp.1.2), by simp [Pat.derive]⟩, Nat.le_refl _, by omega⟩
      · have : j = p.A.length := by simp [Pat.derive] at h₁; omega
        rw [this]; omega
    · cases hn
  | release i =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      cases hn
      obtain ⟨q₁, q₂⟩ := quiet rfl
      have hS : st'.S = st.S.set (releaseEff (st.S.view c) (α i)) := hS
      have ha : p.s.Active i := by
        obtain ⟨hi, -, hm, -⟩ := hp
        obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
        rw [hy] at hm; exact ⟨y, hy, hm.1⟩
      refine ⟨⟨id, nofun, z₃, by rw [hS]; rfl⟩, q₁, q₂, h.release_spares hp.1 ha hs, clean_same (same hS (by unfold releaseEff; split <;> rfl) (by unfold releaseEff; split <;> rfl)) z₃ fun r x hx => ?_⟩
      rw [hS] at hx
      have hx : x ∈ (releaseEff (st.S.view c) (α i)).D r := hx
      unfold releaseEff at hx
      split at hx
      · dsimp only at hx; split at hx
        · exact (List.mem_filter.1 hx).1
        · exact hx
      · exact hx
    · cases hn
  | install x i q =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      cases hn
      obtain ⟨q₁, q₂⟩ := quiet rfl
      have hS : st'.S = st.S.set (storeEff (st.S.view c) (α x) (π q)) := hS
      have hus := same hS (by unfold storeEff; split <;> rfl) (by unfold storeEff; split <;> rfl)
      refine ⟨⟨id, nofun, z₃, by rw [hS]; rfl⟩, q₁, q₂, h.stow_spares hp.1.1 hp.1.2.2.2.1 hs, fun hc r hr hu => ?_⟩
      have hne : r ≠ π q := fun e => by
        have hq := hp.1.2.2.2.1
        have hpre := (kout_ok hs.1 hs.2.2.1).1
        exact hu (hus r (by rw [e]; exact (usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F (live_top h.live)).1 hpre.usable))
      have hD : st'.S.D r = st.S.D r := by
        rw [hS]; show (storeEff (st.S.view c) (α x) (π q)).D r = _
        unfold storeEff; split
        · exact ite_eq_right hne
        · rfl
      rw [hD]; exact hc r (z₃ ▸ hr) fun hu' => hu (hus r hu')
    · cases hn
  | transfer i a j b =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      obtain ⟨hp, -, hbare, -⟩ := hp
      cases hn
      obtain ⟨q₁, q₂⟩ := quiet rfl
      have hk := h.kernel
      have hf := h.fit
      have hw : WF3 st.S.flat := hk.1.1.2
      have hS : st'.S = st.S.set (transferEff (st.S.view c) (π a) (π b)) := hS
      obtain ⟨⟨ha, hb, hua, hub⟩, -⟩ := id hp
      refine ⟨⟨id, nofun, z₃, by rw [hS]; rfl⟩, q₁, q₂, h.shift_spares hp hbare hs, fun hc r hr hu => ?_⟩
      have husf : ∀ q, st.S.flat.Usable q → st'.S.flat.Usable q := fun q hq => by
        have hno : ¬ OwnedIn st.S.P (π a) q := fun ho => by
          obtain ⟨k, hk', rfl, ho'⟩ := hf.ownedIn hk ha hq ho
          cases ho' with
          | direct k₁ k₂ k₃ => exact hbare k hk' _ k₁ (by rw [k₂]; exact k₃)
          | step k₁ k₂ k₃ =>
            have : ∀ {u}, OwnedIn p.P a u → False := fun hu' => by
              induction hu' with
              | direct m₁ m₂ m₃ => exact hbare _ (lt_of_getElem? m₁) _ m₁ (by rw [m₂]; exact m₃)
              | step _ _ _ ih => exact ih
            exact this k₃
        rw [hS]; exact usable_stays (s := st.S.flat) (src := π a) (dst := π b) hq hno
      have hun : ¬ st.S.flat.Usable r := fun hu' => hu (husf r hu')
      refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
      obtain ⟨-, hx | ⟨t, ht, hct, -⟩⟩ := ((succ_transfer hk hs).2.2.2 r x).1 hx
      · rw [hc r (z₃ ▸ hr) hun] at hx; cases hx
      · have hpb : partOf st.S.P r (π b) := corr_partOf (s := st.S.flat) hw (hf.lenP b hb) _ _ _ (Nat.lt_succ_self _) hct
        exact hun (usable_of_partOf hw _ r (π b) (Nat.lt_succ_self _) hpb (hf.usable h.live hub))
    · cases hn
  | _ => cases hn

end

/-! ## The data of a context that has created others -/

/-- A created context, for its creator: the contract of its task, the roles of the creator for those of the contract, the codes of the creator for those of the contract, and whether the creator has awaited it. -/
structure Kid where
  K : Errand
  ia : List Nat := []
  iq : List Nat := []
  codes : List (Nat × Nat) := []
  met : Bool := false

namespace Kid
variable (kd : Kid)

/-- The code of the creator for a code of the contract. -/
def code (v : Nat) : Nat := if v < 50 then v else (kd.codes.lookup v).getD 0

/-- The roles that have been yielded. -/
def received : List Nat := (kd.K.t.lent kd.K.sig).map (kd.ia.getD · 0)

/-- The places that the created context can change. -/
def reach : List Nat := kd.K.eff.map (kd.iq.getD · 0)

/-- What the end of the created context leaves at the place `k` of the creator, if this is one that it can change. -/
def leaves (k : Nat) : Option (Option Nat) := (kd.K.eff.find? fun t => decide (kd.iq.getD t 0 = k)).map fun t => (kd.K.V'.getD t none).map kd.code

theorem leaves_none {k : Nat} (h : kd.leaves k = none) : k ∉ kd.reach := fun hm => by
  obtain ⟨t, ht, e⟩ := List.mem_map.1 hm
  exact List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) t ht (decide_eq_true e)

theorem leaves_some {k : Nat} {v : Option Nat} (h : kd.leaves k = some v) : ∃ t ∈ kd.K.eff, kd.iq.getD t 0 = k ∧ v = (kd.K.V'.getD t none).map kd.code := by
  obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 h
  exact ⟨t, List.mem_of_find?_eq_some ht, by simpa using List.find?_some ht, e.symm⟩

end Kid

/-- The data of an activation at a point: the pattern, the contents, the bindings and the created contexts. The roles that a created context has received are active, and the contents that it can change are unknown, as long as it has not been awaited. -/
structure Pass where
  p : Pat
  V : List (Option Nat)
  env : Names
  kids : List Kid := []

/-- The content of the place `k` if the created contexts `E` have ended. -/
def Pass.content (R : Pass) (E : Nat → Bool) (k : Nat) : Option Nat := match R.kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none with
  | some v => v
  | none => R.V.getD k none

/-- The contents if the created contexts `E` have ended. -/
def Pass.fills (R : Pass) (E : Nat → Bool) : List (Option Nat) := (List.range R.p.P.length).map (R.content E)

/-- The sets of contexts among the first `n` ones. -/
def endings : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | n + 1 => (endings n).flatMap fun E => [E, fun j => decide (j = n) || E j]

theorem mem_endings : ∀ {n : Nat} {E : Nat → Bool}, (∀ j, n ≤ j → E j = false) → E ∈ endings n
  | 0, E, h => List.mem_singleton.2 (funext fun j => h j (Nat.zero_le _))
  | n + 1, E, h => by
    refine List.mem_flatMap.2 ⟨fun j => decide (j ≠ n) && E j, mem_endings fun j hj => ?_, ?_⟩
    · by_cases e : j = n
      · simp [e]
      · simp [h j (by omega)]
    · cases hn : E n with
      | false =>
        refine List.mem_cons.2 (.inl (funext fun j => ?_))
        by_cases e : j = n
        · subst e; simp [hn]
        · simp [e]
      | true =>
        refine List.mem_cons.2 (.inr (List.mem_singleton.2 (funext fun j => ?_)))
        by_cases e : j = n
        · subst e; simp [hn]
        · simp [e]

/-- The sets of contexts that can have ended: those whose end has been observed are in each of them. -/
def Pass.endings (R : Pass) : List (Nat → Bool) := (Roles.endings R.kids.length).filter fun E => R.kids.zipIdx.all fun x => !x.1.met || E x.2

theorem Pass.mem_endings {R : Pass} {E : Nat → Bool} (h : ∀ j, R.kids.length ≤ j → E j = false) (hm : ∀ j kd, R.kids[j]? = some kd → kd.met = true → E j = true) : E ∈ R.endings :=
  List.mem_filter.2 ⟨Roles.mem_endings h, List.all_eq_true.2 fun ⟨kd, j⟩ hx => by
    have hx := List.mem_zipIdx_iff_getElem?.1 hx
    cases hk : kd.met with
    | false => rfl
    | true => simp [hm j kd hx hk]⟩

/-- What is fixed for an activation: the literals of its code, what it has received if it is a created context, the contracts of the tasks that it can start, and the roles that each site gives. -/
structure Loom (Φ : List Nat) where
  K : Known := {}
  /-- The roles below `n` can be literals of the code. -/
  n : Nat
  /-- The activation is that of a created context: the places of its frame are the roles from `first` on. -/
  sent : Bool := false
  first : Nat := 0
  L : List Nat := []
  Y : List Nat := []
  errands : Nat → Option Errand := fun _ => none
  hints : List Hint := []
  /-- The authorities that the code respects: that of the status of the entry (B4.6.2; B5.9.1). -/
  dest : List Nat := []
  /-- The deferred actions of the code (B2.7.1), each with its declaration, by their sites. -/
  acts : List (ActDecl × Plan (Θo Φ) Empty) := []
  /-- The places whose leaves are `Atomic` (S2 C35). -/
  flags : List Nat := []
  /-- The names of the providers of an access that the frame reaches through storages, from the access itself (B3.2.2). -/
  via : List (Nat × List Nat) := []

/-- The first created context is the context 1. -/
def kidOf (n : Nat) : Nat := n + 1

/-- The place `k` is initialized, with an unknown content. -/
def Pass.unknown (R : Pass) (k : Nat) : Prop := k < R.p.P.length ∧ R.p.s.I k = .init ∧ R.V.getD k none = none

instance decThreadedUnknown (R : Pass) (k : Nat) : Decidable (R.unknown k) := by unfold Pass.unknown; infer_instance

/-- The created context cannot change the place `k`, or it has been awaited. -/
def Kid.spares (kd : Kid) (k : Nat) : Prop := kd.met = false → kd.leaves k = none

instance decThreadedSpares (kd : Kid) (k : Nat) : Decidable (kd.spares k) := by unfold Kid.spares; infer_instance

/-- What the `j`-th created context has received is of the pattern; and what it can change, if it has not been awaited, is initialized, with an unknown content, and no other one can change it. -/
def Pass.leftTo (R : Pass) (j : Nat) (kd : Kid) : Prop := (∀ i ∈ kd.received, i < R.p.A.length) ∧ (kd.met = false → ∀ k ∈ kd.reach, R.unknown k ∧ ∀ j' < R.kids.length, j' ≠ j → ∀ kd' ∈ R.kids[j']?, kd'.spares k)

instance decThreadedLeftTo (R : Pass) (j : Nat) (kd : Kid) : Decidable (R.leftTo j kd) := by unfold Pass.leftTo; infer_instance

def Pass.guarded (R : Pass) : Prop := ∀ j < R.kids.length, ∀ kd ∈ R.kids[j]?, R.leftTo j kd

instance decThreadedGuarded (R : Pass) : Decidable R.guarded := by unfold Pass.guarded; infer_instance

/-- The role `i`, whose holder is `h`, is one that its created context has received, if it is a yielded one. -/
def Pass.sentTo (R : Pass) (i : Nat) : Holder → Prop
  | .frame (n + 2) => ∃ kd ∈ R.kids[n]?, i ∈ kd.received
  | _ => True

instance decThreadedSentTo (R : Pass) (i : Nat) (h : Holder) : Decidable (R.sentTo i h) := by unfold Pass.sentTo; split <;> infer_instance

/-- Each yielded role is one that its created context has received. -/
def Pass.yields (R : Pass) : Prop := ∀ i < R.p.A.length, R.p.ext ≤ i → ∀ y ∈ R.p.A[i]?, y.active = true → R.sentTo i y.holder

instance decThreadedYields (R : Pass) : Decidable R.yields := by unfold Pass.yields; infer_instance

/-- The holder is a frame of a created context. -/
def _root_.Ern.MemoryModel.Access.Holder.sent : Holder → Bool
  | .frame (_ + 2) => true
  | _ => false

/-- No active role is held by a created context. -/
def Pat.unyielded (p : Pat) : Prop := ∀ y ∈ p.A, y.active = true → y.holder.sent = false

instance decThreadedUnyielded (p : Pat) : Decidable p.unyielded := by unfold Pat.unyielded; infer_instance

/-- Such a pattern does not change when created contexts end. -/
theorem Pat.unyielded.quit {p : Pat} (h : p.unyielded) (E : Nat → Bool) : p.quit E = p := by
  have : (p.A.map fun y => y.quit E) = p.A := (List.map_congr_left fun y hy => by
    unfold Authority.quit
    split
    · rename_i n hh
      split
      · cases ya : y.active with
        | false => obtain ⟨_, _, _, _, a⟩ := y; cases (show a = false from ya); rfl
        | true => have := h y hy ya; rw [hh] at this; cases this
      · rfl
    · rfl).trans (List.map_id' _)
  show { p with A := p.A.map fun y => y.quit E } = p
  rw [this]

/-- The `Atomic` places that the activation has received are initialized: another context can store there (S2 C39). -/
def Pat.lit (p : Pat) (l : List Nat) : Prop := ∀ k < p.P.length, p.s.pframe k ≠ some 1 → ∀ t ∈ footprint p.P k, t ∈ l → p.s.I t = .init

instance decThreadedLit (p : Pat) (l : List Nat) : Decidable (p.lit l) := by unfold Pat.lit; infer_instance

/-- **The data go through what the other contexts do** (B7.1): for a creator, whatever its created contexts are doing; for a created context, all what it uses is covered by its own rights. -/
def Loom.settled {Φ : List Nat} (G : Loom Φ) (R : Pass) : Prop := ((∀ k < R.p.P.length, R.p.s.pframe k = some 1 → G.first ≤ k) ∧ R.p.lit G.flags) ∧ if G.sent then R.kids = [] ∧ R.p.settled 0 ∧ R.p.unyielded ∧ R.p.nest = false ∧ ∀ k < R.p.P.length, R.p.s.pframe k = some 1 → ∃ t ∈ footprint R.p.P k, t < R.p.P.length ∧ R.p.guards t
  else (∀ E ∈ R.endings, (R.p.quit E).settled R.kids.length) ∧ R.guarded ∧ R.yields

instance decThreadedSettled (G : Loom Φ) (R : Pass) : Decidable (G.settled R) := by unfold Loom.settled; infer_instance

/-! ## The states that the data stand for -/

/-- What is fixed around an activation: its context, the contracts of the tasks, the created contexts, and the frames of its context, if they are known. -/
structure Ground (Φ : List Nat) where
  ctx : Nat
  tasks : Nat → Option (Task (Θo Φ) Empty) := fun _ => none
  cast : Nat → Option TaskUse := fun _ => none
  frame : Option (Nat × List Nat) := none
  /-- The places below `old` were there before the context. -/
  old : Nat := 0
  /-- The places of the base (S1 §37), which the frame 0 owns. -/
  based : List Nat := []
  /-- The base owns no place: the program has no static. -/
  bare : Bool := false

/-- No place is one of the base (S1 §37), and new frames are not the frame 0. -/
def Baseless (S : SC) : Prop := 0 < S.nF ∧ ∀ (r : Nat) (z : Place), S.P[r]? = some z → z.owner ≠ .frame 0

/-- Each step keeps this: a new place is of a new frame, or of a place. -/
theorem Baseless.next {Θ : Contracts} {s s' : Shared} {b : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (h : Baseless s.S) (hs : Succ b d s o w s') : Baseless s'.S := by
  refine ⟨Nat.lt_of_lt_of_le h.1 (lrun_counted (succ_trace hs).restricted.run).1.frames, ?_⟩
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have h₂ := h.2
  have moved : ∀ {S : SC} {c src dst : Nat}, (∀ (r : Nat) (z : Place), S.P[r]? = some z → z.owner ≠ .frame 0) → ∀ (r : Nat) (z : Place), (transferEff (S.view c) src dst).P[r]? = some z → z.owner ≠ .frame 0 := fun {S c src dst} h r z hz e => by
    rw [transfer_P_get] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    have h₀ := h r z₀ hz₀
    split at e
    · cases ho : z₀.owner with
      | frame f => exact h₀ (by dsimp only at e; rw [ho] at e ⊢; exact e)
      | place t => dsimp only at e; rw [ho] at e; cases e
    · exact h₀ e
  have shaped : ∀ {hd : Holder} {sh : List (Option Nat × Option Nat × Nat)}, hd ≠ .frame 0 → ∀ (r : Nat) (z : Place), (shapeP s.S.P hd sh)[r]? = some z → z.owner ≠ .frame 0 := fun {hd sh} hh r z hz => by
    unfold shapeP at hz
    rcases Nat.lt_or_ge r s.S.P.length with hr | hr
    · rw [List.getElem?_append_left hr] at hz; exact h₂ r z hz
    · rw [List.getElem?_append_right hr, List.getElem?_map] at hz
      obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hz
      show shapeOwner _ _ _ ≠ _
      unfold shapeOwner
      split
      · nofun
      · exact hh
  have hnf : Holder.frame s.S.nF ≠ .frame 0 := fun e => by have := Holder.frame.inj e; have := h.1; omega
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, s'.S = enterEffC s.S b ps ls → ∀ (r : Nat) (z : Place), s'.S.P[r]? = some z → z.owner ≠ .frame 0 := fun e r z hz => by rw [e] at hz; exact shaped hnf r z hz
  intro r z hz
  cases d with
  | launch ps s₀ vs =>
    rw [hS] at hz
    have made : ∀ (ps : List Nat) (r : Nat) (z : Place), (spawnEff s.S b ps (s₀.at s.S.P.length)).P[r]? = some z → z.owner ≠ .frame 0 := fun ps r z hz => shaped hnf r z hz
    have sent : ∀ (vs : List (Nat × Nat)) (T : SC), (∀ (r : Nat) (z : Place), T.P[r]? = some z → z.owner ≠ .frame 0) → ∀ (r : Nat) (z : Place), (transfersEff b T vs).P[r]? = some z → z.owner ≠ .frame 0 := by
      intro vs
      induction vs with
      | nil => exact fun _ h => h
      | cons v vs ih => exact fun T hT => ih (transferEffC T b v.1 v.2) fun r z hz => moved (S := T) (c := b) hT r z hz
    have hz : (launchEff s.S b ps (s₀.at s.S.P.length) (boards s.S vs)).P[r]? = some z := hz
    cases hv : boards s.S vs with
    | nil => rw [hv] at hz; exact made ps r z hz
    | cons v vs' => rw [hv] at hz; exact sent (v :: vs') (spawnCreate s.S b (s₀.at s.S.P.length)) (made []) r z hz
  | transfer a src a' dst => rw [hS] at hz; exact moved h₂ r z hz
  | alloc pr ow s₀ => rw [hS] at hz; exact shaped (hd := .place ow) (fun e => by cases e) r z hz
  | bootEnter ps ls₀ => exact entered hS r z hz
  | enter ps s₀ => exact entered hS r z hz
  | release a => rw [hS] at hz; have hz : (releaseEff (s.S.view b) a).P[r]? = some z := hz; unfold releaseEff at hz; split at hz <;> exact h₂ r z hz
  | install x a p => rw [hS] at hz; have hz : (storeEff (s.S.view b) x p).P[r]? = some z := hz; unfold storeEff at hz; split at hz <;> exact h₂ r z hz
  | cas a p sc fl q e n => rw [hS] at hz; cases o <;> first | exact h₂ r z hz | (rename_i b'; cases b' <;> exact h₂ r z hz)
  | mutex op =>
    rw [hS] at hz
    cases op with
    | create | recover => exact h₂ r z hz
    | acquire m s₀ =>
      simp only [effS] at hz
      split at hz <;> exact h₂ r z hz
    | unlock m g => have hz : (releaseEff (s.S.view b) g.1).P[r]? = some z := hz; unfold releaseEff at hz; split at hz <;> exact h₂ r z hz
  | _ => rw [hS] at hz; exact h₂ r z hz

/-- The places that are fixed around the activation are there. -/
def Ground.Rooted {Φ : List Nat} (U : Ground Φ) (S : SC) : Prop := U.old ≤ S.P.length ∧ (∀ q ∈ U.based, ∃ z, S.P[q]? = some z ∧ z.owner = .frame 0) ∧ (∀ l ∈ Φ, l < S.P.length) ∧ (U.bare = true → Baseless S)

theorem Ground.Rooted.next {Φ : List Nat} {U : Ground Φ} {Θ : Contracts} {s s' : Shared} {b : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (h : U.Rooted s.S) (hs : Succ b d s o w s') : U.Rooted s'.S :=
  ⟨Nat.le_trans h.1 (succ_extends hs).len, fun q hq => let ⟨z, hz, hf⟩ := h.2.1 q hq; ⟨z, succ_framed hs hz hf, hf⟩, fun l hl => Nat.lt_of_lt_of_le (h.2.2.1 l hl) (succ_extends hs).len, fun e => (h.2.2.2 e).next hs⟩

/-- The use `u` of a contract is the one that the data say: the same places, the same contents, and the same yielded authorities. -/
structure Linked (kd : Kid) (r : Sense) (α : Nat → Nat) (u : TaskUse) : Prop where
  places : ∀ t ∈ kd.K.eff, (kd.K.sense u.args u.before).q t = r.q (kd.iq.getD t 0)
  codes : ∀ t ∈ kd.K.eff, ∀ v, kd.K.V'.getD t none = some v → (kd.K.sense u.args u.before).v v = r.v (kd.code v)
  auths : u.args.lent kd.K.sig = kd.received.map α

/-- The `j`-th created context is the use of its contract that the terms give, and `E` says if it has ended. -/
structure Employed {Φ : List Nat} (U : Ground Φ) (r : Sense) (α : Nat → Nat) (E : Nat → Bool) (s : Shared) (j : Nat) (kd : Kid) (u : TaskUse) : Prop where
  cast : U.cast (kidOf j) = some u
  ctx : u.before.S.C.length = kidOf j
  task : U.tasks u.fn = some (kd.K.task Φ)
  linked : Linked kd r α u
  known : lifeOf s.S (kidOf j) ≠ none
  ended : E j = true ↔ lifeOf s.S (kidOf j) = some .done
  met : kd.met = true → E j = true

/-- **What the data `R` stand for**, for the interpretation `r` of the roles that the code names, where the created contexts `E` have ended. -/
structure Stands {Φ : List Nat} (G : Loom Φ) (U : Ground Φ) (r : Sense) (R : Pass) (E : Nat → Bool) (α : Nat → Nat) (pt : Point) : Prop where
  pay : pt.pay = none
  lits : (∀ i < G.n, α i = r.a i) ∧ G.n ≤ R.p.A.length
  among : Among (R.p.quit E) α r.q kidOf pt.st U.ctx
  contents : Contents R.p r.q r.v (R.fills E) pt.st
  env : ∀ x, pt.env x = (look R.env x).map (LVal.on ⟨α, r.q, r.v⟩)
  inside : ∀ t ∈ R.env, inside R.p.A.length t.2 = true
  few : ∀ j, R.kids.length ≤ j → E j = false
  kids : ∀ (j : Nat) (kd : Kid), R.kids[j]? = some kd → ∃ u, Employed U r α E pt.st j kd u
  count : G.sent = false → pt.st.S.C.length = 1 + R.kids.length ∧ U.ctx = 0
  lone : ∀ l ∈ U.frame, pt.st.S.stk U.ctx = l.1 :: l.2
  /-- For a creator the roles have the order of their identities. -/
  mono : G.sent = false → ∀ i j, i < j → j < R.p.A.length → α i < α j
  grown : U.Rooted pt.st.S

/-- The contexts that have ended are among those that the data allow. -/
theorem Stands.ending {Φ : List Nat} {G : Loom Φ} {U : Ground Φ} {r : Sense} {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {pt : Point} (h : Stands G U r R E α pt) : E ∈ R.endings :=
  Pass.mem_endings h.few fun j kd hj hm => let ⟨_, hu⟩ := h.kids j kd hj; hu.met hm

section
variable {Φ : List Nat} {G : Loom Φ} {U : Ground Φ} {r : Sense} {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {env : Env} {pay : Option LVal} {s s' : Shared} {V V' : Content} {b : Nat} {d : Demand (Θo Φ)} {o : Obs} {w : Edge × Option LVal}

theorem Pass.fills_at {k : Nat} (hk : k < R.p.P.length) : (R.fills E).getD k none = R.content E k := getD_range hk

theorem findSome_congr {A B : Type} {f g : A → Option B} : ∀ {l : List A}, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: l, h => by rw [List.findSome?_cons, List.findSome?_cons, h x (List.mem_cons_self ..), findSome_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A content that no created context can change is the one of the data. -/
theorem Pass.content_free {k : Nat} (h : ∀ (j : Nat) (kd : Kid), R.kids[j]? = some kd → kd.met = false → E j = true → kd.leaves k = none) : R.content E k = R.V.getD k none := by
  unfold Pass.content
  have : (R.kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none) = none := List.findSome?_eq_none_iff.2 fun x hx => by
    obtain ⟨kd, j⟩ := x
    have hj := List.mem_zipIdx_iff_getElem?.1 hx
    dsimp only
    split
    · rename_i hc; exact h j kd hj hc.1 hc.2
    · rfl
  rw [this]

/-- The content that the end of the `j`-th created context leaves, if no other one can change it. -/
theorem Pass.content_left {k j : Nat} {kd : Kid} {v : Option Nat} (hj : R.kids[j]? = some kd) (hm : kd.met = false) (hE : E j = true) (hv : kd.leaves k = some v) (ho : ∀ (j' : Nat) (kd' : Kid), R.kids[j']? = some kd' → j' ≠ j → kd'.met = false → kd'.leaves k = none) : R.content E k = v := by
  unfold Pass.content
  have : (R.kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none) = some v := by
    cases hf : R.kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none with
    | none =>
      have := List.findSome?_eq_none_iff.1 hf (kd, j) (List.mem_zipIdx_iff_getElem?.2 hj)
      dsimp only at this
      rw [ite_eq_left ⟨hm, hE⟩, hv] at this; cases this
    | some v' =>
      obtain ⟨x, hx, e⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨kd', j'⟩ := x
      have hj' : R.kids[j']? = some kd' := List.mem_zipIdx_iff_getElem?.1 hx
      dsimp only at e
      split at e
      · rename_i hc
        by_cases hjj : j' = j
        · subst hjj; cases hj.symm.trans hj'; rw [← e, hv]
        · rw [ho j' kd' hj' hjj hc.1] at e; cases e
      · cases e
  rw [this]

/-- The overlays `V` and `V'` of the states before and after a step, for a program without library entry. -/
structure Overlaid (Φ : List Nat) (s s' : Shared) (V V' : Content) : Prop where
  old : Overlay Φ s V
  new : Overlay Φ s' V'
  same : ∀ l ∈ Φ, SameHold s.S s'.S l → V' l = V l
  stored : StoredInv (Θo Φ) s ∧ StoredInv (Θo Φ) s'
  held : HeldAtLeaf s'.S
  lib : s.L = ⟨[], []⟩

/-- A content of the state is the one of the overlay. -/
theorem Overlay.known (h : Overlay Φ s V) (hs : StoredInv (Θo Φ) s) {l v : Nat} (e : s.V l = some v) : V l = some v := (h.same l fun hl => by rw [atomic_silent hs hl] at e; cases e).trans e

/-- **The data of a creator go through a step of a created context** that satisfies the guarantee of its contract (B7.1): it goes on, or it has ended and what it leaves is that of its contract. -/
theorem Stands.creator (h : Stands G U r R E α ⟨env, pay, s.over V⟩) (hq : ∀ k, r.q k ∈ Φ ↔ k ∈ G.flags) (hG : G.sent = false) (hset : G.settled R) (ho : Overlaid Φ s s' V V') (hs : Succ b d s o w s') (hb : b ≠ 0) (hi' : IdsBound s'.S)
    (hT : ∃ a u K, a ≠ 0 ∧ s.S.Live a ∧ U.cast a = some u ∧ U.tasks u.fn = some K ∧ K.gives (K.Lam u) u.creator u.args u.before s s') : ∃ E', Stands G U r R E' α ⟨env, pay, s'.over V'⟩ := by
  obtain ⟨a, u, K, ha0, hla, hu, hK, hg⟩ := hT
  unfold Loom.settled at hset
  rw [ite_eq_right (by rw [hG]; exact Bool.false_ne_true)] at hset
  obtain ⟨⟨-, hflag⟩, hset, hguard, hyield⟩ := hset
  obtain ⟨hcnt, hc0⟩ := h.count hG
  have hcnt : s.S.C.length = 1 + R.kids.length := hcnt
  have hal : a < s.S.C.length := lifeOf_ne_none.1 (by rw [live_iff_life.1 hla]; nofun)
  obtain ⟨j, rfl⟩ : ∃ j, a = kidOf j := ⟨a - 1, by unfold kidOf; omega⟩
  have hj : j < R.kids.length := by unfold kidOf at hal; omega
  obtain ⟨kd, hkd⟩ : ∃ kd, R.kids[j]? = some kd := ⟨_, List.getElem?_eq_getElem hj⟩
  obtain ⟨u', hem⟩ := h.kids j kd hkd
  cases hu.symm.trans hem.cast
  cases hK.symm.trans hem.task
  have hEj : E j = false := by
    cases e : E j with
    | false => rfl
    | true => exact absurd hla (not_live_of_done (hem.ended.1 e))
  have hmet : kd.met = false := by
    cases e : kd.met with
    | false => rfl
    | true => rw [hem.met e] at hEj; cases hEj
  obtain ⟨hA, hlen, hend⟩ : kd.K.Gives (kd.K.sense u.args u.before) u.args u.before s s' := hg
  rw [hem.ctx] at hA hend
  have hLq : kd.K.eff.map (kd.K.sense u.args u.before).q = kd.reach.map r.q := by
    unfold Kid.reach; rw [List.map_map]; exact List.map_congr_left fun t ht => hem.linked.places t ht
  rw [hLq, hem.linked.auths] at hA
  have hf : Fit (R.p.quit E) α r.q s.S U.ctx := h.among.here.fit
  have hinj : ∀ {k k'}, k < R.p.P.length → k' < R.p.P.length → r.q k = r.q k' → k = k' := fun h₁ h₂ e => hf.injP _ h₁ _ h₂ e
  have hreach : ∀ k < R.p.P.length, r.q k ∈ kd.reach.map r.q → k ∈ kd.reach ∧ R.unknown k ∧ ∀ (j' : Nat) (kd' : Kid), R.kids[j']? = some kd' → j' ≠ j → kd'.met = false → kd'.leaves k = none := fun k hk hm => by
    obtain ⟨k', hk', e⟩ := List.mem_map.1 hm
    obtain ⟨g₁, g₂⟩ := (hguard j hj kd hkd).2 hmet k' hk'
    cases hinj hk g₁.1 e.symm
    exact ⟨hk', g₁, fun j' kd' hj' hne => g₂ j' (lt_of_getElem? hj') hne kd' hj'⟩
  let E₁ : Nat → Bool := fun n => decide (kidOf n = kidOf j ∧ lifeOf s'.S (kidOf j) = some .done)
  have hE₁ : ∀ n, E₁ n = true ↔ kidOf n = kidOf j ∧ lifeOf s'.S (kidOf j) = some .done := fun n => decide_eq_true_iff
  obtain ⟨hstep, hcont⟩ := h.among.step ho.old ho.new ho.same ho.stored ho.held ho.lib (fun k hk hne t ht hF => hflag k hk (fun e => hne ((S3.pframe_congr (s := R.p.s) (s' := (R.p.quit E).s) rfl k).trans e)) t ht ((hq t).1 hF)) (hset E (h.ending)) hs (by rw [hc0]; exact Ne.symm hb) (by rw [hc0]; exact Ne.symm ha0) hi' hA (fun k hk hm _ => (hreach k hk hm).2.1.2.1) (fun i y n hi hy ya hh hn => by
    rw [Pat.quit_get] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨-, -, -, q₄, q₅⟩ := quit_same y₀ E
    have := hyield i (lt_of_getElem? hy₀) hi y₀ hy₀ (q₅ ya)
    rw [q₄] at hh
    rw [hh] at this
    obtain ⟨kd', hkd', hm⟩ := this
    have : n = j := by unfold kidOf at hn; omega
    subst this
    cases hkd.symm.trans hkd'
    exact List.mem_map_of_mem hm) hE₁
  rw [Pat.quit_quit] at hstep
  refine ⟨fun n => E n || E₁ n, h.pay, h.lits, hstep, fun k hk hlf => ?_, h.env, h.inside, fun n hn => ?_, fun j' kd' hj' => ?_, fun _ => ⟨hlen.trans hcnt, hc0⟩, fun f hf' => ?_, h.mono, Ground.Rooted.next (s := s) (s' := s') h.grown hs⟩
  · -- the contents
    have h₀ := h.contents k hk hlf
    rw [Pass.fills_at hk] at h₀ ⊢
    by_cases hm : r.q k ∈ kd.reach.map r.q
    · obtain ⟨m₁, m₂, m₃⟩ := hreach k hk hm
      have before : R.content E k = none := by
        rw [Pass.content_free fun j' kd' hj' hm' hE' => ?_, m₂.2.2]
        by_cases e : j' = j
        · subst e; rw [hEj] at hE'; cases hE'
        · exact m₃ j' kd' hj' e hm'
      rw [before] at h₀
      have hn49 : V' (r.q k) ≠ some 49 := by
        rcases hcont k hk hlf with ⟨hp, -⟩ | hv
        · -- the guarantee gives no due end to it
          by_cases hF : r.q k ∈ Φ
          · exact ho.new.mild _ hF
          · rw [ho.new.same _ hF]
            have hno : ¬ Ours s.S (kidOf j) (.place (r.q k)) := fun ⟨f, hf', e⟩ => by
              obtain ⟨g, hg, e'⟩ := h.among.homes hk hp
              rw [show s.S.flat.pframe (r.q k) = some g from e'] at e
              cases e
              refine absurd (ReparentAux.stk_unique h.among.here.kernel.1.1.1.nodup hf' (show f ∈ s.S.stk U.ctx from hg)) ?_
              rw [hc0]; exact ha0
            refine ((hA.cells _ (hf.lenP k hk) hno).2.2 ((hf.leaf hk).2 hlf)).2.1 ?_
            rw [← ho.old.same _ hF]; exact h₀
        · rw [hv]; exact h₀
      cases hd : lifeOf s'.S (kidOf j) with
      | none => 
        have : R.content (fun n => E n || E₁ n) k = none := by
          rw [Pass.content_free fun j' kd' hj' hm' hE' => ?_, m₂.2.2]
          by_cases e : j' = j
          · subst e
            rw [hEj, Bool.false_or] at hE'
            have := ((hE₁ _).1 hE').2; rw [hd] at this; cases this
          · exact m₃ j' kd' hj' e hm'
        rw [this]; exact hn49
      | some l =>
        cases l with
        | live =>
          have : R.content (fun n => E n || E₁ n) k = none := by
            rw [Pass.content_free fun j' kd' hj' hm' hE' => ?_, m₂.2.2]
            by_cases e : j' = j
            · subst e
              rw [hEj, Bool.false_or] at hE'
              have := ((hE₁ _).1 hE').2; rw [hd] at this; cases this
            · exact m₃ j' kd' hj' e hm'
          rw [this]; exact hn49
        | done =>
          have hEj' : (E j || E₁ j) = true := by rw [hEj, Bool.false_or]; exact (hE₁ j).2 ⟨rfl, hd⟩
          cases hlv : kd.leaves k with
          | none => exact absurd m₁ (kd.leaves_none hlv)
          | some v =>
            rw [Pass.content_left (E := fun n => E n || E₁ n) hkd hmet hEj' hlv m₃]
            obtain ⟨t, ht, e₁, e₂⟩ := kd.leaves_some hlv
            have hl := hend hd t ht
            cases hv : kd.K.V'.getD t none with
            | none => rw [hv] at e₂; subst e₂; exact hn49
            | some x =>
              rw [hv] at e₂ hl
              subst e₂
              refine ho.new.known ho.stored.2 ?_
              rw [← hem.linked.codes t ht x hv, ← e₁, ← hem.linked.places t ht]; exact hl
    · have hv : V' (r.q k) = V (r.q k) := (hcont k hk hlf).resolve_left fun h => hm h.2
      have : R.content (fun n => E n || E₁ n) k = R.content E k := by
        unfold Pass.content
        have : ∀ x ∈ R.kids.zipIdx, (if x.1.met = false ∧ (E x.2 || E₁ x.2) = true then x.1.leaves k else none) = if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none := fun x hx => by
          obtain ⟨kd', j'⟩ := x
          have hj' : R.kids[j']? = some kd' := List.mem_zipIdx_iff_getElem?.1 hx
          dsimp only
          by_cases e : j' = j
          · subst e
            cases hkd.symm.trans hj'
            have : kd.leaves k = none := by
              cases hlv : kd.leaves k with
              | none => rfl
              | some v => obtain ⟨t, ht, e₁, -⟩ := kd.leaves_some hlv; exact absurd (List.mem_map_of_mem (e₁ ▸ List.mem_map_of_mem ht)) hm
            rw [this]; split <;> split <;> rfl
          · have : E₁ j' = false := by
              cases hh : E₁ j' with
              | false => rfl
              | true => have := ((hE₁ _).1 hh).1; unfold kidOf at this; omega
            rw [this, Bool.or_false]
        rw [findSome_congr this]
      rw [this]
      show match R.content E k with | some v => V' (r.q k) = some (r.v v) | none => V' (r.q k) ≠ some 49
      rw [hv]; exact h₀
  · have : E₁ n = false := by
      cases hh : E₁ n with
      | false => rfl
      | true => have := ((hE₁ _).1 hh).1; unfold kidOf at this; omega
    rw [h.few n hn, this]; rfl
  · obtain ⟨u', hem'⟩ := h.kids j' kd' hj'
    refine ⟨u', hem'.cast, hem'.ctx, hem'.task, hem'.linked, ?_, ?_, fun e => by rw [hem'.met e]; rfl⟩
    · by_cases e : j' = j
      · subst e
        have := lifeOf_ne_none.1 hem'.known
        exact lifeOf_ne_none.2 (by show _ < s'.S.C.length; rw [hlen]; exact this)
      · show lifeOf s'.S _ ≠ none; rw [hA.lives (kidOf j') (by unfold kidOf; omega) hem'.known]; exact hem'.known
    · by_cases e : j' = j
      · subst e
        show (E j' || E₁ j') = true ↔ lifeOf s'.S (kidOf j') = _
        rw [hEj, Bool.false_or, hE₁]; exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
      · show (E j' || E₁ j') = true ↔ lifeOf s'.S (kidOf j') = _
        rw [hA.lives (kidOf j') (by unfold kidOf; omega) hem'.known, ← show E j' = true ↔ lifeOf s.S (kidOf j') = _ from hem'.ended]
        have : E₁ j' = false := by
          cases hh : E₁ j' with
          | false => rfl
          | true => have := ((hE₁ _).1 hh).1; unfold kidOf at this; omega
        rw [this, Bool.or_false]
  · have hl := h.lone f hf'
    exact (foreign_stack (st := s) (st' := s') h.among.here.kernel hs (by rw [hc0]; exact Ne.symm hb) (by rw [show s.S.stk U.ctx = _ from hl]; nofun)).trans hl

/-- **The data of a created context go through each step of the others** that touches their own things only (B7.1): it covers itself each storage that it uses. -/
theorem Stands.created (h : Stands G U r R E α ⟨env, pay, s.over V⟩) (hq : ∀ k, r.q k ∈ Φ ↔ k ∈ G.flags) (hG : G.sent = true) (hset : G.settled R) (ho : Overlaid Φ s s' V V') (hs : Succ b d s o w s') (hb : b ≠ U.ctx) (hi' : IdsBound s'.S) (hT : ∃ a L Y, a ≠ U.ctx ∧ Aside a L Y s s') : Stands G U r R E α ⟨env, pay, s'.over V'⟩ := by
  obtain ⟨a, L, Y, ha, hA⟩ := hT
  unfold Loom.settled at hset
  rw [ite_eq_left hG] at hset
  obtain ⟨⟨-, hflag⟩, hk₀, hset, hun, hnn, hcov⟩ := hset
  have hf := h.among.here.fit
  have hk := h.among.here.kernel
  have hE : R.p.quit E = R.p := hun.quit E
  have hAm := h.among
  rw [hE] at hAm
  have home : ∀ k < R.p.P.length, r.q k ∈ L → R.p.s.pframe k ≠ some 1 := fun k hk₁ hL hp => by
    obtain ⟨t, ht, ht', hg⟩ := hcov k hk₁ hp
    have hrt := hA.lents _ hL
    have hF := hk.1.1.1
    exact (hAm.here.capable hset.2.2.2.1 ht' hg).1 (right_excludes hF.nodup hk.1.2.1.1.1 hk.1.1.2 (Ne.symm ha) (hF.nonempty a (SC.live_of_hasRight hrt)) hrt ((hAm.here.fit.region hk hk₁).2 ⟨t, ht, rfl⟩))
  obtain ⟨h₁, h₂⟩ := hAm.step (E := fun n => decide (kidOf n = a ∧ lifeOf s'.S a = some .done)) ho.old ho.new ho.same ho.stored ho.held ho.lib (fun k hk hne t ht hF => hflag k hk hne t ht ((hq t).1 hF)) hset hs (Ne.symm hb) (Ne.symm ha) hi' hA (fun k hk₁ hL hp => absurd (hp.resolve_right fun e => by rw [hnn] at e; cases e) (home k hk₁ hL))
    (fun i y n hi hy ya hh _ => by have := hun y (List.mem_of_getElem? hy) ya; rw [hh] at this; cases this) fun n => decide_eq_true_iff
  rw [hun.quit] at h₁
  refine ⟨h.pay, h.lits, by rw [hE]; exact h₁, fun k hk₁ hlf => ?_, h.env, h.inside, h.few, fun j kd hj => (by rw [hk₀] at hj; cases hj), fun e => (by rw [hG] at e; cases e), fun f hf' => ?_, h.mono, Ground.Rooted.next (s := s) (s' := s') h.grown hs⟩
  · rcases h₂ k hk₁ hlf with ⟨g₁, g₂⟩ | e
    · exact absurd (g₁.resolve_right fun e => by rw [hnn] at e; cases e) (home k hk₁ g₂)
    · have := h.contents k hk₁ hlf
      show match (R.fills E).getD k none with
        | some v => V' (r.q k) = some (r.v v)
        | none => V' (r.q k) ≠ some 49
      rw [e]; exact this
  · have hl := h.lone f hf'
    exact (foreign_stack (st := s) (st' := s') hk hs (Ne.symm hb) (by rw [show s.S.stk U.ctx = _ from hl]; nofun)).trans hl

end

end Ern.Corpus.ControlFlow.Roles
