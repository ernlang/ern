import Ern.ControlFlow.Origin
import Ern.ControlFlow.Static
import Ern.ControlFlow.Total

/-!
# The judgment of a source on its designated plan (B3.1.1, B3.6, B3.7)

* `Rules.on`: the contracts name the positions of the base plan (B3.1.1); the judgment reads them at the positions of the
  designated plan;
* `Rules.Declares`: the data that the judgment reads are guaranteed by the contracts;
* `Judged`: the static judgment of a source is that of its designated plan. No other plan is considered (B3.1.1, B3.7.1);
* `judge`: the verdict, which is computed, with the unmet obligations or the formation error.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-- The data of the base plan at the positions of a designated plan (B3.1.1): an operation keeps its own, and an inserted end
has none. -/
def Rules.on (Γ : Decls) (G : Rules) (d : Plan Θ X) : Rules :=
  let at_ := fun {α : Type} (f : Nat → α) (z : α) (i : Nat) => (((d.trace 0)[i]?).join).elim z f
  { G with
    route := at_ Γ.route [], domain := at_ G.domain false, out := at_ G.out [], args := at_ G.args [],
    truth := at_ G.truth 0, real := at_ G.real false, ended := at_ G.ended false, settles := at_ G.settles none }

/-- An operation of the designated plan that keeps a position is that of the base plan at this position, and the judgment reads
for it the data of this position (B3.1.1, B3.2.2). -/
theorem Rules.on_kept {Γ : Decls} {G : Rules} {b d : Plan Θ X} (h : Designated Γ b d) {i j : Nat} {o : Head Θ X}
    (ht : (d.trace 0)[i]? = some (some j)) (ho : d.heads[i]? = some (some o)) :
    b.heads[j]? = some (some o) ∧ (G.on Γ d).route i = Γ.route j ∧ (G.on Γ d).domain i = G.domain j ∧
      (G.on Γ d).out i = G.out j ∧ (G.on Γ d).args i = G.args j ∧ (G.on Γ d).real i = G.real j ∧
      (G.on Γ d).ended i = G.ended j ∧ (G.on Γ d).settles i = G.settles j := by
  have hk := (d.trace_heads 0 (shared_designated h)) i j o ht ho
  rw [erase_designated h] at hk
  exact ⟨by simpa using hk, by simp [Rules.on, ht], by simp [Rules.on, ht], by simp [Rules.on, ht],
    by simp [Rules.on, ht], by simp [Rules.on, ht], by simp [Rules.on, ht], by simp [Rules.on, ht]⟩

/-- The value `v` belongs to the type `t` (B1.4.6–8; S1 §66.3): the declaration says so, or it is valid on a leaf of this type. -/
def Rules.Belongs (Θ : Contracts) (G : Rules) (t v : Nat) : Prop := G.valid t v = true ∨ ∃ l, Θ.ty l = t ∧ Θ.Valid l v

/-- The values `vs` belong to the types `ts`, in this order. -/
def Rules.AllOf (Θ : Contracts) (G : Rules) : List Nat → List Nat → Prop
  | [], [] => True
  | t :: ts, v :: vs => G.Belongs Θ t v ∧ G.AllOf Θ ts vs
  | _, _ => False

/-- What the judgment reads of the contracts for the plan `d` is what the contracts `Θ` guarantee (B1.1.6, B3.6.1): independent
guarantees of type, of termination and of the provider, to establish for each `G`. The scalars `vs` are the operands in the
order of the request. The class and the pinning of a leaf (`atomic`, `shared`, `sized`, `fixed`), a real dependency (`real`), an
ended pinning obligation (`ended`) and the facts `entry` are not in it: they need the identities of an execution. -/
structure Rules.Declares (Θ : Contracts) (G : Rules) (d : Plan Θ X) : Prop where
  /-- A value of a type is valid on each leaf of this type (B1.4.6–8; S1 §66.3). -/
  valid : ∀ l v, G.valid (Θ.ty l) v = true → Θ.Valid l v
  /-- A place whose contents owe nothing may end at every boundary (B2.3.2, B3.7.3). -/
  ends : ∀ pt q ls k, (∀ x ∈ ls, ∀ v, x.2 = some v → G.owes (Θ.ty x.1) v = false) → Θ.EndAdmissible pt (.place q ls) k
  /-- An authority held by a frame has no duty of its own (B3.7.3). -/
  releases : ∀ pt a k, Θ.EndAdmissible pt (.authority a) k
  /-- A type with a content that owes is declared so (B3.6.1). -/
  mayOwe : ∀ t v, G.owes t v = true → G.mayOwe t = true
  /-- The passive representation of an authority is valid on the leaves declared to store one (B1.1.5; S1 §65). -/
  stores : ∀ l a, G.stores (Θ.ty l) = true → Θ.Valid l (Θ.repr a)
  /-- This representation owes nothing on the leaves declared so (B3.7.3). -/
  quiet : ∀ l a, G.quiet (Θ.ty l) = true → G.owes (Θ.ty l) (Θ.repr a) = false
  /-- The units of the provider can be released by their roots (S1 §70.2). -/
  freeable : G.freeable = true → ∀ p a, Θ.ks.toK.Deallocable p ∧ Θ.ks.toK.FreeCompat p a
  /-- The local operations are in their contract, with results of the declared types (B1.4.1). -/
  value : ∀ i τ v, d.headAt i = some (.value τ v) → G.domain i = true → Θ.LocalOK τ v
  pure : ∀ i f args vs, d.headAt i = some (.pure f args) → G.domain i = true → G.AllOf Θ (G.args i) vs →
    let as := vs.map fun v => LVal.data [v]
    Θ.pureDom f as ∧ Θ.LocalOK (Θ.pureTy f) (Θ.pureFn f as) ∧
      ∃ rs, Θ.pureFn f as = .data rs ∧ G.AllOf Θ (G.out i) rs
  /-- An RMW and a CAS are in their contract, and an RMW keeps the validity of the content (B1.4.6–8). -/
  rmw : ∀ i a o f args vs, d.headAt i = some (.rmw a o f args) → G.domain i = true → G.AllOf Θ (G.args i) vs →
    let as := vs.map fun v => LVal.data [v]
    Θ.modDom f as ∧ ∀ l v, Θ.Valid l v → Θ.Valid l (Θ.modFn f as v) ∧
      ∃ rs, Θ.modRes f as v (Θ.modFn f as v) = .data rs ∧ G.AllOf Θ (G.out i) rs
  cas : ∀ i a s f c e n v, d.headAt i = some (.cas a s f c e n) → G.domain i = true → G.AllOf Θ (G.args i) [v] →
    Θ.cmpDom c v

/-- The static judgment of a source (B3.6, B3.7): it holds of the designated plan of its base plan. -/
def Judged (Γ : Decls) (G : Rules) (b : Plan Θ X) : Prop := ∃ d, Designated Γ b d ∧ Static Γ (G.on Γ d) d

/-- The verdict on a source: a formation error, or the obligations of the designated plan that are not guaranteed. -/
def judge (Γ : Decls) (G : Rules) (n : Nat) (b : Plan Θ X) : Option (Except Cause (List (Node × Clause))) :=
  match designate Γ n b with
  | some (.ok d) => (d.check Γ (G.on Γ d) n).map .ok
  | some (.error c) => some (.error c)
  | none => none

variable {Γ : Decls} {G : Rules} {b : Plan Θ X}

/-- The judgment bears on the only designated plan (B3.1.1): a legal plan with other placements gives no verdict. -/
theorem judged_iff {d : Plan Θ X} (h : Designated Γ b d) : Judged Γ G b ↔ Static Γ (G.on Γ d) d :=
  ⟨fun ⟨_, h', hs⟩ => designated_unique h' h ▸ hs, fun hs => ⟨d, h, hs⟩⟩

/-- **The computed verdict is the judgment** (B3.6.5–6): it accepts exactly when the static judgment of the designated plan
holds. The other verdicts are refusals of the judgment. -/
theorem judge_iff {n : Nat} {r : Except Cause (List (Node × Clause))} (h : judge Γ G n b = some r) :
    r = .ok [] ↔ Judged Γ G b := by
  unfold judge at h
  split at h
  · rename_i d hd
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [judged_iff (((designate_iff hd).1 d).1 rfl), ← Plan.check_iff hl]
    exact ⟨fun e => by injection e, congrArg _⟩
  · rename_i c hd
    cases h
    obtain ⟨c', hc⟩ := (designate_iff hd).2.1 ⟨c, rfl⟩
    exact ⟨fun e => (nomatch e), fun ⟨d, hd, _⟩ => absurd hc (hd.1 c')⟩
  · cases h

/-- The verdict on a source from its designated plan and the obligations that this plan leaves. -/
theorem judge_of {n : Nat} {d : Plan Θ X} {l : List (Node × Clause)} (hd : designate Γ n b = some (.ok d))
    (hl : d.check Γ (G.on Γ d) n = some l) : judge Γ G n b = some (.ok l) := by
  unfold judge; rw [hd]; show Option.map _ _ = _; rw [hl]; rfl

/-- Every source has a verdict (B3.6.5). -/
theorem judge_total (Γ : Decls) (G : Rules) (b : Plan Θ X) : ∃ n r, judge Γ G n b = some r := by
  obtain ⟨n, r, h⟩ := designate_total Γ b
  rcases r with c | d
  · exact ⟨n, .error c, by unfold judge; rw [h]⟩
  · obtain ⟨m, l, hl⟩ := d.check_total Γ (G.on Γ d)
    exact ⟨max n m, .ok l, by
      unfold judge
      rw [designate_mono (Nat.le_max_left ..) h]
      exact congrArg (Option.map _) (Plan.check_mono hl (Nat.le_max_right ..))⟩

end Ern.ControlFlow
