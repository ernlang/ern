import Ern.ControlFlow.Projection
import Ern.ControlFlow.Residue
import Ern.ConcurrencyModel.Capability

/-!
# The discipline of the requests (B7.2, B7.21, B7.22, B7.33)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.2.1–3, B7.21, B7.22 and B7.33. These checks are not preconditions of the kernel: a request that fails one of them can be legal, and is not a rejection (`Legal`). The judgment asks for them apart, in every context.

* `Routed`, `Available`: the anchors that a context can attach (P4): the authorities that it reaches from its live frames, suspended or not, by one provider for each whole holder; and the origin that an O7 has actually put in the place of one of
  them, for an occurrence that the context keeps, with the actual substitutions that have followed;
* `Trailed`, `Unlent`: the storage that follows a moved value, and the absence of any derivative of another context on it (R1-M);
* `Crew.Lending`: the checks of a creation: R1-M at the start of each transfer and after the yields, the entry needs of the created context (R1-A.1), and the parameters whose end it promises (R1-A.2);
* `ConfinedOnce`: at most one context has a present capability on a `Confined` leaf;
* `Crew.Orderly`, `Crew.Governed`: the discipline of one request, after the operations that the context has done, and of a whole history.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The anchors that a context can attach (B7.2.1) -/

/-- The authority is reached by the context `c` from its live frames (B7.2.1, P4; S2 C43): it is active, it is the `guarded` of no live entry, and it is held by a frame of the stack of `c`, a suspended one included, or by a place that one authority so reached covers whole. Its own effective
mode is not read: a route that a descendant suspends for a time is one. -/
inductive Routed (S : SC) (reg : SyncReg) (c : Nat) : Nat → Prop where
  | base {a f : Nat} {y : Authority} : NotGuarded S reg a → S.A[a]? = some y → y.active = true → y.holder = .frame f → f ∈ S.stk c → Routed S reg c a
  | held {a p b : Nat} {y : Authority} : NotGuarded S reg a → S.A[a]? = some y → y.active = true → y.holder = .place p → Routed S reg c b → (∀ l ∈ footprint S.P p, l ∈ S.flat.afp b) → Routed S reg c a

/-- One step of `Routed` (decision procedure for B7.2.1). -/
def routedR (S : SC) (reg : SyncReg) (c : Nat) (E : Nat → Bool) (a : Nat) : Bool :=
  decide (NotGuarded S reg a) && match S.A[a]? with
  | some y => y.active && match y.holder with
    | .frame f => decide (f ∈ S.stk c)
    | .place p => (List.range S.A.length).any fun b => decide (∀ l ∈ footprint S.P p, l ∈ S.flat.afp b) && E b
  | none => false

theorem routedR_rule (S : SC) (reg : SyncReg) (c : Nat) : KRule S.A.length (routedR S reg c) where
  mono p q hpq a h := by
    unfold routedR at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    split at h2
    · simp only [Bool.and_eq_true] at h2 ⊢
      refine ⟨h2.1, ?_⟩; split at h2
      · simpa using h2.2
      · simp only [Bool.and_eq_true, List.any_eq_true] at h2 ⊢
        obtain ⟨b, hb, hc, he⟩ := h2.2
        exact ⟨b, hb, hc, hpq b he⟩
    · exact h2
  bound p a h := by
    unfold routedR at h
    simp only [Bool.and_eq_true] at h
    have h2 := h.2
    split at h2
    · exact lt_of_getElem? ‹_›
    · cases h2
  loc p q hpq a := by
    unfold routedR; congr 1; split
    · congr 1; split
      · rfl
      · exact any_congr' fun b hb => by rw [hpq b (List.mem_range.1 hb)]
    · rfl

theorem routed_of_kiter (S : SC) (reg : SyncReg) (c : Nat) : ∀ k a, kiter (routedR S reg c) k a = true → Routed S reg c a
  | 0, _, h => by simp [kiter] at h
  | k + 1, a, h => by
    simp only [kiter, routedR, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hg, h⟩ := h
    split at h
    · rename_i y hy
      simp only [Bool.and_eq_true] at h
      obtain ⟨ha, h⟩ := h
      split at h
      · rename_i f hf; exact .base hg hy ha hf (by simpa using h)
      · rename_i p hp
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨b, -, hc, hb⟩ := h
        exact .held hg hy ha hp (routed_of_kiter S reg c k b hb) hc
    · cases h

theorem routedR_base {S : SC} {reg : SyncReg} {c a f : Nat} {E : Nat → Bool} {y : Authority} (hg : NotGuarded S reg a) (hy : S.A[a]? = some y) (ha : y.active = true) (hf : y.holder = .frame f) (hin : f ∈ S.stk c) : routedR S reg c E a = true := by
  simp only [routedR, hy, ha, hf, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hg, hin⟩

theorem routedR_held {S : SC} {reg : SyncReg} {c a p b : Nat} {E : Nat → Bool} {y : Authority} (hg : NotGuarded S reg a) (hy : S.A[a]? = some y) (ha : y.active = true) (hp : y.holder = .place p) (hb : b < S.A.length) (hc : ∀ l ∈ footprint S.P p, l ∈ S.flat.afp b)
    (hE : E b = true) : routedR S reg c E a = true := by
  simp only [routedR, hy, ha, hp, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  exact ⟨hg, b, hb, hc, hE⟩

theorem routed_iff {S : SC} {reg : SyncReg} {c a : Nat} : Routed S reg c a ↔ kiter (routedR S reg c) (S.A.length + 1) a = true := by
  refine ⟨fun h => ?_, routed_of_kiter S reg c _ a⟩
  induction h with
  | base hg hy ha hf hin => exact routedR_base hg hy ha hf hin
  | held hg hy ha hp _ hc ih =>
    rw [← kiter_fix (routedR_rule S reg c)]
    exact routedR_held hg hy ha hp (kiter_bound (routedR_rule S reg c) _ _ ih) hc ih

instance (S : SC) (reg : SyncReg) (c a : Nat) : Decidable (Routed S reg c a) := decidable_of_iff _ routed_iff.symm

theorem Routed.active {S : SC} {reg : SyncReg} {c a : Nat} (h : Routed S reg c a) : S.flat.Active a := by
  cases h with
  | base _ hy ha => exact ⟨_, hy, ha⟩
  | held _ hy ha => exact ⟨_, hy, ha⟩

/-- **An authority that is attributed to a context is one that it reaches** (B7.2.1; S2 C43): the provider of each holder is one authority, whose effective mode is present on the whole holder, so it covers it. The converse fails for a suspended route. -/
theorem routed_of_capAttr {S : SC} {reg : SyncReg} {c a : Nat} {m : Mode} (h : CapAttr S reg c a m) : Routed S reg c a := by
  induction h with
  | base hg hy ha _ hf hin => exact .base hg hy ha hf hin
  | held hg hy ha _ hp _ hc ih =>
    refine .held hg hy ha hp ih fun l hl => ?_
    have := hc l hl
    unfold effective at this
    split at this
    · rename_i x hx
      split at this
      · rename_i h; unfold S3.afp; rw [hx]; exact h.2
      · exact this.elim
    · exact this.elim

/-- **The operation is an end of a frame of `c` that puts `x₁` in the place of `x₀`** (B7.2.1; S1 §73.4): `x₀` ends with this very operation, `x₁` is its first surviving origin, and the substitution is that of an occurrence that `c` keeps: the origin of an authority that it still reaches, or an anchor of a place of one of its frames. -/
def Rec.Substitutes (c : Nat) (y : Rec Θ X) (x₀ x₁ : Nat) : Prop :=
  y.ownOp c = true ∧ y.Pops ∧ y.pre.S.flat.Active x₀ ∧ ¬ y.post.S.flat.Active x₀ ∧ Renewed y.pre y.post x₀ x₁ ∧
    ((∃ a, Routed y.post.S y.post.L.reg c a ∧ y.pre.S.flat.org a = some x₀ ∧ y.post.S.flat.org a = some x₁) ∨
      ∃ q f, y.post.S.flat.Usable q ∧ y.post.S.flat.pframe q = some f ∧ f ∈ y.post.S.stk c ∧ x₀ ∈ y.pre.S.D q ∧ x₁ ∈ y.post.S.D q)

/-- What has become of the anchor `x₁` since the state `S₀` (B7.2.1, "then its actual later substitutions"; S1 §73.4): the first authority of its chain that is still active in `S`. No surviving origin is skipped. -/
def Since (S₀ S : SC) (x₁ x : Nat) : Prop := (x₁ :: S₀.flat.ancs x₁).find? (fun z => decide (S.flat.Active z)) = some x

instance (S₀ S : SC) (x₁ x : Nat) : Decidable (Since S₀ S x₁ x) := by unfold Since; infer_instance

/-- **The anchor `x` is available to the context `c`** in the state `st`, after its own operations `h` (B7.2.1, P4; B3.2.2): it reaches it; or one of its own ends of a frame has put it, for an occurrence that it keeps, in the place of an anchor that was available there. Neither the history alone, nor a known identity, nor a
climb through the origins gives one. -/
inductive Available (c : Nat) : Past Θ X → Shared → Nat → Prop where
  | routed {h : Past Θ X} {st : Shared} {x : Nat} : Routed st.S st.L.reg c x → Available c h st x
  | replaced {h₀ h₁ : Past Θ X} {y : Rec Θ X} {st : Shared} {x₀ x₁ x : Nat} : Available c h₀ y.pre x₀ → y.Substitutes c x₀ x₁ → Since y.post.S st.S x₁ x → Available c (h₀ ++ y :: h₁) st x

/-- An available anchor is active (S1 §64.2). -/
theorem Available.active {c : Nat} {h : Past Θ X} {st : Shared} {x : Nat} (hx : Available c h st x) : st.S.flat.Active x := by
  cases hx with
  | routed h => exact h.active
  | replaced _ _ hs => exact of_decide_eq_true (List.find?_some (p := fun z => decide (st.S.flat.Active z)) hs)

/-- More operations before keep an anchor available: the evidence is that of actual operations (B4.3: those of an invocation are operations of its callers). -/
theorem Available.after {c : Nat} {h : Past Θ X} {st : Shared} {x : Nat} (hx : Available c h st x) (h' : Past Θ X) : Available c (h' ++ h) st x := by
  induction hx with
  | routed h => exact .routed h
  | replaced _ hs hc ih => rw [← List.append_assoc]; exact .replaced ih hs hc

/-! ## The storage that follows a moved value (B7.33, R1-M) -/

/-- The authority `x` reaches the storage that follows the value of `src` (B7.33): its footprint has a leaf of what the parts of `src` own, directly or not; or its actual chain of origins reaches a root authority of this storage, which one of its owners holds, whatever its footprint. What a container of `src` owns does not follow. -/
def Trailed (S : SC) (src x : Nat) : Prop := (∃ l ∈ S.flat.afp x, OwnedIn S.P src l) ∨
  ∃ w ∈ S.flat.ancs x, OptP (S.A[w]?) (fun z => z.active = true ∧ z.origin = none ∧ ∃ q ∈ List.range S.P.length, z.holder = .place q ∧ (partOf S.P q src ∨ OwnedIn S.P src q)) False

instance (S : SC) (src x : Nat) : Decidable (Trailed S src x) := by unfold Trailed; infer_instance

/-- An active derivative that a frame of the stack `F` holds (B7.33). -/
def Withheld (S : SC) (F : List Nat) (x : Nat) : Prop := OptP (S.A[x]?) (fun y => y.active = true ∧ y.origin ≠ none ∧ ∃ f ∈ F, y.holder = .frame f) False

instance (S : SC) (F : List Nat) (x : Nat) : Decidable (Withheld S F x) := by unfold Withheld; infer_instance

/-- The live frames of the other contexts, suspended ones included. -/
def foreignFrames (S : SC) (c : Nat) : List Nat := S.frames.filter fun f => decide (f ∉ S.stk c)

/-- The move from `src` to `dst` stays in the frame of the source, or goes to an ancestor of it (B7.33; S2 C3). -/
def Homeward (S : SC) (src dst : Nat) : Prop := OptP (S.flat.pframe src) (fun f => OptP (S.flat.pframe dst) (fun g => S.ancestorC g f) False) False

instance (S : SC) (src dst : Nat) : Decidable (Homeward S src dst) := by unfold Homeward; infer_instance

/-- **No frame of another context keeps a derivative on the storage that follows the value of `src`** (B7.33, R1-M). -/
def Unlent (S : SC) (c src : Nat) : Prop := ∀ x ∈ List.range S.A.length, Withheld S (foreignFrames S c) x → ¬ Trailed S src x

instance (S : SC) (c src : Nat) : Decidable (Unlent S c src) := by unfold Unlent; infer_instance

/-! ## `Confined` (B7.22; S2 C35, C43, C51.2) -/

/-- At most one context has a present capability on each `Confined` leaf (B7.22; S2 C43), an `Observe` included, the chains through a live `guarded` being excluded by `cap`. -/
def ConfinedOnce (ks : KShared) (st : Shared) : Prop := ∀ l, ks.SharedDiscipline l = some .confined → ∀ c c', cap st.S st.L.reg c l ≠ none → cap st.S st.L.reg c' l ≠ none → c = c'

/-! ## The checks of a creation (B7.2.2–3, B7.33) -/

/-- The states of a creation at the start of each of its transfers, with the pair to transfer (B7.5, phase 2; S2 C5): each one is that which the earlier transfers have left. -/
def transferPoints (c : Nat) : SC → List (Nat × Nat) → List (SC × (Nat × Nat))
  | _, [] => []
  | S, v :: vs => (S, v) :: transferPoints c (transferEffC S c v.1 v.2) vs

namespace Crew
variable (W : Crew Θ X)

/-- **The checks of the creation of a context by `c`** with the yielded authorities `ps`, the frame `s` and the transfers `vs` (B7.2.2, B7.2.3, B7.33), on the state that the creation gives (B7.4):

* `clear`: at the start of each transfer, no frame of another context keeps a derivative on the storage that follows the source (R1-M). The destination frame is new: it is neither that of the source nor one of its ancestors;
* `given`: after the yields, no frame of the creator keeps one on what the created context has received (R1-M);
* `needs`: the created context has the capability of each entry need that the contract of its function declares (R1-A.1);
* `returns`: nothing depends on an authority whose end the contract promises before the C7, from whenever the dependency is (R1-A.2);
* `unmasked`: no frame of the creator keeps a derivative on an old leaf of a source that the created context reaches (R2; B7.3): the witness of such a source is not separate. -/
structure Lending (c : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (st : Shared) : Prop where
  clear : ∀ x ∈ transferPoints c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs), Unlent x.1 c x.2.1
  given : ∀ v ∈ boards st.S vs, ∀ x ∈ List.range (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).A.length,
    Withheld (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) (st.S.stk c) x → ¬ Trailed (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) v.2 x
  needs : ∀ u K, W.cast st.S.C.length = some u → W.tasks u.fn = some K → ∀ n ∈ K.needs (K.Lam u) u.creator u.args u.before,
    Access.Allows (cap (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) st.L.reg st.S.C.length n.1) n.2
  returns : ∀ u K, W.cast st.S.C.length = some u → W.tasks u.fn = some K → ∀ v ∈ u.args.args, v.1 ∈ K.returns → ∀ d ∈ v.2.desig?, ∀ q ∈ List.range st.S.P.length,
    (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).flat.Usable q → d.1 ∉ (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).D q
  unmasked : ∀ v ∈ boards st.S vs, ∀ l ∈ region st.S v.1, Projected st.S ((boards st.S vs).map (·.1)) ps [] l → ∀ x ∈ List.range (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).A.length,
    Withheld (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) (st.S.stk c) x → l ∉ (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).flat.afp x

/-- **The discipline of the request `d` of the context `c`** in the state `st`, after its operations `h` (B7.2, B7.21, B7.33). It is asked beside the legality of the request, and never replaces it:

* an O5 attaches an available anchor (P4);
* an O4 out of the frame of its source, but to an ancestor of it, leaves no derivative of another context on the storage that follows the value (R1-M);
* a creation satisfies `Lending`;
* a recovery ends no recorded acquisition: the grant of the entry, if there is one, is inactive, whatever its footprint (B7.21; S2 C48).

The other requests have no condition but the state after them (`ConfinedOnce`). -/
def Orderly (c : Nat) (h : Past Θ X) (d : Demand Θ) (st : Shared) : Prop := match d with
  | .depend _ _ x => Available c h st x
  | .transfer _ src _ dst => Homeward st.S src dst ∨ Unlent st.S c src
  | .launch ps s vs => W.Lending c ps s vs st
  | .mutex (.recover m) => ∀ i e g, lockAt Θ.L st.S st.L.reg m.2 = some i → st.L.reg[i]? = some e → e.grant = some g → ¬ st.S.flat.Active g
  | _ => True

/-- The request has no discipline of its own (B7.2, B7.21, B7.33). -/
def _root_.Ern.ControlFlow.Demand.Free : Demand Θ → Prop
  | .depend _ _ _ | .transfer _ _ _ _ | .launch _ _ _ | .mutex (.recover _) => False
  | _ => True

theorem orderly_free {W : Crew Θ X} {c : Nat} {h : Past Θ X} {d : Demand Θ} {st : Shared} (hd : d.Free) : W.Orderly c h d st := by
  cases d with
  | mutex o => cases o <;> first | trivial | exact False.elim hd
  | _ => first | trivial | exact False.elim hd

/-- More operations before keep the discipline of a request. -/
theorem Orderly.after {W : Crew Θ X} {c : Nat} {h : Past Θ X} {d : Demand Θ} {st : Shared} (hd : W.Orderly c h d st) (h' : Past Θ X) : W.Orderly c (h' ++ h) d st := by
  cases d with
  | depend => exact Available.after hd h'
  | mutex o => cases o <;> exact hd
  | _ => exact hd

/-- **Each operation of the history has been disciplined** (B7.2; B7.22), in the state where the context has asked for it, after the ones before it; and each has left at most one context with a capability on each `Confined` leaf. -/
def Governed (c : Nat) (h : Past Θ X) : Prop := ∀ h₀ y h₁, h = h₀ ++ y :: h₁ → (∀ d o, y = Rec.of c d o y.pre y.post → W.Orderly c h₀ d y.pre) ∧ ConfinedOnce Θ.ks y.post

theorem governed_nil {W : Crew Θ X} {c : Nat} : W.Governed c [] := fun h₀ y h₁ h => by cases h₀ <;> cases h

theorem governed_append {W : Crew Θ X} {c : Nat} {h h' : Past Θ X} (h₁ : W.Governed c h) (h₂ : W.Governed c h') : W.Governed c (h ++ h') := by
  intro k₀ y k₁ e
  rcases List.append_eq_append_iff.1 e with ⟨a, ha, hb⟩ | ⟨a, ha, hb⟩
  · obtain ⟨g₁, g₂⟩ := h₂ a y k₁ hb
    exact ⟨fun d o hy => by rw [ha]; exact (g₁ d o hy).after h, g₂⟩
  · cases a with
    | nil =>
      obtain ⟨g₁, g₂⟩ := h₂ [] y k₁ hb.symm
      refine ⟨fun d o hy => ?_, g₂⟩
      have := (g₁ d o hy).after k₀
      rwa [List.append_nil] at this
    | cons x a =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hb
      exact h₁ k₀ y a ha

theorem governed_left {W : Crew Θ X} {c : Nat} {h h' : Past Θ X} (hg : W.Governed c (h ++ h')) : W.Governed c h := fun h₀ y h₁ e => hg h₀ y (h₁ ++ h') (by rw [e]; simp)

/-- One more operation. -/
theorem governed_snoc {W : Crew Θ X} {c : Nat} {h : Past Θ X} {y : Rec Θ X} (hg : W.Governed c h) (hy : ∀ d o, y = Rec.of c d o y.pre y.post → W.Orderly c h d y.pre) (hc : ConfinedOnce Θ.ks y.post) : W.Governed c (h ++ [y]) := by
  intro h₀ z h₁ e
  rcases List.eq_nil_or_concat h₁ with rfl | ⟨h₂, z', rfl⟩
  · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
    cases e'; exact ⟨hy, hc⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    exact hg h₀ z h₂ rfl

theorem governed_last {W : Crew Θ X} {c : Nat} {h : Past Θ X} {y : Rec Θ X} (hg : W.Governed c (h ++ [y])) : (∀ d o, y = Rec.of c d o y.pre y.post → W.Orderly c h d y.pre) ∧ ConfinedOnce Θ.ks y.post := hg h y [] rfl

end Crew

end Ern.ControlFlow
