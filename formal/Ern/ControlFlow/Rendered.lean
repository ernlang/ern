import Ern.ControlFlow.Staged

/-!
# The prepared result and its reason (B4.6.1, B5.1.2–3, B5.2.2)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B5.1.2–3. `Renders` is what holds at each configuration of an activation of a function with a channel, from its O6 to the O4 of its delivery, at any depth and whatever the
other contexts do:

* before the boundary of its return, no request names the place `P` of the result (`InBody`);
* then the requests of the return establish `P`: `Known` says what is established, and, once the discriminant has been read, that its name has the content that `P` holds;
* once the return is selected, `Chosen`: every leaf of `P` is `Init`, and the reason is that of the alternative that the content of the discriminant carries; this content is known by the construction, or by the only O9 of the
  discriminant (`discriminates`);
* no step of the closings and of the actions that follow changes it, up to the delivery.

`renders_step`: every transition keeps it, or is the final O4. No verdict, no progress and no success is assumed, and the stability of `P` is a conclusion.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable (T : ResultSlot Θ) (h : Channel) (s : UnitShape)

/-- Every leaf of `P` is `Init` (B4.6.1; B5.2.2). -/
def Whole (st : Shared) : Prop := ∀ i < s.length, s.leaf i = true → st.S.I (T.place + i) = .init

/-- What the requests done of a return have established, with the requests `l` left, under the bindings `env` (B4.6.1; B5.1.3; B5.2.2). The index counts the reads of the discriminant that are done. -/
inductive Known (r : Returning Θ Empty) (st : Shared) : Nat → List (Head Θ Empty × Option Nat) → Env → Prop where
  | asks {done left : List (Head Θ Empty × Option Nat)} {env : Env} : r.asks T = done ++ left → (∀ i < s.length, s.leaf i = true → i ∈ done.flatMap (fun a => Returning.covers T s a.1) → st.S.I (T.place + i) = .init) →
      (∀ x e, r.select = .known x e → (Head.write (T.out h.disc) (.lit (.data [h.code x])), none) ∈ done → st.V (T.place + h.disc) = some (h.code x)) → Known r st 0 (left ++ r.reads T h) env
  | read {t₁ t₂ e e' : Nat} {f : Θ.PureOp} {v : Nat} {env : Env} : r.select = .tagged t₁ t₂ e e' → T.decode = some f → Whole T s st → st.V (T.place + h.disc) = some v → env t₁ = some (.data [v]) →
      Known r st 1 [(.pure f [.var t₁], some t₂)] env
  | decoded {t₁ t₂ e e' : Nat} {f : Θ.PureOp} {v : Nat} {env : Env} : r.select = .tagged t₁ t₂ e e' → T.decode = some f → Whole T s st → st.V (T.place + h.disc) = some v →
      env t₂ = some (Θ.pureFn f [.data [v]]) → Known r st 1 [] env

/-- The return by `w` is selected (B5.1.2–3): `P` is entirely prepared, and the reason of `w` is that of the alternative that the content of its discriminant carries. This content is that of the constructor, and no read was needed, or it is
the one that a single O9 has given: `n` counts the reads. A content that is none of the two codes carries no alternative, and nothing is said of it. -/
structure Chosen (w : Way) (n : Nat) (st : Shared) : Prop where
  target : w.target = T.ret
  whole : Whole T s st
  known : (n = 0 ∧ ∃ x : Alternative, st.V (T.place + h.disc) = some (h.code x) ∧ w.reason = x.reason) ∨
    (n = 1 ∧ ∃ v, st.V (T.place + h.disc) = some v ∧ ∀ x : Alternative, h.Carries v x → w.reason = x.reason)

/-- Where the control is after the boundary of a return, with the requests `l` left (B4.6.1). -/
inductive Establishing (r : Returning Θ Empty) (i : Nat) (J : List (Kont Θ Empty)) : List (Head Θ Empty × Option Nat) → Ctl Θ Empty → Prop where
  | start {l q} : q.cur = .run (Site.line l (r.final T)) → q.kont.map Kont.bare = .scope (r.act T h i) :: J → Establishing r i J l q
  | asking {a l q} : q.cur = .run (.op a.1 a.2 .skip .skip) → q.kont.map Kont.bare = .seq (Site.line l (r.final T)) :: .scope (r.act T h i) :: J → Establishing r i J (a :: l) q
  | passed {l q} : q.cur = .run .skip → q.kont.map Kont.bare = .seq (Site.line l (r.final T)) :: .scope (r.act T h i) :: J → Establishing r i J l q

/-- The control of an activation of a function with a channel, with the number of reads of the discriminant of `P` that it has done, and the way of the return that it has selected, if it has. `Kb` is the delimiter of its
invocation. -/
inductive Standing (Kb : List (Kont Θ Empty)) (st : Shared) : Nat → Option Way → Ctl Θ Empty → Prop where
  | entering {q : Ctl Θ Empty} {p B : Plan Θ Empty} : q.cur = .run (.seq p (.block T.ret none B)) → q.kont.map Kont.bare = Kb → p.Installs T s → Rends T h s (fun _ => False) B → Standing Kb st 0 none q
  | installing {q : Ctl Θ Empty} : Installing T h s Kb q → Standing Kb st 0 none q
  | runs {q : Ctl Θ Empty} : InBody T h s Kb q → Standing Kb st 0 none q
  | fronts {q : Ctl Θ Empty} : Fronts T h s Kb q → Standing Kb st 0 none q
  | establishing {q : Ctl Θ Empty} {r : Returning Θ Empty} {i n : Nat} {J : List (Kont Θ Empty)} {l : List (Head Θ Empty × Option Nat)} : r.Formed T h s → (∀ κ ∈ J, Clears T κ) →
      Establishing T h r i (J ++ .block T.ret none :: Kb) l q → Known T h s r st n l q.env → Standing Kb st n none q
  | selected {q : Ctl Θ Empty} {w : Way} {n : Nat} {J : List (Kont Θ Empty)} : q.cur = .run (.exit w none) → q.kont.map Kont.bare = J ++ .block T.ret none :: Kb → (∀ κ ∈ J, Clears T κ) → Chosen T h s w n st →
      Standing Kb st n (some w) q
  | leaves {q : Ctl Θ Empty} {w : Way} {n : Nat} : Leaves T w Kb q → Chosen T h s w n st → Standing Kb st n (some w) q
  | landed {q : Ctl Θ Empty} {w : Way} {n : Nat} : q.cur = .run .skip → q.kont.map Kont.bare = Kb → Chosen T h s w n st → Standing Kb st n (some w) q

/-- The transition is the O9 of the discriminant of `P`, by the context `c` (B5.1.3). -/
def discriminates (c : Nat) (x : Config (Ctl Θ Empty) × Act Θ Empty) : Bool := match x.2 with
  | .op d (.core (.readV a p)) _ _ _ => decide (d = c ∧ a = T.auth ∧ p = T.place + h.disc)
  | _ => false

/-- The configuration is inside an activation of a function with a channel: `I` is its invocation, above the continuations `K` of its caller, `f` its frame, `n` counts the O9 of the discriminant that it has done, and `δ` is the way of the return that it has selected. No control names `P`
but through the heads of the returns. -/
structure Renders (P : Program Θ Empty) (c : Nat) (I : Invocation) (K : List (Kont Θ Empty)) (B : List Nat) (n : Nat) (δ : Option Way) (σ : Config (Ctl Θ Empty)) : Prop where
  live : ControlLive σ
  kernel : KInvCA σ.st.S
  staged : Staged T s I.frame σ.st.S
  childless : Childless σ.st.S T.auth
  pos : ∃ q, σ.Q c = some q ∧ q.phase.User ∧ σ.st.S.stk c = q.calls ++ B ∧ (∃ N, q.kont = N ++ .frame I :: K) ∧ (∃ v, q.Inside (T.hide s σ.st.S) (T.own s v) (.frame I :: K)) ∧
    Standing T h s ((Kont.frame I :: K).map Kont.bare) σ.st n δ q
  others : OthersIn (T.hide s σ.st.S) c σ
  status : ∀ t, P.status = some t → t.p < T.place ∧ t.d < T.place

end

/-! ## The request of a control of the body -/

section
variable {T : ResultSlot Θ} {h : Channel} {s : UnitShape} {P : Program Θ Empty} {m : Mach}

/-- The operands of the active head designate no element of `P`. -/
def Ctl.AsideOps (T : ResultSlot Θ) (s : UnitShape) (q : Ctl Θ Empty) : Prop := ∀ hd x p r, q.cur = .run (.op hd x p r) → ∀ o ∈ hd.opds, ∀ k < s.length, o ≠ T.out k

theorem over_marked {O : Own} {o : Opd} : ∀ {N M : List (Kont Θ Empty)} {κ : Kont Θ Empty}, κ.Apart → ¬ (O.over (N ++ κ :: M)).op o
  | [], _, κ, hκ => by cases κ <;> first | exact hκ.elim | exact id
  | κ' :: N, M, κ, hκ => by
    have ih := over_marked (O := O) (o := o) (N := N) (M := M) hκ
    cases κ' <;> first | exact ih | exact id

/-- Without deferred action nor open call, an activation evaluates with what it owns. -/
theorem over_clear {O : Own} : ∀ {M : List (Kont Θ Empty)}, (∀ κ ∈ M, ¬ κ.Apart) → O.over M = O
  | [], _ => rfl
  | κ :: M, h => by
    have ih := over_clear (O := O) (M := M) fun κ hκ => h κ (.tail _ hκ)
    cases κ <;> first | exact ih | exact absurd trivial (h _ (.head _))

theorem apart_bare {κ : Kont Θ Empty} : κ.bare.Apart ↔ κ.Apart := by cases κ <;> exact Iff.rfl

/-- A control of the body names shown identities only, in every request but those of a return (B4.6.1): it is at none of them, or its operands are apart, or it evaluates an action or a callee. -/
theorem asks_aside {R : IdSet} {v : Env} {K : List (Kont Θ Empty)} {q : Ctl Θ Empty} (hu : q.phase.User) (hin : q.Inside R (T.own s v) K) (hK : K ≠ [])
    (ha : q.AsideOps T s ∨ ∃ N κ M, κ.Apart ∧ q.kont.map Kont.bare = N ++ κ :: (M ++ K.map Kont.bare)) {d : Demand Θ} (hr : request P q = some (.core d)) :
    d.Inside R ∨ Crosses K q := by
  rcases hin.request hu hr with ⟨d', hd, h | ⟨_, _, _, -, -, h, -⟩ | ⟨M₀, K', hd', x, alt, fail, hk, hb, hc, ho, ⟨o, ho', hop⟩, -⟩⟩ | ⟨hx, -⟩ | ⟨t, ht, -⟩
  · cases hd; exact .inl h
  · exact h.elim
  · exfalso
    rcases ha with ha | ⟨N, κ, M, hκ, hk'⟩
    · obtain ⟨k, hk, rfl⟩ := over_op hop
      exact ha _ _ _ _ hc _ ho' k hk rfl
    · have h₁ : M₀.map Kont.bare = N ++ κ :: M := by
        rw [hk, List.map_append, hb, show N ++ κ :: (M ++ K.map Kont.bare) = (N ++ κ :: M) ++ K.map Kont.bare by simp] at hk'
        exact List.append_cancel_right hk'
      obtain ⟨N₀, k₁, rfl, -, h₂⟩ := List.map_eq_append_iff.1 h₁
      obtain ⟨κ₀, M₁, rfl, h₃, -⟩ := List.map_eq_cons_iff.1 h₂
      exact over_marked (apart_bare.1 (h₃ ▸ hκ)) hop
  · exact .inr hx
  · exfalso
    obtain ⟨M, K', hk, hb, -⟩ := hin
    have h₁ := ht.2.2.2
    rw [hk] at h₁
    obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.1 h₁
    exact hK (List.map_eq_nil_iff.1 hb.symm)

/-- Every leaf of `P` is as before (B1.4.5): its initialization, and its content if it is ordinary. -/
def SameStage (T : ResultSlot Θ) (s : UnitShape) (st st' : Shared) : Prop := ∀ i < s.length, s.leaf i = true →
  st'.S.I (T.place + i) = st.S.I (T.place + i) ∧ (Ordinary Θ (T.place + i) → st'.V (T.place + i) = st.V (T.place + i))

theorem SameStage.of_eq {st st' : Shared} (e : st' = st) : SameStage T s st st' := by subst e; exact fun _ _ _ => ⟨rfl, fun _ => rfl⟩

theorem SameStage.trans {st st' st'' : Shared} (h : SameStage T s st st') (h' : SameStage T s st' st'') : SameStage T s st st'' := fun i hi hl =>
  ⟨(h' i hi hl).1.trans (h i hi hl).1, fun ho => ((h' i hi hl).2 ho).trans ((h i hi hl).2 ho)⟩

theorem Whole.keep {st st' : Shared} (hs : SameStage T s st st') (hw : Whole T s st) : Whole T s st' := fun i hi hl => (hs i hi hl).1.trans (hw i hi hl)

theorem Chosen.keep {st st' : Shared} {w : Way} {n : Nat} (hf : h.Formed s) (ho : Ordinary Θ (T.place + h.disc)) (hs : SameStage T s st st') (hc : Chosen T h s w n st) : Chosen T h s w n st' := by
  have hd : h.disc < s.length := by have := hf.2.1; unfold UnitShape.leaf at this; exact of_decide_eq_true (Bool.and_eq_true_iff.1 this).1
  have hv := (hs _ hd hf.2.1).2 ho
  exact ⟨hc.target, hc.whole.keep hs, by rw [hv]; exact hc.known⟩

theorem Known.keep {st st' : Shared} {r : Returning Θ Empty} {n : Nat} {l : List (Head Θ Empty × Option Nat)} {env : Env} (hf : h.Formed s) (ho : Ordinary Θ (T.place + h.disc))
    (hs : SameStage T s st st') (hk : Known T h s r st n l env) : Known T h s r st' n l env := by
  have hd : h.disc < s.length := by have := hf.2.1; unfold UnitShape.leaf at this; exact of_decide_eq_true (Bool.and_eq_true_iff.1 this).1
  have hv := (hs _ hd hf.2.1).2 ho
  cases hk with
  | asks h₁ h₂ h₃ => exact .asks h₁ (fun i hi hl hc => (hs i hi hl).1.trans (h₂ i hi hl hc)) fun x e h₄ h₅ => hv.trans (h₃ x e h₄ h₅)
  | read h₁ h₂ h₃ h₄ h₅ => exact .read h₁ h₂ (h₃.keep hs) (hv.trans h₄) h₅
  | decoded h₁ h₂ h₃ h₄ h₅ => exact .decoded h₁ h₂ (h₃.keep hs) (hv.trans h₄) h₅

theorem disc_lt (hf : h.Formed s) : h.disc < s.length := by
  have := hf.2.1; unfold UnitShape.leaf at this; exact of_decide_eq_true (Bool.and_eq_true_iff.1 this).1

theorem disc_leaves (hs : s.OneRoot) (hf : h.Formed s) : h.disc ∈ s.leavesOf h.disc := UnitShape.mem_leavesOf.2 ⟨disc_lt hf, hf.2.1, (UnitShape.within_iff hs).2 (.inl rfl)⟩

/-- A request of a return is one of its payload, or fills a leaf. -/
theorem asks_places {r : Returning Θ Empty} (hr : r.Formed T h s) {a : Head Θ Empty × Option Nat} (ha : a ∈ r.asks T) : Returning.Places T s a.1 := by
  rcases List.mem_append.1 ha with ha | ha
  · exact (hr.heads a ha).1
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
    exact fun k _ e => by cases e

/-- The transitions that perform another request than the O9 of the discriminant do not count. -/
theorem not_discriminates {c : Nat} {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hd : ∀ d o ls n, a = .op c (.core d) o ls n → ∀ p, d ≠ .readV T.auth p) : discriminates T h c (σ, a) = false := by
  unfold discriminates
  split
  · rename_i d b p o ls n e
    refine decide_eq_false fun ⟨h₁, h₂, _⟩ => ?_
    subst h₁; subst h₂; exact hd _ _ _ _ e p rfl
  · rfl

/-- **One request of a return establishes its part of `P`, or discriminates it** (B4.6.1; B5.1.3; B5.2.2). The content that the O9 gives is that of `V` on the ordinary leaf of the discriminant (B1.4.2). -/
theorem known_step {f c : Nat} {st st' : Shared} {r : Returning Θ Empty} (hr : r.Formed T h s) (hf : h.Formed s) (hord : Ordinary Θ (T.place + h.disc)) (hk : KInvCA st.S) (hk' : KInvCA st'.S)
    (hst : Staged T s f st.S) (hfr : f ∈ st'.S.frames) {v env : Env} (he : EnvIn (T.hide s st.S) (T.own s v) env) {n : Nat} {a : Head Θ Empty × Option Nat} {l : List (Head Θ Empty × Option Nat)}
    (hin : a.1.Inside (T.hide s st.S) (T.own s v) ∨ a.1.Owned (T.hide s st.S) (T.own s v)) (hkn : Known T h s r st n (a :: l) env) {d : Demand Θ} (hreq : a.1.request env = some (.core d)) {o : Obs}
    {ls : List Label} {k : Option Nat} (hs : Succ c d st o (result st.S d o) st') (had : Adm m d st o) (σ : Config (Ctl Θ Empty)) :
    Known T h s r st' (n + (discriminates T h c (σ, .op c (.core d) o ls k)).toNat) l (bind env a.2 (result st.S d o).2) := by
  have hdl := disc_lt hf
  -- the requests that establish
  have establish : ∀ {done left : List (Head Θ Empty × Option Nat)}, r.asks T = done ++ a :: left → l = left ++ r.reads T h → (∀ i < s.length, s.leaf i = true → i ∈ done.flatMap (fun a => Returning.covers T s a.1) → st.S.I (T.place + i) = .init) →
      (∀ x e, r.select = .known x e → (Head.write (T.out h.disc) (.lit (.data [h.code x])), none) ∈ done → st.V (T.place + h.disc) = some (h.code x)) →
      Known T h s r st' (0 + (discriminates T h c (σ, .op c (.core d) o ls k)).toNat) l (bind env a.2 (result st.S d o).2) := by
    intro done left h₁ h₂ h₃ h₄
    have ha : a ∈ r.asks T := by rw [h₁]; simp
    obtain ⟨g₁, g₂⟩ := placed_step rfl he hin (asks_places hr ha) hreq hk hk' hs hst hfr
    have hnd : discriminates T h c (σ, .op c (.core d) o ls k) = false := not_discriminates fun d' _ _ _ e p => by
      cases e
      rcases g₁ with ⟨-, g⟩ | ⟨_, -, -, ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩
      · rintro rfl; exact g.1.2 rfl
      all_goals nofun
    rw [hnd, h₂]
    have honce := hr.once
    rw [h₁, List.flatMap_append, List.flatMap_cons] at honce
    refine .asks (done := done ++ [a]) (by rw [h₁]; simp) (fun i hi hl hc => ?_) fun x e hx hm => ?_
    · by_cases hca : i ∈ Returning.covers T s a.1
      · exact (g₂ i hi hl).1 hca
      · rw [List.flatMap_append, List.mem_append] at hc
        have hc : i ∈ done.flatMap fun a => Returning.covers T s a.1 := hc.resolve_right fun h => hca (by simpa using h)
        exact ((g₂ i hi hl).2 hca).1.trans (h₃ i hi hl hc)
    · rcases List.mem_append.1 hm with hm | hm
      · have hcd : h.disc ∈ done.flatMap fun a => Returning.covers T s a.1 := List.mem_flatMap.2 ⟨_, hm, (covers_out hdl (.inl ⟨_, rfl⟩)).2 (disc_leaves hst.shape hf)⟩
        have hca : h.disc ∉ Returning.covers T s a.1 := fun h' => (List.nodup_append.1 honce).2.2 _ hcd _ (List.mem_append_left _ h') rfl
        exact (((g₂ _ hdl hf.2.1).2 hca).2 hord).trans (h₄ x e hx hm)
      · obtain rfl := (List.mem_singleton.1 hm).symm
        cases hreq
        exact written_leaf hs hst hdl hf.2.1 hord
  generalize hal : a :: l = al at hkn
  cases hkn with
  | @asks done left env h₁ h₂ h₃ =>
    cases left with
    | cons b left =>
      rw [List.cons_append, List.cons.injEq] at hal
      obtain ⟨rfl, hl⟩ := hal
      exact establish h₁ hl h₂ h₃
    | nil =>
      rw [List.append_nil] at h₁
      rw [List.nil_append] at hal
      -- the discrimination
      unfold Returning.reads at hal
      split at hal
      · rename_i t₁ t₂ e e' f hsel hdec
        simp only [List.cons.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        cases hreq
        have hwh : Whole T s st := fun i hi hl => h₂ i hi hl (h₁ ▸ hr.whole i hi hl)
        have hreg : region st.S (T.place + h.disc) = [T.place + h.disc] := region_single ((hst.leaf hdl).2 hf.2.1) (by have := hst.grafted.fits; omega)
        obtain ⟨vs, rfl, hv⟩ : ∃ vs, o = .content vs ∧ (∃ v, vs = [v] ∧ st.V (T.place + h.disc) = some v) := by
          obtain ⟨hsh, had⟩ := had
          cases o with
          | content vs =>
            have hlen : vs.length = (region st.S (T.place + h.disc)).length := hsh
            rw [hreg] at hlen
            obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hlen
            have := (had _ (by rw [hreg]; exact .head _)).1 hord
            rw [hreg] at this
            exact ⟨_, rfl, v, rfl, by rw [← this]; simp [assoc]⟩
          | _ => exact hsh.elim
        obtain ⟨v, rfl, hv⟩ := hv
        have hsame : SameStage T s st st' := fun i hi hl => hst.untouched hk hk' hs hfr hi hl id
        have hcnt : discriminates T h c (σ, (.op c (.core (.readV T.auth (T.place + h.disc))) (.content [v]) ls k : Act Θ Empty)) = true := decide_eq_true ⟨rfl, rfl, rfl⟩
        rw [hcnt]
        exact .read hsel hdec (hwh.keep hsame) (((hsame _ hdl hf.2.1).2 hord).trans hv) (by simp [bind, result])
      · cases hal
  | @read t₁ t₂ e e' f v env hsel hdec hwh hv ht =>
    simp only [List.cons.injEq] at hal
    obtain ⟨rfl, rfl⟩ := hal
    have hreq : some (Req.core (.pure f [.data [v]]) : Req Θ Empty) = some (.core d) := by
      rw [← hreq]; simp [Head.request, evalAll, Opd.eval, ht]
    cases hreq
    have hsame : SameStage T s st st' := fun i hi hl => hst.untouched hk hk' hs hfr hi hl id
    exact .decoded hsel hdec (hwh.keep hsame) (((hsame _ hdl hf.2.1).2 hord).trans hv) (by simp [bind, result])
  | decoded => cases hal

/-- **The selection of a prepared return** (B5.1.3; B1.4.1, B1.4.6): the construct chooses the way of the alternative that `P` holds. -/
theorem known_chosen {st : Shared} {r : Returning Θ Empty} (hr : r.Formed T h s) {n : Nat} {env : Env} (hkn : Known T h s r st n [] env) :
    (∃ x e, r.select = .known x e ∧ Chosen T h s (Returning.way T x e) n st) ∨
      ∃ t₁ t₂ e e', r.select = .tagged t₁ t₂ e e' ∧ ∀ b, testOf env (.var t₂) = some b → Chosen T h s (if b then Returning.way T .failure e else Returning.way T .success e') n st := by
  have hsel := hr.selects
  unfold Returning.Selects at hsel
  generalize hl : ([] : List (Head Θ Empty × Option Nat)) = l at hkn
  cases hkn with
  | @asks done left env h₁ h₂ h₃ =>
    obtain ⟨rfl, hrd⟩ := List.append_eq_nil_iff.1 hl.symm
    rw [List.append_nil] at h₁
    cases hs : r.select with
    | known x e =>
      rw [hs] at hsel
      refine .inl ⟨x, e, rfl, rfl, fun i hi hl => h₂ i hi hl (h₁ ▸ hr.whole i hi hl), .inl ⟨rfl, x, h₃ x e hs ?_, rfl⟩⟩
      rw [← h₁]; exact List.mem_append_left _ hsel.1
    | tagged t₁ t₂ e e' =>
      rw [hs] at hsel
      obtain ⟨-, -, ⟨f, hf, -⟩, -⟩ := hsel
      unfold Returning.reads at hrd; rw [hs, hf] at hrd; cases hrd
  | read => cases hl
  | @decoded t₁ t₂ e e' f v env hs hdec hwh hv ht =>
    rw [hs] at hsel
    obtain ⟨-, -, ⟨f', hf', hdc⟩, -⟩ := hsel
    rw [hdec] at hf'; cases hf'
    refine .inr ⟨t₁, t₂, e, e', hs, fun b hb => ⟨by split <;> rfl, hwh, .inr ⟨rfl, v, hv, fun x hx => ?_⟩⟩⟩
    unfold testOf at hb
    rw [show (Opd.var t₂).eval env = _ from ht, Option.bind_some] at hb
    have hx : v = h.code x := hx
    subst hx
    cases x with
    | success =>
      have hb : (Θ.pureFn f [.data [h.success]]).one?.map (fun n => decide (n ≠ 0)) = some b := hb
      rw [hdc.1] at hb; cases hb; rfl
    | failure =>
      obtain ⟨n, hn, h0⟩ := hdc.2
      have hb : (Θ.pureFn f [.data [h.failure]]).one?.map (fun n => decide (n ≠ 0)) = some b := hb
      rw [hn] at hb
      simp only [Option.map_some, Option.some.injEq, decide_eq_true h0] at hb
      subst hb; rfl

/-! ## The transitions -/

/-- The continuations are strictly above the delimiter of the invocation, unless the return has landed: the control does not cross it. -/
theorem Standing.deep {Kb : List (Kont Θ Empty)} {st : Shared} {n : Nat} {δ : Option Way} {q : Ctl Θ Empty} (hq : Standing T h s Kb st n δ q) :
    (q.cur = .run .skip ∧ q.kont.map Kont.bare = Kb ∧ ∃ w, δ = some w ∧ Chosen T h s w n st) ∨ q.kont.map Kont.bare ≠ Kb ∨ q.cur ≠ .run .skip ∧ ∀ w, q.cur ≠ .leave w := by
  have long : ∀ {M : List (Kont Θ Empty)}, M ≠ [] → q.kont.map Kont.bare = M ++ Kb → q.kont.map Kont.bare ≠ Kb := fun hM h₁ h₂ => by
    rw [h₁] at h₂; have := congrArg List.length h₂; rw [List.length_append] at this
    exact hM (List.eq_nil_of_length_eq_zero (by omega))
  have base : ∀ {M : List (Kont Θ Empty)}, q.kont.map Kont.bare = M ++ .block T.ret none :: Kb → q.kont.map Kont.bare ≠ Kb := fun {M} h₁ =>
    long (M := M ++ [.block T.ret none]) (by simp) (by rw [h₁]; simp)
  cases hq with
  | entering hc => exact .inr (.inr ⟨by rw [hc]; nofun, by rw [hc]; nofun⟩)
  | installing hq =>
    obtain ⟨M, B, hk, -⟩ := hq
    exact .inr (.inl (long (M := M ++ [.seq (.block T.ret none B)]) (by simp) (by rw [hk]; simp)))
  | runs hq =>
    cases hq with
    | body hc => exact .inr (.inr ⟨by rw [hc]; nofun, by rw [hc]; nofun⟩)
    | inside hk ht | opening _ hk _ _ _ ht =>
      obtain ⟨J, rfl, -⟩ := ht.clear
      exact .inr (.inl (base (by rw [hk, ← List.append_assoc])))
    | @away N M Kt κ A hk ht =>
      obtain ⟨J, rfl, -⟩ := ht.clear
      exact .inr (.inl (base (M := N ++ κ :: (M ++ J)) (by rw [hk]; simp)))
    | @start r i t l M Kt A _ hk _ _ _ _ ht =>
      obtain ⟨J, rfl, -⟩ := ht.clear
      exact .inr (.inl (base (M := .scope (r.act T h i) :: (M ++ J)) (by rw [hk]; simp)))
  | fronts hq =>
    obtain ⟨r, i, J, -, -, hk, -⟩ := hq
    exact .inr (.inl (base (M := .scope (r.act T h i) :: J) (by rw [hk]; rfl)))
  | @establishing _ r i _ J l _ _ hp =>
    cases hp with
    | start _ hk => exact .inr (.inl (base (M := .scope (r.act T h i) :: J) (by rw [hk]; rfl)))
    | asking _ hk | passed _ hk => exact .inr (.inl (base (M := .seq _ :: .scope (r.act T h i) :: J) (by rw [hk]; rfl)))
  | selected _ hk => exact .inr (.inl (base hk))
  | @leaves _ w _ hq =>
    cases hq with
    | path hk => exact .inr (.inl (base hk))
    | @away N J v A a t hk => exact .inr (.inl (base (M := N ++ .closing (some w) v A a t :: J) (by rw [hk]; simp)))
  | landed hc hk hw => exact .inl ⟨hc, hk, _, rfl, hw⟩

/-- A control that establishes nothing asks for nothing in `P` (B4.6.1): it is at no head of a return. -/
theorem Standing.aside {Kb : List (Kont Θ Empty)} {st : Shared} {n : Nat} {δ : Option Way} {q : Ctl Θ Empty} (hq : Standing T h s Kb st n δ q) :
    (q.AsideOps T s ∨ ∃ N κ M, κ.Apart ∧ q.kont.map Kont.bare = N ++ κ :: (M ++ Kb)) ∨
      ∃ (r : Returning Θ Empty) (i : Nat) (J : List (Kont Θ Empty)) (l : List (Head Θ Empty × Option Nat)), r.Formed T h s ∧ (∀ κ ∈ J, Clears T κ) ∧ Establishing T h r i (J ++ .block T.ret none :: Kb) l q ∧ δ = none ∧ Known T h s r st n l q.env := by
  cases hq with
  | entering hc => exact .inl (.inl fun hd x p r hc' => by rw [hc] at hc'; cases hc')
  | installing hq =>
    obtain ⟨M, B, -, -, -, p, hc, hp⟩ := hq
    exact .inl (.inl fun hd x p' r hc' => by rw [hc] at hc'; cases hc'; exact hp.1)
  | runs hq =>
    cases hq with
    | body hc | opening hc | start hc => exact .inl (.inl fun hd x p r hc' => by rw [hc] at hc'; cases hc')
    | inside _ _ _ hc => exact .inl (.inl fun hd x p r hc' => by rw [hc'] at hc; exact hc.view.1)
    | @away N M Kt κ A hk ht _ hκ =>
      obtain ⟨J, rfl, -⟩ := ht.clear
      exact .inl (.inr ⟨N, κ, M ++ J ++ [.block T.ret none], by cases κ <;> first | trivial | exact hκ.elim, by rw [hk]; simp⟩)
  | fronts hq =>
    obtain ⟨r, i, J, -, hc, -⟩ := hq
    exact .inl (.inl fun hd x p r hc' => by rw [hc] at hc'; cases hc')
  | establishing hr hJ hp hk => exact .inr ⟨_, _, _, _, hr, hJ, hp, rfl, hk⟩
  | selected hc => exact .inl (.inl fun hd x p r hc' => by rw [hc] at hc'; cases hc')
  | @leaves _ w _ hq =>
    cases hq with
    | path _ _ hc => exact .inl (.inl fun hd x p r hc' => by rcases hc with hc | ⟨_, _, hc⟩ <;> rw [hc] at hc' <;> cases hc')
    | @away N J v A a t hk => exact .inl (.inr ⟨N, .closing (some w) v A a t, J ++ [.block T.ret none], trivial, by rw [hk]; simp⟩)
  | landed hc => exact .inl (.inl fun hd x p r hc' => by rw [hc] at hc'; cases hc')

/-- What the other contexts ask: shown identities, or the delivery of the status of the entry (B5.9.1). -/
theorem others_ask {R : IdSet} {c : Nat} {σ : Config (Ctl Θ Empty)} (ho : OthersIn R c σ) {e : Nat} (he : e ≠ c) {q : Ctl Θ Empty} (hq : σ.Q e = some q) {d : Demand Θ}
    (hr : request P q = some (.core d)) : (∀ p ∈ d.targets, R.place p) ∨ ∃ t, P.status = some t ∧ d = .transfer t.a t.p t.r t.d := by
  obtain ⟨hb, hin⟩ := ho e he q hq
  by_cases hu : q.phase.User
  · rcases (hin hu).request hu hr with ⟨d', hd, h | ⟨_, _, _, -, -, h, -⟩ | h⟩ | ⟨hx, -⟩ | ⟨t, ht, h⟩
    · cases hd; exact .inl h.shown_targets
    · exact h.elim
    · exact (h.none fun _ h => h).elim
    · exact absurd rfl hx.1
    · cases h; exact .inr ⟨t, ht.1, rfl⟩
  · rcases ho.asks he hq hr with h | ⟨t, rfl⟩
    · exact .inl h.shown_targets
    · -- only a control of the entry asks for this O4
      exfalso
      rcases request_position hr with ⟨n, hn, -⟩ | ⟨hn, -⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩
      · exact hb n hn
      · rw [hn] at hu; exact hu trivial
      · cases h
      · exact hu h

/-- The read of a pointer field reveals neither `P` nor its root authority (B4.6.1; B6.3.5): no derived authority covers a leaf of `P` before its delivery. -/
theorem Renders.masked {c : Nat} {I : Invocation} {K : List (Kont Θ Empty)} {B : List Nat} {n : Nat} {δ : Option Way} {σ : Config (Ctl Θ Empty)} (hi : Renders T h s P c I K B n δ σ) : Open σ.st.S (T.hide s σ.st.S) := by
  have hloc : Local σ.st.S I.frame T.auth T.place := ⟨hi.staged.lodged.place, hi.staged.lodged.alive, hi.staged.lodged.root, hi.childless⟩
  refine open_shown hi.kernel.1.1.2 (fun p q hq hp => ?_) (fun b l ⟨y, hy, _, yo, _⟩ e => ?_) fun _ y p l hy ya yo hp hl => hloc.clear hi.kernel hy ya yo ?_
  · have hw : WF3 σ.st.S.flat := hi.kernel.1.1.2
    have hg := hi.staged.grafted.part hi.staged.shape (q := q)
    rcases SyncInitAux.partOf_total hw _ q (Nat.lt_succ_self q) (hg.2 hq) hp with h | h
    · obtain ⟨pl, h₁, h₂, -⟩ := hloc.place
      rw [← EndFree.eq_of_partOf_root ⟨lt_of_getElem? h₁, by simp [parentOf, h₁, h₂]⟩ h]
      exact ⟨Nat.le_refl _, by have := hq.2; have := hq.1; omega⟩
    · exact (hi.staged.grafted.part hi.staged.shape).1 h
  · subst e
    obtain ⟨z, hz, -, zo, -⟩ := hloc.root
    cases Option.some.inj (hz.symm.trans hy); exact yo zo
  · have hw : WF3 σ.st.S.flat := hi.kernel.1.1.2
    obtain ⟨h₁, h₂, h₃⟩ := mem_footprint.1 hl
    exact mem_footprint.2 ⟨h₁, h₂, SyncInitAux.partOf_trans hw h₃ ((hi.staged.grafted.part hi.staged.shape).2 hp)⟩

/-- **One transition of any context, in an activation of a function with a channel** (B4.6.1; B5.1.2–3): the activation goes on, the reads of the discriminant are those that this transition adds, and a return that is
selected stays so, with its reason, and the leaves of `P` keep their initialization and their ordinary contents; or this transition
is the request that ends its body, its final O4, of a return that is selected: its `P` is prepared, and its reason is that of the alternative that `P` holds. -/
theorem renders_step (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hf : h.Formed s) (hord : Ordinary Θ (T.place + h.disc)) {c : Nat} {I : Invocation} {K : List (Kont Θ Empty)} {B : List Nat} {n : Nat}
    {δ : Option Way} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hi : Renders T h s P c I K B n δ σ) (hstep : Step P (Ext.empty Θ) m σ a (.running σ')) :
    (∃ δ', Renders T h s P c I K B (n + (discriminates T h c (σ, a)).toNat) δ' σ' ∧ ∀ w, δ = some w → δ' = some w ∧ SameStage T s σ.st σ'.st) ∨
      ∃ q o ls k w, δ = some w ∧ σ.Q c = some q ∧ q.kont = .frame I :: K ∧ a = .op c (.core I.request) o ls k ∧ Succ c (I.request : Demand Θ) σ.st o (result σ.st.S (I.request : Demand Θ) o) σ'.st ∧ Chosen T h s w n σ.st ∧ n ≤ 1 := by
  have hc : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons hstep (.nil _))).1
  have hk' : KInvCA σ'.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons hstep (.nil _)) hi.kernel
  have hl' := controlLive_step (Ext.empty_lawful m) hi.live hstep
  have hA : ∀ b, b = T.auth → b < σ.st.S.A.length := fun b hb => by
    obtain ⟨y, hy, -⟩ := hi.staged.lodged.root; exact hb ▸ lt_of_getElem? hy
  have hPl : ∀ p, (T.place ≤ p ∧ p < T.place + s.length) → p < σ.st.S.P.length := fun p hp => by have := hi.staged.grafted.fits; omega
  have hoth := others_step hP hstep hA hPl (fun _ => hi.masked) hi.others fun _ _ => by
    obtain ⟨q, hq, -, -, -, ⟨v, hin⟩, -⟩ := hi.pos
    exact ⟨q, _, _, hq, hin⟩
  obtain ⟨q, hq, hu, hstk, ⟨N, hN⟩, ⟨v, hin⟩, hstand⟩ := hi.pos
  have hKne : (Kont.frame I :: K) ≠ [] := nofun
  have hfr : I.frame ∈ q.calls := by
    unfold Ctl.calls; rw [hN, framesOf_append, List.map_append]; exact List.mem_append_right _ (.head _)
  by_cases hac : a.ctx = c
  · subst hac
    rcases hstand.deep with ⟨hcur, hkt, w, rfl, hw⟩ | hdeep
    · -- the return has landed: the next request is the delivery
      right
      have hN0 : N = [] := by
        have := congrArg List.length hkt
        rw [hN, List.map_append, List.length_append, List.length_map] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hN0
      rw [List.nil_append] at hN
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hcur hN hu; subst hcur; subst hN
      have ht : tauStep (⟨ph, env, pay, .run .skip, .frame I :: K, nx⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
      have hreq : request P (⟨ph, env, pay, .run .skip, .frame I :: K, nx⟩ : Ctl Θ Empty) = some (.core I.request) := by cases ph <;> first | exact hu.elim | rfl
      obtain ⟨d, o, ls, k', ha, hr, hs, -⟩ := step_performs hstep hq hu ht
      rw [hreq] at hr; cases hr
      refine ⟨_, o, ls, k', w, rfl, hq, rfl, ha, hs, hw, ?_⟩
      rcases hw.known with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    · left
      have hncross : ¬ Crosses (.frame I :: K) q := by
        rintro ⟨-, h₁, h₂⟩
        rcases hdeep with hd | ⟨g₁, g₂⟩
        · exact hd h₁
        · rcases h₂ with h₂ | ⟨w, h₂⟩
          · exact g₁ h₂
          · exact g₂ w h₂
      obtain ⟨hnext, heff⟩ := step_effect hstep hq
      have hkne : q.kont ≠ [] := by rw [hN]; simp
      obtain ⟨q', hq'⟩ := hnext fun _ => hkne
      clear hnext
      have hph := phase_next hi.live hstep hq hu hkne hq'
      have hu' : q'.phase.User := hph ▸ hu
      obtain ⟨hmv, hin'⟩ : (∃ e, Move Θ Empty q e q') ∧ q'.Inside (T.hide s σ'.st.S) (T.own s v) (.frame I :: K) := by
        refine ⟨?_, ((ctl_step hP hstep hA hPl hq hq' hu.begun hu (fun _ => hi.masked) hin).resolve_right hncross).2⟩
        rcases step_move (Ext.empty_lawful m) hi.live hstep hq hu.begun with ⟨h₁, -⟩ | ⟨-, q₁, hm, h₁⟩
        · exact absurd rfl h₁
        · rw [h₁ _ hq']; exact ⟨_, hm⟩
      have hstk' : σ'.st.S.stk a.ctx = q'.calls ++ B := by
        rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel hstep hq hu hq' hu' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨f₀, h₁, h₂⟩
        · rw [h₁, h₂]; exact hstk
        · rw [h₁, h₂, hstk]; rfl
        · rw [h₂, hstk, h₁]; rfl
      obtain ⟨N', hN'⟩ : ∃ N', q'.kont = N' ++ .frame I :: K := by
        obtain ⟨e, hm⟩ := hmv
        rcases move_invocation hm hN with ⟨rfl, hcur, -⟩ | ⟨N', h₁, -⟩
        · exact absurd ⟨hKne, by rw [hN]; rfl, .inl hcur⟩ hncross
        · exact ⟨N', h₁⟩
      have hframe : I.frame ∈ σ'.st.S.frames := SC.mem_frames_of (c := a.ctx) (by
        rw [hstk']; refine List.mem_append_left _ ?_
        unfold Ctl.calls; rw [hN', framesOf_append, List.map_append]; exact List.mem_append_right _ (.head _))
      have hstaged : Staged T s I.frame σ'.st.S := by
        rcases heff with e | ⟨d, o, hr, hs⟩
        · rw [e]; exact hi.staged
        · exact staged_step hi.kernel hs hi.staged hframe
      have hchild : Childless σ'.st.S T.auth := by
        rcases heff with e | ⟨d, o, hr, hs⟩
        · rw [e]; exact hi.childless
        · exact childless_step hs hi.childless (hin.not_derives hu hr rfl) fun _ _ _ => hi.staged.unguarded _ _
      have finish : ∀ {n'} {δ₀ : Option Way} (δ'), Standing T h s ((Kont.frame I :: K).map Kont.bare) σ'.st n' δ' q' → (∀ w, δ₀ = some w → δ' = some w ∧ SameStage T s σ.st σ'.st) →
          ∃ δ', Renders T h s P a.ctx I K B n' δ' σ' ∧ ∀ w, δ₀ = some w → δ' = some w ∧ SameStage T s σ.st σ'.st := fun δ' hst hδ =>
        ⟨δ', ⟨hl', hk', hstaged, hchild, ⟨q', hq', hu', hstk', ⟨N', hN'⟩, ⟨v, hin'⟩, hst⟩, hoth, hi.status⟩, hδ⟩
      -- a transition without request
      have silent : request P q = none → SameStage T s σ.st σ'.st ∧ discriminates T h a.ctx (σ, a) = false := fun hr => by
        obtain ⟨-, -, -, hst'⟩ := step_local hstep hq hu hr
        refine ⟨.of_eq hst', not_discriminates fun d o ls k' e p _ => ?_⟩
        rw [e] at hstep hq
        cases hstep with
        | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq); rw [hr] at hr₀; cases hr₀
      -- the requests of a return
      have est : ∀ {r : Returning Θ Empty} {i : Nat} {J : List (Kont Θ Empty)} {l : List (Head Θ Empty × Option Nat)}, r.Formed T h s → (∀ κ ∈ J, Clears T κ) →
          Establishing T h r i (J ++ .block T.ret none :: (Kont.frame I :: K).map Kont.bare) l q → Known T h s r σ.st n l q.env →
          ∃ δ', Renders T h s P a.ctx I K B (n + (discriminates T h a.ctx (σ, a)).toNat) δ' σ' ∧ ∀ w, (none : Option Way) = some w → δ' = some w ∧ SameStage T s σ.st σ'.st := by
        intro r i J l hr hJ hpos hkn
        obtain ⟨e, hm⟩ := hmv
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        cases hpos with
        | start hcur hk =>
          simp only at hcur hk hu; subst hcur
          cases l with
          | cons a₀ l =>
            obtain ⟨hsame, hcount⟩ := silent (by cases ph <;> first | exact hu.elim | rfl)
            rw [hcount]
            cases hm with
            | seq => exact finish _ (.establishing hr hJ (.asking rfl (by rw [List.map_cons, hk]; rfl)) (hkn.keep hf hord hsame)) nofun
            | complete => exact hu.elim
          | nil =>
            have hne : ∀ hd x p r', (Site.line [] (r.final T) : Plan Θ Empty) ≠ .op hd x p r' := by
              intro hd x p r'; show r.final T ≠ _; unfold Returning.final; split <;> nofun
            rcases known_chosen hr hkn with ⟨x, e', hsel, hch⟩ | ⟨t₁, t₂, e₁, e₂, hsel, hch⟩
            · have hfin : (Site.line [] (r.final T) : Plan Θ Empty) = .exit (Returning.way T x e') none := by show r.final T = _; unfold Returning.final; rw [hsel]
              obtain ⟨hsame, hcount⟩ := silent (by rw [hfin]; cases ph <;> first | exact hu.elim | rfl)
              rw [hcount]
              rw [hfin] at hm
              cases hm with
              | exit => exact finish _ (.leaves (.path (J := .scope (r.act T h i) :: J) hk (List.forall_mem_cons.2 ⟨fun _ _ => trivial, hJ⟩) (.inl rfl)) (hch.keep hf hord hsame)) nofun
              | complete => exact hu.elim
            · have hfin : (Site.line [] (r.final T) : Plan Θ Empty) = .cond (.var t₂) (.exit (Returning.way T .failure e₁) none) (.exit (Returning.way T .success e₂) none) := by
                show r.final T = _; unfold Returning.final; rw [hsel]
              obtain ⟨hsame, hcount⟩ := silent (by rw [hfin]; cases ph <;> first | exact hu.elim | rfl)
              rw [hcount]
              rw [hfin] at hm
              cases hm with
              | @cond _ _ _ _ _ _ _ _ b _ ht =>
                refine finish _ (.selected (w := if b then Returning.way T .failure e₁ else Returning.way T .success e₂) (J := .scope (r.act T h i) :: J) ?_ hk (List.forall_mem_cons.2 ⟨fun _ _ => trivial, hJ⟩)
                  ((hch b ht).keep hf hord hsame)) nofun
                cases b <;> rfl
              | complete => exact hu.elim
        | passed hcur hk =>
          simp only at hcur hk hu; subst hcur
          cases k with
          | nil => cases hk
          | cons κ k =>
            rw [List.map_cons, List.cons.injEq] at hk
            obtain ⟨hκ, hk⟩ := hk
            cases κ <;> simp only [Kont.bare, reduceCtorEq, Kont.seq.injEq] at hκ
            subst hκ
            obtain ⟨hsame, hcount⟩ := silent (by cases ph <;> first | exact hu.elim | rfl)
            rw [hcount]
            cases hm with
            | next => exact finish _ (.establishing hr hJ (.start rfl hk) (hkn.keep hf hord hsame)) nofun
            | complete => exact hu.elim
        | @asking a₀ l _ hcur hk =>
          simp only at hcur hk hu; subst hcur
          have ht : tauStep (⟨ph, env, pay, .run (.op a₀.1 a₀.2 .skip .skip), k, nx⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
          have hreq : request P (⟨ph, env, pay, .run (.op a₀.1 a₀.2 .skip .skip), k, nx⟩ : Ctl Θ Empty) = a₀.1.request env := by cases ph <;> first | exact hu.elim | rfl
          obtain ⟨d, o, ls, k', ha, hr₀, hs, hq₁⟩ := step_performs hstep hq hu ht
          rw [hreq] at hr₀
          have had : Adm m d σ.st o := by
            rw [ha] at hstep
            cases hstep with
            | op _ _ ho => exact ho
          -- the bindings and the head, in the shown identities
          obtain ⟨M₀, K', hkt, hb, he, -, hcin, -⟩ := hin
          have hown : (T.own s v).over M₀ = T.own s v := by
            refine over_clear fun κ hκ => ?_
            have h₁ : M₀.map Kont.bare = .seq (Site.line l (r.final T)) :: .scope (r.act T h i) :: (J ++ [.block T.ret none]) := by
              rw [show k = M₀ ++ K' from hkt, List.map_append, hb, show ∀ x y : Kont Θ Empty, x :: y :: (J ++ .block T.ret none :: (Kont.frame I :: K).map Kont.bare) =
                (x :: y :: (J ++ [.block T.ret none])) ++ (Kont.frame I :: K).map Kont.bare by simp] at hk
              exact List.append_cancel_right hk
            have h₂ : κ.bare ∈ M₀.map Kont.bare := List.mem_map_of_mem hκ
            rw [h₁] at h₂
            intro hap
            have hap := apart_bare.2 hap
            rcases List.mem_cons.1 h₂ with e | h₂
            · rw [e] at hap; exact hap
            · rcases List.mem_cons.1 h₂ with e | h₂
              · rw [e] at hap; exact hap
              · rcases List.mem_append.1 h₂ with h₂ | h₂
                · have := hJ _ h₂ ⟨T.ret, .ordinary, 0⟩ rfl
                  cases hb' : κ.bare <;> rw [hb'] at hap this <;> first | exact hap.elim | exact this
                · rw [List.mem_singleton.1 h₂] at hap; exact hap
          rw [hown] at he hcin
          have hkn' := known_step (ls := ls) (k := k') hr hf hord hi.kernel hk' hi.staged hframe he hcin.1 hkn hr₀ hs had σ
          rw [← ha] at hkn'
          have hres : q' = ⟨ph, bind env a₀.2 (result σ.st.S d o).2, pay, .run .skip, k, nx⟩ := by
            replace hq₁ := hq₁ (by intro h; cases h)
            rw [hq'] at hq₁
            rw [Option.some.inj hq₁]
            cases ph <;> first | exact hu.elim | (unfold resumeDone; cases (result σ.st.S d o).1 <;> rfl)
          subst hres
          exact finish _ (.establishing hr hJ (.passed rfl hk) hkn') nofun
      rcases hstand.aside with haside | ⟨r, i, J, l, hr, hJ, hpos, rfl, hkn⟩
      · -- the activation asks for nothing in `P`
        have hside : ∀ d, request P q = some (.core d) → d.Inside (T.hide s σ.st.S) := fun d hr => (asks_aside hu hin hKne haside hr).resolve_right hncross
        have hsame : SameStage T s σ.st σ'.st := by
          rcases heff with e | ⟨d, o, hr, hs⟩
          · exact .of_eq e
          · exact spared_step hi.kernel hk' hs hi.staged hframe (hside d hr).shown_targets
        have hcount : discriminates T h a.ctx (σ, a) = false := by
          refine not_discriminates fun d o ls k' e p hd => ?_
          subst hd
          have : request P q = some (.core (.readV T.auth p)) := by
            rw [e] at hstep hq
            cases hstep with
            | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq); exact hr₀
          exact (hside _ this).1.2 rfl
        have keep : ∀ {w}, Chosen T h s w n σ.st → Chosen T h s w n σ'.st := fun hc => hc.keep hf hord hsame
        cases hstand with
        | establishing hr hJ hpos hkn => exact est hr hJ hpos hkn
        | entering hcur hk hp hB =>
          rw [hcount]; obtain ⟨e, hm⟩ := hmv
          obtain ⟨ph, env, pay, cur, k, nx⟩ := q
          simp only at hcur hk hu; subst hcur
          cases hm with
          | seq => exact finish _ (.installing ⟨[], _, by rw [List.map_cons, hk]; rfl, hB, fun _ h => (nomatch h), _, rfl, hp⟩) nofun
          | complete => exact hu.elim
        | installing hs =>
          rw [hcount]; obtain ⟨e, hm⟩ := hmv
          exact (installing_step hu hs hm).elim (fun h => finish _ (.installing h) nofun) fun h => finish _ (.runs h) nofun
        | runs hs =>
          rw [hcount]; obtain ⟨e, hm⟩ := hmv
          exact (body_step hu hs hm).elim (fun h => finish _ (.runs h) nofun) fun h => finish _ (.fronts h) nofun
        | fronts hs =>
          rw [hcount]; obtain ⟨e, hm⟩ := hmv
          obtain ⟨r, i, J, hr, hcur, hk, hJ⟩ := hs
          obtain ⟨ph, env, pay, cur, k, nx⟩ := q
          simp only at hcur hk hu; subst hcur
          cases hm with
          | seq =>
            exact finish _ (.establishing (r := r) (i := i) (l := r.asks T ++ r.reads T h) hr hJ (.passed rfl (by rw [List.map_cons, hk]; rfl))
              (.asks (done := []) rfl (fun _ _ _ h => (nomatch h)) fun _ _ _ h => (nomatch h))) nofun
          | complete => exact hu.elim
        | selected hcur hk hJ hch =>
          rw [hcount]; obtain ⟨e, hm⟩ := hmv
          obtain ⟨ph, env, pay, cur, k, nx⟩ := q
          simp only at hcur hk hu; subst hcur
          cases hm with
          | exit => exact finish _ (.leaves (.path hk hJ (.inl rfl)) (keep hch)) fun _ h => ⟨h, hsame⟩
          | complete => exact hu.elim
        | leaves hs hch =>
          rw [hcount]; obtain ⟨e, hm⟩ := hmv
          rcases leaves_step hch.target hu hs hm with h₁ | ⟨h₁, h₂⟩
          · exact finish _ (.leaves h₁ (keep hch)) fun _ h => ⟨h, hsame⟩
          · exact finish _ (.landed h₁ h₂ (keep hch)) fun _ h => ⟨h, hsame⟩
        | landed hcur hk => exact absurd ⟨hKne, hk, .inl hcur⟩ hncross
      · exact est hr hJ hpos hkn
  · -- another context
    left
    have hq' : σ'.Q c = some q := others_kept hi.live hstep (Ne.symm hac) hq
    have hstk' : σ'.st.S.stk c = σ.st.S.stk c := by
      rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel hstep hq hu hq' hu with ⟨h, -⟩ | ⟨-, h⟩ | ⟨f, h, -⟩
      · exact h
      · exact absurd (congrArg List.length h) (by simp)
      · exact absurd (congrArg List.length h) (by simp)
    have hframe : I.frame ∈ σ'.st.S.frames := SC.mem_frames_of (c := c) (by rw [hstk', hstk]; exact List.mem_append_left _ hfr)
    obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
      cases hstep with
      | tau h | op h | failed h | complete h => exact ⟨_, h⟩
    have hsame : SameStage T s σ.st σ'.st ∧ Staged T s I.frame σ'.st.S := by
      rcases (step_effect hstep hq₀).2 with e | ⟨d, o, hr, hs⟩
      · exact ⟨.of_eq e, by rw [e]; exact hi.staged⟩
      · refine ⟨spared_step hi.kernel hk' hs hi.staged hframe ?_, staged_step hi.kernel hs hi.staged hframe⟩
        rcases others_ask hi.others hac hq₀ hr with h | ⟨t, ht, rfl⟩
        · exact h
        · have := hi.status t ht
          have hf := hi.staged.grafted.fits
          intro p hp
          simp only [Demand.targets, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> exact ⟨by omega, by omega⟩
    have hchild : Childless σ'.st.S T.auth := by
      rcases (step_effect hstep hq₀).2 with e | ⟨d, o, hr, hs⟩
      · rw [e]; exact hi.childless
      · refine childless_step hs hi.childless ?_ fun _ _ _ => hi.staged.unguarded _ _
        by_cases hu₀ : q₀.phase.User
        · exact ((hi.others _ hac _ hq₀).2 hu₀).not_derives hu₀ hr rfl
        · rcases request_position hr with ⟨n, hn, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩
          · exact absurd hn ((hi.others _ hac _ hq₀).1 n)
          · cases h; unfold Program.epilogue; split <;> exact id
          · cases h; exact id
          · exact absurd h hu₀
    have hcount : discriminates T h c (σ, a) = false := not_discriminates fun d o ls k' e p _ => hac (by rw [e]; rfl)
    rw [hcount]
    refine ⟨δ, ⟨hl', hk', hsame.2, hchild, ⟨q, hq', hu, hstk'.trans hstk, ⟨N, hN⟩, ⟨v, hin.mono (shown_le hc)⟩, ?_⟩, hoth, hi.status⟩, fun _ h => ⟨h, hsame.1⟩⟩
    show Standing T h s _ σ'.st n δ q
    cases hstand with
    | entering h₁ h₂ h₃ h₄ => exact .entering h₁ h₂ h₃ h₄
    | installing hs => exact .installing hs
    | runs hs => exact .runs hs
    | fronts hs => exact .fronts hs
    | establishing h₁ h₂ h₃ h₄ => exact .establishing h₁ h₂ h₃ (h₄.keep hf hord hsame.1)
    | selected h₁ h₂ h₃ h₄ => exact .selected h₁ h₂ h₃ (h₄.keep hf hord hsame.1)
    | leaves h₁ h₂ => exact .leaves h₁ (h₂.keep hf hord hsame.1)
    | landed h₁ h₂ h₃ => exact .landed h₁ h₂ (h₃.keep hf hord hsame.1)

end

end Ern.ControlFlow
