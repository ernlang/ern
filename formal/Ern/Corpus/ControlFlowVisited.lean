import Ern.Corpus.ControlFlowSuspended

/-!
# Control flow corpus: the verification of a function that the entry calls beside its tasks (test module)

* `Poised`, `Scene`: what the data say of a state between two requests of the entry, whichever tasks have ended: public relations, without any body, plan nor execution;
* `Case.Enters`, `Poised.enters`: the start of the callee, from the data of its caller (S1 §72; B4.5.1);
* `Pass.Leaves`, `Poised.returned`: its end, and the data that its caller has again (S1 §73; B4.6.1).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

/-! ## A state of the entry, on its data -/

/-- **The state contains the data `R`** for the context 0, for the interpretation `r` of the roles, where the created contexts `E` have ended: the pattern, the contents, the created contexts with the uses of their contracts, no other context, and one activation above the base, which owns no place. -/
structure Poised (U : Ground []) (r : Sense) (R : Pass) (E : Nat → Bool) (s : Shared) : Prop where
  sane : Sane [] s
  among : Among (R.p.quit E) r.a r.q kidOf s 0
  contents : Contents R.p r.q r.v (R.fills E) s
  reads : Reads r.v
  few : ∀ j, R.kids.length ≤ j → E j = false
  kids : ∀ (j : Nat) (kd : Kid), R.kids[j]? = some kd → ∃ u, Employed U r r.a E s j kd u
  count : s.S.C.length = 1 + R.kids.length
  mono : ∀ i j, i < j → j < R.p.A.length → r.a i < r.a j
  based : (∃ f, s.S.stk 0 = [f, 0]) ∧ Baseless s.S

/-- The same, whichever created contexts have ended. -/
def Scene (U : Ground []) (r : Sense) (R : Pass) (s : Shared) : Prop := ∃ E, Poised U r R E s

section
variable {U : Ground []} {r : Sense} {R : Pass} {E : Nat → Bool} {s st st₁ : Shared} {o : Obs} {w : Edge × Option LVal}

theorem Poised.ending (h : Poised U r R E s) : E ∈ R.endings :=
  Pass.mem_endings h.few fun j kd hj hm => let ⟨_, hu⟩ := h.kids j kd hj; hu.met hm

/-- The overlay of a program without `Atomic` place is the state itself. -/
theorem over_same (h : Sane [] s) : s.over s.V = s := by
  have := h.lib
  obtain ⟨S, V, L⟩ := s
  cases (show L = ⟨[], []⟩ from this); rfl

theorem overlay_nil (h : Sane [] s) : Overlay [] s s.V := ⟨fun _ _ => rfl, nofun, by rw [over_same h]; exact h.stored, h.valid⟩

theorem overlay_same {V : Content} (h : Overlay [] s V) : V = s.V := funext fun l => h.same l List.not_mem_nil

/-! ## The start of the callee -/

/-- The interpretation of the roles of the callee: those of its caller, then the identities of its private frame. -/
def Sense.deep (r : Sense) (n m : Nat) (s : Shared) : Sense := ⟨onto r.a n s.S.A.length, onto r.q m s.S.P.length, r.v⟩

/-- What is fixed around the callee. -/
def Ground.under (U : Ground []) (s : Shared) : Ground [] := { ctx := 0, tasks := U.tasks, cast := U.cast, frame := some (s.S.nF, s.S.stk 0), bare := true }

/-- The data of the callee after its O6, beside the created contexts `kids` of its caller. -/
def Case.visit (C : Case) (F : Func Θf Empty) (kids : List Kid) : Pass where
  p := C.q.extend (.frame 1) F.frame
  V := (List.range (C.q.P.length + F.frame.length)).map fun k => C.V.getD k none
  env := namesOn F C
  kids := kids

/-- The created contexts have roles and places of the caller. -/
def Pass.sends (R : Pass) : Prop := ∀ kd ∈ R.kids, (∀ t ∈ kd.K.eff, kd.iq.getD t 0 < R.p.P.length) ∧ ∀ i ∈ kd.received, i < R.p.A.length

instance (R : Pass) : Decidable R.sends := by unfold Pass.sends; infer_instance

/-- **The conditions of the O6**: whichever tasks have ended, the callee sees the pattern of its caller as what it suspends, with the same contents. -/
def Case.Enters (C : Case) (F : Func Θf Empty) (R : Pass) : Prop := (∀ E ∈ R.endings, (R.p.quit E).calls (C.q.quit E) (C.t.ceded F.sig)) ∧ (Upward F.frame ∧ C.q.A.length = R.p.A.length ∧ C.q.P.length = R.p.P.length ∧ C.V.length = R.p.P.length ∧ ∀ k < R.p.P.length, C.V.getD k none = R.V.getD k none) ∧
  (∀ e ∈ namesOn F C, inside (C.q.A.length + (tops F.frame).length) e.2 = true) ∧ lowEntering C.q.A.length C.q.P.length C.t ∧ R.sends

instance (C : Case) (F : Func Θf Empty) (R : Pass) : Decidable (C.Enters F R) := by unfold Case.Enters Upward; infer_instance

theorem extend_quit {p : Pat} {sh : UnitShape} : (p.quit E).extend (.frame 1) sh = (p.extend (.frame 1) sh).quit E := by
  unfold Pat.extend Pat.quit
  simp only [List.map_append, List.map_map]
  congr 1

/-- **Every state that the O6 can give is one of the start of the callee** (S1 §72; B4.4.2, phase 6; B4.5.1), and this O6 touches the own things of the context only. -/
theorem Poised.enters {C : Case} {F : Func Θf Empty} (h : Poised U r R E st) (hc : C.Enters F R) (hs : Succ 0 (.enter ((C.t.on r).ceded F.sig) F.frame : Demand Θf) st o w st₁) {G : Loom []} (hn : G.n ≤ C.q.A.length + (tops F.frame).length) :
    (Sane [] st₁ ∧ Stands G (U.under st) (r.deep C.q.A.length C.q.P.length st) (C.visit F R.kids) E (r.deep C.q.A.length C.q.P.length st).a ⟨F.env st.S.A.length st.S.P.length (C.t.on r), none, st₁⟩) ∧ Aside 0 [] [] st st₁ := by
  obtain ⟨hcall, ⟨hu, hA, hP, hlV, hV⟩, hin, hlow, hkd⟩ := hc
  have hcl := hcall E h.ending
  have hk := h.among.here.kernel
  rw [Entering.ceded_on] at hs
  have hs : Succ 0 (.enter ((C.t.ceded F.sig).map r.a) F.frame : Demand Θf) st o w st₁ := hs
  have F' := enter_steps hs
  obtain ⟨hAm, hV'⟩ := h.among.called hcl hu (fun i j hij hj => h.mono i j hij (by rwa [Pat.quit_len] at hj)) (fun _ _ n _ _ _ => Nat.succ_ne_zero n) hs
  rw [Pat.quit_len, extend_quit, ← hA, show (R.p.quit E).P.length = C.q.P.length from hP.symm] at hAm
  have hAs := h.among.called_aside hcl.2.2.2.2.2.2 hs
  have hsa : Sane [] st₁ := h.sane.next hk hs (hs.2.2.2.2.1.trans h.sane.lib)
  have lP : (C.visit F R.kids).p.P.length = C.q.P.length + F.frame.length := grafts_len
  have lA : (C.visit F R.kids).p.A.length = C.q.A.length + (tops F.frame).length := by simp [Case.visit, Pat.extend]
  refine ⟨⟨hsa, ⟨rfl, ⟨fun _ _ => rfl, by rw [lA]; exact hn⟩, hAm, fun k hk' hlf => ?_, fun x => ?_, fun e he => by rw [lA]; exact hin e he, h.few, fun j kd hj => ?_, fun _ => ⟨by show st₁.S.C.length = _; rw [F'.len, h.count]; rfl, rfl⟩, fun f hf => ?_, fun _ i j hij hj => ?_, ⟨Nat.zero_le _, nofun, nofun, fun _ => h.based.2.next hs⟩⟩⟩, hAs⟩
  · rw [Pass.fills_at hk']
    have hVk : (C.visit F R.kids).V.getD k none = C.V.getD k none := getD_range (f := fun k => C.V.getD k none) (by rw [← lP]; exact hk')
    have hcon : (C.visit F R.kids).content E k = match R.kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none with
        | some v => v
        | none => C.V.getD k none := by unfold Pass.content; rw [hVk]; rfl
    rcases Nat.lt_or_ge k C.q.P.length with hkl | hkl
    · have hkR : k < R.p.P.length := hP ▸ hkl
      have h₀ := h.contents k hkR fun x hx e => hlf x (by rw [lP, hP]; omega) (by
        rw [show parentOf (C.visit F R.kids).p.P x = parentOf C.q.P x from grafts_parent_old (hP ▸ hx)]
        have := hcl.2.2.2.1 x hx
        rw [show (R.p.quit E).P[x]? = some (R.p.P[x]) from List.getElem?_eq_getElem hx] at this
        obtain ⟨-, e₂⟩ := this
        rw [show (C.q.quit E).P[x]? = some (C.q.P[x]'(hP ▸ hx)) from List.getElem?_eq_getElem (hP ▸ hx)] at e₂
        unfold parentOf at e ⊢
        rw [List.getElem?_eq_getElem hx] at e
        rw [List.getElem?_eq_getElem (hP ▸ hx)]
        exact (show (C.q.P[x]'(hP ▸ hx)).parent = (R.p.P[x]).parent from e₂.symm).trans e)
      rw [Pass.fills_at hkR] at h₀
      have e₁ : (C.visit F R.kids).content E k = R.content E k := by rw [hcon, hV k hkR]; rfl
      rw [e₁]
      show match R.content E k with
        | some v => st₁.V (onto r.q C.q.P.length st.S.P.length k) = some _
        | none => st₁.V (onto r.q C.q.P.length st.S.P.length k) ≠ some 49
      rw [onto_old hkl, hV']; exact h₀
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl
      have hnone : (C.visit F R.kids).content E (C.q.P.length + j) = none := by
        rw [hcon, List.findSome?_eq_none_iff.2 fun x hx => ?_, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        obtain ⟨kd, j'⟩ := x
        dsimp only
        split
        · refine Option.not_isSome_iff_eq_none.1 fun hsm => ?_
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hsm
          obtain ⟨t, ht, e, -⟩ := kd.leaves_some hv
          have := (hkd kd (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hx))).1 t ht
          omega
        · rfl
      rw [hnone]
      show st₁.V (onto r.q C.q.P.length st.S.P.length (C.q.P.length + j)) ≠ some 49
      rw [onto_new, hV']
      intro e
      have := ((h.sane.stored.vInvO (st.S.P.length + j)).1 (by rw [e]; nofun)).2.1.lt
      exact absurd this (Nat.not_lt.2 (Nat.le_add_right ..))
  · show F.env _ _ _ x = _
    have : C.t.on r = C.t.on (r.deep C.q.A.length C.q.P.length st) := hlow.agree (fun i hi => (onto_old hi).symm) (fun k hk => (onto_old hk).symm) rfl
    rw [this]
    exact env_on (F := F) (C := C) (r := r.deep C.q.A.length C.q.P.length st) (fun b => onto_new) (fun b => onto_new) x
  · obtain ⟨u, hu⟩ := h.kids j kd hj
    obtain ⟨g₁, g₂⟩ := hkd kd (List.mem_of_getElem? hj)
    refine ⟨u, hu.cast, hu.ctx, hu.task, ⟨fun t ht => (hu.linked.places t ht).trans (onto_old (hP ▸ g₁ t ht)).symm, hu.linked.codes, hu.linked.auths.trans (List.map_congr_left fun i hi => (onto_old (hA ▸ g₂ i hi)).symm)⟩, by show lifeOf st₁.S _ ≠ none; rw [F'.life]; exact hu.known, by show _ ↔ lifeOf st₁.S _ = _; rw [F'.life]; exact hu.ended, hu.met⟩
  · cases hf; show st₁.S.stk 0 = _; rw [F'.stk, ite_eq_left rfl]
  · show onto _ _ _ i < onto _ _ _ j
    rcases old_or_new C.q.A.length j with hj' | ⟨j', rfl⟩
    · rw [onto_old hj', onto_old (Nat.lt_trans hij hj')]; exact h.mono i j hij (hA ▸ hj')
    · rw [onto_new]
      rcases old_or_new C.q.A.length i with hi | ⟨i', rfl⟩
      · rw [onto_old hi]
        exact Nat.lt_of_lt_of_le (h.among.here.fit.lenA i (by rw [Pat.quit_len]; exact hA ▸ hi)) (Nat.le_add_right ..)
      · rw [onto_new]; omega

/-! ## The end of the callee -/

deriving instance DecidableEq for Errand
deriving instance DecidableEq for Kid
deriving instance DecidableEq for Pass

/-- The created context `kd'`, as the caller knows it after the call: the same contract and the same places, with the roles of the caller. -/
def Kid.Rejoins (kd kd' : Kid) (ia : List Nat) (n m : Nat) : Prop := kd' = { kd with ia := kd'.ia } ∧ kd'.received.map (ia.getD · 0) = kd.received ∧ (∀ i ∈ kd'.received, i < n) ∧ ∀ t ∈ kd.K.eff, kd.iq.getD t 0 < m

instance (kd kd' : Kid) (ia : List Nat) (n m : Nat) : Decidable (kd.Rejoins kd' ia n m) := by unfold Kid.Rejoins; infer_instance

/-- **The conditions of the O7**, from the data `R` of the callee to the data `out` that its caller has again, whose roles are the roles `ia` of the callee (S1 §73; B4.6.1, steps 4 and 5): whichever tasks have ended, the O7 is legal, nothing that survives is hidden, nothing of the frame is due, and the
contents are the same. -/
def Pass.Leaves (R out : Pass) (ia : List Nat) : Prop := (∀ E ∈ R.endings, (R.p.quit E).returns₁ (out.p.quit E) ia ∧ (R.p.quit E).departs₁ ∧ (∀ k < R.p.P.length, R.p.s.pframe k = some 1 → R.content E k ≠ some 49) ∧ ∀ k < out.p.P.length, out.content E k = R.content E k) ∧
  (out.kids.length = R.kids.length ∧ ∀ j < R.kids.length, ∀ kd ∈ R.kids[j]?, ∀ kd' ∈ out.kids[j]?, kd.Rejoins kd' ia out.p.A.length out.p.P.length) ∧ ∀ i < out.p.A.length, ∀ j < out.p.A.length, i < j → ia.getD i 0 < ia.getD j 0

set_option synthInstance.maxSize 1000 in
instance (R out : Pass) (ia : List Nat) : Decidable (R.Leaves out ia) := by unfold Pass.Leaves; infer_instance

/-- **The O7 of the callee is legal, touches the own things of the context only, and leaves the data of the caller** (S1 §73; B4.6.1; B7.1), whichever tasks have ended. The roles of the caller are those of the callee, and its places are the ones that it had. -/
theorem Stands.leaves {G : Loom []} {U₀ : Ground []} {r r₀ : Sense} {R out : Pass} {ia : List Nat} {E : Nat → Bool} {α : Nat → Nat} {env : Env} {pay : Option LVal} {st : Shared} (h : Stands G U₀ r R E α ⟨env, pay, st⟩) (hG : G.sent = false) (hU : U₀.tasks = U.tasks ∧ U₀.cast = U.cast ∧ U₀.bare = true) {f : Nat} {g : Nat}
    (hf : U₀.frame = some (f, [g, 0])) (hsa : Sane [] st) (hl : R.Leaves out ia) (hr : Reads r.v ∧ r₀.v = r.v ∧ ∀ k < out.p.P.length, r₀.q k = r.q k) :
    Legal 0 (.exit : Demand Θf) st ∧ ∀ o w st', Succ 0 (.exit : Demand Θf) st o w st' → Aside 0 [] [] st st' ∧ Poised U ⟨fun j => α (ia.getD j 0), r₀.q, r₀.v⟩ out E st' ∧ st'.S.stk 0 = [g, 0] := by
  obtain ⟨hall, ⟨hkl, hkids⟩, hmono⟩ := hl
  obtain ⟨hret, hdep, hdue, hcon⟩ := hall E h.ending
  have hct : U₀.ctx = 0 := (h.count hG).2
  have hAm : Among (R.p.quit E) α r.q kidOf st 0 := hct ▸ h.among
  have hk := hAm.here.kernel
  have hκ : ∀ (i n : Nat) (y : Authority), (R.p.quit E).A[i]? = some y → y.active = true → y.holder = .frame (n + 2) → kidOf n ≠ 0 := fun _ n _ _ _ _ => Nat.succ_ne_zero n
  have hstk : st.S.stk 0 = [f, g, 0] := by have := h.lone _ hf; rw [hct] at this; exact this
  obtain ⟨hleg, has⟩ := hAm.leaves_call hret hdep hκ fun k hk₀ hp hlf e => by
    have hp : R.p.s.pframe k = some 1 := (S3.pframe_congr (s := R.p.s) (s' := (R.p.quit E).s) rfl k).symm.trans hp
    have h₀ := h.contents k hk₀ hlf
    rw [Pass.fills_at hk₀] at h₀
    have h₁ := hdue k hk₀ hp
    cases hc : R.content E k with
    | none => rw [hc] at h₀; exact h₀ e
    | some v => rw [hc] at h₀ h₁; exact h₁ (congrArg some (hr.1.due.1 (Option.some.inj (h₀.symm.trans e))))
  refine ⟨hleg, fun o w st' hs => ⟨has o w st' hs, ?_⟩⟩
  obtain ⟨hAm', hV⟩ := hAm.returned hret hκ hs
  have hpop := (call_pops hk hs hstk)
  have hsa' : Sane [] st' := hsa.next hk hs (hs.2.2.2.2.1.trans hsa.lib)
  have hlife : ∀ b, b ≠ 0 → lifeOf st'.S b = lifeOf st.S b := hpop.1.life
  have hCl : st'.S.C.length = st.S.C.length := hpop.1.pop.len
  have hplen : out.p.P.length ≤ R.p.P.length := hret.1.2.2.2.2.2
  refine ⟨⟨hsa', ⟨?_, hAm'.yielded, fun k hk₀ hne => ?_, hAm'.low, hAm'.clean, fun e => absurd (show out.p.nest = true from e) (by rw [show out.p.nest = false from hret.1.2.2.2.2.1]; nofun)⟩, fun k hk₀ hlf => ?_, by rw [hr.2.1]; exact hr.1, fun j hj => h.few j (hkl ▸ hj), fun j kd' hj => ?_, by rw [hCl, hkl]; exact (h.count hG).1, fun i j hij hj => ?_, ⟨⟨g, hpop.2⟩, (h.grown.2.2.2 hU.2.2).next hs⟩⟩, hpop.2⟩
  · exact ⟨hAm'.here.fit.congr (fun _ _ => rfl) hr.2.2, hAm'.here.kernel, hAm'.here.lib, hAm'.here.live, hAm'.here.alone, hAm'.here.stored, hAm'.here.pinned, hAm'.here.known⟩
  · obtain ⟨z, f, hz, hzo⟩ := hAm'.far k hk₀ hne; exact ⟨z, f, by rw [show r₀.q k = r.q k from hr.2.2 k hk₀]; exact hz, hzo⟩
  · -- the contents
    rw [Pass.fills_at hk₀]
    have h₀ := h.contents k (Nat.lt_of_lt_of_le hk₀ hplen) fun x hx e => by
      -- a leaf of the caller is a leaf of the callee
      by_cases hxl : x < out.p.P.length
      · obtain ⟨y, e₁, -, e₃⟩ := (hret.2.1.1 x hxl).1
        refine hlf x hxl ?_
        unfold parentOf at e ⊢
        rw [show R.p.P[x]? = some y from e₁] at e
        rw [show out.p.P[x]? = _ from e₃]; exact e
      · obtain ⟨⟨y, e₁, -, e₃⟩, -⟩ := hret.2.1.2 x hx (Nat.le_of_not_lt hxl)
        unfold parentOf at e
        rw [show R.p.P[x]? = some y from e₁] at e
        have := e₃ k e
        have hk₀ : k < (out.p.quit E).P.length := hk₀
        omega
    rw [Pass.fills_at (Nat.lt_of_lt_of_le hk₀ hplen), ← hcon k hk₀] at h₀
    show match out.content E k with
      | some v => st'.V (r₀.q k) = some (r₀.v v)
      | none => st'.V (r₀.q k) ≠ some 49
    rw [hr.2.2 k hk₀, hr.2.1, hV k hk₀ hlf]; exact h₀
  · have hjl : j < R.kids.length := hkl ▸ lt_of_getElem? hj
    obtain ⟨kd, hkd⟩ : ∃ kd, R.kids[j]? = some kd := ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨u, hu⟩ := h.kids j kd hkd
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hkids j hjl kd hkd kd' hj
    have hl : lifeOf st'.S (kidOf j) = lifeOf st.S (kidOf j) := hlife _ (Nat.succ_ne_zero j)
    refine ⟨u, hU.2.1 ▸ hu.cast, hu.ctx, ?_, ⟨?_, ?_, ?_⟩, by rw [hl]; exact hu.known, by rw [hl]; exact hu.ended, ?_⟩
    · rw [← hU.1, e₁]; exact hu.task
    · rw [e₁]; intro t ht; exact (hu.linked.places t ht).trans (hr.2.2 _ (e₄ t ht)).symm
    · rw [e₁, hr.2.1]; exact hu.linked.codes
    · have : kd.K = kd'.K := by rw [e₁]
      rw [← this, hu.linked.auths, ← e₂, List.map_map]; rfl
    · rw [e₁]; exact hu.met
  · exact h.mono hG _ _ (hmono i (Nat.lt_trans hij hj) j hj hij) (by have := (hret.2.2.1 j (by rw [Pat.quit_len]; exact hj)).1; rwa [Pat.quit_len] at this)

/-! ## What the call leaves (B4.7.2; B6.9.4) -/

/-- What the data say that the place `k` bears, for the bound `B`: the authorities that it holds, with their origins and their leaves, its anchors, and the duty of its content. -/
def Pass.Bears (R : Pass) (E : Nat → Bool) (r : Sense) (B : Allowance) (k : Nat) : Prop := (∀ i < R.p.A.length, R.p.ext ≤ i → ∀ y, (R.p.quit E).A[i]? = some y → y.active = true → y.holder = .place k →
    B (.place (r.q k)) (.holds (r.a i)) ∧ (∀ t ∈ (R.p.quit E).s.ancs i, B (.place (r.q k)) (.origin (r.a t))) ∧ ∀ l ∈ y.footprint, l < R.p.P.length → B (.place (r.q k)) (.direct (r.q l))) ∧
  (∀ i ∈ R.p.s.D k, B (.place (r.q k)) (.anchor (r.a i))) ∧ (R.content E k = some 49 → B (.place (r.q k)) (.duty (r.q k)))

/-- Without external role, the origins of a role are roles, those that the pattern gives (S1 §41). -/
theorem Fit.ancs_roles {p : Pat} {α π : Nat → Nat} {S : SC} {c : Nat} (h : Fit p α π S c) (hk : KInvCA S) (he : p.ext = 0) : ∀ (n i : Nat), i < n → ∀ y, p.A[i]? = some y → y.active = true → ∀ x ∈ S.flat.ancs (α i), ∃ t ∈ p.s.ancs i, x = α t
  | 0, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, i, hn, y, hy, ya, x, hx => by
    obtain ⟨z, hz, hza, hr⟩ := h.row i y (he ▸ Nat.zero_le _) hy
    obtain ⟨-, hzo, -, -, hlt, -⟩ := hr ya
    have hw : WF3 S.flat := hk.1.1.2
    cases ho : y.origin with
    | none =>
      have : S.flat.org (α i) = none := by unfold S3.org; rw [show S.flat.A[α i]? = some z from hz]; exact hzo.trans (by rw [ho]; rfl)
      rw [show S.flat.ancs (α i) = [] from chain_none this] at hx; cases hx
    | some t₀ =>
      have hzo : z.origin = some (α t₀) := by rw [hzo, ho]; rfl
      have h₁ : S.flat.org (α i) = some (α t₀) := by unfold S3.org; rw [show S.flat.A[α i]? = some z from hz]; exact hzo
      have h₂ : p.s.org i = some t₀ := by unfold S3.org; rw [show p.s.A[i]? = some y from hy]; exact ho
      have h₃ := h.down.1 i t₀ h₂
      rw [show S.flat.ancs (α i) = α t₀ :: S.flat.ancs (α t₀) from chain_cons h₁ (hw.origins _ z _ hz hzo)] at hx
      rw [show p.s.ancs i = t₀ :: p.s.ancs t₀ from chain_cons h₂ h₃]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨t₀, .head _, rfl⟩
      · obtain ⟨y₀, hy₀⟩ : ∃ y, p.A[t₀]? = some y := ⟨_, List.getElem?_eq_getElem (hlt t₀ ho)⟩
        obtain ⟨z₀, hz₀, hza₀, -⟩ := h.row t₀ y₀ (he ▸ Nat.zero_le _) hy₀
        have ya₀ : y₀.active = true := by
          obtain ⟨v, hv⟩ := hk.1.2.1.1.2.1 (α i) z _ hz hzo
          cases (show S.A[α t₀]? = some v from hv.1).symm.trans hz₀
          exact hza₀.symm.trans (hv.2.2.2 (hza.trans ya))
        obtain ⟨t, ht, e⟩ := Fit.ancs_roles h hk he n t₀ (by omega) y₀ hy₀ ya₀ x hx
        exact ⟨t, .tail _ ht, e⟩

/-- **The bound covers what the data say** (B4.7.2): if each place that was there before the call and that is still usable is one of the data, whose places are of the current frame. -/
theorem Poised.covered (h : Poised U r R E s) (hown : ∀ k < R.p.P.length, OptP (R.p.P[k]?) (fun y => y.owner = .frame 1) False) (hext : R.p.ext = 0) {st : Shared} (hcl : ∀ q < st.S.P.length, s.S.flat.Usable q → ∃ k < R.p.P.length, q = r.q k) {B : Allowance}
    (hB : ∀ k < R.p.P.length, R.Bears E r B k) {hs : Past Θf Empty} (hC : ∀ d x, Outlives st s (.context d) → (∃ y ∈ hs, y.Creates d) → Actual Θf s (.context d) x → B (.context d) x) : CoversOwn Θf B st hs s := by
  have hf := h.among.here.fit
  have hk := h.among.here.kernel
  have own : ∀ k < R.p.P.length, ∃ y, (R.p.quit E).P[k]? = some y ∧ y.owner = .frame 1 := fun k hk₀ => by
    have := hown k hk₀
    rw [List.getElem?_eq_getElem hk₀] at this
    exact ⟨_, List.getElem?_eq_getElem hk₀, this⟩
  -- a place of the data owns no storage
  have owns : ∀ (k u : Nat) (z : Place), k < R.p.P.length → s.S.P[u]? = some z → z.owner ≠ .place (r.q k) := fun k u z hk₀ hz e => by
    by_cases hin : ∃ k' < R.p.P.length, u = r.q k'
    · obtain ⟨k', hk', rfl⟩ := hin
      obtain ⟨y, hy, ho⟩ := own k' hk'
      obtain ⟨z', hz', -, hi, -⟩ := hf.spot k' y hy
      cases hz.symm.trans hz'
      rw [ho, e] at hi; cases (show Holder.place _ = .frame _ from hi)
    · exact (hf.apart u z hz fun k' hk' e => hin ⟨k', hk', e⟩).2.1 k hk₀ e
  have none' : ∀ {k u : Nat}, k < R.p.P.length → ¬ OwnedIn s.S.P (r.q k) u := fun {k u} hk₀ ho => by
    have : ∀ {u}, OwnedIn s.S.P (r.q k) u → False := fun hu => by
      induction hu with
      | direct m₁ m₂ m₃ =>
        obtain ⟨k', rfl, hp⟩ := (hf.part hk hk₀).1 m₃
        exact owns k' _ _ hp.1 m₁ m₂
      | step _ _ _ ih => exact ih
    exact this ho
  refine ⟨fun q x d ho hb hd => .inr (.inr ?_), hC⟩
  obtain ⟨hq, hu⟩ := ho
  obtain ⟨k₀, hk₀, rfl⟩ := hcl q hq hu
  obtain ⟨k, rfl, hkp⟩ := (hf.part hk hk₀).1 (hb.resolve_right (none' hk₀))
  have hkl : k < R.p.P.length := hkp.1
  obtain ⟨b₁, b₂, b₃⟩ := hB k hkl
  have hself : partOf s.S.P (r.q k) (r.q k) := ⟨hf.lenP k hkl, .inl rfl⟩
  have role : ∀ (a : Nat) (y : Authority), s.S.A[a]? = some y → y.active = true → y.holder = .place (r.q k) → ∃ i v, i < R.p.A.length ∧ R.p.ext ≤ i ∧ a = r.a i ∧ (R.p.quit E).A[i]? = some v ∧ v.active = true ∧ v.holder = .place k ∧ ∀ l, l ∈ y.footprint ↔ ∃ t ∈ v.footprint, t < R.p.P.length ∧ r.q t = l := fun a y hy ya hh => by
    rcases inside_or (R.p.quit E) r.a a with ⟨i, hi, rfl⟩ | hout
    · obtain ⟨v, hv⟩ : ∃ v, (R.p.quit E).A[i]? = some v := ⟨_, List.getElem?_eq_getElem hi.2⟩
      obtain ⟨z, hz, hza, hr⟩ := hf.row i v hi.1 hv
      cases hy.symm.trans hz
      have va := hza.symm.trans ya
      obtain ⟨-, -, h₃, h₄, -, h₆⟩ := hr va
      exact ⟨i, v, by have := hi.2; rwa [Pat.quit_len] at this, hi.1, rfl, hv, va, (image_place h₄ hf hkl (fun r e => hf.holders i r v hi.1 hv e) h₃).1 hh, h₆⟩
    · exact absurd hh ((hf.shut a y hy ya hout).2.2 k hkl)
  refine ⟨r.q k, hb, .inl hself, ?_⟩
  cases d with
  | holds a =>
    obtain ⟨y, hy, ya, hh⟩ := hd
    obtain ⟨i, v, h₁, h₂, rfl, h₃, h₄, h₅, -⟩ := role a y hy ya hh
    exact ⟨_, rfl, (b₁ i h₁ h₂ v h₃ h₄ h₅).1⟩
  | origin x =>
    obtain ⟨a, y, hy, ya, hh, hx⟩ := hd
    obtain ⟨i, v, h₁, h₂, rfl, h₃, h₄, h₅, -⟩ := role a y hy ya hh
    obtain ⟨t, ht, rfl⟩ := hf.ancs_roles hk hext _ i (Nat.lt_succ_self _) v h₃ h₄ x hx
    exact ⟨_, rfl, (b₁ i h₁ h₂ v h₃ h₄ h₅).2.1 t ht⟩
  | direct l =>
    obtain ⟨a, y, hy, ya, hh, hl⟩ := hd
    obtain ⟨i, v, h₁, h₂, rfl, h₃, h₄, h₅, h₆⟩ := role a y hy ya hh
    obtain ⟨t, ht, htl, rfl⟩ := (h₆ l).1 hl
    exact ⟨_, .inl ⟨hself, rfl⟩, (b₁ i h₁ h₂ v h₃ h₄ h₅).2.2 t ht htl⟩
  | owns u =>
    obtain ⟨⟨z, hz, ho⟩, -⟩ := hd
    exact absurd ho (owns k u z hkl hz)
  | anchor x =>
    obtain ⟨j, hj, rfl⟩ := ((hf.deps k hkl).1 x).1 hd
    exact ⟨_, rfl, b₂ j hj⟩
  | duty u =>
    obtain ⟨rfl, ho, hmin⟩ := hd
    refine ⟨_, rfl, b₃ ?_⟩
    obtain ⟨-, l, hl, hv⟩ := owing_iff.1 ho
    obtain ⟨t, ht, rfl⟩ := (hf.region hk hkl).1 hl
    have htl := region_lt ht
    have hlf := (mem_footprint.1 ht).2.1
    have hpt : partOf s.S.P (r.q t) (r.q k) := (hf.part hk hkl).2 ⟨t, rfl, (mem_footprint.1 ht).2.2⟩
    have hot : Owing Θf s (r.q t) := owing_iff.2 ⟨usable_of_partOf hk.1.1.2 _ _ _ (Nat.lt_succ_self _) hpt ho.1, r.q t, mem_footprint.2 ⟨hf.lenP t htl, (hf.leaf htl).2 hlf, hf.lenP t htl, .inl rfl⟩, hv⟩
    have htk : t = k := Classical.byContradiction fun hne => hmin (r.q t) hpt (fun e => hne (hf.injP t htl k hkl e)) hot
    subst htk
    have hc := h.contents t hkl hlf
    rw [Pass.fills_at hkl] at hc
    cases hcv : R.content E t with
    | none => rw [hcv] at hc; exact absurd hv hc
    | some v => rw [hcv] at hc; exact congrArg some (h.reads.due.1 (Option.some.inj (hc.symm.trans hv)))
  | pin o =>
    obtain ⟨ob, hob, oa, -, hl⟩ := hd
    have := hf.pins k hkl
    unfold S3.pin at this
    exact absurd (List.any_eq_false.1 this ob (List.mem_of_getElem? hob)) (by simp [oa, hl])
  | indirect | parent => exact hd.elim

end

/-! ## The public contract of such a function (B4.3; B7.1) -/

/-- The data of the contract: the signature; for each case, what the state of the caller contains before the O6, with the operands, and what it contains after the O7, in one of several ways; the number of the first roles that the outcomes keep; and the bound (B4.7.2). -/
structure Visit where
  sig : Sig
  ins : List (Pass × Entering)
  outs : Nat → List Pass
  keep : Nat := 0
  bound : Nat → Sense → Shared → Allowance := fun _ _ _ _ _ => False

/-- What the created contexts of the program are: the contracts of their tasks, and the uses `ρ` of these contracts. -/
def staff (tasks : Nat → Option (Task (Θo []) Empty)) (ρ : Roster) : Ground [] := { ctx := 0, tasks := tasks, cast := ρ }

/-- **The public contract** (B4.3; B4.7.2; B7.1), for the created contexts `ρ`. The logical parameters are the case and the interpretation of the roles. Before: the entry calls, and its state contains the data of the case. On each prefix, and at the end: each operation touches the own things of the context only, and is disciplined. After: the state
contains the data of an outcome, whichever tasks have ended; the caller has its activations again; the first roles, the places and the codes are the same. No `trap` is permitted. -/
def Visit.pact (K : Visit) (tasks : Nat → Option (Task (Θo []) Empty)) (ρ : Roster) : Pact (Θo []) Empty where
  sig := K.sig
  Param := Nat × Sense
  pre lam c t st := c = 0 ∧ ∃ x ∈ K.ins[lam.1]?, t = x.2.on lam.2 ∧ Scene (staff tasks ρ) lam.2 x.1 st
  during _ _ _ _ h := (∀ y ∈ h, Aside 0 [] [] y.pre y.post) ∧ (⟨tasks, ρ⟩ : Crew (Θo []) Empty).Governed 0 h
  halts _ _ _ _ _ _ := False
  post lam _ _ st i h st' := (i = .returned ∧ (∀ y ∈ h, Aside 0 [] [] y.pre y.post) ∧ (⟨tasks, ρ⟩ : Crew (Θo []) Empty).Governed 0 h) ∧ st'.S.stk 0 = st.S.stk 0 ∧ ∃ R ∈ K.outs lam.1, ∃ a : Nat → Nat, (∀ k < K.keep, a k = lam.2.a k) ∧ Scene (staff tasks ρ) ⟨a, lam.2.q, lam.2.v⟩ R st'
  bound _ lam _ _ st := K.bound lam.1 lam.2 st

/-- The judgment of the code of the entry, or of a function that it calls, against the contracts `P`. -/
def callWeave (P : Nat → Option (Pact (Θo []) Empty)) (ts : Roll) (m : Mach) (ρ : Roster) (ds : List Nat) : Weave (Θo []) := { entryWeave ts m ρ ds with pacts := P }

section
variable {P : Nat → Option (Pact (Θo []) Empty)} {ts : Roll} {m : Mach} {ρ : Roster}

/-- The data of a callee fit these terms, as those of the entry (`entry_tends`). -/
theorem call_tends {G : Loom []} {r : Sense} {U₀ : Ground []} {ds : List Nat} (hU : (U₀.ctx = 0 ∧ U₀.old = 0) ∧ U₀.tasks = (concert (Φ := []) ts).tasks ∧ U₀.cast = ρ) (hK : Knows G.K r.q r.v)
    (hG : G.K.out = [] ∧ G.sent = false ∧ G.L = [] ∧ G.Y = [] ∧ (G.errands = hired ts ∨ G.errands = fun _ => none) ∧ (∀ x ∈ G.dest, x < G.n) ∧ G.flags = []) (hd : ds = G.dest.map r.a) : Tends (callWeave P ts m ρ ds) G U₀ r := by
  obtain ⟨⟨u₁, u₂⟩, u₃, u₄⟩ := hU
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := hG
  refine ⟨u₁.symm, hK, g₁, by rw [g₄]; nofun, fun k => by rw [g₇]; exact ⟨fun h => absurd h List.not_mem_nil, fun h => absurd h List.not_mem_nil⟩, fun s s' h => ?_, fun _ => u₁, fun _ _ => by rw [u₂]; exact Nat.zero_le _, fun h => absurd u₂ h, ⟨u₃, u₄, fun f K h => ?_⟩, fun _ _ _ => trivial, fun _ => ⟨g₃, g₄⟩, ⟨hd, g₆⟩, fun {l d o s s'} hl ho => ?_⟩
  · rw [g₂]
    rw [u₁] at h ⊢
    rcases concert_step h with e | ⟨h₁, h₂, h₃, -⟩
    · exact .inl e
    · refine .inr ⟨h₁, h₂, ?_⟩
      obtain ⟨a, u, K, k₁, k₂, k₃, k₄, k₅⟩ := h₃
      exact ⟨a, u, K, k₁, k₂, by rw [u₄]; exact k₃, by rw [u₃]; exact k₄, k₅⟩
  · rcases g₅ with g₅ | g₅
    · rw [g₅] at h; show (hired ts f).map _ = _; rw [h]; rfl
    · rw [g₅] at h; cases h
  · rw [u₁]
    refine ⟨fun y hy => ?_, Crew.governed_snoc hl.2 (fun d' o' e => ?_) (confined_free _)⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hl.1 y hy
      · cases List.mem_singleton.1 hy
        have := ho.aside
        rw [u₁, g₃, g₄] at this
        exact this
    · cases (show (⟨.op _ (.core d) _ _ _, s, s'⟩ : Rec (Θo []) Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); have := ho.orderly; rw [u₁] at this; exact this

/-- The table of the program. -/
def callTable (P : Nat → Option (Pact (Θo []) Empty)) (ts : Roll) (m : Mach) (ρ : Roster) : Table (Θo []) Empty := (weaving (callWeave P ts m ρ [])).table

/-- **A derivation of the code gives the conformity** for one use of the contract (B4.3; B4.6.1; B7.1): the start, what the prefixes owe, and the end with the delivery and the O7. -/
theorem implements_of {F : Func (Θo []) Empty} {e : Engaged (Θo []) Empty} {W : Weave (Θo [])} (hWe : W = callWeave P ts m ρ (e.args.dest.toList.map (·.1))) (hctx : e.ctx = 0) {P₀ : Guise W} {Q : Option Way → Guise W} (hW : Weft W m true [] P₀ (F.code e.auth e.place e.args) Q) (hf : Frag W (·.isNone) (F.code e.auth e.place e.args))
    (arr : ∀ o w st, Succ 0 (e.enter F) e.st o w st → W.owed [Rec.of 0 (e.enter F) o e.st st] ∧ P₀.holds [] [Rec.of 0 (e.enter F) o e.st st] ⟨F.env e.auth e.place e.args, none, st⟩) (hdu : ∀ h, W.owed h → e.During h)
    (hend : ∀ l pt, W.owed l → (Q none).holds [] l pt → Paced ((callTable P ts m ρ).rely 0) e.st l pt.st → match F.delivery e.auth e.place e.args with
      | none => e.Leaves (callTable P ts m ρ).crew l pt.st
      | some v => Legal 0 (v.demand : Demand (Θo [])) pt.st ∧ ∃ M : Guise W, (∀ o w st', Adm m (v.demand : Demand (Θo [])) pt.st o → Succ 0 (v.demand : Demand (Θo [])) pt.st o w st' → W.owed (l ++ [Rec.of 0 v.demand o pt.st st']) ∧ M.holds [] (l ++ [Rec.of 0 v.demand o pt.st st']) ⟨pt.env, pt.pay, st'⟩) ∧
          ∀ l' pt', W.owed l' → M.holds [] l' pt' → Paced ((callTable P ts m ρ).rely 0) e.st l' pt'.st → e.Leaves (callTable P ts m ρ).crew l' pt'.st) :
    Implements (callTable P ts m ρ) (Ext.empty (Θo [])) m F e (weaving W) (under W true [] P₀) (outs W true [] (·.isNone) Q) [] := by
  subst hWe
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => h, by rw [hctx]; exact hW _ hf, fun _ h => absurd h List.not_mem_nil, fun _ => rfl, fun o w st _ hs => ?_, fun B L pt h => B.2.1 L pt h, fun L h hm hD => hdu h (hD h hm), fun _ _ _ h => h.elim, fun _ h _ _ ht => absurd ht concert_silent, fun d hd k Rs pt hg => hg d.1 (List.mem_map_of_mem (Option.mem_toList.2 hd)), fun B hB h pt hp hpa => ?_⟩
  · rw [hctx] at hs ⊢
    obtain ⟨h₁, h₂⟩ := arr o w st hs
    exact ⟨[], _, ⟨rfl, rfl⟩, h₁, h₂⟩
  · obtain ⟨-, rfl⟩ := outs_some hB
    obtain ⟨as, h', ⟨rfl, hL⟩, ho, hq⟩ := hp
    cases hL
    rw [hctx] at hpa ⊢
    have := hend h pt ho hq hpa
    split at this
    · rename_i hd; rw [hd]; exact this
    · rename_i v hd
      rw [hd]
      obtain ⟨h₁, M, h₂, h₃⟩ := this
      refine ⟨h₁, under _ true [] M, fun pt st' h hr => ?_, fun o w st' ha hs => ⟨[], _, ⟨rfl, rfl⟩, h₂ o w st' ha hs⟩, fun h' pt' hp' hpa' => ?_⟩
      · exact kept (W := callWeave P ts m ρ (e.args.dest.toList.map (·.1))) _ pt st' h hr
      · obtain ⟨as', h'', ⟨rfl, hL'⟩, ho', hq'⟩ := hp'
        cases hL'
        exact h₃ h' pt' ho' hq' hpa'

/-- The contracts of these tasks declare nothing that survives them (B7.10), so that a call has nothing to add for them. -/
theorem concert_declares {h : Past (Θo []) Empty} {st : Shared} {B : Allowance} : (⟨(concert (Φ := []) ts).tasks, ρ⟩ : Crew (Θo []) Empty).Declares h st B := fun _ u K hK _ _ _ hb => by
  obtain ⟨K', -, e⟩ := Option.map_eq_some_iff.1 (show (hired ts u.fn).map (·.task []) = some K from hK.2.2)
  subst e; exact hb.elim

/-- **The end of the callee satisfies its contract** (B4.6.1, steps 4 and 5; B4.7.2; B7.1): from the data at the end of its code, once its result is delivered, the O7 is legal, and each state after it is one of an outcome, whose survivors the bound covers. The requirements on a receiver by `end self` are a premise. -/
theorem Visit.leaves {K : Visit} {n : Nat} {r : Sense} {t : Entering} {st s₀ : Shared} {G : Loom []} {N M : Nat} {R out : Pass} {ia : List Nat} {E : Nat → Bool} {α : Nat → Nat} {env : Env} {pay : Option LVal} {l : Past (Θo []) Empty} {g : Nat} (hrd : Reads r.v) (hstk : st.S.stk 0 = [g, 0]) (hG : G.sent = false)
    (h : Stands G ((staff (concert (Φ := []) ts).tasks ρ).under st) (r.deep N M st) R E α ⟨env, pay, s₀⟩) (hsa : Sane [] s₀) (ho : (∀ y ∈ l, Aside 0 [] [] y.pre y.post) ∧ (⟨(concert (Φ := []) ts).tasks, ρ⟩ : Crew (Θo []) Empty).Governed 0 l) (hl : R.Leaves out ia) (hmem : out ∈ K.outs n) (hsig : K.sig.channel = none) (hNM : out.p.P.length ≤ M ∧ K.keep ≤ G.n ∧ K.keep ≤ N ∧ ∀ k < K.keep, ia.getD k 0 = k)
    (hown : ∀ k < out.p.P.length, OptP (out.p.P[k]?) (fun y => y.owner = .frame 1) False) (hext : out.p.ext = 0)
    (hrest : ∀ o w st', Succ 0 (.exit : Demand Θf) s₀ o w st' → Poised (staff (concert (Φ := []) ts).tasks ρ) ⟨fun j => α (ia.getD j 0), r.q, r.v⟩ out E st' →
      (∀ q < st.S.P.length, st'.S.flat.Usable q → ∃ k < out.p.P.length, q = r.q k) ∧ (∀ k < out.p.P.length, out.Bears E ⟨fun j => α (ia.getD j 0), r.q, r.v⟩ (K.bound n r st) k) ∧
        (∀ d x, Outlives st st' (.context d) → (∃ y ∈ l ++ [Rec.of 0 .exit o s₀ st'], y.Creates d) → Actual (Θo []) st' (.context d) x → K.bound n r st (.context d) x) ∧
        (K.sig.endSelf = true → ∃ p, t.receiver = some p ∧ Relinquished (K.bound n r st) K.sig t p st .returned (l ++ [Rec.of 0 .exit o s₀ st']) st' ∧ Stationary (Θo []) st p (l ++ [Rec.of 0 .exit o s₀ st']))) :
    (⟨K.pact (concert (Φ := []) ts).tasks ρ, (n, r), 0, t, st⟩ : Engaged (Θo []) Empty).Leaves (callTable P ts m ρ).crew l s₀ := by
  obtain ⟨hleg, hsu⟩ := h.leaves (U := staff (concert (Φ := []) ts).tasks ρ) (r₀ := r) (f := st.S.nF) (g := g) hG ⟨rfl, rfl, rfl⟩ (by show some (st.S.nF, st.S.stk 0) = _; rw [hstk]) hsa hl ⟨hrd, rfl, fun k hk => (onto_old (Nat.lt_of_lt_of_le hk hNM.1)).symm⟩
  refine ⟨hleg, fun o w st' hs => ?_⟩
  obtain ⟨has, hp, hback⟩ := hsu o w st' hs
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hrest o w st' hs hp
  refine ⟨.returned, ?_, ⟨⟨rfl, fun y hy => (List.mem_append.1 hy).elim (ho.1 y) fun hy => by cases List.mem_singleton.1 hy; exact has, Crew.governed_snoc ho.2 (fun d' o' e => by cases (show (⟨.op _ (.core .exit) _ _ _, _, _⟩ : Rec (Θo []) Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); trivial) (confined_free _)⟩, hback.trans hstk.symm, out, hmem, fun j => α (ia.getD j 0), fun k hk => ?_, E, hp⟩, hp.covered hown hext h₁ h₂ h₃, h₄, concert_declares⟩
  · show K.sig.Gives t st' .returned
    unfold Sig.Gives; rw [hsig]
  · show α (ia.getD k 0) = r.a k
    rw [hNM.2.2.2 k hk, h.lits.1 k (Nat.lt_of_lt_of_le hk hNM.2.1)]
    exact onto_old (Nat.lt_of_lt_of_le hk hNM.2.2.1)

/-- Each usable place of a state whose created contexts have all been awaited is one of the data: the base owns none. -/
theorem Poised.closed {U : Ground []} {r : Sense} {R : Pass} {E : Nat → Bool} {s : Shared} (h : Poised U r R E s) (hm : ∀ kd ∈ R.kids, kd.met = true) : ∀ q, s.S.flat.Usable q → ∃ k < R.p.P.length, q = r.q k := fun q hu => by
  obtain ⟨⟨g, hstk⟩, hbl⟩ := h.based
  obtain ⟨f, hf, hfr⟩ := hu.frameOf
  obtain ⟨d, hd⟩ := SC.mem_frames.1 (show f ∈ s.S.frames from hfr)
  have hd₀ : d = 0 := Classical.byContradiction fun hne => by
    have hl : s.S.Live d := SC.live_of_stk (List.ne_nil_of_mem hd)
    have hdl : d < s.S.C.length := lifeOf_ne_none.1 (by rw [live_iff_life.1 hl]; nofun)
    obtain ⟨j, rfl⟩ : ∃ j, d = kidOf j := ⟨d - 1, by unfold kidOf; omega⟩
    have hj : j < R.kids.length := by have := h.count; unfold kidOf at hdl; omega
    obtain ⟨u, hu⟩ := h.kids j _ (List.getElem?_eq_getElem hj)
    exact not_live_of_done (hu.ended.1 (hu.met (hm _ (List.getElem_mem hj)))) hl
  subst hd₀
  rw [hstk] at hd
  rcases List.mem_cons.1 hd with rfl | hd
  · obtain ⟨k, hk, e, -⟩ := h.among.here.fit.framed (r := q) (by rw [SC.view_top hstk]; exact hf)
    exact ⟨k, hk, e⟩
  · cases List.mem_singleton.1 hd
    have : ∀ {q f}, FrameOf s.S.flat q f → f ≠ 0 := fun hq => by
      induction hq with
      | frame hz ho => exact fun e => hbl.2 _ _ hz (ho.trans (by rw [e]))
      | place _ _ _ ih => exact ih
    exact (this hf rfl).elim

/-- Along the operations of the callee and the permitted steps between them, a place that is usable was already (S1 §40). -/
theorem paced_back {st s : Shared} {l : Past (Θo []) Empty} (hk : KInvCA st.S) (h : Paced ((callTable P ts m ρ).rely 0) st l s) : KInvCA s.S ∧ st.S.P.length ≤ s.S.P.length ∧ ∀ q < st.S.P.length, s.S.flat.Usable q → st.S.flat.Usable q := by
  have step : ∀ {b : Nat} {d : Demand (Θo [])} {o : Obs} {w : Edge × Option LVal} {s s' : Shared}, Succ b d s o w s' → (KInvCA s.S ∧ st.S.P.length ≤ s.S.P.length ∧ ∀ q < st.S.P.length, s.S.flat.Usable q → st.S.flat.Usable q) →
      KInvCA s'.S ∧ st.S.P.length ≤ s'.S.P.length ∧ ∀ q < st.S.P.length, s'.S.flat.Usable q → st.S.flat.Usable q := fun hs ⟨h₁, h₂, h₃⟩ =>
    ⟨Quiet.succ_kernel (show DDSound (Θo []).ks.toK from fun _ _ h => h.elim) h₁ hs, Nat.le_trans h₂ (succ_extends hs).len, fun q hq hu => h₃ q hq ((succ_usable h₁ hs (Nat.lt_of_lt_of_le hq h₂)).1 hu).1⟩
  induction h with
  | start => exact ⟨hk, Nat.le_refl _, fun _ _ h => h⟩
  | wait _ hr ih =>
    rcases concert_step (ts := ts) (m := m) (ρ := ρ) hr with e | ⟨-, ⟨b, d, o, w, -, hs⟩, -⟩
    · subst e; exact ih
    · exact step hs ih
  | done hg _ ih =>
    obtain ⟨c, d, o, w, -, hs⟩ := hg
    exact step hs ih

end

section
variable {U : Ground []} {r : Sense} {R : Pass} {E : Nat → Bool} {s : Shared}

/-- What belongs to a place of the data, whose places are all of the current frame, is one of its parts: it owns no storage. -/
theorem Poised.belongs (h : Poised U r R E s) (hown : ∀ k < R.p.P.length, OptP (R.p.P[k]?) (fun y => y.owner = .frame 1) False) {k₀ x : Nat} (hk₀ : k₀ < R.p.P.length) (hb : Belongs s.S (r.q k₀) x) : ∃ k, x = r.q k ∧ partOf R.p.P k k₀ := by
  have hf := h.among.here.fit
  have hk := h.among.here.kernel
  have owns : ∀ (k u : Nat) (z : Place), k < R.p.P.length → s.S.P[u]? = some z → z.owner ≠ .place (r.q k) := fun k u z hk₀ hz e => by
    by_cases hin : ∃ k' < R.p.P.length, u = r.q k'
    · obtain ⟨k', hk', rfl⟩ := hin
      have ho := hown k' hk'
      rw [List.getElem?_eq_getElem hk'] at ho
      obtain ⟨z', hz', -, hi, -⟩ := hf.spot k' _ (show (R.p.quit E).P[k']? = some (R.p.P[k']) from List.getElem?_eq_getElem hk')
      cases hz.symm.trans hz'
      rw [show (R.p.P[k']).owner = .frame 1 from ho, e] at hi; cases (show Holder.place _ = .frame _ from hi)
    · exact (hf.apart u z hz fun k' hk' e => hin ⟨k', hk', e⟩).2.1 k hk₀ e
  rcases hb with hb | hb
  · obtain ⟨k, e, hp⟩ := (hf.part hk hk₀).1 hb; exact ⟨k, e, hp⟩
  · have : ∀ {u}, OwnedIn s.S.P (r.q k₀) u → False := fun hu => by
      induction hu with
      | direct m₁ m₂ m₃ =>
        obtain ⟨k', rfl, hp⟩ := (hf.part hk hk₀).1 m₃
        exact owns k' _ _ hp.1 m₁ m₂
      | step _ _ _ ih => exact ih
    exact (this hb).elim

/-- A place that owes an end has a leaf whose content is 49, for the data. -/
theorem Poised.owing (h : Poised U r R E s) {k : Nat} (hk : k < R.p.P.length) (ho : Owing (Θo []) s (r.q k)) : ∃ t, partOf R.p.P t k ∧ Owing (Θo []) s (r.q t) ∧ R.content E t = some 49 := by
  have hf := h.among.here.fit
  have hkk := h.among.here.kernel
  obtain ⟨-, l, hl, hv⟩ := owing_iff.1 ho
  obtain ⟨t, ht, rfl⟩ := (hf.region hkk hk).1 hl
  have htl := region_lt ht
  have hlf := (mem_footprint.1 ht).2.1
  have hpt : partOf s.S.P (r.q t) (r.q k) := (hf.part hkk hk).2 ⟨t, rfl, (mem_footprint.1 ht).2.2⟩
  refine ⟨t, (mem_footprint.1 ht).2.2, owing_iff.2 ⟨usable_of_partOf hkk.1.1.2 _ _ _ (Nat.lt_succ_self _) hpt ho.1, r.q t, mem_footprint.2 ⟨hf.lenP t htl, (hf.leaf htl).2 hlf, hf.lenP t htl, .inl rfl⟩, hv⟩, ?_⟩
  have hc := h.contents t htl hlf
  rw [Pass.fills_at htl] at hc
  cases hcv : R.content E t with
  | none => rw [hcv] at hc; exact absurd hv hc
  | some v => rw [hcv] at hc; exact congrArg some (h.reads.due.1 (Option.some.inj (hc.symm.trans hv)))

/-- The place that bears a duty itself is the leaf whose content is 49. -/
theorem Poised.bearer (h : Poised U r R E s) {k : Nat} (hk : k < R.p.P.length) (ho : Bearer (Θo []) s (r.q k)) : R.content E k = some 49 := by
  obtain ⟨t, hp, hot, hc⟩ := h.owing hk ho.1
  have hf := h.among.here.fit
  have htk : t = k := Classical.byContradiction fun hne => ho.2 (r.q t) ((hf.part h.among.here.kernel hk).2 ⟨t, rfl, hp⟩) (fun e => hne (hf.injP t hp.1 k hk e)) hot
  rw [← htk]; exact hc

end

/-! ## The duty of a receiver (B2.3.2; B5.6.4) -/

/-- The leaf `q` bears a due duty by itself: it is usable, initialized, and contains 49. -/
structure Due (s : Shared) (q : Nat) : Prop where
  owes : Owing (Θo []) s q
  leaf : region s.S q = [q]
  mark : s.V q = some 49
  init : s.S.I q = .init

/-- The mark of the role `k`, for the data `R`, whichever tasks have ended. -/
def Pass.Marks (R : Pass) (k : Nat) : Prop := k < R.p.P.length ∧ footprint R.p.P k = [k] ∧ R.p.s.Usable k ∧ R.p.s.I k = .init ∧ ∀ E ∈ R.endings, R.content E k = some 49

instance (R : Pass) (k : Nat) : Decidable (R.Marks k) := by unfold Pass.Marks; infer_instance

section
variable {R : Pass} {E : Nat → Bool} {α π ν : Nat → Nat} {s : Shared} {c k : Nat}

theorem Here.due (h : Here (R.p.quit E) α π s c) (hE : E ∈ R.endings) (hV : Contents R.p π ν (R.fills E) s) (hν : Reads ν) (hk : R.Marks k) : Due s (π k) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hk
  have hlf : isLeaf R.p.P k := (mem_footprint.1 (by rw [h₂]; exact .head _ : k ∈ footprint R.p.P k)).2.1
  have hu : s.S.flat.Usable (π k) := h.fit.usable h.live ((S3.Usable.congr (s := R.p.s) (s' := (R.p.quit E).s) rfl rfl rfl).2 h₃)
  have hr : region s.S (π k) = [π k] := fit_cell h.fit h₁ h₂
  have hm : s.V (π k) = some 49 := by
    have := hV k h₁ hlf
    rw [Pass.fills_at h₁, h₅ E hE] at this
    rw [show s.V (π k) = some (ν 49) from this, hν.lit (by decide)]
  exact ⟨owing_iff.2 ⟨hu, π k, by rw [hr]; exact .head _, hm⟩, hr, hm, (h.fit.init k h₁ hlf).trans h₄⟩

/-- **The course of the duty that was at `d`**, along the operations `l` from the state `st` (B5.6.4): it is due at a leaf, or it has been discharged; and no other context has touched it between two operations. -/
structure Tracks (st : Shared) (p d : Nat) (o : Option Nat) (l : Past (Θo []) Empty) : Prop where
  course : Course d l o
  still : Stationary (Θo []) st p l
  due : ∀ q, o = some q → Due (lastOf st l) q

/-- One more operation: the duty stays with its value, moves with it, or is discharged. -/
theorem Tracks.next {st : Shared} {p d : Nat} {o o' : Option Nat} {l : Past (Θo []) Empty} {x : Rec (Θo []) Empty} (h : Tracks st p d o l) (hone : ∀ r, Belongs st.S p r → Bearer (Θo []) st r → r = d) (hpre : ∀ q, o = some q → Due x.pre q) (hpost : ∀ q, o' = some q → Due x.post q)
    (hc : Course d (l ++ [x]) o') : Tracks st p d o' (l ++ [x]) := by
  refine ⟨hc, fun r hb hr h₀ y h₁ q e hq => ?_, fun q e => by rw [lastOf_snoc]; exact hpost q e⟩
  obtain rfl := hone r hb hr
  rcases List.eq_nil_or_concat h₁ with rfl | ⟨h₂, z, rfl⟩
  · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
    cases e'
    have ho := h.course.unique hq
    have g₁ := hpre q ho
    have g₂ := h.due q ho
    refine ⟨g₁.owes, fun l' hl' => ?_⟩
    rw [g₁.leaf] at hl'
    cases List.mem_singleton.1 hl'
    exact ⟨g₁.mark.trans g₂.mark.symm, g₁.init.trans g₂.init.symm⟩
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
    obtain ⟨rfl, -⟩ := List.append_inj' e rfl
    exact h.still r hb hr h₀ y h₂ q rfl hq

theorem Tracks.start {st : Shared} {p d : Nat} (h : Due st d) : Tracks st p d (some d) [] :=
  ⟨.start, fun _ _ _ h₀ x h₁ _ e => (by cases h₀ <;> cases e), fun q e => by cases e; exact h⟩

/-- The request moves no value and writes no leaf. -/
def _root_.Ern.ControlFlow.Demand.leavesValues : Demand (Θo []) → Prop
  | .transfer _ _ _ _ | .write _ _ _ | .store _ _ _ _ | .rmw _ _ _ _ _ | .cas _ _ _ _ _ _ _ | .launch _ _ _ => False
  | _ => True

theorem bears_still {c : Nat} {d : Demand (Θo [])} {o : Obs} {s s' : Shared} {q : Nat} (hd : d.leavesValues) (hq : Owing (Θo []) s' q) : (Rec.of c d o s s' : Rec (Θo []) Empty).Bears q q := by
  refine ⟨hq, ?_⟩
  cases d <;> first | exact hd.elim | rfl

end

section
variable {W : Weave (Θo [])} {G : Loom []} {U₀ : Ground []} {r : Sense} {m : Mach} {hT : Tends W G U₀ r} {R R' : Pass} {h : Head (Θo []) Empty} {x : Option Nat} {st : Shared} {p d : Nat}

/-- The fact of the data, with the course of a duty: at the role `k`, or discharged. -/
def Loom.tracked (G : Loom []) (U₀ : Ground []) (r : Sense) (hT : Tends W G U₀ r) (R : Pass) (st : Shared) (p d : Nat) (k : Option Nat) : Sure W where
  holds l pt := (G.fact U₀ r hT R).holds l pt ∧ Tracks st p d (k.map r.q) l
  steady l pt s' hp hr := ⟨(G.fact U₀ r hT R).steady l pt s' hp.1 hr, hp.2⟩

theorem fact_due {l : Past (Θo []) Empty} {pt : Point} (hf : (G.fact U₀ r hT R).holds l pt) {k : Nat} (hk : R.Marks k) : Due pt.st (r.q k) := by
  obtain ⟨-, E, α, V, hsa, hV, hst⟩ := hf
  cases overlay_same hV
  rw [over_same hsa] at hst
  exact hst.among.here.due hst.ending hst.contents hT.known.reads hk

/-- **An operation that follows the duty** (B5.6.4): the premise says what this operation does of it. -/
theorem Asks.tracked (H : Asks W m (G.fact U₀ r hT R) h x (G.fact U₀ r hT R')) (hctx : W.ctx = 0) (hone : ∀ r, Belongs st.S p r → Bearer (Θo []) st r → r = d) {k k' : Option Nat} (hk : ∀ i, k = some i → R.Marks i) (hk' : ∀ i, k' = some i → R'.Marks i)
    (hstep : ∀ l pt d' o w st', (G.fact U₀ r hT R).holds l pt → h.request pt.env = some (.core d') → Succ 0 d' pt.st o w st' → (G.fact U₀ r hT R').holds (l ++ [Rec.of 0 d' o pt.st st']) ⟨ControlFlow.bind pt.env x w.2, pt.pay, st'⟩ → Course d l (k.map r.q) → Course d (l ++ [Rec.of 0 d' o pt.st st']) (k'.map r.q)) :
    Asks W m (G.tracked U₀ r hT R st p d k) h x (G.tracked U₀ r hT R' st p d k') := by
  rintro l pt ho ⟨hf, htr⟩
  obtain ⟨d', h₁, h₂, h₃, h₄⟩ := H l pt ho hf
  refine ⟨d', h₁, h₂, h₃, fun o w st' ha hs => ?_⟩
  obtain ⟨g₁, g₂, g₃⟩ := h₄ o w st' ha hs
  rw [hctx] at g₂ g₃ hs ⊢
  refine ⟨g₁, g₂, g₃, htr.next hone (fun q e => ?_) (fun q e => ?_) (hstep l pt d' o w st' hf h₁ hs g₃ htr.course)⟩
  · obtain ⟨i, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    exact fact_due hf (hk i rfl)
  · obtain ⟨i, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    exact fact_due g₃ (hk' i rfl)

/-- The same for a request that moves no value and writes no leaf. -/
theorem Asks.tracked_still (H : Asks W m (G.fact U₀ r hT R) h x (G.fact U₀ r hT R')) (hctx : W.ctx = 0) (hone : ∀ r, Belongs st.S p r → Bearer (Θo []) st r → r = d) {k : Nat} (hk : R.Marks k) (hk' : R'.Marks k) (hd : ∀ env d', h.request env = some (.core d') → d'.leavesValues) :
    Asks W m (G.tracked U₀ r hT R st p d (some k)) h x (G.tracked U₀ r hT R' st p d (some k)) :=
  Asks.tracked H hctx hone (fun _ e => by cases e; exact hk) (fun _ e => by cases e; exact hk') fun _ pt d' _ _ _ _ h₁ _ hf' hc => .borne hc (bears_still (hd pt.env d' h₁) (fact_due hf' hk').owes)

end

end Ern.Corpus.ControlFlow.Roles
