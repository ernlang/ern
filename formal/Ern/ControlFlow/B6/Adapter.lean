import Ern.ControlFlow.B6.SymPlan
import Ern.ControlFlow.B5.PlanKernel

/-!
# B6 — trace adapter: identities taken from the kernel (B6.3.4; B5.11.4; S1 §42)

Level 2 of block B6 of the control flow design text: the instantiation of a symbolic plan by the
identities that the kernel actually creates. This module cites the kernel relation
(`KernelOp.Step`); it does not filter refusals: a run is a list of accepted steps, and the next
request, refused or not, is instantiated by the table of that run only.

* `made`: the authorities and the places that an accepted step created, read on the two states
  (S1 §42: an identity is never reused; the lists only grow).
* `CtxAgree`, `step_counts`: the counters `Ctx` of block B4 agree with the real state; every
  accepted step moves them as `Ctx.next` predicts. This is the correspondence of `elabCall` (which
  numbers by `Ctx.next` and `rootTable`) with the creations of the kernel, under the agreement of
  its seed `Ctx` with the state the call starts from.
* `made_step`: the creations of an accepted step are those `Ctx.next` predicts from the state.
* `derive_made`: the authority created by an accepted `O1` is the fresh identity `|A|`, with the
  operands of the step (S1 §60).
* `SRun`: a run of a symbolic plan: each step instantiated by the table of the creations of the
  executed prefix, then accepted by the kernel; the table grows by the creations read on the
  states.
* `srun_len`, `srun_prefix`, `res_mono`, `res_none_beyond`, `res_exact`, `inst_scoped`: the
  resolution exactness of B6.3.4: a reference to the step `j` of the executed prefix resolves to
  the identity that step actually created, or to nothing when it created no such identity; a
  reference to a step not executed resolves to nothing; resolutions never change along the run;
  the next request is instantiated by the executed prefix only.

Not represented: the number of identities a shape creates is read from the shape (`rootCount`)
and from the state; the arena registry is not part of `S3` (S1 Part XIV) and is not consulted.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.MemoryModel.Access
open Ern.ControlFlow.B4 (KOp KMode PStep Ctx rootCount)
open Ern.ControlFlow.B5 (kop toMode)

/-- **The creations of an accepted step** (B6.3.4; S1 §42): the authorities and the places
appended between the two states. -/
def made (s s' : S3) : List Nat × List Nat :=
  ((List.range (s'.A.length - s.A.length)).map (s.A.length + ·),
   (List.range (s'.P.length - s.P.length)).map (s.P.length + ·))

/-- The counters of block B4 agree with a state (S1 §42, §47, §72). -/
def CtxAgree (c : Ctx) (s : S3) : Prop :=
  c.nA = s.A.length ∧ c.nP = s.P.length ∧ c.nF = s.nF

/-- The counters read on a state. -/
def ctxOf (s : S3) : Ctx := ⟨s.A.length, s.P.length, s.nF⟩

theorem ctxOf_agree (s : S3) : CtxAgree (ctxOf s) s := ⟨rfl, rfl, rfl⟩

theorem ctxAgree_eq {c : Ctx} {s : S3} (h : CtxAgree c s) : c = ctxOf s := by
  obtain ⟨h1, h2, h3⟩ := h; cases c; simp_all [ctxOf]

/-- The root elements of a shape, counted by the kernel (`rootIdx`) and by block B4
(`rootCount`), are the same number. -/
theorem rootIdx_length (ls : LocalShape) : (rootIdx ls.toShape).length = rootCount ls := by
  have key : ∀ l : List (Option Nat × Option Nat × Nat),
      ((List.range l.length).filter fun i => ((l[i]?).bind (·.1)).isNone).length =
        (l.filter fun e => e.1.isNone).length := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
        List.filter_cons]
      have : ((fun i => (((e :: l)[i]?).bind (·.1)).isNone) ∘ Nat.succ) =
          fun i => ((l[i]?).bind (·.1)).isNone := by funext i; simp
      cases h : e.1.isNone <;> simp [h, this, ih]
  unfold rootIdx LocalShape.toShape
  have := key (ls.map fun e => (e.1, none, e.2))
  rw [List.length_map] at this
  rw [List.length_map, this, List.filter_map, List.length_map]; rfl

/-- **Every accepted step moves the counters as `Ctx.next` predicts** (S1 §42, §60, §61, §71,
§72; B4.4): fresh authorities, places and frames. -/
theorem step_counts {k : K} {s s' : S3} {c : Ctx} (o : KOp Nat) (hc : CtxAgree c s)
    (h : (kop o).Step k s (.ok s')) : CtxAgree (c.next o) s' := by
  obtain ⟨h1, h2, h3⟩ := hc
  cases o with
  | derive =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    simp [Ctx.next, CtxAgree, deriveEff, S3.addAuth, h1, h2, h3]
  | split =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    simp [Ctx.next, CtxAgree, splitEff, h1, h2, h3]
  | release a =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    obtain ⟨x, hx, -⟩ := hpre.active
    rw [releaseEff_eq hx]; simp [Ctx.next, CtxAgree, h1, h2, h3]
  | transfer =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    simp [Ctx.next, CtxAgree, transferEff, h1, h2, h3]
  | depend =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    simp [Ctx.next, CtxAgree, dependEff, h1, h2, h3]
  | enter ps ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    simp [Ctx.next, CtxAgree, enterEff, enterP, shapeP, length_mapI, LocalShape.toShape, h1, h2,
      h3]
    rw [← rootIdx_length]; rfl
  | exit =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    simp [Ctx.next, CtxAgree, exitEff, length_mapI, h1, h2, h3]
  | read =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact ⟨h1, h2, h3⟩
  | write =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact ⟨h1, h2, h3⟩
  | writeShared =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    exact ⟨h1, h2, h3⟩
  | pin =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    simp [Ctx.next, CtxAgree, pinEff, h1, h2, h3]
  | unpin =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    simp [Ctx.next, CtxAgree, unpinEff, h1, h2, h3]
  | endUse =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    simp [Ctx.next, CtxAgree, endUseEff, cleanup, endUseS, h1, h2, h3]
  | free =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    simp [Ctx.next, CtxAgree, freeEff, cleanup, freeS, h1, h2, h3]
  | alloc pr ow ls =>
    cases h with
    | ok hst _ =>
      simp [Ctx.next, CtxAgree, allocEff, allocP, shapeP, LocalShape.toShape, h1, h2, h3]
      rw [← rootIdx_length]; rfl
  | store a p =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    unfold storeEff; split <;> simp [Ctx.next, CtxAgree, h1, h2, h3]

/-- The creations predicted by the counters of block B4 for an operation. -/
def pmade (c : Ctx) (o : KOp Nat) : List Nat × List Nat :=
  ((List.range ((c.next o).nA - c.nA)).map (c.nA + ·),
   (List.range ((c.next o).nP - c.nP)).map (c.nP + ·))

/-- **The creations of an accepted step are those `Ctx.next` predicts from the state** (B6.3.4;
B4.4). -/
theorem made_step {k : K} {s s' : S3} (o : KOp Nat) (h : (kop o).Step k s (.ok s')) :
    made s s' = pmade (ctxOf s) o := by
  obtain ⟨h1, h2, -⟩ := step_counts o (ctxOf_agree s) h
  simp only [made, pmade, ← h1, ← h2, ctxOf]

/-- **The authority created by an accepted `O1`** (S1 §60, §42): the step creates one authority,
of identity `|A|`, active, of origin the source, of the requested mode and region, held by the
current frame; it creates no place. -/
theorem derive_made {k : K} {s s' : S3} {src : Nat} {r : List Nat} {m : KMode}
    (h : (kop (.derive src r m)).Step k s (.ok s')) :
    made s s' = ([s.A.length], []) ∧
      s'.A[s.A.length]? = some ⟨toMode m, some src, r, .frame s.top, true⟩ := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
  refine ⟨?_, addAuth_self _ _⟩
  simp [made, deriveEff, S3.addAuth]

/-! ## Runs of a symbolic plan -/

/-- **A run of a symbolic plan** (B6.3.4): from the table `t` and the state `s`, each step is
instantiated by the current table and accepted by the kernel; the table grows by the creations
read on the states. The run ends at `t'`, `s'`. -/
inductive SRun (k : K) : Tbl → S3 → List SStep → Tbl → S3 → Prop where
  | nil (t : Tbl) (s : S3) : SRun k t s [] t s
  | cons {t t' : Tbl} {s s' s'' : S3} {x : SStep} {xs : List SStep} (st : PStep Nat)
      (hi : x.inst t = some st) (hs : (kop st.op).Step k s (.ok s'))
      (hr : SRun k (t ++ [made s s']) s' xs t' s'') : SRun k t s (x :: xs) t' s''

variable {k : K}

/-- The table of a run has one entry per executed step. -/
theorem srun_len {t t' : Tbl} {s s' : S3} {xs : List SStep} (h : SRun k t s xs t' s') :
    t'.length = t.length + xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => rw [ih]; simp; omega

/-- The table of a run extends the table it started from. -/
theorem srun_prefix {t t' : Tbl} {s s' : S3} {xs : List SStep} (h : SRun k t s xs t' s') :
    ∃ u, t' = t ++ u := by
  induction h with
  | nil t => exact ⟨[], by simp⟩
  | @cons t t' s s' s'' x xs st hi hs hr ih =>
    obtain ⟨u, hu⟩ := ih; exact ⟨made s s' :: u, by simp [hu]⟩

/-- **A resolution never changes when the table grows** (B6.3.4). -/
theorem res_mono {t : Tbl} (u : Tbl) {r : SRef} {n : Nat} (h : r.res t = some n) :
    r.res (t ++ u) = some n := by
  cases r with
  | abs => exact h
  | auth j i =>
    simp only [SRef.res] at h ⊢
    cases hj : t[j]? with
    | none => rw [hj] at h; cases h
    | some c =>
      rw [hj] at h
      have hlt : j < t.length := (List.getElem?_eq_some_iff.1 hj).1
      rw [List.getElem?_append_left hlt, hj]; exact h
  | place j i =>
    simp only [SRef.res] at h ⊢
    cases hj : t[j]? with
    | none => rw [hj] at h; cases h
    | some c =>
      rw [hj] at h
      have hlt : j < t.length := (List.getElem?_eq_some_iff.1 hj).1
      rw [List.getElem?_append_left hlt, hj]; exact h

/-- **A reference to a step not executed resolves to nothing** (B6.3.4): no default value. -/
theorem res_none_beyond {t : Tbl} {j : Nat} (i : Nat) (h : t.length ≤ j) :
    (SRef.auth j i).res t = none ∧ (SRef.place j i).res t = none := by
  simp [SRef.res, List.getElem?_eq_none h]

theorem range_map_get (b d i n : Nat) :
    ((List.range d).map (b + ·))[i]? = some n ↔ (i < d ∧ n = b + i) := by
  rw [List.getElem?_map]
  constructor
  · intro h
    by_cases hi : i < d
    · rw [List.getElem?_range hi] at h; simp at h; exact ⟨hi, h.symm⟩
    · rw [List.getElem?_eq_none (by simpa using hi)] at h; cases h
  · rintro ⟨hi, rfl⟩; rw [List.getElem?_range hi]; rfl

/-- **Resolution exactness along a run** (B6.3.4; B5.11.4): for every step `m` of the run, there
are the states `u`, `u'` around it, the operation it instantiates, accepted by the kernel from
`u`; the table entry of the step is the creations read on `u`, `u'`; a reference to its `i`-th
authority resolves to `|A(u)| + i` exactly when the step created at least `i + 1` authorities,
to nothing otherwise; that identity did not exist in `u`, exists in `u'` and in the final
state. The same holds for places. -/
theorem res_exact {t t' : Tbl} {s s' : S3} {xs : List SStep} (h : SRun k t s xs t' s') :
    ∀ m, m < xs.length → ∃ (u u' : S3) (st : PStep Nat),
      (kop st.op).Step k u (.ok u') ∧ t'[t.length + m]? = some (made u u') ∧
      u'.A.length ≤ s'.A.length ∧ u'.P.length ≤ s'.P.length ∧
      (∀ i n, (SRef.auth (t.length + m) i).res t' = some n ↔
        (i < u'.A.length - u.A.length ∧ n = u.A.length + i)) ∧
      (∀ i n, (SRef.place (t.length + m) i).res t' = some n ↔
        (i < u'.P.length - u.P.length ∧ n = u.P.length + i)) := by
  induction h with
  | nil => intro m hm; simp at hm
  | @cons t t' s s₁ s'' x xs st hi hs hr ih =>
    intro m hm
    obtain ⟨w, hw⟩ := srun_prefix hr
    have hlenA : ∀ {t₀ : Tbl} {a b : S3} {ys : List SStep} {t₁ : Tbl} {c : S3},
        SRun k t₀ a ys t₁ c → a.A.length ≤ c.A.length ∧ a.P.length ≤ c.P.length := by
      intro t₀ a b ys t₁ c hrun
      induction hrun with
      | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      | cons st' _ hs' _ ih' =>
        have := step_counts st'.op (ctxOf_agree _) hs'
        obtain ⟨e1, e2, -⟩ := this
        refine ⟨Nat.le_trans ?_ ih'.1, Nat.le_trans ?_ ih'.2⟩
        · rw [← e1]; cases st'.op <;> simp [Ctx.next, ctxOf]
        · rw [← e2]; cases st'.op <;> simp [Ctx.next, ctxOf]
    cases m with
    | zero =>
      refine ⟨s, s₁, st, hs, ?_, (hlenA (b := s) hr).1, (hlenA (b := s) hr).2, ?_, ?_⟩
      · rw [hw]; simp
      · have hget : (t ++ [made s s₁] ++ w)[t.length + 0]? = some (made s s₁) := by simp
        intro i n; rw [hw]; simp only [SRef.res, hget]; exact range_map_get _ _ _ _
      · have hget : (t ++ [made s s₁] ++ w)[t.length + 0]? = some (made s s₁) := by simp
        intro i n; rw [hw]; simp only [SRef.res, hget]; exact range_map_get _ _ _ _
    | succ m =>
      have hm' : m < xs.length := by simpa using hm
      obtain ⟨u, u', st', h1, h2, h3, h4, h5, h6⟩ := ih m hm'
      have e : (t ++ [made s s₁]).length + m = t.length + (m + 1) := by simp; omega
      rw [e] at h2 h5 h6
      exact ⟨u, u', st', h1, h2, h3, h4, h5, h6⟩

/-- The steps a symbolic reference points to. -/
def SRef.step : SRef → Option Nat
  | .abs _ => none
  | .auth j _ => some j
  | .place j _ => some j

/-- The references of an operation. -/
def opRefs : KOp SRef → List SRef
  | .derive s r _ => s :: r
  | .split s rs => s :: rs.flatten
  | .release a => [a]
  | .transfer s d => [s, d]
  | .depend q x => [q, x]
  | .enter ps _ => ps
  | .exit => []
  | .read a ls => a :: ls
  | .write a ls => a :: ls
  | .writeShared a ls => a :: ls
  | .pin p => [p]
  | .unpin _ => []
  | .endUse p => [p]
  | .free p a => [p, a]
  | .alloc pr ow _ => [pr, ow]
  | .store a p => [a, p]

/-- The references of a step, witnesses included. -/
def SStep.refs (x : SStep) : List SRef :=
  opRefs x.op ++ x.wit.flatMap fun w => w.auth :: w.route ++ w.fp

/-- A step refers only to creations of steps before `n` (B6.3.4: a reference designates the
creation that binds it, which precedes it). -/
def SStep.scoped (n : Nat) (x : SStep) : Prop := ∀ r ∈ x.refs, ∀ j, r.step = some j → j < n

theorem res_scoped {t : Tbl} (u : Tbl) {r : SRef} (h : ∀ j, r.step = some j → j < t.length) :
    r.res (t ++ u) = r.res t := by
  cases r with
  | abs => rfl
  | auth j i =>
    have := h j rfl
    simp [SRef.res, List.getElem?_append_left this]
  | place j i =>
    have := h j rfl
    simp [SRef.res, List.getElem?_append_left this]

theorem omap_congr {f g : SRef → Option Nat} : ∀ (l : List SRef), (∀ r ∈ l, f r = g r) →
    Ern.ControlFlow.B4.omap f l = Ern.ControlFlow.B4.omap g l
  | [], _ => rfl
  | r :: l, h => by
    simp only [Ern.ControlFlow.B4.omap]
    rw [h r (by simp), omap_congr l (fun r' hr' => h r' (by simp [hr']))]

theorem omap_omap_congr {f g : SRef → Option Nat} : ∀ (l : List (List SRef)),
    (∀ r ∈ l.flatten, f r = g r) →
    Ern.ControlFlow.B4.omap (Ern.ControlFlow.B4.omap f) l =
      Ern.ControlFlow.B4.omap (Ern.ControlFlow.B4.omap g) l
  | [], _ => rfl
  | r :: l, h => by
    simp only [Ern.ControlFlow.B4.omap]
    rw [omap_congr r (fun x hx => h x (by simp [hx])),
      omap_omap_congr l (fun x hx => h x (by simp at hx ⊢; obtain ⟨y, hy, hxy⟩ := hx; exact .inr ⟨y, hy, hxy⟩))]

theorem sinst_congr {f g : SRef → Option Nat} (o : KOp SRef) (h : ∀ r ∈ opRefs o, f r = g r) :
    sinst f o = sinst g o := by
  have tl : ∀ {a : SRef} {l : List SRef} {x : SRef}, x ∈ l → x ∈ a :: l :=
    fun hx => List.mem_cons_of_mem _ hx
  cases o with
  | derive s r m =>
    simp only [sinst]; rw [h s (by simp [opRefs]), omap_congr r (fun x hx => h x (tl hx))]
  | split s rs =>
    simp only [sinst]; rw [h s (by simp [opRefs]), omap_omap_congr rs (fun x hx => h x (tl hx))]
  | release a => simp only [sinst]; rw [h a (by simp [opRefs])]
  | transfer a b => simp only [sinst]; rw [h a (by simp [opRefs]), h b (by simp [opRefs])]
  | depend a b => simp only [sinst]; rw [h a (by simp [opRefs]), h b (by simp [opRefs])]
  | enter ps ls => simp only [sinst]; rw [omap_congr ps h]
  | exit => rfl
  | read a ls =>
    simp only [sinst]; rw [h a (by simp [opRefs]), omap_congr ls (fun x hx => h x (tl hx))]
  | write a ls =>
    simp only [sinst]; rw [h a (by simp [opRefs]), omap_congr ls (fun x hx => h x (tl hx))]
  | writeShared a ls =>
    simp only [sinst]; rw [h a (by simp [opRefs]), omap_congr ls (fun x hx => h x (tl hx))]
  | pin p => simp only [sinst]; rw [h p (by simp [opRefs])]
  | unpin => rfl
  | endUse p => simp only [sinst]; rw [h p (by simp [opRefs])]
  | free a b => simp only [sinst]; rw [h a (by simp [opRefs]), h b (by simp [opRefs])]
  | alloc a b ls => simp only [sinst]; rw [h a (by simp [opRefs]), h b (by simp [opRefs])]
  | store a b => simp only [sinst]; rw [h a (by simp [opRefs]), h b (by simp [opRefs])]

theorem winst_congr {f g : SRef → Option Nat} (w : Ern.ControlFlow.B4.AWit SRef)
    (h : ∀ r ∈ w.auth :: w.route ++ w.fp, f r = g r) : winst f w = winst g w := by
  simp only [winst]
  rw [h w.auth (by simp), omap_congr w.route (fun r hr => h r (by simp [hr])),
    omap_congr w.fp (fun r hr => h r (by simp [hr]))]

theorem omap_winst_congr {f g : SRef → Option Nat} : ∀ (l : List (Ern.ControlFlow.B4.AWit SRef)),
    (∀ r ∈ l.flatMap (fun w => w.auth :: w.route ++ w.fp), f r = g r) →
    Ern.ControlFlow.B4.omap (winst f) l = Ern.ControlFlow.B4.omap (winst g) l
  | [], _ => rfl
  | w :: l, h => by
    simp only [Ern.ControlFlow.B4.omap]
    rw [winst_congr w (fun r hr => h r (by rw [List.flatMap_cons]; exact List.mem_append_left _ hr)),
      omap_winst_congr l
        (fun r hr => h r (by rw [List.flatMap_cons]; exact List.mem_append_right _ hr))]

/-- **The next request is instantiated by the executed prefix only** (B6.3.4): a step that refers
only to creations of the executed steps has the same instantiation whatever the table holds
after them; in particular a refused request is instantiated before its verdict, from the table
of the accepted prefix. -/
theorem inst_scoped {t : Tbl} (u : Tbl) {x : SStep} (h : x.scoped t.length) :
    x.inst (t ++ u) = x.inst t := by
  have hr : ∀ r ∈ x.refs, r.res (t ++ u) = r.res t := fun r hr => res_scoped u (h r hr)
  simp only [SStep.inst]
  rw [sinst_congr x.op (fun r hr' => hr r (List.mem_append_left _ hr')),
    omap_winst_congr x.wit (fun r hr' => hr r (List.mem_append_right _ hr'))]

end Ern.ControlFlow.B6
