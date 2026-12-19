import Ern.ControlFlow.RefExecutor
import Ern.ControlFlow.SafeInstance
import Ern.ControlFlow.B5.PlanKernel
import Ern.ControlFlow.B7.Plan

/-!
# B7 — the executable interpretation of a launch plan on the base machine (B7.42–45 « noyau »)

Level 2 of block B7: the requests of a plan, resolved against the identities that the executed
prefix really produced, run on the concurrent reference machine of the base. A tool for witnesses
(`formal/DESIGN.md`, "Representation"), general in the contract `ks` and the mutex layout `L`.

* `Out7`, `step7`: the verdict of one request: an `ok` step, no `ok` step, the non-activation of
  C8 (a `join` on a live context that is not done has no constructor of `JoinStep`), or a request
  outside the dispatched set. `step7_sound`: every `ok` verdict is an `LStep`, for every registry;
  `step7_complete`: on the dispatched requests, every `ok` step of the base is the one `step7`
  returns, so `refused` and `wait` have no `ok` step.
* `madeOf`, `adaptVs`, `instReq`: the creations of one executed item read on the reached state,
  the C5 destination named by a root-local index (C5 item 2, `FreshRootLocal`), and the resolution
  of a plan request by the table of the executed prefix, without default value.
* `Seg`, `runS`, `Rec7`, `Stop7`: a script of hand-written requests and emitted plans, its run
  with the record of every executed step (segment, plan item, context, label, states) and of the
  first request without `ok` step, its qualification and its state.
* `runS_sound`: an executed script whose every step passes C22.1–C22.3, C22.5, C22.6 with empty
  registries is an `EncapsulatedTrace` (C51.1), for every provider metadata.

Not established here: that the plan comes from a source program, that the table of a plan item
names the identities its operation creates beyond the length differences (checked per instance).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
open Ern.ControlFlow.B5 (kop)
open Ern.ControlFlow.B4 (KOp)

/-- The verdict of one request on a state (C2, C4–C8; B7.42–45 « noyau »). -/
inductive Out7 where
  | ok (s : SC)
  | refused
  | wait
  | unsupported

/-- The label of the request `r` of context `c` (C2, C4, C5, C7, C8). -/
def lab7 (c : Nat) : Req Nat → Label
  | .k op => .kernel c (kop op)
  | .spawn ps ls => .spawn c ps ls
  | .spawnVal ps ls vs => .spawnVal c ps ls vs
  | .term => .terminate c
  | .join d => .join c d

/-- The inherited operations that `step7` dispatches (Spec 1 §60–§75): those of `kernelStep?`
and O5. -/
def kDispatched : KOp Nat → Bool
  | .split .. | .writeShared .. | .unpin _ | .endUse _ | .free .. => false
  | _ => true

section Step

variable (ks : KShared) [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.SharedMutable]
  [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)]

/-- **One request of context `c` on the base machine** (C2, C4, C5, C7, C8): the effect when the
base precondition holds; `refused` when it fails; `wait` for a `join` whose target exists and is
not done, with a live requester (C8: no constructor, a non-activation); `unsupported` outside the
dispatched operations. -/
def step7 (s : SC) (c : Nat) : Req Nat → Out7
  | .k (.depend q x) => if DependPreC s c q x then .ok (dependEffC s c q x) else .refused
  | .k op =>
    if kDispatched op then
      match kernelStep? ks (kop op) c s with
      | some s' => .ok s'
      | none => .refused
    else .unsupported
  | .spawn ps ls => if SpawnPre s c ps ls then .ok (spawnEff s c ps ls) else .refused
  | .spawnVal ps ls vs =>
    if SpawnValPre ks.toK s c ps ls vs then .ok (spawnValEff s c ps ls vs) else .refused
  | .term => if TermPre ks.toK s c then .ok (termEffC s c) else .refused
  | .join d =>
    if s.Live c ∧ OptP (s.C[d]?) (fun x => x.life = .done) False then .ok s
    else if ¬ s.Live c ∨ s.C[d]? = none then .refused else .wait

/-- Every `ok` verdict is a labelled step of the base machine, for every registry. -/
theorem step7_sound {s s' : SC} {c : Nat} {r : Req Nat} (L : MutexLayout) (reg : SyncReg)
    (ar : ArenaReg) (h : step7 ks s c r = .ok s') :
    LStep ks L (lab7 c r) (s, reg, ar) (s', reg, ar) := by
  cases r with
  | k op =>
    refine .kernel ?_
    cases op with
    | depend q x =>
      simp only [step7] at h
      split at h
      · cases h; exact .ok ‹_›
      · cases h
    | _ =>
      simp only [step7, kDispatched, Bool.false_eq_true, ↓reduceIte] at h
      first
      | (split at h
         · cases h; exact kernelStep?_sound ks ‹_›
         · cases h)
      | cases h
  | spawn ps ls =>
    simp only [step7] at h
    split at h
    · cases h; exact .spawn (.ok ‹_›)
    · cases h
  | spawnVal ps ls vs =>
    simp only [step7] at h
    split at h
    · cases h; exact .spawnVal (.ok ‹_›)
    · cases h
  | term =>
    simp only [step7] at h
    split at h
    · cases h; exact .terminate (.ok ‹_›)
    · cases h
  | join d =>
    simp only [step7] at h
    split at h
    · rename_i hp; cases h; exact .join (.ok hp.1 hp.2)
    · split at h <;> cases h

/-- The dispatched requests. -/
def Req.dispatched : Req Nat → Bool
  | .k op => kDispatched op
  | _ => true

/-- **Completeness on the dispatched requests**: every `ok` step of the base machine from any
registry is the one `step7` returns. Hence a `refused` or `wait` verdict has no `ok` step. -/
theorem step7_complete {s s' : SC} {c : Nat} {r : Req Nat} {L : MutexLayout} {reg reg' : SyncReg}
    {ar ar' : ArenaReg} (hr : r.dispatched = true)
    (h : LStep ks L (lab7 c r) (s, reg, ar) (s', reg', ar')) : step7 ks s c r = .ok s' := by
  cases r with
  | k op =>
    unfold lab7 at h
    cases h with
    | kernel hk =>
      cases op with
      | derive src region m =>
        obtain ⟨o₃, hR, ho⟩ := hk
        cases hR <;> simp only [ConcurrencyModel.omap] at ho <;> first | cases ho | skip
        all_goals simp_all [step7, kDispatched, kernelStep?, kop]
      | release a =>
        obtain ⟨o₃, hR, ho⟩ := hk
        cases hR <;> simp only [ConcurrencyModel.omap] at ho <;> first | cases ho | skip
        all_goals simp_all [step7, kDispatched, kernelStep?, kop]
      | read a ls =>
        obtain ⟨o₃, hR, ho⟩ := hk
        cases hR <;> simp only [ConcurrencyModel.omap] at ho <;> first | cases ho | skip
        all_goals simp_all [step7, kDispatched, kernelStep?, kop]
      | write a ls =>
        obtain ⟨o₃, hR, ho⟩ := hk
        cases hR <;> simp only [ConcurrencyModel.omap] at ho <;> first | cases ho | skip
        all_goals simp_all [step7, kDispatched, kernelStep?, kop]
      | pin p =>
        obtain ⟨o₃, hR, ho⟩ := hk
        cases hR <;> simp only [ConcurrencyModel.omap] at ho <;> first | cases ho | skip
        all_goals simp_all [step7, kDispatched, kernelStep?, kop]
      | alloc pr ow ls =>
        obtain ⟨o₃, hR, ho⟩ := hk
        cases hR <;> simp only [ConcurrencyModel.omap] at ho <;> first | cases ho | skip
        all_goals simp_all [step7, kDispatched, kernelStep?, kop]
      | transfer src dst =>
        obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hk
        simp [step7, kDispatched, kernelStep?, kop, hp]
      | depend q x =>
        obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hk
        simp [step7, hp]
      | store a p =>
        obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hk
        simp [step7, kDispatched, kernelStep?, kop, hp]
      | enter ps ls =>
        obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hk
        simp [step7, kDispatched, kernelStep?, kop, hp]
      | exit =>
        obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hk
        simp [step7, kDispatched, kernelStep?, kop, hp]
      | split => simp [Req.dispatched, kDispatched] at hr
      | writeShared => simp [Req.dispatched, kDispatched] at hr
      | unpin => simp [Req.dispatched, kDispatched] at hr
      | endUse => simp [Req.dispatched, kDispatched] at hr
      | free => simp [Req.dispatched, kDispatched] at hr
  | spawn ps ls =>
    unfold lab7 at h
    cases h with
    | spawn hs =>
      obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hs
      simp [step7, hp]
  | spawnVal ps ls vs =>
    unfold lab7 at h
    cases h with
    | spawnVal hs =>
      obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hs
      simp [step7, hp]
  | term =>
    unfold lab7 at h
    cases h with
    | terminate hs =>
      obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hs
      simp [step7, hp]
  | join d =>
    unfold lab7 at h
    cases h with
    | join hs =>
      cases hs with
      | ok hl hd => simp [step7, hl, hd]

end Step

/-! ## Resolution against the executed prefix (B6.3.4, B7.3) -/

/-- The identities created by one executed step, read on the reached state: the contexts, frames,
authorities and places beyond the lengths of the source state (C2: identities are fresh and never
reused). -/
def madeOf (s s' : SC) : Made :=
  ⟨List.range' s.C.length (s'.C.length - s.C.length), List.range' s.nF (s'.nF - s.nF),
    List.range' s.A.length (s'.A.length - s.A.length),
    List.range' s.P.length (s'.P.length - s.P.length)⟩

/-- The C5 destinations named by root-local indices, on the state `s` of the request (C5 item 2,
`FreshRootLocal`): the index `i` designates the place `|P| + i` only when `i` is a root index of the
local shape; otherwise nothing. -/
def adaptVs (s : SC) (ls : LocalShape) (vs : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  B4.omap (fun v => if v.2 ∈ rootIdx ls.toShape then some (v.1, s.P.length + v.2) else none) vs

/-- A plan request resolved by the table `t` of the executed prefix, on the state `s` of the
request (B6.3.4, B7.3): `none` when a reference does not resolve. -/
def instReq (t : Tbl) (s : SC) (r : Req Ref) : Option (Req Nat) :=
  match r.inst (Ref.res t) with
  | some (.spawnVal ps ls vs) => (adaptVs s ls vs).map fun vs' => .spawnVal ps ls vs'
  | x => x

/-- `omap` on the empty list. -/
theorem omap_nil' {α β : Type} (f : α → Option β) : B4.omap f [] = some [] := rfl

/-- `omap` on a cons. -/
theorem omap_cons' {α β : Type} (f : α → Option β) (a : α) (l : List α) :
    B4.omap f (a :: l) = match f a, B4.omap f l with
      | some b, some bs => some (b :: bs)
      | _, _ => none := rfl

/-- An adapted destination is a fresh root local of the new frame (C5 item 2). -/
theorem adaptVs_fresh {s : SC} {ls : LocalShape} {vs vs' : List (Nat × Nat)}
    (h : adaptVs s ls vs = some vs') : ∀ v ∈ vs', FreshRootLocal s ls v.2 := by
  induction vs generalizing vs' with
  | nil => simp [adaptVs, omap_nil'] at h; subst h; simp
  | cons v vs ih =>
    simp only [adaptVs, omap_cons'] at h
    split at h
    · rename_i b bs hb hbs
      cases h
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · split at hb
        · rename_i hi; cases hb; exact ⟨v.2, hi, rfl⟩
        · cases hb
      · exact ih hbs w hw
    · cases h

/-! ## Scripts and their runs -/

/-- An event of an interleaved plan: an item of the plan, or a hand-written request of another
context inserted before an item (B7.4: the operations of a launch are not one atomic step). -/
inductive PEv where
  | item (it : Item)
  | foreign (c : Nat) (r : Req Nat)

/-- The hand-written requests inserted before item `i`. -/
def insAt (ins : List (Nat × List (Nat × Req Nat))) (i : Nat) : List PEv :=
  ((ins.filter (·.1 == i)).flatMap (·.2)).map fun x => .foreign x.1 x.2

/-- The plan `p` from item `i` with the insertions `ins` (before item `n`, or after the last item
for `n = |p|`). -/
def weave (ins : List (Nat × List (Nat × Req Nat))) : Nat → Plan → List PEv
  | i, [] => insAt ins i
  | i, it :: p => insAt ins i ++ .item it :: weave ins (i + 1) p

/-- Without insertion, the interleaved plan is the plan itself. -/
theorem weave_nil : ∀ (i : Nat) (p : Plan), weave [] i p = p.map PEv.item
  | _, [] => rfl
  | i, it :: p => by simp [weave, insAt, weave_nil (i + 1) p]

/-- A segment of a script: a hand-written request of context `c`, or the plan emitted for context
`c` with hand-written requests of other contexts inserted at declared item positions (B7.42–45:
the two are kept apart in the record). -/
inductive Seg where
  | req (c : Nat) (r : Req Nat)
  | plan (c : Nat) (p : Plan) (ins : List (Nat × List (Nat × Req Nat)))

/-- The record of one executed step: segment, plan item (none for a hand-written request),
context, label, source and reached states (the executed trace frozen for the realization of
B7.23–25). -/
structure Rec7 where
  seg : Nat
  item : Option Nat
  ctx : Nat
  lbl : Label
  pre : SC
  post : SC

/-- The first request without `ok` step, its qualification and its state. -/
inductive Stop7 where
  | refused (seg : Nat) (item : Option Nat) (lbl : Label) (s : SC)
  | wait (seg : Nat) (item : Option Nat) (lbl : Label) (s : SC)
  | unsupported (seg : Nat) (item : Option Nat) (s : SC)
  | unresolved (seg : Nat) (item : Nat) (s : SC)
  | notEncap (seg : Nat) (item : Option Nat) (lbl : Label) (s : SC)

/-- The qualification of a stop, without its data. -/
inductive Q7 where
  | done
  | refused
  | wait
  | unsupported
  | unresolved
  | notEncap
deriving DecidableEq, Repr

/-- The qualification of an optional stop. -/
def Stop7.q : Option Stop7 → Q7
  | none => .done
  | some (.refused ..) => .refused
  | some (.wait ..) => .wait
  | some (.unsupported ..) => .unsupported
  | some (.unresolved ..) => .unresolved
  | some (.notEncap ..) => .notEncap

/-- The result of a run: the executed steps in order, the first stop, the final state and the
tables of the executed plans. -/
structure Res7 where
  recs : List Rec7
  stop : Option Stop7
  fin : SC
  tbls : List Tbl

/-- Concatenation of encapsulated traces (C51.1). -/
theorem encap_append {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {st₁ st₂ st₃ : SC × SyncReg × ArenaReg}
    {l₁ l₂ : List Label} (h₁ : EncapsulatedTrace pm ks L st₁ l₁ st₂)
    (h₂ : EncapsulatedTrace pm ks L st₂ l₂ st₃) : EncapsulatedTrace pm ks L st₁ (l₁ ++ l₂) st₃ := by
  induction h₁ with
  | nil => exact h₂
  | cons he hs _ ih => exact .cons he hs (ih h₂)

section Run

variable (ks : KShared) [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.SharedMutable]
  [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] (L : MutexLayout)

/-- The encapsulation conditions checked on a step with empty registries (C22.1–C22.3, C22.5,
C22.6; C22.4 holds with an empty registry). -/
def EncOK (s : SC) (lbl : Label) : Prop :=
  RestrictedStep L (s, [], []) lbl ∧ RightsReadFree ks L (s, [], []) lbl

instance (s : SC) (lbl : Label) : Decidable (EncOK ks L s lbl) := by
  unfold EncOK; infer_instance

/-- One request of a script at segment `g`, item `it`: the verdict of the base first; an `ok`
step that fails the encapsulation check, when `enc`, stops as `notEncap`. -/
def tryReq (enc : Bool) (g : Nat) (it : Option Nat) (s : SC) (c : Nat) (r : Req Nat) :
    Except Stop7 Rec7 :=
  match step7 ks s c r with
  | .ok s' =>
    if enc && !decide (EncOK ks L s (lab7 c r)) then .error (.notEncap g it (lab7 c r) s)
    else .ok ⟨g, it, c, lab7 c r, s, s'⟩
  | .refused => .error (.refused g it (lab7 c r) s)
  | .wait => .error (.wait g it (lab7 c r) s)
  | .unsupported => .error (.unsupported g it s)

/-- The run of an interleaved plan executed by `c`, at item `i`, with the table `t` of the executed
items: a marker adds an empty entry; a step resolves its request against `t` and adds the
identities read on the reached state (B6.3.4, B7.3); an inserted request runs as written. -/
def runPlan (enc : Bool) (g c : Nat) : Nat → Tbl → SC → List PEv →
    List Rec7 × Option Stop7 × SC × Tbl
  | _, t, s, [] => ([], none, s, t)
  | i, t, s, .foreign d r :: p =>
    match tryReq ks L enc g none s d r with
    | .error e => ([], some e, s, t)
    | .ok x =>
      let y := runPlan enc g c i t x.post p
      (x :: y.1, y.2)
  | i, t, s, .item (.mark _) :: p => runPlan enc g c (i + 1) (t ++ [⟨[], [], [], []⟩]) s p
  | i, t, s, .item (.step r _) :: p =>
    match instReq t s r with
    | none => ([], some (.unresolved g i s), s, t)
    | some r' =>
      match tryReq ks L enc g (some i) s c r' with
      | .error e => ([], some e, s, t)
      | .ok x =>
        let y := runPlan enc g c (i + 1) (t ++ [madeOf s x.post]) x.post p
        (x :: y.1, y.2)

/-- The run of a script from segment `g`. -/
def runSeg (enc : Bool) : Nat → SC → List Seg → Res7
  | _, s, [] => ⟨[], none, s, []⟩
  | g, s, .req c r :: rest =>
    match tryReq ks L enc g none s c r with
    | .error e => ⟨[], some e, s, []⟩
    | .ok x =>
      let y := runSeg enc (g + 1) x.post rest
      ⟨x :: y.recs, y.stop, y.fin, y.tbls⟩
  | g, s, .plan c p ins :: rest =>
    let x := runPlan ks L enc g c 0 [] s (weave ins 0 p)
    match x.2.1 with
    | some e => ⟨x.1, some e, x.2.2.1, [x.2.2.2]⟩
    | none =>
      let y := runSeg enc (g + 1) x.2.2.1 rest
      ⟨x.1 ++ y.recs, y.stop, y.fin, x.2.2.2 :: y.tbls⟩

/-- The run of a script from `s`. -/
def runS (enc : Bool) (s : SC) (sc : List Seg) : Res7 := runSeg ks L enc 0 s sc

/-- The verdict of a script: the number of executed steps and the qualification of the stop. -/
def obs7 (enc : Bool) (s : SC) (sc : List Seg) : Nat × Q7 :=
  let r := runS ks L enc s sc
  (r.recs.length, Stop7.q r.stop)

/-- A successful request is a step of the base and, when checked, passes `EncOK`. -/
theorem tryReq_ok {enc : Bool} {g : Nat} {it : Option Nat} {s : SC} {c : Nat} {r : Req Nat}
    {x : Rec7} (h : tryReq ks L enc g it s c r = .ok x) :
    x.pre = s ∧ x.lbl = lab7 c r ∧ step7 ks s c r = .ok x.post ∧
      (enc = true → EncOK ks L s (lab7 c r)) := by
  unfold tryReq at h
  split at h
  · rename_i s' hs
    split at h
    · cases h
    · rename_i hn
      cases h
      refine ⟨rfl, rfl, hs, fun he => ?_⟩
      subst he
      simpa using hn
  all_goals cases h

/-- With an empty registry of synchronization entries, C22.4 holds for every step. -/
theorem controllerRestriction_empty (pm : ProviderMeta) (s : SC) (lbl : Label)
    (st' : SC × SyncReg × ArenaReg) : ControllerRestriction pm L (s, [], []) lbl st' := by
  simp [ControllerRestriction]

/-- **A checked run of a plan is an encapsulated trace** (C51.1): the executed steps of a plan
run with the encapsulation check, up to its stop or its end, form an `EncapsulatedTrace` from the
source state to the state reached, with empty registries, for every provider metadata. -/
theorem runPlan_sound (pm : ProviderMeta) (g c : Nat) :
    ∀ (p : List PEv) (i : Nat) (t : Tbl) (s : SC),
      EncapsulatedTrace pm ks L (s, [], [])
        ((runPlan ks L true g c i t s p).1.map (·.lbl)) ((runPlan ks L true g c i t s p).2.2.1, [], [])
  | [], i, t, s => by simpa [runPlan] using EncapsulatedTrace.nil
  | .foreign d r :: p, i, t, s => by
    simp only [runPlan]
    split
    · exact .nil
    · rename_i x hx
      obtain ⟨hpre, hl, hs, he⟩ := tryReq_ok ks L hx
      subst hpre
      simp only [List.map_cons]
      rw [hl]
      exact .cons ⟨(he rfl).1, controllerRestriction_empty L pm _ _ _, (he rfl).2⟩
        (step7_sound ks L [] [] hs) (runPlan_sound pm g c p _ _ _)
  | .item (.mark m) :: p, i, t, s => by
    simpa [runPlan] using runPlan_sound pm g c p (i + 1) (t ++ [⟨[], [], [], []⟩]) s
  | .item (.step r rl) :: p, i, t, s => by
    simp only [runPlan]
    split
    · exact .nil
    · rename_i r' _
      split
      · exact .nil
      · rename_i x hx
        obtain ⟨hpre, hl, hs, he⟩ := tryReq_ok ks L hx
        subst hpre
        simp only [List.map_cons]
        rw [hl]
        exact .cons ⟨(he rfl).1, controllerRestriction_empty L pm _ _ _, (he rfl).2⟩
          (step7_sound ks L [] [] hs) (runPlan_sound pm g c p _ _ _)

/-- **A checked run of a script is an encapsulated trace** (C51.1). -/
theorem runSeg_sound (pm : ProviderMeta) :
    ∀ (sc : List Seg) (g : Nat) (s : SC),
      EncapsulatedTrace pm ks L (s, [], []) ((runSeg ks L true g s sc).recs.map (·.lbl))
        ((runSeg ks L true g s sc).fin, [], [])
  | [], g, s => by simpa [runSeg] using EncapsulatedTrace.nil
  | .req c r :: rest, g, s => by
    simp only [runSeg]
    split
    · exact .nil
    · rename_i x hx
      obtain ⟨hpre, hl, hs, he⟩ := tryReq_ok ks L hx
      subst hpre
      simp only [List.map_cons]
      rw [hl]
      exact .cons ⟨(he rfl).1, controllerRestriction_empty L pm _ _ _, (he rfl).2⟩
        (step7_sound ks L [] [] hs) (runSeg_sound pm rest _ _)
  | .plan c p ins :: rest, g, s => by
    simp only [runSeg]
    split
    · exact runPlan_sound ks L pm g c _ 0 [] s
    · simp only [List.map_append]
      exact encap_append (runPlan_sound ks L pm g c _ 0 [] s) (runSeg_sound pm rest _ _)

/-- A script whose checked run executes every step is encapsulated from its source state. -/
theorem encapsulated_of_runS (pm : ProviderMeta) (s : SC) (sc : List Seg) :
    EncapsulatedTrace pm ks L (s, [], []) ((runS ks L true s sc).recs.map (·.lbl))
      ((runS ks L true s sc).fin, [], []) :=
  runSeg_sound ks L pm sc 0 s

end Run

end Ern.ControlFlow.B7
