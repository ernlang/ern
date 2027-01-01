import Ern.Corpus.ControlFlowGleaned
import Ern.Corpus.ControlFlowCleaved

/-!
# Control flow corpus: the execution of a plan on the data of a context that has neighbours (test module)

`exec` follows a plan on a list of data, one for each case that the path has not decided; each request by `act`, each launch by the public contract of its function, each awaiting by the end that this contract declares, each scope with its closing and the deferred actions that are registered at the exit. `exec_sound`: the judgment derives the
plan with these facts at its exits (`Weft`), under all the interference that the terms allow.

* `Branch`: the data, with the registered actions and the names of an unknown datum;
* `Loom.exec`, `Loom.exec_sound`; `Loom.simple`: the forms of plans that it follows; `Loom.Drawn`: the deferred actions of the plan are those of the table.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

/-! ## What a closing does, with other literals -/

section
variable {Θ : Contracts}

/-- What is to do, with other literals. -/
def _root_.Ern.Corpus.ControlFlow.Woven.Do.map (φ : LVal → LVal) : Do → Do
  | .fin e => .fin (onEnd φ e)
  | .act k => .act k

theorem endsAt_on {φ : LVal → LVal} {d : ScopeDecl} {w : Option Way} {p : Pos} : (onScope φ d).endsAt w p = (d.endsAt w p).map (onEnd φ) := by
  unfold ScopeDecl.endsAt onScope
  dsimp only
  rw [List.filter_map, List.map_map, List.map_map]; rfl

theorem tasksOf_on {φ : LVal → LVal} {d : ScopeDecl} {w : Option Way} {l : List ActDecl} : tasksOf (onScope φ d) w (l.map (onAct φ)) = (tasksOf d w l).map (Do.map φ) := by
  have fins : ∀ l : List EndOp, (l.map (onEnd φ)).map Do.fin = (l.map Do.fin).map (Do.map φ) := fun l => by rw [List.map_map, List.map_map]; rfl
  have key : ∀ (l : List ActDecl) (n : Nat), tasksFrom (onScope φ d) w n (l.map (onAct φ)) = (tasksFrom d w n l).map (Do.map φ) := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih =>
      intro n
      rw [List.map_cons, tasksFrom, tasksFrom, ih, List.map_append, List.map_append, endsAt_on, fins]
      congr 2
      show (if a.selected (reasonOf w) = true then _ else _) = _
      split <;> rfl
  unfold tasksOf
  rw [key, endsAt_on, endsAt_on, fins, fins, List.map_append, List.map_append]

theorem atEdge_on {φ : LVal → LVal} {v : Option Way} : ∀ p : Plan Θ Empty, (onPlan φ p).atEdge v = onPlan φ (p.atEdge v)
  | .op _ _ p q | .seq p q | .cond _ p q => by simp only [onPlan, Plan.atEdge, atEdge_on p, atEdge_on q]
  | .loop p | .block _ _ p | .scope _ p => by simp only [onPlan, Plan.atEdge, atEdge_on p]
  | .edge w p q => by
    simp only [onPlan, Plan.atEdge]
    split
    · exact atEdge_on p
    · exact atEdge_on q
  | .skip | .trap | .exit _ _ | .intro _ _ | .register _ _ | .call _ | .launch _ _ => rfl

end

/-! ## The data of a path -/

/-- The data of an activation on a path: with the registered actions of its open scopes, each by its site and its captured values, the last one first; and the names whose value is one datum that the data do not know. -/
structure Branch where
  R : Pass
  regs : List (List (Nat × Names)) := []
  fog : List Nat := []

instance : Force LVal where
  force v k := match v with
    | .data l => force l fun l => k (.data l)
    | .desig a q => force a fun a => force q fun q => k (.desig a q)
    | .desigs l => force (l.map (·.1)) fun as => force (l.map (·.2)) fun qs => k (if as.zip qs = l then .desigs (as.zip qs) else .desigs l)
  eq v _ := by
    cases v with
    | desigs l =>
      simp only [Force.eq]
      split
      · rename_i h; rw [h]
      · rfl
    | _ => simp [Force.eq]

/-- A pair in evaluated form. -/
instance {A B : Type} [Force A] [Force B] : Force (A × B) where
  force x k := match x with
    | ⟨a, b⟩ => force a fun a => force b fun b => k ⟨a, b⟩
  eq x _ := by cases x; simp [Force.eq]

/-- The data in evaluated form: the pattern, the contents, the bindings and the created contexts. -/
instance : Force Branch where
  force c k := match c with
    | ⟨⟨⟨ext, A, P, I, D, dead, solo, nest⟩, V, env, kids⟩, regs, fog⟩ => force ext fun ext => force A fun A => force P fun P => force I fun I => force D fun D => force dead fun dead => force solo fun solo => force nest fun nest => force V fun V => force env fun env => force regs fun regs => force fog fun fog =>
      k ⟨⟨⟨ext, A, P, I, D, dead, solo, nest⟩, V, env, kids⟩, regs, fog⟩
  eq c _ := by
    obtain ⟨⟨⟨ext, A, P, I, D, dead, solo, nest⟩, V, env, kids⟩, regs, fog⟩ := c
    simp only [Force.eq]

/-- The data at each exit in evaluated form; the exits stay as they are. -/
def settle {β : Type} : List (Option Way × Branch) → (List (Option Way × Branch) → β) → β
  | [], k => k []
  | (w, c) :: O, k => force c fun c => settle O fun O => k ((w, c) :: O)

theorem settle_eq {β : Type} : ∀ (O : List (Option Way × Branch)) (k : List (Option Way × Branch) → β), settle O k = k O
  | [], _ => rfl
  | (_, _) :: O, _ => by simp only [settle, Force.eq, settle_eq O]

/-- The data at the exit `w`. -/
def leaving (O : List (Option Way × Branch)) (w : Option Way) : List Branch := (O.filter fun x => decide (x.1 = w)).map (·.2)

theorem mem_leaving {O : List (Option Way × Branch)} {w : Option Way} {R : Branch} : R ∈ leaving O w ↔ (w, R) ∈ O := by
  unfold leaving
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨⟨w', R'⟩, ⟨h, e⟩, e'⟩ => by cases e; cases e'; exact h, fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩

/-- The value of a test, if the data know it. -/
def Pass.test (R : Pass) (t : Opd) : Option Bool := ((t.eval (look R.env)).bind LVal.one?).bind fun v => if v < 50 then some (decide (v ≠ 0)) else none

/-- The values that a test can have: both, on an unknown datum, or on one that the data know by its code only. -/
def Branch.test (c : Branch) (t : Opd) : Option (List Bool) := match c.R.test t with
  | some i => some [i]
  | none => match t with
    | .var x => if x ∈ c.fog ∨ (((look c.R.env x).bind LVal.one?).isSome ∧ x ∉ c.fog) then some [true, false] else none
    | _ => none

/-- An operation of the plan on the data: an awaiting, an O2, or another request. -/
def Loom.ask₀ (G : Loom Φ) (R : Pass) : Head (Θo Φ) Empty → Option Nat → Option Pass
  | .join o, none => G.await R o
  | .split d rs, x => G.cleave R (.split d rs) x
  | h, x => G.act R h x

/-- An operation that respects the reserved roles (B4.6.2). -/
def Loom.ask (G : Loom Φ) (R : Pass) (h : Head (Θo Φ) Empty) (x : Option Nat) : Option Pass := if G.heeds R h then G.ask₀ R h x else none

/-- The data once `x` names a datum that they do not know. -/
def Branch.dim (c : Branch) : Option Nat → Branch
  | none => c
  | some x => { c with R := { c.R with env := lacking [x] c.R.env }, fog := x :: c.fog }

/-- The same, on the data of a path; the result can be a datum that they do not know. -/
def Loom.pose (G : Loom Φ) (c : Branch) (h : Head (Θo Φ) Empty) (x : Option Nat) : Option Branch := match G.ask c.R h x with
  | some R => some { c with R := R, fog := c.fog.filter fun y => decide (some y ≠ x) }
  | none => if G.heeds c.R h ∧ G.gleans c.R h x then some (c.dim x) else none

theorem Loom.pose_regs {G : Loom Φ} {c c' : Branch} {h : Head (Θo Φ) Empty} {x : Option Nat} (H : G.pose c h x = some c') : c'.regs = c.regs := by
  unfold Loom.pose at H
  split at H
  · cases H; rfl
  · split at H
    · cases H; cases x <;> rfl
    · cases H

/-- The deferred action of the site `s`. -/
def Loom.entry (G : Loom Φ) (s : Nat) : Option (ActDecl × Plan (Θo Φ) Empty) := G.acts.find? fun e => decide (e.1.site = s)

/-- The registration of the action `a` (B2.7.1). -/
def Branch.enroll (G : Loom Φ) (a : ActDecl) (c : Branch) : Option Branch := if a.prep.all (fun e => Opd.All (inside G.n) e.2) = true then (capture (look c.R.env) a.prep).bind fun vs =>
    match c.regs with
    | as :: l => if ∀ v ∈ vs, inside G.n v.2 = true then some { c with regs := ((a.site, vs) :: as) :: l } else none
    | [] => none
  else none

/-- The data at the start of a scope. -/
def Branch.push (c : Branch) : Branch := { c with regs := [] :: c.regs }

/-- The data once a scope is closed: its names are gone (B2.8.1, step 5). -/
def Branch.pop (xs : List Nat) (c : Branch) : Branch := { R := { c.R with env := lacking xs c.R.env }, regs := c.regs.tail, fog := c.fog.filter fun y => decide (y ∉ xs) }

/-- The sites of the actions that are registered in the innermost scope. -/
def Branch.sites (c : Branch) : List Nat := (c.regs.headD []).map (·.1)

/-- They are `ss`, in an open scope. -/
def Branch.heads (ss : List Nat) (c : Branch) : Prop := match c.regs with
  | as :: _ => as.map (·.1) = ss
  | [] => False

instance decTrackedHeads (ss : List Nat) (c : Branch) : Decidable (c.heads ss) := by unfold Branch.heads; split <;> infer_instance

/-- The data at the start of the action of the rank `k`: its values are bound (B2.7.3). -/
def Branch.started (k : Nat) (c : Branch) : Branch :=
  let vs := ((c.regs.headD []).getD k (0, [])).2
  { R := { c.R with env := vs.foldl (fun e v => (v.1, v.2) :: e) c.R.env }, regs := c.regs, fog := c.fog.filter fun y => decide (y ∉ vs.map (·.1)) }

/-- The declaration of the site `s`. -/
def Loom.declOf (G : Loom Φ) (s : Nat) : ActDecl := ((G.entry s).map (·.1)).getD (noAction (Θ := Θo Φ)).decl

/-- The rest `T` of a closing by `w`, for the registered sites `ss`: `run` executes the bodies. -/
def Loom.shuts (G : Loom Φ) (run : Plan (Θo Φ) Empty → List Branch → Option (List (Option Way × Branch))) (w : Option Way) (ss : List Nat) : List Do → List Branch → Option (List Branch)
  | [], Cs => some Cs
  | .fin e :: T, Cs => (eachOne (G.pose · (.fin e) none) Cs).bind (G.shuts run w ss T)
  | .act k :: T, Cs => (ss[k]?.bind G.entry).bind fun e => if ∀ c ∈ Cs, ∀ v ∈ ((c.regs.headD []).getD k (0, [])).2, inside G.n v.2 = true then (run (.scope e.1.region (e.2.atEdge w)) (Cs.map (Branch.started k))).bind (fun O => if ∀ c ∈ leaving O none, c.heads ss then G.shuts run w ss T (leaving O none) else none) else none

/-- A list without its repetitions. -/
def distinct {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | a :: l => if a ∈ l then distinct l else a :: distinct l

theorem mem_distinct {A : Type} [DecidableEq A] {a : A} : ∀ {l : List A}, a ∈ distinct l ↔ a ∈ l
  | [] => .rfl
  | b :: l => by
    unfold distinct
    split
    · rename_i h; exact ⟨fun h' => .tail _ (mem_distinct.1 h'), fun h' => mem_distinct.2 ((List.mem_cons.1 h').elim (fun e => e ▸ h) id)⟩
    · rw [List.mem_cons, List.mem_cons, mem_distinct]

/-- The sites that are registered at an exit: the same ones for each of its data. -/
def sitesAt (O : List (Option Way × Branch)) (w : Option Way) : List Nat := match leaving O w with
  | c :: _ => c.sites
  | [] => []

/-- **The execution of the plan on the data `Cs`**: the exits that it can take, each with its data; `o` says that the innermost activation takes the registrations (B2.7.1). -/
def Loom.exec (G : Loom Φ) : Nat → Bool → Plan (Θo Φ) Empty → List Branch → Option (List (Option Way × Branch))
  | 0, _, _, _ => none
  | n + 1, o, p, Cs => match p with
    | .skip => some (Cs.map (none, ·))
    | .op h x .skip .skip => (eachOne (G.pose · h x) Cs).map (·.map (none, ·))
    | .seq p q => (G.exec n o p Cs).bind fun O => settle O fun O => (G.exec n o q (leaving O none)).map (O.filter (·.1.isSome) ++ ·)
    | .cond t p q => if Opd.All (inside G.n) t = true then (eachOne (·.test t) Cs).bind fun _ =>
        (G.exec n o p (Cs.filter fun c => (c.test t).any (true ∈ ·))).bind fun O => (G.exec n o q (Cs.filter fun c => (c.test t).any (false ∈ ·))).map (O ++ ·) else none
    | .block ℓ none p => (G.exec n o p Cs).map (·.map fun x => (if (x.1.map Way.target) = some ℓ then none else x.1, x.2))
    | .exit w none => some (Cs.map (some w, ·))
    | .edge _ _ q => G.exec n o q Cs
    | .launch cl x => match cl.fn with
      | .code f => if (G.errands f).isSome = true ∧ (G.dest = [] ∨ Cs.length ≤ 1) then (G.hints.find? fun H => decide (H.site = cl.site)).bind fun H =>
          (eachOne (fun c => (G.send c.R cl x H).map fun R => { c with R := R, fog := c.fog.filter fun y => decide (some y ≠ x) }) Cs).map (·.map (none, ·)) else none
      | _ => none
    | .register a _ => if o = true then (eachOne (Branch.enroll G a) Cs).map (·.map (none, ·)) else none
    | .scope d p => (G.exec n (!d.region) p (Cs.map Branch.push)).bind fun O =>
        (eachOne (fun w => if ∀ c ∈ leaving O w, c.heads (sitesAt O w) then
          (G.shuts (G.exec n false) w (sitesAt O w) (tasksOf d w ((sitesAt O w).map G.declOf)) (leaving O w)).map (·.map fun c => (w, c.pop d.names)) else none) (distinct (O.map (·.1)))).map (·.flatten)
    | _ => none

/-- The plan is one of this tool (`Frag`), and the functions that it launches have a contract. -/
def Loom.simple (G : Loom Φ) : (Option Way → Bool) → Plan (Θo Φ) Empty → Bool
  | A, .skip => A none
  | A, .op _ _ .skip .skip => A none
  | A, .seq p q => G.simple (fun | none => true | some w => A (some w)) p && G.simple A q
  | A, .cond _ p q => G.simple A p && G.simple A q
  | A, .block ℓ _ p => A none && G.simple (fun | none => true | some w => decide (w.target = ℓ) || A (some w)) p
  | A, .exit w none => A (some w)
  | A, .edge _ p q => G.simple A p && G.simple A q
  | A, .launch cl _ => A none && match cl.fn with
    | .code f => (G.errands f).isSome
    | .held _ _ => false
  | A, .register a _ => A none && (G.entry a.site).isSome
  | A, .scope d p => d.unit.isNone && G.simple A p
  | _, _ => false

/-- The deferred actions of the plan are those of the table. -/
def Loom.Lists (G : Loom Φ) : Plan (Θo Φ) Empty → Prop
  | .op _ _ p q | .seq p q | .cond _ p q | .edge _ p q => G.Lists p ∧ G.Lists q
  | .loop p | .block _ _ p | .scope _ p => G.Lists p
  | .register a p => G.entry a.site = some (a, p)
  | _ => True

/-- The same, for the plan and for the bodies of the table, which have the forms of this tool. -/
def Loom.Drawn (G : Loom Φ) (p : Plan (Θo Φ) Empty) : Prop := G.Lists p ∧ ∀ e ∈ G.acts, G.Lists e.2 ∧ (G.simple (·.isNone) e.2 = true ∧ e.1.region.unit = none)

/-- The deferred actions of the plan, in their order. -/
def deferred : Plan (Θo Φ) Empty → List (ActDecl × Plan (Θo Φ) Empty)
  | .op _ _ p q | .seq p q | .cond _ p q | .edge _ p q => deferred p ++ deferred q
  | .loop p | .block _ _ p | .scope _ p => deferred p
  | .register a p => [(a, p)]
  | _ => []

theorem Loom.lists_of {G : Loom Φ} : ∀ {p : Plan (Θo Φ) Empty}, (∀ e ∈ deferred p, G.entry e.1.site = some e) → G.Lists p
  | .op _ _ _ _, h | .seq _ _, h | .cond _ _ _, h | .edge _ _ _, h => ⟨lists_of fun e he => h e (List.mem_append_left _ he), lists_of fun e he => h e (List.mem_append_right _ he)⟩
  | .loop p, h | .block _ _ p, h | .scope _ p, h => lists_of (p := p) h
  | .register _ _, h => h _ (.head _)
  | .skip, _ | .trap, _ | .exit _ _, _ | .intro _ _, _ | .call _, _ | .launch _ _, _ => trivial

theorem Loom.Lists.atEdge {G : Loom Φ} {v : Option Way} : ∀ {p : Plan (Θo Φ) Empty}, G.Lists p → G.Lists (p.atEdge v)
  | .op _ _ _ _, ⟨h₁, h₂⟩ | .seq _ _, ⟨h₁, h₂⟩ | .cond _ _ _, ⟨h₁, h₂⟩ => ⟨h₁.atEdge, h₂.atEdge⟩
  | .loop p, h | .block _ _ p, h | .scope _ p, h => Lists.atEdge (p := p) h
  | .edge w p q, ⟨h₁, h₂⟩ => by
    show G.Lists (if v = w then p.atEdge v else q.atEdge v)
    split
    · exact h₁.atEdge
    · exact h₂.atEdge
  | .skip, h | .trap, h | .exit _ _, h | .intro _ _, h | .register _ _, h | .call _, h | .launch _ _, h => h

/-- A plan without deferred action. -/
theorem Loom.simple.lists {G : Loom Φ} (h₀ : G.acts = []) : ∀ {p : Plan (Θo Φ) Empty} {A : Option Way → Bool}, G.simple A p = true → G.Lists p
  | .op hd x p q, A, h => by
    cases p <;> first | (cases h; done) | skip
    cases q <;> first | (cases h; done) | skip
    exact ⟨trivial, trivial⟩
  | .seq p q, A, h | .cond _ p q, A, h | .edge _ p q, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    exact ⟨simple.lists h₀ h.1, simple.lists h₀ h.2⟩
  | .block ℓ x p, A, h | .scope d p, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    exact simple.lists (p := p) h₀ h.2
  | .register a p, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    unfold Loom.entry at h; rw [h₀] at h; cases h.2
  | .loop p, _, h => by cases h
  | .skip, _, _ | .trap, _, _ | .exit _ _, _, _ | .intro _ _, _, _ | .call _, _, _ | .launch _ _, _, _ => trivial

theorem Loom.simple.drawn {G : Loom Φ} (h₀ : G.acts = []) {p : Plan (Θo Φ) Empty} {A : Option Way → Bool} (h : G.simple A p = true) : G.Drawn p := ⟨simple.lists h₀ h, by rw [h₀]; nofun⟩

theorem simple_atEdge {G : Loom Φ} {v : Option Way} : ∀ {p : Plan (Θo Φ) Empty} {A : Option Way → Bool}, G.simple A p = true → G.simple A (p.atEdge v) = true
  | .op hd x p q, A, h => by
    cases p <;> first | (cases h; done) | skip
    cases q <;> first | (cases h; done) | skip
    exact h
  | .seq p q, A, h | .cond _ p q, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    simp only [Plan.atEdge, Loom.simple, Bool.and_eq_true]
    exact ⟨simple_atEdge h.1, simple_atEdge h.2⟩
  | .edge w p q, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    show G.simple A (if v = w then p.atEdge v else q.atEdge v) = true
    split
    · exact simple_atEdge h.1
    · exact simple_atEdge h.2
  | .block ℓ x p, A, h | .scope d p, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    simp only [Plan.atEdge, Loom.simple, Bool.and_eq_true]
    exact ⟨h.1, simple_atEdge h.2⟩
  | .loop p, _, h => by cases h
  | .skip, _, h | .trap, _, h | .exit _ _, _, h | .intro _ _, _, h | .register _ _, _, h | .call _, _, h | .launch _ _, _, h => h

section
variable {W : Weave (Θo Φ)} {G : Loom Φ} {U : Ground Φ} {r : Sense} {m : Mach} {b : Bool}

theorem Loom.simple_frag (hN : ∀ f K, G.errands f = some K → W.tasks f = some (K.task Φ)) {φ : LVal → LVal} : ∀ (p : Plan (Θo Φ) Empty) (A : Option Way → Bool), G.simple A p = true → Frag W A (onPlan φ p)
  | .skip, _, h => h
  | .op hd x p q, A, h => by
    cases p <;> first | (cases h; done) | skip
    cases q <;> first | (cases h; done) | skip
    exact ⟨h, rfl, rfl, fun z _ _ => z.elim⟩
  | .seq p q, A, h | .cond _ p q, A, h | .edge _ p q, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    exact ⟨simple_frag hN p _ h.1, simple_frag hN q _ h.2⟩
  | .block ℓ x p, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    exact ⟨h.1, simple_frag hN p _ h.2⟩
  | .exit w o, A, h => by
    cases o with
    | some => cases h
    | none => exact ⟨rfl, h⟩
  | .launch cl _, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    split at h₂
    · rename_i f hf
      obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 h₂
      exact ⟨h₁, f, K.task Φ, by show onCallee _ cl.fn = _; rw [hf]; rfl, hN f K hK⟩
    · cases h₂
  | .register a p, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    exact h.1
  | .scope d p, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    exact ⟨by show d.unit.map _ = none; rw [Option.isNone_iff_eq_none.1 h.1]; rfl, simple_frag hN p _ h.2⟩
  | .loop _, _, h | .trap, _, h | .intro _ _, _, h | .call _, _, h => by cases h

/-! ## The facts -/

/-- The registered action that an entry stands for. -/
def Loom.action (G : Loom Φ) (r : Sense) (v : Nat × Names) : Action (Θo Φ) Empty := match G.entry v.1 with
  | some e => ⟨onAct (LVal.on r) e.1, v.2.map fun t => (t.1, t.2.on r), onPlan (LVal.on r) e.2⟩
  | none => noAction

/-- One of the data `Cs`, on the actual bindings. -/
def Loom.facts (G : Loom Φ) (U : Ground Φ) (r : Sense) (hT : Tends W G U r) (Cs : List Branch) : Guise W where
  holds as l pt := ∃ c ∈ Cs, as = c.regs.map (·.map (G.action r)) ∧ ∃ env₀, Veiled c.fog env₀ pt.env ∧ (G.fact U r hT c.R).holds l { pt with env := env₀ }
  steady _ l pt s' := fun ⟨c, hc, h₁, env₀, h₂, h⟩ hr => ⟨c, hc, h₁, env₀, h₂, (G.fact U r hT c.R).steady l { pt with env := env₀ } s' h hr⟩

variable {hT : Tends W G U r}

theorem Loom.facts_mono {Cs Cs' : List Branch} (h : ∀ R ∈ Cs, R ∈ Cs') {as : Regs (Θo Φ)} {l : Past (Θo Φ) Empty} {pt : Point} : (G.facts U r hT Cs).holds as l pt → (G.facts U r hT Cs').holds as l pt := fun ⟨R, hR, hp⟩ => ⟨R, h R hR, hp⟩

theorem Loom.fact.pay {R : Pass} {l : Past (Θo Φ) Empty} {pt : Point} (h : (G.fact U r hT R).holds l pt) : pt.pay = none := let ⟨_, _, _, _, _, _, h⟩ := h; h.pay

theorem Loom.facts.pay {Cs : List Branch} {as : Regs (Θo Φ)} {l : Past (Θo Φ) Empty} {pt : Point} (h : (G.facts U r hT Cs).holds as l pt) : pt.pay = none := by obtain ⟨c, -, -, env₀, -, h⟩ := h; exact Loom.fact.pay (pt := { pt with env := env₀ }) h

/-- A request that is one of each of the data is one of the list. -/
theorem poses_any {Cs Cs' : List Branch} {h : Head (Θo Φ) Empty} {x : Option Nat} (H : ∀ c ∈ Cs, ∃ c' ∈ Cs', c'.regs = c.regs ∧ ∀ (l : Past (Θo Φ) Empty) (env₀ : Env) (pt : Point), W.owed l → Veiled c.fog env₀ pt.env → (G.fact U r hT c.R).holds l { pt with env := env₀ } →
      ∃ d, h.request pt.env = some (.core d) ∧ Legal W.ctx d pt.st ∧ Covered (Θo Φ) pt.st.S d ∧ ∀ o w st', Adm m d pt.st o → Succ W.ctx d pt.st o w st' → w.1 = .normal ∧ W.owed (l ++ [Rec.of W.ctx d o pt.st st']) ∧
        ∃ env₁, Veiled c'.fog env₁ (ControlFlow.bind pt.env x w.2) ∧ (G.fact U r hT c'.R).holds (l ++ [Rec.of W.ctx d o pt.st st']) ⟨env₁, pt.pay, st'⟩) :
    Poses W m (G.facts U r hT Cs) h x (G.facts U r hT Cs') := by
  rintro as l pt ho ⟨c, hc, rfl, env₀, hv, hp⟩
  obtain ⟨c', hc', e₁, H⟩ := H c hc
  obtain ⟨d, h₁, h₂, h₃, h₄⟩ := H l env₀ pt ho hv hp
  refine ⟨d, h₁, h₂, h₃, fun o w st' ha hs => ?_⟩
  obtain ⟨k₁, k₂, env₁, k₃, k₄⟩ := h₄ o w st' ha hs
  exact ⟨k₁, k₂, c', hc', by rw [e₁], env₁, k₃, k₄⟩

theorem starting_any {Cs Cs' : List Branch} {cl : Call} {x : Option Nat} {f : Nat} {K : Task (Θo Φ) Empty} (hf : cl.fn = .code f) (hK : W.tasks f = some K)
    (H : ∀ c ∈ Cs, ∃ c' ∈ Cs', c'.regs = c.regs ∧ c'.fog = c.fog.filter (fun y => decide (some y ≠ x)) ∧ Sending W m (G.fact U r hT c.R) cl x (G.fact U r hT c'.R)) : Starting W m (G.facts U r hT Cs) cl x (G.facts U r hT Cs') := by
  refine ⟨f, K, hf, hK, ?_⟩
  rintro as l pt ho ⟨c, hc, rfl, env₀, hv, hp⟩
  obtain ⟨c', hc', e₁, e₂, f', K', hf', hK', H⟩ := H c hc
  cases hf.symm.trans hf'
  cases hK.symm.trans hK'
  obtain ⟨t, h₁, h₂, h₃, h₄, h₅⟩ := H l _ ho hp
  refine ⟨t, bound_below hv.1 h₁, h₂, h₃, h₄, fun F g₁ g₂ => ?_⟩
  obtain ⟨k₁, k₂⟩ := h₅ F g₁ g₂
  refine ⟨k₁, fun o w st' ha hs hc => ?_⟩
  obtain ⟨a₁, a₂⟩ := k₂ o w st' ha hs hc
  exact ⟨a₁, c', hc', by rw [e₁], _, by rw [e₂]; exact hv.bind x w.2, a₂⟩

theorem Loom.ask_sound {R R' : Pass} {h : Head (Θo Φ) Empty} {x : Option Nat} (ha : G.ask R h x = some R') : Asks W m (G.fact U r hT R) (onHead (LVal.on r) h) x (G.fact U r hT R') := by
  unfold Loom.ask at ha
  split at ha
  · unfold Loom.ask₀ at ha
    split at ha
    · exact Loom.await_sound ha
    · exact Loom.cleave_sound ha
    · exact Loom.act_sound ha
  · cases ha

/-- Other names for the same data. -/
theorem Loom.fact.renamed {R : Pass} {l : Past (Θo Φ) Empty} {pt : Point} {env : Env} {e : Names} (h : (G.fact U r hT R).holds l pt)
    (he : ∀ α : Nat → Nat, (∀ i < G.n, α i = r.a i) → (∀ x, pt.env x = (look R.env x).map (LVal.on ⟨α, r.q, r.v⟩)) → ∀ x, env x = (look e x).map (LVal.on ⟨α, r.q, r.v⟩)) (hi : G.n ≤ R.p.A.length → (∀ t ∈ R.env, inside R.p.A.length t.2 = true) → ∀ t ∈ e, inside R.p.A.length t.2 = true) :
    (G.fact U r hT { R with env := e }).holds l { pt with env := env } := by
  obtain ⟨hset, E, α, V, hsa, hV, hst⟩ := h
  exact ⟨hset, E, α, V, hsa, hV, { hst with env := he α hst.lits.1 hst.env, inside := hi hst.lits.2 hst.inside }⟩

/-- **A request on the data of a path is one of the plan that is executed**, also when its result is a datum that the data do not know. -/
theorem Loom.pose_sound {c c' : Branch} {h : Head (Θo Φ) Empty} {x : Option Nat} (H : G.pose c h x = some c') : ∀ (l : Past (Θo Φ) Empty) (env₀ : Env) (pt : Point), W.owed l → Veiled c.fog env₀ pt.env → (G.fact U r hT c.R).holds l { pt with env := env₀ } →
    ∃ d, ((onHead (LVal.on r) h).request pt.env = some (.core d) ∧ (onHead (LVal.on r) h).request env₀ = some (.core d)) ∧ Legal W.ctx d pt.st ∧ Covered (Θo Φ) pt.st.S d ∧ ∀ o w st', Adm m d pt.st o → Succ W.ctx d pt.st o w st' → w.1 = .normal ∧ W.owed (l ++ [Rec.of W.ctx d o pt.st st']) ∧
      ∃ env₁, Veiled c'.fog env₁ (ControlFlow.bind pt.env x w.2) ∧ (G.fact U r hT c'.R).holds (l ++ [Rec.of W.ctx d o pt.st st']) ⟨env₁, pt.pay, st'⟩ := by
  unfold Loom.pose at H
  split at H
  · rename_i R hR
    cases H
    intro l env₀ pt ho hv hp
    obtain ⟨d, h₁, h₂, h₃, h₄⟩ := Loom.ask_sound (m := m) hR l _ ho hp
    refine ⟨d, ⟨request_below hv.1 h₁, h₁⟩, h₂, h₃, fun o w st' ha hs => ?_⟩
    obtain ⟨k₁, k₂, k₃⟩ := h₄ o w st' ha hs
    exact ⟨k₁, k₂, _, hv.bind x w.2, k₃⟩
  · split at H
    · rename_i hc
      cases H
      intro l env₀ pt ho hv hp
      obtain ⟨d, h₁, h₂, h₃, h₄⟩ := Loom.gleans_sound (m := m) hc.2 ho hp
      refine ⟨d, ⟨request_below hv.1 h₁, h₁⟩, h₂, h₃, fun o w st' ha hs => ?_⟩
      obtain ⟨k₁, k₂, rfl, k₃⟩ := h₄ o w st' ha hs
      refine ⟨k₁, k₂, ?_⟩
      cases x with
      | none => exact ⟨env₀, by rw [show ControlFlow.bind pt.env none w.2 = pt.env by cases w.2 <;> rfl]; exact hv, hp⟩
      | some x =>
        obtain ⟨n, hn⟩ := k₃.resolve_left nofun
        refine ⟨_, by rw [hn]; exact hv.blur, ?_⟩
        refine Loom.fact.renamed (pt := { pt with env := env₀ }) (env := ControlFlow.unbind env₀ [x]) hp (fun α _ he y => ?_) fun _ hi t ht => hi t (List.mem_filter.1 ht).1
        rw [look_lacking]
        show (if y ∈ [x] then none else env₀ y) = _
        split
        · rfl
        · exact he y
    · cases H

theorem Loom.poses_sound {Cs Cs' : List Branch} {h : Head (Θo Φ) Empty} {x : Option Nat} (H : eachOne (G.pose · h x) Cs = some Cs') {Cs'' : List Branch} (hsub : ∀ c ∈ Cs', c ∈ Cs'') : Poses W m (G.facts U r hT Cs) (onHead (LVal.on r) h) x (G.facts U r hT Cs'') :=
  poses_any fun c hc => by
    obtain ⟨c', hc', e⟩ := (eachOne_some H).2 c hc
    refine ⟨_, hsub _ hc', Loom.pose_regs e, fun l env₀ pt ho hv hp => ?_⟩
    obtain ⟨d, h₁, h₂⟩ := Loom.pose_sound (m := m) (hT := hT) e l env₀ pt ho hv hp
    exact ⟨d, h₁.1, h₂⟩

/-- What such an operation asks respects the reserved authorities at each point of the data (B4.6.2). -/
theorem Loom.poses_minds {Cs Cs' : List Branch} {h : Head (Θo Φ) Empty} {x : Option Nat} (H : eachOne (G.pose · h x) Cs = some Cs') : Minds W (G.facts U r hT Cs) (.head (onHead (LVal.on r) h)) := ⟨routesFor G.via h, fun as l pt ho ⟨c, hc, _, env₀, hv, hp⟩ a ha => by
  obtain ⟨c', -, e⟩ := (eachOne_some H).2 c hc
  obtain ⟨d₀, h₁, -⟩ := Loom.pose_sound (m := .typed) (hT := hT) e l env₀ pt ho hv hp
  have hh : G.heeds c.R h := by
    unfold Loom.pose at e
    split at e
    · rename_i hR
      unfold Loom.ask at hR
      split at hR
      · assumption
      · cases hR
    · split at e
      · rename_i hc; exact hc.1
      · cases e
  exact disciplined_below hv.1 (hh.sound hp a ha) fun d hd => by cases hd.symm.trans h₁.1; exact h₁.2⟩

/-! ## The scopes and the deferred actions -/

theorem look_install {vs : List (Nat × LVal)} : ∀ {e : Names} {x : Nat}, look (vs.foldl (fun e v => (v.1, v.2) :: e) e) x = install (look e) vs x := by
  induction vs with
  | nil => exact fun {_ _} => rfl
  | cons v vs ih =>
    intro e x
    show look (vs.foldl _ ((v.1, v.2) :: e)) x = install (ControlFlow.bind (look e) (some v.1) (some v.2)) vs x
    rw [ih]
    congr 1
    funext y
    exact look_bind (x := some v.1) (v := some v.2) y

theorem installs_on {φ : LVal → LVal} {vs : List (Nat × LVal)} : ∀ {env env' : Env}, (∀ x, env x = (env' x).map φ) → ∀ x, install env (vs.map fun t => (t.1, φ t.2)) x = (install env' vs x).map φ := by
  induction vs with
  | nil => exact fun h => h
  | cons v vs ih =>
    intro env env' h
    refine ih fun x => ?_
    show (if x = v.1 then some (φ v.2) else env x) = (if x = v.1 then some v.2 else env' x).map φ
    split
    · rfl
    · exact h x

/-- What is registered in the innermost scope, in the facts. -/
theorem Loom.facts.fixed {Cs : List Branch} {ss : List Nat} (h : ∀ c ∈ Cs, c.heads ss) : (G.facts U r hT Cs).Fixed (ss.map fun s => (G.action r (s, [])).static) := by
  rintro as l pt hp
  refine ⟨Loom.facts.pay hp, ?_⟩
  obtain ⟨c, hc, rfl, -⟩ := hp
  have := h c hc
  unfold Branch.heads at this
  cases hr : c.regs with
  | nil => rw [hr] at this; exact this.elim
  | cons as l' =>
    rw [hr] at this
    subst this
    refine ⟨_, _, rfl, ?_⟩
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun v _ => ?_
    show (G.action r v).static = (G.action r (v.1, [])).static
    unfold Loom.action
    cases G.entry v.1 <;> rfl

theorem Loom.enroll_sound {Cs Cs' : List Branch} {a : ActDecl} {p : Plan (Θo Φ) Empty} (H : eachOne (Branch.enroll G a) Cs = some Cs') (he : G.entry a.site = some (a, p)) {as : Regs (Θo Φ)} {l : Past (Θo Φ) Empty} {pt : Point} (hp : (G.facts U r hT Cs).holds as l pt) :
    ∃ a₀ as' vs, as = a₀ :: as' ∧ capture pt.env (onAct (LVal.on r) a).prep = some vs ∧ (G.facts U r hT Cs').holds ((⟨onAct (LVal.on r) a, vs, onPlan (LVal.on r) p⟩ :: a₀) :: as') l pt := by
  obtain ⟨c, hc, rfl, env₀, hv, hp⟩ := hp
  obtain ⟨c', hc', e⟩ := (eachOne_some H).2 c hc
  unfold Branch.enroll at e
  split at e
  · rename_i hall
    obtain ⟨vs, hvs, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · rename_i a₀ l' hr
      split at e
      · rename_i hin
        cases e
        have hc := id hp
        obtain ⟨-, E, α, V, -, -, hst⟩ := hc
        have hprep : (onAct (LVal.on r) a).prep = a.prep.map fun t => (t.1, onOpd (LVal.on ⟨α, r.q, r.v⟩) t.2) := List.map_congr_left fun t ht =>
          Prod.ext rfl (opd_agree (fun v hv => (on_agree hst.lits.1 hv).symm) (List.all_eq_true.1 hall t ht))
        have hcap : capture env₀ (onAct (LVal.on r) a).prep = some (vs.map fun v => (v.1, v.2.on r)) := by
          rw [hprep, capture_on hst.env, hvs]
          exact congrArg some (List.map_congr_left fun v hv => Prod.ext rfl (on_agree hst.lits.1 (hin v hv)))
        refine ⟨a₀.map (G.action r), l'.map (·.map (G.action r)), _, by rw [hr]; rfl, capture_below hv.1 hcap, _, hc', ?_, env₀, hv, hp⟩
        show _ = ((a.site, vs) :: a₀).map (G.action r) :: _
        rw [List.map_cons, show G.action r (a.site, vs) = ⟨onAct (LVal.on r) a, vs.map fun t => (t.1, t.2.on r), onPlan (LVal.on r) p⟩ by unfold Loom.action; rw [he]]
      · cases e
    · cases e
  · cases e

variable (W m b U r hT) in
/-- The executions that `run` gives are those of the plans. -/
def Follows (G : Loom Φ) (hT : Tends W G U r) (run : Plan (Θo Φ) Empty → List Branch → Option (List (Option Way × Branch))) : Prop := ∀ {p : Plan (Θo Φ) Empty} {Cs : List Branch} {O : List (Option Way × Branch)} {ds : List Shelf}, G.Lists p → run p Cs = some O →
  Weft W m b ds (G.facts U r hT Cs) (onPlan (LVal.on r) p) fun w => G.facts U r hT (leaving O w)

/-- **The closing on the data is that of the scope** (B2.8.1). -/
theorem Loom.shuts_sound {run : Plan (Θo Φ) Empty → List Branch → Option (List (Option Way × Branch))} (hrun : Follows W U r m b G hT run) (hN : ∀ e ∈ G.acts, G.Lists e.2 ∧ (G.simple (·.isNone) e.2 = true ∧ e.1.region.unit = none)) {w : Option Way} {ss : List Nat} {d : ScopeDecl} {ds : List Shelf} : ∀ {T : List Do} {Cs Cs' : List Branch},
    (∀ c ∈ Cs, c.heads ss) → G.shuts run w ss T Cs = some Cs' → Closes W m b ds w (onScope (LVal.on r) d) (ss.map fun s => (G.action r (s, [])).static) (T.map (Do.map (LVal.on r))) (G.facts U r hT Cs) (G.facts U r hT (Cs'.map (Branch.pop d.names)))
  | [], Cs, _, hh, h => by
    cases h
    refine .nil fun a as l pt _ ⟨c, hc, e, env₀, hv, hp⟩ => ⟨_, List.mem_map_of_mem hc, ?_, _, hv.unbind _, ?_⟩
    · show as = c.regs.tail.map _
      cases hr : c.regs with
      | nil => rw [hr] at e; cases e
      | cons => rw [hr] at e; cases e; rfl
    · refine Loom.fact.renamed (pt := { pt with env := env₀ }) (env := ControlFlow.unbind env₀ d.names) hp (fun α _ he x => ?_) fun _ hi t ht => hi t (List.mem_filter.1 ht).1
      rw [look_lacking]
      show (if x ∈ d.names then none else env₀ x) = _
      split
      · rfl
      · exact he x
  | .fin e :: T, Cs, _, hh, h => by
    obtain ⟨Cs₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    refine .fin (Loom.poses_sound (h := .fin e) h₁ fun _ h => h) (Loom.poses_minds (h := .fin e) h₁) (Loom.shuts_sound hrun hN (fun c hc => ?_) h₂)
    obtain ⟨c₀, hc₀, e⟩ := (eachOne_some h₁).1 c hc
    have := hh c₀ hc₀
    unfold Branch.heads at this ⊢
    rw [Loom.pose_regs e]; exact this
  | .act k :: T, Cs, _, hh, h => by
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, hs, he⟩ := Option.bind_eq_some_iff.1 he
    split at h
    · rename_i hin
      obtain ⟨O, h₁, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · rename_i hO
        have hmem : e ∈ G.acts := List.mem_of_find?_eq_some he
        obtain ⟨hl, hsm, hu⟩ := hN e hmem
        have hσ : (ss.map fun s => (G.action r (s, [])).static).getD k noAction = ⟨onAct (LVal.on r) e.1, [], onPlan (LVal.on r) e.2⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, hs]
          show (G.action r (s, [])).static = _
          unfold Loom.action; rw [he]; rfl
        have hplan : (Plan.scope (onAct (LVal.on r) e.1).region ((onPlan (LVal.on r) e.2).atEdge w) : Plan (Θo Φ) Empty) = onPlan (LVal.on r) (.scope e.1.region (e.2.atEdge w)) := by rw [atEdge_on]; rfl
        refine .act (Q := fun w' => G.facts U r hT (leaving O w')) (P₁ := G.facts U r hT (Cs.map (Branch.started k))) (Loom.facts.fixed hh) (fun a as l pt _ ⟨c, hc, e', env₀, hv, hp⟩ => ?_) ?_ ?_ (fun _ _ _ => Loom.facts.pay) (Loom.shuts_sound hrun hN hO h)
        · -- the captured values are bound
          have hc₀ := hh c hc
          unfold Branch.heads at hc₀
          cases hr : c.regs with
          | nil => rw [hr] at hc₀; exact hc₀.elim
          | cons a₀ l' =>
            rw [hr] at hc₀ e'
            cases e'
            obtain ⟨v, hv', hvs⟩ : ∃ v, a₀[k]? = some v ∧ v.1 = s := by
              rw [← hc₀, List.getElem?_map] at hs
              exact Option.map_eq_some_iff.1 hs
            have hvals : ((a₀.map (G.action r)).getD k noAction).vals = v.2.map fun t => (t.1, t.2.on r) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, hv']
              show (G.action r v).vals = _
              unfold Loom.action; rw [hvs, he]
            have hget : ((c.regs.headD []).getD k (0, [])).2 = v.2 := by rw [hr]; show ((a₀.getD k (0, []))).2 = _; rw [List.getD_eq_getElem?_getD, hv']; rfl
            have hin' : ∀ t ∈ v.2, inside G.n t.2 = true := by have := hin c hc; rwa [hget] at this
            refine ⟨_, List.mem_map_of_mem hc, by show _ = c.regs.map _; rw [hr]; rfl, install env₀ (v.2.map fun t => (t.1, t.2.on r)), ?_, ?_⟩
            · rw [hvals]
              have := hv.install (vs := v.2.map fun t => (t.1, t.2.on r))
              rw [List.map_map] at this
              show Veiled (c.fog.filter fun y => decide (y ∉ ((c.regs.headD []).getD k (0, [])).2.map (·.1))) _ _
              rw [hget]; exact this
            · have hpay := Loom.fact.pay hp
              have := Loom.fact.renamed (env := install env₀ (v.2.map fun t => (t.1, t.2.on r))) (e := v.2.foldl (fun e v => (v.1, v.2) :: e) c.R.env) hp (fun α hα he x => ?_) fun hn hi t ht => ?_
              · show (G.fact U r hT { c.R with env := (((c.regs.headD []).getD k (0, [])).2).foldl _ c.R.env }).holds l ⟨_, none, pt.st⟩
                rw [hget, ← show pt.pay = none from hpay]; exact this
              · rw [look_install, ← installs_on he, show (v.2.map fun t => (t.1, t.2.on r)) = v.2.map fun t => (t.1, LVal.on ⟨α, r.q, r.v⟩ t.2) from List.map_congr_left fun t ht => Prod.ext rfl (on_agree hα (hin' t ht)).symm]
              · have key : ∀ (vs : List (Nat × LVal)) (e : Names), t ∈ vs.foldl (fun e v => (v.1, v.2) :: e) e → t ∈ vs ∨ t ∈ e := fun vs => by
                  induction vs with
                  | nil => exact fun _ h => .inr h
                  | cons u vs ih => exact fun e h => (ih _ h).elim (fun h => .inl (.tail _ h)) fun h => (List.mem_cons.1 h).elim (fun e => .inl (e ▸ .head _)) .inr
                rcases key _ _ ht with h | h
                · exact inside_mono hn (hin' t h)
                · exact hi t h
        · rw [hσ, hplan]
          refine Loom.simple_frag hT.tasks.2.2 _ _ ?_
          show (e.1.region.unit.isNone && _) = true
          rw [hu]
          exact simple_atEdge hsm
        · rw [hσ, hplan]
          exact hrun hl.atEdge h₁
      · cases h
    · cases h

/-! ## The plan -/

/-- **The execution on the data is that of the plan that is executed**: the judgment derives it, with the facts of its exits. -/
theorem Loom.exec_sound (hN : ∀ e ∈ G.acts, G.Lists e.2 ∧ (G.simple (·.isNone) e.2 = true ∧ e.1.region.unit = none)) : ∀ (n : Nat) {o : Bool} {p : Plan (Θo Φ) Empty} {Cs : List Branch} {O : List (Option Way × Branch)} {ds : List Shelf}, (o = true → ∃ d ds', ds = .opened d :: ds' ∧ d.region = false) →
    G.Lists p → G.exec n o p Cs = some O → Weft W m b ds (G.facts U r hT Cs) (onPlan (LVal.on r) p) fun w => G.facts U r hT (leaving O w)
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, o, p, Cs, O, ds, ho, hl, h => by
    have normal : ∀ {l : List Branch} {R : Branch} {w : Option Way}, R ∈ l → R ∈ leaving (l.map (w, ·)) w := fun hR => mem_leaving.2 (List.mem_map_of_mem hR)
    cases p with
    | skip => cases h; exact .skip fun as l pt => G.facts_mono fun R hR => normal hR
    | op hd x p q =>
      cases p <;> first | (cases h; done) | skip
      cases q <;> first | (cases h; done) | skip
      obtain ⟨Cs', h₁, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact .op (Loom.poses_sound h₁ fun _ hR => normal hR) (Loom.poses_minds h₁)
    | seq p q =>
      obtain ⟨O₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
      rw [settle_eq] at h₂
      obtain ⟨O₂, h₃, e⟩ := Option.map_eq_some_iff.1 h₂
      cases e
      refine .seq (Loom.exec_sound hN n ho hl.1 h₁) ((Loom.exec_sound hN n ho hl.2 h₃).mono (fun _ _ _ _ h => h) fun w as l pt _ => G.facts_mono fun R hR => mem_leaving.2 (List.mem_append_right _ (mem_leaving.1 hR))) fun w as l pt _ => G.facts_mono fun R hR => ?_
      exact mem_leaving.2 (List.mem_append_left _ (List.mem_filter.2 ⟨mem_leaving.1 hR, rfl⟩))
    | cond t p q =>
      simp only [Loom.exec] at h
      split at h
      · rename_i hlit
        obtain ⟨vs, h₀, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨O₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨O₂, h₃, e⟩ := Option.map_eq_some_iff.1 h₂
        cases e
        refine .cond (S := fun i => G.facts U r hT (Cs.filter fun c => (c.test t).any (i ∈ ·))) (fun as l pt _ ⟨c, hc, e₀, env₀, hv, hp⟩ => ?_)
          ((Loom.exec_sound hN n ho hl.1 h₁).mono (fun _ _ _ _ h => h) fun w as l pt _ => G.facts_mono fun R hR => mem_leaving.2 (List.mem_append_left _ (mem_leaving.1 hR)))
          ((Loom.exec_sound hN n ho hl.2 h₃).mono (fun _ _ _ _ h => h) fun w as l pt _ => G.facts_mono fun R hR => mem_leaving.2 (List.mem_append_right _ (mem_leaving.1 hR)))
        obtain ⟨is, -, hi⟩ := (eachOne_some h₀).2 c hc
        have pick : ∀ {i}, i ∈ is → c ∈ Cs.filter fun c => (c.test t).any (i ∈ ·) := fun hm => List.mem_filter.2 ⟨hc, by rw [hi]; simpa using hm⟩
        unfold Branch.test at hi
        split at hi
        · -- the data know the value
          rename_i i hi'
          cases hi
          refine ⟨i, ?_, c, pick (.head _), e₀, env₀, hv, hp⟩
          obtain ⟨-, E, α, V, -, -, hst⟩ := hp
          rw [opd_agree (φ := LVal.on r) (ψ := LVal.on ⟨α, r.q, r.v⟩) (P := inside G.n) (fun v hv => (on_agree hst.lits.1 hv).symm) hlit]
          unfold Pass.test at hi'
          obtain ⟨v, hv', hi'⟩ := Option.bind_eq_some_iff.1 hi'
          obtain ⟨u, hu, hone⟩ := Option.bind_eq_some_iff.1 hv'
          unfold testOf
          rw [eval_below hv.1 ((eval_on hst.env _).trans (congrArg (Option.map _) hu))]
          split at hi'
          · rename_i hv₀
            cases hi'
            match u, hone with
            | .data [_], hone =>
              cases hone
              show some (decide (r.v v ≠ 0)) = _
              rw [hT.known.reads.lit hv₀]
          · cases hi'
        · -- the value is one datum
          obtain ⟨x, rfl, hx, rfl⟩ : ∃ x, t = .var x ∧ (x ∈ c.fog ∨ (((look c.R.env x).bind LVal.one?).isSome ∧ x ∉ c.fog)) ∧ is = [true, false] := by
            cases t with
            | var x =>
              dsimp only at hi
              split at hi
              · rename_i hx; cases hi; exact ⟨x, rfl, hx, rfl⟩
              · cases hi
            | lit | nth => cases hi
          obtain ⟨v, hv'⟩ : ∃ v, pt.env x = some (.data [v]) := by
            rcases hx with hx | ⟨hx, hnf⟩
            · exact hv.2 x hx
            · obtain ⟨-, E, α, V, -, -, hst⟩ := hp
              obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hx
              obtain ⟨u', hu', hone⟩ := Option.bind_eq_some_iff.1 hu
              match u', hu', hone with
              | .data [a], hu', _ => exact ⟨r.v a, hv.1 x _ ((hst.env x).trans (congrArg (Option.map _) hu'))⟩
          refine ⟨decide (v ≠ 0), ?_, c, pick (by cases decide (v ≠ 0) <;> decide), e₀, env₀, hv, hp⟩
          show testOf pt.env (.var x) = _
          unfold testOf
          rw [show (Opd.var x).eval pt.env = some (.data [v]) from hv']; rfl
      · cases h
    | block ℓ x p =>
      cases x with
      | some => cases h
      | none =>
        obtain ⟨O₁, h₁, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        refine .block (Loom.exec_sound hN n ho hl h₁) (fun w as l pt hp => Loom.facts.pay hp) (fun as l pt _ => G.facts_mono fun R hR => mem_leaving.2 (List.mem_map.2 ⟨_, mem_leaving.1 hR, rfl⟩)) fun w as l pt _ hp => ?_
        split
        · rename_i e
          refine G.facts_mono (fun R hR => mem_leaving.2 (List.mem_map.2 ⟨_, mem_leaving.1 hR, ?_⟩)) hp
          exact Prod.ext (ite_eq_left (congrArg some e)) rfl
        · rename_i e
          refine G.facts_mono (fun R hR => mem_leaving.2 (List.mem_map.2 ⟨_, mem_leaving.1 hR, ?_⟩)) hp
          exact Prod.ext (ite_eq_right fun e' => e (Option.some.inj e')) rfl
    | exit w o =>
      cases o with
      | some => cases h
      | none => cases h; exact .exit fun as l pt _ hp => ⟨Loom.facts.pay hp, G.facts_mono (fun R hR => normal hR) hp⟩
    | edge v p q => exact .edge (Loom.exec_sound hN n ho hl.2 h)
    | launch cl x =>
      simp only [Loom.exec] at h
      split at h
      · rename_i f hf
        split at h
        · rename_i hK
          obtain ⟨hK, hone⟩ := hK
          obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 hK
          obtain ⟨H, -, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨Cs', h₁, e⟩ := Option.map_eq_some_iff.1 h
          cases e
          refine .launch (starting_any (f := f) (K := K.task Φ) (by show onCallee _ cl.fn = _; rw [hf]; rfl) (hT.tasks.2.2 f K hK) fun c hc => ?_) fun f' K' hf' hK' F hF => ?_
          · obtain ⟨c', hc', e⟩ := (eachOne_some h₁).2 c hc
            obtain ⟨R', hR', rfl⟩ := Option.map_eq_some_iff.1 e
            exact ⟨_, normal hc', rfl, rfl, Loom.send_sound hR'⟩
          · have : f' = f := by
              have hf' : onCallee (LVal.on r) cl.fn = .code f' := hf'
              rw [hf] at hf'; exact (Callee.code.inj hf').symm
            subst this
            cases hK'.symm.trans (hT.tasks.2.2 f' K hK)
            have hF : F.sig = K.sig := hF
            rcases hone with hd | hone
            · exact ⟨[], fun _ _ _ _ _ d hd' => by rw [hT.dest.1, hd] at hd'; cases hd'⟩
            · match Cs, hone with
              | [], _ => exact ⟨[], fun _ _ _ _ ⟨_, hR, _⟩ => by cases hR⟩
              | [c], _ =>
                obtain ⟨c', -, e⟩ := (eachOne_some h₁).2 c (.head _)
                obtain ⟨R', hR', -⟩ := Option.map_eq_some_iff.1 e
                obtain ⟨n, hn⟩ := Loom.send_heeds (hT := hT) hR' hf hK hF
                refine ⟨List.replicate n [], fun as l pt hol ⟨c₁, hc₁, _, env₀, hv, hp⟩ a ha => ?_⟩
                cases List.mem_singleton.1 hc₁
                obtain ⟨f₁, K₁, -, -, H⟩ := Loom.send_sound (m := .typed) (hT := hT) hR'
                obtain ⟨t, ht, -⟩ := H l _ hol hp
                refine disciplined_below hv.1 (hn l _ hp a ha) fun d hd => ?_
                have hd : (((onCall (LVal.on r) cl).bound pt.env).bind fun t => if t.Boards F.sig then some (Req.core (F.departs t)) else none) = some (.core d) := hd
                show (((onCall (LVal.on r) cl).bound env₀).bind fun t => if t.Boards F.sig then some (Req.core (F.departs t)) else none) = some (.core d)
                rw [bound_below hv.1 ht] at hd
                rw [ht]; exact hd
        · cases h
      · cases h
    | register a p =>
      simp only [Loom.exec] at h
      split at h
      · rename_i ho'
        obtain ⟨Cs', h₁, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        obtain ⟨d, ds', rfl, hd⟩ := ho ho'
        refine .register hd fun as l pt _ hp => ?_
        obtain ⟨a₀, as', vs, k₁, k₂, k₃⟩ := Loom.enroll_sound h₁ hl hp
        exact ⟨a₀, as', vs, k₁, k₂, G.facts_mono (fun R hR => normal hR) k₃⟩
      · cases h
    | scope d p =>
      obtain ⟨O₁, h₁, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨Os, h₂, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      have hw : ∀ w, leaving O₁ w ≠ [] → ∃ Cs', (∀ c ∈ leaving O₁ w, c.heads (sitesAt O₁ w)) ∧ G.shuts (G.exec n false) w (sitesAt O₁ w) (tasksOf d w ((sitesAt O₁ w).map G.declOf)) (leaving O₁ w) = some Cs' ∧ ∀ c ∈ Cs', (w, c.pop d.names) ∈ Os.flatten := fun w hne => by
        obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨l, hl, e⟩ := (eachOne_some h₂).2 w (mem_distinct.2 (List.mem_map.2 ⟨_, mem_leaving.1 hc, rfl⟩))
        split at e
        · rename_i hh
          obtain ⟨Cs', h₃, rfl⟩ := Option.map_eq_some_iff.1 e
          exact ⟨Cs', hh, h₃, fun c hc => List.mem_flatten.2 ⟨_, hl, List.mem_map_of_mem hc⟩⟩
        · cases e
      refine .scope (S := G.facts U r hT (Cs.map Branch.push)) (R := fun w => G.facts U r hT (leaving O₁ w)) (fun w => (sitesAt O₁ w).map fun s => (G.action r (s, [])).static)
        (fun as l pt _ ⟨c, hc, e, env₀, hv, hp⟩ => ⟨_, List.mem_map_of_mem hc, by rw [e]; rfl, env₀, hv, hp⟩) (Loom.exec_sound hN n (fun ho => ⟨_, _, rfl, by show d.region = false; simpa using ho⟩) hl h₁) (fun w => ?_) fun w ⟨as, l, pt, hp⟩ => ?_
      · by_cases hne : leaving O₁ w = []
        · rw [hne]; exact fun _ _ _ ⟨_, h, _⟩ => by cases h
        · obtain ⟨_, hh, -⟩ := hw w hne
          exact Loom.facts.fixed hh
      · obtain ⟨c, hc, -⟩ := hp
        obtain ⟨Cs', hh, h₃, hsub⟩ := hw w (List.ne_nil_of_mem hc)
        have hdecl : (((sitesAt O₁ w).map fun s => (G.action r (s, [])).static).map (·.decl)) = ((sitesAt O₁ w).map G.declOf).map (onAct (LVal.on r)) := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun s _ => ?_
          show (G.action r (s, [])).decl = onAct (LVal.on r) (G.declOf s)
          unfold Loom.action Loom.declOf
          cases G.entry s <;> rfl
        rw [hdecl, tasksOf_on]
        refine (Loom.shuts_sound (fun {p Cs O ds} hl h => Loom.exec_sound hN n (fun e => by cases e) hl h) hN hh h₃).mono fun as l pt _ => G.facts_mono fun c hc => ?_
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
        exact mem_leaving.2 (hsub c₀ hc₀)
    | _ => cases h

end

end Ern.Corpus.ControlFlow.Roles
