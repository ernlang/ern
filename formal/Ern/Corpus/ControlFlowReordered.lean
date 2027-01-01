import Ern.ControlFlow.Renamed
import Ern.Corpus.ControlFlowPremises
import Ern.Corpus.ControlFlowBatchRuns
import Ern.Corpus.ControlFlowUnordered

/-!
# Control flow corpus: two orders of the same steps (test module)

* `Swapped`: what is computed to compare two configurations under a renaming: the frames and the lives of the contexts, the places, the contents, the anchors, the authorities, the locks, and of each control its phase, its bindings, its open calls and its next request;
* `entries_swap`: two contexts enter a function, one before the other or the reverse: the two frames, their places and their authorities have exchanged their numbers, and nothing else has changed;
* `launched_orders`, `loaned_orders`, `batched_orders`: the same configuration, by two orders, for a launched task, for a task that has received a value, and for a fixed number of tasks;
* `right_given`: a creation and the first write through the right that it yields do not commute: there is no such request before, and the order of the history relates them.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Reordered

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

def Holder.on (φ : Relabel) : Holder → Holder
  | .frame f => .frame (φ.frame f)
  | .place p => .place (φ.place p)

/-- The finite part of a control: its phase, its bindings of the names `ns`, its open calls, and its next request in a readable form. -/
def outline (P : Program (capΘ at4 sat ends) Empty) (ns : List Nat) (S : SC) (q : Ctl (capΘ at4 sat ends) Empty) : (Phase × List (Option LVal)) × (List Nat × Nat) × Option Stride :=
  ((q.phase, ns.map q.env), (q.calls, q.next), match request P q with
    | some (.core d) => some (strideOf S d .none)
    | _ => none)

/-- The contexts, with their frames and their lives, the counts of the identities and the locks. -/
def SwappedCounts (φ : Relabel) (st st' : Shared) : Prop := (st'.S.A.length = st.S.A.length ∧ st'.S.P.length = st.S.P.length ∧ st'.S.nF = st.S.nF ∧ st'.S.pins.length = st.S.pins.length) ∧
  st'.S.C = st.S.C.map (fun x => { x with stack := x.stack.map φ.frame, parent := x.parent.map φ.frame }) ∧ st'.L.reg = st.L.reg.map fun e => { e with guarded := φ.auth e.guarded, grant := e.grant.map φ.auth }

instance (φ : Relabel) (st st' : Shared) : Decidable (SwappedCounts φ st st') := by unfold SwappedCounts; infer_instance

/-- The places, with their parents and their owners, their initialization, their contents and their anchors. -/
def SwappedPlaces (φ : Relabel) (st st' : Shared) : Prop := ∀ p < st.S.P.length, st'.S.P[φ.place p]? = (st.S.P[p]?).map (fun x => { x with parent := x.parent.map φ.place, owner := Holder.on φ x.owner }) ∧
  st'.S.dead (φ.place p) = st.S.dead p ∧ st'.S.I (φ.place p) = st.S.I p ∧ st'.V (φ.place p) = st.V p ∧ st'.S.D (φ.place p) = (st.S.D p).map φ.auth

instance (φ : Relabel) (st st' : Shared) : Decidable (SwappedPlaces φ st st') := by unfold SwappedPlaces; infer_instance

def SwappedAuths (φ : Relabel) (st st' : Shared) : Prop := ∀ a < st.S.A.length, st'.S.A[φ.auth a]? = (st.S.A[a]?).map fun y => { y with origin := y.origin.map φ.auth, footprint := y.footprint.map φ.place, holder := Holder.on φ y.holder }

instance (φ : Relabel) (st st' : Shared) : Decidable (SwappedAuths φ st st') := by unfold SwappedAuths; infer_instance

def SwappedControls (P : Program (capΘ at4 sat ends) Empty) (ns : List Nat) (φ : Relabel) (σ σ' : Config (Ctl (capΘ at4 sat ends) Empty)) : Prop := ∀ c < σ.st.S.C.length, (σ'.Q c).map (outline P ns σ'.st.S) = (σ.Q c).map fun q => outline P ns σ'.st.S (q.over φ)

instance (P : Program (capΘ at4 sat ends) Empty) (ns : List Nat) (φ : Relabel) (σ σ' : Config (Ctl (capΘ at4 sat ends) Empty)) : Decidable (SwappedControls P ns φ σ σ') := by
  unfold SwappedControls
  haveI : DecidableEq ((Phase × List (Option LVal)) × (List Nat × Nat) × Option Stride) := inferInstance
  infer_instance

/-- **The two configurations are the same one, under the renaming `φ`** (B1.5), for the program `P` and its names `ns`. -/
structure Swapped (P : Program (capΘ at4 sat ends) Empty) (ns : List Nat) (φ : Relabel) (σ σ' : Config (Ctl (capΘ at4 sat ends) Empty)) : Prop where
  counts : SwappedCounts φ σ.st σ'.st
  places : SwappedPlaces φ σ.st σ'.st
  auths : SwappedAuths φ σ.st σ'.st
  controls : SwappedControls P ns φ σ σ'

instance (P : Program (capΘ at4 sat ends) Empty) (ns : List Nat) (φ : Relabel) (σ σ' : Config (Ctl (capΘ at4 sat ends) Empty)) : Decidable (Swapped P ns φ σ σ') :=
  decidable_of_iff (SwappedCounts φ σ.st σ'.st ∧ SwappedPlaces φ σ.st σ'.st ∧ SwappedAuths φ σ.st σ'.st ∧ SwappedControls P ns φ σ σ')
    ⟨fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩, fun h => ⟨h.counts, h.places, h.auths, h.controls⟩⟩

/-- Two executions of the machine from the start of `P`, whose operations satisfy `Q`, and which reach the same configuration under the renaming `φ`. -/
def Joined (P : Program (capΘ at4 sat ends) Empty) (m : Mach) (ns : List Nat) (φ : Relabel) (Q : List (Nat × Stride) → List (Nat × Stride) → Prop) : Prop :=
  ∃ h σ h' σ', Run (Step P (Ext.empty _) m) (.running P.init) h (.running σ) ∧ Run (Step P (Ext.empty _) m) (.running P.init) h' (.running σ') ∧ Q (stridesOf h) (stridesOf h') ∧ Swapped P ns φ σ σ'

/-- Each context does the same operations, and their order is another one. -/
def Reorders (l l' : List (Nat × Stride)) : Prop := l ≠ l' ∧ ∀ c < 5, (l.filter fun x => decide (x.1 = c)) = l'.filter fun x => decide (x.1 = c)

instance (l l' : List (Nat × Stride)) : Decidable (Reorders l l') := by unfold Reorders; infer_instance

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

/-- It is decided in one pass of the common part `cs`, then of each of the two continuations. -/
theorem joined {P : Program (capΘ at4 sat ends) Empty} {m : Mach} {ns : List Nat} {φ : Relabel} {Q : List (Nat × Stride) → List (Nat × Stride) → Prop} [∀ l l', Decidable (Q l l')] (cs cs₁ cs₂ : List (Nat × Nat))
    (h : ((stroll P .typed (rounds cs) P.init []).bind fun t₀ => (stroll P .typed (rounds cs₁) t₀.2 t₀.1).bind fun t => (stroll P .typed (rounds cs₂) t₀.2 t₀.1).map fun t' => decide (Q t.1.reverse t'.1.reverse ∧ Swapped P ns φ t.2 t'.2)) = some true) : Joined P m ns φ Q := by
  obtain ⟨⟨l₀, σ₀⟩, h₀, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨l₁, σ₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨l₂, σ₂⟩, h₃, h₄⟩ := Option.map_eq_some_iff.1 h₂
  obtain ⟨c₁, c₂, c₃⟩ := stroll_spec h₀
  obtain ⟨a₁, a₂, a₃⟩ := stroll_spec h₁
  obtain ⟨b₁, b₂, b₃⟩ := stroll_spec h₃
  obtain ⟨h₅, h₆⟩ := of_decide_eq_true h₄
  have r₀ := runs_run (runs_any m c₁)
  rw [c₃] at r₀
  have app : ∀ x y : List (Config (Ctl (capΘ at4 sat ends) Empty) × Act (capΘ at4 sat ends) Empty), stridesOf (x ++ y) = stridesOf x ++ stridesOf y := fun x y => List.filterMap_append
  refine ⟨_, _, _, _, r₀.append (runs_run (runs_any m a₁)), r₀.append (runs_run (runs_any m b₁)), ?_, by rw [a₃, b₃]; exact h₆⟩
  rw [app, app]
  rw [a₂, b₂, c₂] at h₅; exact h₅

end

/-! ## Two entries of a function (B4.4.2; S1 §72; S2 C4) -/

/-- `aid()`: `let mut t = 4`. -/
def aid : Func Θf Empty where
  name := 11
  sig := {}
  schema := { locals := [(12, leaf)] }
  body := once (.write (.var 12) (datum 4))

/-- `ask()`: `aid()`. -/
def ask : Func Θf Empty where
  name := 10
  sig := {}
  body := .call { fn := .code 11, site := 5 }

/-- The launch of `ask()`, whose identity is bound to `task`. -/
def asking (site task : Nat) : Plan Θf Empty := .launch { fn := .code 10, site := site } (some task)

/-- `let j = launch ask(); let k = launch ask(); join j; join k`. -/
def twoCalls : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := []
  entryEnv := fun _ => none
  entry := chained [asking 1 22, asking 2 23, once (.join (.var 22)), once (.join (.var 23))]
  funs := [ask, aid]

/-- The numbers from `a` on and from `b` on, `n` of each, are exchanged. -/
def exchange (a b n x : Nat) : Nat := if a ≤ x ∧ x < a + n then b + (x - a) else if b ≤ x ∧ x < b + n then a + (x - b) else x

/-- **The two contexts enter the function in one order or in the other** (B1.5; B4.4.2; S1 §72): the frames 4 and 5, with their places and their authorities, have exchanged their numbers; the contexts, the contents, the anchors and the controls are, renamed, the same. -/
theorem entries_swap (m : Mach) : Joined twoCalls m [12, 22, 23] ⟨exchange 2 4 2, exchange 2 4 2, exchange 4 5 1⟩ fun l l' =>
    l = [(0, .did (.enter [] 0)), (0, .launch 1 [] []), (0, .launch 2 [] []), (1, .did (.write 0 0 [0])), (1, .did (.enter [] 2)), (1, .did (.write 2 2 [0])), (2, .did (.write 1 1 [0])), (2, .did (.enter [] 2)), (2, .did (.write 4 4 [0]))] ∧
      l' = [(0, .did (.enter [] 0)), (0, .launch 1 [] []), (0, .launch 2 [] []), (2, .did (.write 1 1 [0])), (2, .did (.enter [] 2)), (2, .did (.write 2 2 [0])), (1, .did (.write 0 0 [0])), (1, .did (.enter [] 2)), (1, .did (.write 4 4 [0]))] := by
  refine joined [(0, 6)] [(1, 12), (2, 12)] [(2, 12), (1, 12)] ?_
  decide +kernel

/-! ## The same configuration by two orders (B1.5; B7.29) -/

/-- What the launched task does. -/
def setting : List (Nat × Stride) :=
  [(1, .did (.write 4 2 [0])), (1, .did (.write 3 0 [7])), (1, .finish)]

/-- What its creator does before the launch, and the launch. -/
def launchingSet : List (Nat × Stride) :=
  [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [3] [])]

/-- A launched task, and the write of its creator, after it or before it. -/
theorem launched_orders (m : Mach) : Joined Launched.program m [1, 2, 10, 22] .same (fun l l' => l = launchingSet ++ setting ++ [(0, .did (.write 1 1 [3]))] ∧ l' = launchingSet ++ [(0, .did (.write 1 1 [3]))] ++ setting) ∧
    Reorders (launchingSet ++ setting ++ [(0, .did (.write 1 1 [3]))]) (launchingSet ++ [(0, .did (.write 1 1 [3]))] ++ setting) := by
  refine ⟨joined [(0, 23)] [(1, 9), (0, 3)] [(0, 3), (1, 9)] ?_, ?_⟩ <;> decide +kernel

/-- What the task that has received a value does. -/
def working : List (Nat × Stride) :=
  [(1, .did (.write 8 3 [0])), (1, .did (.read 9 4)), (1, .did (.write 6 0 [7])), (1, .finish)]

/-- What its creator does before it writes elsewhere. -/
def launchingWork : List (Nat × Stride) :=
  [(0, .did (.enter [] 3)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [7])), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 3 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 4)),
    (0, .did (.release 5)), (0, .did (.derive 3 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .launch 1 [6] [(7, 1)]), (0, .did (.release 7))]

/-- A task that has received a value, and what its creator does beside it. -/
theorem loaned_orders (m : Mach) : Joined (Loaned.program 7) m [1, 2, 3, 10, 22, 30, 31] .same (fun l l' => l = launchingWork ++ [(0, .did (.write 2 2 [3]))] ++ working ∧ l' = launchingWork ++ working ++ [(0, .did (.write 2 2 [3]))]) ∧
    Reorders (launchingWork ++ [(0, .did (.write 2 2 [3]))] ++ working) (launchingWork ++ working ++ [(0, .did (.write 2 2 [3]))]) := by
  refine ⟨joined [(0, 40)] [(0, 6), (1, 12)] [(1, 12), (0, 6)] ?_, ?_⟩ <;> decide +kernel

/-- What the entry of the fixed number of tasks does until it has observed the flag after its first launch. -/
def dividing : List (Nat × Stride) :=
  [(0, .did (.enter [] 21)), (0, .did (.write 0 0 [0])), (0, .did (.write 1 1 [7])), (0, .did (.write 6 19 [0])), (0, .did (.write 2 4 [0])), (0, .did (.write 2 5 [0])), (0, .did (.write 2 7 [0])), (0, .did (.write 2 8 [0])),
    (0, .did (.write 2 9 [0])), (0, .did (.write 3 11 [0])), (0, .did (.write 3 12 [0])), (0, .did (.write 4 14 [0])), (0, .did (.write 4 15 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 5 18 [0])),
    (0, .split 2 [[3], [6], [9]]), (0, .did (.derive 1 1 .observe)), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 8 3 .observe)), (0, .did (.derive 3 10 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [1])),
    (0, .did (.release 13)), (0, .did (.release 14)), (0, .did (.derive 8 3 .modify)), (0, .did (.derive 3 10 .modify)), (0, .launch 1 [11, 12, 15, 16] []), (0, .see 0 0)]

/-- What the first task does. -/
def firstTask : List (Nat × Stride) :=
  [(1, .did (.write 17 21 [0])), (1, .did (.read 11 1)), (1, .did (.write 15 4 [7])), (1, .did (.write 15 5 [7])), (1, .did (.write 16 11 [7])), (1, .did (.write 16 12 [0])), (1, .store 0 [1]), (1, .finish)]

/-- What its creator does meanwhile, for its next launch. -/
def meanwhile : List (Nat × Stride) :=
  [(0, .did (.derive 1 1 .observe)), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 9 6 .observe)), (0, .did (.derive 4 13 .observe)), (0, .did (.read 6 19)), (0, .did (.write 6 19 [2]))]

/-- A task among a fixed number of them, and what its creator reserves for the next one. -/
theorem batched_orders (m : Mach) : Joined (Batched.program 3 7) m [1, 2] .same (fun l l' => l = dividing ++ firstTask ++ meanwhile ∧ l' = dividing ++ meanwhile ++ firstTask) ∧ Reorders (dividing ++ firstTask ++ meanwhile) (dividing ++ meanwhile ++ firstTask) := by
  refine ⟨joined [(0, 118)] [(1, 36), (0, 40)] [(0, 40), (1, 36)] ?_, ?_⟩ <;> decide +kernel

/-! ## Two steps that do not commute (B7.5; B7.26; S2 C4) -/

section
variable {Θ : Contracts} {P : Program Θ Empty} {h : Trail Θ} {σ : Config (Ctl Θ Empty)}

/-- A finite history has its own time: the transition of rank `k` is at the point `k`. -/
theorem timed : Timeline (.fin h (.running σ)) (cfgOf h σ) (actOf h) id :=
  ⟨fun k => Nat.lt_succ_self k, fun k σ₁ a e => by
      have e : h[k]? = some (σ₁, a) := e
      exact ⟨by unfold cfgOf; rw [id, e]; rfl, by unfold actOf; rw [id, e]; rfl⟩, fun i a e => by
      obtain ⟨⟨σ₁, a'⟩, h₁, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨i, σ₁, rfl, h₁⟩, fun i e => by
      have e : h[i]? = none := Option.map_eq_none_iff.1 e
      have e' : h[i + 1]? = none := List.getElem?_eq_none (Nat.le_succ_of_le (List.getElem?_eq_none_iff.1 e))
      unfold cfgOf; rw [e, e'], fun σ₁ e i hi => by
      cases e
      cases e' : h[i]? with
      | none => unfold cfgOf; rw [e']; rfl
      | some p => exact absurd (hi i p e') (Nat.lt_irrefl _)⟩

/-- The pre-execution of a finite history of a program that declares no observed content is recorded, with nothing added to it (B1.6; B1.8). -/
theorem recorded (ho : P.founds = []) : Records P (.fin h (.running σ)) (cfgOf h σ) (actOf h) fun _ => none where
  time := ⟨id, timed⟩
  added := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  apart := nofun
  opens := fun _ hx => absurd ho (Program.opening_some.1 hx).1

theorem annals_recorded : annals (cfgOf h σ) (actOf h) (fun _ => none) = historyOf (cfgOf h σ) (actOf h) := funext fun i => by
  show (none : Option (Happening Θ)).or ((going (actOf h) i).bind _) = _
  unfold going historyOf
  cases actOf h i with
  | none => rfl
  | some a => cases a <;> rfl

theorem doer_recorded {i c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (e : historyOf (cfgOf h σ) (actOf h) i = some (.done c d o st st')) : doer (actOf h) (fun _ => none) i = some c := by
  obtain ⟨a, h₁, h₂⟩ := Option.bind_eq_some_iff.1 e
  show (actOf h i).map Act.ctx = _
  rw [h₁]
  cases a with
  | op c' r o' l n => cases r with
    | ext x => exact x.elim
    | core d' => cases h₂; rfl
  | _ => cases h₂

end

/-- What is computed for it: a creation at the entry `i`, which yields the authority `a`, and a write of the created context at the entry `j`, through this authority. -/
def Yields (ys : List (Nat × Happening Θf)) (i j a : Nat) : Prop := i < j ∧ ∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ match x.2, y.2 with
  | .done c (.launch ps _ _) _ st _, .done c' (.write b _ _) _ _ _ => a ∈ ps ∧ b = a ∧ c' = st.S.C.length ∧ c ≠ c'
  | _, _ => False

instance (ys : List (Nat × Happening Θf)) (i j a : Nat) : Decidable (Yields ys i j a) := by
  unfold Yields
  refine @instDecidableAnd _ _ _ (@List.decidableBEx _ _ (fun x => @instDecidableAnd _ _ _ (@List.decidableBEx _ _ (fun y => @instDecidableAnd _ _ _ ?_) _)) _)
  split <;> infer_instance

/-- **A creation gives its right to the new context, whose write does not commute with it** (B7.5; B7.26; S2 C4): before the creation this context has no control, and the write is illegal for it; after, it is done; and the order of the history relates the two steps, by the link of the creation. -/
theorem right_given (m : Mach) : ∃ (h : Trail Θf) (σ : Config (Ctl Θf Empty)) (c c' : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (p : Nat) (ws : List Nat) (o o' : Obs) (st st' st₁ st₁' : Shared), Run (Step Launched.program (Ext.empty _) m) (.running Launched.program.init) h (.running σ) ∧
    annals (cfgOf h σ) (actOf h) (fun _ => none) 19 = some (.done c (.launch ps s vs) o st st') ∧ 3 ∈ ps ∧ annals (cfgOf h σ) (actOf h) (fun _ => none) 29 = some (.done c' (.write 3 p ws) o' st₁ st₁') ∧ c ≠ c' ∧
      ¬ Legal c' (.write 3 p ws : Demand Θf) st ∧ Tie (doer (actOf h) fun _ => none) (annals (cfgOf h σ) (actOf h) fun _ => none) 19 29 := by
  have h : (roam Launched.program .typed (phrases [(0, 23, 0), (1, 9, 0)]) Launched.program.init []).isSome = true := by decide +kernel
  have hg : gather Launched.program 0 (phrases [(0, 23, 0), (1, 9, 0)]) Launched.program.init [] (fun ys => decide (Yields ys 19 29 3)) = true := by decide +kernel
  obtain ⟨⟨l', σ'⟩, h₁⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h₃, -, -⟩ := roam_spec h₁
  have hr := runs_run (runs_any m h₃)
  rw [gather_eq, List.reverse_nil, List.nil_append] at hg
  obtain ⟨c₁, -, -⟩ := chart_lists (P := Launched.program) (ts := tread Launched.program (phrases [(0, 23, 0), (1, 9, 0)]) Launched.program.init) (n := 0) (σ := Launched.program.init)
  obtain ⟨-, ⟨i, x⟩, hx, e, ⟨j, y⟩, hy, e', hm⟩ := of_decide_eq_true hg
  cases e; cases e'
  have hx := (c₁ 19 x).2 (by rw [Nat.zero_add]; exact hx)
  have hy := (c₁ 29 y).2 (by rw [Nat.zero_add]; exact hy)
  cases x with
  | done c d o st st' => cases d with
    | launch ps s vs => cases y with
      | done c' d' o' st₁ st₁' => cases d' with
        | write b p ws =>
          obtain ⟨g₁, rfl, rfl, g₂⟩ := hm
          have hw := doer_recorded hy
          rw [← annals_recorded] at hx hy
          refine ⟨_, _, c, _, ps, s, vs, p, ws, o, o', st, st', st₁, st₁', hr, hx, g₁, hy, g₂, fun hl => ?_, .created (by decide) hx hw⟩
          exact not_live_of_ge (Nat.le_refl _) (SC.live_of_exercisable (show Write3Pre _ _ _ from hl.1).exercisable)
        | _ => exact hm.elim
      | _ => exact hm.elim
    | _ => exact hm.elim
  | _ => exact hm.elim

end Ern.Corpus.ControlFlow.Reordered
