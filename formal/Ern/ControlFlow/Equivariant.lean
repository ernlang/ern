import Ern.ControlFlow.Relabel

/-!
# A control reads no identity (B1.5; B1.1.3; B1.1.7)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5 and B1.1.7: the local steps of a control, its requests and its resumptions commute with a renaming of the authorities, of the places and of the frames that it names. No premise is on a state nor on an execution.

* `tauStep_over`: the local steps;
* `request_over`: the requests of a control in the user code, for a status that the renaming fixes;
* `resumeDone_over`, `opening_over`, `call_over`: the control after an operation; the unit that an O14 has created, and the frame that an O6 has created, are blocks that the renaming translates (`Relabel.Shifts`);
* `Ctl.over_congr`: two renamings that agree on the identities that a control names give the same control.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {X : Type} {φ : Relabel} {env : Env}

/-! ## Values and operands -/

@[simp] theorem Relabel.val_desig? (v : LVal) : (φ.val v).desig? = v.desig?.map φ.desig := by cases v <;> rfl
@[simp] theorem Relabel.val_data? (v : LVal) : (φ.val v).data? = v.data? := by cases v <;> rfl
@[simp] theorem Relabel.val_one? (v : LVal) : (φ.val v).one? = v.one? := by
  cases v with
  | data l => rfl
  | _ => rfl

theorem Relabel.val_designs (v : LVal) : (φ.val v).designs = v.designs.map φ.desig := by cases v <;> rfl

theorem Opd.eval_over (o : Opd) : (o.over φ).eval (φ.env env) = (o.eval env).map φ.val := by
  cases o with
  | lit v => rfl
  | var x => rfl
  | nth x i =>
    simp only [Opd.over, Opd.eval, Relabel.env]
    cases env x with
    | none => rfl
    | some v =>
      cases v with
      | desigs l => simp only [Option.map, Relabel.val, List.getElem?_map]; cases l[i]? <;> rfl
      | _ => rfl

theorem Opd.desig_over (o : Opd) : ((o.over φ).eval (φ.env env)).bind LVal.desig? = ((o.eval env).bind LVal.desig?).map φ.desig := by
  rw [Opd.eval_over]; cases o.eval env <;> simp

theorem Opd.data_over (o : Opd) : ((o.over φ).eval (φ.env env)).bind LVal.data? = (o.eval env).bind LVal.data? := by
  rw [Opd.eval_over]; cases o.eval env <;> simp

theorem Opd.one_over (o : Opd) : ((o.over φ).eval (φ.env env)).bind LVal.one? = (o.eval env).bind LVal.one? := by
  rw [Opd.eval_over]; cases o.eval env <;> simp

theorem testOf_over (t : Opd) : testOf (φ.env env) (t.over φ) = testOf env t := by unfold testOf; rw [Opd.one_over]

theorem evalAll_over : ∀ os : List Opd, evalAll (φ.env env) (os.map (·.over φ)) = (evalAll env os).map (List.map φ.val)
  | [] => rfl
  | o :: os => by
    simp only [List.map_cons, evalAll, Opd.eval_over, evalAll_over os]
    cases o.eval env with
    | none => rfl
    | some v => cases evalAll env os <;> rfl

theorem capture_over : ∀ l : List (Nat × Opd), capture (φ.env env) (l.map fun e => (e.1, e.2.over φ)) = (capture env l).map φ.vals
  | [] => rfl
  | (x, o) :: l => by
    simp only [List.map_cons, capture, Opd.eval_over, capture_over l]
    cases o.eval env with
    | none => rfl
    | some v => cases capture env l <;> rfl

theorem desigsOf_over : ∀ os : List Opd, desigsOf (φ.env env) (os.map (·.over φ)) = (desigsOf env os).map (List.map φ.desig)
  | [] => rfl
  | o :: os => by
    simp only [List.map_cons, desigsOf, Opd.desig_over, desigsOf_over os]
    cases (o.eval env).bind LVal.desig? with
    | none => rfl
    | some t => cases desigsOf env os <;> rfl

theorem placesOf_over : ∀ os : List Opd, placesOf (φ.env env) (os.map (·.over φ)) = (placesOf env os).map (List.map φ.place)
  | [] => rfl
  | o :: os => by
    simp only [List.map_cons, placesOf, Opd.desig_over, placesOf_over os]
    cases (o.eval env).bind LVal.desig? with
    | none => rfl
    | some t => cases placesOf env os <;> rfl

theorem regionsOf_over : ∀ rs : List (List Opd), regionsOf (φ.env env) (rs.map fun r => r.map (·.over φ)) = (regionsOf env rs).map (List.map (List.map φ.place))
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, regionsOf, placesOf_over, regionsOf_over rs]
    cases placesOf env r with
    | none => rfl
    | some t => cases regionsOf env rs <;> rfl

theorem bind_over (x : Option Nat) (res : Option LVal) : bind (φ.env env) x (res.map φ.val) = φ.env (bind env x res) := by
  funext n
  cases x with
  | none => cases res <;> rfl
  | some x =>
    cases res with
    | none => rfl
    | some v => simp only [bind, Option.map, Relabel.env]; split <;> rfl

theorem install_over : ∀ (vs : List (Nat × LVal)) {env : Env}, install (φ.env env) (φ.vals vs) = φ.env (install env vs)
  | [], _ => rfl
  | p :: vs, env => by
    show install (bind (φ.env env) (some p.1) ((some p.2).map φ.val)) (φ.vals vs) = _
    rw [bind_over, install_over vs]; rfl

theorem unbind_over (xs : List Nat) : unbind (φ.env env) xs = φ.env (unbind env xs) := by
  funext n; simp only [unbind, Relabel.env]; split <;> rfl

/-! ## The local steps (B1.1.3; B2.2–8) -/

theorem Plan.atEdge_over (v : Option Way) : ∀ p : Plan Θ X, (p.atEdge v).over φ = (p.over φ).atEdge v
  | .op _ _ p q => by simp only [Plan.atEdge, Plan.over, atEdge_over v p, atEdge_over v q]
  | .seq p q => by simp only [Plan.atEdge, Plan.over, atEdge_over v p, atEdge_over v q]
  | .cond _ p q => by simp only [Plan.atEdge, Plan.over, atEdge_over v p, atEdge_over v q]
  | .edge w p q => by
    simp only [Plan.atEdge, Plan.over]; split
    · exact atEdge_over v p
    · exact atEdge_over v q
  | .loop p => by simp only [Plan.atEdge, Plan.over, atEdge_over v p]
  | .block _ _ p => by simp only [Plan.atEdge, Plan.over, atEdge_over v p]
  | .scope _ p => by simp only [Plan.atEdge, Plan.over, atEdge_over v p]
  | .register _ _ | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => rfl

theorem ScopeDecl.endsAt_over (d : ScopeDecl) (w : Option Way) (p : Pos) : (d.over φ).endsAt w p = (d.endsAt w p).map (·.over φ) := by
  unfold ScopeDecl.endsAt ScopeDecl.over
  simp only [List.filter_map, List.map_map]; rfl

theorem Activation.agenda_over (A : Activation Θ X) (w : Option Way) : (A.over φ).agenda w = (A.agenda w).map (·.over φ) := by
  have acts : ∀ l : List (Action Θ X), (l.map (·.over φ)).flatMap (fun a => (if a.decl.selected (reasonOf w) then [Todo.act a] else []) ++ ((A.decl.over φ).endsAt w (.after a.decl.site)).map Todo.fin) =
      (l.flatMap fun a => (if a.decl.selected (reasonOf w) then [Todo.act a] else []) ++ (A.decl.endsAt w (.after a.decl.site)).map Todo.fin).map (·.over φ) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
      congr 1
      show (if a.decl.selected (reasonOf w) then [Todo.act (a.over φ)] else []) ++ ((A.decl.over φ).endsAt w (.after a.decl.site)).map Todo.fin = _
      rw [ScopeDecl.endsAt_over, List.map_append, List.map_map, List.map_map]
      congr 1
      split <;> rfl
  unfold Activation.agenda ScopeDecl.toClose
  show _ ++ ((A.acts.map (·.over φ)).flatMap _) ++ _ ++ _ = _
  rw [show (A.over φ).decl = A.decl.over φ from rfl, acts]
  have hu : (A.over φ).unit.isSome = A.unit.isSome := by cases h : A.unit <;> simp [Activation.over, h]
  simp only [ScopeDecl.endsAt_over, List.map_append, List.map_map, hu]
  congr 1
  split
  · simp only [List.map_map]; rfl
  · rfl

theorem onLexical_over {f g : Activation Θ X → Activation Θ X} (h : ∀ A, g (A.over φ) = (f A).over φ) : ∀ k : List (Kont Θ X), onLexical g (k.map (·.over φ)) = (onLexical f k).map (List.map (·.over φ))
  | [] => rfl
  | .scope A :: k => by
    show (if A.decl.region then (onLexical g (k.map (·.over φ))).map (Kont.scope (A.over φ) :: ·) else some (.scope (g (A.over φ)) :: k.map (·.over φ))) = (if A.decl.region then (onLexical f k).map (Kont.scope A :: ·) else some (.scope (f A) :: k)).map _
    rw [onLexical_over h k, h]; split
    · cases onLexical f k <;> rfl
    · rfl
  | .seq q :: k => by show (onLexical g (k.map (·.over φ))).map (Kont.seq (q.over φ) :: ·) = ((onLexical f k).map _).map _; rw [onLexical_over h k]; cases onLexical f k <;> rfl
  | .loop q :: k => by show (onLexical g (k.map (·.over φ))).map (Kont.loop (q.over φ) :: ·) = ((onLexical f k).map _).map _; rw [onLexical_over h k]; cases onLexical f k <;> rfl
  | .block ℓ x :: k => by show (onLexical g (k.map (·.over φ))).map (Kont.block ℓ x :: ·) = ((onLexical f k).map _).map _; rw [onLexical_over h k]; cases onLexical f k <;> rfl
  | .closing _ _ _ _ _ :: _ | .frame _ :: _ => rfl

/-- The renaming of the result of a local step. -/
def overStep (φ : Relabel) (t : Env × Option LVal × Cur Θ X × List (Kont Θ X)) : Env × Option LVal × Cur Θ X × List (Kont Θ X) := (φ.env t.1, t.2.1.map φ.val, t.2.2.1.over φ, t.2.2.2.map (·.over φ))

theorem tauCur_over (pay : Option LVal) (cur : Cur Θ X) (k : List (Kont Θ X)) : tauCur (φ.env env) (pay.map φ.val) (cur.over φ) (k.map (·.over φ)) = (tauCur env pay cur k).map (overStep φ) := by
  cases cur with
  | run p =>
    cases p with
    | skip =>
      cases k with
      | nil => rfl
      | cons κ k => cases κ with
        | scope A => simp only [Cur.over, Plan.over, List.map_cons, Kont.over, tauCur, Activation.agenda_over]; rfl
        | _ => rfl
    | cond t p q => simp only [Cur.over, Plan.over, tauCur, testOf_over]; cases testOf env t with
      | none => rfl
      | some b => cases b <;> rfl
    | exit w o => cases o with
      | none => rfl
      | some o => simp only [Cur.over, Plan.over, Option.map_some, tauCur, Opd.eval_over]; cases o.eval env <;> rfl
    | intro x o =>
      simp only [Cur.over, Plan.over, tauCur, Opd.eval_over]
      cases o.eval env with
      | none => rfl
      | some v =>
        simp only [Option.map_some, Option.bind_some]
        rw [onLexical_over (f := (·.introduce x)) (fun A => rfl) k]
        cases onLexical (·.introduce x) k with
        | none => rfl
        | some k' => simp only [Option.map_some, overStep, ← bind_over]; rfl
    | register a p =>
      simp only [Cur.over, Plan.over, tauCur, ActDecl.over, capture_over]
      cases capture env a.prep with
      | none => rfl
      | some vs =>
        simp only [Option.map_some, Option.bind_some]
        rw [onLexical_over (f := (·.enroll ⟨a, vs, p⟩)) (fun A => rfl) k]
        cases onLexical (·.enroll ⟨a, vs, p⟩) k <;> rfl
    | _ => rfl
  | leave w =>
    cases k with
    | nil => rfl
    | cons κ k => cases κ with
      | scope A => simp only [Cur.over, List.map_cons, Kont.over, tauCur, Activation.agenda_over]; rfl
      | block ℓ x =>
        simp only [Cur.over, List.map_cons, Kont.over, tauCur]
        split
        · simp only [Option.map_some, overStep, ← bind_over]; rfl
        · rfl
      | _ => rfl
  | opening A p =>
    simp only [Cur.over, tauCur]
    have : (A.over φ).decl.unit.isNone = A.decl.unit.isNone := by simp [Activation.over, ScopeDecl.over]
    rw [this]; split <;> rfl
  | close w A t =>
    cases t with
    | nil =>
      simp only [Cur.over, List.map_nil, tauCur]
      have h₁ : (A.over φ).unit.isNone = A.unit.isNone := by simp [Activation.over]
      have h₂ : (A.over φ).binds ++ (A.over φ).decl.names = A.binds ++ A.decl.names := rfl
      rw [h₁, h₂]; split
      · simp only [Option.map_some, overStep, unbind_over]; cases w <;> rfl
      · rfl
    | cons x t => cases x with
      | fin e => rfl
      | act a =>
        simp only [Cur.over, List.map_cons, Todo.over, tauCur, Option.map_some, overStep, Action.over, install_over, ← Plan.atEdge_over]; rfl

/-- **The local steps commute with a renaming** (B1.1.3; B1.5): they read no identity. -/
theorem tauStep_over (q : Ctl Θ X) : tauStep (q.over φ) = (tauStep q).map (·.over φ) := by
  unfold tauStep
  have hu : (q.over φ).phase.User ↔ q.phase.User := Iff.rfl
  by_cases h : q.phase.User
  · rw [ite_eq_left h, ite_eq_left (hu.2 h)]
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    have key : ∀ cur' : Cur Θ X, cur' = cur → (tauCur (φ.env env) (pay.map φ.val) (cur.over φ) (k.map (·.over φ))).map (fun t => ({ phase := ph, env := t.1, pay := t.2.1, cur := t.2.2.1, kont := t.2.2.2, next := nx } : Ctl Θ X)) =
        ((tauCur env pay cur k).map fun t => ({ phase := ph, env := t.1, pay := t.2.1, cur := t.2.2.1, kont := t.2.2.2, next := nx } : Ctl Θ X)).map (·.over φ) := by
      intro _ _; rw [tauCur_over]; cases tauCur env pay cur k <;> rfl
    cases cur with
    | run p => cases p with
      | scope d p => rfl
      | _ => exact key _ rfl
    | _ => exact key _ rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hu.1 h')]; rfl

/-! ## The requests (B1.1.7) -/

/-- The request with its identities renamed. -/
def Req.over (φ : Relabel) : Req Θ X → Req Θ X
  | .core d => .core (d.over φ)
  | .ext x vs => .ext x (vs.map φ.val)

theorem EndOp.request_over (e : EndOp) : (e.over φ).request (φ.env env) = (e.request env : Option (Demand Θ)).map (·.over φ) := by
  cases e with
  | release d => simp only [EndOp.over, EndOp.request, Opd.desig_over]; cases (d.eval env).bind LVal.desig? <;> rfl
  | endV d => simp only [EndOp.over, EndOp.request, Opd.desig_over]; cases (d.eval env).bind LVal.desig? <;> rfl

theorem UnitDecl.request_over (u : UnitDecl) : (u.over φ).request (φ.env env) = (u.request env : Option (Demand Θ)).map (·.over φ) := by
  simp only [UnitDecl.over, UnitDecl.request, Opd.desig_over]
  cases (u.prov.eval env).bind LVal.desig? with
  | none => rfl
  | some t => cases (u.owner.eval env).bind LVal.desig? <;> rfl

theorem Head.request_over (h : Head Θ X) : (h.over φ).request (φ.env env) = (h.request env).map (Req.over φ) := by
  cases h with
  | value τ v => rfl
  | pure f args => simp only [Head.over, Head.request, evalAll_over]; cases evalAll env args <;> rfl
  | ext f args => simp only [Head.over, Head.request, evalAll_over]; cases evalAll env args <;> rfl
  | write d e | store d _ e =>
    simp only [Head.over, Head.request, Opd.desig_over, Opd.data_over]
    cases (d.eval env).bind LVal.desig? with
    | none => rfl
    | some t => cases (e.eval env).bind LVal.data? <;> rfl
  | rmw d o f args =>
    simp only [Head.over, Head.request, Opd.desig_over, evalAll_over]
    cases (d.eval env).bind LVal.desig? with
    | none => rfl
    | some t => cases evalAll env args <;> rfl
  | cas d s f q e n =>
    simp only [Head.over, Head.request, Opd.desig_over, Opd.one_over]
    cases (d.eval env).bind LVal.desig? with
    | none => rfl
    | some t => cases (e.eval env).bind LVal.one? with
      | none => rfl
      | some v => cases (n.eval env).bind LVal.one? <;> rfl
  | join t => simp only [Head.over, Head.request, Opd.one_over]; cases (t.eval env).bind LVal.one? <;> rfl
  | split d rs =>
    simp only [Head.over, Head.request, Opd.desig_over, regionsOf_over]
    cases (d.eval env).bind LVal.desig? with
    | none => rfl
    | some t => cases regionsOf env rs <;> rfl
  | transfer s d | depend s d | install s d =>
    simp only [Head.over, Head.request, Opd.desig_over]
    cases (s.eval env).bind LVal.desig? with
    | none => rfl
    | some t => cases (d.eval env).bind LVal.desig? <;> rfl
  | unpin d o =>
    simp only [Head.over, Head.request, Opd.desig_over, Opd.one_over]
    cases (d.eval env).bind LVal.desig? with
    | none => rfl
    | some t => cases (o.eval env).bind LVal.one? <;> rfl
  | fin e => simp only [Head.over, Head.request, EndOp.request_over (Θ := Θ)]; cases (e.request env : Option (Demand Θ)) <;> rfl
  | mutex o =>
    cases o with
    | unlock m g =>
      simp only [Head.over, Head.request, MutexOp.map, MutexOp.bound, Opd.desig_over]
      cases (m.eval env).bind LVal.desig? with
      | none => rfl
      | some t => cases (g.eval env).bind LVal.desig? <;> rfl
    | create m | acquire m _ | recover m => simp only [Head.over, Head.request, MutexOp.map, MutexOp.bound, Opd.desig_over]; cases (m.eval env).bind LVal.desig? <;> rfl
  | readV d | follow d _ | endV d | observe d _ | derive d _ | release d | pin d => simp only [Head.over, Head.request, Opd.desig_over]; cases (d.eval env).bind LVal.desig? <;> rfl

theorem Call.bound_over (c : Call) : (c.over φ).bound (φ.env env) = (c.bound env).map (·.over φ) := by
  simp only [Call.bound, Call.over, capture_over, desigsOf_over]
  cases capture env c.args with
  | none => rfl
  | some vs => cases desigsOf env c.implicit with
    | none => rfl
    | some is => cases c.dest with
      | none => rfl
      | some d => simp only [Option.map_some, Option.bind_some, Opd.desig_over]; cases (d.eval env).bind LVal.desig? <;> rfl

theorem Program.select_over {P : Program Θ X} (f : Callee) : P.select (φ.env env) (f.over φ) = P.select env f := by
  cases f with
  | code f => rfl
  | held d s => simp only [Program.select, Callee.over, Callee.target, Opd.one_over]; rfl

theorem Entering.fits_over {t : Entering} {g : Sig} : (t.over φ).Fits g ↔ t.Fits g := by
  unfold Entering.Fits
  have h₁ : (t.over φ).args.map (·.1) = t.args.map (·.1) := by simp [Entering.over, Relabel.vals, Function.comp_def]
  have h₂ : (∀ v ∈ (t.over φ).args, OptP (g.params[v.1]?) (fun q => if q.mode = .copy then v.2.data?.isSome else v.2.desig?.isSome) False) ↔ ∀ v ∈ t.args, OptP (g.params[v.1]?) (fun q => if q.mode = .copy then v.2.data?.isSome else v.2.desig?.isSome) False := by
    simp only [Entering.over, Relabel.vals, List.forall_mem_map, Relabel.val_data?, Relabel.val_desig?, Option.isSome_map]
  rw [h₁, h₂]; simp [Entering.over]

theorem Entering.boards_over {t : Entering} {g : Sig} : (t.over φ).Boards g ↔ t.Boards g := by
  unfold Entering.Boards
  have h₁ : (t.over φ).args.map (·.1) = t.args.map (·.1) := by simp [Entering.over, Relabel.vals, Function.comp_def]
  have h₂ : (∀ v ∈ (t.over φ).args, v.2.desig?.isSome) ↔ ∀ v ∈ t.args, v.2.desig?.isSome := by
    simp only [Entering.over, Relabel.vals, List.forall_mem_map, Relabel.val_desig?, Option.isSome_map]
  rw [h₁, h₂]; simp [Entering.over]

theorem Program.entering_over {P : Program Θ X} (c : Call) : P.entering (φ.env env) (c.over φ) = (P.entering env c).map fun t => (t.1, t.2.over φ) := by
  unfold Program.entering
  rw [show (c.over φ).fn = c.fn.over φ from rfl, Program.select_over, Call.bound_over]
  cases P.select env c.fn with
  | none => rfl
  | some g => cases c.bound env with
    | none => rfl
    | some t => simp only [Option.bind_some, Option.map_some, Entering.fits_over]; split <;> rfl

theorem Program.launching_over {P : Program Θ X} (c : Call) : P.launching (φ.env env) (c.over φ) = (P.launching env c).map fun t => (t.1, t.2.over φ) := by
  unfold Program.launching
  rw [show (c.over φ).fn = c.fn.over φ from rfl, Program.select_over, Call.bound_over]
  cases P.select env c.fn with
  | none => rfl
  | some g => cases c.bound env with
    | none => rfl
    | some t => simp only [Option.bind_some, Option.map_some, Entering.boards_over]; split <;> rfl

theorem filterMap_vals {α : Type} {f f' : Nat × LVal → Option α} {g : α → α} (h : ∀ v : Nat × LVal, f' (v.1, φ.val v.2) = (f v).map g) : ∀ l : List (Nat × LVal), (φ.vals l).filterMap f' = (l.filterMap f).map g
  | [] => rfl
  | v :: l => by
    show ((v.1, φ.val v.2) :: φ.vals l).filterMap f' = _
    rw [List.filterMap_cons, List.filterMap_cons, h, filterMap_vals h l]; cases f v <;> rfl

theorem Entering.ceded_over (t : Entering) (g : Sig) : (t.over φ).ceded g = (t.ceded g).map φ.auth := by
  unfold Entering.ceded
  rw [List.map_append, List.map_append, show (t.over φ).args = φ.vals t.args from rfl, filterMap_vals (f := g.yields) (g := φ.auth)]
  · congr 1
    · congr 1; simp [Entering.over, Relabel.desig, Function.comp_def]
    · show (t.dest.map φ.desig).toList.map _ = _; cases t.dest <;> rfl
  · intro v
    unfold Sig.yields
    cases g.params[v.1]? with
    | none => rfl
    | some q => simp only [Option.bind_some, Relabel.val_desig?]; split
                · rfl
                · cases v.2.desig? <;> rfl

theorem Entering.lent_over (t : Entering) (g : Sig) : (t.over φ).lent g = (t.lent g).map φ.auth := by
  unfold Entering.lent
  rw [List.map_append, show (t.over φ).args = φ.vals t.args from rfl, filterMap_vals (f := g.lends) (g := φ.auth)]
  · congr 1; simp [Entering.over, Relabel.desig, Function.comp_def]
  · intro v
    unfold Sig.lends
    cases g.params[v.1]? with
    | none => rfl
    | some q => simp only [Option.bind_some, Relabel.val_desig?]; split
                · rfl
                · cases v.2.desig? <;> rfl

theorem Func.departs_over (g : Func Θ X) (t : Entering) : g.departs (t.over φ) = (g.departs t : Demand Θ).over φ := by
  unfold Func.departs
  show _ = Demand.launch _ _ _
  rw [Entering.lent_over]; congr 1
  unfold Func.moves
  rw [show (t.over φ).args = φ.vals t.args from rfl, filterMap_vals (g := fun v => (φ.auth v.1, φ.place v.2.1, v.2.2))]
  intro v
  cases g.sig.params[v.1]? with
  | none => rfl
  | some q => simp only [Option.bind_some, Relabel.val_desig?]; split
              · cases v.2.desig? <;> rfl
              · rfl

theorem Invocation.request_over (I : Invocation) : ((I.over φ).request : Demand Θ) = (I.request : Demand Θ).over φ := by
  unfold Invocation.request
  show (match I.due.map (·.over φ), I.sent with | some t, false => Demand.transfer t.a t.p t.r t.d | _, _ => .exit) = _
  cases I.due with
  | none => rfl
  | some t => cases I.sent <;> rfl

/-- **The requests commute with a renaming that fixes the status of the program** (B1.1.7; B1.5): a request is read on the control only, and a function has no identity of the state in its text. -/
theorem request_over {P : Program Θ X} (hP : (P.epilogue : Demand Θ).over φ = P.epilogue) (q : Ctl Θ X) : request P (q.over φ) = (request P q).map (Req.over φ) := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  have user : ∀ ph', ph' = .entry ∨ ph' = .body → request P (({ phase := ph', env := env, pay := pay, cur := cur, kont := k, next := nx } : Ctl Θ X).over φ) = (request P { phase := ph', env := env, pay := pay, cur := cur, kont := k, next := nx }).map (Req.over φ) := by
    intro ph' hph
    cases cur with
    | run p => cases p with
      | skip =>
        cases k with
        | nil => rcases hph with rfl | rfl
                 · show some (Req.core P.epilogue) = some (Req.core (P.epilogue.over φ)); rw [hP]
                 · rfl
        | cons κ k => cases κ with
          | frame I => rcases hph with rfl | rfl <;> (show some (Req.core (I.over φ).request) = _; rw [Invocation.request_over]; rfl)
          | _ => rcases hph with rfl | rfl <;> rfl
      | op h x a f => rcases hph with rfl | rfl <;> exact Head.request_over h
      | call c =>
        have : (P.entering (φ.env env) (c.over φ)).map (fun t => (Req.core (.enter (t.2.ceded t.1.sig) t.1.frame) : Req Θ X)) = ((P.entering env c).map fun t => (Req.core (.enter (t.2.ceded t.1.sig) t.1.frame) : Req Θ X)).map (Req.over φ) := by
          rw [Program.entering_over]; cases P.entering env c with
          | none => rfl
          | some t => simp only [Option.map_some, Entering.ceded_over]; rfl
        rcases hph with rfl | rfl <;> exact this
      | launch c x =>
        have : (P.launching (φ.env env) (c.over φ)).map (fun t => (Req.core (t.1.departs t.2) : Req Θ X)) = ((P.launching env c).map fun t => (Req.core (t.1.departs t.2) : Req Θ X)).map (Req.over φ) := by
          rw [Program.launching_over]; cases P.launching env c with
          | none => rfl
          | some t => simp only [Option.map_some, Func.departs_over]; rfl
        rcases hph with rfl | rfl <;> exact this
      | _ => rcases hph with rfl | rfl <;> (cases k <;> rfl)
    | leave w => rcases hph with rfl | rfl <;> (cases k <;> rfl)
    | opening A p =>
      have : ((A.over φ).decl.unit.bind (·.request (φ.env env))).map (Req.core : Demand Θ → Req Θ X) = ((A.decl.unit.bind (·.request env)).map (Req.core : Demand Θ → Req Θ X)).map (Req.over φ) := by
        show ((A.decl.unit.map (·.over φ)).bind _).map _ = _
        cases A.decl.unit with
        | none => rfl
        | some u => simp only [Option.map_some, Option.bind_some, UnitDecl.request_over (Θ := Θ)]; cases (u.request env : Option (Demand Θ)) <;> rfl
      rcases hph with rfl | rfl <;> exact this
    | close w A t => cases t with
      | nil =>
        have : ((A.over φ).unit.map fun u => (Req.core (.free u.root u.auth) : Req Θ X)) = (A.unit.map fun u => (Req.core (.free u.root u.auth) : Req Θ X)).map (Req.over φ) := by
          show (A.unit.map (·.over φ)).map _ = _; cases A.unit <;> rfl
        rcases hph with rfl | rfl <;> exact this
      | cons x t => cases x with
        | fin e =>
          have : ((e.over φ).request (φ.env env)).map (Req.core : Demand Θ → Req Θ X) = ((e.request env).map (Req.core : Demand Θ → Req Θ X)).map (Req.over φ) := by
            rw [EndOp.request_over (Θ := Θ)]; cases (e.request env : Option (Demand Θ)) <;> rfl
          rcases hph with rfl | rfl <;> exact this
        | act a => rcases hph with rfl | rfl <;> rfl
  cases ph with
  | prep n => show (match P.prep[n]? with | some (src, region, m) => some (Req.core (.bootDerive src region m)) | none => some (Req.core (.bootEnter P.params P.locals))) = _
              unfold request; simp only; cases P.prep[n]? <;> rfl
  | entry => exact user _ (.inl rfl)
  | body => exact user _ (.inr rfl)
  | delivered => cases cur with
    | run p => cases p with
      | skip => cases k <;> rfl
      | _ => rfl
    | _ => rfl
  | returned => cases cur <;> rfl
  | completed => cases cur <;> rfl

/-! ## The blocks of new identities (S1 §49; S2 C4) -/

/-- The renaming translates the `n` authorities from `a` and the `m` places from `p` (S1 §49): what one operation creates is one block. -/
structure Relabel.Shifts (φ : Relabel) (a a' n p p' m : Nat) : Prop where
  auth : ∀ i < n, φ.auth (a + i) = a' + i
  place : ∀ j < m, φ.place (p + j) = p' + j

section
variable {a a' p p' n m : Nat} {O : Own}

theorem LVal.over_rebase (h : φ.Shifts a a' n p p' m) {v : LVal} (hv : v.Inside (upTo n m)) : φ.val (v.rebase a p) = v.rebase a' p' := by
  cases v with
  | data => rfl
  | desig x y => simp only [LVal.rebase, Relabel.val, h.auth x hv.1, h.place y hv.2]
  | desigs l =>
    simp only [LVal.rebase, Relabel.val, List.map_map]
    congr 1
    exact List.map_congr_left fun t ht => by simp only [Function.comp, Relabel.desig, h.auth _ (hv t ht).1, h.place _ (hv t ht).2]

theorem Opd.over_rebase (h : φ.Shifts a a' n p p' m) {o : Opd} (ho : o.Inside (upTo n m) O) : (o.rebase a p).over φ = o.rebase a' p' := by
  cases o with
  | lit v => exact congrArg Opd.lit (LVal.over_rebase h ho)
  | _ => rfl

theorem EndOp.over_rebase (h : φ.Shifts a a' n p p' m) {e : EndOp} (ho : e.Inside (upTo n m) O) : (e.rebase a p).over φ = e.rebase a' p' := by
  cases e with
  | release d => exact congrArg EndOp.release (Opd.over_rebase h ho)
  | endV d => exact congrArg EndOp.endV (Opd.over_rebase h ho)

theorem ScopeDecl.over_rebase (h : φ.Shifts a a' n p p' m) (hO : ∀ u, ¬ O.unit u) {d : ScopeDecl} (hd : d.Inside (upTo n m) O) : (d.rebase a p).over φ = d.rebase a' p' := by
  obtain ⟨id, rg, u, ns, es⟩ := d
  have h₁ : (es.map fun e => (e.1, e.2.rebase a p)).map (fun e => (e.1, e.2.over φ)) = es.map fun e => (e.1, e.2.rebase a' p') := by
    rw [List.map_map]; exact List.map_congr_left fun e he => by simp only [Function.comp, EndOp.over_rebase h (hd.ends e he)]
  have h₂ : (u.map fun u => { u with prov := u.prov.rebase a p, owner := u.owner.rebase a p }).map (·.over φ) = u.map fun u => { u with prov := u.prov.rebase a' p', owner := u.owner.rebase a' p' } := by
    cases u with
    | none => rfl
    | some u =>
      obtain ⟨hp, ho⟩ := (hd.unit u rfl).resolve_left (hO u)
      simp only [Option.map_some, UnitDecl.over, Opd.over_rebase h hp, Opd.over_rebase h ho]
  simp only [ScopeDecl.rebase, ScopeDecl.over, h₁, h₂]

theorem opds_over_rebase (h : φ.Shifts a a' n p p' m) {l : List Opd} (hl : ∀ o ∈ l, o.Inside (upTo n m) O) : (l.map (·.rebase a p)).map (·.over φ) = l.map (·.rebase a' p') := by
  rw [List.map_map]; exact List.map_congr_left fun o ho => Opd.over_rebase h (hl o ho)

theorem Head.over_rebase (h : φ.Shifts a a' n p p' m) {hd : Head Θ X} (ho : ∀ o ∈ hd.opds, o.Inside (upTo n m) O) (hv : ∀ v ∈ hd.lits, v.Inside (upTo n m)) : (hd.rebase a p).over φ = hd.rebase a' p' := by
  have one : ∀ {o : Opd}, o ∈ hd.opds → (o.rebase a p).over φ = o.rebase a' p' := fun hm => Opd.over_rebase h (ho _ hm)
  cases hd with
  | value τ v => exact congrArg (Head.value τ) (LVal.over_rebase h (hv v (.head _)))
  | pure f args => exact congrArg (Head.pure f) (opds_over_rebase h ho)
  | ext f args => exact congrArg (Head.ext f) (opds_over_rebase h ho)
  | rmw d o f args => simp only [Head.rebase, Head.over]; rw [one (.head _), opds_over_rebase h fun o ho' => ho o (.tail _ ho')]
  | split d rs =>
    have : (rs.map fun r => r.map (·.rebase a p)).map (fun r => r.map (·.over φ)) = rs.map fun r => r.map (·.rebase a' p') := by
      rw [List.map_map]; exact List.map_congr_left fun r hr => opds_over_rebase h fun o ho' => ho o (.tail _ (List.mem_flatten.2 ⟨r, hr, ho'⟩))
    simp only [Head.rebase, Head.over]; rw [one (.head _), this]
  | fin e => cases e with
    | release d => exact congrArg (Head.fin ∘ EndOp.release) (one (.head _))
    | endV d => exact congrArg (Head.fin ∘ EndOp.endV) (one (.head _))
  | mutex o => cases o with
    | unlock m g => simp only [Head.rebase, Head.over, MutexOp.map]; rw [one (.head _), one (.tail _ (.head _))]
    | create m => exact congrArg (Head.mutex ∘ MutexOp.create) (one (.head _))
    | acquire m s => exact congrArg (fun x => Head.mutex (MutexOp.acquire x s)) (one (.head _))
    | recover m => exact congrArg (Head.mutex ∘ MutexOp.recover) (one (.head _))
  | cas d s f q e n => simp only [Head.rebase, Head.over]; rw [one (.head _), one (.tail _ (.head _)), one (.tail _ (.tail _ (.head _)))]
  | write d e | transfer d e | depend d e | install d e | unpin d e => simp only [Head.rebase, Head.over]; rw [one (.head _), one (.tail _ (.head _))]
  | store d o e => simp only [Head.rebase, Head.over]; rw [one (.head _), one (.tail _ (.head _))]
  | readV d | follow d _ | endV d | observe d _ | join d | derive d _ | release d | pin d => simp only [Head.rebase, Head.over]; rw [one (.head _)]

theorem Call.over_rebase (h : φ.Shifts a a' n p p' m) {c : Call} (ho : ∀ o ∈ c.opds, o.Inside (upTo n m) O) : (c.rebase a p).over φ = c.rebase a' p' := by
  obtain ⟨s, f, as, is, d⟩ := c
  have h₁ : (as.map fun e => (e.1, e.2.rebase a p)).map (fun e => (e.1, e.2.over φ)) = as.map fun e => (e.1, e.2.rebase a' p') := by
    rw [List.map_map]; exact List.map_congr_left fun e he => by simp only [Function.comp, Opd.over_rebase h (ho e.2 (by simp only [Call.opds, List.mem_append, List.mem_map]; first | exact .inl (.inl ⟨e, he, rfl⟩) | exact .inl (.inr ⟨e, he, rfl⟩) | exact .inr (.inl ⟨e, he, rfl⟩) | exact .inl ⟨e, he, rfl⟩ | exact .inl (.inl (.inr ⟨e, he, rfl⟩)))) ]
  have h₂ : (is.map (·.rebase a p)).map (·.over φ) = is.map (·.rebase a' p') := opds_over_rebase h fun o ho' => ho o (by simp only [Call.opds, List.mem_append]; first | exact .inl (.inr ho') | exact .inr (.inl ho') | exact .inr (.inr (.inl ho')))
  have h₃ : (d.map (·.rebase a p)).map (·.over φ) = d.map (·.rebase a' p') := by
    cases d with
    | none => rfl
    | some d => exact congrArg some (Opd.over_rebase h (ho d (by simp [Call.opds])))
  have h₄ : (f.rebase a p).over φ = f.rebase a' p' := by
    cases f with
    | code f => rfl
    | held d s => exact congrArg (Callee.held · s) (Opd.over_rebase h (ho d (by simp [Call.opds, Callee.opd?])))
  simp only [Call.rebase, Call.over, h₁, h₂, h₃, h₄]

/-- **The code of a body in a translated block** (B4.5.1): it is that of the block where it is translated, since the body names nothing else. -/
theorem Plan.over_rebase (h : φ.Shifts a a' n p p' m) : ∀ {O : Own} (_ : ∀ o, ¬ O.op o) (_ : ∀ u, ¬ O.unit u) {q : Plan Θ X}, q.Inside (upTo n m) O → (q.rebase a p).over φ = q.rebase a' p'
  | _, _, _, .skip, _ | _, _, _, .trap, _ => rfl
  | O, hO, hU, .op hd x q r, hq => by
    have : (hd.rebase a p).over φ = hd.rebase a' p' := by
      rcases hq.1 with hi | ⟨hm, ho⟩
      · exact Head.over_rebase h hi.opds hi.lits
      · exact Head.over_rebase h (fun o ho' => (ho o ho').resolve_right (hO o)) (by cases hd <;> first | exact hm.elim | exact nofun)
    simp only [Plan.rebase, Plan.over, this, over_rebase h hO hU hq.2.2.1, over_rebase h hO hU hq.2.2.2]
  | O, hO, hU, .seq q r, hq => by simp only [Plan.rebase, Plan.over, over_rebase h hO hU hq.1, over_rebase h hO hU hq.2]
  | O, hO, hU, .cond t q r, hq => by
    have : (t.rebase a p).over φ = t.rebase a' p' := by
      cases t with
      | lit v => exact congrArg Opd.lit (LVal.over_rebase h hq.1)
      | _ => rfl
    simp only [Plan.rebase, Plan.over, this, over_rebase h hO hU hq.2.1, over_rebase h hO hU hq.2.2]
  | O, hO, hU, .edge w q r, hq => by simp only [Plan.rebase, Plan.over, over_rebase h hO hU hq.1, over_rebase h hO hU hq.2]
  | O, hO, hU, .loop q, hq => by simp only [Plan.rebase, Plan.over, over_rebase (q := q) h hO hU hq]
  | O, hO, hU, .block ℓ x q, hq => by simp only [Plan.rebase, Plan.over, over_rebase h hO hU hq.2]
  | O, hO, hU, .exit w o, hq => by
    cases o with
    | none => rfl
    | some o => exact congrArg (Plan.exit w ∘ some) (Opd.over_rebase h (hq o rfl))
  | O, hO, hU, .scope d q, hq => by simp only [Plan.rebase, Plan.over, ScopeDecl.over_rebase h hU hq.1, over_rebase h hO hU hq.2]
  | O, hO, hU, .intro x o, hq => congrArg (Plan.intro x) (Opd.over_rebase h hq.2)
  | O, hO, hU, .register d q, hq => by
    have h₁ : (d.rebase a p).over φ = d.rebase a' p' := by
      simp only [ActDecl.rebase, ActDecl.over, ScopeDecl.over_rebase h hU hq.2.1, List.map_map]
      congr 1
      exact List.map_congr_left fun e he => by simp only [Function.comp, Opd.over_rebase h (hq.1 e he).2]
    simp only [Plan.rebase, Plan.over, h₁, over_rebase (O := O.strict) h (fun _ => id) hU hq.2.2]
  | O, hO, hU, .call c, hq => congrArg Plan.call (Call.over_rebase h hq)
  | O, hO, hU, .launch c x, hq => congrArg (Plan.launch · x) (Call.over_rebase h hq.2)

/-! ## The code and the bindings of a callee (B4.5.1) -/

section
variable {g : Func Θ X} {t : Entering}

theorem Func.designate_over (hg : g.Formed) (h : φ.Shifts a a' g.parts.length p p' g.frame.length) {k : Nat} (hk : k < g.parts.length) : φ.val (g.designate a p k) = g.designate a' p' k := by
  simp only [Func.designate, Relabel.val, h.auth k hk, h.place _ (Func.place_lt hg hk)]

theorem Func.installs_over (hg : g.Formed) (h : φ.Shifts a a' g.parts.length p p' g.frame.length) (v : Nat × LVal) : (g.installs a p v).over φ = g.installs a' p' (v.1, φ.val v.2) := by
  have hlen := g.parts_length
  have hd : ∀ {m}, (g.sig.params[v.1]?).map Param.mode = some m → m.byValue → φ.val (g.designate a p (g.home v.1)) = g.designate a' p' (g.home v.1) := by
    intro m hm hb
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hm
    exact Func.designate_over hg h (by have := Func.home_lt (g := g) hq hb; omega)
  unfold Func.installs
  cases hm : (g.sig.params[v.1]?).map Param.mode with
  | none => rfl
  | some m => cases m with
    | move => simp only [Plan.over, Head.over, Opd.over, hd hm rfl]
    | copy => simp only [Plan.over, Head.over, Opd.over, hd hm rfl]
    | _ => rfl

/-- **The code of a callee in a translated frame** (B4.5.1–3). -/
theorem Func.code_over (hg : g.Formed) (hl : g.Local) (h : φ.Shifts a a' g.parts.length p p' g.frame.length) : (g.code a p t).over φ = g.code a' p' (t.over φ) := by
  have hlen := g.parts_length
  have h0 := Func.designate_over hg h (k := 0) (by omega)
  have h0 : φ.val (.desig a p) = .desig a' p' := h0
  have hargs : ∀ l : List (Nat × LVal), (l.foldr (fun v q => Plan.seq (g.installs a p v) q) .skip).over φ = (φ.vals l).foldr (fun v q => Plan.seq (g.installs a' p' v) q) .skip := by
    intro l
    induction l with
    | nil => rfl
    | cons v l ih => show Plan.seq _ _ = Plan.seq _ _; rw [Func.installs_over hg h, ih]; rfl
  have hb : (g.body.rebase a p).over φ = g.body.rebase a' p' := Plan.over_rebase h (O := .none) (fun _ => id) (fun _ => id) hl
  unfold Func.code Func.prologue
  simp only [Plan.over, Head.over, Opd.over, h0, hargs, hb]; rfl

/-- The bindings of a callee in a translated frame. -/
theorem Func.env_over (hg : g.Formed) (h : φ.Shifts a a' g.parts.length p p' g.frame.length) : φ.env (g.env a p t) = g.env a' p' (t.over φ) := by
  have hlen := g.parts_length
  have hv : ∀ i, (g.value a p t i).map φ.val = g.value a' p' (t.over φ) i := by
    intro i
    unfold Func.value
    cases hq : g.sig.params[i]? with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      split
      · rename_i hb
        simp only [Option.map_some]; rw [Func.designate_over hg h (by have := Func.home_lt (g := g) hq hb; omega)]
      · show _ = ((φ.vals t.args).find? _).map _
        unfold Relabel.vals
        rw [List.find?_map]
        cases hf : t.args.find? (fun x => decide (x.1 = i)) <;> simp only [Function.comp_def, hf] <;> rfl
  have hn : φ.vals (g.names a p t) = g.names a' p' (t.over φ) := by
    unfold Func.names
    show List.map _ _ = _
    rw [List.map_append, List.map_append, List.map_append]
    congr 1
    · rw [List.map_filterMap]
      congr 1; funext n; rw [← hv]; cases g.value a p t n.2 <;> rfl
    · congr 1
      · show _ = List.map _ (g.schema.implicit.zip (t.implicit.map φ.desig))
        rw [List.zip_map_right, List.map_map, List.map_map]; rfl
      · congr 1
        · cases hr : g.sig.result with
          | none => rfl
          | some s =>
            have hk : g.stage < g.parts.length := by rw [hr] at hlen; simp only [Option.toList_some, List.length_singleton] at hlen; unfold Func.stage; omega
            simp only [Option.toList_some, List.map_cons, List.map_nil, Func.designate_over hg h hk]
        · rw [List.map_map]
          refine List.map_congr_left fun m hm => ?_
          have := List.mem_zipIdx hm
          simp only [Function.comp, Func.designate_over hg h (show g.localAt m.2 < g.parts.length by unfold Func.localAt Func.stage; omega)]
  unfold Func.env
  rw [← hn, show (fun _ => none : Env) = φ.env (fun _ => none) from rfl, install_over]; rfl

theorem Func.delivery_over (hg : g.Formed) (h : φ.Shifts a a' g.parts.length p p' g.frame.length) : (g.delivery a p t).map (·.over φ) = g.delivery a' p' (t.over φ) := by
  have hlen := g.parts_length
  unfold Func.delivery
  cases hr : g.sig.result with
  | none => rfl
  | some s =>
    have hk : g.stage < g.parts.length := by rw [hr] at hlen; simp only [Option.toList_some, List.length_singleton] at hlen; unfold Func.stage; omega
    simp only [Option.bind_some]
    show _ = (t.dest.map φ.desig).map _
    cases t.dest with
    | none => rfl
    | some d => simp only [Option.map_some, Delivery.over, h.auth _ hk, h.place _ (Func.place_lt hg hk)]; rfl

/-- **The control that a launch installs, in a translated frame** (B7.3; B7.5). -/
theorem Func.launched_over (hg : g.Formed) (hl : g.Local) (h : φ.Shifts a a' g.parts.length p p' g.frame.length) : (g.launched a p t).over φ = g.launched a' p' (t.over φ) := by
  unfold Func.launched Ctl.over
  simp only [Func.env_over hg h, Func.served, Option.map_none, List.map_nil, Cur.over]
  rw [Func.code_over hg hl h]; rfl

/-- **The control of a callee, in a translated frame** (B4.4.2; B4.5.1): that of the caller, renamed, is suspended below it. -/
theorem Ctl.call_over (hg : g.Formed) (hl : g.Local) (h : φ.Shifts a a' g.parts.length p p' g.frame.length) {q : Ctl Θ X} {c : Call} {f f' : Nat} (hf : φ.frame f = f') : (q.call c (g, t) f a p).over φ = (q.over φ).call (c.over φ) (g, t.over φ) f' a' p' := by
  unfold Ctl.call Ctl.over
  simp only [Func.env_over hg h, Option.map_none, List.map_cons, Cur.over, Func.code_over hg hl h, Kont.over, Invocation.over, hf, Func.delivery_over hg h, Entering.ceded_over]; rfl

end

/-! ## The resumptions (B1.2; B4.6.1; B5.9.1) -/

theorem Ctl.back_over (q : Ctl Θ X) (I : Invocation) (k : List (Kont Θ X)) : (q.over φ).back (I.over φ) (k.map (·.over φ)) = (q.back I k).over φ := by
  unfold Ctl.back
  have : (I.over φ).due.isSome = I.due.isSome := by simp [Invocation.over]
  rw [this, show (I.over φ).sent = I.sent from rfl]
  split <;> rfl

/-- **The control after an operation commutes with a renaming** (B1.2; B1.5), once the entry has started, for an operation that creates neither a unit nor a frame. -/
theorem resumeDone_over {P : Program Θ X} {q : Ctl Θ X} (hp : ∀ n, q.phase ≠ .prep n) (hc : ∀ c, q.cur ≠ .run (.call c)) (ho : ∀ A p, q.cur ≠ .opening A p) (e : Edge) (res : Option LVal) : resumeDone P (q.over φ) e (res.map φ.val) = (resumeDone P q e res).over φ := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  have any : ∀ ph', ph' = .entry ∨ ph' = .body ∨ ph' = .returned ∨ ph' = .completed → cur ≠ .run .skip → resumeDone P (({ phase := ph', env := env, pay := pay, cur := cur, kont := k, next := nx } : Ctl Θ X).over φ) e (res.map φ.val) = (resumeDone P { phase := ph', env := env, pay := pay, cur := cur, kont := k, next := nx } e res).over φ := by
    intro ph' hph hs
    cases cur with
    | run p => cases p with
      | skip => exact absurd rfl hs
      | op h x a f =>
        rcases hph with rfl | rfl | rfl | rfl <;> (simp only [Ctl.over, Cur.over, Plan.over, resumeDone, bind_over]; try (cases e <;> rfl))
      | launch c x => rcases hph with rfl | rfl | rfl | rfl <;> (simp only [Ctl.over, Cur.over, Plan.over, resumeDone, bind_over])
      | call c => exact absurd rfl (hc c)
      | _ => rcases hph with rfl | rfl | rfl | rfl <;> rfl
    | leave w => rcases hph with rfl | rfl | rfl | rfl <;> rfl
    | opening A p => exact absurd rfl (ho A p)
    | close w A t => cases t with
      | nil => rcases hph with rfl | rfl | rfl | rfl <;> rfl
      | cons x t => cases x <;> rcases hph with rfl | rfl | rfl | rfl <;> rfl
  have skip : ∀ ph', ph' = .body ∨ ph' = .returned ∨ ph' = .completed → cur = .run .skip → resumeDone P (({ phase := ph', env := env, pay := pay, cur := cur, kont := k, next := nx } : Ctl Θ X).over φ) e (res.map φ.val) = (resumeDone P { phase := ph', env := env, pay := pay, cur := cur, kont := k, next := nx } e res).over φ := by
    rintro ph' hph rfl
    cases k with
    | nil => rcases hph with rfl | rfl | rfl <;> rfl
    | cons κ k => cases κ with
      | frame I => rcases hph with rfl | rfl | rfl <;> exact Ctl.back_over _ I k
      | _ => rcases hph with rfl | rfl | rfl <;> rfl
  have dec : cur = .run .skip ∨ cur ≠ .run .skip := by
    cases cur with
    | run p => cases p <;> first | exact .inl rfl | exact .inr nofun
    | _ => exact .inr nofun
  cases ph with
  | prep n => exact absurd rfl (hp n)
  | delivered => rfl
  | entry =>
    rcases dec with rfl | h
    · cases k with
      | nil => rfl
      | cons κ k => cases κ with
        | frame I => exact Ctl.back_over _ I k
        | _ => rfl
    · exact any _ (.inl rfl) h
  | body => rcases dec with h | h
            · exact skip _ (.inl rfl) h
            · exact any _ (.inr (.inl rfl)) h
  | returned => rcases dec with h | h
                · exact skip _ (.inr (.inl rfl)) h
                · exact any _ (.inr (.inr (.inl rfl))) h
  | completed => rcases dec with h | h
                 · exact skip _ (.inr (.inr rfl)) h
                 · exact any _ (.inr (.inr (.inr rfl))) h

/-- **The control after the O6 of a call**, when the new frame is a translated block (B4.4.2; B4.5.1). -/
theorem called_over {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) {c : Call} (hcur : q.cur = .run (.call c)) {t : Func Θ X × Entering} (ht : P.entering q.env c = some t) (hg : t.1.Formed) (hl : t.1.Local) (h : φ.Shifts a a' t.1.parts.length p p' t.1.frame.length) {f f' : Nat} (hf : φ.frame f = f') (e : Edge) :
    resumeDone P (q.over φ) e (some (.data [f', a', p'])) = (resumeDone P q e (some (.data [f, a, p]))).over φ := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  simp only at hcur ht; subst hcur
  have he : P.entering (φ.env env) (c.over φ) = some (t.1, t.2.over φ) := by rw [Program.entering_over, ht]; rfl
  cases ph with
  | entry =>
    simp only [Ctl.over, Cur.over, Plan.over, resumeDone, he, ht]
    exact (Ctl.call_over hg hl h (t := t.2) (q := { phase := .entry, env := env, pay := pay, cur := .run (.call c), kont := k, next := nx }) (c := c) hf).symm
  | body =>
    simp only [Ctl.over, Cur.over, Plan.over, resumeDone, he, ht]
    exact (Ctl.call_over hg hl h (t := t.2) (q := { phase := .body, env := env, pay := pay, cur := .run (.call c), kont := k, next := nx }) (c := c) hf).symm
  | _ => exact hu.elim

/-- **The control after the O14 of a unit**, when the unit is a translated block (B2.1.4; B2.2.1). -/
theorem opened_over {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) {A : Activation Θ X} {pl : Plan Θ X} (hcur : q.cur = .opening A pl) {u : UnitDecl} (hA : A.decl.unit = some u) (hs : ∀ x ∈ u.parts, x.2 < u.shape.length) (ha : φ.auth a = a') (hq : ∀ j < u.shape.length, φ.place (p + j) = p' + j) (h0 : φ.place p = p') (e : Edge) :
    resumeDone P (q.over φ) e (some (.desig a' p')) = (resumeDone P q e (some (.desig a p))).over φ := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  simp only at hcur; subst hcur
  have hd : ∀ v : Nat × Nat, (u.over φ).designate (φ.env env) a' p' = φ.env (u.designate env a p) := fun _ => by
    unfold UnitDecl.designate
    rw [← install_over]
    congr 1
    show _ = List.map _ _
    rw [List.map_map]
    exact List.map_congr_left fun x hx => by simp only [Function.comp, Relabel.val, ha, hq _ (hs x hx)]
  have hc : (A.over φ).created (φ.env env) (some (.desig a' p')) = (A.created env (some (.desig a p))).map fun t => (φ.env t.1, t.2.over φ) := by
    unfold Activation.created
    show ((A.decl.unit.map (·.over φ)).bind _) = _
    rw [hA]
    simp only [Option.map_some, Option.bind_some, UnitDecl.over, Opd.desig_over, LVal.desig?]
    cases (u.owner.eval env).bind LVal.desig? with
    | none => rfl
    | some o => simp only [Option.map_some, Option.bind_some, UnitRef.over, ha, h0, Relabel.desig]; rw [← hd (0, 0)]; rfl
  cases ph with
  | entry | body =>
    simp only [Ctl.over, Cur.over, resumeDone, hc]
    cases A.created env (some (.desig a p)) with
    | none => rfl
    | some t => rfl
  | _ => exact hu.elim

end

end

end Ern.ControlFlow
