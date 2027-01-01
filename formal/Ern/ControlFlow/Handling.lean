import Ern.ControlFlow.Reasons

/-!
# The consuming match and `try` (B5.2, B5.3.1–3)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B5.2.1–2, B5.3.1–2, B5.6.3. The types, the domains and the declarations are resolved data (Specs 4 and 12).

* `Domain`, `Variant`, `inject`: the injection of an error domain into another one: the identity, or the only variant that the target declares for this ordered pair of domains and that accepts the whole payload type. Nothing else is
  searched: neither a shape, nor a chain of declarations;
* `UnitShape.fits`: the shape condition of the O4 of a payload (S1 §63.2), apart from the resolution, and from the legality in an actual state, which the judgment owes;
* `Scrutinee`: the value that a `match move` consumes: its evaluation, its place `T` in its own region, its channel and its decoding; `Scrutinee.plan`: one evaluation, one O9 of the discriminant of `T`, one decoding, one branch;
* `Matching.elaborate`, `Trying.elaborate`: the two entries of the translation, with their resolution failures; `try_match`: they are the same function;
* `Handled`: what an occurrence of this construct can issue and in which order, stated without the elaboration; `handled_path`, `handled_order`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The injection of an error (B5.2.1–2) -/

/-- A resolved error domain: its identity, and the resolved type of its payload. Two domains can have payloads of one shape and be distinct. -/
structure Domain where
  name : Nat
  payload : Nat
deriving DecidableEq, Repr

/-- A variant that a target domain declares for the injection of a source domain (B5.2.1): the ordered pair of domains, the type of the payload that it accepts, the parts of the result where this payload goes, in the order of its parts,
and the leaves that its own discriminants occupy there, with their codes. -/
structure Variant where
  target : Nat
  source : Nat
  accepts : Nat
  into : List Nat
  marks : List (Nat × Nat) := []
deriving DecidableEq, Repr

/-- Where the payload of a propagated error goes in the result, and what the injection writes besides (B5.2.2). -/
structure Injection where
  into : List Nat
  marks : List (Nat × Nat) := []
deriving DecidableEq, Repr

/-- **The resolution of the injection from `source` to `target`** (B5.2.1), among the declarations `vs`: the identity for one domain, whose payload is that of the result, `parts`; for distinct domains, the only variant declared for this ordered
pair, if it accepts the type of the payload. A missing or an ambiguous declaration, or a payload of another type, gives none: the use is ill-formed. -/
def inject (vs : List Variant) (parts : List Nat) (source target : Domain) : Option Injection :=
  if source = target then some ⟨parts, []⟩ else match vs.filter fun v => decide (v.target = target.name ∧ v.source = source.name) with
    | [v] => if v.accepts = source.payload then some ⟨v.into, v.marks⟩ else none
    | _ => none

/-- The part `i` of the shape `s` and the part `j` of the shape `s'` have the same ordered subtrees (S1 §63.2), within `n` steps. -/
def UnitShape.fitsF (s s' : UnitShape) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, i, j => decide ((s.kids i).length = (s'.kids j).length) && ((s.kids i).zip (s'.kids j)).all fun p => fitsF s s' n p.1 p.2

/-- The shape condition of an O4 from the part `i` of a value of the shape `s` to the part `j` of one of the shape `s'` (S1 §63.2). -/
def UnitShape.fits (s : UnitShape) (i : Nat) (s' : UnitShape) (j : Nat) : Bool := decide (i < s.length ∧ j < s'.length) && s.fitsF s' (s.length + 1) i j

/-! ## The scrutinee (B5.3.1) -/

/-- The value that a match consumes (B5.3.1): the number of its region; its storage `T`, with the names of the designations of its parts; its evaluation, once, whose result goes to `T`; its shape, its channel, the domain of its errors and the
pure operation that decodes its discriminant (B1.4.6); the name of the designation of its discriminant; and the names of the content that is read and of its decoding. -/
structure Scrutinee (Θ : Contracts) (X : Type) where
  id : Nat
  storage : UnitDecl
  eval : Plan Θ X
  shape : UnitShape
  channel : Channel
  domain : Domain
  decode : Θ.PureOp
  disc : Nat
  tag : Nat
  test : Nat

namespace Scrutinee
variable (u : Scrutinee Θ X)

/-- The discrimination, then one branch (B5.3.1): one O9 of the discriminant of `T`, its decoding, and the branch of the decoded alternative. -/
def branch (failure success : Plan Θ X) : Plan Θ X :=
  .seq (.op (.readV (.var u.disc)) (some u.tag) .skip .skip) (.seq (.op (.pure u.decode [.var u.tag]) (some u.test) .skip .skip) (.cond (.var u.test) failure success))

/-- The region of `T` (B5.3.2): its unit ends on every edge that reaches its closing, after the uses and the dispositions of the branches. No other end is designated: what the container keeps has its own ends. -/
def region : ScopeDecl := { id := u.id, region := true, unit := some u.storage }

/-- The elaboration of a match on this value: one evaluation, then the discrimination of what it has delivered. -/
def plan (failure success : Plan Θ X) : Plan Θ X := .scope u.region (.seq u.eval (u.branch failure success))

/-- Its formation (B1.4.6; B5.1.1; B5.3.1): the storage has the shape of the value; the channel is formed, and the operation decodes it; the names of its parts, of the content and of the decoding are distinct, and its evaluation does not bind the last two;
and no transfer of the evaluation is one of the propagation. -/
structure Formed : Prop where
  storage : u.storage.shape = u.shape
  part : (u.disc, u.channel.disc) ∈ u.storage.parts
  channel : u.channel.Formed u.shape
  decodes : u.channel.Decodes u.decode
  names : (u.storage.parts.map (·.1) ++ [u.tag, u.test]).Nodup

end Scrutinee

/-! ## The two entries (B5.3.1) -/

/-- What the enclosing invocation gives to a propagation (B5.2.1; B5.3.1): the place of its result, its shape and its channel, the domain of its errors, the variants that this domain declares, the contents of the leaves of the result that no error establishes, by injection, and
whether the expression is in the body of a deferred action, from which no return goes out (B5.6.3). -/
structure Enclosing (Θ : Contracts) where
  result : ResultSlot Θ
  shape : UnitShape
  channel : Option Channel
  domain : Domain
  variants : List Variant := []
  residual : List (Nat × List Nat) := []
  inAction : Bool := false

/-- What an arm of the match does with its payload (B5.3.1): it establishes the selected parts in the continuation, each by the head of its extraction mode; it returns the error, injected, by the edge `edge`; or it is another plan. -/
inductive Arm (Θ : Contracts) (X : Type) where
  | yields (extraction : List (Head Θ X × Option Nat))
  | returns (edge : Nat)
  | other (p : Plan Θ X)

/-- `match move e { ::Ok(v) => success, ::Err(x) => failure }` (B5.3.1). -/
structure Matching (Θ : Contracts) (X : Type) where
  scrutinee : Scrutinee Θ X
  success : Arm Θ X
  failure : Arm Θ X

/-- `try e` (B5.3.1), with the extraction of its value and the edge of its propagation. -/
structure Trying (Θ : Contracts) (X : Type) where
  scrutinee : Scrutinee Θ X
  extraction : List (Head Θ X × Option Nat)
  edge : Nat

/-- The name of the designation of a part of `T`. -/
def Scrutinee.partName (u : Scrutinee Θ X) (k : Nat) : Option Nat := (u.storage.parts.find? fun p => decide (p.2 = k)).map (·.1)

/-- The O4 of the parts of the error, from `T` to the parts of `P` that the injection gives (B5.2.2), each between subtrees of one shape. None if a part has no name, or if two parts do not correspond. -/
def Scrutinee.transport (u : Scrutinee Θ X) (T : ResultSlot Θ) (s : UnitShape) : List Nat → List Nat → Option (List (Head Θ X × Option Nat))
  | [], [] => some []
  | i :: is, j :: js => (u.partName i).bind fun x => if u.shape.fits i s j then (u.transport T s is js).map ((.transfer (.var x) (T.out j), none) :: ·) else none
  | _, _ => none

/-- **The return of the injected error** (B5.2.2; B5.3.2): the payload goes from `T` to `P`; the discriminants of the injection and that of the error are written; the leaves that remain are filled; and the return selects `Error`, by construction. It is
a return of the enclosing function, whose result is entirely prepared before any end that this propagation designates. -/
def Scrutinee.propagation (u : Scrutinee Θ X) (E : Enclosing Θ) (j : Injection) (edge : Nat) : Option (Returning Θ X) := E.channel.bind fun h =>
  (u.transport E.result E.shape u.channel.failureParts j.into).map fun ts =>
    { payload := ts ++ (j.marks.map fun e => (.write (E.result.out e.1) (.lit (.data [e.2])), none)) ++ [(.write (E.result.out h.disc) (.lit (.data [h.failure])), none)]
      fill := E.residual, select := .known .failure edge }

/-- The plan of a propagation: an error of formation if it would leave a deferred action (B5.6.3), if the enclosing invocation has no channel, or if the injection has no resolution (B5.2.1). -/
def Scrutinee.propagate (u : Scrutinee Θ X) (E : Enclosing Θ) (edge : Nat) : Option (Plan Θ X) :=
  if E.inAction then none else E.channel.bind fun h => (inject E.variants h.failureParts u.domain E.domain).bind fun j => (u.propagation E j edge).map fun r => r.plan E.result h

/-- An arm, resolved in the enclosing invocation. -/
def Arm.elaborate (u : Scrutinee Θ X) (E : Enclosing Θ) : Arm Θ X → Option (Plan Θ X)
  | .yields xs => some (Site.line xs .skip)
  | .returns edge => u.propagate E edge
  | .other p => some p

/-- The translation of a match: both arms are resolved. -/
def Matching.elaborate (E : Enclosing Θ) (μ : Matching Θ X) : Option (Plan Θ X) :=
  (μ.failure.elaborate μ.scrutinee E).bind fun p => (μ.success.elaborate μ.scrutinee E).map fun q => μ.scrutinee.plan p q

/-- The translation of `try e`. -/
def Trying.elaborate (E : Enclosing Θ) (τ : Trying Θ X) : Option (Plan Θ X) :=
  if E.inAction then none else E.channel.bind fun h => (inject E.variants h.failureParts τ.scrutinee.domain E.domain).bind fun j => (τ.scrutinee.propagation E j τ.edge).map fun r =>
    τ.scrutinee.plan (r.plan E.result h) (Site.line τ.extraction .skip)

/-- The match that defines `try e` (B5.3.1): the value goes on, and the error is returned, injected. -/
def Trying.reference (τ : Trying Θ X) : Matching Θ X := ⟨τ.scrutinee, .yields τ.extraction, .returns τ.edge⟩

/-- **`try e` is the consuming match of B5.3.1**: the same plan, with the same regions, destinations, extractions and edges, and the same failures of resolution. -/
theorem try_match (E : Enclosing Θ) (τ : Trying Θ X) : τ.elaborate E = τ.reference.elaborate E := by
  unfold Trying.elaborate Matching.elaborate Trying.reference Arm.elaborate Scrutinee.propagate
  simp only [Option.map_some]
  split
  · rfl
  · cases E.channel with
    | none => rfl
    | some h =>
      simp only [Option.bind_some]
      cases inject E.variants h.failureParts τ.scrutinee.domain E.domain with
      | none => rfl
      | some j => simp only [Option.bind_some]; cases τ.scrutinee.propagation E j τ.edge <;> rfl

/-- A propagation that would leave a deferred action is an error of formation (B5.6.3), whatever its types. -/
theorem try_in_action {E : Enclosing Θ} (h : E.inAction = true) (τ : Trying Θ X) : τ.elaborate E = none := by
  unfold Trying.elaborate; rw [h]; rfl

/-! ## The resolution (B5.2.1) -/

theorem inject_same {vs : List Variant} {parts : List Nat} {d : Domain} : inject vs parts d d = some ⟨parts, []⟩ := by simp [inject]

/-- **An injection between distinct domains is declared by the target for this ordered pair, once, and accepts the payload** (B5.2.1). -/
theorem inject_some {vs : List Variant} {parts : List Nat} {d e : Domain} (hne : d ≠ e) {j : Injection} (h : inject vs parts d e = some j) :
    ∃ v, (vs.filter fun v => decide (v.target = e.name ∧ v.source = d.name)) = [v] ∧ v.accepts = d.payload ∧ j = ⟨v.into, v.marks⟩ := by
  unfold inject at h
  rw [ite_eq_right hne] at h
  split at h
  · rename_i v hv
    split at h
    · cases h; exact ⟨v, hv, by assumption, rfl⟩
    · cases h
  · cases h

/-- Without a declaration for the pair, there is none (B5.2.1): two declarations through a third domain do not compose. -/
theorem inject_undeclared {vs : List Variant} {parts : List Nat} {d e : Domain} (hne : d ≠ e) (h : ∀ v ∈ vs, ¬ (v.target = e.name ∧ v.source = d.name)) : inject vs parts d e = none := by
  unfold inject
  rw [ite_eq_right hne, List.filter_eq_nil_iff.2 (by simpa using h)]

/-! ## The order of an occurrence (B5.3.1–2) -/

/-- `Handled z u failure success is e`: an occurrence of the construct in the scope `z` can issue the requests `is`, after which it is left by `e`, or cut (B5.3.1–2). The storage of `T` is created, then the value is evaluated once. If the evaluation does
not deliver, nothing discriminates it. If it does, one O9 of its discriminant comes next, then its decoding, then the requests of one branch only. The storage ends after all this. -/
inductive Handled (u : Scrutinee Θ X) (failure success : Plan Θ X) : List (Item Θ X) → Leave → Prop where
  | idle : Handled u failure success [] .cut
  | undelivered {is ends : List (Item Θ X)} {R : List (Action Θ X)} {e e' : Leave} : Path (some u.id) u.eval is R e → e ≠ .normal → (ends = [] ∧ e' = .cut ∨ ends = [.free u.id] ∧ e' = e ∧ e ≠ .cut) →
      Handled u failure success (.create u.id :: is ++ ends) e'
  | discriminating {is js : List (Item Θ X)} {R : List (Action Θ X)} : Path (some u.id) u.eval is R .normal → js <+: [.head (some u.id) (.readV (.var u.disc)), .head (some u.id) (.pure u.decode [.var u.tag])] →
      Handled u failure success (.create u.id :: is ++ js) .cut
  | branched {is js ends : List (Item Θ X)} {p : Plan Θ X} {R R' : List (Action Θ X)} {e e' : Leave} : Path (some u.id) u.eval is R .normal → p = failure ∨ p = success → Path (some u.id) p js R' e →
      (ends = [] ∧ e' = .cut ∨ ends = [.free u.id] ∧ e' = e ∧ e ≠ .cut) →
      Handled u failure success (.create u.id :: is ++ ([.head (some u.id) (.readV (.var u.disc)), .head (some u.id) (.pure u.decode [.var u.tag])] ++ js) ++ ends) e'

/-- The paths of the elaboration are those of this order. -/
theorem handled_path {u : Scrutinee Θ X} {failure success : Plan Θ X} {z : Option Nat} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (h : Path z (u.plan failure success) is R e) :
    Handled u failure success is e := by
  -- the closing of the region
  have closes : ∀ {R : List (Action Θ X)} {w : Option Way} {is' : List (Item Θ X)} {b : Bool}, Closes u.id w (u.region.toClose u.region.unit.isSome (u.region.owned R) w) u.region.unit.isSome is' b →
      is' = [] ∧ b = false ∨ is' = [.free u.id] ∧ b = true := by
    intro R w is' b hc
    have ht : u.region.toClose u.region.unit.isSome (u.region.owned R) w = [] := by
      unfold ScopeDecl.toClose ScopeDecl.endsAt Scrutinee.region ScopeDecl.owned; simp
    rw [ht] at hc
    cases hc with
    | cut => exact .inl ⟨rfl, rfl⟩
    | free => exact .inr ⟨rfl, rfl⟩
  -- the body, left by `e`, with what follows it
  have body : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)} {e e' : Leave} {ends : List (Item Θ X)}, Path (some u.id) (.seq u.eval (u.branch failure success)) is R e →
      (ends = [] ∧ e' = .cut ∨ ends = [.free u.id] ∧ e' = e ∧ e ≠ .cut) → Handled u failure success (.create u.id :: is ++ ends) e' := by
    intro is R e e' ends hp hends
    have cutEnds : e = .cut → ends = [] ∧ e' = .cut := fun he => hends.elim id fun h => absurd he h.2.2
    have two : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)}, Path (some u.id) u.eval is R .normal → ∀ {js : List (Item Θ X)},
        js <+: [.head (some u.id) (.readV (.var u.disc)), .head (some u.id) (.pure u.decode [.var u.tag])] → ends = [] ∧ e' = .cut → Handled u failure success (.create u.id :: (is ++ js) ++ ends) e' := by
      rintro is R h₁ js h₂ ⟨rfl, rfl⟩
      rw [List.append_nil, ← List.cons_append]; exact .discriminating h₁ h₂
    cases hp with
    | cut =>
      obtain ⟨rfl, rfl⟩ := cutEnds rfl
      exact .undelivered (.cut (some u.id) u.eval) nofun (.inl ⟨rfl, rfl⟩)
    | seqLeft hn hp => exact .undelivered hp hn hends
    | @seqRight _ _ _ i₁ i₂ _ _ _ hp hq =>
      cases hq with
      | cut => exact two hp List.nil_prefix (cutEnds rfl)
      | seqLeft hn hq =>
        rcases (op_path (x := some u.tag) nofun hq).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
        · exact two hp List.nil_prefix (cutEnds rfl)
        · exact two hp (by simp) (cutEnds rfl)
        · exact absurd rfl hn
      | seqRight hq hr =>
        rcases (op_path (x := some u.tag) nofun hq).2 with ⟨-, h⟩ | ⟨rfl, -⟩
        · cases h
        · cases hr with
          | cut => exact two hp (by simp) (cutEnds rfl)
          | seqLeft hn hr =>
            rcases (op_path (x := some u.test) nofun hr).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
            · exact two hp (by simp) (cutEnds rfl)
            · exact two hp (by simp) (cutEnds rfl)
            · exact absurd rfl hn
          | seqRight hr hs =>
            rcases (op_path (x := some u.test) nofun hr).2 with ⟨-, h⟩ | ⟨rfl, -⟩
            · cases h
            · have pick : ∀ {js : List (Item Θ X)} {R : List (Action Θ X)} {p : Plan Θ X}, p = failure ∨ p = success → Path (some u.id) p js R e →
                  Handled u failure success (.create u.id :: (i₁ ++ ([.head (some u.id) (.readV (.var u.disc))] ++ ([.head (some u.id) (.pure u.decode [.var u.tag])] ++ js))) ++ ends) e' := fun h₁ h₂ => by
                have := Handled.branched hp h₁ h₂ hends
                simpa using this
              cases hs with
              | cut => simpa using two hp (js := [.head (some u.id) (.readV (.var u.disc)), .head (some u.id) (.pure u.decode [.var u.tag])]) (List.prefix_refl _) (cutEnds rfl)
              | condTrue hs => exact pick (.inl rfl) hs
              | condFalse hs => exact pick (.inr rfl) hs
  cases h with
  | cut => exact .idle
  | scopeCut hp =>
    have := body hp (.inl ⟨rfl, rfl⟩)
    rw [List.append_nil] at this; exact this
  | @scope _ _ _ is is' R w b hp hc =>
    rcases closes hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact body hp (.inl ⟨rfl, rfl⟩)
    · exact body hp (.inr ⟨rfl, rfl, by cases w <;> nofun⟩)

/-- **The order of each occurrence of a match or of a `try`** (B5.3.1–2; B1.5), on every prefix of every execution, whatever the other contexts, at any depth, from any point where an activation starts to evaluate it: the requests that the activation performs,
with the one at its head, are those of `Handled`, followed by those of what comes after it. The requests of the calls of its evaluation are those of their own activations: their effects are done, and are in the history. -/
theorem handled_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c n : Nat} {u : Scrutinee Θ X} {failure success : Plan Θ X} {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)}
    {st : RunState (Ctl Θ X)} {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h st) (hσ : ControlLive σ) (hq : σ.Q c = some q) (hu : q.phase.User) (hc : q.cur = .run (u.plan failure success)) (hn : q.depth = n)
    (hw : StaysIn n c h) : ∃ i₁ i₂ e, itemsAt n c h ++ pendingAt n c st = i₁ ++ i₂ ∧ Handled u failure success i₁ e ∧ (e = .cut → i₂ = []) := by
  have ha := AllowsAt.pending (n := n) P c st fun h0 σ' q' he hq' => run_user hE h0 hr hσ hq hu hw σ' q' he hq'
  have hp := (PathIn.user hu hn).1 (run_in hE hr hσ hq (.inl hu) hw ha.2)
  rw [hc] at hp
  obtain ⟨i₁, i₂, R, e, h₁, h₂, h₃⟩ := hp
  exact ⟨i₁, i₂, e, h₂, handled_path h₁, fun he => by subst he; exact KPath.cut_iff.1 h₃⟩

/-! ## The constructs in the body of a function with a channel (B5.1.2–3) -/

section
variable {T : ResultSlot Θ} {h : Channel} {s : UnitShape} {A : Option Way → Prop}

/-- Operations in sequence, that designate nothing of the place of the result. -/
theorem line_rends {p : Plan Θ X} (hp : Rends T h s A p) : ∀ {l : List (Head Θ X × Option Nat)}, (∀ e ∈ l, (∀ o ∈ e.1.opds, ∀ k < s.length, o ≠ T.out k) ∧ ∀ y os, e.1 ≠ .ext y os) → Rends T h s A (Site.line l p)
  | [], _ => hp
  | e :: _, hl => .seq (.op (hl e (.head _)).1 (hl e (.head _)).2 trivial (.skip trivial) (.skip trivial)) (line_rends hp fun e' he => hl e' (.tail _ he))

/-- A site of a body whose operands designate nothing of the place of the result (B4.6.1), and whose evaluations return by the constructs only, sealed or not. -/
theorem site_rends {g : Sig} {u : Site Θ Empty} (ho : ∀ o ∈ u.args.map (·.opd) ++ (u.implicit.map (·.opd) ++ u.dest.toList.map (·.opd)), ∀ k < s.length, o ≠ T.out k)
    (he : ∀ w ∈ u.evals, Rends T h s (outcome True A) w.eval) (hA : A none) : Rends T h s A (u.plan g) := by
  rw [Site.plan_stages]
  have key : ∀ ts : List (SiteStage Θ Empty), (∀ t ∈ ts, t ∈ u.stages g) → Rends T h s A (staging ts (.call (u.call g))) := by
    intro ts
    induction ts with
    | nil => exact fun _ => .call hA
    | cons t l ih =>
      intro hl
      refine .seq ?_ (ih fun t ht => hl t (.tail _ ht))
      have ht := hl t (.head _)
      cases t with
      | eval w =>
        refine he w ?_
        rcases List.mem_append.1 ht with h | h
        · rcases List.mem_append.1 h with h | h
          · obtain ⟨w', hw', h⟩ := List.mem_flatMap.1 h
            rcases List.mem_cons.1 h with h | h
            · cases h; exact List.mem_append_left _ hw'
            · obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
          · obtain ⟨_, hw', h⟩ := List.mem_map.1 h; cases h; exact List.mem_append_right _ hw'
        · rcases List.mem_cons.1 h with h | h
          · cases h
          · obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
      | boundary => exact .skip trivial
      | ask hd x =>
        rcases ask_form ht with ⟨o, md, y, rfl, -, -, hop⟩ | ⟨w, -, rfl, -, -⟩
        · refine .op (fun o' ho' k hk => ?_) nofun trivial (.skip trivial) (.skip trivial)
          rw [List.mem_singleton.1 ho']
          refine ho o ?_ k hk
          rcases hop with ⟨w, hw, rfl⟩ | ⟨t', h₁, rfl⟩ | ⟨t', h₁, rfl⟩
          · exact List.mem_append_left _ (List.mem_map_of_mem hw)
          · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h₁))
          · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (by simpa using h₁)))
        · refine .op (fun o' ho' k hk => ?_) nofun trivial (.skip trivial) (.skip trivial)
          rw [List.mem_singleton.1 ho']; nofun
  exact key _ fun _ h => h

/-- A match on a scrutinee of a body, with both its branches. -/
theorem scrutinee_rends {u : Scrutinee Θ X} {failure success : Plan Θ X} (he : Rends T h s (outcome True A) u.eval) (hf : Rends T h s A failure) (hs : Rends T h s A success) :
    Rends T h s A (u.plan failure success) := by
  have var : ∀ (x : Nat) (o : Opd), o ∈ [Opd.var x] → ∀ k < s.length, o ≠ T.out k := fun x o ho k _ => by rw [List.mem_singleton.1 ho]; nofun
  exact .scope (.seq he (.seq (.op (var _) nofun trivial (.skip trivial) (.skip trivial)) (.seq (.op (var _) nofun trivial (.skip trivial) (.skip trivial)) (.cond hf hs))))

end

end Ern.ControlFlow
