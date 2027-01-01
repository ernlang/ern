import Ern.Corpus.ControlFlowEndings
import Ern.Corpus.ControlFlowRecovery

/-!
# Control flow corpus: fallible calls (test module)

The constructions that the accepted programs with errors share, for any contracts of the witnesses: a channel on a pair, a return by one constructor, an exchange that can fail with a shared cell, and `try` on a call (B5.1.1–3, B5.2.1–2, B5.3.1), with their formation.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Points

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

abbrev leaf : UnitShape := [(none, 0)]
abbrev pair : UnitShape := [(none, 0), (some 0, 0), (some 0, 0)]
abbrev datum (n : Nat) : Opd := .lit (.data [n])
/-- One operation. -/
abbrev once (h : Head (capΘ at4 sat ends) Empty) (x : Option Nat := none) : Plan (capΘ at4 sat ends) Empty := .op h x .skip .skip
/-- The channel: the discriminant is the first part of the pair, with the codes 7 and 2, and both payloads are the second one. -/
abbrev twoWay : Channel := { disc := 1, success := 7, failure := 2, successParts := [2], failureParts := [2] }

/-- The decoding of its codes: 0 for 7, and 1 for 2. -/
abbrev decoding : (capΘ at4 sat ends).PureOp := .below 5

/-- The place of the result, in the frame whose identities are given from its start; the returns have the target 90, and the place the name 11. -/
def slotAt (a p : Nat) : ResultSlot (capΘ at4 sat ends) := ⟨90, 11, some decoding, a, p⟩

/-- The return of a constructor of the alternative `x` with the payload `v`, by the edge `e`. -/
def builds (T : ResultSlot (capΘ at4 sat ends)) (x : Alternative) (v : Nat) (e : Nat) : Returning (capΘ at4 sat ends) Empty :=
  { payload := [(.write (T.out 2) (datum v), none), (.write (T.out 1) (datum (twoWay.code x)), none)], select := .known x e }

/-- One exchange with the shared cell `io`, a weak comparison: it stores `v`, or fails, whatever the cell contains (B1.4.6–8). -/
def exchange (io : Nat) (v : Opd) (failed : Plan (capΘ at4 sat ends) Empty) : Plan (capΘ at4 sat ends) Empty := .op (.cas (.var io) .seqCst .seqCst false (datum 0) v) none failed .skip

/-- The value of a fallible call, in its own storage; its names are `n` and the following ones. -/
def fallibleCall (id n : Nat) (s : Option Taken → Site (capΘ at4 sat ends) Empty) (g : Sig) : Scrutinee (capΘ at4 sat ends) Empty where
  id := id
  storage := ⟨.lit (.desig 0 0), .lit (.desig 1 1), pair, [(n, 0), (n + 1, 1), (n + 2, 2)]⟩
  eval := (s (some ⟨.var n, n + 3⟩)).plan g
  shape := pair
  channel := twoWay
  domain := ⟨1, 0⟩
  decode := decoding
  disc := n + 1
  tag := n + 4
  test := n + 5

/-- What a function with this channel gives to a propagation. -/
def enclosed (T : ResultSlot (capΘ at4 sat ends)) (inAction : Bool := false) : Enclosing (capΘ at4 sat ends) where
  result := T
  shape := pair
  channel := some twoWay
  domain := ⟨1, 0⟩
  inAction := inAction

/-- `try` on a call, with the extraction `ex` of its value. -/
def tries (T : ResultSlot (capΘ at4 sat ends)) (u : Scrutinee (capΘ at4 sat ends) Empty) (ex : List (Head (capΘ at4 sat ends) Empty × Option Nat)) (e : Nat) : Plan (capΘ at4 sat ends) Empty := ((⟨u, ex, e⟩ : Trying (capΘ at4 sat ends) Empty).elaborate (enclosed T)).getD .trap

/-- `match move` on a call, whose arms are the plans `failure` and `success`. -/
def matching (T : ResultSlot (capΘ at4 sat ends)) (u : Scrutinee (capΘ at4 sat ends) Empty) (failure success : Plan (capΘ at4 sat ends) Empty) : Plan (capΘ at4 sat ends) Empty := ((⟨u, .other success, .other failure⟩ : Matching (capΘ at4 sat ends) Empty).elaborate (enclosed T)).getD .trap

/-! ## Their formation -/

theorem twoWay_formed : twoWay.Formed pair := by decide

theorem data_out {T : ResultSlot (capΘ at4 sat ends)} {vs : List Nat} : ∀ k < pair.length, (Opd.lit (.data vs)) ≠ T.out k := fun _ _ => nofun
theorem var_out {T : ResultSlot (capΘ at4 sat ends)} {x : Nat} : ∀ k < pair.length, (Opd.var x) ≠ T.out k := fun _ _ => nofun

/-- A constructor of the channel is a formed return (B5.2.2): it establishes both leaves of the pair, once each. -/
theorem builds_formed (T : ResultSlot (capΘ at4 sat ends)) (x : Alternative) (v e : Nat) : (builds T x v e).Formed T twoWay pair := by
  have hcov : ((builds T x v e).asks T).flatMap (fun a => Returning.covers T pair a.1) = [2, 1] := by
    show Returning.covers T pair (.write (T.out 2) _) ++ (Returning.covers T pair (.write (T.out 1) _) ++ []) = _
    rw [Returning.covers_write (by decide), Returning.covers_write (by decide)]; decide
  refine Returning.formed_plain (fun _ h => (nomatch h)) rfl (fun a ha => ?_) (fun _ h => (nomatch h)) (by rw [hcov]; decide) (by rw [hcov]; decide) ?_
  · simp only [builds, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨data_out, nofun, nofun⟩
  · refine ⟨.tail _ (.head _), fun k hk l hl => ?_⟩
    have hk : k = 2 := by cases x <;> simpa [Channel.parts] using hk
    subst hk
    refine List.mem_flatMap.2 ⟨_, .head _, ?_⟩
    rw [Returning.covers_write (by decide)]; exact hl

/-- The return of the alternative `x` whose payload is moved from the place named `y`, by the edge `e`. -/
def moves (T : ResultSlot (capΘ at4 sat ends)) (x : Alternative) (y e : Nat) : Returning (capΘ at4 sat ends) Empty := { payload := [(.transfer (.var y) (T.out 2), none), (.write (T.out 1) (datum (twoWay.code x)), none)], select := .known x e }

theorem moves_formed (T : ResultSlot (capΘ at4 sat ends)) (x : Alternative) (y e : Nat) : (moves T x y e).Formed T twoWay pair := by
  have hcov : ((moves T x y e).asks T).flatMap (fun a => Returning.covers T pair a.1) = [2, 1] := by
    show Returning.covers T pair (.transfer _ (T.out 2)) ++ (Returning.covers T pair (.write (T.out 1) _) ++ []) = _
    rw [Returning.covers_transfer (by decide), Returning.covers_write (by decide)]; decide
  refine Returning.formed_plain (fun _ h => (nomatch h)) rfl (fun a ha => ?_) (fun _ h => (nomatch h)) (by rw [hcov]; decide) (by rw [hcov]; decide) ?_
  · simp only [moves, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨var_out, nofun, nofun⟩
    · exact ⟨data_out, nofun, nofun⟩
  · refine ⟨.tail _ (.head _), fun k hk l hl => ?_⟩
    have hk : k = 2 := by cases x <;> simpa [Channel.parts] using hk
    subst hk
    refine List.mem_flatMap.2 ⟨_, .head _, ?_⟩
    rw [Returning.covers_transfer (by decide)]; exact hl

/-- The return of a propagation: the O4 of the payload from the storage whose names start at `n`, then the code of the error. -/
abbrev carried (T : ResultSlot (capΘ at4 sat ends)) (n e : Nat) : Returning (capΘ at4 sat ends) Empty := moves T .failure (n + 2) e

/-- It is the one that the translation of `try` gives (B5.2.1–2; B5.3.1): the domains are the same, so the injection is the identity. -/
theorem tries_eq (T : ResultSlot (capΘ at4 sat ends)) (id n : Nat) (s : Option Taken → Site (capΘ at4 sat ends) Empty) (g : Sig) (ex : List (Head (capΘ at4 sat ends) Empty × Option Nat)) (e : Nat) :
    tries T (fallibleCall id n s g) ex e = (fallibleCall id n s g).plan ((carried T n e).plan T twoWay) (Site.line ex .skip) := by
  have hp : (fallibleCall id n s g).partName 2 = some (n + 2) := rfl
  unfold tries Trying.elaborate; rfl

section
variable {T : ResultSlot (capΘ at4 sat ends)} {A : Option Way → Prop}

/-- The plan designates no element of the place of the result, and no transfer leaves it. -/
def aside (T : ResultSlot (capΘ at4 sat ends)) : Plan (capΘ at4 sat ends) Empty → Bool
  | .skip | .trap | .intro _ _ | .call _ | .register _ _ => true
  | .op h _ p q => h.opds.all (fun o => (List.range pair.length).all fun k => decide (o ≠ T.out k)) && aside T p && aside T q
  | .seq p q | .cond _ p q => aside T p && aside T q
  | .edge _ _ q => aside T q
  | .scope _ p => aside T p
  | _ => false

theorem aside_rends : ∀ {p : Plan (capΘ at4 sat ends) Empty} {A : Option Way → Prop}, aside T p = true → A none → Rends T twoWay pair A p
  | .skip, _, _, h => .skip h
  | .trap, _, _, _ => .trap
  | .intro _ _, _, _, h => .intro h
  | .call _, _, _, h => .call h
  | .register _ _, _, _, h => .register h
  | .op hd _ p q, _, hp, h => by
    simp only [aside, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
    exact .op (fun o ho k hk => hp.1.1 o ho k (List.mem_range.2 hk)) (fun y => y.elim) h (aside_rends hp.1.2 h) (aside_rends hp.2 h)
  | .seq p q, _, hp, h => by simp only [aside, Bool.and_eq_true] at hp; exact .seq (aside_rends hp.1 trivial) (aside_rends hp.2 h)
  | .cond _ p q, _, hp, h => by simp only [aside, Bool.and_eq_true] at hp; exact .cond (aside_rends hp.1 h) (aside_rends hp.2 h)
  | .edge _ _ q, _, hp, h => .edge (aside_rends (p := q) hp h)
  | .scope _ p, _, hp, h => .scope (aside_rends (p := p) hp h)

theorem builds_rends (x : Alternative) (v e : Nat) : Rends T twoWay pair A ((builds T x v e).plan T twoWay) := .ret (builds_formed T x v e) fun _ h => (nomatch h)

theorem moves_rends (x : Alternative) (y e : Nat) : Rends T twoWay pair A ((moves T x y e).plan T twoWay) := .ret (moves_formed T x y e) fun _ h => (nomatch h)

theorem exchange_rends {io : Nat} {v : Opd} {p : Plan (capΘ at4 sat ends) Empty} (hv : ∀ k < pair.length, v ≠ T.out k) (hp : Rends T twoWay pair A p) (hA : A none) : Rends T twoWay pair A (exchange io v p) :=
  .op (fun o ho => by simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl | rfl <;> first | exact var_out | exact data_out | exact hv) (fun y => y.elim) hA hp (.skip hA)

/-- `try` on a call whose operands are evaluated apart from the place of the result, with an extraction that does not designate this place. -/
theorem tries_rends {id n e : Nat} {s : Option Taken → Site (capΘ at4 sat ends) Empty} {g : Sig} {ex : List (Head (capΘ at4 sat ends) Empty × Option Nat)} (hs : Rends T twoWay pair (outcome True A) ((s (some ⟨.var n, n + 3⟩)).plan g))
    (hex : aside T (Site.line ex .skip) = true) (hA : A none) : Rends T twoWay pair A (tries T (fallibleCall id n s g) ex e) := by
  rw [tries_eq]
  exact scrutinee_rends hs (.ret (moves_formed T .failure (n + 2) e) fun _ h => (nomatch h)) (aside_rends hex hA)

theorem line_sited {S : Nat → Option Sig} {p : Plan (capΘ at4 sat ends) Empty} (hp : Sited S p) : ∀ {ex : List (Head (capΘ at4 sat ends) Empty × Option Nat)}, Sited S (Site.line ex p)
  | [] => hp
  | _ :: ex => .seq (.op .skip .skip) (line_sited hp (ex := ex))

theorem builds_sited {S : Nat → Option Sig} {x : Alternative} {v e : Nat} : Sited S ((builds T x v e).plan T twoWay) := .scope (.seq .skip (line_sited (p := .exit _ _) .exit))

theorem moves_sited {S : Nat → Option Sig} {x : Alternative} {y e : Nat} : Sited S ((moves T x y e).plan T twoWay) := .scope (.seq .skip (line_sited (p := .exit _ _) .exit))

/-- The operands of the site have no evaluation of their own. -/
def silent (s : Site (capΘ at4 sat ends) Empty) : Bool := s.evals.all fun w => match w.eval with
  | .skip => true
  | _ => false

theorem silent_sited {S : Nat → Option Sig} {s : Site (capΘ at4 sat ends) Empty} (h : silent s = true) : ∀ w ∈ s.evals, Sited S w.eval := fun w hw => by
  have := List.all_eq_true.1 h w hw
  revert this
  cases w.eval <;> intro h <;> first | exact .skip | cases h

instance (g : Func (capΘ at4 sat ends) Empty) : Decidable g.Local := inferInstanceAs (Decidable (g.body.Inside (upTo g.parts.length g.frame.length) .none))

/-- The start of a program without static place (B1.6). -/
theorem init_of {P : Program (capΘ at4 sat ends) Empty} (hs : P.statics = []) (hv : ∀ l, P.initV l = none) (ho : ∀ l, P.initObs l = none := by exact fun _ => rfl) : InitContract P where
  disjoint := wΘ_dd _
  statics := by rw [hs]; decide
  sources l := ⟨fun h => absurd (hv l) h, fun h => by
    have hl : l < P.initShared.S.P.length := h.2.1.lt
    unfold Program.initShared at hl; rw [hs] at hl
    exact absurd hl (Nat.not_lt.2 (Nat.zero_le l))⟩
  valid l _ h := by rw [hv l] at h; cases h
  observed := And.left (plain_start ho fun l hl => by rw [hs] at hl; exact absurd hl (Nat.not_lt_zero l))
  typed := And.right (plain_start ho fun l hl => by rw [hs] at hl; exact absurd hl (Nat.not_lt_zero l))
  holders a q h := absurd h (init_no_holder _ a q)

/-- A program resolves the functions of its table (B4.2). -/
theorem resolves {P : Program (capΘ at4 sat ends) Empty} {F : Func (capΘ at4 sat ends) Empty} (h : (P.funs.filter fun g => decide (g.name = F.name)) = [F]) (hF : F.Formed) : P.resolve F.name = some F := by
  unfold Program.resolve; rw [h]; exact ite_eq_left hF

/-- `try` on a call from a formed site. -/
theorem tries_sited {S : Nat → Option Sig} {id n e : Nat} {s : Option Taken → Site (capΘ at4 sat ends) Empty} {g : Sig} {ex : List (Head (capΘ at4 sat ends) Empty × Option Nat)} (hs : Sited S ((s (some ⟨.var n, n + 3⟩)).plan g)) :
    Sited S (tries T (fallibleCall id n s g) ex e) := by
  rw [tries_eq]
  exact .scope (.seq hs (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.cond (.scope (.seq .skip (line_sited (p := .exit _ _) .exit))) (line_sited .skip)))))

/-- `match` on a call from a formed site. -/
theorem matches_sited {S : Nat → Option Sig} {id n : Nat} {s : Option Taken → Site (capΘ at4 sat ends) Empty} {g : Sig} {p q : Plan (capΘ at4 sat ends) Empty} (hs : Sited S ((s (some ⟨.var n, n + 3⟩)).plan g)) (hp : Sited S p) (hq : Sited S q) :
    Sited S (matching T (fallibleCall id n s g) p q) := .scope (.seq hs (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.cond hp hq))))

end

/-! ## The declared routes -/

/-- The operands with a name in `ns` are exercised through the root of the first slot of the frame, which owns the storages of the fallible calls; the others are held by the frame. -/
def through (ns : List Nat) (a p : Nat) (o : Opd) : List Opd := match o with
  | .var x => if x ∈ ns then [.lit (.desig (a + 1) (p + 1))] else []
  | _ => []

/-- The names of the storage of a fallible call. -/
def partsAt (n : Nat) : List Nat := [n, n + 1, n + 2]

/-- The routes of the functions whose fallible calls have the names `ns`. -/
def slotted (ns : Nat → List Nat) (entry : List Nat := []) : Declared (capΘ at4 sat ends) where
  routes f a p := routed (through (ns f) a p)
  frees _ a p _ := [[.lit (.desig (a + 1) (p + 1))]]
  entry := (routed (through entry 0 0), fun _ => [[.lit (.desig 1 1)]])

theorem slotted_uniform {ns : Nat → List Nat} {entry : List Nat} : (slotted ns entry : Declared (capΘ at4 sat ends)).Uniform := ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

end

end Ern.Corpus.ControlFlow.Points
