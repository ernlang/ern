import Ern.ControlFlow.Total
import Ern.Corpus.ControlFlowAuthority

/-!
# Designated plans (B3.5, Appendix C)

The expected frontiers are written from B3.5.5 and B3.5.6. Each statement evaluates `placement`, which receives the
declarations and the skeleton of the base plan, and nothing of its legality. The places of the entry are the roles
`⟨0, x, false⟩`, under the names `x`. A refusal is a formation error with its cause.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

deriving instance DecidableEq for Except

/-- The place and the root authority `x` of the entry. -/
abbrev root (x : Nat) : Ref := ⟨0, x, false⟩

/-- The declarations of an entry with the places `places`: the units `valued` have an end of their own, and the places
`residual` admit a passive residual (B3.5.1). -/
def decl (places : UnitShape) (valued residual : List Nat := []) (route : List (Nat × List Nat) := [])
    (common : List (Nat × List Nat) := []) : Decls where
  places := places
  entry :=
    { names := (List.range places.length).map fun x => (nVar x, .desig (root x) (root x))
      rights := (List.range places.length).map fun x => (root x, { foot := [root x] }) }
  residual r := decide (r.site = 0 ∧ r.ix ∈ residual)
  valued r := decide (r.site = 0 ∧ r.ix ∈ valued)
  route i := ((pick route i).getD []).map .var
  common i := (pick common i).getD []

/-- An entry with `k` places of one leaf. -/
abbrev flat (k : Nat) (valued residual : List Nat := []) (route : List (Nat × List Nat) := [])
    (common : List (Nat × List Nat) := []) : Decls :=
  decl (List.replicate k (none, 0)) valued residual route common

/-- The frontiers of the plan `b` are those of `t`. -/
abbrev Frontiers (Γ : Decls) (b : Plan Θ₂ WX) (t : List (Slot × List EndOp)) : Prop :=
  placement Γ b.skel 1000 = some (.ok t)

/-- The plan `b` has the formation error `c`. -/
abbrev Misformed (Γ : Decls) (b : Plan Θ₂ WX) (c : Cause) : Prop := placement Γ b.skel 1000 = some (.error c)

/-- The frontiers found give the designated plan, which is the only one (B3.1.1). -/
theorem designated_of {Γ : Decls} {b : Plan Θ₂ WX} {t : List (Slot × List EndOp)} (h : Frontiers Γ b t) :
    Designated Γ b (b.insert (endsIn t)) ∧ ∀ d, Designated Γ b d → d = b.insert (endsIn t) :=
  have h' : Designated Γ b (b.insert (endsIn t)) := ⟨(placement_ok h).1, _, (placement_ok h).2, rfl⟩
  ⟨h', fun _ hd => designated_unique hd h'⟩

/-- The error found holds, and the plan has no designated plan (B3.1.1). -/
theorem no_plan {Γ : Decls} {b : Plan Θ₂ WX} {c : Cause} (h : Misformed Γ b c) :
    Γ.Faulty b.skel c ∧ ∀ d, ¬ Designated Γ b d :=
  ⟨placement_error h, fun _ hd => hd.1 c (placement_error h)⟩

/-- The boundary after the operation at the position `i`. -/
abbrev aft (i : Nat) (v : Option (Option Way) := none) : Slot := .after i false v

abbrev o3 (x : Nat) : EndOp := .release (.var x)
abbrev o12 (x : Nat) : EndOp := .endV (.var x)

/-- `p` on one issue of a condition, nothing on the other. -/
abbrev when' (p : Plan Θ₂ WX) : Plan Θ₂ WX := .cond (.var 0) p .skip

/-- The names of the plan in one scope. -/
abbrev local' (ps : List (Plan Θ₂ WX)) : Plan Θ₂ WX :=
  .scope { id := 0, names := [20, 21, 22, 30, 31, 32, 40, 41, 42] } (line ps)

abbrev der (d x : Nat) : Plan Θ₂ WX := obs d x .modify

/-! ## Last segments (B3.5.5, steps 1–3) -/

/-- An observation ends after its last read, before the write that it would block; an unused one ends at its creation. -/
theorem last_read : Frontiers (flat 3) (line [put 1 5, obs 1 20, look 20, put 1 6]) [(aft 9, [o3 20])] ∧
    Frontiers (flat 3) (line [put 1 5, obs 1 20, put 1 6]) [(aft 5, [o3 20])] := by decide +kernel

/-- A role that one successor requires ends at the start of the other one, and after its last use on the first. -/
theorem one_end_per_branch :
    Frontiers (flat 3) (line [put 1 5, obs 1 20, when' (look 20), put 1 6])
      [(aft 10, [o3 20]), (.branch 9 false none, [o3 20])] := by decide +kernel

/-- One role in each turn, one end in each turn. -/
theorem one_end_per_turn :
    Frontiers (flat 3) (.loop (line [obs 1 20, look 20, put 1 6])) [(aft 6, [o3 20])] := by decide +kernel

/-- An authority of one path only does not designate a role after the join; its use in the path does (B3.2.1). -/
theorem one_path_only :
    Misformed (flat 3) (line [when' (obs 1 20), look 20]) (.unresolved 6) ∧
    Frontiers (flat 3) (line [when' (line [obs 1 20, look 20])]) [(aft 5, [o3 20])] := by decide +kernel

/-- A derivative that a loop keeps while the same site creates another one: two instances of one role (B3.2.1). Its end
before the backedge separates them. -/
theorem kept_across_turns :
    Misformed (flat 3) (local' [obs 1 21, .loop (line [obs 1 20, look 21, .intro 21 (.var 20)])])
      (.multiple (.aut ⟨8, 0, true⟩)) ∧
    Frontiers (flat 3) (local' [.loop (line [obs 1 20, look 20])]) [(aft 6, [o3 20])] := by decide +kernel

/-- A unit with an end of its own ends once, after the write that opens it, even without a read; without an establishing
operation it has no end (B3.5.5, step 1). -/
theorem written_unit_ends : Frontiers (flat 3 [1]) (put 1 5) [(aft 0, [o12 1])] ∧
    Frontiers (flat 3 [1]) (put 2 5) [] := by decide +kernel

/-- An explicit end closes the occurrence, and the next write opens another one with its own end. A write into an open unit
opens nothing (B3.5.5, step 1). -/
theorem second_occurrence : Frontiers (flat 3 [1]) (line [put 1 5, endAt 1, put 1 6]) [(aft 8, [o12 1])] ∧
    Frontiers (flat 3 [1]) (line [put 1 5, put 1 6]) [(aft 4, [o12 1])] := by decide +kernel

/-- An explicit end is a use, and it leaves no other end (B3.5.5, step 3). -/
theorem explicit_end : Frontiers (flat 3 [1]) (line [obs 1 20, look 20, rel 20]) [] ∧
    Frontiers (flat 3 [1]) (line [put 1 5, look 1, endAt 1]) [] := by decide +kernel

/-! ## Units and constituents (B3.5.1; B3.5.5, step 4) -/

/-- An authority stored in a unit ends with it: no end of its own. Without an end class, the structural boundary keeps it
(B3.5.1). -/
theorem constituent_ends_with_unit :
    Frontiers (flat 4 [2]) (line [obs 1 20, keep 20 2, look 2]) [(aft 8, [o12 2])] ∧
    Frontiers (flat 4) (line [obs 1 20, keep 20 2, look 2]) [] := by decide +kernel

/-- A use of the constituent after the last use of the unit postpones the end of the unit. -/
theorem constituent_postpones :
    Frontiers (flat 4 [2] [] [(12, [2])]) (line [obs 1 20, keep 20 2, look 2, look 20]) [(aft 12, [o12 2])] := by
  decide +kernel

/-- An anchor of a place without an end class is required until the structural boundary: it has no end (B3.5.3). In a unit,
the anchor ends after the unit. -/
theorem anchor_is_required : Frontiers (flat 4) (line [obs 1 20, dep 2 20, look 2]) [] ∧
    Frontiers (flat 4 [2]) (line [obs 1 20, dep 2 20, look 2]) [(aft 8, [o12 2, o3 20])] := by decide +kernel

/-! ## Transfers (B3.5.5, step 1) -/

/-- A value of two parts at the place 1, and a place 4. -/
abbrev parted (valued : List Nat) : Decls := decl [(none, 0), (none, 0), (some 1, 0), (some 1, 0), (none, 0)] valued

/-- The unit contains the destination only: the transfer opens it. -/
theorem transfer_into : Frontiers (parted [1]) (line [put 4 4, mv 4 2]) [(aft 4, [o12 1])] := by decide +kernel

/-- The unit contains the source only: it stays open while a part remains established, otherwise it closes without an
end. -/
theorem transfer_out_of : Frontiers (parted [1]) (line [put 2 4, put 3 4, mv 2 4]) [(aft 8, [o12 1])] ∧
    Frontiers (parted [1]) (line [put 2 4, mv 2 4]) [] := by decide +kernel

/-- The unit is transported: one end, at the destination. -/
theorem transfer_of : Frontiers (flat 4 [1, 2]) (line [put 1 1, mv 1 2, look 2]) [(aft 8, [o12 2])] := by
  decide +kernel

/-- **A-1**. The unit contains both positions: its occurrence keeps the rank of the first write, below that of the
observation. On the edge that drops both demands the observation ends first; on the other one each ends after its use. -/
theorem transfer_within :
    Frontiers (parted [1]) (line [put 4 4, put 2 1, obs 4 20, mv 2 3, when' (line [look 3, look 20])])
      [(aft 21, [o3 20]), (aft 18, [o12 1]), (.branch 16 false none, [o3 20, o12 1])] := by decide +kernel

/-- **HC-04**. A dependency opens the occurrence of an uninitialized destination, and a transfer carries another
occurrence onto it. The kernel permits the transfer (`both_orders_accepted`); the formation does not. -/
theorem occurrences_collide :
    Misformed (flat 4 [1, 2]) (line [put 1 1, put 3 3, obs 3 20, dep 2 20, mv 1 2]) (.collision 16) := by
  decide +kernel

/-- **HC-04**, the dependency attached to the source before the transfer, or to the destination after it: one end, of the
resulting unit, before that of its anchor. -/
theorem one_occurrence :
    Frontiers (flat 4 [1, 2]) (line [put 1 1, put 3 3, obs 3 20, dep 1 20, mv 1 2]) [(aft 16, [o12 2, o3 20])] ∧
    Frontiers (flat 4 [1, 2]) (line [put 1 1, put 3 3, obs 3 20, mv 1 2, dep 2 20]) [(aft 16, [o12 2, o3 20])] := by
  decide +kernel

/-- **HC-04**, with an independent observation created between the unit and the anchor: at the common frontier it ends
before the unit, whose rank is that of the source. -/
theorem intermediate_rank :
    Frontiers (flat 4 [1, 2])
      (line [put 1 1, put 3 3, obs 3 21, obs 3 20, mv 1 2, dep 2 20, when' (line [look 2, look 21])])
      [(aft 29, [o3 21]), (aft 26, [o12 2, o3 20]), (.branch 24 false none, [o3 21, o12 2, o3 20])] := by
  decide +kernel

/-! ## Cohorts (B3.5.6) -/

/-- `c` is stored through `b`, and `b` derives from `a`: `c`, then `b`, then `a`. -/
theorem descendants_first :
    Frontiers (flat 5 [] [2]) (line [der 2 20, der 20 21, obs 1 22, keep 22 21]) [(aft 12, [o3 22, o3 21, o3 20])] := by
  decide +kernel

/-- `a` is stored through `b`, `b` through `c`, and `c` derives from `a`. -/
abbrev ring : List (Plan Θ₂ WX) := [der 4 20, der 20 22, der 3 21, keep 20 21, keep 21 22]

/-- The precedences of the ring have a cycle: a formation error (B3.5.6). A transfer that moves one of the holders under
another provider removes one precedence, and the ends are ordered. -/
theorem ring_misformed : Misformed (flat 6 [] [3, 4, 5]) (line ring) (.cyclic ⟨.done, []⟩) ∧
    Frontiers (flat 6 [] [3, 4, 5]) (line (ring ++ [mv 3 5])) [(aft 20, [o3 21, o3 22, o3 20])] := by decide +kernel

/-- The same two holders in one unit. The unit and its constituents require each other, and `c` derives from one of them:
a cycle of the supports, none of the precedences, since one O12 ends the constituents. -/
theorem ring_in_unit :
    Frontiers { flat 6 with places := [(none, 0), (none, 0), (none, 0), (some 2, 0), (some 2, 0), (none, 0)],
                            valued := fun r => decide (r = root 2) } (line ring) [(aft 16, [o3 22, o12 2])] := by
  decide +kernel

/-- A provider with no other use ends after the authority that it stores. -/
theorem provider_last :
    Frontiers (flat 5 [] [2] [(12, [21])]) (line [obs 1 20, der 2 21, keep 20 21, look 20])
      [(aft 12, [o3 20, o3 21])] := by decide +kernel

/-! ## Conditional roles (B3.2.3, B3.5.2) -/

/-- The role stored in two holders on two paths has no uniform route after the join (B3.2.3); each path can use it. -/
theorem two_holders :
    Misformed (flat 5 [] [2, 3] [(17, [2])]) (line [obs 1 20, .cond (.var 0) (keep 20 2) (keep 20 3), look 1, when' (look 20)])
      (.role ⟨2, 0, false⟩) ∧
    Frontiers (flat 5 [] [2, 3] [(9, [2]), (16, [3])])
      (line [obs 1 20, .cond (.var 0) (line [keep 20 2, look 20]) (line [keep 20 3, look 20])])
      [(aft 16, [o3 20]), (aft 9, [o3 20])] := by decide +kernel

/-- An end that one of two incoming paths needs has no representation at their common boundary (B3.5.2); on its own path it
has one. -/
theorem conditional_end :
    Misformed (flat 4 [2]) (line [when' (line [obs 1 20, dep 2 20]), look 2]) (.conditional (aft 10)) ∧
    Frontiers (flat 4 [2]) (line [.cond (.var 0) (line [obs 1 20, dep 2 20, look 2]) (look 2)])
      [(aft 9, [o12 2, o3 20])] := by decide +kernel

/-! ## Suspended routes (B3.5.3) -/

/-- `x` observes the place 1 and is stored in the place 2; `c` derives from the root 2 and covers the holder. The last use
of `x` precedes that of `c`, which postpones it: `c` ends first. With a holder that `c` does not cover, `x` ends at its
last use. -/
theorem suspended_route :
    Frontiers (flat 4 [] [2] [(13, [21])]) (line [obs 1 20, keep 20 2, obs 2 21, obs 20 22 .observe, look 21])
      [(aft 16, [o3 21, o3 20]), (aft 13, [o3 22])] ∧
    Frontiers (flat 4 [] [2] [(13, [2])]) (line [obs 1 20, keep 20 2, obs 3 21, obs 20 22 .observe, look 21])
      [(aft 16, [o3 21]), (aft 13, [o3 22, o3 20])] := by decide +kernel

/-! ## The woven plan (B3.5.5) -/

/-- A frontier table determines the designated plan. -/
theorem designate_of {Θ : Contracts} {X : Type} {Γ : Decls} {n : Nat} {b d : Plan Θ X} {t : List (Slot × List EndOp)}
    (h : placement Γ b.skel n = some (.ok t)) (hd : b.insert (endsIn t) = d) : designate Γ n b = some (.ok d) := by
  simp only [designate, h, Option.map_some, Except.map, hd]

/-- The plan with the end of the observation between the last read and the write. -/
theorem woven_line : designate (flat 3) 1000 (line [put 1 5, obs 1 20, look 20, put 1 6]) =
    some (.ok (line [put 1 5, obs 1 20, .seq (look 20) (finR 20), put 1 6])) := designate_of last_read.1 rfl

/-- The rule itself designates this plan, and refuses the one that ends the observation after the write (B3.5.5, step 3). -/
theorem line_designated :
    Designated (flat 3) (line [put 1 5, obs 1 20, look 20, put 1 6])
      (line [put 1 5, obs 1 20, .seq (look 20) (finR 20), put 1 6]) ∧
    ¬ Designated (flat 3) (line [put 1 5, obs 1 20, look 20, put 1 6])
      (line [put 1 5, obs 1 20, look 20, .seq (put 1 6) (finR 20)]) := by
  have h := ((designate_iff woven_line).1 _).1 rfl
  exact ⟨h, fun h' => nomatch designated_unique h h'⟩

/-- A role with two instances leaves the plan without designation. -/
theorem kept_undesignated : ∀ d, ¬ Designated (flat 3)
    (local' [obs 1 21, .loop (line [obs 1 20, look 21, .intro 21 (.var 20)])]) d := (no_plan kept_across_turns.1).2

/-- An end at the start of a branch. -/
theorem woven_branch : designate (flat 3) 1000 (line [put 1 5, obs 1 20, when' (look 20), put 1 6]) =
    some (.ok (line [put 1 5, obs 1 20, .cond (.var 0) (.seq (look 20) (finR 20)) (.seq (finR 20) .skip), put 1 6])) :=
  designate_of one_end_per_branch rfl

end Ern.Corpus.ControlFlow
