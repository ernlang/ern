import Ern.ControlFlow.B7.Plan

/-!
# B7 — facts of the elaborator and of the projection R2 (B7.3, B7.4, B7.5, B7.7–8)

Universal statements on every resolved site and every static structure, proved on the definitions
of `Ern.ControlFlow.B7.Plan` alone: the module imports nothing else.

* R2 (B7.3 « R2 »): the closure contains its seeds, is closed under the holders, is the least such
  set (fixed point reached within its fuel), and does not depend on a witness held by a frame.
* The elaborator (B7.3, B7.4): the role of every reservation is produced from the operation and
  the occurrence; its end is one of those of B7.3; `CommitBegin` is always emitted; the pairs of the
  launch request are those of the explicit order; a separate witness exists exactly for a by-value
  source out of reach; the plan of an interruption withdraws exactly the reservations acquired
  before it, in reverse order.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7

/-! ## R2: fixed point -/

/-- A set of leaves closed under the holders for the authorities `as` (B7.3 « R2 »): every
authority of `as` that fires on it has its footprint in it. -/
def Closed (e : Env) (mv : List Ref) (as : List SAuth) (C : List Ref) : Prop :=
  ∀ a ∈ as, fires e mv C a = true → ∀ x ∈ a.fp, x ∈ C

/-- `fires` is monotone in the reached leaves (B7.3 « R2 »). -/
theorem fires_mono {e : Env} {mv L C : List Ref} {a : SAuth} (hLC : ∀ x ∈ L, x ∈ C)
    (h : fires e mv L a = true) : fires e mv C a = true := by
  unfold fires at h ⊢
  split at h
  · simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with (h | h) | ⟨x, hx, hL⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr ⟨x, hx, hLC x hL⟩
  · exact h

/-- The invariant of the iteration of R2: every authority is pending or has its footprint in the
reached leaves. -/
private theorem close_closed (e : Env) (mv : List Ref) (as : List SAuth) :
    ∀ (n : Nat) (L : List Ref) (pend : List SAuth), pend.length < n →
      (∀ a ∈ as, a ∈ pend ∨ ∀ x ∈ a.fp, x ∈ L) → Closed e mv as (close e mv n L pend)
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, L, pend, hn, hinv => by
    unfold close
    split
    · rename_i hany
      apply close_closed e mv as n
      · obtain ⟨b, hb, hf⟩ := List.any_eq_true.1 hany
        have : (pend.filter fun a => !fires e mv L a).length < pend.length :=
          List.length_filter_lt_length_iff_exists.2 ⟨b, hb, by simp [hf]⟩
        omega
      · intro a ha
        rcases hinv a ha with hp | hL
        · by_cases hfa : fires e mv L a = true
          · refine .inr fun x hx => List.mem_append_right _ ?_
            exact List.mem_flatMap.2 ⟨a, List.mem_filter.2 ⟨hp, hfa⟩, hx⟩
          · exact .inl (List.mem_filter.2 ⟨hp, by simpa using hfa⟩)
        · exact .inr fun x hx => List.mem_append_left _ (hL x hx)
    · rename_i hany
      intro a ha hfa x hx
      rcases hinv a ha with hp | hL
      · exact absurd (List.any_eq_true.2 ⟨a, hp, hfa⟩) hany
      · exact hL x hx

/-- The iteration of R2 keeps its seeds. -/
private theorem close_seeds (e : Env) (mv : List Ref) :
    ∀ (n : Nat) (L : List Ref) (pend : List SAuth), ∀ x ∈ L, x ∈ close e mv n L pend
  | 0, _, _, _, hx => hx
  | n + 1, L, pend, x, hx => by
    unfold close
    split
    · exact close_seeds e mv n _ _ x (List.mem_append_left _ hx)
    · exact hx

/-- The iteration of R2 stays inside every closed set that contains its start (minimality). -/
private theorem close_least (e : Env) (mv : List Ref) (as : List SAuth) (C : List Ref)
    (hC : Closed e mv as C) :
    ∀ (n : Nat) (L : List Ref) (pend : List SAuth), (∀ a ∈ pend, a ∈ as) → (∀ x ∈ L, x ∈ C) →
      ∀ x ∈ close e mv n L pend, x ∈ C
  | 0, _, _, _, hL, x, hx => hL x hx
  | n + 1, L, pend, hp, hL, x, hx => by
    unfold close at hx
    split at hx
    · refine close_least e mv as C hC n _ _ (fun a ha => hp a (List.mem_filter.1 ha).1) ?_ x hx
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact hL y hy
      · obtain ⟨a, ha, hya⟩ := List.mem_flatMap.1 hy
        have ha' := List.mem_filter.1 ha
        exact hC a (hp a ha'.1) (fires_mono hL ha'.2) y hya
    · exact hL x hx

/-- **R2 is a fixed point** (B7.3 « R2 », point fixe): the projection contains its seeds, is closed
under the holders for every authority of the structure, and is contained in every closed set
containing the seeds. Its fuel suffices: each round that fires removes a pending authority.
Fragment: every structure, every seed list, every list of by-value sources. -/
theorem r2_spec (e : Env) (L0 srcs : List Ref) :
    (∀ x ∈ L0, x ∈ r2 e L0 srcs) ∧ Closed e (moved e srcs) e.auths (r2 e L0 srcs) ∧
    ∀ C, (∀ x ∈ L0, x ∈ C) → Closed e (moved e srcs) e.auths C → ∀ x ∈ r2 e L0 srcs, x ∈ C :=
  ⟨close_seeds e _ _ _ _,
   close_closed e _ e.auths _ L0 e.auths (Nat.lt_succ_self _) fun _ ha => .inl ha,
   fun C hL hC => close_least e _ e.auths C hC _ L0 e.auths (fun _ h => h) hL⟩

/-- Two closures with the same seeds, the same moved places and the same closed sets reach the
same leaves (R2 reads only the structure, the seeds and the moved places). -/
theorem r2_ext {e e' : Env} {L0 srcs srcs' : List Ref}
    (hC : ∀ C, Closed e (moved e srcs) e.auths C ↔ Closed e' (moved e' srcs') e'.auths C) (x : Ref) :
    x ∈ r2 e L0 srcs ↔ x ∈ r2 e' L0 srcs' := by
  have h1 := r2_spec e L0 srcs
  have h2 := r2_spec e' L0 srcs'
  exact ⟨fun hx => h1.2.2 _ h2.1 ((hC _).2 h2.2.1) x hx,
    fun hx => h2.2.2 _ h1.1 ((hC _).1 h1.2.1) x hx⟩

/-- The leaves and subplaces of a structure do not depend on its authorities. -/
theorem leavesOf_auths (e : Env) (as : List SAuth) (p : Ref) :
    ({ e with auths := as } : Env).leavesOf p = e.leavesOf p := rfl

/-- **Witness independence of R2** (B7.3 « R2 »: a separate witness kept by the creator does not
make its own presence admissible by hiding a route): adding an authority held by a frame, such as
a witness kept by the creating frame, does not change the reached leaves. The comparison is on the
leaves, not on the lists of authorities. Fragment: every structure, every witness held by a
frame. -/
theorem r2_witness (e : Env) (w : SAuth) (hw : w.holder = none) (L0 srcs : List Ref) (x : Ref) :
    x ∈ r2 { e with auths := e.auths ++ [w] } L0 srcs ↔ x ∈ r2 e L0 srcs := by
  refine r2_ext (fun C => ?_) x
  constructor
  · intro h a ha hf y hy
    exact h a (List.mem_append_left _ ha) hf y hy
  · intro h a ha hf y hy
    rcases List.mem_append.1 ha with ha | ha
    · exact h a ha hf y hy
    · rw [List.mem_singleton.1 ha] at hf
      simp [fires, hw] at hf

/-! ## The elaborator -/

/-- An evaluation item comes from one operand at its occurrence. -/
theorem mem_evalAll {s : Site} {it : Item} :
    ∀ {n i : Nat} {os : List Operand}, it ∈ evalAll s n i os →
      ∃ j o m, os[j]? = some o ∧ it ∈ evalItems s m (i + j) o
  | _, _, [], h => by simp [evalAll] at h
  | n, i, o :: os, h => by
    simp only [evalAll, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, o, n, rfl, by simpa using h⟩
    · obtain ⟨j, o', m, hj, hm⟩ := mem_evalAll h
      exact ⟨j + 1, o', m, by simpa using hj, by rw [show i + (j + 1) = i + 1 + j by omega]; exact hm⟩

/-- The roles of an evaluation item. -/
theorem evalItems_roles {s : Site} {m i : Nat} {o : Operand} {r : Req Ref} {roles : List Role}
    (h : Item.step r roles ∈ evalItems s m i o) :
    (o.pos = .nested ∧ roles = [.produce i]) ∨
    (o.pos.reserves = true ∧ r = .k (.derive o.prov o.fp .observe) ∧
      roles = [.reserve ⟨s.proto, s.act, i⟩]) := by
  unfold evalItems at h
  split at h
  · rename_i hp
    obtain ⟨r', -, e⟩ := List.mem_map.1 h
    cases e; exact .inl ⟨hp, rfl⟩
  · simp at h
  · rename_i hn hc
    simp only [List.mem_singleton, Item.step.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine .inr ⟨?_, rfl, rfl⟩
    cases hp : o.pos <;> simp_all [Pos.reserves]

/-- The occurrences of a site enumerate its operands. -/
theorem mem_occs {s : Site} {i : Nat} {o : Operand} (h : (i, o) ∈ s.occs) : s.ops[i]? = some o := by
  unfold Site.occs at h
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 h
  simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  simp only [List.length_zip, List.length_range] at hk
  exact List.getElem?_eq_getElem (by omega)

/-- The roles of a withdrawal item (B7.4). -/
theorem withdrawals_roles {s : Site} {r : Req Ref} {roles : List Role}
    (h : Item.step r roles ∈ withdrawals s) :
    ∃ i o, s.ops[i]? = some o ∧ o.pos.withdraws = true ∧ r = .k (.release (s.resRef i)) ∧
      roles = [.finish ⟨s.proto, s.act, i⟩ .replace] := by
  simp only [withdrawals, List.mem_filterMap] at h
  obtain ⟨⟨i, o⟩, hio, he⟩ := h
  split at he
  · simp only [Option.some.injEq, Item.step.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨i, o, mem_occs hio, ‹_›, rfl, rfl⟩
  · simp at he

/-- The roles of an acquisition item (B7.3 table, B7.4, B7.3 « R2 »). -/
theorem acquisitions_roles {s : Site} {r : Req Ref} {roles : List Role}
    (h : Item.step r roles ∈ acquisitions s) :
    ∃ i o, s.ops[i]? = some o ∧ r = .k (.derive o.prov o.fp .modify) ∧
      ((o.pos = .modifyAccess ∧ roles = [.replacement ⟨s.proto, s.act, i⟩]) ∨
       (o.pos = .moveValue ∧ s.reaches o.place = false ∧ roles = [.witness ⟨s.proto, s.act, i⟩])) := by
  simp only [acquisitions, List.mem_flatMap] at h
  obtain ⟨⟨i, o⟩, hio, he⟩ := h
  unfold acqItems at he
  split at he
  · rename_i hp
    simp only [List.mem_singleton, Item.step.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨i, o, mem_occs hio, rfl, .inl ⟨hp, rfl⟩⟩
  · rename_i hp
    split at he
    · simp at he
    · rename_i hr
      simp only [List.mem_cons, reduceCtorEq, Item.step.injEq, List.not_mem_nil, or_false,
        false_or] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨i, o, mem_occs hio, rfl, .inr ⟨hp, by simpa using hr, rfl⟩⟩
  · simp at he

/-- The roles of the launch item (B7.3 table, B7.5). -/
theorem launch_roles {s : Site} {r : Req Ref} {roles : List Role}
    (h : Item.step r roles = launchItem s) :
    roles = .launch :: s.occs.filterMap fun (i, o) =>
      if o.pos == .observeAccess then some (.finish ⟨s.proto, s.act, i⟩ .yield) else none := by
  simp only [launchItem, Item.step.injEq] at h
  exact h.2

/-- The roles of the end of a kept witness (B7.3 « R2 »). -/
theorem witnessEnds_roles {s : Site} {r : Req Ref} {roles : List Role}
    (h : Item.step r roles ∈ witnessEnds s) :
    ∃ i k, r = .k (.release (.made .auth k 0)) ∧ roles = [.witnessEnd ⟨s.proto, s.act, i⟩] := by
  simp only [witnessEnds, List.mem_filterMap] at h
  obtain ⟨⟨i, o⟩, -, he⟩ := h
  simp only [Option.bind_eq_some_iff] at he
  obtain ⟨k, -, he⟩ := he
  split at he
  · split at he
    · simp only [Option.some.injEq, Item.step.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨i, k, rfl, rfl⟩
    · simp at he
  · simp at he

/-- The six parts of the plan of a site. -/
theorem mem_elabSite {s : Site} {it : Item} (h : it ∈ elabSite s) :
    it ∈ evalAll s 0 0 s.ops ∨ it = .mark .admission ∨ it = .mark .commitBegin ∨
    it ∈ withdrawals s ∨ it ∈ acquisitions s ∨ it = launchItem s ∨ it ∈ witnessEnds s := by
  simp only [elabSite, prelude, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((((h | h | h) | h) | h) | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr h)))))

/-- **Reservation roles are produced, never annotated** (B7.3): every item of the plan with the
role of the acquisition of the reservation `k` is the fresh `O1 Observe` on the designated provider
and the designated leaves of the operand at occurrence `k.occ`, whose position reserves, keyed by
the protocol and the activation of the site; no root replaces the designated provider. Fragment:
every resolved site. -/
theorem elab_reserve (s : Site) {r : Req Ref} {roles : List Role} {k : RKey}
    (h : Item.step r roles ∈ elabSite s) (hk : Role.reserve k ∈ roles) :
    ∃ o, s.ops[k.occ]? = some o ∧ o.pos.reserves = true ∧ r = .k (.derive o.prov o.fp .observe) ∧
      k = ⟨s.proto, s.act, k.occ⟩ := by
  rcases mem_elabSite h with h | h | h | h | h | h | h
  · obtain ⟨j, o, m, hj, hm⟩ := mem_evalAll h
    rcases evalItems_roles hm with ⟨-, rfl⟩ | ⟨hres, rfl, rfl⟩
    · simp at hk
    · simp only [List.mem_singleton, Role.reserve.injEq] at hk
      subst hk
      exact ⟨o, by simpa using hj, hres, rfl, rfl⟩
  · cases h
  · cases h
  · obtain ⟨_, _, _, _, _, rfl⟩ := withdrawals_roles h; simp at hk
  · obtain ⟨_, _, _, _, (⟨_, rfl⟩ | ⟨_, _, rfl⟩)⟩ := acquisitions_roles h <;> simp at hk
  · rw [launch_roles h] at hk
    simp only [List.mem_cons, reduceCtorEq, List.mem_filterMap, false_or] at hk
    obtain ⟨⟨i, o⟩, -, he⟩ := hk
    split at he <;> simp at he
  · obtain ⟨_, _, _, rfl⟩ := witnessEnds_roles h; simp at hk

/-- **The ends of a reservation in the plan of a launch** (B7.3: the four ends): every end that
the plan gives to the reservation of occurrence `i` is its withdrawal by `O3` for a position that
withdraws, or its own yield for `ObserveAccess`; the withdrawal on an interrupted edge belongs to
`abortPlan`, and the own storage by `O8` to the protocol of block B6. Fragment: every resolved
site. -/
theorem elab_finish (s : Site) {r : Req Ref} {roles : List Role} {k : RKey} {e : End7}
    (h : Item.step r roles ∈ elabSite s) (hk : Role.finish k e ∈ roles) :
    ∃ o, s.ops[k.occ]? = some o ∧ k = ⟨s.proto, s.act, k.occ⟩ ∧
      ((e = .replace ∧ o.pos.withdraws = true ∧ r = .k (.release (s.resRef k.occ))) ∨
       (e = .yield ∧ o.pos = .observeAccess)) := by
  rcases mem_elabSite h with h | h | h | h | h | h | h
  · obtain ⟨j, o, m, hj, hm⟩ := mem_evalAll h
    rcases evalItems_roles hm with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> simp at hk
  · cases h
  · cases h
  · obtain ⟨i, o, hio, hw, rfl, rfl⟩ := withdrawals_roles h
    simp only [List.mem_singleton, Role.finish.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact ⟨o, hio, rfl, .inl ⟨rfl, hw, rfl⟩⟩
  · obtain ⟨_, _, _, _, (⟨_, rfl⟩ | ⟨_, _, rfl⟩)⟩ := acquisitions_roles h <;> simp at hk
  · rw [launch_roles h] at hk
    simp only [List.mem_cons, reduceCtorEq, List.mem_filterMap, false_or] at hk
    obtain ⟨⟨i, o⟩, hio, he⟩ := hk
    split at he
    · rename_i ho
      simp only [Option.some.injEq, Role.finish.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨o, mem_occs hio, rfl, .inr ⟨rfl, by simpa using ho⟩⟩
    · simp at he
  · obtain ⟨_, _, _, rfl⟩ := witnessEnds_roles h; simp at hk

/-- **`CommitBegin` is always emitted** (B7.4: even when no reservation is replaced), after the
admission and right after the evaluation items. Fragment: every resolved site. -/
theorem elab_commit (s : Site) :
    (elabSite s)[(evalAll s 0 0 s.ops).length]? = some (.mark .admission) ∧
    (elabSite s)[(evalAll s 0 0 s.ops).length + 1]? = some (.mark .commitBegin) := by
  simp [elabSite, prelude]

/-- **The launch request carries the pairs of the explicit order** (B7.5 Transfer, B7.6: no
topological sort): the launch item is C5 with exactly `s.pairs` when there is a by-value pair, and
C4 otherwise. Fragment: every resolved site. -/
theorem elab_launch (s : Site) :
    launchItem s ∈ elabSite s ∧ ∃ ps roles, launchItem s = .step
      (if s.pairs.isEmpty then .spawn ps s.locals else .spawnVal ps s.locals s.pairs) roles :=
  ⟨by simp [elabSite], _, _, rfl⟩

/-- **A separate witness exactly for a source out of reach** (B7.3 « R2 »): the plan has an item
with the witness role of occurrence `i` if and only if its operand is a `MoveValue` source that R2
does not reach; that item is then a fresh `O1 Modify` on the designated provider. Fragment: every
resolved site. -/
theorem elab_witness (s : Site) (i : Nat) :
    (∃ r roles, Item.step r roles ∈ elabSite s ∧ Role.witness ⟨s.proto, s.act, i⟩ ∈ roles) ↔
    ∃ o, s.ops[i]? = some o ∧ o.pos = .moveValue ∧ s.reaches o.place = false := by
  constructor
  · rintro ⟨r, roles, h, hk⟩
    rcases mem_elabSite h with h | h | h | h | h | h | h
    · obtain ⟨j, o, m, hj, hm⟩ := mem_evalAll h
      rcases evalItems_roles hm with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> simp at hk
    · cases h
    · cases h
    · obtain ⟨_, _, _, _, _, rfl⟩ := withdrawals_roles h; simp at hk
    · obtain ⟨i', o, hio, -, (⟨_, rfl⟩ | ⟨hp, hr, rfl⟩)⟩ := acquisitions_roles h
      · simp at hk
      · simp only [List.mem_singleton, Role.witness.injEq, RKey.mk.injEq, true_and] at hk
        subst hk
        exact ⟨o, hio, hp, hr⟩
    · rw [launch_roles h] at hk
      simp only [List.mem_cons, reduceCtorEq, List.mem_filterMap, false_or] at hk
      obtain ⟨⟨i, o⟩, -, he⟩ := hk
      split at he <;> simp at he
    · obtain ⟨_, _, _, rfl⟩ := witnessEnds_roles h; simp at hk
  · rintro ⟨o, ho, hp, hr⟩
    refine ⟨.k (.derive o.prov o.fp .modify), [.witness ⟨s.proto, s.act, i⟩], ?_, by simp⟩
    simp only [elabSite, prelude, List.mem_append]
    refine .inl (.inl (.inr ?_))
    simp only [acquisitions, List.mem_flatMap]
    refine ⟨(i, o), ?_, ?_⟩
    · unfold Site.occs
      have hi := (List.getElem?_eq_some_iff.1 ho).1
      refine List.mem_iff_getElem.2 ⟨i, by simp [hi], ?_⟩
      simp only [List.getElem_zip, List.getElem_range]
      rw [List.getElem?_eq_some_iff.1 ho |>.2]
    · unfold acqItems; rw [hp]; simp [hr]

/-- **The plan of an interruption before `CommitBegin`** (B7.7–8, first row): it releases, in
reverse order of acquisition, exactly the reservations whose evaluation item precedes the
interruption, `Observe` reservations included, each with the end « withdrawal on an interrupted
edge ». Fragment: every resolved site, every interruption point. -/
theorem abortPlan_spec (s : Site) (j : Nat) :
    abortPlan s j = ((s.occs.filter fun (i, o) => o.pos.reserves && decide (s.start i < j)).map
      fun (i, _) => Item.step (.k (.release (s.resRef i))) [.finish ⟨s.proto, s.act, i⟩ .withdraw]).reverse ∧
    ∀ it ∈ abortPlan s j, ∃ i o, s.ops[i]? = some o ∧ o.pos.reserves = true ∧ s.start i < j ∧
      it = .step (.k (.release (s.resRef i))) [.finish ⟨s.proto, s.act, i⟩ .withdraw] := by
  refine ⟨rfl, fun it h => ?_⟩
  simp only [abortPlan, List.mem_reverse, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨i, o⟩, ⟨hio, hr, hj⟩, rfl⟩ := h
  exact ⟨i, o, mem_occs hio, hr, hj, rfl⟩

end Ern.ControlFlow.B7
