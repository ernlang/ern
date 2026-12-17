import Ern.ControlFlow.B5.ResvLink

/-!
# B5 — the due reservations of a disciplined plan at an interrupted edge (B5.5.1–B5.5.4)

General statements composing the designation discipline (`desigDisc`), persistence
(`plan_persist`) and the list theorem (`release_list_reverse`), for one context and sequential
execution.

* `anchorsExist_reachable`: `AnchorsExist` holds on every reachable state (S1 §57); with
  `reachable_inv` this gives every premise on states of a run from a reachable state.
* `ARun`: a run of the kernel operations of an annotated plan, each acquisition naming the fresh
  identity the kernel creates (the plan's counters agree with the kernel's).
* `depth_shift`, `frames_run`: frame depth and the stack along a run.
* `dueKeys`: the reservations acquired in a plan prefix and not ended in it.
* `disciplined_due_release`: from a state satisfying the inherited invariants, on a run of a
  prefix of a plan satisfying `desigDisc` that returns to the frame of its start, every
  reservation still due is `Due` for that frame, current again, and the withdrawals in reverse
  order of acquisition form a run of accepted releases (B5.5.3, B5.5.4).

The premise is the discipline on the whole plan, `desigDisc`, not its conclusions. Not
represented: S1 §62.5, interference (B7), events, the order of the withdrawals in the plan (an
edge-order check, `Ern.ControlFlow.B5.edgeOrder`).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.MemoryModel.Access Ern.ControlFlow.B4

/-- **`AnchorsExist` on reachable states** (S1 §47, §57). -/
theorem anchorsExist_reachable {k : K} {st : Statics} {s : S3} (h : Reachable k st s) :
    AnchorsExist s := by
  induction h with
  | init => exact anchorsExist_init st
  | step _ hs ih =>
    obtain ⟨op, hop⟩ := kstep_iff.1 hs
    exact anchorsExist_step ih hop

/-- A run of the kernel operations of an annotated plan in which every acquisition names the
identity the kernel creates (S1 §42: the new authority is `s.A.length`). -/
inductive ARun (k : K) : S3 → List AStep → S3 → Prop where
  | nil (s : S3) : ARun k s [] s
  | cons {s t u : S3} {x : AStep} {l : List AStep} :
      (∀ r, x.role = .acquire r → r.ident = s.A.length) →
      (kop x.st.op).Step k s (.ok t) → ARun k t l u → ARun k s (x :: l) u

theorem ARun.orun {k : K} : ∀ {s t : S3} {l : List AStep}, ARun k s l t → ORun k s (kops l) t
  | _, _, _, .nil s => .nil s
  | _, _, _, .cons _ hop h => .cons hop h.orun

theorem ARun.split {k : K} : ∀ {s u : S3} (l₁ l₂ : List AStep), ARun k s (l₁ ++ l₂) u →
    ∃ t, ARun k s l₁ t ∧ ARun k t l₂ u
  | s, _, [], _, h => ⟨s, .nil s, h⟩
  | _, _, x :: l₁, l₂, .cons hid hop h => by
    obtain ⟨t, h1, h2⟩ := ARun.split l₁ l₂ h
    exact ⟨t, .cons hid hop h1, h2⟩

/-- The inherited invariants and `AnchorsExist` along a run (`op_preserves`,
`op_preserves_heldAnchored`, `anchorsExist_step`). -/
theorem inv_run {k : K} (hdd : DDSound k) : ∀ {s t : S3} {ops : List KernelOp}, ORun k s ops t →
    KInv s → HeldAnchored s → AnchorsExist s → KInv t ∧ HeldAnchored t ∧ AnchorsExist t
  | _, _, _, .nil _, hi, hh, he => ⟨hi, hh, he⟩
  | _, _, _, .cons hop h, hi, hh, he =>
    inv_run hdd h (op_preserves hdd hi hh hop) (op_preserves_heldAnchored hi.1 hh hop)
      (anchorsExist_step he hop)

/-- **Frame depth is invariant under a shift of its start** (S1 §72, §73). -/
theorem depth_shift : ∀ (l : List KernelOp) (d c e : Nat), Depth d l = some e →
    Depth (d + c) l = some (e + c)
  | [], d, c, e, h => by simp only [Depth, Option.some.injEq] at h ⊢; omega
  | o :: l, d, c, e, h => by
    cases o with
    | enter ps ls =>
      have := depth_shift l (d + 1) c e h
      rw [show d + 1 + c = d + c + 1 by omega] at this; exact this
    | exit =>
      cases d with
      | zero => cases h
      | succ d =>
        have := depth_shift l d c e h
        rw [show d + 1 + c = (d + c) + 1 by omega]; exact this
    | _ => exact depth_shift l d c e h

/-- **The stack along a run** (S1 §72, §73): with `d` nested frames above the stack `G` at the
start and a defined final depth `e`, the stack at the end is `G` with `e` frames on top. -/
theorem frames_run {k : K} {G : List Nat} : ∀ {s s' : S3} {ops : List KernelOp} {d e : Nat},
    ORun k s ops s' → (∃ fs, s.F = fs ++ G ∧ fs.length = d) → Depth d ops = some e →
    ∃ fs, s'.F = fs ++ G ∧ fs.length = e
  | _, _, _, d, e, .nil _, hF, hD => by
    simp only [Depth, Option.some.injEq] at hD; subst hD; exact hF
  | s, _, op :: ops, d, e, .cons hop h, ⟨fs, hfs, hfl⟩, hD => by
    cases op with
    | enter ps ls =>
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
      exact frames_run h ⟨s.nF :: fs, by rw [show (enterEff s ps ls).F = s.nF :: s.F from rfl, hfs]; rfl,
        by rw [List.length_cons, hfl]⟩ hD
    | exit =>
      cases d with
      | zero => cases hD
      | succ d =>
        cases fs with
        | nil => cases hfl
        | cons g fs =>
          obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hop
          exact frames_run h ⟨fs, by show s.F.tail = fs ++ G; rw [hfs]; rfl, Nat.succ.inj hfl⟩ hD
    | _ =>
      exact frames_run h ⟨fs, by rw [step_F hop (fun _ _ h => by cases h) (fun h => by cases h), hfs],
        hfl⟩ (by cases d <;> exact hD)

/-- The reservations acquired in a plan prefix and not ended in it, in order of acquisition. -/
def dueKeys : List AStep → List RKey
  | [] => []
  | x :: l => match x.role with
    | .acquire r => if l.any (·.endsR r) then dueKeys l else r :: dueKeys l
    | _ => dueKeys l

theorem mem_dueKeys {r : RKey} : ∀ {p : List AStep}, r ∈ dueKeys p →
    ∃ p₁ x p₂, p = p₁ ++ x :: p₂ ∧ x.role = .acquire r ∧ ∀ y ∈ p₂, y.endsR r = false
  | [], h => nomatch h
  | x :: l, h => by
    unfold dueKeys at h
    split at h
    · rename_i r' hr
      split at h
      · obtain ⟨p₁, y, p₂, rfl, h1, h2⟩ := mem_dueKeys h
        exact ⟨x :: p₁, y, p₂, rfl, h1, h2⟩
      · rename_i hn
        rcases List.mem_cons.1 h with rfl | h
        · refine ⟨[], x, l, rfl, hr, fun y hy => ?_⟩
          cases he : y.endsR r
          · rfl
          · exact absurd (List.any_eq_true.2 ⟨y, hy, he⟩) hn
        · obtain ⟨p₁, y, p₂, rfl, h1, h2⟩ := mem_dueKeys h
          exact ⟨x :: p₁, y, p₂, rfl, h1, h2⟩
    · obtain ⟨p₁, y, p₂, rfl, h1, h2⟩ := mem_dueKeys h
      exact ⟨x :: p₁, y, p₂, rfl, h1, h2⟩

theorem dueKeys_sublist : ∀ p : List AStep, (dueKeys p).Sublist (acquisitions p)
  | [] => .slnil
  | x :: l => by
    cases hx : x.role with
    | acquire r =>
      simp only [dueKeys, acquisitions, hx]
      split
      · exact (dueKeys_sublist l).cons _
      · exact (dueKeys_sublist l).cons_cons _
    | ownEnd r e => simp only [dueKeys, acquisitions, hx]; exact dueKeys_sublist l
    | other => simp only [dueKeys, acquisitions, hx]; exact dueKeys_sublist l

theorem acquisitions_append : ∀ p q : List AStep,
    acquisitions (p ++ q) = acquisitions p ++ acquisitions q
  | [], _ => rfl
  | x :: l, q => by
    simp only [List.cons_append, acquisitions]
    split <;> simp [acquisitions_append l q]

/-- **The due reservations of a disciplined plan at an interrupted edge** (B5.5.1, B5.5.3,
B5.5.4; S1 §57–§75). Premises: the inherited invariants at the start (`KInv`, `HeldAnchored`) and
`AnchorsExist` (all three hold on reachable states: `reachable_inv`,
`anchorsExist_reachable`); `DDSound k`; the whole plan satisfies `desigDisc`; the run is a run of
its prefix `p` naming the kernel's fresh identities, and returns to the frame of its start.
Conclusion: every reservation acquired in `p` and not ended in it is `Due` for the frame of the
start, which is current, and the withdrawals in reverse order of acquisition are a run of
accepted releases. -/
theorem disciplined_due_release {k : K} (hdd : DDSound k) {s t : S3} (hinv : KInv s)
    (hh : HeldAnchored s) (he : AnchorsExist s) {p rest : List AStep}
    (hp : desigDisc (p ++ rest) = true) (hrun : ARun k s p t) (hD : Depth 0 (kops p) = some 0) :
    (∀ r ∈ dueKeys p, Due t r.ident s.top) ∧ t.top = s.top ∧
      ReleaseRun t ((dueKeys p).map (·.ident)).reverse
        (releaseAll t ((dueKeys p).map (·.ident)).reverse) := by
  have hF : ∃ fs, t.F = fs ++ s.F ∧ fs.length = 0 := frames_run hrun.orun ⟨[], rfl, rfl⟩ hD
  have ht : t.top = s.top := by
    obtain ⟨fs, hfs, hfl⟩ := hF
    rw [List.eq_nil_of_length_eq_zero hfl] at hfs
    show t.F.headD 0 = s.F.headD 0; rw [hfs]; rfl
  have hdisc := hp
  unfold desigDisc at hdisc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdisc
  obtain ⟨hnd, hfrom⟩ := hdisc
  have hall : ∀ r ∈ dueKeys p, Due t r.ident s.top := by
    intro r hr
    obtain ⟨p₁, x, p₂, rfl, hxr, hnoend⟩ := mem_dueKeys hr
    obtain ⟨sᵢ, h1, h2⟩ := ARun.split p₁ (x :: p₂) hrun
    cases h2 with
    | @cons _ s₁ _ _ _ hid hop h3 =>
      obtain ⟨hinvᵢ, hhᵢ, heᵢ⟩ := inv_run hdd h1.orun hinv hh he
      have hfrom' : desigFrom (p₁ ++ x :: (p₂ ++ rest)) = true := by
        simpa [List.append_assoc] using hfrom
      obtain ⟨⟨src, fp, hop', -⟩, hdue⟩ := desigFrom_at p₁ (p₂ ++ rest) hfrom' hxr
      have hk : kop x.st.op = .derive src fp .observe := by rw [hop']; rfl
      rw [hk] at hop
      have hid' := hid r hxr
      obtain ⟨hdue', -⟩ := plan_persist hdd hinvᵢ hhᵢ heᵢ hid' hop hdue hnoend h3.orun
      -- the owner frame is the frame of the start
      have hD' : Depth 0 (kops p₁ ++ kops (x :: p₂)) = some 0 := by
        simpa [kops] using hD
      rw [depth_append] at hD'
      cases hd1 : Depth 0 (kops p₁) with
      | none => rw [hd1] at hD'; cases hD'
      | some d₁ =>
        rw [hd1] at hD'
        have hD2 : Depth d₁ (kops p₂) = some 0 := by
          have : Depth d₁ (kop x.st.op :: kops p₂) = some 0 := hD'
          rw [hk] at this; cases d₁ <;> exact this
        obtain ⟨-, e, he2, -⟩ := dueOK_pre p₂ rest 0 hdue hnoend
        have hsh := depth_shift (kops p₂) 0 d₁ e he2
        rw [Nat.zero_add, hD2] at hsh
        have hd0 : d₁ = 0 := Nat.eq_zero_of_add_eq_zero_left (Option.some.inj hsh).symm
        subst hd0
        obtain ⟨fs, hfs, hfl⟩ := frames_run (G := s.F) h1.orun ⟨[], rfl, rfl⟩ hd1
        rw [List.eq_nil_of_length_eq_zero hfl] at hfs
        have htop : sᵢ.top = s.top := by
          show sᵢ.F.headD 0 = s.F.headD 0; rw [hfs]; rfl
        rw [← htop]; exact hdue'
  refine ⟨hall, ht, plan_release_list ?_ (fun a ha => ?_) ht⟩
  · have hs : ((dueKeys p).map (·.ident)).Sublist ((acquisitions (p ++ rest)).map (·.ident)) := by
      rw [acquisitions_append]
      exact ((dueKeys_sublist p).trans (List.sublist_append_left _ _)).map _
    exact hs.nodup hnd
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    exact hall r hr

end Ern.ControlFlow.B5
