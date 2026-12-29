import Ern.ControlFlow.Awaited
import Ern.ControlFlow.Delivery
import Ern.ControlFlow.Foreign

/-!
# The result between its delivery and the end of the call (B4.6.1–3; B4-O18; B8.2.2)

After the final O4, no operation of the context separates it from its O7, but the other contexts can act.

* `Reseated`: the anchors of a place at two instants, each occurrence with its actual substitutions;
* `Delivered`: the result authority still holds the destination alone; the destination has the contents, the initialization and the anchors that the O4 has given;
* `remitted_at`: every transition keeps it. No isolation is a premise: the exclusion of the others comes from the sole effective right on the destination.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **The anchors of `q` in `st'` are those of `st`**, in the same order (S1 §44, §73.4; B7.2.1): each one is the same, or the first of its origins that has survived the ends of frames since. Nothing is added, and nothing is removed. -/
def Reseated (st st' : Shared) (q : Nat) : Prop := (st'.S.D q).length = (st.S.D q).length ∧ ∀ (i x₀ x₁ : Nat), (st.S.D q)[i]? = some x₀ → (st'.S.D q)[i]? = some x₁ → Renewed st st' x₀ x₁

theorem reseated_refl {st : Shared} {q : Nat} (hk : KInvCA st.S) (hu : st.S.flat.Usable q) : Reseated st st q := by
  refine ⟨rfl, fun i x₀ x₁ h₀ h₁ => ?_⟩
  cases h₀.symm.trans h₁
  unfold Renewed
  exact List.find?_cons_of_pos (by simpa using hk.1.2.1.1.2.2.1 q hu x₀ (List.mem_of_getElem? h₀))

section
variable {a c : Nat} {d : Demand Θ} {st st' s : Shared} {o : Obs} {w : Edge × Option LVal}

/-- One step that attaches, moves and removes no anchor of `q`. -/
theorem Reanchored.reseated (h : Reanchored d st.S st'.S q) (hk' : KInvCA st'.S) (hu' : st'.S.flat.Usable q) : Reseated st st' q := by
  have act : ∀ {x}, x ∈ st'.S.D q → st'.S.flat.Active x := fun hx => hk'.1.2.1.1.2.2.1 q hu' _ hx
  unfold Reanchored at h
  split at h
  · refine ⟨by rw [h, List.length_map], fun i x₀ x₁ h₀ h₁ => ?_⟩
    have ha := act (List.mem_of_getElem? h₁)
    rw [h, List.getElem?_map, h₀] at h₁
    have h₁ := Option.some.inj h₁
    simp only at h₁
    unfold Renewed
    cases hf : (x₀ :: st.S.flat.ancs x₀).find? fun z => decide (st'.S.flat.Active z) with
    | some z => rw [hf] at h₁; exact congrArg some h₁
    | none =>
      rw [hf] at h₁
      rw [← h₁] at ha
      exact absurd ha (by simpa using List.find?_eq_none.1 hf x₀ (.head _))
  · refine ⟨by rw [h], fun i x₀ x₁ h₀ h₁ => ?_⟩
    have ha := act (List.mem_of_getElem? h₁)
    rw [h] at h₁
    cases h₀.symm.trans h₁
    unfold Renewed
    exact List.find?_cons_of_pos (by simpa using ha)

/-- Two intervals, the first one being that of the chains of the authorities of `st`. -/
theorem Reseated.trans (hk : KInvCA st.S) (hu : st.S.flat.Usable q) (hc : Chains st s) (hc' : ∀ x < s.S.A.length, st'.S.flat.Active x → s.S.flat.Active x) (h : Reseated st s q) (h' : Reseated s st' q) : Reseated st st' q := by
  refine ⟨h'.1.trans h.1, fun i x₀ x₂ h₀ h₂ => ?_⟩
  obtain ⟨x₁, h₁⟩ : ∃ x₁, (s.S.D q)[i]? = some x₁ := ⟨_, List.getElem?_eq_getElem (by rw [h.1]; exact lt_of_getElem? h₀)⟩
  have r₁ := h.2 i x₀ x₁ h₀ h₁
  obtain ⟨y, hy, -⟩ := hk.1.2.1.1.2.2.1 q hu x₀ (List.mem_of_getElem? h₀)
  have hlt : ∀ z ∈ x₀ :: st.S.flat.ancs x₀, z < st.S.A.length := fun z hz => by
    have := lt_of_getElem? (show st.S.A[x₀]? = some y from hy)
    rcases List.mem_cons.1 hz with rfl | hz
    · exact this
    · exact Nat.lt_trans (chain_lt hz) this
  have hm : x₁ ∈ x₀ :: st.S.flat.ancs x₀ := List.mem_of_find?_eq_some r₁
  exact r₁.trans hk.1.1.2 (h'.2 i x₁ x₂ h₁ h₂) (hc.chain x₁ (hlt x₁ hm) (of_decide_eq_true (List.find?_some (p := fun z => decide (s.S.flat.Active z)) r₁))) fun z hz => hc' z (Nat.lt_of_lt_of_le (hlt z hz) hc.length)

/-- The frame that holds the result authority gives its context a capability on each leaf of the destination (S2 C43), whatever the registry is. -/
theorem Destined.capable (hk : KInvCA st.S) {r f D : Nat} (h : Destined st.S r f D) (hf : f ∈ st.S.stk c) : ∀ l ∈ region st.S D, cap st.S [] c l ≠ none := fun l hl => by
  obtain ⟨ls, ⟨y, hy, ya, -, yh, ym, -⟩, -⟩ := h.auth
  have := cap_of (reg := []) (l := l) (m := .modify) (.base (c := c) (fun _ h => by cases h) hy ya (by rw [ym]; exact Mode.le_refl _) yh hf) (by rw [(h.usable hk).2.1 l hl]; exact Mode.le_refl _)
  intro e; rw [e] at this; exact this

/-- **The result `d` of the open invocation `x` has been delivered, and holds** (B4.6.1, steps 3 and 4; B4.6.2–3; B8.2.2): the last operation of the invocation is its final O4; and since the state that this O4 has left,

* the result authority is active, the frame of the invocation holds it, it covers the destination alone, and nothing derives from it;
* each leaf of the destination is usable, initialized, with the same content if it is ordinary, and with no new pin;
* the anchors of each part of the destination are the same, up to their actual substitutions at the ends of the frames of others. -/
def Delivered (Θ : Contracts) (c : Nat) (x : OpenCall Θ) (d : Nat × Nat) (st : Shared) : Prop :=
  ∃ (h₀ : Past Θ Empty) (r₀ : Rec Θ Empty) (a p : Nat) (o : Obs), x.2 = h₀ ++ [r₀] ∧ r₀ = Rec.of c (.transfer a p d.1 d.2) o r₀.pre r₀.post ∧ KInvCA r₀.post.S ∧ Chains r₀.post st ∧
    d.2 < r₀.post.S.P.length ∧ Extends r₀.post.S.P st.S.P ∧ (∀ l ∈ region r₀.post.S d.2, r₀.post.S.I l = .init) ∧ Destined st.S d.1 x.1.frame d.2 ∧ SameLeaves Θ r₀.post st d.2 ∧ ∀ q, partOf r₀.post.S.P q d.2 → r₀.post.S.flat.Usable q ∧ Reseated r₀.post st q

/-- **A step of another context keeps the delivered result** (B4-O18; B7.2.2): it has no right on the destination, which the result authority holds alone. So it neither writes, moves, pins nor ends anything there, and it attaches nothing to it; an O5 on another place, even to an anchor of the destination, changes nothing of it; the move of an owner
of the destination changes no relation of its parts; and the end of a frame that held one of its anchors puts the first surviving origin in its place. -/
theorem Delivered.foreign {x : OpenCall Θ} {e : Nat × Nat} (h : Delivered Θ c x e st) (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hac : c ≠ a) (hf : x.1.frame ∈ st.S.stk c) : Delivered Θ c x e st' := by
  obtain ⟨h₀, r₀, a₀, p₀, o₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := h
  have hstk := foreign_stack hk hs hac (List.ne_nil_of_mem hf)
  have ht : (st.S.view a).top ≠ x.1.frame := fun ht => by
    have hl : (st.S.view a).top ∈ st.S.stk a := by
      have := SC.live_of_top_mem (s := st.S) (c := a) (by rw [ht]; exact SC.mem_frames_of hf)
      cases e : st.S.stk a with
      | nil => exact absurd e (hk.1.1.1.nonempty a this)
      | cons g l => rw [SC.view_top e]; exact .head _
    rw [ht] at hl
    exact hac (ReparentAux.stk_unique hk.1.1.1.nodup hf hl)
  obtain ⟨g₁, g₂⟩ := destined_foreign hk hk' hs h₈ (SC.mem_frames_of (c := c) (by rw [hstk]; exact hf)) ht
  have hx := succ_extends hs
  have hin : ∀ l ∈ region r₀.post.S e.2, l ∈ region st.S e.2 := fun l hl => by show l ∈ footprint st.S.P e.2; rw [h₆.region_eq h₅]; exact hl
  refine ⟨h₀, r₀, a₀, p₀, o₀, h₁, h₂, h₃, h₄.step hk hk' hs, h₅, h₆.trans hx, h₇, g₁, h₉.trans g₂ hin, fun q hq => ?_⟩
  obtain ⟨hu, hr⟩ := h₁₀ q hq
  have hq' : partOf st.S.P q e.2 := (h₆.partOf hq.1).2 hq
  refine ⟨hu, hr.trans h₃ hu h₄ (fun z hz => active_before hs hz) ?_⟩
  obtain ⟨l, hl, hc⟩ := protected_parts hk (h₈.capable hk hf) q hq'
  exact (foreign_anchors hk hs hac hq'.1 hl hc).reseated hk' (usable_of_partOf hk'.1.1.2 _ q e.2 (Nat.lt_succ_self _) ((hx.partOf hq'.1).2 hq') (g₁.usable hk').1)

end

section
variable {T : Table Θ Empty} {m : Mach} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {P : Program Θ Empty} {b b' : List (Layer Θ Empty)}

/-- The invocation that has done its final O4 has its result delivered (B4.6.1, step 4): there is at most one, the current one. -/
def Remitted (c : Nat) (os : List (OpenCall Θ)) (q : Ctl Θ Empty) (st : Shared) : Prop := ∀ J ∈ framesOf q.kont, J.sent = true → ∀ x ∈ os, x.1.frame = J.frame → ∀ d ∈ x.1.args.dest, Delivered Θ c x d st

theorem stands_due_head {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared} {I : Invocation} {k : List (Kont Θ Empty)} (h : Stands T m c D₀ Out₀ b os q st) (hk : q.kont = .frame I :: k) :
    ∃ (F : Func Θ Empty) (e : Engaged Θ Empty) (h₁ : Past Θ Empty) (os₁ : List (OpenCall Θ)), os = (e, h₁) :: os₁ ∧ I.due = F.delivery e.auth e.place e.args ∧ I.frame = e.frame := by
  cases h with
  | entry h₀ => rw [hk] at h₀; cases h₀
  | @body e h F _ _ _ _ _ _ os _ _ h₁ h₂ h₃ h₄ => rw [hk] at h₃; cases h₃; exact ⟨F, e, h, os, rfl, h₄.2.1, h₄.1⟩
  | @sent e h F _ _ _ _ _ _ _ os _ _ h₀ h₁ h₂ h₃ h₄ => rw [hk] at h₃; cases h₃; exact ⟨F, e, h, os, rfl, h₄.2.1, h₄.1⟩

/-- **A transition of any context keeps the delivered result, and the final O4 establishes it** (B4.6.1–3; B4-O18; B8.2.2). -/
theorem remitted_at {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {os os' : List (OpenCall Θ)} {base : List Nat}
    (hi : Holding T m c D₀ Out₀ b σ os) (hi' : Holding T m c D₀ Out₀ b' σ' os') (h : Step P (Ext.empty Θ) m σ a (.running σ')) (ht : Turned T.crew c ⟨a, σ.st, σ'.st⟩ os os') {q q' : Ctl Θ Empty} (hq : σ.Q c = some q) (hq' : σ'.Q c = some q')
    (hu : q.phase.User) (hu' : q'.phase.User) (hs : σ.st.S.stk c = q.calls ++ base) (hs' : σ'.st.S.stk c = q'.calls ++ base) (hw : Awaited os q σ.st) (hl : Remitted c os q σ.st) : Remitted c os' q' σ'.st := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  have hg : Stands T m c D₀ Out₀ b os q σ.st := by
    rcases hi.stands q hq with ⟨-, h⟩ | ⟨h | h | h, -⟩
    · exact h
    all_goals rw [h] at hu; exact hu.elim
  have hg' : Stands T m c D₀ Out₀ b' os' q' σ'.st := by
    rcases hi'.stands q' hq' with ⟨-, h⟩ | ⟨h | h | h, -⟩
    · exact h
    all_goals rw [h] at hu'; exact hu'.elim
  have hnd : (q.calls ++ base).Nodup := by rw [← hs]; exact SC.stk_nodup hi.kernel.1.1.1.nodup c
  intro J hJ hJs
  -- the control after the step ends an invocation
  obtain ⟨hcur', k', hk', hun'⟩ : q'.cur = .run .skip ∧ ∃ k', q'.kont = .frame J :: k' ∧ ∀ I ∈ framesOf k', I.sent = false := by
    rcases stands_unsent hg' with h | ⟨I, k, h₁, h₂, h₃, h₄⟩
    · rw [h J hJ] at hJs; cases hJs
    · rw [h₂] at hJ
      rcases List.mem_cons.1 hJ with rfl | hJ
      · exact ⟨h₁, k, h₂, h₄⟩
      · rw [h₄ J hJ] at hJs; cases hJs
  cases ht with
  | other hr =>
    by_cases hc : a.ctx = c
    · subst hc
      cases h with
      | @tau _ q₀ q₁ hq₀ ht =>
        cases Option.some.inj (hq.symm.trans hq₀)
        have : q' = q₁ := by simpa [Config.next, CtlChange.apply, setAt, Act.ctx] using hq'.symm
        subst this
        exact hl J (by rw [← (tauStep_frames ht).1]; exact hJ) hJs
      | complete hq₀ hph => cases Option.some.inj (hq.symm.trans hq₀); rw [hph] at hu; exact hu.elim
      | failed => exact (by assumption : Empty).elim
      | @op _ _ r => cases r with
        | ext x => exact x.elim
        | core => simp [Rec.ownOp, Act.ctx] at hr
    · have : q' = q := by rw [step_keeps hE h hc hi.registered, hq] at hq'; exact (Option.some.inj hq').symm
      subst this
      intro x hx hf d hd
      have hd₀ := hl J hJ hJs x hx hf d hd
      obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
        cases h with
        | tau h | op h | failed h | complete h => exact ⟨_, h⟩
      rcases (step_effect h hq₀).2 with e | ⟨dm, o, -, hsu⟩
      · rw [e]; exact hd₀
      · refine hd₀.foreign hi.kernel hi'.kernel hsu (Ne.symm hc) ?_
        rw [hs]; exact List.mem_append_left _ (by rw [← stands_frames hg]; exact List.mem_map.2 ⟨x, hx, rfl⟩)
  | @own dm o _ hrec hturn =>
    have hac : a = .op c (.core dm) o (labels σ.st c dm o) (dm.fresh σ.st.S) := congrArg Rec.act hrec
    obtain ⟨w, hr, hsu, hres⟩ : ∃ w, request P q = some (.core dm) ∧ Succ c dm σ.st o w σ'.st ∧ q' = resumeDone P q w.1 w.2 := by
      cases h with
      | tau => cases hac
      | complete => cases hac
      | failed => exact (by assumption : Empty).elim
      | @op d₁ q₀ r₁ o₁ out hq₀ hr ho hout =>
        injection hac with h₁ h₂ h₃ h₄ h₅
        subst h₁; subst h₂; subst h₃
        cases Option.some.inj (hq.symm.trans hq₀)
        obtain ⟨w, hsu, hwd, hlb, hf, hrt⟩ := hout
        refine ⟨w, hr, hsu, ?_⟩
        have hq' := (next_core (E := Ext.empty Θ) hr ⟨w, hsu, hwd, hlb, hf, hrt⟩ (st := out.st)).symm.trans hq'
        split at hq'
        · cases hq'
        · rw [hsu.2.2.2.2.2]; exact (Option.some.inj hq').symm
    have hwr : w = result σ.st.S dm o := (succ_effect hsu).2.2.1
    have hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) := by
      intro hx
      rw [hres, resume_epilogue hx] at hu'; exact epilogue_not_user P hu'
    -- a control that has delivered asks for the O7 only
    have stale : ∀ I ∈ framesOf q.kont, I.sent = true → dm = .exit ∧ ∃ k, q.kont = .frame I :: k ∧ ∀ J ∈ framesOf k, J.sent = false := fun I hI hIs => by
      rcases stands_unsent hg with h | ⟨I', k, h₁, h₂, h₃, h₄⟩
      · rw [h I hI] at hIs; cases hIs
      · rw [h₂] at hI
        rcases List.mem_cons.1 hI with rfl | hI
        · refine ⟨?_, k, h₂, h₄⟩
          rcases back_cases (Θ := Θ) q I k with ⟨-, -, hsent, -, -⟩ | ⟨-, hreq, -⟩
          · rw [hsent] at hIs; cases hIs
          · rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, -, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ |
              ⟨I', k', -, h, hd⟩ | ⟨_, _, _, h, -⟩ | ⟨-, -, h, -⟩
            all_goals first
              | (rw [h₁] at h; cases h; done)
              | (rw [h₂] at h; cases h; done)
              | skip
            rw [h₂] at h; cases h; cases hd; exact hreq
        · rw [h₄ I hI] at hIs; cases hIs
    cases hturn with
    | @opens e F hc hst hd hadm =>
      exfalso
      subst hd
      obtain ⟨cl, t, h₁, h₂, -, h₃⟩ := (resume_frames hu hr hx).1 _ rfl σ.st.S o
      rw [hres, hwr, h₃] at hk'
      cases hk'
      cases hJs
    | @closes e h os₁ _ hos hd _ hpost =>
      exfalso
      subst hd
      obtain ⟨I, k, hcur, hk, -, hb⟩ := (resume_frames hu hr hx).1 _ rfl σ.st.S o
      have hkont : q'.kont = k := by rw [hres, hwr, hb]
      have hJk : J ∈ framesOf q.kont := by rw [hk]; exact .tail _ (by rw [← hkont]; exact hJ)
      obtain ⟨-, k₂, h₂, h₃⟩ := stale J hJk hJs
      rw [hk] at h₂; cases h₂
      rw [h₃ J (by rw [← hkont]; exact hJ)] at hJs; cases hJs
    | stays hn₁ hn₂ =>
      by_cases hend : q.cur = .run .skip ∧ q.Ending
      · -- the delivery
        obtain ⟨hcur, hend⟩ := hend
        have hkn : q.kont ≠ [] := fun h => by
          have hb : os = [] := stands_boot hg h
          subst hb
          have := stands_frames hg'
          unfold Ctl.calls at this
          rw [hk'] at this
          cases this
        obtain ⟨I, k, hk⟩ := hend.resolve_right fun h => hkn h.2
        have hback : q' = q.back I k := by rw [hres]; exact ctl_back hu hcur hk
        rcases back_cases (Θ := Θ) q I k with ⟨t, hdue, hsent, hreq, hb⟩ | ⟨-, hreq, -⟩
        · have hkont : q'.kont = .frame { I with sent := true } :: k := by rw [hback, hb]
          have hJI : J = { I with sent := true } := by rw [hkont] at hk'; cases hk'; rfl
          subst hJI
          have hdm : dm = .transfer t.a t.p t.r t.d := by
            rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, -, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ |
              ⟨I', k', -, h, hd⟩ | ⟨_, _, _, h, -⟩ | ⟨-, -, h, -⟩
            all_goals first
              | (rw [hcur] at h; cases h; done)
              | (rw [hk] at h; cases h; done)
              | skip
            rw [hk] at h; cases h; cases hd; exact hreq
          subst hdm
          intro y hy hf d hd
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          have hf : z.1.frame = I.frame := hf
          -- the invocation is the current one, and its destination is that of the O4
          have hdel : t.r = d.1 ∧ t.d = d.2 := by
            obtain ⟨F, e, h₁, os₁, rfl, hdu, hef⟩ := stands_due_head hg hk
            have hze : z = (e, h₁) := by
              rcases List.mem_cons.1 hz with h | h
              · exact h
              · exfalso
                have hc := (stands_frames hg).symm
                rw [hc, List.map_cons, List.cons_append] at hnd
                exact (List.nodup_cons.1 hnd).1 (List.mem_append_left _ (List.mem_map.2 ⟨z, h, hf.trans hef⟩))
            subst hze
            rw [hdue] at hdu
            unfold Func.delivery at hdu
            cases hres : F.sig.result with
            | none => rw [hres] at hdu; cases hdu
            | some s =>
              rw [hres] at hdu
              have hd : e.args.dest = some d := hd
              rw [hd] at hdu
              cases hdu; exact ⟨rfl, rfl⟩
          have hun : ∀ I' ∈ framesOf q.kont, I'.frame = z.1.frame → I'.sent = false := fun I' hI' _ => by
            cases hs' : I'.sent with
            | false => rfl
            | true => cases (stale I' hI' hs').1
          obtain ⟨g₁, -, -⟩ := hw z hz d hd hun
          have hfr' : z.1.frame ∈ σ'.st.S.frames := SC.mem_frames_of (c := c) (by
            rw [hs']; unfold Ctl.calls; rw [hkont]; exact List.mem_append_left _ (by rw [hf]; exact .head _))
          rw [hdel.1, hdel.2] at hsu
          obtain ⟨k₁, -, k₃⟩ := delivered hi.kernel hsu hfr' g₁
          have hk'' := hi'.kernel
          have hx₂ := succ_extends hsu
          refine ⟨z.2, ⟨a, σ.st, σ'.st⟩, t.a, t.p, o, rfl, by rw [← hdel.1, ← hdel.2]; exact hrec, hk'', .refl hk'', k₃.place, .refl _, k₁, k₃, fun l hl => ⟨(sole_guards hk'' (k₃.sole hl)).1, rfl, fun _ => rfl, id⟩, fun r hr => ?_⟩
          have hur : σ'.st.S.flat.Usable r := usable_of_partOf hk''.1.1.2 _ r d.2 (Nat.lt_succ_self _) hr (k₃.usable hk'').1
          exact ⟨hur, reseated_refl hk'' hur⟩
        · have : dm = .exit := by
            rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, -, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ |
              ⟨I', k', -, h, hd⟩ | ⟨_, _, _, h, -⟩ | ⟨-, -, h, -⟩
            all_goals first
              | (rw [hcur] at h; cases h; done)
              | (rw [hk] at h; cases h; done)
              | skip
            rw [hk] at h; cases h; cases hd; exact hreq
          exact absurd this hn₂
      · exfalso
        have hnc : ∀ cl, q.cur ≠ .run (.call cl) := fun cl hcl => by
          rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨cl', t', h, he, hd⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩ <;>
            rw [hcl] at h <;> cases h
          cases hd; exact hn₁ _ _ rfl
        have hk₂ : framesOf q'.kont = framesOf q.kont := by
          rw [hres, ← framesOf_callers, resumeDone_callers hnc (fun h h' => hend ⟨h, h'⟩) hu, framesOf_callers]
        exact hn₂ (stale J (by rw [← hk₂]; exact hJ) hJs).1

/-- **The results of the open invocations of a context** (B4.6.2–3; B8.2.2), whose base frames are `base`: each one that has not delivered its result keeps its destination as before its O6; the one that has delivered it keeps it as its final O4 has left it. -/
def Resulting (c : Nat) (os : List (OpenCall Θ)) (σ : Config (Ctl Θ Empty)) (base : List Nat) : Prop := ∀ q, σ.Q c = some q → q.phase.User → σ.st.S.stk c = q.calls ++ base ∧ Awaited os q σ.st ∧ Remitted c os q σ.st

/-- At the start of the code of a context. -/
theorem resulting_start {σ : Config (Ctl Θ Empty)} (h : ∀ q, σ.Q c = some q → q.kont = []) : Resulting (Θ := Θ) c [] σ (σ.st.S.stk c) := fun q hq _ => ⟨by unfold Ctl.calls; rw [h q hq]; rfl, nofun, fun _ _ _ x hx => by cases hx⟩

/-- **Every transition keeps the results** (B4-O18), of whatever context. -/
theorem resulting_at (hdd : DDSound Θ.ks.toK) (hv : TableOK T m P) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {os os' : List (OpenCall Θ)} {base : List Nat} (hi : Holding T m c D₀ Out₀ b σ os) (hi' : Holding T m c D₀ Out₀ b' σ' os')
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) (ht : Turned T.crew c ⟨a, σ.st, σ'.st⟩ os os') (hw : Resulting c os σ base) : Resulting c os' σ' base := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  intro q' hq' hu'
  obtain ⟨q, hq⟩ : ∃ q, σ.Q c = some q := by
    by_cases hc : a.ctx = c
    · subst hc; cases h <;> exact ⟨_, by assumption⟩
    · exact ⟨q', by rw [← step_keeps hE h hc hi.registered]; exact hq'⟩
  have hb : q.phase.Begun := by
    rcases hi.stands q hq with ⟨h, -⟩ | ⟨h | h | h, -⟩
    · exact h.begun
    all_goals rw [h]; exact fun _ h => by cases h
  by_cases hu : q.phase.User
  · obtain ⟨h₁, h₂, h₃⟩ := hw q hq hu
    have h₄ := (run_stack hE hdd Ext.empty_keepsFrames (.cons h (.nil _)) hi.live hi.kernel hq hb h₁ q' hq' hu').2
    exact ⟨h₄, awaited_at hdd hv hi hi' h ht hq hq' hu hu' h₁ h₄ h₂, remitted_at hi hi' h ht hq hq' hu hu' h₁ h₄ h₂ h₃⟩
  · exfalso
    rcases step_move hE hi.live h hq hb with ⟨-, hk⟩ | ⟨-, q₂, hmv, hk⟩
    · rw [hk] at hq'; cases hq'; exact hu hu'
    · cases hk q' hq'
      generalize eventOf q σ.st.S a = e at hmv
      cases hmv <;> first | exact hu (by assumption) | exact hu'.elim

end

end Ern.ControlFlow
