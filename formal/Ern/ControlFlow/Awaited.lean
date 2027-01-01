import Ern.ControlFlow.Accepted

/-!
# The destinations of the open invocations of a judged plan (B4.6.2–3; B8.2.2)

* `stands_unsent`: only the current invocation can have delivered its result;
* `awaited_step`: along a transition of a judged context, or of another one, each open invocation that has not delivered its result keeps its result authority and its
  destination;
* `modular_awaited`: so on every prefix, from the O6 of each invocation. The non-use of the authority is not a premise: it comes from the obligations that the judgment has
  checked on each request (`stands_heeds`), and for the frames of the callees and of the other contexts from the kernel (`foreign_spares`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

theorem SameLeaves.trans {st₀ st₁ st₂ : Shared} {D : Nat} (h : SameLeaves Θ st₀ st₁ D) (h' : SameLeaves Θ st₁ st₂ D) (hr : ∀ l ∈ region st₀.S D, l ∈ region st₁.S D) :
    SameLeaves Θ st₀ st₂ D := fun l hl => by
  obtain ⟨a₁, a₂, a₃, a₄⟩ := h l hl
  obtain ⟨b₁, b₂, b₃, b₄⟩ := h' l (hr l hl)
  exact ⟨b₁, b₂.trans a₂, fun ho => (b₃ ho).trans (a₃ ho), fun hp => b₄ (a₄ hp)⟩

section
variable {T : Table Θ Empty} {m : Mach} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {P : Program Θ Empty} {b b' : List (Layer Θ Empty)}

theorem framesOf_callers {X : Type} : ∀ k : List (Kont Θ X), framesOf (callersOf k) = framesOf k
  | [] => rfl
  | .frame _ :: _ => rfl
  | .scope _ :: k | .closing _ _ _ _ _ :: k | .seq _ :: k | .loop _ :: k | .block _ _ :: k => framesOf_callers k

/-- The delivery of an invocation is not done as long as it has an open call. -/
theorem waits_unsent {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} {os : List (OpenCall Θ)} (hw : Waits T m c D₀ Out₀ b e I k h os) :
    ∀ J ∈ framesOf k, J.sent = false := by
  induction hw with
  | entry _ h₁ => rw [← framesOf_callers, h₁]; exact nofun
  | nested _ _ h₃ _ h₅ _ _ _ _ _ _ _ _ ih => rw [← framesOf_callers, h₃]; exact List.forall_mem_cons.2 ⟨h₅, ih⟩

/-- Only the current invocation can have delivered its result, and then its plan is complete (B4.6.1, steps 3 and 4). -/
theorem stands_unsent {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared} (h : Stands T m c D₀ Out₀ b os q st) :
    (∀ J ∈ framesOf q.kont, J.sent = false) ∨ ∃ I k, q.cur = .run .skip ∧ q.kont = .frame I :: k ∧ I.sent = true ∧ ∀ J ∈ framesOf k, J.sent = false := by
  cases h with
  | entry h₁ => exact .inl (by rw [← framesOf_callers, h₁]; exact nofun)
  | body _ _ h₃ _ h₅ _ _ h₇ => exact .inl (by rw [← framesOf_callers, h₃]; exact List.forall_mem_cons.2 ⟨h₅, waits_unsent h₇⟩)
  | sent _ _ h₃ h₄ _ h₆ _ _ _ _ h₁₀ => exact .inr ⟨_, _, h₃, h₄, h₆, waits_unsent h₁₀⟩

/-- The open invocations that have not delivered their results (B4.6.3): each one holds its result authority alone on the leaves of its destination, and these leaves are
as they were before its O6. -/
def Awaited (os : List (OpenCall Θ)) (q : Ctl Θ Empty) (st : Shared) : Prop :=
  ∀ x ∈ os, ∀ d ∈ x.1.args.dest, (∀ I ∈ framesOf q.kont, I.frame = x.1.frame → I.sent = false) →
    Destined st.S d.1 x.1.frame d.2 ∧ SameLeaves Θ x.1.st st d.2 ∧ ∀ l ∈ region x.1.st.S d.2, l ∈ region st.S d.2

/-- **A transition of any context keeps the destinations** (B4.6.2–3; B4-O10): of the activation, whose request the judgment has shown disciplined, of its callees, and of the other
contexts. An O6 gives the result authority to the new activation. The contracts are those of any table. -/
theorem awaited_at {S : Table Θ Empty} (hdd : DDSound Θ.ks.toK) (hv : TableOK S m P) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {os os' : List (OpenCall Θ)} {base : List Nat}
    (hi : Holding S m c D₀ Out₀ b σ os) (hi' : Holding S m c D₀ Out₀ b' σ' os') (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (ht : Turned T.crew c ⟨a, σ.st, σ'.st⟩ os os') {q q' : Ctl Θ Empty} (hq : σ.Q c = some q) (hq' : σ'.Q c = some q') (hu : q.phase.User) (hu' : q'.phase.User)
    (hs : σ.st.S.stk c = q.calls ++ base) (hs' : σ'.st.S.stk c = q'.calls ++ base) (hw : Awaited os q σ.st) : Awaited os' q' σ'.st := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  have hg : Stands S m c D₀ Out₀ b os q σ.st := by
    rcases hi.stands q hq with ⟨-, h⟩ | ⟨h | h | h, -⟩
    · exact h
    · rw [h] at hu; exact hu.elim
    · rw [h] at hu; exact hu.elim
    · rw [h] at hu; exact hu.elim
  have hg' : Stands S m c D₀ Out₀ b' os' q' σ'.st := by
    rcases hi'.stands q' hq' with ⟨-, h⟩ | ⟨h | h | h, -⟩
    · exact h
    · rw [h] at hu'; exact hu'.elim
    · rw [h] at hu'; exact hu'.elim
    · rw [h] at hu'; exact hu'.elim
  have hnd : (q.calls ++ base).Nodup := by
    rw [← hs]; exact SC.stk_nodup hi.kernel.1.1.1.nodup c
  -- an old invocation that is still open
  have old : ∀ y ∈ os, ∀ d ∈ y.1.args.dest, y.1.frame ∈ q'.calls → (∀ I ∈ framesOf q.kont, I.frame = y.1.frame → I.sent = false) →
      (a.ctx = c → (σ.st.S.view c).top = y.1.frame → ∀ dm, request P q = some (.core dm) → q.cur ≠ .run .skip) →
      Destined σ'.st.S d.1 y.1.frame d.2 ∧ SameLeaves Θ y.1.st σ'.st d.2 ∧ ∀ l ∈ region y.1.st.S d.2, l ∈ region σ'.st.S d.2 := by
    intro y hy d hd hf' hun hns
    obtain ⟨h₁, h₂, h₃⟩ := hw y hy d hd hun
    have hmem : y.1.frame ∈ q.calls := by rw [← stands_frames hg]; exact List.mem_map.2 ⟨y, hy, rfl⟩
    have hstk : y.1.frame ∈ σ.st.S.stk c := by rw [hs]; exact List.mem_append_left _ hmem
    have hfr : y.1.frame ∈ σ'.st.S.frames := SC.mem_frames_of (c := c) (by rw [hs']; exact List.mem_append_left _ hf')
    have hheeds : Heeds P c d.1 y.1.frame σ a := by
      intro hac htop q₀ dm hq₀ hr
      cases Option.some.inj (hq.symm.trans hq₀)
      cases os with
      | nil => cases hy
      | cons x os =>
        have hcalls : q.calls = x.1.frame :: os.map (·.1.frame) := (stands_frames hg).symm
        have hhead : (σ.st.S.view c).top = x.1.frame := SC.view_top (by rw [hs, hcalls]; rfl)
        have hyx : y = x := by
          rcases List.mem_cons.1 hy with h | h
          · exact h
          · rw [hcalls, List.cons_append] at hnd
            refine absurd (List.mem_append_left base (List.mem_map.2 ⟨y, h, rfl⟩ : y.1.frame ∈ os.map (·.1.frame))) ?_
            rw [← htop, hhead]; exact (List.nodup_cons.1 hnd).1
        subst hyx
        rcases request_ask hu hr with ⟨k, hk, hkr⟩ | hskip
        · obtain ⟨Rs, hdis⟩ := stands_heeds (os := os) hv hg hk hd
          exact ⟨k, Rs, hk, hkr, hdis⟩
        · exact absurd hskip (hns hac htop dm hr)
    obtain ⟨g₁, g₂⟩ := destined_move hdd hi.live hi.kernel h hstk h₁ hfr hheeds
    have hreg : ∀ l ∈ region σ.st.S d.2, l ∈ region σ'.st.S d.2 := fun l hl => by
      show l ∈ footprint σ'.st.S.P d.2
      rw [(step_extends h).region_eq h₁.place]; exact hl
    exact ⟨g₁, h₂.trans g₂ h₃, fun l hl => hreg l (h₃ l hl)⟩
  -- an invocation that has delivered its result is not in the statement
  have unsent : ∀ y : OpenCall Θ, (∀ I ∈ framesOf q'.kont, I.frame = y.1.frame → I.sent = false) → y.1.frame ∈ q'.calls → framesOf q'.kont = framesOf q.kont →
      ∀ I ∈ framesOf q.kont, I.frame = y.1.frame → I.sent = false := fun y h _ he I hI hf => h I (by rw [he]; exact hI) hf
  have mem' : ∀ y ∈ os', y.1.frame ∈ q'.calls := fun y hy => by rw [← stands_frames hg']; exact List.mem_map.2 ⟨y, hy, rfl⟩
  cases ht with
  | other hr =>
    intro y hy d hd hun
    by_cases hc : a.ctx = c
    · -- a local step
      subst hc
      cases h with
      | @tau _ q₀ q₁ hq₀ ht =>
        cases Option.some.inj (hq.symm.trans hq₀)
        have : q' = q₁ := by simpa [Config.next, CtlChange.apply, setAt, Act.ctx] using hq'.symm
        subst this
        exact hw y hy d hd (unsent y hun (mem' y hy) (tauStep_frames ht).1)
      | complete hq₀ hph => cases Option.some.inj (hq.symm.trans hq₀); rw [hph] at hu; exact hu.elim
      | failed => exact (by assumption : Empty).elim
      | @op _ _ r => cases r with
        | ext x => exact x.elim
        | core => simp [Rec.ownOp, Act.ctx] at hr
    · have : q' = q := by rw [step_keeps hE h hc hi.registered, hq] at hq'; exact (Option.some.inj hq').symm
      subst this
      exact old y hy d hd (mem' y hy) hun fun h => absurd h hc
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
    -- the head of the open invocations is the current one
    have top_ne : ∀ {I : Invocation} {k : List (Kont Θ Empty)} {y : OpenCall Θ}, q.kont = .frame I :: k → y.1.frame ∈ (framesOf k).map (·.frame) →
        (σ.st.S.view c).top ≠ y.1.frame := fun {I k y} hk hy h => by
      have hcalls : q.calls = I.frame :: (framesOf k).map (·.frame) := by unfold Ctl.calls; rw [hk]; rfl
      rw [hcalls, List.cons_append] at hnd hs
      rw [SC.view_top hs] at h
      exact (List.nodup_cons.1 hnd).1 (h ▸ List.mem_append_left _ hy)
    cases hturn with
    | @opens e F hc hst hd hadm =>
      -- the O6
      subst hd
      have hcur : ∃ cl t, q.cur = .run (.call cl) ∧ P.entering q.env cl = some t ∧ q' = q.call cl t σ.st.S.nF σ.st.S.A.length σ.st.S.P.length := by
        obtain ⟨cl, t, h₁, h₂, -, h₃⟩ := (resume_frames hu hr hx).1 _ rfl σ.st.S o
        exact ⟨cl, t, h₁, h₂, by rw [hres, hwr]; exact h₃⟩
      obtain ⟨cl, t, hcl, hen, hq'c⟩ := hcur
      have hfr : framesOf q'.kont = ⟨σ.st.S.nF, cl.site, t.1.name, t.2.ceded t.1.sig, q.env, q.pay, t.1.delivery σ.st.S.A.length σ.st.S.P.length t.2, false⟩ :: framesOf q.kont := by
        rw [hq'c]; rfl
      refine List.forall_mem_cons.2 ⟨fun d hd hun => ?_, fun y hy d hd hun => ?_⟩
      · -- the new invocation
        have hD := hadm.result d hd
        have hin : d.1 ∈ e.args.ceded F.sig := by
          unfold Entering.ceded
          exact List.mem_append_right _ (List.mem_map.2 ⟨d, by simpa using hd, rfl⟩)
        have hD' := destined_enter hi.kernel hsu hin hD
        have hreg : ∀ l ∈ region σ.st.S d.2, l ∈ region σ'.st.S d.2 := fun l hl => (succ_region hi.kernel hsu hD.place l).2 hl
        show Destined σ'.st.S d.1 e.frame d.2 ∧ SameLeaves Θ e.st σ'.st d.2 ∧ _
        unfold Engaged.frame
        rw [hst]
        refine ⟨hD', fun l hl => ?_, hreg⟩
        obtain ⟨hlt, hlf, -⟩ := mem_footprint.1 hl
        have hus := (sole_guards hi'.kernel (hD'.sole (hreg l hl))).1
        exact ⟨hus, untouched_step hi.kernel hsu hlt hlf hus id⟩
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        refine old z hz d hd (mem' (z.1, z.2 ++ [_]) (.tail _ hy)) (fun I hI hf => hun I (by rw [hfr]; exact .tail _ hI) hf) fun _ _ dm hr' hsk => ?_
        rw [hcl] at hsk; cases hsk
    | stays hn₁ hn₂ =>
      intro y hy d hd hun
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have hf' := mem' _ hy
      by_cases hend : q.cur = .run .skip ∧ q.Ending
      · -- the delivery
        obtain ⟨hcur, hend⟩ := hend
        obtain ⟨I, k, hk⟩ := hend.resolve_right fun h => by have := stands_boot hg h.2; subst this; cases hz
        have hback : q' = q.back I k := by rw [hres]; exact ctl_back hu hcur hk
        rcases back_cases (Θ := Θ) q I k with ⟨t, hdue, hsent, hreq, hb⟩ | ⟨-, hreq, -⟩
        · have hkont : q'.kont = .frame { I with sent := true } :: k := by rw [hback, hb]
          have hne : I.frame ≠ z.1.frame := fun h => by
            have := hun { I with sent := true } (by rw [hkont]; exact .head _) h
            cases this
          have hzk : z.1.frame ∈ (framesOf k).map (·.frame) := by
            have : z.1.frame ∈ q'.calls := hf'
            unfold Ctl.calls at this
            rw [hkont] at this
            rcases List.mem_cons.1 this with h | h
            · exact absurd h.symm hne
            · exact h
          refine old z hz d hd hf' (fun J hJ hJf => ?_) fun _ htop => absurd htop (top_ne hk hzk)
          rw [hk] at hJ
          rcases List.mem_cons.1 hJ with rfl | hJ
          · exact absurd hJf hne
          · exact hun J (by rw [hkont]; exact .tail _ hJ) hJf
        · have : dm = .exit := by
            rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, -, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ |
              ⟨I', k', -, h, hd⟩ | ⟨_, _, _, h, -⟩ | ⟨-, -, h, -⟩
            all_goals first
              | (rw [hcur] at h; cases h; done)
              | (rw [hk] at h; cases h; done)
              | skip
            rw [hk] at h; cases h; cases hd; exact hreq
          exact absurd this hn₂
      · -- a request of the plan
        have hnc : ∀ cl, q.cur ≠ .run (.call cl) := fun cl hcl => by
          rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨cl', t', h, he, hd⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩ <;>
            rw [hcl] at h <;> cases h
          cases hd; exact hn₁ _ _ rfl
        have hk' : framesOf q'.kont = framesOf q.kont := by
          rw [hres, ← framesOf_callers, resumeDone_callers hnc (fun h h' => hend ⟨h, h'⟩) hu, framesOf_callers]
        refine old z hz d hd hf' (unsent _ hun hf' hk') fun _ _ dm' _ hsk => ?_
        -- without call nor end, a completed plan asks for nothing
        by_cases hkn : q.kont = []
        · have := stands_boot hg hkn; subst this; cases hz
        · rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, -, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨I, k, h, h', -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, -, h, -⟩
          all_goals first
            | (rw [hsk] at h; cases h; done)
            | exact hkn h
            | exact hend ⟨h, .inl ⟨I, k, h'⟩⟩
    | @closes e h os₁ _ hos hd _ hpost =>
      -- the O7
      subst hd
      obtain ⟨I, k, hcur, hk, -, hb⟩ := (resume_frames hu hr hx).1 _ rfl σ.st.S o
      have hkont : q'.kont = k := by rw [hres, hwr, hb]
      intro y hy d hd hun
      have hf' := mem' y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have hzk : z.1.frame ∈ (framesOf k).map (·.frame) := by rw [← hkont]; exact hf'
      have hcalls : q.calls = I.frame :: (framesOf k).map (·.frame) := by unfold Ctl.calls; rw [hk]; rfl
      refine old z (by rw [hos]; exact .tail _ hz) d hd hf' (fun J hJ hJf => ?_) fun _ htop => absurd htop (top_ne hk hzk)
      rw [hk] at hJ
      rcases List.mem_cons.1 hJ with rfl | hJ
      · rw [hcalls, List.cons_append] at hnd
        exact absurd (List.mem_append_left base (hJf ▸ hzk)) (List.nodup_cons.1 hnd).1
      · exact hun J (by rw [hkont]; exact hJ) hJf

/-- The same for the table of the judged domain. -/
theorem awaited_step (hdd : DDSound Θ.ks.toK) (hv : TableOK D₀.table m P) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {os os' : List (OpenCall Θ)} {base : List Nat}
    (hi : Holding D₀.table m c D₀ Out₀ b σ os) (hi' : Holding D₀.table m c D₀ Out₀ b' σ' os') (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (ht : Turned T.crew c ⟨a, σ.st, σ'.st⟩ os os') {q q' : Ctl Θ Empty} (hq : σ.Q c = some q) (hq' : σ'.Q c = some q') (hu : q.phase.User) (hu' : q'.phase.User)
    (hs : σ.st.S.stk c = q.calls ++ base) (hs' : σ'.st.S.stk c = q'.calls ++ base) (hw : Awaited os q σ.st) : Awaited os' q' σ'.st :=
  awaited_at hdd hv hi hi' h ht hq hq' hu hu' hs hs' hw

/-- **The result authorities and the destinations on every prefix** (B4.6.2–3; B4-O10; B8.2.2): for a judged plan, each open invocation that has not delivered its result holds its
result authority alone on the leaves of its destination, which are usable, with the initialization, the content and the absence of pin that they had before its O6. The steps
of the activation, of its callees and of the other contexts are examined; no isolation is supposed. -/
theorem modular_awaited (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h) :
    ∃ os, Holding D₀.table m c D₀ Out₀ [] σ os ∧ Tracked D₀.crew c (records h σ.st) os ∧ ∀ q, σ.Q c = some q → q.phase.User → σ.st.S.stk c = q.calls ++ σ₀.st.S.stk c ∧ Awaited os q σ.st := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  have key : ∀ {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s h s' → ∀ {σ₁ σ : Config (Ctl Θ Empty)}
      {rs : List (Rec Θ Empty)} {os : List (OpenCall Θ)}, s = .running σ₁ → s' = .running σ → Holding D₀.table m c D₀ Out₀ [] σ₁ os → Tracked D₀.crew c rs os →
      (∀ q, σ₁.Q c = some q → q.phase.User → σ₁.st.S.stk c = q.calls ++ σ₀.st.S.stk c ∧ Awaited os q σ₁.st) → Respects (D₀.at []) c h s' → Enrolled D₀.cast P c h →
      ∃ os', Holding D₀.table m c D₀ Out₀ [] σ os' ∧ Tracked D₀.crew c (rs ++ records h σ.st) os' ∧
        ∀ q, σ.Q c = some q → q.phase.User → σ.st.S.stk c = q.calls ++ σ₀.st.S.stk c ∧ Awaited os' q σ.st := by
    intro s s' h hr
    induction hr with
    | nil => intro σ₁ σ rs os e e' hi ht hw _ _; cases e; cases e'; exact ⟨os, hi, by simpa [records] using ht, hw⟩
    | @cons σ₂ a s₁ s₂ h hst hr ih =>
      intro σ₁ σ rs os e e' hi ht hw hR hρ
      cases e
      cases s₁ with
      | stopped σ₃ => obtain ⟨-, rfl⟩ := hr.stopped; cases e'
      | running σ₃ =>
        have hrel : (a.ctx ≠ c → D₀.rely c σ₂.st σ₃.st) ∧ Respects (D₀.at []) c h s₂ := by
          cases hr with
          | nil => exact ⟨fun hc => hR hc _ rfl, trivial⟩
          | cons _ _ => exact hR
        obtain ⟨os₁, hi₁, ht₁⟩ := modular_step hdd rfl h₀.backed hi hst hrel.1 (Enrolled.left (h₁ := [(σ₂, a)]) (h₂ := h) hρ)
        have hw₁ : ∀ q, σ₃.Q c = some q → q.phase.User → σ₃.st.S.stk c = q.calls ++ σ₀.st.S.stk c ∧ Awaited os₁ q σ₃.st := by
          intro q' hq' hu'
          obtain ⟨q, hq⟩ : ∃ q, σ₂.Q c = some q := by
            by_cases hc : a.ctx = c
            · subst hc; cases hst <;> exact ⟨_, by assumption⟩
            · exact ⟨q', by rw [← step_keeps hE hst hc hi.registered]; exact hq'⟩
          have hb : q.phase.Begun := by
            rcases hi.stands q hq with ⟨h, -⟩ | ⟨h | h | h, -⟩
            · exact h.begun
            · rw [h]; exact fun _ h => by cases h
            · rw [h]; exact fun _ h => by cases h
            · rw [h]; exact fun _ h => by cases h
          by_cases hu : q.phase.User
          · obtain ⟨h₁, h₂⟩ := hw q hq hu
            have h₃ := (run_stack hE hdd Ext.empty_keepsFrames (.cons hst (.nil _)) hi.live hi.kernel hq hb h₁ q' hq' hu').2
            exact ⟨h₃, awaited_step hdd h₀.backed hi hi₁ hst ht₁ hq hq' hu hu' h₁ h₃ h₂⟩
          · exfalso
            rcases step_move hE hi.live hst hq hb with ⟨-, hk⟩ | ⟨-, q₂, hmv, hk⟩
            · rw [hk] at hq'; cases hq'; exact hu hu'
            · cases hk q' hq'
              generalize eventOf q σ₂.st.S a = e at hmv
              cases hmv <;> first | exact hu (by assumption) | exact hu'.elim
        obtain ⟨os', hi', ht', hw'⟩ := ih rfl e' hi₁ (.snoc ht ht₁) hw₁ hrel.2 (Enrolled.right (h₁ := [(σ₂, a)]) (h₂ := h) hρ)
        refine ⟨os', hi', ?_, hw'⟩
        subst e'
        have := records_cons (σ := σ₂) (a := a) hr
        rw [show sharedAt (RunState.running σ) = σ.st from rfl] at this
        rw [this]
        rwa [List.append_assoc] at ht'
  refine (key hr rfl rfl h₀.holding .nil (fun q hq _ => ⟨?_, nofun⟩) hR hρ).imp fun os h => ⟨h.1, by simpa using h.2.1, h.2.2⟩
  obtain ⟨q₀, hq₀, -, -, hk, -⟩ := h₀.starts.control
  cases Option.some.inj (hq₀.symm.trans hq)
  unfold Ctl.calls; rw [hk]; rfl

end

end Ern.ControlFlow
