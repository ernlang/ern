import Ern.Corpus.ControlFlowComplete
import Ern.Corpus.ControlFlowDomains

/-!
# Control flow corpus: the wait of B-07 under the interference of the child (test module)

The program is that of `Ern.Corpus.ControlFlowDomains`, after the creation of the child: one alternative initializes `b`, and
the other one waits for the end of the child by C8 (B1.3, B1.4, C8). The permitted interference is the actual end of the child
(C7), at any moment. The wait is not a stop: its continuation is judged, with the read after the resumption (B1.7, B3.6.4).

* `resumed_refused`: without an initialization, no fact domain whose interference admits this end gives a derivation;
* `resumed_derived`: with an initialization after the success of C8, the plan has a derivation under this interference.

These results bear on the local judgment of one context, not on the acceptance of a program. This is a test module: no model
module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- `n` transitions of context 0 without an observation. -/
abbrev mute (n : Nat) : List (Nat × Obs) := List.replicate n (0, .none)

/-- The state after the end of the child (C7). -/
def childEnd (st : Shared) : Shared := (wOut (at4 := []) 1 .term [] st).st

/-- The permitted interference: nothing, or the end of the child while it is live. -/
def mayEnd (_ : Nat) (st st' : Shared) : Prop := st' = st ∨ st.S.Live 1 ∧ st' = childEnd st

/-- After `n` local steps the control waits: its head is legal, covered, and not enabled (B1.3). -/
def Waiting (P : Program Θ₂ WX) (σ : Config (Ctl Θ₂ WX)) : Nat → Prop
  | 0 => match σ.Q 0 with
    | none => False
    | some q => q.phase.User ∧ isDone q = false ∧ (tauStep q).isNone = true ∧ match request P q with
      | some (.core d) => σ.st.L.reg.isEmpty = true ∧ σ.st.L.ar.isEmpty = true ∧ Check 0 d σ.st.S σ.st.V ∧ EndsMet 0 d σ.st ∧
          ¬ Enabled d σ.st ∧ Provided 0 d σ.st.S
      | _ => False
  | n + 1 => match σ.Q 0 with
    | none => False
    | some q => q.phase.User ∧ isDone q = false ∧ (tauStep q).isSome = true ∧ Waiting P (advance P 0 .none σ).2 n

instance decWaiting (P : Program Θ₂ WX) : ∀ (σ : Config (Ctl Θ₂ WX)) (n : Nat), Decidable (Waiting P σ n)
  | σ, 0 => by
    unfold Waiting; split
    · infer_instance
    · refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_))
      split <;> infer_instance
  | σ, n + 1 => by
    haveI := decWaiting P (advance P 0 .none σ).2 n
    unfold Waiting; split <;> infer_instance

/-- A successful operation was enabled (B1.2). -/
theorem succ_enabled {c : Nat} {r : Demand Θ₂} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (h : Succ c r st o w st') : Enabled r st := by
  obtain ⟨-, -, h, -⟩ := h
  refine Classical.byContradiction fun hn => ?_
  cases r with
  | join d =>
    obtain ⟨S, V, L⟩ := st
    obtain ⟨S', V', L'⟩ := st'
    simp only at h
    have : ∀ {o'}, JoinStep S c d o' → o' = .ok S' → JoinEnabled S d := by
      intro o' h e; cases h with
      | ok hl hd => exact hd
      | _ => cases e
    exact hn (this h rfl)
  | mutex o => exact Classical.byCases (fun hp => (mutex_agrees (o := o)).2.1 hp hn _ h) fun hp => by cases ((mutex_agrees (o := o)).2.2 hp _).1 h
  | _ => exact hn trivial

section
variable {P : Program Θ₂ WX}

theorem advance_tau {σ : Config (Ctl Θ₂ WX)} {q q' : Ctl Θ₂ WX} {o : Obs} (hq : σ.Q 0 = some q) (ht : tauStep q = some q') :
    (advance P 0 o σ).2.Q 0 = some q' ∧ (advance P 0 o σ).2.st = σ.st := by
  simp only [advance, hq, ht]; exact ⟨rfl, rfl⟩

/-- Each configuration before the wait has a local step, or it is that of the wait. -/
theorem waiting_at : ∀ {n : Nat} {σ σ' : Config (Ctl Θ₂ WX)}, Waiting P σ n → σ' ∈ along P σ (mute n) →
    Waiting P σ' 0 ∨ ∃ q q', σ'.Q 0 = some q ∧ q.phase.User ∧ isDone q = false ∧ tauStep q = some q' ∧
      (advance P 0 .none σ').2 ∈ along P σ (mute n)
  | 0, σ, σ', h, hm => by
    simp only [mute, List.replicate, along, List.mem_singleton] at hm; subst hm; exact .inl h
  | n + 1, σ, σ', h, hm => by
    unfold Waiting at h
    split at h
    · exact h.elim
    · rename_i q hq
      obtain ⟨hu, hd, ht, h⟩ := h
      simp only [mute, List.replicate_succ, along, List.mem_cons] at hm ⊢
      rcases hm with rfl | hm
      · obtain ⟨q', ht⟩ := Option.isSome_iff_exists.1 ht
        exact .inr ⟨q, q', hq, hu, hd, ht, .inr (along_head P _ _)⟩
      · rcases waiting_at h hm with h | ⟨a, b, h₁, h₂, h₃, h₄, h₅⟩
        · exact .inl h
        · exact .inr ⟨a, b, h₁, h₂, h₃, h₄, .inr h₅⟩

/-- The local steps are the same after the end of the child. -/
theorem waiting_pair {ts : List (Nat × Obs)} : ∀ {n : Nat} {σ σ₁ σ' : Config (Ctl Θ₂ WX)}, Waiting P σ n →
    σ₁.Q 0 = σ.Q 0 → σ₁.st = childEnd σ.st → σ' ∈ along P σ (mute n) →
    ∃ τ ∈ along P σ₁ (mute n ++ ts), τ.Q 0 = σ'.Q 0 ∧ τ.st = childEnd σ'.st
  | 0, σ, σ₁, σ', _, h₁, h₂, hm => by
    simp only [mute, List.replicate, along, List.mem_singleton] at hm; subst hm
    exact ⟨σ₁, along_head _ _ _, h₁, h₂⟩
  | n + 1, σ, σ₁, σ', h, h₁, h₂, hm => by
    unfold Waiting at h
    split at h
    · exact h.elim
    · rename_i q hq
      obtain ⟨-, -, ht, h⟩ := h
      obtain ⟨q', ht⟩ := Option.isSome_iff_exists.1 ht
      simp only [mute, List.replicate_succ, along, List.mem_cons, List.cons_append] at hm ⊢
      rcases hm with rfl | hm
      · exact ⟨σ₁, .inl rfl, h₁, h₂⟩
      · have a := advance_tau (P := P) (o := .none) hq ht
        have b := advance_tau (P := P) (o := .none) (h₁.trans hq) ht
        obtain ⟨τ, h₃, h₄⟩ := waiting_pair (ts := ts) h (b.1.trans a.1.symm) (by rw [b.2, a.2, h₂]) hm
        exact ⟨τ, .inr h₃, h₄⟩

/-- The points before the end of the child, and those of the path after it, form a relation of `derive_complete` under the
interference `mayEnd`. -/
theorem rel_of_wait {σ₀ σ₁ : Config (Ctl Θ₂ WX)} {n : Nat} {ts : List (Nat × Obs)} (hw : Waiting P σ₀ n)
    (h : Firm P σ₁ (mute n ++ ts)) (hq : σ₁.Q 0 = σ₀.Q 0) (hst : σ₁.st = childEnd σ₀.st)
    (hl : ∀ σ ∈ along P σ₁ (mute n ++ ts), ¬ σ.st.S.Live 1) :
    SafeRel P .typed 0 mayEnd (fun q st => OnPath P σ₀ (mute n) q st ∨ OnPath P σ₁ (mute n ++ ts) q st) := by
  have hR := rel_of_path h
  -- a point before the end of the child
  have at_ : ∀ {q st}, OnPath P σ₀ (mute n) q st → q.phase.User ∧ ¬ q.Done ∧
      ((∃ q', tauStep q = some q' ∧ OnPath P σ₀ (mute n) q' st) ∨ tauStep q = none ∧ ∃ d, request P q = some (.core d) ∧
        Legal 0 d st ∧ ¬ Enabled d st ∧ ¬ Fails 0 d st) := by
    rintro q st ⟨σ', hm, hq', rfl⟩
    rcases waiting_at hw hm with h | ⟨a, b, h₁, h₂, h₃, h₄, h₅⟩
    · simp only [Waiting, hq'] at h
      obtain ⟨hu, hd, ht, h⟩ := h
      refine ⟨hu, fun hd' => ?_, .inr ⟨Option.isNone_iff_eq_none.1 ht, ?_⟩⟩
      · rw [isDone_iff.2 hd'] at hd; cases hd
      · split at h
        · rename_i d hr
          obtain ⟨e₁, e₂, h₁, h₂, h₃, h₄⟩ := h
          exact ⟨d, hr, legal_of_checks (by
            rw [show σ'.st.L = ⟨σ'.st.L.reg, σ'.st.L.ar⟩ from rfl, List.isEmpty_iff.1 e₁, List.isEmpty_iff.1 e₂]) h₁ h₂, h₃,
            h₄.not_fails⟩
        · exact h.elim
    · cases hq'.symm.trans h₁
      have hs := advance_tau (P := P) (o := .none) h₁ h₄
      refine ⟨h₂, fun hd' => ?_, .inl ⟨b, h₄, _, h₅, hs⟩⟩
      rw [isDone_iff.2 hd'] at h₃; cases h₃
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro q st (h | h)
    · exact (at_ h).1
    · exact hR.user h
  · rintro q st st' (⟨σ', hm, hq', rfl⟩ | h) (rfl | ⟨hlive, rfl⟩)
    · exact .inl ⟨σ', hm, hq', rfl⟩
    · obtain ⟨τ, h₁, h₂, h₃⟩ := waiting_pair (ts := ts) hw hq hst hm
      exact .inr ⟨τ, h₁, h₂.trans hq', h₃⟩
    · exact .inr h
    · obtain ⟨σ', hm, -, rfl⟩ := h
      exact absurd hlive (hl σ' hm)
  · rintro q q' st (h | h) ht
    · obtain ⟨-, -, ⟨q'', h₁, h₂⟩ | ⟨h₁, -⟩⟩ := at_ h
      · cases ht.symm.trans h₁; exact .inl h₂
      · rw [ht] at h₁; cases h₁
    · exact .inr (hR.tau h ht)
  · rintro q st r o w st' (h | h) hd hr ha hs
    · obtain ⟨-, -, ⟨q'', h₁, -⟩ | ⟨-, d, h₁, -, h₂, -⟩⟩ := at_ h
      · rcases request_head hr with h' | ⟨n, h'⟩
        · rw [h₁] at h'; cases h'.1
        · have hu := (at_ h).1; rw [h'] at hu; exact hu.elim
      · cases hr.symm.trans h₁; exact absurd (succ_enabled hs) h₂
    · exact .inr (hR.op h hd hr ha hs)
  · rintro q st (h | h) hd
    · obtain ⟨-, -, ⟨q'', h₁, -⟩ | ⟨-, d, h₁, h₂, -, h₃⟩⟩ := at_ h
      · exact .inr (.inl ⟨_, h₁⟩)
      · exact .inr (.inr ⟨d, h₁, h₂, h₃⟩)
    · exact hR.moves h hd
  · rintro q st op x alt fail (hq' | hq') hc
    · intro env st' he r hr o w st'' _ hs
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hu, -, h⟩ := at_ hq'
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hc; subst hc
      have hr' : request P (⟨ph, env, pay, (.run (.op op x alt fail)), k, nx⟩ : Ctl Θ₂ WX) = some (.core r) := by
        rw [← hr]; cases ph <;> first | exact hu.elim | rfl
      rcases h with ⟨q'', h₁, -⟩ | ⟨-, d, h₁, -, h₂, -⟩
      · obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 h₁
        · cases h
        · simp [tauCur] at h
      · cases hr'.symm.trans h₁; exact absurd (succ_enabled hs) h₂
    · exact hR.covered hq' hc
  · rintro q st (h | h)
    · suffices hs : ∀ p : Plan Θ₂ WX, ((∃ cl, p = .call cl) ∨ ∃ cl x, p = .launch cl x) → q.cur ≠ .run p from
        ⟨fun cl => hs _ (.inl ⟨cl, rfl⟩), fun cl x => hs _ (.inr ⟨cl, x, rfl⟩)⟩
      intro p hp hc
      obtain ⟨hu, -, ⟨q'', h₁, -⟩ | ⟨-, d, h₁, -, h₂, -⟩⟩ := at_ h
      · obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 h₁ <;> rw [hc] at h <;> rcases hp with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
      · rcases request_user hu h₁ with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
          ⟨_, _, -, -, h⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, -, -, h⟩ | ⟨-, h, -⟩
        iterate 5 rw [hc] at h; rcases hp with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
        · cases h; exact h₂ trivial
        · rw [hc] at h; rcases hp with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
        · cases h; exact h₂ trivial
        · rw [hc] at h; rcases hp with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
    · exact hR.single h

end

/-! ## B-07 -/

/-- The rest of `b07Of` after the creation of the child. -/
def b07Rest (late : Plan Θ₂ WX) : Plan Θ₂ WX :=
  .seq (.cond (.var 2) (.op (.write (.var 1) (.lit (.data [4]))) none .skip .skip)
    (.seq (.op (.join (.var 3)) none .skip .skip) late)) (.op (.readV (.var 1)) (some 4) .skip .skip)

/-- The configuration after the boot and the creation of the child, which is live. -/
def spawned (P : Program Θ₂ WX) : Config (Ctl Θ₂ WX) := from₀ P (mute 6)

/-- The machine reaches this configuration, whose control runs `b07Rest late`. -/
theorem spawned_at {late : Plan Θ₂ WX} (hr : ∀ m : Mach, Runs (b07Of 0 late) m (b07Of 0 late).init (mute 6)) (m : Mach) :
    Run (Step (b07Of 0 late) wExt m) (.running (b07Of 0 late).init) (trace (b07Of 0 late) (b07Of 0 late).init (mute 6))
      (.running (spawned (b07Of 0 late))) ∧ ControlLive (spawned (b07Of 0 late)) :=
  ⟨runs_run (hr m), (run_bootInv (closed_init 0 _) (wExt_lawful m) wExt_keepsBoot (runs_run (hr m)) _ (.inl rfl)).live⟩

/-- The local steps up to the wait, the end of the child, then `n` transitions of context 0. -/
abbrev woken (n : Nat) : List (Nat × Obs) := mute 3 ++ (1, .none) :: mute n

/-- **B-07**. Without an initialization the read is illegal after the resumption, on both machines: the wait keeps its
continuation. No fact domain whose interference admits the end of the child gives a derivation of the plan (B1.7, C8). -/
theorem resumed_refused (m : Mach) (D : Dom Θ₂ WX) (A : D.Fact) (Out : Outs D) (O : List D.Ob)
    (hp : ∀ q, (spawned (b07 0)).Q 0 = some q → D.γ A 0 [] ⟨q.env, q.pay, (spawned (b07 0)).st⟩)
    (he : D.rely 0 (spawned (b07 0)).st (childEnd (spawned (b07 0)).st)) :
    ¬ (Derives D wExt m 0 A (.run (b07Rest .skip)) Out O ∧ Settled D O) := by
  rintro ⟨hj, hd⟩
  have hr : Runs (b07 0) m (spawned (b07 0)) (woken 3) := by cases m <;> decide
  have hbad : Pending (b07 0) wExt (after (b07 0) (spawned (b07 0)) (woken 3)) 0 .reject :=
    ⟨_, .core (.readV 3 1), rfl, rfl, (onlyInit_of_check rfl (by decide) :
      OnlyInitFails (Θ := Θ₂) 0 3 1 (after (b07 0) (spawned (b07 0)) (woken 3)).st).illegal⟩
  have hR : Respects (D.at []) 0 (trace (b07 0) (spawned (b07 0)) (woken 3))
      (.running (after (b07 0) (spawned (b07 0)) (woken 3))) :=
    ⟨fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, fun _ => he, fun h => absurd rfl h,
      fun h => absurd rfl h, fun h => absurd rfl h⟩
  have h₀ : Starts D wExt m 0 A _ Out _ :=
    ⟨⟨O, hj, hd⟩, (spawned_at (late := .skip) (fun m => by cases m <;> decide) m).2, _, rfl, trivial, rfl, rfl, hp _ rfl⟩
  obtain ⟨q, r, hq, hreq, hrej⟩ := id hbad
  have hq' := hq
  cases hq
  exact hrej (derive_requests (fun _ => .inr rfl) (wExt_lawful m) h₀
    (run_local (wExt_lawful m) (runs_run hr) rfl .refl h₀.live h₀.registered hR _ rfl) hq' trivial hreq (by simp) (fun h => by subst h; cases (finish_end hreq).1)).1

/-- **B-07**, contrast. With an initialization after the success of C8, the plan has a derivation from the same point under the
interference `mayEnd`, with nothing left to discharge. It covers the wait, the end of the child at any moment and the read
after the resumption. -/
theorem resumed_derived :
    ∃ (A : (Dom.all (Θ := Θ₂) (X := WX) mayEnd fun _ _ _ _ _ => True).Fact) (Out : Outs _),
      (∀ q, (spawned (b07Init 0)).Q 0 = some q → A [] ⟨q.env, q.pay, (spawned (b07Init 0)).st⟩) ∧
      Derives (Dom.all mayEnd fun _ _ _ _ _ => True) wExt .typed 0 A
        (.run (b07Rest (.op (.write (.var 1) (.lit (.data [4]))) none .skip .skip))) Out [] ∧
      ∀ w, Out (some w) = none := by
  have hR := rel_of_wait (P := b07Init 0) (σ₀ := spawned (b07Init 0)) (σ₁ := after (b07Init 0) (spawned (b07Init 0)) [(1, .none)])
    (n := 3) (ts := mute 4 ++ [(0, .content [4])]) (by decide) (by decide) rfl rfl (by decide)
  obtain ⟨Out, h₁, h₂, -⟩ := derive_complete hR wExt (fun _ _ _ _ _ => True) (b07Rest _)
    ⟨_, _, .inl ⟨_, along_head _ _ _, rfl, rfl⟩, rfl, rfl⟩
  exact ⟨_, Out, fun q hq => ⟨q, .inl ⟨_, along_head _ _ _, hq, rfl⟩, by cases hq; rfl, rfl, rfl, by cases hq; trivial,
    by cases hq; rfl⟩, h₁, h₂⟩

end Ern.Corpus.ControlFlow
