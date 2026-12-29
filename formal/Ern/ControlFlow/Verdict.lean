import Ern.ControlFlow.Complete
import Ern.ControlFlow.Entrance

/-!
# From the computed verdict to the executions of the program (B1.7, B1.8, B3.6.5, B3.6.6)

* `Contracted`: the contracts under which the verdict of a source is used;
* `verdict_accepted`: a source that `judge` accepts gives an accepted program, that of its designated plan after the fixed prefix;
* `verdict_typed`, `verdict_raw`: no demand of an execution of this program is rejected, and none of its O14 fails.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {P : Program Θ Empty} {R : Ctl Θ Empty → Shared → Prop}

/-- A control with a local step into a safe relation can be added to it. -/
theorem SafeRel.before_tau (hR : SafeRel P .typed 0 (fun _ s s' => s' = s) R) {q₀ q₁ : Ctl Θ Empty} {st₀ : Shared} (ht : tauStep q₀ = some q₁)
    (h : R q₁ st₀) : SafeRel P .typed 0 (fun _ s s' => s' = s) fun q st => R q st ∨ q = q₀ ∧ st = st₀ where
  user := by
    rintro q st (h | ⟨rfl, rfl⟩)
    · exact hR.user h
    · exact (tauStep_iff.1 ht).1
  env h e := e ▸ h
  tau := by
    rintro q q' st (h | ⟨rfl, rfl⟩) ht'
    · exact .inl (hR.tau h ht')
    · rw [ht] at ht'; cases ht'; exact .inl h
  op := by
    rintro q st r o w st' (h | ⟨rfl, rfl⟩) hd hr ho hs
    · exact .inl (hR.op h hd hr ho hs)
    · rw [request_of_tau ht] at hr; cases hr
  moves := by
    rintro q st (h | ⟨rfl, rfl⟩) hd
    · exact hR.moves h hd
    · exact .inr (.inl ⟨_, ht⟩)
  covered := by
    rintro q st h x a f (h' | ⟨rfl, rfl⟩) hc
    · exact hR.covered h' hc
    · obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 ht <;> rw [hc] at h <;> cases h
  single := by
    rintro q st (h | ⟨rfl, rfl⟩)
    · exact hR.single h
    · constructor
      · intro cl hc
        obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 ht <;> rw [hc] at h <;> cases h
      · intro cl x hc
        obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 ht <;> rw [hc] at h <;> cases h

/-- So can a control whose head demand is legal, covered and without failure, and whose successes are in the relation. -/
theorem SafeRel.before_op (hR : SafeRel P .typed 0 (fun _ s s' => s' = s) R) {q₀ : Ctl Θ Empty} {st₀ : Shared} {r₀ : Demand Θ} (hu : q₀.phase.User)
    (hr₀ : request P q₀ = some (.core r₀)) (hl : Legal 0 r₀ st₀) (hf : ¬ Fails 0 r₀ st₀)
    (hs₀ : ∀ o w st', Succ 0 r₀ st₀ o w st' → R (resumeDone P q₀ w.1 w.2) st')
    (hc₀ : ∀ {h x alt fail}, q₀.cur = .run (.op h x alt fail) → NoUncoveredAt .typed 0 (fun env s => env = q₀.env ∧ s = st₀) h)
    (hcl : (∀ cl, q₀.cur ≠ .run (.call cl)) ∧ ∀ cl x, q₀.cur ≠ .run (.launch cl x)) :
    SafeRel P .typed 0 (fun _ s s' => s' = s) fun q st => R q st ∨ q = q₀ ∧ st = st₀ where
  user := by
    rintro q st (h | ⟨rfl, rfl⟩)
    · exact hR.user h
    · exact hu
  env h e := e ▸ h
  tau := by
    rintro q q' st (h | ⟨rfl, rfl⟩) ht'
    · exact .inl (hR.tau h ht')
    · rw [request_of_tau ht'] at hr₀; cases hr₀
  op := by
    rintro q st r o w st' (h | ⟨rfl, rfl⟩) hd hr ho hs
    · exact .inl (hR.op h hd hr ho hs)
    · rw [hr₀] at hr; cases hr; exact .inl (hs₀ o w st' hs)
  moves := by
    rintro q st (h | ⟨rfl, rfl⟩) hd
    · exact hR.moves h hd
    · exact .inr (.inr ⟨_, hr₀, hl, hf⟩)
  covered := by
    rintro q st h x a f (h' | ⟨rfl, rfl⟩) hc
    · exact hR.covered h' hc
    · exact hc₀ hc
  single := by
    rintro q st (h | ⟨rfl, rfl⟩)
    · exact hR.single h
    · exact hcl

end

section
variable {Θ : Contracts} {Γ : Decls} {G : Rules} {b d : Plan Θ Empty} {R : Reserve} {s : LocalShape} {env : Env} {a v cap n : Nat}
  {nm : List (NKey × Nat × Nat)}

/-- An accepted verdict is that of the designated plan (B3.1.1, B3.6.5). -/
theorem judge_static (hv : judge Γ G n b = some (.ok [])) : ∃ d, designate Γ n b = some (.ok d) ∧ Designated Γ b d ∧ Static Γ (G.on Γ d) d := by
  unfold judge at hv
  split at hv
  · rename_i d hd
    obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.1 hv
    cases e
    exact ⟨d, hd, ((designate_iff hd).1 d).1 rfl, (Plan.check_iff hl).1 rfl⟩
  · cases hv
  · cases hv

/-- The contracts of the program of a designated plan `d` (B1.1.6, B1.6, B2.1.4, B3.6.1): the formation of the program, the declared entry of the
frame, what the judgment reads of the contracts by type, a provider with room for `cap` places, and the contracts of identity on the
executions from the start of the plan. None of them bears on the legality of a demand, on its success or on progress. -/
structure Contracted (Γ : Decls) (G : Rules) (d : Plan Θ Empty) (R : Reserve) (s : LocalShape) (env : Env) (a v : Nat) (nm : List (NKey × Nat × Nat))
    (cap : Nat) : Prop where
  init : InitContract (framed s env a R.prov v d)
  declared : Declared Γ (G.on Γ d) d R s env a v nm
  declares : (G.on Γ d).Declares Θ d
  capacity : Capacity Θ.ks.toK R cap
  grants : Grants Γ (G.on Γ d) d (framed s env a R.prov v d) (framedStart s env a R.prov v d)

theorem Contracted.backs (hc : Contracted Γ G d R s env a v nm cap) (hp : d.peak ≤ cap) :
    Backs Γ (G.on Γ d) d (framed s env a R.prov v d) R cap (framedStart s env a R.prov v d) :=
  ⟨hc.declares, hc.init.disjoint, hc.capacity, hp, hc.grants, rfl⟩

/-- What an accepted verdict gives on the start of its designated plan (B3.6.5, B3.6.6): the static judgment, the contracts of its executions
and the represented entry. -/
theorem Contracted.premises (hv : judge Γ G n b = some (.ok [])) (hd : designate Γ n b = some (.ok d)) (hf : b.Formed [] false) (ht : b.Tidy R)
    (hp : b.peak ≤ cap) (hc : Contracted Γ G d R s env a v nm cap) : Static Γ (G.on Γ d) d ∧
      Backs Γ (G.on Γ d) d (framed s env a R.prov v d) R cap (framedStart s env a R.prov v d) ∧
      Entered Γ (G.on Γ d) d R 1 (framedStart (Θ := Θ) s env a R.prov v d) ⟨.entry, env, none, .run d, [], 0⟩ := by
  obtain ⟨d', hd', hds, hj⟩ := judge_static hv
  rw [hd] at hd'; cases hd'
  exact ⟨hj, hc.backs (by rw [designated_peak hds]; exact hp), hc.declared.entered hc.init (designated_formed hds hf) (designated_tidy hds ht)⟩

/-- The program of a judged plan is accepted (B1.7). -/
theorem static_accepted (hj : Static Γ (G.on Γ d) d) (hcf : d.CallFree) (hf : d.Formed [] false) (ht : d.Tidy R) (hp : d.peak ≤ cap)
    (hc : Contracted Γ G d R s env a v nm cap) (Duty : Nat → Empty → List LVal → Shared → Out Θ Empty → Prop) :
    SafeAccepted (Dom.all (fun _ s s' => s' = s) Duty) (.empty Θ) .typed (framed s env a R.prov v d) := by
  have hD := hc.declared
  have hi := hD.inv₁ hc.init
  have hb := hc.backs hp
  have h₀ := hD.entered hc.init hf ht
  have hw := hD.write_legal hi
  have h₁ := safeRel_of_static hj hb h₀
  have h₂ := h₁.before_tau (q₀ := ⟨.entry, env, none, .run .skip, [.seq d], 0⟩) (st₀ := framed₂ Θ s a R.prov v) rfl
    ⟨[], _, .nil _, rfl, rfl, trivial⟩
  have h₃ := h₂.before_op (q₀ := ⟨.entry, env, none, .run (.op (.write (.lit (.desig a R.prov)) (.lit (.data [v]))) none .skip .skip), [.seq d], 0⟩)
    (st₀ := framed₁ Θ s) (r₀ := .write a R.prov [v]) trivial rfl hw id (fun o w st' hs => by
      obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
      cases (show o = .none from hs.1)
      exact .inr ⟨rfl, rfl⟩) (fun h => by
      cases h; exact Head.Basic.covered (h := .write (.lit (.desig a R.prov)) (.lit (.data [v]))) trivial _) ⟨fun _ => nofun, fun _ _ => nofun⟩
  have h₄ := h₃.before_tau (q₀ := ⟨.entry, env, none, .run (framed s env a R.prov v d).entry, [], 0⟩) (st₀ := framed₁ Θ s) rfl (.inr ⟨rfl, rfl⟩)
  refine SafeAccepted.of_rel rfl (Program.sited_alone (P := framed s env a R.prov v d) rfl ⟨⟨trivial, trivial⟩, hcf⟩) h₄ _ _ hc.init ⟨_, _, .inr ⟨rfl, rfl⟩, rfl, rfl⟩
    (B := fun _ _ pt => pt = ⟨fun _ => none, none, (framed s env a R.prov v d).initShared⟩) ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rintro n pt st' rfl rfl; rfl
  · intro n src rg md h; cases h
  · rintro pt rfl
    refine ⟨hD.enter_legal, fun o w st' hs => ?_⟩
    obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
    cases (show o = .none from hs.1)
    exact ⟨_, .inr ⟨rfl, rfl⟩, rfl, rfl, rfl, trivial, rfl⟩
  · rintro pt ⟨q, hq, hcur, -, -, hk, -⟩
    have hk : q.kont = [] := by
      cases hq' : q.kont with
      | nil => rfl
      | cons => rw [hq'] at hk; exact hk.elim
    rcases hq with ((hq | ⟨rfl, -⟩) | ⟨rfl, -⟩) | ⟨rfl, -⟩
    · exact attains_exit hj hb h₀ hq ⟨hcur, hk⟩
    · cases hk
    · cases hk
    · cases hcur

/-- **The verdict accepts the program** (B1.7, B3.1.1, B3.6.6): if the computed verdict of the source `b` is an acceptance, the program of its
designated plan, after the fixed prefix that initializes the provider, has the third judgment. The formation, the hygiene and the bound are those of
the source. -/
theorem verdict_accepted (hv : judge Γ G n b = some (.ok [])) (hd : designate Γ n b = some (.ok d)) (hf : b.Formed [] false) (ht : b.Tidy R)
    (hp : b.peak ≤ cap) (hc : Contracted Γ G d R s env a v nm cap) (Duty : Nat → Empty → List LVal → Shared → Out Θ Empty → Prop) :
    SafeAccepted (Dom.all (fun _ s s' => s' = s) Duty) (.empty Θ) .typed (framed s env a R.prov v d) := by
  obtain ⟨d', hd', h, hj⟩ := judge_static hv
  rw [hd] at hd'; cases hd'
  exact static_accepted hj (designated_callFree h).2 (designated_formed h hf) (designated_tidy h ht) (by rw [designated_peak h]; exact hp) hc Duty

/-- A step of a configuration with one control, whose request neither creates nor ends a context. -/
theorem lone_step {P : Program Θ Empty} {m : Mach} {q : Ctl Θ Empty} {st : Shared} {a : Act Θ Empty} {σ : Config (Ctl Θ Empty)}
    (hu : q.phase ≠ .returned) (hs₀ : ∀ d, request P q = some (.core d) → d.Stays) (h : Step P (.empty Θ) m (lone q st) a (.running σ)) :
    (∃ q', tauStep q = some q' ∧ σ = lone q' st) ∨
      ∃ r o w st', request P q = some (.core r) ∧ Succ 0 r st o w st' ∧ σ = lone (resumeDone P q w.1 w.2) st' := by
  have own : ∀ {c q₁}, (lone q st).Q c = some q₁ → c = 0 ∧ q₁ = q := fun {c q₁} h => by
    simp only [lone] at h; split at h
    · rename_i hc; cases h; exact ⟨hc, rfl⟩
    · cases h
  cases h with
  | tau hq ht => obtain ⟨rfl, rfl⟩ := own hq; exact .inl ⟨_, ht, lone_next⟩
  | @op c q₀ r o out hq hr ho hs =>
    obtain ⟨rfl, rfl⟩ := own hq
    cases r with
    | ext x => exact x.elim
    | core r =>
      obtain ⟨w, hs, h₁, -, h₂, h₃⟩ := hs
      have hst := hs₀ r hr
      exact .inr ⟨r, o, w, out.st, hr, hs, by rw [h₁, brings_core hr hst h₂, h₃, hst.retires]; exact lone_next⟩
  | @failed _ _ x => exact x.elim
  | complete hq hp => obtain ⟨-, rfl⟩ := own hq; exact absurd hp hu

/-- **No rejected demand and no failed O14 on the executions of an accepted source** (B1.2, B2.1.4, B3.6.6): on every prefix of the typed
machine from the initial configuration, each demand of the program is legal, its boundary clause included, and no O14 is refused. Neither the
success of a demand nor progress is assumed. -/
theorem verdict_run (hv : judge Γ G n b = some (.ok [])) (hd : designate Γ n b = some (.ok d)) (hf : b.Formed [] false) (ht : b.Tidy R)
    (hp : b.peak ≤ cap) (hc : Contracted Γ G d R s env a v nm cap) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step (framed s env a R.prov v d) (.empty Θ) .typed) (.running (framed s env a R.prov v d).init) h (.running σ)) {c : Nat} :
    ¬ Pending (framed s env a R.prov v d) (.empty Θ) σ c .reject ∧
      ∀ q r, σ.Q c = some q → request (framed s env a R.prov v d) q = some (.core r) → Legal c r σ.st ∧ ¬ Fails c r σ.st := by
  obtain ⟨hj, hb, h₀⟩ := hc.premises hv hd hf ht hp
  have hD := hc.declared
  have hi := hD.inv₁ hc.init
  let P := framed s env a R.prov v d
  let q₁ : Ctl Θ Empty := ⟨.entry, env, none, .run P.entry, [], 0⟩
  let q₂ : Ctl Θ Empty := ⟨.entry, env, none, .run (.op (.write (.lit (.desig a R.prov)) (.lit (.data [v]))) none .skip .skip), [.seq d], 0⟩
  let q₃ : Ctl Θ Empty := ⟨.entry, env, none, .run .skip, [.seq d], 0⟩
  have key := Run.invariant (Step := Step P (.empty Θ) .typed) (Inv := fun σ => σ = P.init ∨ σ = lone q₁ (framed₁ Θ s) ∨ σ = lone q₂ (framed₁ Θ s) ∨
    σ = lone q₃ (framed₂ Θ s a R.prov v) ∨ ∃ h, Run (Step P (.empty Θ) .typed) (.running (framedStart s env a R.prov v d)) h (.running σ)) ?_ hr ?_
  · have legal : ∀ {q : Ctl Θ Empty} {st r₀}, request P q = some (.core r₀) → Legal 0 r₀ st → ¬ Fails 0 r₀ st → ∀ {c}, ¬ Pending P (.empty Θ) (lone q st) c .reject ∧
        ∀ q' r, (lone q st).Q c = some q' → request P q' = some (.core r) → Legal c r st ∧ ¬ Fails c r st := by
      intro q st r₀ hr₀ hl hfl c
      have own : ∀ {q₁}, (lone q st).Q c = some q₁ → c = 0 ∧ q₁ = q := fun {q₁} h => by
        simp only [lone] at h; split at h
        · rename_i hc; cases h; exact ⟨hc, rfl⟩
        · cases h
      refine ⟨?_, fun q' r hq hr => ?_⟩
      · rintro ⟨q', r, hq, hr, hrej⟩
        obtain ⟨rfl, rfl⟩ := own hq
        rw [hr₀] at hr; cases hr; exact hrej hl
      · obtain ⟨rfl, rfl⟩ := own hq
        rw [hr₀] at hr; cases hr; exact ⟨hl, hfl⟩
    have still : ∀ {q : Ctl Θ Empty} {st}, request P q = none → ∀ {c}, ¬ Pending P (.empty Θ) (lone q st) c .reject ∧
        ∀ q' r, (lone q st).Q c = some q' → request P q' = some (.core r) → Legal c r st ∧ ¬ Fails c r st := by
      intro q st hr₀ c
      have own : ∀ {q₁}, (lone q st).Q c = some q₁ → q₁ = q := fun {q₁} h => by
        simp only [lone] at h; split at h <;> cases h; rfl
      refine ⟨?_, fun q' r hq hr => ?_⟩
      · rintro ⟨q', r, hq, hr, -⟩; cases own hq; rw [hr₀] at hr; cases hr
      · cases own hq; rw [hr₀] at hr; cases hr
    rcases key.2 σ (.inl rfl) with rfl | rfl | rfl | rfl | ⟨h, hr⟩
    · exact legal (q := bootCtl) rfl hD.enter_legal id
    · exact still rfl
    · exact legal rfl (hD.write_legal hi) id
    · exact still rfl
    · exact judged_run hj hb h₀ hr
  · rintro σ a' σ' hI (hs | hs)
    · rcases hI with rfl | rfl | rfl | rfl | ⟨h, hr⟩
      · rcases lone_step (q := bootCtl) (by nofun) (fun _ h => by cases h; trivial) hs with ⟨_, ht, -⟩ | ⟨r, o, w, st', hr, hs, rfl⟩
        · cases ht
        · cases hr
          obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
          cases (show o = .none from hs.1)
          exact .inr (.inl rfl)
      · rcases lone_step (by nofun) (fun _ h => by cases h <;> trivial) hs with ⟨_, ht, rfl⟩ | ⟨r, o, w, st', hr, hs, rfl⟩
        · cases ht; exact .inr (.inr (.inl rfl))
        · cases hr
      · rcases lone_step (by nofun) (fun _ h => by cases h <;> trivial) hs with ⟨_, ht, rfl⟩ | ⟨r, o, w, st', hr, hs, rfl⟩
        · cases ht
        · cases hr
          obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
          cases (show o = .none from hs.1)
          exact .inr (.inr (.inr (.inl rfl)))
      · rcases lone_step (by nofun) (fun _ h => by cases h <;> trivial) hs with ⟨_, ht, rfl⟩ | ⟨r, o, w, st', hr, hs, rfl⟩
        · cases ht; exact .inr (.inr (.inr (.inr ⟨[], .nil _⟩)))
        · cases hr
      · exact .inr (.inr (.inr (.inr ⟨_, hr.append (.cons hs (.nil _))⟩)))
    · cases hs <;> exact hI
  · rintro σ (hs | hs) <;> cases hs
    exact .inl rfl

/-- **On `D(P)`** (B1.8, B3.6.6): the pre-executions of the typed machine under the contracts of the entry, with their prefixes, their cuts
and their infinite elements. No cut has a rejected demand; each demand at a cut is legal, and no O14 of it fails; each end that a demand
announces is admissible (B2.3.2, B3.7.3). -/
theorem verdict_typed (hv : judge Γ G n b = some (.ok [])) (hd : designate Γ n b = some (.ok d)) (hf : b.Formed [] false) (ht : b.Tidy R)
    (hp : b.peak ≤ cap) (hc : Contracted Γ G d R s env a v nm cap) {t : Trace Θ Empty} (hT : TypedPre (framed s env a R.prov v d) (.empty Θ) t) :
    (∀ c, ¬ t.Demand (framed s env a R.prov v d) (.empty Θ) c .reject) ∧
      ∀ h σ c q r, t.Cut h (.running σ) → σ.Q c = some q → request (framed s env a R.prov v d) q = some (.core r) →
        Legal c r σ.st ∧ ¬ Fails c r σ.st ∧
          match r with
          | .endV p => EndsOK c r σ.st (.endV p)
          | .free p _ => EndsOK c r σ.st (.free p)
          | .bootExit => EndsOK c r σ.st .exit
          | .release x => Θ.EndAdmissible ⟨c, σ.st⟩ (carrier σ.st x) (.release x)
          | _ => True := by
  refine ⟨fun c hdm => ?_, fun h σ c q r hcut hq hr => ?_⟩
  · obtain ⟨h, σ, hcut, hrej⟩ := hdm
    exact (verdict_run hv hd hf ht hp hc (hT.cut hcut).2).1 hrej
  · obtain ⟨h₁, h₂⟩ := (verdict_run hv hd hf ht hp hc (hT.cut hcut).2).2 q r hq hr
    refine ⟨h₁, h₂, ?_⟩
    have := h₁.2.2
    cases r <;> first | exact this | trivial

/-- **On `PreExec_0(P)`, for a program whose leaves are all ordinary** (B1.8): every raw pre-execution is in `D(P)`, so the same holds of
it. A program with an Atomic leaf is excluded, an ordinary access to such a leaf included. -/
theorem verdict_raw (ho : ∀ l, Ordinary Θ l) (hv : judge Γ G n b = some (.ok [])) (hd : designate Γ n b = some (.ok d)) (hf : b.Formed [] false)
    (ht : b.Tidy R) (hp : b.peak ≤ cap) (hc : Contracted Γ G d R s env a v nm cap) {t : Trace Θ Empty}
    (hT : PreExec₀ (framed s env a R.prov v d) (.empty Θ) t) :
    (∀ c, ¬ t.Demand (framed s env a R.prov v d) (.empty Θ) c .reject) ∧
      ∀ h σ c q r, t.Cut h (.running σ) → σ.Q c = some q → request (framed s env a R.prov v d) q = some (.core r) →
        Legal c r σ.st ∧ ¬ Fails c r σ.st :=
  let h := verdict_typed hv hd hf ht hp hc (hT.typed_of_ordinary hc.init ho)
  ⟨h.1, fun h' σ c q r h₁ h₂ h₃ => let h := h.2 h' σ c q r h₁ h₂ h₃; ⟨h.1, h.2.1⟩⟩

end

end Ern.ControlFlow
