import Ern.ControlFlow.Resumed

/-!
# The result authorities in the accepted programs with several contexts (B4.6.1–3; B4-O18; B8.2.2)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B4.6, B7.1, B8.2.2. For each context of an accepted program, each open invocation, at any depth, and each interleaving:

* `concurrent_results`: before its final O4, the destination is as before the O6; after it, as this O4 has left it;
* `concurrent_spares`: the plan of the invocation makes no use of the result authority, explicit or implicit;
* `concurrent_returns`: the O7 ends the result authority, and keeps the contents and the anchors of what survives of the destination.

Between its fresh O1 and the O6, the result authority is one of those of the protocol of the site (`SiteInv`, `site_run`), for every interleaving too. No result here supposes the isolation of the call, nor the success of its O4 or of its O7.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {m : Mach} {P : Program Θ Empty}

/-- An end of a frame substitutes the anchors of every place (S1 §73.4–5). -/
theorem pops_anchors {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hd : d.Pops) (hs : Succ c d st o w st') (q : Nat) : Reanchored d st.S st'.S q := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have key : st'.S.D = (exitEff (st.S.view c)).D → Reanchored d st.S st'.S q := fun e => by
    unfold Reanchored
    rw [ite_eq_left hd, e]
    refine List.map_congr_left fun x _ => ?_
    unfold firstSurv
    exact congrArg (fun p => ((x :: st.S.flat.ancs x).find? p).getD x) (funext fun z => decide_eq_decide.2 (pops_active hd hs z).symm)
  cases d with
  | bootExit | exit | finish => exact key (by rw [hS]; rfl)
  | _ => exact hd.elim

section
variable {N : Concert Θ Empty} {D : Roster → Dom Θ Empty} {σ σ' : Config (Ctl Θ Empty)} {h : Trail Θ} {c : Nat} {q : Ctl Θ Empty}

/-- **The results of the open invocations on every prefix** (B4.6.2–3; B4-O18; B7.1; B8.2.2), whatever the interleaving: an invocation that has not done its final O4 holds its result authority alone, on a destination that is as before its O6; one that has done it holds it still, and the destination has the initialization, the contents and the anchors that this O4 has given,
up to the substitutions that the ends of the frames of others make. -/
theorem concurrent_results (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hq : σ.Q c = some q) (hu : q.phase.User) :
    ∃ (ρ : Roster) (rs₁ rs : List (Rec Θ Empty)) (os : List (OpenCall Θ)) (base : List Nat), (∀ c, Enrolled ρ P c h) ∧ records h σ.st = rs₁ ++ rs ∧ Modular (D ρ).table P c rs σ q os ∧ σ.st.S.stk c = q.calls ++ base ∧ Awaited os q σ.st ∧ Remitted c os q σ.st := by
  obtain ⟨ρ, rs₁, rs, D₀, Out₀, os, hρ, he, hv, hf⟩ := concurrent_follower hS hr hq hu
  obtain ⟨base, hb⟩ := hf.results
  obtain ⟨h₁, h₂, h₃⟩ := hb q hq hu
  exact ⟨ρ, rs₁, rs, os, base, hρ, he, holding_modular hf.follows hv (.inr ⟨_, rfl⟩) hf.holding hf.tracked hq hu, h₁, h₂, h₃⟩

/-- **The result authority is not used** (B4.6.2), in each context: each operation that the plan of the current invocation asks for, its calls, its launches and the ends of its scopes included, is disciplined for it, with the routes that the judgment declares. Neither its exercise, direct or by a chain of holders, nor a derivation, a release, an installation, a yield, nor
an attachment to it as an anchor is among its declared effects. -/
theorem concurrent_spares (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hq : σ.Q c = some q) (hu : q.phase.User) {k : Ask Θ Empty} (hk : q.cur.ask P q.env = some k) :
    ∃ (ρ : Roster) (rs₁ rs : List (Rec Θ Empty)) (os : List (OpenCall Θ)), records h σ.st = rs₁ ++ rs ∧ Modular (D ρ).table P c rs σ q os ∧ ∀ x ∈ os.head?, ∀ d ∈ x.1.args.dest, ∃ Rs, Disciplined d.1 (σ.st.S.view c) q.env k Rs := by
  obtain ⟨ρ, rs₁, rs, D₀, Out₀, os, -, he, hv, hf⟩ := concurrent_follower hS hr hq hu
  refine ⟨ρ, rs₁, rs, os, he, holding_modular hf.follows hv (.inr ⟨_, rfl⟩) hf.holding hf.tracked hq hu, fun x hx d hd => ?_⟩
  rcases hf.holding.stands q hq with ⟨-, hg⟩ | ⟨h | h | h, -⟩
  · cases os with
    | nil => cases hx
    | cons y os => cases hx; exact stands_heeds hv hg hk hd
  all_goals rw [h] at hu; exact hu.elim

/-- **The end of a call that has delivered its result** (B4.6.1, steps 4 and 5; B4.6.2–3; B4-O18), in each context of an accepted program: up to its O7, the result authority `d.1` holds the destination `d.2`, as its final O4 has left it, whatever the others have done; the O7 ends it; each leaf of the destination that survives has the same initialization, and the same content
if it is ordinary; and the anchors of each surviving part are those that the O4 has given, up to their substitutions. What the destination owes to the caller, its survival included, is in the relation of the outcome (`concurrent_resumes`). -/
theorem concurrent_returns (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step P (Ext.empty Θ) m σ (.op c (.core .exit) o ls n) (.running σ'))
    {I : Invocation} {k : List (Kont Θ Empty)} (hq : σ.Q c = some q) (hk : q.kont = .frame I :: k) (hI : I.sent = true) :
    ∃ (ρ : Roster) (rs₁ rs : List (Rec Θ Empty)) (e : Engaged Θ Empty) (h' : Past Θ Empty) (os : List (OpenCall Θ)), records h σ.st = rs₁ ++ rs ∧ Modular (D ρ).table P c rs σ q ((e, h') :: os) ∧ I.frame = e.frame ∧ (D ρ).pacts I.fn = some e.pact ∧
      ∀ d ∈ e.args.dest, Delivered Θ c (e, h') d σ.st ∧ ¬ σ'.st.S.flat.Active d.1 ∧ ∃ r₀ ∈ h'.getLast?, (∃ a p o, r₀ = Rec.of c (.transfer a p d.1 d.2) o r₀.pre r₀.post) ∧
        (∀ l ∈ region r₀.post.S d.2, σ'.st.S.flat.Usable l → σ'.st.S.I l = .init ∧ (Ordinary Θ l → σ'.st.V l = r₀.post.V l)) ∧
        ∀ r, partOf r₀.post.S.P r d.2 → σ'.st.S.flat.Usable r → Reseated r₀.post σ'.st r := by
  have hu := exit_user hs hq
  obtain ⟨ρ, rs₁, rs, os, base, -, he, hm, hstk, -, hrem⟩ := concurrent_results hS hr hq hu
  have hc := hm.contracts
  have hfr := hm.frames
  rw [hk] at hc
  unfold Ctl.calls at hfr
  rw [hk] at hfr
  cases os with
  | nil => cases hfr
  | cons x os =>
    obtain ⟨e, h'⟩ := x
    have hef : e.frame = I.frame := (List.cons.inj hfr).1
    refine ⟨ρ, rs₁, rs, e, h', os, he, hm, hef.symm, hc.1.2.1, fun d hd => ?_⟩
    have hdel := hrem I (by rw [hk]; exact .head _) hI (e, h') (.head _) hef d hd
    obtain ⟨w, hsu⟩ := step_succ hs
    have hP := (hS.accepted fun _ => none).formed
    have hkn : KInvCA σ.st.S := run_kInvCA (Ext.empty_lawful m) hP.disjoint hr (init_contentInv hP).1.kernel
    have hkn' : KInvCA σ'.st.S := lrun_kInvCA hP.disjoint (succ_trace hsu).restricted.run hkn
    obtain ⟨h₀, r₀, a, p, o₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀⟩ := id hdel
    have htop : (σ.st.S.view c).top = e.frame := SC.view_top (rest := (framesOf k).map (·.frame) ++ base) (by rw [hstk]; unfold Ctl.calls; rw [hk, hef]; rfl)
    refine ⟨hdel, exit_ends_result hkn hsu htop g₈, r₀, by rw [show h' = h₀ ++ [r₀] from g₁, List.getLast?_append]; rfl, ⟨a, p, o₀, g₂⟩, fun l hl hul => ?_, fun r hr' hur => ?_⟩
    · obtain ⟨u₁, u₂, u₃, -⟩ := g₉ l hl
      have hl' : l ∈ region σ.st.S d.2 := by show l ∈ footprint σ.st.S.P d.2; rw [g₆.region_eq g₅]; exact hl
      obtain ⟨hlt, hlf, -⟩ := mem_footprint.1 hl'
      obtain ⟨v₁, v₂, -⟩ := untouched_step hkn hsu hlt hlf hul id
      exact ⟨v₁.trans (u₂.trans (g₇ l hl)), fun ho => (v₂ ho).trans (u₃ ho)⟩
    · obtain ⟨u₁, u₂⟩ := g₁₀ r hr'
      exact u₂.trans g₃ u₁ g₄ (fun z hz => active_before hsu hz) ((pops_anchors (d := (.exit : Demand Θ)) trivial hsu r).reseated hkn' hur)

end

end Ern.ControlFlow
