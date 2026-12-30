import Ern.ControlFlow.Itinerary

/-!
# What a created context has received, up to its last use (B7.2.2; B7.2.3; B7.6; S2 C45)

* `needs_kept`: the threshold of each entry need does not decrease under the steps of the others only (R1-A.1). It says nothing of the provider, and gives no order;
* `acquired_yielded`: a parameter without anchor at the creation is, for the created context, an authority without derivative nor anchor (R1-A.2);
* `promised_own`, `promised_foreign`, `promised_end`: it stays so as long as the context does not engage it itself, whatever the others do, so the promised O3 is legal at its place (S1 §62.1–5). The C7 has other conditions, and is not concerned.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **An entry need stays satisfied under the steps of the others** (B7.2.2; S2 C45, L1): along an encapsulated extension of the initial trace in which every requester differs from `c`. The own steps of `c` are not covered: they are verified where they are. -/
theorem needs_kept {statics : Statics} {c l : Nat} {m : Mode} (hdd : DDSound Θ.ks.toK) (hst : StaticsOK statics) {ls lbls : List Label} {s s' : SC × SyncReg × ArenaReg} (h₀ : EncapsulatedTrace Θ.pm Θ.ks Θ.L (SC.ofS3 (S3.init statics), [], []) ls s)
    (h : EncapsulatedTrace Θ.pm Θ.ks Θ.L s lbls s') (hc : ∀ x ∈ lbls, x.requester ≠ c) (hn : Access.Allows (cap s.1 s.2.1 c l) m) : Access.Allows (cap s'.1 s'.2.1 c l) m := by
  have hr := foreign_rank_trace (l := l) (c := c) hdd hst h h₀ hc
  have key : ∀ (x y : Option Mode), Access.Allows x m → capRank x ≤ capRank y → Access.Allows y m := by
    intro x y
    rcases x with _ | x <;> rcases y with _ | y <;> (try cases x) <;> (try cases y) <;> cases m <;> simp [Access.Allows, OptP, capRank, Mode.le]
  exact key _ _ hn hr

section
variable {st st' : Shared} {a c e f n t p : Nat} {m : Mode} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)}

/-- **A yielded authority on which nothing depends is received as such** (B7.2.3; S2 C4.4): held by the initial frame of the created context, with the same mode and leaves, without derivative nor anchor. A dependency from before the creation would still be there: this is why R1-A.2 excludes it whenever it is from. -/
theorem acquired_yielded (hk : KInvCA st.S) (hs : Succ c (.launch ps s vs : Demand Θ) st o w st') (h : Acquired st.S f t p m) (ht : t ∈ ps) : Acquired st'.S st.S.nF t p m := by
  obtain ⟨_, ⟨y, hy, ya, yo, -, ym, rfl⟩, hls⟩ := h.held
  have hS : st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
  obtain ⟨z, hz, hu, hz'⟩ := launch_auth_old (c := c) (ps := ps) (ls := s.at st.S.P.length) (vs := boards st.S vs) hy
  have zh : z.holder = .frame st.S.nF := hz'.elim (·.2) fun h => absurd ht h.1
  obtain ⟨u₁, u₃, u₂, u₄⟩ := hu
  refine ⟨⟨z.footprint, ⟨z, by rw [hS]; exact hz, by rw [u₁]; exact ya, by rw [u₃]; exact yo, zh, by rw [u₂]; exact ym, rfl⟩, fun l => by rw [u₄]; exact (hls l).trans (succ_region hk hs h.place l).symm⟩, fun j x hx ho => ?_, fun q hq => ?_, Nat.lt_of_lt_of_le h.place (succ_extends hs).len⟩
  · rw [hS] at hx
    rcases launch_auth hx with ⟨y', hy', ⟨-, v₃, -, -⟩, -⟩ | ⟨-, hr⟩
    · exact h.childless j y' hy' (v₃.symm.trans ho)
    · rw [hr.origin] at ho; cases ho
  · rw [hS] at hq
    obtain ⟨q', hq'⟩ := (launch_deps _ _ _ _ _).2 q t hq
    exact h.unanchored q' hq'

/-- What a parameter with a promised end starts from, in the created context (B7.2.3; B7.6). -/
theorem promised_start (hk : KInvCA st.S) (hs : Succ c (.launch ps s vs : Demand Θ) st o w st') (h : Acquired st.S f t p m) (ht : t ∈ ps) : Casting st' st.S.C.length st.S.nF [] [] [] [(t, p, m)] := by
  have hS : st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hstk : st'.S.stk st.S.C.length = [st.S.nF] := by
    unfold SC.stk; rw [hS, launchEff_C, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  exact ⟨by rw [hstk]; exact .head _, nofun, by simp, nofun, nofun, fun x hx => by cases List.mem_singleton.1 hx; exact acquired_yielded hk hs h ht, .nil, nofun⟩

/-- An own step that does not engage it keeps what the context has received (B7.2.3), nested calls included. -/
theorem promised_own (hk : KInvCA st.S) (hs : Succ e d st o w st') (h : Casting st e n [] [] [] [(t, p, m)]) (hn : ¬ d.Engages t) (hfree : ∀ p a, d ≠ .free p a) (hf : n ∈ st'.S.stk e) : Casting st' e n [] [] [] [(t, p, m)] :=
  ⟨hf, nofun, h.once, nofun, nofun, fun x hx => acquired_step hk hs (h.acquired x hx) (by cases List.mem_singleton.1 hx; exact hn) (fun _ => hfree) (SC.mem_frames_of hf), .nil, nofun⟩

/-- A step of another context keeps it too, the creator and the parent included, unless it attaches an O5 to it (B7.2.5): what the discipline refuses, since a frame of the created context alone holds it. -/
theorem promised_foreign (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hac : a ≠ e) (hP4 : ∀ b q x, d = .depend b q x → ¬ Secluded st.S e x) (h : Casting st e n [] [] [] [(t, p, m)]) : Casting st' e n [] [] [] [(t, p, m)] :=
  casting_foreign hk hk' hs hac (fun b q x hd hx => hP4 b q x hd (by cases List.mem_singleton.1 (show x ∈ [t] from hx); exact (h.acquired _ (.head _)).secluded h.frame)) h

/-- **The promised O3 is legal at its place** (B7.2.3; S1 §62.1–5): the frame is current again, and nothing derives from the parameter nor depends on it, the part of the others included. -/
theorem promised_end (hE : ReservationsEnd Θ) (h : Casting st e n [] [] [] [(t, p, m)]) (ht : (st.S.view e).top = n) : Legal e (.release t : Demand Θ) st := acquired_admitted hE (h.acquired _ (.head _)) ht

end

end Ern.ControlFlow
