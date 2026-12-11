import Ern.ControlFlow.AcceptFacts

/-!
# The steps of a context are within its guarantee

Exploratory formalization of the design text of the evaluation model, section B1.7 (P33). The
design text is not normative; the frozen specifications prevail.

* `lstep_read`, `lstep_readShared`, `lstep_store`: the effect and the preconditions of a
  successful ordinary read (Spec 1 §66), `readShared` (C37) and concurrent `writeShared` (C39).
* `guar_read`, `guar_readShared`, `guar_store`, `guar_terminate`: every such step of the context
  `c`, and its context end (C7), is within `GuarOf c`. The context end is established from the
  states of the kernel invariant (C20).
* `guar_write`, `guar_sharedWrite`, `guar_cas`: the ordinary write (Spec 1 §67), the shared write
  (Spec 1 §68) and the compare-and-exchange (C39) are within `GuarOf c` as well; the RMW has the
  label of `guar_store`.

The statements are on the labelled step of the reference machine, hence on the instance with
observed leaves and on the safe instance.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Steps

variable {ks : KShared} {L : MutexLayout}

/-! ## The effect of the steps of the fragment -/

/-- A successful ordinary read leaves the state as it is and satisfies its preconditions on the
view of its context (Spec 1 §66; C2). -/
theorem lstep_read {c a : Nat} {ls : List Nat} {st st' : RefState}
    (h : LStep ks L (.kernel c (.read a ls)) st st') :
    st' = st ∧ Read3Pre (st.1.view c) a ls := by
  cases h with
  | @kernel s s' reg ar _ _ hop =>
    obtain ⟨o, hR, ho⟩ := hop
    have hR' : Guarded (Read3Pre (s.view c) a ls) (s.view c) o := hR
    cases hR' with
    | ok hp => cases ho; exact ⟨rfl, hp⟩
    | reject => cases ho

/-- A successful `readShared` leaves the state as it is and satisfies its preconditions (C37). -/
theorem lstep_readShared {c a l v : Nat} {ord : MemOrder} {st st' : RefState}
    (h : LStep ks L (.readShared c a l ord v) st st') :
    st' = st ∧ ReadSharedPre ks st.1 c a l ord := by
  cases h with
  | readShared hr => exact ⟨rfl, (Guarded.ok_iff.1 hr).1⟩

/-- A successful concurrent `writeShared` has the O11 effect on the view of its context, keeps
the registries and satisfies its preconditions (C39; Spec 1 §68). -/
theorem lstep_store {c a : Nat} {ls : List Nat} {ord : Option MemOrder} {kind : WriteKind}
    {st st' : RefState} (h : LStep ks L (.writeShared c a ls ord kind) st st') :
    st'.1 = writeSharedCEff st.1 c ls ∧ st'.2 = st.2 ∧ WriteSharedCPre ks st.1 c a ls ord kind := by
  cases h with
  | writeShared hw =>
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hw
    exact ⟨rfl, rfl, hp⟩

/-! ## The guarantee of each form (B1.7, P33) -/

/-- **Guarantee of the ordinary read** (B1.7, P33; Spec 1 §66): a successful ordinary read of the
context `c` is within `GuarOf c`, and within the guarantee of every context: it changes
nothing. -/
theorem guar_read {c d a : Nat} {ls : List Nat} {s s' : EState}
    (h : LStep ks L (.kernel c (.read a ls)) s.1 s'.1) : GuarOf d s s' :=
  GuarOf.of_eq (lstep_read h).1

/-- **Guarantee of `readShared`** (B1.7, P33; C37): a successful `readShared` of the context `c`
is within `GuarOf c`, and within the guarantee of every context: it changes nothing. -/
theorem guar_readShared {c d a l v : Nat} {ord : MemOrder} {s s' : EState}
    (h : LStep ks L (.readShared c a l ord v) s.1 s'.1) : GuarOf d s s' :=
  GuarOf.of_eq (lstep_readShared h).1

/-- **Guarantee of the concurrent `writeShared`** (B1.7, P33; C39): a successful `store` or RMW
of the context `c` is within `GuarOf c`, and within the guarantee of every context: the written
leaves become `Init`, nothing else changes. Under `DDSound` (Spec 1 §80), for the kernel
invariant. -/
theorem guar_store (hdd : DDSound ks.toK) {c d a : Nat} {ls : List Nat} {ord : Option MemOrder}
    {kind : WriteKind} {s s' : EState}
    (h : LStep ks L (.writeShared c a ls ord kind) s.1 s'.1) : GuarOf d s s' := by
  obtain ⟨hs, hreg, -⟩ := lstep_store h
  refine GuarOf.of_same (lstep_kInvCA hdd h) hreg (by rw [hs]; rfl) (by rw [hs]; rfl) fun l hl => ?_
  rw [hs]
  show (if l ∈ ls then InitSt.init else (s.1.1.view c).I l) = .init
  split
  · rfl
  · exact hl

/-- **Guarantee of the ordinary write** (B1.7, P33; Spec 1 §67): a successful ordinary write is
within the guarantee of every context: the written leaves become `Init`, nothing else changes.
Under `DDSound` (Spec 1 §80), for the kernel invariant. -/
theorem guar_write (hdd : DDSound ks.toK) {c d a : Nat} {ls : List Nat} {s s' : EState}
    (h : LStep ks L (.kernel c (.write a ls)) s.1 s'.1) : GuarOf d s s' := by
  have hk := lstep_kInvCA hdd h
  obtain ⟨st, V⟩ := s
  obtain ⟨st', V'⟩ := s'
  cases h with
  | @kernel s₀ s₁ reg ar _ _ hop =>
    obtain ⟨o, hR, ho⟩ := hop
    have hR' : Guarded (Write3Pre (s₀.view c) a ls) (write3Eff (s₀.view c) ls) o := hR
    cases hR' with
    | ok hp =>
      cases ho
      refine GuarOf.of_same hk rfl rfl rfl fun l hl => ?_
      show (if l ∈ ls then InitSt.init else (s₀.view c).I l) = .init
      split
      · rfl
      · exact hl
    | reject => cases ho

/-- **Guarantee of the shared write** (B1.7, P33; Spec 1 §68): a successful inherited
`writeShared` is within the guarantee of every context: the written leaves become `Init`, nothing
else changes. Under `DDSound` (Spec 1 §80), for the kernel invariant. -/
theorem guar_sharedWrite (hdd : DDSound ks.toK) {c d a : Nat} {ls : List Nat} {s s' : EState}
    (h : LStep ks L (.kernel c (.writeShared a ls)) s.1 s'.1) : GuarOf d s s' := by
  have hk := lstep_kInvCA hdd h
  obtain ⟨st, V⟩ := s
  obtain ⟨st', V'⟩ := s'
  cases h with
  | @kernel s₀ s₁ reg ar _ _ hop =>
    obtain ⟨o, hR, ho⟩ := hop
    have hR' : Guarded (WriteSharedPre ks.toK (s₀.view c) a ls) (write3Eff (s₀.view c) ls) o := hR
    cases hR' with
    | ok hp =>
      cases ho
      refine GuarOf.of_same hk rfl rfl rfl fun l hl => ?_
      show (if l ∈ ls then InitSt.init else (s₀.view c).I l) = .init
      split
      · rfl
      · exact hl
    | reject => cases ho

/-- **Guarantee of the context end** (B1.7, P33; C7): from a state of the kernel invariant (C20),
a successful `terminate` of the context `d` is within `GuarOf d`. An authority held by a frame
that is not a frame of `d` survives the exit of the initial frame of `d` (Spec 1 §73, `Survives`;
§49.8); re-anchoring only shortens the origin chains, so its effective mode does not decrease
(`eff_keep_sub`). Under `DDSound` (Spec 1 §80). -/
theorem guar_terminate (hdd : DDSound ks.toK) {d : Nat} {s s' : EState}
    (h : LStep ks L (.terminate d) s.1 s'.1) (hk : KInvCA s.1.1) : GuarOf d s s' := by
  have hk' := lstep_kInvCA hdd h hk
  obtain ⟨st, V⟩ := s
  obtain ⟨st', V'⟩ := s'
  cases h with
  | @terminate s s' reg ar _ ht =>
    obtain ⟨hF, hw, -⟩ := hk.parts
    have hne := hF.nonempty d (termStep_live ht)
    have hR := ht
    cases hR with
    | ok hp =>
      have hpar : s.ctxParent d ≠ none := fun he => by
        have := hp.hasParent; rw [he] at this; exact this
      have hpop := termEffC_pop hF.nodup hp.initialOnly hpar
      have hget : ∀ u y, (s.view d).A[u]? = some y → (exitEff (s.view d)).A[u]? =
          some (exitG (s.view d) (s.view d).F.tail u y) := fun u y hy => by
        rw [Frames.exit_A_get, hy]; rfl
      have hsurv : ∀ u y g, s.A[u]? = some y → y.active = true → y.holder = .frame g →
          g ∉ s.stk d → Survives (s.view d) (s.view d).F.tail u := fun u y g hy ha hh hg => by
        show OptP ((s.view d).A[u]?) _ False
        rw [show (s.view d).A[u]? = some y from hy]
        refine ⟨ha, ?_⟩
        rw [hh]
        have hlv : HolderLive s.flat y.holder := hw.holders u y hy ha
        rw [hh] at hlv
        refine mem_view_tail hne hlv fun e => hg ?_
        obtain ⟨f, r, hfr⟩ := List.exists_cons_of_ne_nil hne
        rw [e, hfr]; exact List.mem_cons_self ..
      have hact : ∀ u y g, s.A[u]? = some y → y.holder = .frame g → g ∉ s.stk d →
          (exitG (s.view d) (s.view d).F.tail u y).active = y.active := fun u y g hy hh hg => by
        cases hya : y.active with
        | true => exact Frames.exitG_surv (s := s.view d) hy (hsurv u y g hy hya hh hg)
        | false =>
          cases hz : (exitG (s.view d) (s.view d).F.tail u y).active with
          | false => rfl
          | true => rw [Frames.exitG_active' (s := s.view d) hy hz] at hya; cases hya
      refine ⟨fun _ => hk', rfl, fun c hc => ?_, fun u y g hy hh hg => ?_,
        fun u y g m l hy hh hg hal => ?_, fun l hl => .inl hl⟩
      · show (termEffC s d).stk c = s.stk c
        rw [hpop.stk c]; simp only [hc, ↓reduceIte]
      · have hs := Frames.exitG_same (s.view d) (s.view d).F.tail u y
        exact ⟨_, hget u y hy, hact u y g hy hh hg, hs.1, hs.2.2, hs.2.1⟩
      · show Allows (effective (termEffC s d).flat u l) m
        rw [effective_of_A (t := (termEffC s d).flat) (t' := exitEff (s.view d)) rfl]
        have hal' : Allows (effective (s.view d) u l) m := by
          rw [effective_of_A (t := s.view d) (t' := s.flat) rfl]; exact hal
        refine eff_keep_sub (fun z hz => ?_) (fun j y₁ hy₁ hya hyl hj => ?_) hal'
        · obtain rfl : z = y := Option.some.inj (hz.symm.trans hy)
          have hs := Frames.exitG_same (s.view d) (s.view d).F.tail u z
          exact ⟨_, hget u z hz, hact u z g hy hh hg, hs.1, hs.2.1⟩
        · obtain ⟨y₀, hy₀, rfl⟩ := Frames.exit_get hy₁
          refine ⟨y₀, hy₀, Frames.exitG_active' (s := s.view d) hy₀ hya, ?_, ?_,
            (Frames.exitG_same _ _ _ _).1.symm⟩
          · rw [(Frames.exitG_same _ _ _ _).2.1] at hyl; exact hyl
          · exact Ern.ConcurrencyModel.exit_ancs_sub (t := s.view d)
              (fun b y a hy hoy => hw.origins b y a hy hoy) (j + 1) j (Nat.lt_succ_self j) u hj

/-- **Guarantee of the compare-and-exchange** (B1.7, P33; C39): a successful compare-and-exchange
is within the guarantee of every context: on success it has the O11 effect on its unit, on
failure it changes nothing. Under `DDSound` (Spec 1 §80), for the kernel invariant. -/
theorem guar_cas (hdd : DDSound ks.toK) {c d a l : Nat} {su fa : MemOrder} {br : CasBranch}
    {s s' : EState} (h : LStep ks L (.cas c a l su fa br) s.1 s'.1) : GuarOf d s s' := by
  have hk := lstep_kInvCA hdd h
  obtain ⟨st, V⟩ := s
  obtain ⟨st', V'⟩ := s'
  cases h with
  | @cas s₀ s₁ reg ar _ _ _ _ _ _ hc =>
    rcases hc with ⟨-, ho⟩ | ⟨-, hb⟩
    · cases ho
    · cases br with
      | success v =>
        obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hb
        refine GuarOf.of_same hk rfl rfl rfl fun l' hl => ?_
        show (if l' ∈ [l] then InitSt.init else (s₀.view c).I l') = .init
        split
        · rfl
        · exact hl
      | failure v =>
        obtain rfl : s₁ = s₀ := readShared_ok_eq hb
        exact GuarOf.of_eq rfl

end Steps

end Ern.ControlFlow
