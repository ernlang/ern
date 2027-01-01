import Ern.ControlFlow.Published

/-!
# The histories of the machine, and the orders of their events (B7.23–29; S2 C27–C34, C44–C49)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.23–29, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C27–C34, C44–C49.

* `happens`, `Proceeds`, `proceeds_unfolding`: the operations of an execution of the machine, finite or infinite, are a history in the sense of `Unfolding`; `run_unfolding`: for the finite ones;
* `Attended`, `attended_unfolding`: the same with the attempts of the pending requests and with a construction that the program stops before its publication;
* `atomless_consistent`: without atomic leaf and without lock, a graph corresponds to each history, for any realization: no auxiliary atomic is added, and the interleaving is not in it;
* `access_before_main`: each access of an operation is the event that stands for it, or precedes it: so the loss of a right within the step of its last access comes after this access;
* `locked`: the chain of a lock, from an event of the earlier holder to one of the next holder, through the publication that the acquisition reads.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-! ## The histories of the machine (B1.1.8–9; B7.23–25) -/

/-- What an element of an execution is for its events: the successful represented operations; the local steps, the record of completion and the stops have none. -/
def happens (a : Act Θ Empty) (st st' : Shared) : Option (Happening Θ) := match a with
  | .op c (.core d) o _ _ => some (.done c d o st st')
  | _ => none

/-- A sequence of configurations that the machine follows, for as long as `acts` gives a transition (B1.1.4; B1.8): the finite executions stay in their last state. -/
structure Proceeds (P : Program Θ Empty) (m : Mach) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) : Prop where
  live : ControlLive (cfg 0)
  kernel : KInvCA (cfg 0).st.S
  disjoint : DDSound Θ.ks.toK
  step : ∀ i a, acts i = some a → Step P (Ext.empty Θ) m (cfg i) a (.running (cfg (i + 1)))
  rest : ∀ i, acts i = none → cfg (i + 1) = cfg i

/-- The history of such a sequence. -/
def historyOf (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) : Nat → Option (Happening Θ) := fun i => (acts i).bind fun a => happens a (cfg i).st (cfg (i + 1)).st

section
variable {P : Program Θ Empty} {m : Mach} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)}

theorem happens_done {a : Act Θ Empty} {st st' : Shared} {x : Happening Θ} (h : happens a st st' = some x) : ∃ c d o, x = .done c d o st st' := by
  cases a with
  | op c' r o e w => cases r with
    | ext x => exact x.elim
    | core d => cases h; exact ⟨_, _, _, rfl⟩
  | _ => cases h

/-- A transition is a success of the context that acts, or changes no shared state. -/
theorem step_happens {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hs : Step P (Ext.empty Θ) m σ a (.running σ')) :
    (∀ c d o st st', happens a σ.st σ'.st = some (.done c d o st st') → st = σ.st ∧ st' = σ'.st ∧ (∃ q, σ.Q c = some q) ∧ ∃ w, Succ c d st o w st') ∧ (happens a σ.st σ'.st = none → σ'.st = σ.st) := by
  cases hs with
  | tau | complete => exact ⟨nofun, fun _ => rfl⟩
  | failed => exact (by assumption : Empty).elim
  | @op _ q r _ _ hq _ _ hout =>
    cases r with
    | ext x => exact x.elim
    | core d =>
      obtain ⟨_, hsu, -⟩ := hout
      refine ⟨fun c d' o st st' h => ?_, nofun⟩
      cases h
      exact ⟨rfl, rfl, ⟨q, hq⟩, _, hsu⟩

/-- **What a realization adds to an execution** (B7.5; B7.12; B7.14; B7.23–25), where no transition is made: an attempt of a context on its pending request, with the operands that its control keeps, whether the request is legal or not; or the private phases, begun, of a pending request that could succeed, with a structurally admissible observation (B1.4.6–8; B1.8), when the program stops there, so that nothing follows. The possibility of either is not its occurrence: they are data. The initial writes come first, and are those that the declarations of the program give (B1.6). -/
structure Attended (P : Program Θ Empty) (m : Mach) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) : Prop where
  idle : ∀ i x, more i = some x → acts i = none
  tried : ∀ i c d v st, more i = some (.tried c d v st) → st = (cfg i).st ∧ ∃ q, (cfg i).Q c = some q ∧ request P q = some (.core d)
  begun : ∀ i c d o st st' n, more i = some (.begun c d o st st' n) → st = (cfg i).st ∧ (∃ q, (cfg i).Q c = some q ∧ request P q = some (.core d)) ∧ (∃ w, Succ c d st o w st') ∧ ∀ j, i < j → acts j = none ∧ more j = none
  only : ∀ i c d o st st', more i ≠ some (.done c d o st st')
  seen : ∀ i c d o st st' n, more i = some (.begun c d o st st' n) → Adm .raw d st o
  initial : ∀ i ws st, more i = some (.initial ws st) → i = 0 ∧ (cfg 0).st = P.initShared ∧ P.opening = some (.initial ws st)

/-- The history of an execution with these additions. -/
def historyWith (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) : Nat → Option (Happening Θ) := fun i => (more i).or (historyOf cfg acts i)

/-- **An execution, finite or infinite, with its attempts and its cut, is a history on its states** (B7.5; B7.14; B7.23–25). Nothing is asked of its graph, nor of its success. No attempt is made by a context that has ended. -/
theorem attended_unfolding {more : Nat → Option (Happening Θ)} (h : Proceeds P m cfg acts) (hm : Attended P m cfg acts more) : Unfolding (historyWith cfg acts more) fun i => (cfg i).st := by
  have hlive : ∀ i, ControlLive (cfg i) := fun i => by
    induction i with
    | zero => exact h.live
    | succ i ih =>
      cases ha : acts i with
      | none => rw [h.rest i ha]; exact ih
      | some a => exact controlLive_step (Ext.empty_lawful m) ih (h.step i a ha)
  have live : ∀ {i c q}, (cfg i).Q c = some q → (cfg i).st.S.Live c := fun hq => (hlive _ _).1 (by rw [hq]; nofun)
  -- an entry is one of the additions, or a transition
  have split : ∀ {i x}, historyWith cfg acts more i = some x → more i = some x ∨ more i = none ∧ ∃ a, acts i = some a ∧ happens a (cfg i).st (cfg (i + 1)).st = some x := fun {i x} hi => by
    unfold historyWith at hi
    cases hx : more i with
    | some y => rw [hx] at hi; exact .inl hi
    | none =>
      rw [hx] at hi
      exact .inr ⟨rfl, Option.bind_eq_some_iff.1 (show historyOf cfg acts i = some x from hi)⟩
  refine ⟨h.kernel, h.disjoint, fun i c d o st st' hi => ?_, fun i c d v st hi => ?_, fun i c d o st st' n hi => ?_, fun i hi => ?_, fun i ws st hi => ?_⟩
  · rcases split hi with hi | ⟨-, a, ha, hi⟩
    · exact absurd hi (hm.only _ _ _ _ _ _)
    · obtain ⟨e₁, e₂, ⟨q, hq⟩, w, hs⟩ := (step_happens (h.step i a ha)).1 c d o st st' hi
      exact ⟨e₁, e₂, by rw [e₁]; exact live hq, w, hs⟩
  · rcases split hi with hi | ⟨-, a, ha, hi⟩
    · obtain ⟨e, q, hq, -⟩ := hm.tried _ _ _ _ _ hi
      exact ⟨e, by rw [h.rest i (hm.idle _ _ hi)], by rw [e]; exact live hq⟩
    · obtain ⟨_, _, _, e⟩ := happens_done hi; cases e
  · rcases split hi with hi | ⟨-, a, ha, hi⟩
    · obtain ⟨e, ⟨q, hq, -⟩, hs, hn⟩ := hm.begun _ _ _ _ _ _ _ hi
      refine ⟨e, by rw [h.rest i (hm.idle _ _ hi)], by rw [e]; exact live hq, hs, fun j hj => ?_⟩
      unfold historyWith historyOf; rw [(hn j hj).1, (hn j hj).2]; rfl
    · obtain ⟨_, _, _, e⟩ := happens_done hi; cases e
  · unfold historyWith at hi
    cases hx : more i with
    | some y => rw [hx] at hi; cases hi
    | none =>
      rw [hx] at hi
      have hi : historyOf cfg acts i = none := hi
      unfold historyOf at hi
      cases ha : acts i with
      | none => rw [h.rest i ha]
      | some a => rw [ha] at hi; exact (step_happens (h.step i a ha)).2 hi
  · rcases split hi with hi | ⟨-, a, ha, hi⟩
    · obtain ⟨rfl, h₀, e⟩ := hm.initial _ _ _ hi
      unfold Program.opening at e
      split at e
      · cases e
      · cases e; exact ⟨rfl, h₀.symm, by rw [h.rest 0 (hm.idle _ _ hi)], ⟨P.statics, by rw [h₀]; rfl⟩, fun w hw => by rw [h₀, show P.initShared.S.P.length = P.statics.length from by simp [Program.initShared, SC.ofS3, S3.init, shapeP]]; exact (Program.mem_founds.1 hw).1, Program.founds_sorted⟩
    · obtain ⟨_, _, _, e⟩ := happens_done hi; cases e

/-- **The operations of an execution, finite or infinite, are a history on its states** (B7.23–25), without any addition. -/
theorem proceeds_unfolding (h : Proceeds P m cfg acts) : Unfolding (historyOf cfg acts) fun i => (cfg i).st :=
  attended_unfolding (more := fun _ => none) h ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩

/-- **An attempt changes nothing for its context** (B7.14): the next configuration has the same control, with the same pending request and the same operands; the request is classified again in the state of each attempt. -/
theorem attempt_keeps {more : Nat → Option (Happening Θ)} (h : Proceeds P m cfg acts) (hm : Attended P m cfg acts more) {i c : Nat} {d : Demand Θ} {v : Nat} {st : Shared} (hi : more i = some (.tried c d v st)) : cfg (i + 1) = cfg i ∧ ∃ q, (cfg (i + 1)).Q c = some q ∧ request P q = some (.core d) := by
  have e := h.rest i (hm.idle _ _ hi)
  exact ⟨e, by rw [e]; exact (hm.tried _ _ _ _ _ hi).2⟩

/-- The configurations of a finite execution, and its elements (B1.1.8–9): the last state is kept. -/
def cfgOf (h : Trail Θ) (σ : Config (Ctl Θ Empty)) (i : Nat) : Config (Ctl Θ Empty) := ((h[i]?).map (·.1)).getD σ
def actOf (h : Trail Θ) (i : Nat) : Option (Act Θ Empty) := (h[i]?).map (·.2)

theorem run_proceeds (hP : InitContract P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) : Proceeds P m (cfgOf h σ) (actOf h) ∧ cfgOf h σ 0 = P.init := by
  have key : ∀ {s s' : RunState (Ctl Θ Empty)} {h : Trail Θ}, Run (Step P (Ext.empty Θ) m) s h s' → ∀ {σ₀ σ : Config (Ctl Θ Empty)}, s = .running σ₀ → s' = .running σ → cfgOf h σ 0 = σ₀ ∧ ∀ i a, actOf h i = some a → Step P (Ext.empty Θ) m (cfgOf h σ i) a (.running (cfgOf h σ (i + 1))) := by
    intro s s' h hr
    induction hr with
    | nil => intro σ₀ σ e e'; cases e.symm.trans e'; exact ⟨rfl, nofun⟩
    | @cons σ₁ a s₁ s₂ h hs hr ih =>
      intro σ₀ σ e e'
      cases e
      cases s₁ with
      | stopped σ₂ => cases hr; cases e'
      | running σ₂ =>
        obtain ⟨h₀, h₁⟩ := ih rfl e'
        refine ⟨rfl, fun i b hb => ?_⟩
        cases i with
        | zero =>
          cases hb
          have : cfgOf ((σ₁, a) :: h) σ 1 = cfgOf h σ 0 := by simp [cfgOf]
          rw [this, h₀]; exact hs
        | succ i =>
          have := h₁ i b (by simpa [actOf] using hb)
          simpa [cfgOf] using this
  obtain ⟨h₀, h₁⟩ := key hr rfl rfl
  refine ⟨⟨by rw [h₀]; exact (init_contentInv hP).2, by rw [h₀]; exact (init_contentInv hP).1.kernel, hP.disjoint, h₁, fun i hi => ?_⟩, h₀⟩
  have : h.length ≤ i := by simpa [actOf] using hi
  simp [cfgOf, List.getElem?_eq_none this, List.getElem?_eq_none (Nat.le_succ_of_le this)]

/-- **The operations of a finite execution are a history on its states** (B7.23–25). -/
theorem run_unfolding (hP : InitContract P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) : Unfolding (historyOf (cfgOf h σ) (actOf h)) fun i => (cfgOf h σ i).st :=
  proceeds_unfolding (run_proceeds hP hr).1

end

/-! ## A graph without atomic access (B7.23–25; S2 C34) -/

section
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ}

/-- The history has no access to an atomic unit: its leaves are not atomic, no lock is used, and its attempts make no access. -/
def Atomless (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) : Prop := (∀ l, ¬ AtomicLeaf Θ.ks l) ∧ ∀ i x, H i = some x → ∀ e ∈ ρ.events x, match e.2 with
  | .load _ _ _ | .store _ _ _ | .update _ _ _ _ => False
  | _ => True

/-- **A graph corresponds to each history without atomic access nor lock** (B7.23–25; S2 C34), finite or infinite, for any realization: the seven conditions hold, and the causal past is finite. No auxiliary atomic is added; `po` orders the phases of each context, and the only other edges are those of the lifecycle. This says that a graph exists, and nothing of its races. -/
theorem atomless_consistent (h : Unfolding H s) (ha : Atomless ρ H) : ((ρ.chronicle H).last ρ.bytes).EventConsistent ∧ ((ρ.chronicle H).last ρ.bytes).FiniteCausalPast ∧ ∀ a b, ¬ ((ρ.chronicle H).last ρ.bytes).rf a b ∧ ¬ ((ρ.chronicle H).last ρ.bytes).mo a b := by
  have none_ : ∀ (e : (ρ.chronicle H).Ev) u, ((ρ.chronicle H).bare ρ.bytes).unitOf e ≠ some u := fun e u hu => by
    obtain ⟨x, hx, hk, he⟩ := Realization.event e
    have hm := ha.2 _ x hx _ (List.getElem_mem hk)
    unfold Graph.unitOf Graph.acc? at hu
    rw [show ((ρ.chronicle H).bare ρ.bytes).ev e = _ from he] at hu
    generalize (ρ.events x)[e.2.1] = t at hm hu
    obtain ⟨_, t⟩ := t
    cases t with
    | read l v | write l v => simp [Realization.mark, show ¬ OneUnit Θ l from fun h => ha.1 l h.1] at hu
    | load | store | update => exact hm
    | _ => cases hu
  obtain ⟨h₁, h₂⟩ := Chronicle.last_consistent (h.sound (ρ := ρ) fun r u hr => absurd hr.1 (none_ r u))
  exact ⟨h₁, h₂, fun a b => ⟨fun ⟨_, u, hu, _⟩ => none_ a u hu.1, fun ⟨_, u, hu, _⟩ => none_ a u hu.1⟩⟩

/-! ## The position of the accesses in their step (B7.23–25; S2 C44–C46) -/

variable {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}

/-- **The accesses of a step precede what stands for it** (B7.23–25; S2 C29, C46): each event of the operation up to its main one is this one, or precedes it in the same context. So where the loss of a right is that of the same step, it comes after the access, and has to be ordered before the later access for its own sake. -/
theorem access_before_main {i c : Nat} {d : Demand Θ} {o : Obs} (hi : H i = some (.done c d o (s i) (s (i + 1)))) :
    ∃ b : (ρ.chronicle H).Ev, b.1 = i ∧ b.2.1 = (ρ.beat c (s i) (s (i + 1)) d o).before.length ∧ (ρ.graph H rf mo).ctx b = c ∧ ∀ a : (ρ.chronicle H).Ev, a.1 = i → a.2.1 ≤ b.2.1 → a = b ∨ (ρ.graph H rf mo).po a b := by
  have hx : ρ.events (.done c d o (s i) (s (i + 1))) = (ρ.beat c (s i) (s (i + 1)) d o).before.map (c, ·) ++ ((c, (ρ.beat c (s i) (s (i + 1)) d o).main) :: ((ρ.beat c (s i) (s (i + 1)) d o).after.map (c, ·) ++ (d.fresh (s i).S).toList.map fun n => (n, Trait.role (.start n)))) := by
    show ((_ ++ _ :: _ : List Trait).map (c, ·)) ++ _ = _
    simp
  generalize hB : (ρ.beat c (s i) (s (i + 1)) d o).before = B at hx
  have hk : B.length < (ρ.events (.done c d o (s i) (s (i + 1)))).length := by rw [hx]; simp
  have low : ∀ k (h : k < (ρ.events (.done c d o (s i) (s (i + 1)))).length), k ≤ B.length → ((ρ.events (.done c d o (s i) (s (i + 1))))[k]).1 = c := fun k h hle => by
    simp only [hx]
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · rw [List.getElem_append_left (by rw [List.length_map]; exact hlt)]; simp
    · rw [List.getElem_append_right (by rw [List.length_map]; exact Nat.le_refl _)]; simp
  have hcb : (ρ.graph H rf mo).ctx (produced hi B.length hk) = c := (produced_ctx hi hk).trans (low _ hk (Nat.le_refl _))
  refine ⟨produced hi B.length hk, rfl, rfl, hcb, fun a ha hle => ?_⟩
  have hka : a.2.1 < (ρ.events (.done c d o (s i) (s (i + 1)))).length := by
    obtain ⟨x, hx, hk, -⟩ := Realization.event a
    cases hi.symm.trans (ha ▸ hx); exact hk
  have hca : (ρ.graph H rf mo).ctx a = c := by
    subst ha
    exact (graph_ctx hi hka).trans (low _ hka hle)
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact .inr ⟨hca.trans hcb.symm, .inr ⟨ha, hlt⟩⟩
  · exact .inl (ev_ext ha heq)

/-- **The chain of a lock** (B7.28, third row; S2 C48, C49): `p` is the store of a release or of a recovery, `q` the read-modify-write of an acquisition on the same controller, and `q` reads `p`, or a member `x` of its release sequence. Each earlier event of the context of `p` then precedes each later event of the context of `q`: the accesses of the section and the loss of the grant, before the gain and the next accesses. An ordinary store in between, another controller, or an order that is not one of a publication, leaves no such edge. -/
theorem locked {p x q : (ρ.chronicle H).Ev} {u : Nat} (hp : (ρ.graph H rf mo).RelCap p u) (hq : (ρ.graph H rf mo).AcqCap q u) (hx : (ρ.graph H rf mo).RSMember u p x) (hr : rf x q) :
    (ρ.graph H rf mo).SW p q ∧ ∀ a b, (a = p ∨ (ρ.graph H rf mo).po a p) → (b = q ∨ (ρ.graph H rf mo).po q b) → (ρ.graph H rf mo).HB a b := by
  have hsw : (ρ.graph H rf mo).SW p q := .inl ⟨u, x, hp, hq, hx, hr⟩
  refine ⟨hsw, fun a b ha hb => ?_⟩
  have h₁ : (ρ.graph H rf mo).HB p b := by
    rcases hb with rfl | hb
    · exact .single (.inr hsw)
    · exact .tail (.single (.inr hsw)) (.inl hb)
  rcases ha with rfl | ha
  · exact h₁
  · exact _root_.Relation.TransGen.trans (.single (.inl ha)) h₁

end

end Ern.ControlFlow
