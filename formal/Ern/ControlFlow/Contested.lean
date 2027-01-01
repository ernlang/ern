import Ern.ControlFlow.Meeting

/-!
# What two pending requests cannot reach at once (B7.22; P37; S2 C30, C33, C35, C36, C38, C42–C46)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.22 and P37. The accesses of a request to a leaf are read on the request, whether it succeeds, is attempted, or is interrupted.

* `Demand.Touches`, `Demand.Writes`, `Demand.Shares`: the leaves that a request accesses, those that it can write, and those that it accesses as an atomic unit;
* `Soundly.reach`: the capability of its context there, for the mode that it uses (`Demand.exerts`);
* `Soundly.free`: the capability of another context is compatible with this mode, in the sense of C43;
* `Soundly.apart_all`: two contexts have not both a pending request on one existing leaf, if one writes and one of the accesses is not atomic. On a `Synchronized` leaf it comes from the law of the protocols, and not from the capabilities.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds}

/-- **The leaves that a request accesses** (B7.23–25; S2 C27, C36–C39, C42, C48): its region, the two sides of a transfer, the place of an O8, the controller of a lock; for a creation, the sources and the new leaves. -/
def Demand.Touches (st : Shared) : Demand Θ → Nat → Prop
  | .readV _ p, l | .follow _ p _, l | .write _ p _, l | .observe _ p _, l | .store _ p _ _, l | .rmw _ p _ _ _, l | .cas _ p _ _ _ _ _, l => l ∈ region st.S p
  | .transfer _ src _ dst, l => l ∈ region st.S src ∨ l ∈ region st.S dst
  | .install _ _ p, l => l = p
  | .launch _ s vs, l => (∃ v ∈ boards st.S vs, l ∈ region (Placing st.S (s.at st.S.P.length)) v.1) ∨ st.S.P.length ≤ l ∧ l < st.S.P.length + s.length
  | .mutex op, l => controllerAt Θ.L st.S op.value.2 = some l
  | _, _ => False

/-- What accesses a leaf for its producer is not the initial writes (B1.6). -/
theorem Happening.asked {x : Happening Θ} {st : Shared} {l : Nat} (h : x.source.2.1.Touches st l) : ¬ x.Opens := by cases x <;> first | exact id | exact h.elim

theorem Happening.Opens.request {x : Happening Θ} (h : x.Opens) : x.source.2.1 = .release 0 := by cases x <;> first | rfl | exact h.elim

/-- The entry has a request: it is not that of the initial writes. -/
macro "asked" : tactic => `(tactic| first | exact id | assumption | exact Happening.asked (by assumption))

/-- The request can write the leaf that it accesses (S2 C30): the sources of the transfers and the leaves of a read are only read. -/
def Demand.Writes (st : Shared) : Demand Θ → Nat → Prop
  | .write _ _ _, _ | .store _ _ _ _, _ | .rmw _ _ _ _ _, _ | .cas _ _ _ _ _ _ _, _ | .install _ _ _, _ | .mutex _, _ => True
  | .transfer _ _ _ dst, l => l ∈ region st.S dst
  | .launch _ _ _, l => st.S.P.length ≤ l
  | _, _ => False

/-- The access to the leaf is atomic (S2 C38, C39, C48): that of an O9 on an `Atomic` leaf, of an O11, or of an operation of a lock but its registration. -/
def Demand.Shares (Θ : Contracts) : Demand Θ → Nat → Prop
  | .observe _ _ _, l | .store _ _ _ _, l | .rmw _ _ _ _ _, l | .cas _ _ _ _ _ _ _, l | .mutex (.acquire _ _), l | .mutex (.unlock _ _), l | .mutex (.recover _), l => AtomicLeaf Θ.ks l
  | _, _ => False

section
variable {σ : Config (Ctl Θ Empty)} {c c' l : Nat} {q q' : Ctl Θ Empty} {d d' : Demand Θ}

/-- The controller that a request designates is an atomic unit (B7.19; S2 C13.6, C38). -/
theorem Soundly.controller (h : Soundly Γ P B σ) (hm : Moored Θ σ.st) {op : MutexOp (Nat × Nat)} (hq : σ.Q c = some q) (hr : request P q = some (.core (.mutex op))) (hl : controllerAt Θ.L σ.st.S op.value.2 = some l) : OneUnit Θ l := by
  by_cases hn : ∃ m, op = .create m
  · obtain ⟨m, rfl⟩ := hn
    have := (h.legal c q _ hq hr).1.2.2
    replace this : OptP (controllerAt Θ.L σ.st.S m.2) (fun l => AtomicLeaf Θ.ks l ∧ ¬ ZeroAtomic Θ.ks l) False := this
    rw [show controllerAt Θ.L σ.st.S m.2 = some l from hl] at this
    exact this
  · obtain ⟨e, u, y, -, h₂, h₃, h₄⟩ := lock_controlled h hq hr fun m e => hn ⟨m, e⟩
    obtain ⟨s, -, hs⟩ := guard_slot h₄
    exact hm y (List.mem_of_getElem? h₃) s hs l ((controller_of h₄).trans hl)

/-- **An atomic access is on a unit whose size is not zero** (S2 C37.3, C38; B7.19), for each pending request of an accepted program. -/
theorem Soundly.sized (h : Soundly Γ P B σ) (hm : Moored Θ σ.st) (hq : σ.Q c = some q) (hr : request P q = some (.core d)) (ht : d.Touches σ.st l) (hs : d.Shares Θ l) : OneUnit Θ l := by
  have hl := (h.legal c q d hq hr).1.1
  have one : ∀ {ls : List Nat} {p : Nat → Prop}, OptP (unitOf ls) p False → l ∈ ls → p l := fun {ls p} h ht => by
    match ls with
    | [] => cases ht
    | [x] => cases List.mem_singleton.1 ht; exact h
    | _ :: _ :: _ => exact h.elim
  have written : ∀ {ls : List Nat} {o : Option MemOrder} {v : Nat}, WriteDisciplineOK Θ.ks ls o (.rmw v) → l ∈ ls → ¬ ZeroAtomic Θ.ks l := fun {ls o v} h ht => by
    obtain ⟨x, sz, al, rfl, hd, hz, -⟩ := h
    cases List.mem_singleton.1 ht
    rintro ⟨al', e⟩
    rw [hd] at e; cases e; exact hz rfl
  cases d with
  | mutex op => exact h.controller hm hq hr ht
  | observe a p ord => exact ⟨hs, (one hl ht).nonzero⟩
  | store a p ord vs =>
    have hl : WriteSharedCPre Θ.ks σ.st.S c a (region σ.st.S p) ord .store := hl
    exact ⟨hs, hl.discipline.2.1 l ht⟩
  | rmw a p ord f args => exact ⟨hs, written (hl 0).discipline ht⟩
  | cas a p sc fl e v n => exact ⟨hs, (one hl.2 ht).nonzero⟩
  | _ => exact hs.elim

/-- **The context of a pending request has, on each existing leaf that the request accesses, a capability for the mode that it uses** (S2 C22.6, C42, C43), but for a creation, whose transfers are judged one after the other. -/
theorem Soundly.reach (h : Soundly Γ P B σ) (hq : σ.Q c = some q) (hr : request P q = some (.core d)) (ht : d.Touches σ.st l) (hn : ¬ d.Launches) : Access.Allows (cap σ.st.S σ.st.L.reg c l) (d.exerts Θ l) := by
  obtain ⟨hl, hf⟩ := h.legal c q d hq hr
  refine grasps_cap h.kernel h.content.heldAtLeaf hl hf ?_
  cases d with
  | readV | follow => exact ⟨ht, (Classical.em (AtomicLeaf Θ.ks l)).elim .inr fun ha => .inl (ite_eq_right ha)⟩
  | write | transfer => exact ht
  | observe | store | rmw | cas => exact ⟨ht, rfl⟩
  | install a b p => cases ht; exact mem_footprint.2 ⟨hl.1.usable.lt, hl.1.leaf, hl.1.usable.lt, .inl rfl⟩
  | launch => exact absurd trivial hn
  | mutex op => cases op with
    | create => exact ht
    | unlock => exact .inr ⟨ht, rfl⟩
    | acquire | recover => exact ⟨ht, rfl⟩
  | _ => exact ht.elim

theorem Allows.ne_none {v : Option Mode} {m : Mode} (h : Access.Allows v m) : v ≠ none := fun e => by rw [e] at h; exact h

/-- **The capability of another context is compatible with the mode of a pending access** (S2 C43, C45), by the criterion of `Modify`; and by that of `Confined` on such a leaf. -/
theorem Soundly.free (h : Soundly Γ P B σ) (hq : σ.Q c' = some q) (hr : request P q = some (.core d)) (ht : d.Touches σ.st l) (hlt : l < σ.st.S.P.length) (hne : c ≠ c') :
    ¬ IncompatModify (cap σ.st.S σ.st.L.reg c l) (d.exerts Θ l) ∧ (Θ.ks.SharedDiscipline l = some .confined → ¬ IncompatConfined (cap σ.st.S σ.st.L.reg c l) (d.exerts Θ l)) := by
  by_cases hla : d.Launches
  · have hnone : cap σ.st.S σ.st.L.reg c l = none := Classical.byContradiction fun hc => by
      cases d with
      | launch ps s vs =>
        obtain ⟨v, hv, hm⟩ := ht.resolve_right fun h' => absurd hlt (Nat.not_lt.2 h'.1)
        exact launch_excludes h.kernel (h.legal c' q _ hq hr).1.1 hne hc v hv hm
      | _ => exact hla
    rw [hnone]; exact ⟨id, fun _ h => h rfl⟩
  · have hc' := h.reach hq hr ht hla
    have hno := no_rival (l := l) h.kernel h.confined hne
    constructor
    · intro hi
      cases hc : cap σ.st.S σ.st.L.reg c l with
      | none => rw [hc] at hi; exact hi
      | some v =>
        rw [hc] at hi
        refine hno ⟨by rw [hc]; nofun, Allows.ne_none hc', ?_⟩
        rcases hi with hi | hi
        · exact .inl (by rw [hc, hi])
        · exact .inr (.inl (by rw [hi] at hc'; exact ConcurrencyModel.allows_modify hc'))
    · exact fun hd hi => hno ⟨hi, Allows.ne_none hc', .inr (.inr hd)⟩

/-- An access that uses the mode `Observe` on a leaf that is not of the class `Atomic` relies on the protocol of the leaf, if it has one, with an authority that gives a capability there (S2 C35, C43). -/
theorem Soundly.protocol (h : Soundly Γ P B σ) (hm : Moored Θ σ.st) (hq : σ.Q c = some q) (hr : request P q = some (.core d)) (ht : d.Touches σ.st l) (ho : d.exerts Θ l = .observe) (hs : Θ.ks.SharedDiscipline l = some .synchronized) : ∃ a, Capable σ.st.kern c a l ∧ Θ.Protocol σ.st.kern c a l := by
  obtain ⟨⟨hpre, henc, hcon⟩, -⟩ := h.legal c q d hq hr
  have hna : ¬ AtomicLeaf Θ.ks l := fun ha => by unfold AtomicLeaf at ha; rw [hs] at ha; cases ha
  have free : ∀ (he : Enabled d σ.st) (o : Obs), Shape σ.st.S d o → ∀ lbl ∈ labels σ.st c d o, RightsReadFree Θ.ks Θ.L σ.st.kern lbl := fun he o ho lbl hm => (henc he o ho lbl hm).2.2
  have able : ∀ {a}, ExerFree σ.st.S σ.st.L.reg c a .observe → effective σ.st.S.flat a l ≠ none → Capable σ.st.kern c a l := fun hx he => ⟨.observe, capAttr_of_exerFree h.kernel.1.1.1 hx, allows_observe he⟩
  cases d with
  | readV a p | follow a p s =>
    have hx : ExerFree σ.st.S σ.st.L.reg c a .observe := free trivial (.content (List.replicate (region σ.st.S p).length 0)) (by simp [Shape]) _ (.head _)
    exact ⟨a, able hx (hpre.effectivePresent l ht), hcon.2.1 l ht hs⟩
  | store a p ord vs =>
    have hx : ExerFree σ.st.S σ.st.L.reg c a .observe := free trivial .none rfl _ (.head _)
    exact ⟨a, able hx (hpre.o11.effectivePresent l ht), hcon.2.1 l ht hs⟩
  | observe a p ord =>
    exfalso
    have hu : OptP (unitOf (region σ.st.S p)) (fun l => ReadSharedPre Θ.ks σ.st.S c a l ord) False := hpre
    cases hru : unitOf (region σ.st.S p) with
    | none => rw [hru] at hu; exact hu
    | some l' => rw [hru] at hu; rw [Demand.Touches, unitOf_eq hru] at ht; cases List.mem_singleton.1 ht; obtain ⟨sz, al, h'⟩ := hu.atomic; rw [hs] at h'; cases h'
  | cas a p sc fl q e n =>
    exfalso
    have hu : OptP (unitOf (region σ.st.S p)) (fun l => ReadSharedPre Θ.ks σ.st.S c a l fl) False := hpre.2
    cases hru : unitOf (region σ.st.S p) with
    | none => rw [hru] at hu; exact hu
    | some l' => rw [hru] at hu; rw [Demand.Touches, unitOf_eq hru] at ht; cases List.mem_singleton.1 ht; obtain ⟨sz, al, h'⟩ := hu.atomic; rw [hs] at h'; cases h'
  | rmw a p ord f args =>
    exfalso
    obtain ⟨l', sz, al, hreg, hdis, -⟩ := (hpre 0).discipline
    rw [Demand.Touches, hreg] at ht; cases List.mem_singleton.1 ht; rw [hs] at hdis; cases hdis
  | mutex op => exact absurd (h.controller hm hq hr ht).1 hna
  | write | transfer | install | launch => cases ho
  | _ => exact ht.elim

/-- **Two contexts have not both a pending request on one existing leaf, if one of them can write there and one of the accesses is not atomic** (B7.22; P37; S2 C33, C35, C43–C46, C51.2(c–d)). -/
theorem Soundly.apart_all (h : Soundly Γ P B σ) (hm : Moored Θ σ.st) (hex : Excludes Θ) (hne : c ≠ c') (hq : σ.Q c = some q) (hr : request P q = some (.core d)) (hq' : σ.Q c' = some q') (hr' : request P q' = some (.core d')) (hB : P.Discreet B) (ht : d.Touches σ.st l) (ht' : d'.Touches σ.st l) (hlt : l < σ.st.S.P.length)
    (hw : d.Writes σ.st l ∨ d'.Writes σ.st l) (hs : ¬ d.Shares Θ l ∨ ¬ d'.Shares Θ l) : False := by
  have two : ∀ {c c' : Nat} {q q' : Ctl Θ Empty} {d d' : Demand Θ}, c ≠ c' → σ.Q c = some q → request P q = some (.core d) → σ.Q c' = some q' → request P q' = some (.core d') → d.Touches σ.st l → d'.Touches σ.st l → ¬ d.Launches ∧ d.exerts Θ l = .observe ∧ Θ.ks.SharedDiscipline l ≠ some .confined := by
    intro c c' q q' d d' hne hq hr hq' hr' ht ht'
    obtain ⟨h₁, h₂⟩ := h.free (c := c') hq hr ht hlt (Ne.symm hne)
    have hnl' : d.Launches → ¬ d'.Launches := fun g₁ g₂ => by
      have e₁ := h.worded.asks hB hq hr
      have e₂ := h.worded.asks hB hq' hr'
      cases d with
      | launch => cases d' with
        | launch => exact hne (e₁.trans e₂.symm)
        | _ => exact g₂
      | _ => exact g₁
    have hcap : cap σ.st.S σ.st.L.reg c' l ≠ none ∨ d'.Launches := (Classical.em d'.Launches).elim .inr fun hn => .inl (Allows.ne_none (h.reach hq' hr' ht' hn))
    have hd : ¬ d.Launches := fun hl => by
      have h₃ := hcap.resolve_right (hnl' hl)
      cases d with
      | launch =>
        cases hc : cap σ.st.S σ.st.L.reg c' l with
        | none => exact h₃ hc
        | some v => rw [hc] at h₁; exact h₁ (.inr rfl)
      | _ => exact hl
    have hd' : ¬ d'.Launches := fun hl => by
      obtain ⟨h₃, -⟩ := h.free (c := c) hq' hr' ht' hlt hne
      have h₄ := Allows.ne_none (h.reach hq hr ht hd)
      cases d' with
      | launch =>
        cases hc : cap σ.st.S σ.st.L.reg c l with
        | none => exact h₄ hc
        | some v => rw [hc] at h₃; exact h₃ (.inr rfl)
      | _ => exact hl
    have h₃ := hcap.resolve_right hd'
    refine ⟨hd, ?_, fun hdc => h₂ hdc h₃⟩
    cases hc : cap σ.st.S σ.st.L.reg c' l with
    | none => exact absurd hc h₃
    | some v =>
      rw [hc] at h₁
      cases he : d.exerts Θ l with
      | observe => rfl
      | modify => exact absurd (.inr he) h₁
  obtain ⟨-, o₁, nc⟩ := two hne hq hr hq' hr' ht ht'
  obtain ⟨-, o₂, -⟩ := two (Ne.symm hne) hq' hr' hq hr ht' ht
  by_cases ha : AtomicLeaf Θ.ks l
  · -- both accesses are atomic
    have shares : ∀ {d : Demand Θ}, d.Touches σ.st l → d.exerts Θ l = .observe → d.Shares Θ l := fun {d} ht ho => by
      cases d with
      | readV | follow => rw [Demand.exerts, ite_eq_left ha] at ho; cases ho
      | mutex op => cases op with
        | create => cases ho
        | _ => exact ha
      | observe | store | rmw | cas => exact ha
      | write | transfer | install | launch => cases ho
      | _ => exact ht.elim
    exact hs.elim (fun h' => h' (shares ht o₁)) fun h' => h' (shares ht' o₂)
  · -- one of them is a shared write, so the leaf has a protocol
    have sync : ∀ {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ}, σ.Q c = some q → request P q = some (.core d) → d.Touches σ.st l → d.exerts Θ l = .observe → d.Writes σ.st l → Θ.ks.SharedDiscipline l = some .synchronized := fun {c q d} hq hr ht ho hw => by
      have hl := (h.legal c q d hq hr).1
      cases d with
      | store a p ord vs =>
        have h₁ := (show WriteSharedCPre Θ.ks σ.st.S c a (region σ.st.S p) ord .store from hl.1).discipline.1 l ht
        cases hd : Θ.ks.SharedDiscipline l with
        | none => exact absurd hd h₁
        | some x => cases x with
          | confined => exact absurd hd nc
          | synchronized => rfl
          | atomic sz al => exact absurd (by unfold AtomicLeaf; rw [hd]; rfl) ha
      | rmw a p ord f args => obtain ⟨l', sz, al, hreg, hdis, -⟩ := (show WriteSharedCPre Θ.ks σ.st.S c a (region σ.st.S p) (some ord) (.rmw 0) from hl.1 0).discipline; rw [Demand.Touches, hreg] at ht; cases List.mem_singleton.1 ht; exact absurd (by unfold AtomicLeaf; rw [hdis]; rfl) ha
      | cas a p sc fl q e n =>
        have hu : OptP (unitOf (region σ.st.S p)) (fun l => ReadSharedPre Θ.ks σ.st.S c a l fl) False := hl.1.2
        cases hru : unitOf (region σ.st.S p) with
        | none => rw [hru] at hu; exact hu.elim
        | some l' => rw [hru] at hu; rw [Demand.Touches, unitOf_eq hru] at ht; cases List.mem_singleton.1 ht; obtain ⟨sz, al, h'⟩ := hu.atomic; exact absurd (by unfold AtomicLeaf; rw [h']; rfl) ha
      | mutex op => exact absurd (h.controller hm hq hr ht).1 ha
      | write | transfer | install | launch => cases ho
      | _ => exact hw.elim
    have hsy : Θ.ks.SharedDiscipline l = some .synchronized := hw.elim (sync hq hr ht o₁) (sync hq' hr' ht' o₂)
    obtain ⟨a, g₁, g₂⟩ := h.protocol hm hq hr ht o₁ hsy
    obtain ⟨b, g₃, g₄⟩ := h.protocol hm hq' hr' ht' o₂ hsy
    exact hex σ.st.kern c c' a b l h.kernel.1.1 h.kernel.1.2.1 hne hsy g₁ g₃ ⟨g₂, g₄⟩

end

end Ern.ControlFlow
