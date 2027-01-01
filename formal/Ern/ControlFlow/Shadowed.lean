import Ern.ControlFlow.Omitted

/-!
# The next step of a window without some of its steps (B1.5; B7.26–29; B8.4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5, B7.26–29 and B8.4. How the configuration of `Shadow` follows the execution over one entry: `Shadow.idle` where nothing happens; `Shadow.left` where the step is left out; `Shadow.tau` and `Shadow.done` where it is kept, and its image done.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {K : Nat → Prop} {φ : Relabel} {gA gP gF : Nat → Nat} {i x n k : Nat} {σ : Config (Ctl Θ Empty)}

theorem Unspoiled.prev {Q : Demand Θ → SC → Nat → Prop} {l : Nat} (h : Unspoiled cfg acts K Q i (k + 1) l) : Unspoiled cfg acts K Q i k l := fun j h₁ h₂ => h j h₁ (Nat.lt_succ_of_lt h₂)

theorem AllKept.prev {c : Nat} (h : AllKept cfg acts more K i (k + 1) c) : AllKept cfg acts more K i k c := fun j h₁ h₂ => h j h₁ (Nat.lt_succ_of_lt h₂)

/-- A step that is left out, or that creates nothing, adds no identity that remains. -/
theorem survivors_same (hA : K k → (cfg (k + 1)).st.S.A.length = (cfg k).st.S.A.length) (hP : K k → (cfg (k + 1)).st.S.P.length = (cfg k).st.S.P.length) : Survivors cfg K i (k + 1) = Survivors cfg K i k := by
  unfold Survivors
  congr 1
  · exact funext fun a => propext (retained_step.trans ⟨fun h => h.resolve_right fun ⟨_, h₁, h₂, h₃⟩ => by have := hA h₁; omega, .inl⟩)
  · exact funext fun a => propext (retained_step.trans ⟨fun h => h.resolve_right fun ⟨_, h₁, h₂, h₃⟩ => by have := hP h₁; omega, .inl⟩)

/-- What the entries before `k` have left out, they have left out before `k + 1`. -/
theorem Shadow.ended_on (hs : Shadow cfg acts more K P B φ gA gP gF i k σ) {c : Nat} (h : JoinEnabled (cfg k).st.S c) : JoinEnabled σ.st.S c ∨ ∃ y, i ≤ y ∧ y < k + 1 ∧ ¬ K y ∧ ∃ o st st', annals cfg acts more y = some (.done c .finish o st st') :=
  (hs.ended c h).imp_right fun ⟨y, h₁, h₂, h₃⟩ => ⟨y, h₁, Nat.lt_succ_of_lt h₂, h₃⟩

/-- **Where nothing happens** (B1.8). -/
theorem Shadow.idle (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hik : i ≤ k) (hkn : k < n) (hs : Shadow cfg acts more K P B φ gA gP gF i k σ) (ha : going acts k = none) : Shadow cfg acts more K P B φ gA gP gF i (k + 1) σ := by
  have hr := h.rest k ha
  have hS := survivors_same (cfg := cfg) (K := K) (i := i) (k := k) (fun _ => by rw [hr]) fun _ => by rw [hr]
  have num : ∀ {f : Config (Ctl Θ Empty) → Nat} {g r : Nat → Nat}, Numbering (fun k => f (cfg k)) g r K i n → g (k + 1) = g k := fun {f g r} hn => by
    by_cases hK : K k
    · rw [hn.kept k hik hkn hK, hr]; omega
    · exact hn.left k hik hkn hK
  refine ⟨?_, .skip hs.replay fun _ => ha, hs.arrives, hs.auths.trans (num (f := fun σ => σ.st.S.A.length) ω.auths).symm, hs.places.trans (num (f := fun σ => σ.st.S.P.length) ω.places).symm, hs.frames.trans (num (f := fun σ => σ.st.S.nF) ω.frames).symm, fun c hc q hq => ?_, by rw [hS, hr]; exact fun p hp hw => hs.housed p hp hw.prev, fun c hc => hs.still c fun j h₁ h₂ => hc j h₁ (Nat.lt_succ_of_lt h₂), fun c hc => ?_, fun e v he hn => ?_⟩
  · rw [hS, hr]; exact hs.like.fewer (fun _ => .prev) (fun _ => .prev) (fun _ h => ⟨h.1, h.2.prev⟩) fun _ => .prev
  · rw [hr] at hq; rw [hS]; exact hs.inside c hc.prev q hq
  · rw [hr] at hc; exact hs.ended_on hc
  · obtain ⟨y, u, h₁, h₂, h₃, h₄, h₅⟩ := hs.grants e v he (by rw [hr] at hn; exact hn)
    refine ⟨y, u, h₁, Nat.lt_succ_of_lt h₂, h₃, h₄, fun j hj hjk u' => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hj' | rfl
    · exact h₅ j hj hj' u'
    · constructor
      · rintro ⟨_, _, _, _, _, hH, -⟩; obtain ⟨⟨_, _, h'⟩, -⟩ := h.logged _ _ _ _ _ _ hH; rw [ha] at h'; cases h'
      · rintro ⟨_, _, _, _, _, _, hH, -⟩; obtain ⟨⟨_, _, h'⟩, -⟩ := h.logged _ _ _ _ _ _ hH; rw [ha] at h'; cases h'

/-- What the fragment says of the request of a step where a second context has existed (B1.5; B7.3). -/
theorem Soundly.plain (hB : Fragment B P) (hσ : Soundly Γ P B σ) (hC : 2 ≤ σ.st.S.C.length) {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core d)) :
    Program.Asks B c σ.st d ∧ d.Unbooted ∧ ¬ d.Stores ∧ (∀ m, d ≠ .mutex (.create m)) ∧ (d.Launches ∨ (∃ a p, d = .pin a p) → c = 0) ∧ (B.reads = true → ¬ d.Unmakes) := by
  have ha := hσ.worded.asks hB.discreet hq hr
  refine ⟨ha, ?_, ?_, ?_, ?_, ?_⟩
  · cases d <;> first | exact trivial | (have := ha.2; omega)
  · intro h; cases d <;> first | exact h.elim | (have := ha.2; omega)
  · rintro m rfl; have := ha.2; omega
  · rintro (h | ⟨_, _, rfl⟩)
    · cases d <;> first | exact h.elim | exact ha
    · exact ha
  · intro hb h; cases d <;> first | exact h.elim | (rw [show B.reads = false from ha] at hb; cases hb)

/-- The lock that a request puts at disposal, or takes, has a controller (S2 C16–C18). -/
theorem lock_controlled (hσ : Soundly Γ P B σ) {c : Nat} {q : Ctl Θ Empty} {op : MutexOp (Nat × Nat)} (hq : σ.Q c = some q) (hr : request P q = some (.core (.mutex op))) (hn : ∀ m, op ≠ .create m) : ∃ e u y, lockAt Θ.L σ.st.S σ.st.L.reg op.value.2 = some e ∧ controllerAt Θ.L σ.st.S op.value.2 = some u ∧ σ.st.L.reg[e]? = some y ∧
    guardOf Θ.L σ.st.S op.value.2 = some y.guarded := by
  have hl := (hσ.legal c q _ hq hr).1.1
  have key : ∀ m, OptP (lockAt Θ.L σ.st.S σ.st.L.reg m) (fun e => ∃ y, σ.st.L.reg[e]? = some y ∧ CtrlRight Θ.L σ.st.S y (σ.st.S.view c).top) False → ∃ e u y, lockAt Θ.L σ.st.S σ.st.L.reg m = some e ∧ controllerAt Θ.L σ.st.S m = some u ∧ σ.st.L.reg[e]? = some y ∧ guardOf Θ.L σ.st.S m = some y.guarded := fun m h => by
    cases he : lockAt Θ.L σ.st.S σ.st.L.reg m with
    | none => rw [he] at h; exact h.elim
    | some e =>
      rw [he] at h
      obtain ⟨y, hy, hct⟩ := h
      obtain ⟨y', hy', hg⟩ := lockAt_some he
      cases Option.some.inj (hy.symm.trans hy')
      unfold CtrlRight at hct
      rw [controller_of hg] at hct
      cases hu : controllerAt Θ.L σ.st.S m with
      | none => rw [hu] at hct; exact hct.elim
      | some u => exact ⟨e, u, y, rfl, rfl, hy, hg⟩
  have mono : ∀ {o : Option Nat} {p r : Nat → Prop}, (∀ a, p a → r a) → OptP o p False → OptP o r False := fun {o p r} h h' => by cases o <;> first | exact h' | exact h _ h'
  cases op with
  | create m => exact absurd rfl (hn m)
  | acquire m s => exact key m.2 (mono (fun e ⟨y, hy, _, hc, _⟩ => ⟨y, hy, hc⟩) hl)
  | unlock m g => exact key m.2 (mono (fun e ⟨⟨y, _, hy, _, _, _, hc, _⟩, _⟩ => ⟨y, hy, hc⟩) hl)
  | recover m => exact key m.2 (mono (fun e ⟨y, hy, _, _, _, hc⟩ => ⟨y, hy, hc⟩) hl)

/-- **A lock that is at disposal after a step** (S2 C16–C18): the step has put it at disposal, or it was at disposal before, and the step has done nothing of it. -/
theorem disposal_step (h : Unrolled P cfg acts more) (hσ : Soundly Γ P B (cfg k)) {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} {o : Obs} {lbls : List Label} {new : Option Nat} (ha : going acts k = some (.op c (.core d) o lbls new)) (hq : (cfg k).Q c = some q) (hr : request P q = some (.core d))
    {w : Edge × Option LVal} (hs : Succ c d (cfg k).st o w (cfg (k + 1)).st) (hcr : ∀ m, d ≠ .mutex (.create m)) {e : Nat} (hn : ∀ x, (cfg (k + 1)).st.L.reg[e]? = some x → x.grant = none) :
    (∃ u, Relinquishes (annals cfg acts more) k e u) ∨ (∀ x, (cfg k).st.L.reg[e]? = some x → x.grant = none) ∧ ∀ u', ¬ Relinquishes (annals cfg acts more) k e u' ∧ ¬ Seizes (annals cfg acts more) k e u' := by
  have hlog := h.log k c d o lbls new ha
  have hg := succ_grants hs hcr e
  -- the step says what it does of this lock
  have only : ∀ {e'}, (∀ op, d = .mutex op → lockAt Θ.L (cfg k).st.S (cfg k).st.L.reg op.value.2 = some e' → e' ≠ e) → ∀ u', ¬ Relinquishes (annals cfg acts more) k e' u' ∧ ¬ Seizes (annals cfg acts more) k e' u' ∨ e' ≠ e := fun {e'} h' u' => by
    by_cases he : e' = e
    · subst he
      refine .inl ⟨?_, ?_⟩
      · rintro ⟨_, op, _, _, _, hH, -, hl, -⟩; rw [hlog] at hH; cases hH; exact h' op rfl hl rfl
      · rintro ⟨_, m, s, _, _, _, hH, hl, -⟩; rw [hlog] at hH; cases hH; exact h' _ rfl hl rfl
    · exact .inr he
  have apart : (∀ op, d = .mutex op → lockAt Θ.L (cfg k).st.S (cfg k).st.L.reg op.value.2 = some e → False) → ∀ u', ¬ Relinquishes (annals cfg acts more) k e u' ∧ ¬ Seizes (annals cfg acts more) k e u' := fun h' u' =>
    (only (e' := e) (fun op ho hl _ => h' op ho hl) u').resolve_right fun hne => hne rfl
  by_cases hd : ∃ op, d = .mutex op
  · obtain ⟨op, rfl⟩ := hd
    obtain ⟨e₀, u, y, h₁, h₂, h₃, -⟩ := lock_controlled hσ hq hr fun m e => hcr m (by rw [e])
    by_cases he : e = e₀
    · subst he
      cases op with
      | create m => exact absurd rfl (hcr m)
      | acquire m s =>
        exfalso
        replace h₁ : lockAt Θ.L (cfg k).st.S (cfg k).st.L.reg m.2 = some e := h₁
        simp only [Demand.Records, h₁, ite_true, h₃, Option.map_some] at hg
        cases hn _ hg
      | unlock m g => exact .inl ⟨u, c, _, _, _, _, hlog, .inl ⟨m, g, rfl⟩, h₁, h₂⟩
      | recover m => exact .inl ⟨u, c, _, _, _, _, hlog, .inr ⟨m, rfl⟩, h₁, h₂⟩
    · refine .inr ⟨fun x hx => hn x ?_, apart fun op ho hl => ?_⟩
      · rw [hg, ← hx]
        cases op with
        | create m => exact absurd rfl (hcr m)
        | acquire m | unlock m | recover m => replace h₁ : lockAt Θ.L (cfg k).st.S (cfg k).st.L.reg m.2 = some e₀ := h₁; simp only [Demand.Records, h₁, he, ite_false]
      · cases ho; rw [h₁] at hl; exact he (Option.some.inj hl).symm
  · refine .inr ⟨fun x hx => hn x ?_, apart fun op ho _ => hd ⟨op, ho⟩⟩
    rw [hg, ← hx]
    cases d <;> first | rfl | exact absurd ⟨_, rfl⟩ hd

/-- **Where the step is left out** (B1.5; B7.26–29): the configuration stays beside that of the execution. -/
theorem Shadow.left (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hik : i ≤ k) (hkn : k < n) (hC : 2 ≤ (cfg k).st.S.C.length) (hs : Shadow cfg acts more K P B φ gA gP gF i k σ) (hK : ¬ K k) {a : Act Θ Empty} (ha : going acts k = some a) :
    Shadow cfg acts more K P B φ gA gP gF i (k + 1) σ := by
  have hσ := (h.arrives k).soundly hA hB
  have hstep := h.step k a ha
  have hwho := h.who k a ha
  have hS := survivors_same (cfg := cfg) (K := K) (i := i) (k := k) (fun h => absurd h hK) fun h => absurd h hK
  -- the acting context is no longer one whose steps are all kept
  have hself : ∀ {e}, AllKept cfg acts more K i (k + 1) e → e ≠ a.ctx := fun {e} he hc => hK (he k hik (Nat.lt_succ_self k) (.inl (hc ▸ hwho)))
  -- nor is the context that it creates
  have hborn : ∀ {e}, AllKept cfg acts more K i (k + 1) e → a.Launches → e ≠ (cfg k).st.S.C.length := fun {e} he hl hc => by
    refine hK (he k hik (Nat.lt_succ_self k) (.inr ?_))
    cases a with
    | op c r o lbls new => cases r with
      | ext y => exact y.elim
      | core d => cases d <;> first | exact hl.elim | exact ⟨_, _, _, _, _, _, _, h.log k _ _ _ _ _ ha, hc.symm⟩
    | _ => exact hl.elim
  have hin : ∀ c, AllKept cfg acts more K i (k + 1) c → ∀ q, (cfg (k + 1)).Q c = some q → q.Inside (Survivors cfg K i (k + 1)) .none [] := fun c hc q hq => by
    rw [hS]
    rcases others_cases hstep (hself hc) with e | ⟨hl, e, -⟩
    · rw [e] at hq; exact hs.inside c hc.prev q hq
    · exact absurd e (hborn hc hl)
  have rest : ∀ {Q : Demand Θ → SC → Nat → Prop} {l}, Unspoiled cfg acts K Q i (k + 1) l → ∀ c d o lbls new, a = .op c (.core d) o lbls new → ¬ Q d (cfg k).st.S l := fun hu c d o lbls new e => hu k hik (Nat.lt_succ_self k) hK c d o lbls new (e ▸ ha)
  refine ⟨?_, .skip hs.replay fun h => absurd h hK, hs.arrives, hs.auths.trans (ω.auths.left k hik hkn hK).symm, hs.places.trans (ω.places.left k hik hkn hK).symm, hs.frames.trans (ω.frames.left k hik hkn hK).symm, hin, ?_, fun c hc => hs.still c fun j h₁ h₂ => hc j h₁ (Nat.lt_succ_of_lt h₂), fun e he => ?_, fun e v he hn => ?_⟩
  · rw [hS]
    rcases step_shapes hstep with ⟨c, q, q', hq, hc, hσ'⟩ | ⟨c, q, d, o, w, rfl, hq, hr, -, hsu, hσ'⟩
    · have hac : a.ctx = c := by rcases hc with ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rfl
      rw [hσ']
      exact (hs.like.fewer (fun _ => .prev) (fun _ => .prev) (fun _ h => ⟨h.1, h.2.prev⟩) (fun _ h => h)).local_aside fun e he => ⟨he.prev, hac ▸ hself he⟩
    · obtain ⟨-, -, hns, hcr, h0, hum⟩ := hσ.plain hB hC hq hr
      rw [hσ']
      refine hs.like.aside hσ.content hA.contract.disjoint hr hsu hns hcr (fun l _ hl => ⟨hl.prev, rest hl _ _ _ _ _ rfl⟩) (fun l _ hl => ⟨hl.prev, rest hl _ _ _ _ _ rfl⟩) (fun l _ hl => ⟨⟨hl.1, hl.2.prev⟩, rest hl.2 _ _ _ _ _ rfl, hum hl.1⟩) (fun e he => ⟨he.prev, hself he, fun hl => hborn he ?_⟩) h0
      cases d <;> first | exact hl.elim | exact trivial
  · rw [hS]
    rcases step_shapes hstep with ⟨c, q, q', hq, hc, hσ'⟩ | ⟨c, q, d, o, w, rfl, hq, hr, -, hsu, hσ'⟩
    · rw [hσ']; exact fun p hp hw => hs.housed p hp hw.prev
    · exact hs.housed.left hsu (fun p hp => hs.like.twin.trees.dom p hp) fun p _ hw => ⟨hw.prev, rest hw _ _ _ _ _ rfl⟩
  · rcases step_shapes hstep with ⟨c, q, q', hq, hc, hσ'⟩ | ⟨c, q, d, o, w, rfl, hq, hr, -, hsu, hσ'⟩
    · rw [hσ'] at he; exact hs.ended_on he
    · rcases (ended_step hσ.kernel hsu e).2 he with he | ⟨rfl, rfl⟩
      · exact hs.ended_on he
      · exact .inr ⟨k, hik, Nat.lt_succ_self k, hK, _, _, _, h.log k _ _ _ _ _ ha⟩
  · have older : (∀ x, (cfg k).st.L.reg[e]? = some x → x.grant = none) → (∀ u', ¬ Relinquishes (annals cfg acts more) k e u' ∧ ¬ Seizes (annals cfg acts more) k e u') → ∃ y u, i ≤ y ∧ y < k + 1 ∧ ¬ K y ∧ Relinquishes (annals cfg acts more) y e u ∧
        ∀ j, y < j → j < k + 1 → ∀ u', ¬ Relinquishes (annals cfg acts more) j e u' ∧ ¬ Seizes (annals cfg acts more) j e u' := fun g₁ g₂ => by
      obtain ⟨y, u, h₁, h₂, h₃, h₄, h₅⟩ := hs.grants e v he g₁
      refine ⟨y, u, h₁, Nat.lt_succ_of_lt h₂, h₃, h₄, fun j hj hjk u' => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hj' | rfl
      · exact h₅ j hj hj' u'
      · exact g₂ u'
    rcases step_shapes hstep with ⟨c, q, q', hq, hc, hσ'⟩ | ⟨c, q, d, o, w, rfl, hq, hr, -, hsu, hσ'⟩
    · refine older (by rw [hσ'] at hn; exact hn) fun u' => ⟨?_, ?_⟩
      · rintro ⟨_, _, _, _, _, hH, -⟩; obtain ⟨⟨_, _, h'⟩, -⟩ := h.logged _ _ _ _ _ _ hH; rw [ha] at h'; rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases h'
      · rintro ⟨_, _, _, _, _, _, hH, -⟩; obtain ⟨⟨_, _, h'⟩, -⟩ := h.logged _ _ _ _ _ _ hH; rw [ha] at h'; rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases h'
    · obtain ⟨-, -, -, hcr, -⟩ := hσ.plain hB hC hq hr
      rcases disposal_step h hσ ha hq hr hsu hcr hn with ⟨u, hu⟩ | ⟨g₁, g₂⟩
      · exact ⟨k, u, hik, Nat.lt_succ_self k, hK, hu, fun j h₁ h₂ => by omega⟩
      · exact older g₁ g₂

/-! ## The identities that the kept contexts name (B1.5; B4.5.1) -/

/-- What the state stores shows identities of the correspondence only (B1.4.2–5; B6.3.5). -/
theorem Likeness.opens {RA R C H U Q : Nat → Prop} {σ₁ σ₂ : Config (Ctl Θ Empty)} (h : Likeness φ RA R C H U Q σ₁ σ₂) (hk : KInvCA σ₁.st.S) (hk' : KInvCA σ₂.st.S) : Open σ₁.st.S ⟨RA, R⟩ := by
  refine ⟨fun y l hy => ⟨h.held y l hy, fun s q hq => ?_⟩, fun p q hp hq => (h.twin.trees.parts hp _ q (Nat.lt_succ_self q) hq).1⟩
  obtain ⟨z, hz, -⟩ := id hy
  have hlt := (h.into y (h.held y l hy)).2
  obtain ⟨g₁, g₂⟩ := h.spread y l hy z _ hz (List.getElem?_eq_getElem hlt)
  exact (pointee_over h.twin.trees hk.1.1.2 hk'.1.1.2 (descends_of hk) hz (List.getElem?_eq_getElem hlt) g₁ g₂ s).2 q hq

theorem acting_control {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) .typed σ a (.running σ')) : ∃ q, σ.Q a.ctx = some q := by
  rcases step_shapes h with ⟨c, q, q', hq, ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩, -⟩ | ⟨c, q, d, o, w, rfl, hq, -⟩ <;> exact ⟨q, hq⟩

/-- **After a kept step, the contexts whose steps are all kept name identities that remain** (B1.5; B4.5.1; B7.3). -/
theorem inside_kept (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (hik : i ≤ k) (hK : K k) {a : Act Θ Empty} (ha : going acts k = some a) (hC : 2 ≤ (cfg k).st.S.C.length) (hac : AllKept cfg acts more K i k a.ctx) (ho : Open (cfg k).st.S (Survivors cfg K i k))
    (hin : ∀ c, AllKept cfg acts more K i k c → ∀ q, (cfg k).Q c = some q → q.Inside (Survivors cfg K i k) .none []) : ∀ c, AllKept cfg acts more K i (k + 1) c → ∀ q, (cfg (k + 1)).Q c = some q → q.Inside (Survivors cfg K i (k + 1)) .none [] := by
  have hstep := h.step k a ha
  have hσ := (h.arrives k).soundly hA hB
  have hcn := h.counted k
  have mA : ∀ k, (cfg k).st.S.A.length ≤ (cfg (k + 1)).st.S.A.length := fun k => (h.counted k).auths
  have mP : ∀ k, (cfg k).st.S.P.length ≤ (cfg (k + 1)).st.S.P.length := fun k => (h.counted k).places
  -- the identities of the steps left out are hidden
  let HA : Nat → Prop := fun a => a < (cfg k).st.S.A.length ∧ ¬ (Survivors cfg K i k).auth a
  let HP : Nat → Prop := fun a => a < (cfg k).st.S.P.length ∧ ¬ (Survivors cfg K i k).place a
  have ltA : ∀ {a}, (Survivors cfg K i k).auth a → a < (cfg k).st.S.A.length := fun h => h.lt (f := fun k => (cfg k).st.S.A.length) mA hik
  have ltP : ∀ {a}, (Survivors cfg K i k).place a → a < (cfg k).st.S.P.length := fun h => h.lt (f := fun k => (cfg k).st.S.P.length) mP hik
  have e₁ : shown (cfg k).st.S HA HP = Survivors cfg K i k := by
    show IdSet.mk _ _ = IdSet.mk _ _
    congr 1
    · exact funext fun a => propext ⟨fun ⟨h₁, h₂⟩ => Classical.byContradiction fun hn => h₂ ⟨h₁, hn⟩, fun h => ⟨ltA h, fun h' => h'.2 h⟩⟩
    · exact funext fun a => propext ⟨fun ⟨h₁, h₂⟩ => Classical.byContradiction fun hn => h₂ ⟨h₁, hn⟩, fun h => ⟨ltP h, fun h' => h'.2 h⟩⟩
  have e₂ : (shown (cfg (k + 1)).st.S HA HP).Le (Survivors cfg K i (k + 1)) := by
    constructor
    · rintro a ⟨h₁, h₂⟩
      by_cases hlt : a < (cfg k).st.S.A.length
      · exact (retained_step (f := fun k => (cfg k).st.S.A.length)).2 (.inl (Classical.byContradiction fun hn => h₂ ⟨hlt, hn⟩))
      · exact (retained_step (f := fun k => (cfg k).st.S.A.length)).2 (.inr ⟨hik, hK, Nat.le_of_not_lt hlt, h₁⟩)
    · rintro a ⟨h₁, h₂⟩
      by_cases hlt : a < (cfg k).st.S.P.length
      · exact (retained_step (f := fun k => (cfg k).st.S.P.length)).2 (.inl (Classical.byContradiction fun hn => h₂ ⟨hlt, hn⟩))
      · exact (retained_step (f := fun k => (cfg k).st.S.P.length)).2 (.inr ⟨hik, hK, Nat.le_of_not_lt hlt, h₁⟩)
  intro c hc q hq
  refine Ctl.Inside.mono e₂ ?_
  by_cases hca : c = a.ctx
  · subst hca
    obtain ⟨q₀, hq₀⟩ := acting_control hstep
    exact inside_next hA.grounded.funs hstep (fun _ h => h.1) (fun _ h => h.1) (fun _ => by rw [e₁]; exact ho) hq₀ (hσ.begun (by omega) hq₀) (by rw [e₁]; exact hin _ hac q₀ hq₀) q hq
  · exact inside_other hA.grounded.funs hstep (fun _ h => h.1) (fun _ h => h.1) hca hq (fun q₀ hq₀ => by rw [e₁]; exact hin c hc.prev q₀ hq₀) fun _ _ q₀ hq₀ => by rw [e₁]; exact hin _ hac q₀ hq₀

/-- The context of a kept step has all its steps kept (B7.26–29). -/
theorem Omission.whole (ω : Omission cfg acts more K φ gA gP gF i x n) (hkn : k < n) (hK : K k) {c : Nat} (hw : doer acts more k = some c) : AllKept cfg acts more K i k c := fun j hij hjk h' => by
  refine ω.closed j k hij hkn (.single ?_) hK
  rcases h' with h' | ⟨c', ps, s, vs, o', st, st', hb, e⟩
  · exact .own hjk h' hw
  · subst e; exact .created hjk hb hw

/-! ## The image of a kept step (B1.5) -/

/-- **A kept step without request** (B1.1.3; B1.5): the same one is done beside. -/
theorem Shadow.tau (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hik : i ≤ k) (hkn : k < n) (hC : 2 ≤ (cfg k).st.S.C.length) (hs : Shadow cfg acts more K P B φ gA gP gF i k σ) (hK : K k) {a : Act Θ Empty} (ha : going acts k = some a)
    {c : Nat} {q q' : Ctl Θ Empty} (hq : (cfg k).Q c = some q) (hc : a = .tau c ∧ tauStep q = some q' ∨ a = .complete ∧ c = 0 ∧ q.phase = .returned ∧ q' = { q with phase := .completed }) (he : cfg (k + 1) = (cfg k).next c ⟨some q', none⟩ (cfg k).st) :
    ∃ σ', Shadow cfg acts more K P B φ gA gP gF i (k + 1) σ' := by
  have hac : a.ctx = c := by rcases hc with ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> rfl
  have hw := ω.whole hkn hK (h.who k a ha)
  have hst : (cfg (k + 1)).st = (cfg k).st := by rw [he]; rfl
  have hS := survivors_same (cfg := cfg) (K := K) (i := i) (k := k) (fun _ => by rw [hst]) fun _ => by rw [hst]
  have num : ∀ {f : SC → Nat} {g r : Nat → Nat}, Numbering (fun k => f (cfg k).st.S) g r K i n → g (k + 1) = g k := fun {f g r} hn => by rw [hn.kept k hik hkn hK, hst]; omega
  have hσ := (h.arrives k).soundly hA hB
  have hσ' := hs.arrives.soundly hA hB
  have hqσ : σ.Q c = some (q.over φ) := by rw [hs.like.control c (hac ▸ hw), hq]; rfl
  obtain ⟨hstep, him⟩ : Step P (Ext.empty Θ) .typed σ a (.running (σ.next c ⟨some (q'.over φ), none⟩ σ.st)) ∧ a.Image φ a := by
    rcases hc with ⟨rfl, ht⟩ | ⟨rfl, rfl, hp, rfl⟩
    · exact ⟨.tau hqσ (by rw [tauStep_over, ht]; rfl), rfl⟩
    · exact ⟨.complete hqσ hp, trivial⟩
  have hidle : ∀ e u', ¬ Relinquishes (annals cfg acts more) k e u' ∧ ¬ Seizes (annals cfg acts more) k e u' := fun e u' => by
    constructor
    · rintro ⟨_, _, _, _, _, hH, -⟩; obtain ⟨⟨_, _, h'⟩, -⟩ := h.logged _ _ _ _ _ _ hH; rw [ha] at h'; rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases h'
    · rintro ⟨_, _, _, _, _, _, hH, -⟩; obtain ⟨⟨_, _, h'⟩, -⟩ := h.logged _ _ _ _ _ _ hH; rw [ha] at h'; rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases h'
  refine ⟨σ.next c ⟨some (q'.over φ), none⟩ σ.st, ?_, .step hs.replay hK ha him hstep, hs.arrives.next hstep, hs.auths.trans (num (f := fun S => S.A.length) ω.auths).symm, hs.places.trans (num (f := fun S => S.P.length) ω.places).symm, hs.frames.trans (num (f := fun S => S.nF) ω.frames).symm,
    inside_kept hA hB h hik hK ha hC hw (hs.like.opens hσ.kernel hσ'.kernel) hs.inside, by rw [hS, hst]; exact fun p hp hw => hs.housed p hp hw.prev, fun e hj => ?_, fun e hj => ?_, fun e v hg hn => ?_⟩
  · rw [hS, he]
    exact (hs.like.local_again q').fewer (fun _ => .prev) (fun _ => .prev) (fun _ h => ⟨h.1, h.2.prev⟩) fun _ => .prev
  · rw [← hs.still e fun j h₁ h₂ => hj j h₁ (Nat.lt_succ_of_lt h₂)]
    exact setAt_ne _ _ fun e' => (hj k hik (Nat.lt_succ_self k) hK).1 (by rw [h.who k a ha, hac, e'])
  · rw [hst] at hj; exact hs.ended_on hj
  · obtain ⟨y, u, h₁, h₂, h₃, h₄, h₅⟩ := hs.grants e v hg (by rw [hst] at hn; exact hn)
    refine ⟨y, u, h₁, Nat.lt_succ_of_lt h₂, h₃, h₄, fun j hj hjk u' => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hj' | rfl
    · exact h₅ j hj hj' u'
    · exact hidle e u'

/-! ## What a kept operation reads (B7.26–29) -/

/-- The leaves that a request changes exist (B1.4.2–8). -/
theorem Demand.Alters.lt {S : SC} {d : Demand Θ} {l : Nat} (h : d.Alters S l) (hin : d.Inside (idsOf S)) (hs : ∀ ps s vs, d = .launch ps s vs → ShapeOK S.P.length (s.at S.P.length).toShape) : l < S.P.length := by
  cases d with
  | write | store | rmw | cas | endV => exact (mem_footprint.1 h).1
  | install => cases h; exact hin.2.2
  | transfer => exact h.elim (fun h => (mem_footprint.1 h).1) fun h => (mem_footprint.1 h).1
  | launch ps s vs =>
    obtain ⟨v, hv, hl⟩ := h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    rw [placing_old (hs ps s vs rfl) (hin.2 u hu).2] at hl
    exact (mem_footprint.1 hl).1
  | _ => exact h.elim

/-- **A leaf after a transfer has its own content, or that of a leaf that the request takes** (S1 §63; S2 C5). -/
theorem brought_draws {S : SC} (d : Demand Θ) (l : Nat) : broughtFrom (d.where_ S) (d.carries S) l = l ∨ ((∃ a s a' t, d = .transfer a s a' t) ∨ d.Launches) ∧ d.Draws S (broughtFrom (d.where_ S) (d.carries S) l) := by
  cases d with
  | transfer a src a' dst =>
    show (sourceOf S src dst l).getD l = l ∨ _ ∧ (sourceOf S src dst l).getD l ∈ region S src
    cases e : sourceOf S src dst l with
    | none => exact .inl rfl
    | some r => exact .inr ⟨.inl ⟨_, _, _, _, rfl⟩, (sourceOf_some e).1⟩
  | launch ps s vs =>
    have key : ∀ vs' : List (Nat × Nat), broughtFrom (Placing S (s.at S.P.length)) vs' l = l ∨ ∃ v ∈ vs', broughtFrom (Placing S (s.at S.P.length)) vs' l ∈ region (Placing S (s.at S.P.length)) v.1 := by
      intro vs'
      induction vs' with
      | nil => exact .inl rfl
      | cons v t ih =>
        show (sourceOf _ v.1 v.2 (broughtFrom _ t l)).getD (broughtFrom _ t l) = l ∨ ∃ w ∈ v :: t, (sourceOf _ v.1 v.2 (broughtFrom _ t l)).getD (broughtFrom _ t l) ∈ _
        cases e : sourceOf (Placing S (s.at S.P.length)) v.1 v.2 (broughtFrom (Placing S (s.at S.P.length)) t l) with
        | none => exact ih.imp_right fun ⟨w, hw, h⟩ => ⟨w, .tail _ hw, h⟩
        | some r => exact .inr ⟨v, .head _, (sourceOf_some e).1⟩
    exact (key _).imp_right fun h => ⟨.inr trivial, h⟩
  | _ => exact .inl rfl

/-- The sources of the transfers of a creation have ordinary leaves only (B3.9.1; S2 C5). -/
theorem phases_ordinary {k : Access.K} {fin : S3} {c : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC}, ValTransfersPre k fin c S vs → TransferPreserveAux.KBase S → (∀ v ∈ vs, TransferPreserveAux.FrameOwned S.P v.2) → (∀ v ∈ vs, HXfer Θ S.P v.1 v.2) →
    (∀ v ∈ vs, ∀ l l', l' ∈ region S v.2 → ¬ Ordinary Θ l → ¬ Ordinary Θ l' → Θ.ty l = Θ.ty l' → l = l') → ∀ v ∈ vs, ∀ l ∈ region S v.1, Ordinary Θ l
  | v :: vs, S, ⟨hp, hrest⟩, hk, hown, hxf, hf, w, hw => by
    have hc := valTransfer_conveys hp (hown v (.head _))
    have hlen : (transferEffC S c v.1 v.2).P.length = S.P.length := transfer_len (S.view c) v.1 v.2
    have hpar : parentOf (transferEffC S c v.1 v.2).P = parentOf S.P := transfer_parentOf (S.view c) v.1 v.2
    have hreg : ∀ p, region (transferEffC S c v.1 v.2) p = region S p := fun p => by unfold region; exact footprint_congr hlen hpar p
    rcases List.mem_cons.1 hw with rfl | hw
    · exact sources_ordinary hk.2.1 hc (hxf w (.head _)) (hf w (.head _))
    · rw [← hreg]
      exact phases_ordinary hrest (valTransfer_base hk hp (hown v (.head _))) (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) (fun w hw => (hxf w (.tail _ hw)).congr hlen hpar) (fun w hw l l' hl => hf w (.tail _ hw) l l' (hreg w.2 ▸ hl)) w hw

/-- **What a transfer of the fragment takes is ordinary** (B3.9.1; S1 §63; S2 C5). -/
theorem taken_ordinary {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c d st o w st') (hf : Fixed Θ st d) (hd : (∃ a s a' t, d = .transfer a s a' t) ∨ d.Launches) {l : Nat} (hl : d.Draws st.S l) : Ordinary Θ l := by
  obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
  cases d with
  | transfer a src a' dst => exact sources_ordinary hk.1.1.2 (transferPre_conveys hpre) hs.2.1.2.1 (fun l l' _ h₁ h₂ h₃ => hf.carried ⟨a, src, a', dst, rfl⟩ l l' h₁ h₂ h₃) l hl
  | launch ps s vs =>
    obtain ⟨v, hv, hl⟩ := hl
    have hxf : ∀ v ∈ boards st.S vs, HXfer Θ (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2 := hs.2.1.2.1
    have hdst : ∀ v ∈ boards st.S vs, st.S.P.length ≤ v.2 := fun v hv => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv; exact Nat.le_add_right _ _
    replace hpre : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := hpre
    obtain ⟨h₁, h₂⟩ := hpre.loaded.base hk
    obtain ⟨fin, htr⟩ := hpre.loaded.transfers
    refine phases_ordinary (Θ := Θ) htr h₁ h₂ hxf (fun w hw l₁ l₂ hl₂ _ h₃ _ => ?_) v hv l hl
    have := Frames.partOf_le (mem_footprint.1 hl₂).2.2
    have := hdst w hw
    have := hf.observed l₂ h₃
    omega
  | _ => rcases hd with ⟨_, _, _, _, h⟩ | h <;> first | cases h | exact h.elim

/-- The operation of an entry, with the control that asks for it (B1.2). -/
theorem Unrolled.asked (h : Unrolled P cfg acts more) {c : Nat} {d : Demand Θ} {o : Obs} {lbls : List Label} {new : Option Nat} (ha : going acts k = some (.op c (.core d) o lbls new)) : ∃ q w, (cfg k).Q c = some q ∧ request P q = some (.core d) ∧ Adm .typed d (cfg k).st o ∧ Succ c d (cfg k).st o w (cfg (k + 1)).st ∧
    cfg (k + 1) = (cfg k).next c ⟨if d.retires then none else some (resumeDone P q w.1 w.2), P.born q (cfg k).st.S⟩ (cfg (k + 1)).st ∧ lbls = labels (cfg k).st c d o ∧ new = (P.born q (cfg k).st.S).map Prod.fst := by
  rcases step_shapes (h.step k _ ha) with ⟨_, _, _, _, ⟨e, -⟩ | ⟨e, -⟩, -⟩ | ⟨_, q, _, _, w, e, hq, hr, ho, hs, he⟩ <;> cases e
  exact ⟨q, w, hq, hr, ho, hs, he, rfl, rfl⟩

/-- A request names identities that exist (B4.5.1; B5.9.1). -/
theorem Soundly.names (hA : Accepted Γ P) (hB : Fragment B P) (hσ : Soundly Γ P B σ) (hC : 2 ≤ σ.st.S.C.length) {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core d)) : d.Inside (idsOf σ.st.S) := by
  have hsc := hσ.scope fun q hq => hσ.begun (by omega) hq
  refine asks_inside ((hσ.seated c q hq).inside.mono (free_ids _)) (hσ.begun (by omega) hq) (fun t ht => ?_) hr
  obtain ⟨h₁, h₂⟩ := hB.status t ht
  obtain ⟨h₃, h₄⟩ := hA.status t ht
  exact ⟨⟨hsc.auth _ h₁, hsc.place _ h₃⟩, hsc.auth _ h₂, hsc.place _ h₄⟩

theorem Soundly.shaped (hσ : Soundly Γ P B σ) {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core d)) : ∀ ps s vs, d = .launch ps s vs → ShapeOK σ.st.S.P.length (s.at σ.st.S.P.length).toShape := fun ps s vs e => by
  subst e; exact (LaunchPre.loaded (hσ.legal c q _ hq hr).1.1).locals

/-- **No step left out has changed, nor disturbed, what a kept operation reads** (B7.22; B7.26–29; B8.4), where the two face each other. -/
theorem Omission.quiet (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hCx : 2 ≤ (cfg x).st.S.C.length) (hkn : k < n) (hK : K k) {c : Nat} {d : Demand Θ} {o : Obs} {lbls : List Label} {new : Option Nat} (ha : going acts k = some (.op c (.core d) o lbls new))
    (hface : ∀ y a dx ox lx nx, x ≤ y → y < k → ¬ K y → going acts y = some (.op a (.core dx) ox lx nx) → ∃ φ' R σ', Facing Γ P B (cfg y) (cfg k) σ' a c dx d φ' R) {l : Nat} (hl : d.Draws (cfg k).st.S l) :
    (Ordinary Θ l → Unspoiled cfg acts K (fun d S l => d.Alters S l) i k l) ∧ Unspoiled cfg acts K (fun d S l => d.Disturbs S l) i k l := by
  obtain ⟨q, w, hq, hr, -, hs, -⟩ := h.asked ha
  have hσ := (h.arrives k).soundly hA hB
  have key : ∀ y, i ≤ y → y < k → ¬ K y → ∀ a dx ox lx nx, going acts y = some (.op a (.core dx) ox lx nx) → (Ordinary Θ l → ¬ dx.Alters (cfg y).st.S l) ∧ ¬ dx.Disturbs (cfg y).st.S l := fun y hiy hyk hy a dx ox lx nx hay => by
    have hxy : x ≤ y := Classical.byContradiction fun hn => hy (ω.before y hiy (by omega) (by rw [hay]; nofun))
    obtain ⟨φ', R, σ', hf⟩ := hface y a dx ox lx nx hxy hyk hy hay
    obtain ⟨qy, wy, hqy, hry, -, hsy, -⟩ := h.asked hay
    have hσy := (h.arrives y).soundly hA hB
    have hCy : 2 ≤ (cfg y).st.S.C.length := Nat.le_trans hCx (h.contexts hxy)
    have hCk : 2 ≤ (cfg k).st.S.C.length := Nat.le_trans hCx (h.contexts (by omega))
    have hac : a ≠ c := fun e => hy (ω.whole hkn hK (h.who k _ ha) y hiy hyk (.inl (by rw [h.who y _ hay]; exact congrArg some e)))
    have hin := hσy.names hA hB hCy hqy hry
    have hold : ∀ l, dx.Alters (cfg y).st.S l → l < (cfg y).st.S.P.length := fun l hl => hl.lt hin (hσy.shaped hqy hry)
    have hsk : ∀ ps s vs, d = .launch ps s vs → ShapeOK (cfg k).st.S.P.length (s.at (cfg k).st.S.P.length).toShape ∧ ∀ v ∈ vs, v.2.1 < (cfg k).st.S.P.length := fun ps s vs e => ⟨hσ.shaped hq hr ps s vs e, fun v hv => by
      have := hσ.names hA hB hCk hq hr; subst e; exact (this.2 v hv).2⟩
    have hone : dx.Launches → ¬ d.Launches := fun h₁ h₂ => hac (((hσy.plain hB hCy hqy hry).2.2.2.2.1 (.inl h₁)).trans ((hσ.plain hB hCk hq hr).2.2.2.2.1 (.inl h₂)).symm)
    exact ⟨fun ho => hf.quiet hac hin hold (hσy.shaped hqy hry) hsk hone ho hl, hf.kept hac hin hσy hold (hσy.shaped hqy hry) hsk hone hl⟩
  exact ⟨fun ho y hiy hyk hy a dx ox lx nx hay => (key y hiy hyk hy a dx ox lx nx hay).1 ho, fun y hiy hyk hy a dx ox lx nx hay => (key y hiy hyk hy a dx ox lx nx hay).2⟩

/-! ## The locks along the execution (B7.19–21; S2 C12, C22.3) -/

/-- What the fragment says of the leaves of the classes `Atomic` and `Synchronized`, once the code has started (B3.9.1). -/
theorem Soundly.fixed (hB : Fragment B P) (hσ : Soundly Γ P B σ) (hb : ∀ q, σ.Q 0 = some q → q.phase.Begun) {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core d)) : Fixed Θ σ.st d :=
  ⟨fun ⟨a, s, a', t, e⟩ => hB.carried (by have := hσ.worded.asks hB.discreet hq hr; subst e; exact this), fun l hl => (hσ.scope hb).place l (hB.observed l hl)⟩

/-- The controller of each registered lock is of the class `Atomic`; and no lock is registered before the body of the entry has begun (B1.6; B7.19–21; S2 C13.6). -/
theorem Arrives.moorings (hA : Accepted Γ P) (hB : Fragment B P) (h : Arrives P σ) : Moored Θ σ.st ∧ ((∀ q, σ.Q 0 = some q → q.phase.Begun) ∨ σ.st.L.reg = []) := by
  obtain ⟨t, hr⟩ := h
  have key := hr.invariant (Inv := fun σ => Arrives P σ ∧ Moored Θ σ.st ∧ ((∀ q, σ.Q 0 = some q → q.phase.Begun) ∨ σ.st.L.reg = [])) (fun σ a σ' hσ hs => ?_) fun σ₁ h => ?_
  · exact (key.2 σ (.inl rfl)).2
  · obtain ⟨hx, hm, hb⟩ := hσ
    rcases hs with hs | hs
    · have hx' := hx.next hs
      have hso := hx.soundly hA hB
      by_cases hbg : ∀ q, σ.Q 0 = some q → q.phase.Begun
      · obtain ⟨t', hr'⟩ := hx
        have hn := names_step hA.grounded.funs (names_run hA.grounded hr' hbg) hs
        refine ⟨hx', ?_, .inl fun q hq => (hn 0 q hq).1⟩
        rcases step_shapes hs with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, _, hq, hr, _, hsu, _⟩
        · rw [e]; exact hm
        · exact hm.step hso.kernel hso.content hso.library hsu (hso.fixed hB hbg hq hr)
      · -- the preparations of the entry register nothing
        have hreg := hb.resolve_left hbg
        have : σ'.st.L.reg = [] := by
          rcases step_shapes hs with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, _, hq, hr, _, hsu, _⟩
          · rw [e]; exact hreg
          · obtain ⟨t', hr'⟩ := hx
            rcases names_boot hA.grounded hr' with h | ⟨h, q₀, i, hq₀, hp⟩
            · exact absurd (fun q hq => (h 0 q hq).1) hbg
            · by_cases hc : c = 0
              · subst hc; cases Option.some.inj (hq.symm.trans hq₀)
                obtain ⟨ph, env, pay, cur, k, n⟩ := q
                cases hp
                rw [hsu.2.2.2.2.1]
                simp only [request] at hr
                split at hr <;> cases hr <;> exact hreg
              · rw [h c hc] at hq; cases hq
        exact ⟨hx', (fun e he => by rw [this] at he; cases he), .inr this⟩
    · cases hs <;> exact ⟨hx, hm, hb⟩
  · rcases h with h | h <;> cases h
    exact ⟨⟨[], .nil _⟩, (fun e he => by cases he), .inr rfl⟩

/-- **The controller of each registered lock is of the class `Atomic`, on every execution** (B7.19–21; S2 C13.6). -/
theorem Arrives.moored (hA : Accepted Γ P) (hB : Fragment B P) (h : Arrives P σ) : Moored Θ σ.st := (h.moorings hA hB).1

/-- **What the slot of a lock stores before an entry was stored there before each earlier one, since a second context has existed** (B7.19–21; S2 C12, C22.3), and no step between them has filled it. -/
theorem slot_past (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) {j : Nat} (hC : 2 ≤ (cfg j).st.S.C.length) (hjk : j ≤ k) {g q : Nat} : (∃ y ∈ (cfg k).st.L.reg, y.guarded = g) → HeldBy (cfg k).st.S g q →
    (∃ y ∈ (cfg j).st.L.reg, y.guarded = g) ∧ HeldBy (cfg j).st.S g q ∧ ∀ t, j ≤ t → t < k → ∀ c d o lbls new, going acts t = some (.op c (.core d) o lbls new) → ¬ d.Fills (cfg t).st.S q := by
  induction hjk with
  | refl => exact fun h₁ h₂ => ⟨h₁, h₂, fun t h₃ h₄ => absurd h₄ (Nat.not_lt.2 h₃)⟩
  | @step k hjk ih =>
    intro hy hq
    replace hjk : j ≤ k := hjk
    have back : (∃ y ∈ (cfg k).st.L.reg, y.guarded = g) ∧ HeldBy (cfg k).st.S g q ∧ ∀ c d o lbls new, going acts k = some (.op c (.core d) o lbls new) → ¬ d.Fills (cfg k).st.S q := by
      cases ha : going acts k with
      | none => rw [show (cfg k.succ) = cfg k from h.rest k ha] at hy hq; exact ⟨hy, hq, fun _ _ _ _ _ e => by cases e⟩
      | some a =>
        rcases step_shapes (h.step k a ha) with ⟨_, _, _, _, hc, e⟩ | ⟨c, q', d, o, w, rfl, hq', hr, _, hsu, _⟩
        · replace hy : ∃ y ∈ (cfg (k + 1)).st.L.reg, y.guarded = g := hy
          replace hq : HeldBy (cfg (k + 1)).st.S g q := hq
          rw [e] at hy hq
          exact ⟨hy, hq, fun _ _ _ _ _ e => by rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases e⟩
        · have hso := (h.arrives k).soundly hA hB
          have hCk := Nat.le_trans hC (h.contexts hjk)
          obtain ⟨-, -, hns, hcr, -⟩ := hso.plain hB hCk hq' hr
          obtain ⟨y', hy', rfl⟩ := hy
          rcases entry_before hsu hy' with ⟨y, hy, e⟩ | ⟨m, _, e, -⟩
          · rw [e] at hq ⊢
            obtain ⟨g₁, g₂⟩ := slot_kept hso.kernel hso.content hso.library hsu hns (hso.fixed hB (fun q hq => hso.begun (by omega) hq) hq' hr) ((h.arrives k).moored hA hB) hy hq
            refine ⟨⟨y, hy, rfl⟩, g₁, fun c' d' o' lbls new e' hf => ?_⟩
            cases e'
            cases d with
            | transfer a src a' dst =>
              have hpre := (kout_ok hsu.1 hsu.2.2.1).1
              exact dest_empty hso.kernel.1.1.2 (transferPre_conveys hpre) hso.content.heldAtLeaf hso.content.stored.holderInit g₁ hf
            | _ => exact hf.elim
          · exact absurd e (hcr m)
    obtain ⟨h₁, h₂, h₃⟩ := ih back.1 back.2.1
    refine ⟨h₁, h₂, fun t ht htk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ htk) with ht' | rfl
    · exact h₃ t ht ht'
    · exact back.2.2

/-- What a mutex value stores in its slot (S2 C12). -/
theorem guard_slot {S : SC} {m g : Nat} (h : guardOf Θ.L S m = some g) : ∃ q, slotAt Θ.L S m = some q ∧ HeldBy S g q := by
  obtain ⟨q, hs, hl⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨q, hs, by have := List.find?_some hl; exact of_decide_eq_true this⟩

/-- The entries of the locks protect the same authorities since a second context has existed (S2 C13; B7.3). -/
theorem guards_past (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) {j : Nat} (hC : 2 ≤ (cfg j).st.S.C.length) (hjk : j ≤ k) : (cfg k).st.L.reg.map (·.guarded) = (cfg j).st.L.reg.map (·.guarded) := by
  induction hjk with
  | refl => rfl
  | @step k hjk ih =>
    replace hjk : j ≤ k := hjk
    show (cfg (k + 1)).st.L.reg.map (·.guarded) = _
    rw [← ih]
    cases ha : going acts k with
    | none => rw [h.rest k ha]
    | some a =>
      rcases step_shapes (h.step k a ha) with ⟨_, _, _, _, _, e⟩ | ⟨c, q', d, o, w, rfl, hq', hr, _, hsu, _⟩
      · rw [e]; rfl
      · exact succ_guards hsu (((h.arrives k).soundly hA hB).plain hB (Nat.le_trans hC (h.contexts hjk)) hq' hr).2.2.2.1

/-- **A lock is designated by the same value, with the same controller, at each entry since a second context has existed** (B7.19–21; S2 C12, C22.3). -/
theorem same_controller (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) {j : Nat} (hC : 2 ≤ (cfg j).st.S.C.length) (hjk : j ≤ k) {m m' e u u' : Nat} (h₁ : lockAt Θ.L (cfg j).st.S (cfg j).st.L.reg m = some e) (h₂ : controllerAt Θ.L (cfg j).st.S m = some u)
    (h₃ : lockAt Θ.L (cfg k).st.S (cfg k).st.L.reg m' = some e) (h₄ : controllerAt Θ.L (cfg k).st.S m' = some u') : u = u' := by
  obtain ⟨y, hy, hg⟩ := lockAt_some h₁
  obtain ⟨y', hy', hg'⟩ := lockAt_some h₃
  have hyy : y'.guarded = y.guarded := by
    have := congrArg (·[e]?) (guards_past hA hB h hC hjk)
    simp only [List.getElem?_map, hy, hy', Option.map_some] at this
    exact Option.some.inj this
  obtain ⟨q, hs, hq⟩ := guard_slot hg
  obtain ⟨q', hs', hq'⟩ := guard_slot hg'
  obtain ⟨-, hq₂, -⟩ := slot_past hA hB h hC hjk ⟨y', List.mem_of_getElem? hy', rfl⟩ hq'
  rw [hyy] at hq₂
  have hqq : q' = q := by
    obtain ⟨z, hz, -, -, hh⟩ := hq; obtain ⟨z', hz', -, -, hh'⟩ := hq₂
    cases Option.some.inj (hz.symm.trans hz'); rw [hh] at hh'; exact (Holder.place.inj hh').symm
  subst hqq
  have hx : Extends (cfg j).st.S.P (cfg k).st.S.P := by
    clear h₃ h₄ hy' hg' hs' hq' hyy
    induction hjk with
    | refl => exact .refl _
    | @step k hjk ih =>
      refine ih.trans ?_
      cases ha : going acts k with
      | none => rw [show cfg k.succ = cfg k from h.rest k ha]; exact .refl _
      | some a =>
        rcases step_shapes (h.step k a ha) with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, _, hsu, _⟩
        · rw [show cfg k.succ = _ from e]; exact .refl _
        · exact succ_extends hsu
  have hso := (h.arrives j).soundly hA hB
  have hlt : q' < (cfg j).st.S.P.length := (mem_footprint.1 (hq.leaf hso.kernel.1.1.2 hso.content.heldAtLeaf)).1
  have p₁ : parentOf (cfg j).st.S.P q' = some m := by simpa using (List.mem_filter.1 (List.mem_of_getElem? hs)).2
  have p₂ : parentOf (cfg k).st.S.P q' = some m' := by simpa using (List.mem_filter.1 (List.mem_of_getElem? hs')).2
  rw [hx.parent q' hlt, p₁] at p₂
  cases p₂
  have hm : m < (cfg j).st.S.P.length := (WF3.parent_lt (s := (cfg j).st.S.flat) hso.kernel.1.1.2 p₁).2
  unfold controllerAt at h₂ h₄
  rw [hx.kids hm, h₂] at h₄
  exact Option.some.inj h₄

/-- The slot of a lock that a kept operation designates has received nothing from a step left out (B7.19–21; S2 C12). -/
theorem Omission.slot (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hCx : 2 ≤ (cfg x).st.S.C.length) (hxk : x ≤ k) {m g q : Nat} (hg : guardOf Θ.L (cfg k).st.S m = some g) (hy : ∃ y ∈ (cfg k).st.L.reg, y.guarded = g)
    (hs : slotAt Θ.L (cfg k).st.S m = some q) : Unspoiled cfg acts K (fun d S l => d.Fills S l) i k q := by
  obtain ⟨q', hs', hq⟩ := guard_slot hg
  cases Option.some.inj (hs.symm.trans hs')
  intro j hij hjk hj c d o lbls new ha
  have hxj : x ≤ j := Classical.byContradiction fun hn => hj (ω.before j hij (by omega) (by rw [ha]; nofun))
  exact (slot_past hA hB h hCx hxk hy hq).2.2 j hxj hjk c d o lbls new ha

/-- **The image of a kept operation designates the same lock** (B7.19–21; S2 C12). -/
theorem Shadow.lock (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hCx : 2 ≤ (cfg x).st.S.C.length) (hxk : x ≤ k) (hs : Shadow cfg acts more K P B φ gA gP gF i k σ)
    {c : Nat} {q q' : Ctl Θ Empty} {op : MutexOp (Nat × Nat)} (hq : (cfg k).Q c = some q) (hr : request P q = some (.core (.mutex op))) (hq' : σ.Q c = some q') (hr' : request P q' = some (.core ((Demand.mutex op).over φ))) (hn : ∀ m, op ≠ .create m) (hR : (Survivors cfg K i k).place op.value.2) :
    lockAt Θ.L σ.st.S σ.st.L.reg (φ.place op.value.2) = lockAt Θ.L (cfg k).st.S (cfg k).st.L.reg op.value.2 := by
  have hso := (h.arrives k).soundly hA hB
  have hso' := hs.arrives.soundly hA hB
  obtain ⟨e, u, y, h₁, h₂, h₃, h₄⟩ := lock_controlled hso hq hr hn
  obtain ⟨e', u', y', h₁', h₂', h₃', h₄'⟩ := lock_controlled hso' hq' hr' (fun m e => by cases op <;> first | exact hn _ rfl | cases e)
  have hv : (op.map φ.desig).value.2 = φ.place op.value.2 := by cases op <;> rfl
  rw [hv] at h₄'
  have hg := hs.like.twin.guard hso.content.stored hso'.content.stored (descends_of hso.kernel) hR (fun q hq => ω.slot hA hB h hCx hxk h₄ ⟨y, List.mem_of_getElem? h₃, rfl⟩ hq) h₄ h₄'
  -- the authority that it protects existed before the window
  have hfix : φ.auth y.guarded = y.guarded := by
    obtain ⟨⟨z, hz, hzg⟩, -⟩ := slot_past hA hB h hCx hxk ⟨y, List.mem_of_getElem? h₃, rfl⟩ (guard_slot h₄).choose_spec.2
    have hb := ((syncState_part.1 ((h.arrives x).soundly hA hB).library.1).1.1.1 z hz).bound
    rw [hzg] at hb
    exact (ω.same h ω.first (Nat.le_refl _)).1.auth _ hb
  exact lockAt_same hs.like.guards (by rw [h₄', h₄, hg, hfix])

/-- **The image of a kept operation waits for nothing that the operation has not waited for** (B1.3; B7.14; B7.26–29; S2 C8, C16): the end that it observes, and the release or the recovery that has made its lock available, are among the kept steps. -/
theorem Shadow.enabled (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hCx : 2 ≤ (cfg x).st.S.C.length) (hxk : x ≤ k) (hkn : k < n) (hK : K k) (hs : Shadow cfg acts more K P B φ gA gP gF i k σ)
    {c : Nat} {q q' : Ctl Θ Empty} {d : Demand Θ} {o : Obs} {lbls : List Label} {new : Option Nat} (ha : going acts k = some (.op c (.core d) o lbls new)) (hq : (cfg k).Q c = some q) (hr : request P q = some (.core d)) (hq' : σ.Q c = some q') (hr' : request P q' = some (.core (d.over φ)))
    (hin : d.Inside (Survivors cfg K i k)) (he : Enabled d (cfg k).st) : Enabled (d.over φ) σ.st := by
  have hlog := h.log k c d o lbls new ha
  cases d with
  | join e =>
    rcases hs.ended e he with h' | ⟨y, h₁, h₂, h₃, _, _, _, h₄⟩
    · exact h'
    · exact absurd (ω.closed y k h₁ hkn (.single (.completed h₂ h₄ hlog)) hK) h₃
  | mutex op => cases op with
    | acquire m s =>
      have hl := hs.lock hA hB h ω hCx hxk hq hr hq' hr' (fun _ => nofun) (hin m (.head _)).2
      obtain ⟨e, u, y, h₁, h₂, h₃, -⟩ := lock_controlled ((h.arrives k).soundly hA hB) hq hr fun _ => nofun
      replace h₁ : lockAt Θ.L (cfg k).st.S (cfg k).st.L.reg m.2 = some e := h₁
      replace hl : lockAt Θ.L σ.st.S σ.st.L.reg (φ.place m.2) = lockAt Θ.L (cfg k).st.S (cfg k).st.L.reg m.2 := hl
      replace he : OptP ((lockAt Θ.L (cfg k).st.S (cfg k).st.L.reg m.2).bind ((cfg k).st.L.reg[·]?)) (fun e => e.grant = none) False := he
      show OptP ((lockAt Θ.L σ.st.S σ.st.L.reg (φ.place m.2)).bind (σ.st.L.reg[·]?)) (fun e => e.grant = none) False
      rw [h₁, Option.bind_some, h₃] at he
      rw [hl, h₁, Option.bind_some]
      cases hy' : σ.st.L.reg[e]? with
      | none =>
        have := congrArg (·[e]?) hs.like.guards
        simp only [List.getElem?_map, hy', h₃] at this; cases this
      | some y' =>
        show y'.grant = none
        cases hg : y'.grant with
        | none => rfl
        | some v =>
          obtain ⟨z, u', g₁, g₂, g₃, g₄, g₅⟩ := hs.grants e v (by rw [hy']; exact hg) fun x hx => by cases Option.some.inj (h₃.symm.trans hx); exact he
          have hxz : x ≤ z := Classical.byContradiction fun hn => g₃ (ω.before z g₁ (by omega) (by
            obtain ⟨_, _, _, _, _, hH, -⟩ := g₄; obtain ⟨⟨_, _, h'⟩, -⟩ := h.logged _ _ _ _ _ _ hH; rw [h']; nofun))
          have huu : u' = u := by
            obtain ⟨_, op, _, _, _, hH, -, hl₁, hl₂⟩ := g₄
            obtain ⟨-, rfl, -⟩ := h.logged _ _ _ _ _ _ hH
            exact same_controller hA hB h (Nat.le_trans hCx (h.contexts hxz)) (Nat.le_of_lt g₂) hl₁ hl₂ h₁ h₂
          subst huu
          exact absurd (ω.closed z k g₁ hkn (.single (.released g₂ g₄ ⟨c, m, s, o, _, _, hlog, h₁, h₂⟩ g₅)) hK) g₃
    | _ => trivial
  | _ => trivial

theorem retained_mono {f : Nat → Nat} {a j : Nat} (hjk : j ≤ k) (h : Retained f K i j a) : Retained f K i k a :=
  h.imp_right fun ⟨t, h₁, h₂, h₃⟩ => ⟨t, h₁, Nat.lt_of_lt_of_le h₂ hjk, h₃⟩

/-- What existed where the first step is left out remains. -/
theorem Omission.old (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hxk : x ≤ k) : (idsOf (cfg x).st.S).Le (Survivors cfg K i k) := by
  obtain ⟨-, -, h₁, h₂⟩ := ω.same h ω.first (Nat.le_refl _)
  exact ⟨fun a ha => retained_mono (f := fun k => (cfg k).st.S.A.length) hxk ((h₁ a).2 ha), fun p hp => retained_mono (f := fun k => (cfg k).st.S.P.length) hxk ((h₂ p).2 hp)⟩

/-- **The image of a kept operation** (B1.5; B7.26–29; B8.4): the same request, renamed, is legal beside, waits for nothing, and gives the same observation; and the configuration stays beside that of the execution. -/
theorem Shadow.done (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hCx : 2 ≤ (cfg x).st.S.C.length) (hxk : x ≤ k) (hkn : k < n) (hK : K k) (hs : Shadow cfg acts more K P B φ gA gP gF i k σ)
    {c : Nat} {d : Demand Θ} {o : Obs} {lbls : List Label} {new : Option Nat} (ha : going acts k = some (.op c (.core d) o lbls new))
    (hface : ∀ y a dx ox lx nx, x ≤ y → y < k → ¬ K y → going acts y = some (.op a (.core dx) ox lx nx) → ∃ φ' R σ', Facing Γ P B (cfg y) (cfg k) σ' a c dx d φ' R) : ∃ σ', Shadow cfg acts more K P B φ gA gP gF i (k + 1) σ' := by
  obtain ⟨q, w, hq, hr, hadm, hsu, hcfg, hlb, hnew⟩ := h.asked ha
  have hik : i ≤ k := Nat.le_trans ω.first hxk
  have hCk : 2 ≤ (cfg k).st.S.C.length := Nat.le_trans hCx (h.contexts hxk)
  have hw : AllKept cfg acts more K i k c := ω.whole hkn hK (h.who k _ ha)
  have hso := (h.arrives k).soundly hA hB
  have hso' := hs.arrives.soundly hA hB
  have hsx := (h.arrives x).soundly hA hB
  have hsc := hsx.scope fun q hq => hsx.begun (by omega) hq
  have hsame := (ω.same h ω.first (Nat.le_refl _)).1
  have hfix := epilogue_fixed hA hB hsc hsame
  have hold := ω.old h hxk
  have hqσ : σ.Q c = some (q.over φ) := by rw [hs.like.control c hw, hq]; rfl
  have hrσ : request P (q.over φ) = some (.core (d.over φ)) := by rw [request_over hfix, hr]; rfl
  have hph : q.phase.Begun := hso.begun (by omega) hq
  have hinq := hs.inside c hw q hq
  have hin : d.Inside (Survivors cfg K i k) := asks_inside hinq hph (fun t ht => by
    obtain ⟨h₁, h₂⟩ := hB.status t ht
    obtain ⟨h₃, h₄⟩ := hA.status t ht
    exact ⟨⟨hold.auth _ (hsc.auth _ h₁), hold.place _ (hsc.place _ h₃)⟩, hold.auth _ (hsc.auth _ h₂), hold.place _ (hsc.place _ h₄)⟩) hr
  obtain ⟨hasks, hub, hns, hcr, h0, hum⟩ := hso.plain hB hCk hq hr
  obtain ⟨g₁, g₂, g₃, -⟩ := succ_grows hsu hub
  obtain ⟨hl', hf'⟩ := hso'.legal c _ _ hqσ hrσ
  have he' := hs.enabled hA hB h ω hCx hxk hkn hK ha hq hr hqσ hrσ hin (kout_ok hsu.1 hsu.2.2.1).2.1
  have hb : φ.Blocks (cfg k).st σ.st d := ⟨fun j hj => by rw [hs.auths]; exact ω.auths.moved k hik hkn j (by show _ < (cfg (k + 1)).st.S.A.length; omega), fun j hj => by rw [hs.places]; exact ω.places.moved k hik hkn j (by show _ < (cfg (k + 1)).st.S.P.length; omega),
    fun hj => by rw [hs.frames]; exact ω.frames.moved k hik hkn 0 (by show _ < (cfg (k + 1)).st.S.nF; omega)⟩
  -- the observed leaves are fixed
  have hobs₁ : ∀ l, ¬ Ordinary Θ l → l < (cfg x).st.S.P.length := fun l hl => hsc.place l (hB.observed l hl)
  have hobs : ∀ l, (Survivors cfg K i k).place l → (Ordinary Θ (φ.place l) ↔ Ordinary Θ l) ∧ (¬ Ordinary Θ l → φ.place l = l) := fun l hl => by
    have h₁ : ¬ Ordinary Θ l → φ.place l = l := fun ho => hsame.place l (hobs₁ l ho)
    refine ⟨⟨fun ho => Classical.byContradiction fun hn => hn (h₁ hn ▸ ho), fun ho => Classical.byContradiction fun hn => ?_⟩, h₁⟩
    have h₂ := hobs₁ _ hn
    have h₃ := hs.like.twin.trees.inj _ _ (hold.place _ h₂) hl (hsame.place _ h₂)
    rw [h₃] at hn; exact hn ho
  have hquiet := fun l (hl : d.Draws (cfg k).st.S l) => ω.quiet hA hB h hCx hkn hK ha hface hl
  have hfixed := hso.fixed hB (fun q hq => hso.begun (by omega) hq) hq hr
  -- where a content comes from, nothing left out has been done
  have hbr : ∀ l, broughtFrom (d.where_ (cfg k).st.S) (d.carries (cfg k).st.S) l = l ∨ Unspoiled cfg acts K (fun d S l => d.Alters S l) i k (broughtFrom (d.where_ (cfg k).st.S) (d.carries (cfg k).st.S) l) ∧ Unspoiled cfg acts K (fun d S l => d.Disturbs S l) i k (broughtFrom (d.where_ (cfg k).st.S) (d.carries (cfg k).st.S) l) := fun l =>
    (brought_draws d l).imp_right fun ⟨h₁, h₂⟩ => ⟨(hquiet _ h₂).1 (taken_ordinary hso.kernel hsu hfixed h₁ h₂), (hquiet _ h₂).2⟩
  obtain ⟨σ', hstep, hsu', hlike⟩ := hs.like.again hbl hA.grounded.funs hA.contract.disjoint hfix hso.content hso'.content hw hq hr hph hsu hadm hl' hf' he' hin (fun A p u hc hu y hy => by
      obtain ⟨M, K', -, -, -, -, hci, -⟩ := hinq
      rw [hc] at hci; exact hci.1.decl.parts u hu y hy) hub hns hcr hb hobs (fun p hp l hl ho => (hquiet l (by rcases hp with ⟨a, rfl | ⟨u, rfl⟩⟩ <;> exact hl)).1 ho) (fun h' => h0 h' ▸ hw)
    (fun a p u e l hl => ⟨by subst e; exact hasks.2, (hquiet l (by subst e; exact hl)).2⟩) (fun op e q₀ hq₀ => by
      subst e
      obtain ⟨e, u, y, -, -, h₃, h₄⟩ := lock_controlled hso hq hr fun m e => hcr m (by rw [e])
      exact ω.slot hA hB h hCx hxk h₄ ⟨y, List.mem_of_getElem? h₃, rfl⟩ hq₀)
    (C' := Unspoiled cfg acts K (fun d S l => d.Alters S l) i (k + 1)) (H' := Unspoiled cfg acts K (fun d S l => d.Fills S l) i (k + 1)) (U' := fun l => B.reads = true ∧ Unspoiled cfg acts K (fun d S l => d.Disturbs S l) i (k + 1) l)
    (fun l hl => (hbr l).elim (fun e => by rw [e]; exact hl.prev) And.left) (fun l hl => (hbr l).elim (fun e => by rw [e]; exact hl.prev) fun h' j h₁ h₂ h₃ c d o lbls new h₄ h₅ => h'.1 j h₁ h₂ h₃ c d o lbls new h₄ h₅.takes.alters)
    fun l hl => ⟨⟨hl.1, (hbr l).elim (fun e => by rw [e]; exact hl.2.prev) And.right⟩, hum hl.1⟩
  rw [← hcfg] at hlike
  rw [← hnew] at hstep
  have him : (Act.op c (.core d) o lbls new : Act Θ Empty).Image φ (.op c (.core (d.over φ)) o (labels σ.st c (d.over φ) o) new) := ⟨rfl, rfl, rfl, rfl⟩
  have eA : (fun a => (Survivors cfg K i k).auth a ∨ (cfg k).st.S.A.length ≤ a ∧ a < (cfg (k + 1)).st.S.A.length) = (Survivors cfg K i (k + 1)).auth := funext fun a => propext ((retained_step (f := fun k => (cfg k).st.S.A.length)).trans (or_congr_right ⟨fun h => h.2.2, fun h => ⟨hik, hK, h⟩⟩)).symm
  have eP : (fun a => (Survivors cfg K i k).place a ∨ (cfg k).st.S.P.length ≤ a ∧ a < (cfg (k + 1)).st.S.P.length) = (Survivors cfg K i (k + 1)).place := funext fun a => propext ((retained_step (f := fun k => (cfg k).st.S.P.length)).trans (or_congr_right ⟨fun h => h.2.2, fun h => ⟨hik, hK, h⟩⟩)).symm
  rw [eA, eP] at hlike
  obtain ⟨g₁', g₂', g₃', -⟩ := succ_grows hsu' ((Demand.unbooted_over φ).2 hub)
  rw [Demand.mints_over] at g₁'
  rw [Demand.laid_over] at g₂'
  rw [Demand.frames_over] at g₃'
  refine ⟨σ', hlike.fewer (fun _ => id) (fun _ => id) (fun _ => id) fun e he => .inl he.prev, .step hs.replay hK ha him hstep, hs.arrives.next hstep, ?_, ?_, ?_, inside_kept hA hB h hik hK ha hCk hw (hs.like.opens hso.kernel hso'.kernel) hs.inside, ?_, fun e hj => ?_, fun e hj => ?_, fun e v hg hn => ?_⟩
  · have := ω.auths.kept k hik hkn hK; have := hs.auths; omega
  · have := ω.places.kept k hik hkn hK; have := hs.places; omega
  · have := ω.frames.kept k hik hkn hK; have := hs.frames; omega
  · have hho := hs.housed.step (W' := Unspoiled cfg acts K (fun d S p => d.Reowns S p) i (k + 1)) hs.like.twin.trees hso.kernel ((h.arrives (k + 1)).soundly hA hB).kernel hsu hsu' hub hb.place hb.frame hin fun p _ hw => hw.prev
    rw [eP] at hho; exact hho
  · obtain ⟨n₁, n₂⟩ := hj k hik (Nat.lt_succ_self k) hK
    rw [← hs.still e fun j h₁ h₂ => hj j h₁ (Nat.lt_succ_of_lt h₂)]
    refine (others_cases hstep (d := e) fun e' => n₁ (by rw [h.who k _ ha]; exact congrArg some e'.symm)).resolve_right fun ⟨hl, e', _⟩ => n₂ ?_
    -- the context that the image creates has the same number
    cases d with
    | launch ps s vs => exact ⟨c, ps, s, vs, o, _, _, h.log k _ _ _ _ _ ha, (hs.like.first (h0 (.inl trivial) ▸ hw)).1.symm.trans e'.symm⟩
    | _ => exact hl.elim
  · rcases (ended_step hso.kernel hsu e).2 hj with hj | ⟨rfl, rfl⟩
    · exact (hs.ended_on hj).imp_left (ended_step hso'.kernel hsu' e).1
    · exact .inl (joinEnabled_iff.2 (finish_effect hso'.kernel hsu').2.2.1)
  · have hcr' : ∀ m, d.over φ ≠ .mutex (.create m) := fun m e => by
      cases d with
      | mutex op => cases op with
        | create m' => exact hcr m' rfl
        | _ => cases e
      | _ => cases e
    have hgr := succ_grants hsu' hcr' e
    -- the image acts on the same lock
    have hloc : ∀ op, d = .mutex op → lockAt Θ.L σ.st.S σ.st.L.reg (φ.place op.value.2) = lockAt Θ.L (cfg k).st.S (cfg k).st.L.reg op.value.2 := fun op e => by
      subst e
      exact hs.lock hA hB h ω hCx hxk hq hr hqσ hrσ (fun m e => hcr m (by rw [e])) (hin op.value (by cases op <;> exact .head _)).2
    have hlog := h.log k c d o lbls new ha
    rcases disposal_step h hso ha hq hr hsu hcr hn with ⟨u, _, op, _, _, _, hH, hop, h₁, -⟩ | ⟨h₁, h₂⟩
    · exfalso
      rw [hlog] at hH; cases hH
      have h₃ := (hloc op rfl).trans h₁
      have hrec : ((Demand.mutex op : Demand Θ).over φ).Records σ.st = some (some e, none) := by
        rcases hop with ⟨m, g, rfl⟩ | ⟨m, rfl⟩ <;> exact congrArg (fun z => some (z, none)) h₃
      rw [hrec] at hgr
      simp only [ite_true] at hgr
      rw [hgr] at hg
      cases h₅ : σ.st.L.reg[e]? <;> rw [h₅] at hg <;> cases hg
    · have hsm : σ'.st.L.reg[e]? = σ.st.L.reg[e]? := by
        cases d with
        | mutex op =>
          obtain ⟨e', u, y, h₅, h₆, -, -⟩ := lock_controlled hso hq hr fun m e => hcr m (by rw [e])
          have h₃ := (hloc op rfl).trans h₅
          have hne : e ≠ e' := fun h₄ => by
            subst h₄
            cases op with
            | create m => exact hcr m rfl
            | acquire m s => exact (h₂ u).2 ⟨_, _, _, _, _, _, hlog, h₅, h₆⟩
            | unlock m g => exact (h₂ u).1 ⟨_, _, _, _, _, hlog, .inl ⟨_, _, rfl⟩, h₅, h₆⟩
            | recover m => exact (h₂ u).1 ⟨_, _, _, _, _, hlog, .inr ⟨_, rfl⟩, h₅, h₆⟩
          obtain ⟨g, hrec⟩ : ∃ g, ((Demand.mutex op : Demand Θ).over φ).Records σ.st = some (some e', g) := by
            cases op with
            | create m => exact absurd rfl (hcr m)
            | acquire | unlock | recover => exact ⟨_, congrArg (fun z => some (z, _)) h₃⟩
          rw [hrec] at hgr
          exact hgr.trans (ite_eq_right hne)
        | _ => exact hgr
      rw [hsm] at hg
      obtain ⟨y, u, h₃, h₄, h₅, h₆, h₇⟩ := hs.grants e v hg h₁
      refine ⟨y, u, h₃, Nat.lt_succ_of_lt h₄, h₅, h₆, fun j hj hjk u' => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with hj' | rfl
      · exact h₇ j hj hj' u'
      · exact h₂ u'

end Ern.ControlFlow
