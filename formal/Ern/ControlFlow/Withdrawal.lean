import Ern.ControlFlow.Interrupt

/-!
# The withdrawal of the reservations of a site (B4.4.3, B5.5.1–4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B4.4.3, B5.5.1–4, B5.11.3–4. The results of `Interrupt` for the sites of calls, from the start of a program:

* `Site.guarded`: the site up to its boundary is a guarded protocol, and its sealed elaboration is that of the protocol;
* `protocol_withdrawn`: on every prefix, the identities that the actual history leaves due, their withdrawal in the reverse order, and its completion when the region is left;
* `withdrawal_legal`: the O3 that is due is legal at its state, on every execution from the start of a grounded program;
* `no_replacement`: before the boundary the protocol has taken neither a replacement `Modify` nor the authority of the result;
* `early_request`, `outstanding_independent`: no request of the activation designates a due reservation, and none is in the origin chain of an authority, nor an anchor of a place (B5.5.2);
* `outstanding_keeps`: what a reservation keeps on the leaves that it covers, from its acquisition to the state before its withdrawal (B4.4.4);
* `nested_withdrawal`: an inner protocol that is abandoned is withdrawn first, and the reservations of the outer one are still due when it is left;
* `releases_commute`: the effects of two ends commute, on the authorities that a frame holds; the designated order stays the reverse one (B5.5.4).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The protocol of a site -/

/-- The protocol of a site up to its boundary (B4.4.1–3): the operands with their reservations, the preparation of the entry, then what follows the boundary. -/
def Site.guarded {X : Type} (g : Sig) (s : Site Θ X) : Guarded Θ X := ⟨s.site, s.early g, s.beyond g, s.internal⟩

theorem staging_append {X : Type} {l l' : List (SiteStage Θ X)} {C : Plan Θ X} : staging (l ++ l') C = staging l (staging l' C) := List.foldr_append ..

/-- The elaboration of a site is its stages before the boundary, then the rest. -/
theorem Site.plan_early {X : Type} {g : Sig} {s : Site Θ X} : s.plan g = staging (s.early g) (s.beyond g) := by
  have h₁ : s.beyond g = staging (.boundary :: s.late g) (.call (s.call g)) := by
    have hl : ∀ l : List (Head Θ X × Option Nat), Site.line l (.call (s.call g)) = staging (l.map fun h => .ask h.1 h.2) (.call (s.call g)) := by
      intro l
      induction l with
      | nil => rfl
      | cons h l ih => show Plan.seq _ _ = Plan.seq _ _; rw [ih]; rfl
    show Plan.seq _ _ = Plan.seq _ _
    rw [hl]; rfl
  rw [h₁, ← staging_append]; exact Site.plan_stages ..

/-- The sealed elaboration of a site is that of its protocol (B4.4.3; B5.5.3). -/
theorem Site.guarded_plan {X : Type} {g : Sig} {s : Site Θ X} : (s.guarded g).plan = s.sealed g := by
  unfold Site.sealed; rw [Site.plan_early]; rfl

/-- The formation of a sealed site gives that of its protocol (B4.4.1; B3.2.1; B4.4.3). -/
theorem Site.guarded_formed {g : Sig} {s : Site Θ Empty} (hs : s.Formed g) (hsep : Separate (s.early g)) : (s.guarded g).Formed := by
  refine ⟨fun t ht => ?_, fun w hw x hx => ?_, ?_, hsep, _, rfl⟩
  · have ht : t ∈ s.early g := ht
    cases t with
    | eval w => exact .inl ⟨w, rfl⟩
    | boundary =>
      rcases List.mem_append.1 ht with h | h
      · obtain ⟨_, -, h⟩ := List.mem_flatMap.1 h
        rcases List.mem_cons.1 h with h | h
        · cases h
        · obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
      · obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
    | ask h x =>
      obtain ⟨w, hw, hr, rfl⟩ := reserve_early ht rfl
      have hh : h = .derive w.opd .observe := by unfold Site.reserve at hr; split at hr <;> cases hr; rfl
      refine .inr ⟨w.opd, w.held, .inl (by rw [hh]), List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩), fun z hz => ?_⟩
      have hfix := hs.2.2.1 z hz
      cases ho : w.opd with
      | lit => trivial
      | var y | nth y _ => exact fun e => hfix (List.mem_append_right _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨w, hw, by rw [ho, ← e]; rfl⟩)))
  · have hw : .eval w ∈ s.early g := hw
    refine hs.2.2.2.1 w ?_ x hx
    rcases List.mem_append.1 hw with h | h
    · obtain ⟨w', hw', h⟩ := List.mem_flatMap.1 h
      rcases List.mem_cons.1 h with h | h
      · cases h; exact List.mem_append_left _ hw'
      · obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
    · obtain ⟨_, hw', h⟩ := List.mem_map.1 h; cases h; exact List.mem_append_right _ hw'
  · have := makes_nodup (g := g) hs.2.1
    unfold Site.stages at this
    rw [List.filterMap_append] at this
    exact (List.nodup_append.1 this).1

/-! ## What the protocol has taken (B4.4.3; B5.5.1–2) -/

section
variable {P : Program Θ Empty} {m : Mach} {G : Guarded Θ Empty} {c i f : Nat} {K : List (Kont Θ Empty)} {B : List Nat} {N M : Nat}

/-- The mode of the authority that a transition binds to an internal name of the protocol, at its depth. -/
def takesMode (xs : List Nat) (n c : Nat) (x : Config (Ctl Θ Empty) × Act Θ Empty) (md : Mode) : Prop :=
  ∃ q a p o ls k h y r₁ r₂, x.2 = .op c (.core (.derive a p md)) o ls k ∧ x.1.Q c = some q ∧ q.depth = n ∧ q.cur = .run (.op h (some y) r₁ r₂) ∧ y ∈ xs

/-- **Before the boundary no replacement `Modify` and no authority of the result is taken** (B4.4.3; B5.5.3): every authority that the protocol binds to one of its names there is an `Observe`. -/
theorem no_replacement (hG : G.Formed) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (he : ∀ x ∈ h, ∃ done l au v, EarlyInv G c i K f B N M done l au v x.1) {s s' : RunState (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) s h s') : ∀ x ∈ h, ∀ md, takesMode G.names (framesOf K).length c x md → md = .observe := by
  rintro ⟨σ, a⟩ hx md ⟨q, b, p, o, ls, k, hd, y, r₁, r₂, ha, hq, hdp, hcur, hy⟩
  obtain ⟨done, l, au, v, hi⟩ := he _ hx
  obtain ⟨q₀, hq₀, hu, -, -, hpos⟩ := hi.pos
  cases Option.some.inj (hq.symm.trans hq₀)
  obtain ⟨r, hrest⟩ := hG.boundary
  cases hpos with
  | @start l _ h =>
    rw [hcur] at h
    cases l with
    | nil => rw [show staging [] G.rest = G.rest from rfl, hrest] at h; cases h
    | cons => cases h
  | passed h => rw [hcur] at h; cases h
  | @asking hd' x' l _ h _ he =>
    rw [hcur] at h; cases h
    have hmem : (.ask hd (some y) : SiteStage Θ Empty) ∈ G.stages := by rw [hi.stages]; simp
    obtain ⟨s₁, hst⟩ := hr.step_of hx
    simp only at ha; subst ha
    have hreq : hd.request q.env = some (.core (.derive b p md)) := by
      have key : ∀ {r}, request P q = some r → hd.request q.env = some r := fun hr => by
        obtain ⟨ph, env, pay, cur, k, n⟩ := q
        simp only at hcur hu; subst hcur
        cases ph <;> first | exact hu.elim | exact hr
      cases hst with
      | op hq' hr' => cases Option.some.inj (hq.symm.trans hq'); exact key hr'
    rcases hG.shape _ hmem with ⟨_, h⟩ | ⟨op, x, h | h, -⟩
    · cases h
    · cases h
      obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 hreq; cases h; rfl
    · cases h
      obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 hreq; cases h
  | inside hin =>
    -- the evaluation binds no internal name at this depth
    exfalso
    obtain ⟨M', K', hk, hb, -, -, hc, -⟩ := hin
    have hM : framesOf M' = [] := by
      have h₁ := congrArg List.length (calls_bare hb)
      unfold Ctl.depth at hdp
      rw [hk, framesOf_append, List.length_append] at hdp
      simp only [List.length_map] at h₁
      have h₁ : (framesOf K').length = (framesOf K).length := h₁
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [hcur] at hc
    exact hc.2.1 y (by rw [over_calls hM]; exact hy) rfl

/-- **A request of the activation designates no due reservation** (B5.5.2), before the boundary: neither as an operand, nor as an anchor, nor through what a nested call receives. -/
theorem early_request (hG : G.Formed) (hn : G.Names (upTo N M)) {done l : List (SiteStage Θ Empty)} {au : List (Nat × Nat)} {v : Env} {σ : Config (Ctl Θ Empty)}
    (hi : EarlyInv G c i K f B N M done l au v σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q) {d : Demand Θ} (hr : request P q = some (.core d)) : ∀ e ∈ au, ¬ d.Designates e.2 := by
  intro e he
  have hhid : ¬ (shownBut σ.st.S au).auth e.2 := fun h => h.2 (List.mem_map_of_mem he)
  have hold : (upTo N M).Le (shownBut σ.st.S au) := ⟨fun b hb => ⟨Nat.lt_of_lt_of_le hb hi.grown.1, fun hm => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact absurd hb (Nat.not_lt.2 (hi.fresh e he))⟩, fun p hp => ⟨Nat.lt_of_lt_of_le hp hi.grown.2, id⟩⟩
  obtain ⟨q₀, hq₀, hu, -, -, hpos⟩ := hi.pos
  cases Option.some.inj (hq.symm.trans hq₀)
  obtain ⟨r, hrest⟩ := hG.boundary
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  have none' : ∀ {p₁ p₂ : Plan Θ Empty}, cur = .run (.seq p₁ p₂) → False := fun h => by
    subst h; cases ph <;> first | exact hu.elim | cases hr
  cases hpos with
  | @start l _ h =>
    simp only at h
    cases l with
    | nil => exact (none' (h.trans (congrArg Cur.run hrest))).elim
    | cons => exact (none' h).elim
  | passed h hk =>
    simp only at h hk; subst h
    cases k with
    | nil => cases hk
    | cons κ k =>
      simp only [List.map_cons, List.cons.injEq] at hk
      cases κ <;> simp only [Kont.bare, reduceCtorEq, false_and] at hk
      cases ph <;> first | exact hu.elim | cases hr
  | inside hin =>
    rcases hin.request hu hr with ⟨d', hd, h | ⟨_, _, _, -, -, h, -⟩ | h⟩ | ⟨hx, I, k', hk'', -⟩ | ⟨t, ht, -⟩
    · cases hd; exact h.not_designates hhid
    · exact h.elim
    · exact (h.none fun _ h => h).elim
    · have := hx.2.1; rw [hk''] at this; cases this
    · obtain ⟨M', K', hk, hb, -⟩ := hin
      have h₁ := ht.2.2.2
      rw [hk] at h₁
      obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.1 h₁; cases hb
  | @asking h x l _ hcur hkt he' hp =>
    simp only at hcur he'; subst hcur
    have hreq : h.request env = some (.core d) := by cases ph <;> first | exact hu.elim | exact hr
    have hmem : (.ask h x : SiteStage Θ Empty) ∈ G.stages := by rw [hi.stages]; simp
    have h₁ : h.Inside (upTo N M) .none := Head.Owned.plain (hn _ hmem).1
    have h₂ := h₁.mono hold
    have hin : h.Inside (shownBut σ.st.S au) (G.own v) := by
      refine ⟨fun o' ho' => (h₂.opds o' ho').owned fun z hz => ?_, h₂.lits, h₂.honest⟩
      rcases hG.shape _ hmem with ⟨_, h⟩ | ⟨op, y, h | h, -, hav⟩
      · cases h
      all_goals cases h; rw [List.mem_singleton.1 ho']; exact hav z hz
    obtain ⟨d', hd', hdin⟩ := hin.request he' hreq
    cases hd'
    exact hdin.not_designates hhid

/-- **A due reservation is independent of every authority that exists** (B5.5.2; B5.11.3–4): it is in the origin chain of none, the ones created since included, so no exercise has a route through it; and no
place, usable or not, is anchored on it. -/
theorem outstanding_independent {S : SC} {p h : Nat} (r : Outstanding S f h p) : (∀ b, h ∉ S.flat.ancs b) ∧ ∀ q, h ∉ S.D q :=
  ⟨fun b => r.childless.not_anc _ b (Nat.lt_succ_self b), r.unanchored⟩

/-- **What a reservation keeps on the leaves that it covers** (B4.4.4; B5.5.1), between two states where it is due: the first one can be that of its acquisition, and the last one that where its O3 is requested. The
initialization of the leaf is the same, and so is its content if it is ordinary, unless the history has an O11 on it. Nothing is said of an external effect. -/
theorem outstanding_keeps (hdd : DDSound Θ.ks.toK) {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hk : KInvCA (stateAt s))
    (hr : Run (Step P (Ext.empty Θ) m) s h s') {a p : Nat} (r : Outstanding (stateAt s) f a p) (r' : Outstanding (stateAt s') f a p) {l : Nat} (hl : l ∈ region (stateAt s) p) :
    ((stateAt s').I l = (stateAt s).I l ∧ (Ordinary Θ l → (sharedAt s').V l = (sharedAt s).V l)) ∨ ∃ x ∈ h, x.2.SharedWrite x.1.st.S l := by
  obtain ⟨_, ⟨y, hy, ya, -⟩, -⟩ := r'.held
  exact reservation_keeps hdd hk hr (r.reserves hl) ⟨y, hy, ya⟩

/-! ## Nested protocols (B5.5.3) -/

/-- **The innermost protocol is withdrawn first** (B5.5.3; B4.4.3). `G'` is abandoned inside an evaluation of `G`, at any depth of nested calls: its continuations `K'` contain those of `G`. On every prefix, either it is
still being withdrawn, or it has been entirely withdrawn and its region is left; and until then the reservations of `G` are those that it had, all still due. They are kept if the transfer lands before `G`. -/
theorem nested_withdrawal (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hG : G.Formed) (hn : G.Names (upTo N M)) {G' : Guarded Θ Empty} {i' f' : Nat} {B₁ : List Nat} {M₀ K' : List (Kont Θ Empty)}
    {r : Plan Θ Empty} (hK : K'.map Kont.bare = (M₀ ++ .seq r :: .scope (G.act i) :: K).map Kont.bare) {y : Way} {s st : RunState (Ctl Θ Empty)}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h st) :
    ∀ {σ : Config (Ctl Θ Empty)} {done l : List (SiteStage Θ Empty)} {au rest' au' : List (Nat × Nat)} {v v' : Env}, s = .running σ → EarlyInv G c i K f B N M done l au v σ →
      LeavingInv G' c i' K' f' B₁ y rest' au' v' σ →
      (∃ out rest₁, rest' = out ++ rest₁ ∧ h.filterMap (withdraws c) = out.map (·.2) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → LeavingInv G' c i' K' f' B₁ y rest₁ au' v' σ' ∧
          ∃ done₁ l₁ au₁ v₁, EarlyInv G c i K f B N M done₁ l₁ au₁ v₁ σ' ∧ au₁.map (·.2) = au.map (·.2)) ∨
        ∃ h₂ h₃ σ₂, h = h₂ ++ h₃ ∧ Run (Step P (Ext.empty Θ) m) s h₂ (.running σ₂) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₂) h₃ st ∧ h₂.filterMap (withdraws c) = rest'.map (·.2) ∧
          (∃ done₁ l₁ au₁ v₁, EarlyInv G c i K f B N M done₁ l₁ au₁ v₁ σ₂ ∧ au₁.map (·.2) = au.map (·.2)) ∧ ∃ q, σ₂.Q c = some q ∧ q.cur = .leave y ∧ q.kont.map Kont.bare = K'.map Kont.bare := by
  have hlen : K.length + 2 ≤ K'.length := by have := bare_length hK; simp only [List.length_append, List.length_cons] at this; omega
  induction hr with
  | nil =>
    intro σ done l au rest' au' v v' e hi hw
    subst e
    exact .inl ⟨[], rest', rfl, rfl, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨hw, _, _, _, _, hi, rfl⟩⟩
  | @cons σ₀ a s₁ s₂ h hst hr ih =>
    intro σ done l au rest' au' v v' e hi hw
    cases e
    cases s₁ with
    | stopped σ₁ =>
      have hs : σ₁ = σ₀ ∧ a.req? = none := by cases hst <;> exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hn'⟩ := hs
      cases hr
      exact .inl ⟨[], rest', rfl, by rw [List.filterMap_cons, withdraws_other (.inr hn')]; rfl, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨hw, _, _, _, _, hi, rfl⟩⟩
    | running σ₁ =>
      -- the outer protocol goes on, with the same reservations
      have outer : (∀ q, σ₁.Q c = some q → K'.length ≤ q.kont.length) → (a.ctx ≠ c ∨ a.req? = none ∨ ∃ b o ls n, a = .op c (.core (.release b)) o ls n) →
          ∃ done₁ l₁ au₁ v₁, EarlyInv G c i K f B N M done₁ l₁ au₁ v₁ σ₁ ∧ au₁.map (·.2) = au.map (·.2) := fun hdeep hact => by
        rcases early_step hP hdd hG hn hi hst with ⟨done₁, l₁, au₁, v₁, hi₁, hd⟩ | ⟨-, -, q, hq, hcur, -⟩ | ⟨-, -, w, l', y', -, -, hl⟩
        · refine ⟨done₁, l₁, au₁, v₁, hi₁, hd.trans ?_⟩
          rcases hact with h | h | ⟨b, o, ls, n, ha⟩
          · exact due_other (.inl h)
          · exact due_other (.inr h)
          · refine dueAfter_none (fun b' hb' hm => ?_) (by rw [ha]; rfl)
            obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb'
            obtain ⟨q, hq, -⟩ := hi.pos
            have hreq : request P q = some (.core (.release b)) := by
              subst ha
              cases hst with
              | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq); exact hr₀
            rw [ha] at hm
            exact early_request hG hn hi hq hreq e he (disposes_designates hm).2
        · exfalso
          obtain ⟨p, hp⟩ := hG.boundary
          obtain ⟨q', hq', -, -, -, h⟩ := hw.pos
          cases Option.some.inj (hq.symm.trans hq')
          rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hcur] at h <;> cases h
        · exfalso
          obtain ⟨q', hq', -, -, -, h⟩ := hl.pos
          have h₁ := hdeep q' hq'
          rcases h with ⟨-, k, hk, hb, -⟩ | ⟨-, hb⟩
          · have := bare_length hb; rw [hk, List.length_cons] at h₁; omega
          · have := bare_length hb; omega
      have deep : ∀ {rest₁ : List (Nat × Nat)}, LeavingInv G' c i' K' f' B₁ y rest₁ au' v' σ₁ → ∀ q, σ₁.Q c = some q → K'.length ≤ q.kont.length := fun hl q hq => by
        obtain ⟨q', hq', -, -, -, h⟩ := hl.pos
        cases Option.some.inj (hq.symm.trans hq')
        rcases h with ⟨-, k, hk, hb, -⟩ | ⟨-, hb⟩
        · have := bare_length hb; rw [hk, List.length_cons]; omega
        · exact Nat.le_of_eq (bare_length hb).symm
      have same : ∀ {au₁ : List (Nat × Nat)}, au₁.map (·.2) = au.map (·.2) →
          (∃ done₁ l₁ au₂ v₁, EarlyInv G c i K f B N M done₁ l₁ au₂ v₁ σ₁ ∧ au₂.map (·.2) = au₁.map (·.2)) → ∃ done₁ l₁ au₂ v₁, EarlyInv G c i K f B N M done₁ l₁ au₂ v₁ σ₁ ∧ au₂.map (·.2) = au.map (·.2) :=
        fun h ⟨a, b, c, d, e, g⟩ => ⟨a, b, c, d, e, g.trans h⟩
      rcases leaving_step hP hdd hw hst with ⟨hw', hn'⟩ | ⟨e, rest₁, o, ls, fr, rfl, ha, hw'⟩ | ⟨rfl, hn', rfl, -, q, hq, hu, hcur, hk⟩
      · obtain ⟨done₁, l₁, au₁, v₁, hi₁, he₁⟩ := outer (deep hw') (hn'.imp_right .inl)
        rcases ih rfl hi₁ hw' with ⟨out, rest₂, h₁, h₂, h₃⟩ | ⟨h₂, h₃, σ₂, rfl, g₁, g₂, g₃, ⟨d, l, au₂, v₂, g₄, g₅⟩, g₆⟩
        · exact .inl ⟨out, rest₂, h₁, by rw [List.filterMap_cons, withdraws_other hn']; exact h₂, fun σ' h => by
            obtain ⟨g₁, d, l, au₂, v₂, g₂, g₃⟩ := h₃ σ' h; exact ⟨g₁, d, l, au₂, v₂, g₂, g₃.trans he₁⟩⟩
        · exact .inr ⟨(σ₀, a) :: h₂, h₃, σ₂, rfl, .cons hst g₁, g₂, by rw [List.filterMap_cons, withdraws_other hn']; exact g₃, ⟨d, l, au₂, v₂, g₄, g₅.trans he₁⟩, g₆⟩
      · obtain ⟨done₁, l₁, au₁, v₁, hi₁, he₁⟩ := outer (deep hw') (.inr (.inr ⟨_, _, _, _, ha⟩))
        have hwd : withdraws c (σ₀, a) = some e.2 := by rw [ha]; exact ite_eq_left rfl
        rcases ih rfl hi₁ hw' with ⟨out, rest₂, h₁, h₂, h₃⟩ | ⟨h₂, h₃, σ₂, rfl, g₁, g₂, g₃, ⟨d, l, au₂, v₂, g₄, g₅⟩, g₆⟩
        · exact .inl ⟨e :: out, rest₂, by rw [h₁]; rfl, by rw [List.filterMap_cons, hwd]; exact congrArg (e.2 :: ·) h₂, fun σ' h => by
            obtain ⟨g₁, d, l, au₂, v₂, g₂, g₃⟩ := h₃ σ' h; exact ⟨g₁, d, l, au₂, v₂, g₂, g₃.trans he₁⟩⟩
        · exact .inr ⟨(σ₀, a) :: h₂, h₃, σ₂, rfl, .cons hst g₁, g₂, by rw [List.filterMap_cons, hwd]; exact congrArg (e.2 :: ·) g₃, ⟨d, l, au₂, v₂, g₄, g₅.trans he₁⟩, g₆⟩
      · have hdeep : ∀ q', σ₁.Q a.ctx = some q' → K'.length ≤ q'.kont.length := fun q' hq' => by
          cases Option.some.inj (hq.symm.trans hq'); exact Nat.le_of_eq (bare_length hk).symm
        exact .inr ⟨[(σ₀, a)], h, σ₁, rfl, .cons hst (.nil _), hr, by rw [List.filterMap_cons, withdraws_other (.inr hn')]; rfl, outer hdeep (.inr (.inl hn')), q, hq, hcur, hk⟩

/-! ## From the start of a program (B1.6; B5.5.1–4) -/

/-- An execution without operation of a mutex keeps the administration as it is (S2 C13, C16–C18, C22). -/
theorem run_library {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') (hn : ∀ x ∈ h, ¬ x.2.Locks) : (sharedAt s').L = (sharedAt s).L :=
  (admin_run hr hn).2

/-- The history creates no context (B7.3): the domain of the executions of one context. -/
def Unlaunched {X : Type} (h : List (Config (Ctl Θ X) × Act Θ X)) : Prop := ∀ x ∈ h, ¬ x.2.Launches

theorem Unlaunched.left {X : Type} {h₁ h₂ : List (Config (Ctl Θ X) × Act Θ X)} (h : Unlaunched (h₁ ++ h₂)) : Unlaunched h₁ := fun x hx => h x (List.mem_append_left _ hx)
theorem Unlaunched.right {X : Type} {h₁ h₂ : List (Config (Ctl Θ X) × Act Θ X)} (h : Unlaunched (h₁ ++ h₂)) : Unlaunched h₂ := fun x hx => h x (List.mem_append_right _ hx)

/-- Without launch, only the initial context has a control (B1.6). -/
theorem run_alone {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s : RunState (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h s) (hn : Unlaunched h) :
    ∀ σ, s = .running σ ∨ s = .stopped σ → ∀ d, d ≠ 0 → σ.Q d = none := by
  have key : ∀ {s₀ s : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s₀ h s → Unlaunched h →
      (∀ σ, s₀ = .running σ ∨ s₀ = .stopped σ → ∀ d, d ≠ 0 → σ.Q d = none) → ∀ σ, s = .running σ ∨ s = .stopped σ → ∀ d, d ≠ 0 → σ.Q d = none := by
    intro s₀ s h hr
    induction hr with
    | nil => exact fun _ h => h
    | @cons σ a s₁ s₂ h hst _ ih =>
      intro hn hσ
      refine ih (fun x hx => hn x (.tail _ hx)) fun σ₁ h₁ d hd => ?_
      have hσ := hσ σ (.inl rfl)
      rcases h₁ with rfl | rfl
      · have hac : a.ctx = 0 := Decidable.byContradiction fun hne => by
          have : ∃ q, σ.Q a.ctx = some q := by
            cases hst with
            | tau h | op h | failed h | complete h => exact ⟨_, h⟩
          rw [hσ _ hne] at this; obtain ⟨_, h⟩ := this; cases h
        exact (others_same hst (hn _ (.head _)) d (hac ▸ hd)).trans (hσ d hd)
      · cases hst <;> exact hσ d hd
  exact key hr hn fun σ₁ h => by rcases h with h | h <;> cases h; exact fun d hd => by simp [Program.init, hd]

/-- **The stack of a user control** (B1.6, B2.9.1; B7.5): on every execution, that of its open calls above the initial frame of its context, or above that of the entry and the base. -/
theorem user_stack (hP : InitContract P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} {q : Ctl Θ Empty}
    (hq : σ.Q c = some q) (hu : q.phase.User) : ∃ f B, σ.st.S.stk c = q.calls ++ f :: B := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  by_cases hc : c = 0
  · subst hc
    obtain ⟨-, e, h⟩ := entry_stack hP hE Ext.empty_keepsBoot hr hq hu
    exact ⟨e, [0], h⟩
  have key : ∀ {s₀ s : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s₀ h s → ∀ {σ₀ : Config (Ctl Θ Empty)} {h₀ : List (Config (Ctl Θ Empty) × Act Θ Empty)},
      s₀ = .running σ₀ → Run (Step P (Ext.empty Θ) m) (.running P.init) h₀ (.running σ₀) → (∀ d q, d ≠ 0 → σ₀.Q d = some q → ∃ f, σ₀.st.S.stk d = q.calls ++ [f]) →
      ∀ σ, s = .running σ → ∀ d q, d ≠ 0 → σ.Q d = some q → ∃ f, σ.st.S.stk d = q.calls ++ [f] := by
    intro s₀ s h hr
    induction hr with
    | nil => intro σ₀ h₀ e _ hi σ e'; cases e; cases e'; exact hi
    | @cons σ₁ a s₁ s₂ h hst hr ih =>
      intro σ₀ h₀ e hr₀ hi σ e'
      cases e
      cases s₁ with
      | stopped σ₂ => obtain ⟨-, rfl⟩ := hr.stopped; cases e'
      | running σ₂ =>
        have hr₁ := hr₀.append (.cons hst (.nil _))
        refine ih rfl hr₁ (fun d q' hd hq' => ?_) σ e'
        have hb₀ := run_bootInv hP hE Ext.empty_keepsBoot hr₀ σ₁ (.inl rfl)
        have hb₁ := run_bootInv hP hE Ext.empty_keepsBoot hr₁ σ₂ (.inl rfl)
        have hu' : q'.phase.User := by rw [hb₁.others d q' hd hq']; trivial
        cases hq : σ₁.Q d with
        | none =>
          -- the context is created by this step
          have hda : d ≠ a.ctx := fun e => by
            have : ∃ q, σ₁.Q a.ctx = some q := by
              cases hst with
              | tau h | op h | failed h | complete h => exact ⟨_, h⟩
            rw [← e, hq] at this; obtain ⟨_, h⟩ := this; cases h
          rcases others_cases hst hda with e | ⟨hl, hdc, _, _, _, t, hqa, hua, hca, ht, -, -, e⟩
          · rw [e, hq] at hq'; cases hq'
          · cases Option.some.inj (hq'.symm.trans e)
            obtain ⟨_, _, _, _, _, hs⟩ := launches_succ hst hl
            exact ⟨σ₁.st.S.nF, by unfold SC.stk; rw [launch_contexts hs, hdc]; simp [Ctl.calls, Func.launched, framesOf]⟩
        | some q =>
          obtain ⟨f, hf⟩ := hi d q hd hq
          have hu : q.phase.User := by rw [hb₀.others d q hd hq]; trivial
          rcases step_stack hE Ext.empty_keepsFrames hb₀.live hb₀.kernel hst hq hu hq' hu' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨g, h₁, h₂⟩
          · exact ⟨f, by rw [h₁, h₂]; exact hf⟩
          · exact ⟨f, by rw [h₁, h₂, hf]; rfl⟩
          · exact ⟨f, by rw [h₂, hf, h₁]; rfl⟩
  obtain ⟨f, h⟩ := key hr rfl (.nil _) (fun d q hd hq => by simp [Program.init, hd] at hq) σ rfl c q hc hq
  exact ⟨f, [], h⟩

/-- **The reservations of a protocol on every execution of a grounded program** (B4.4.3; B5.5.1–3): from any occurrence of a formed protocol, reached from the start of the program, each prefix is one of those of
`protocol_start` and `Traversed`, for the frame that is current at this occurrence. No verdict, no progress and no success is assumed. -/
theorem protocol_withdrawn (hP : InitContract P) (hg : P.Grounded) (hG : G.Formed) {h₀ : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty}
    (hr₀ : Run (Step P (Ext.empty Θ) m) (.running P.init) h₀ (.running σ)) (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run G.plan) {st : RunState (Ctl Θ Empty)}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ) h st) :
    ∃ f B, σ.st.S.stk c = q.calls ++ B ∧ (σ.st.S.view c).top = f ∧ G.Names (upTo σ.st.S.A.length σ.st.S.P.length) ∧
      (((∀ x ∈ h, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Entering₀ G q q') ∨
        ∃ h₁ h₂ σ₁, h = h₁ ++ h₂ ∧ (∀ x ∈ h₁, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st ∧
          EarlyInv G c q.next q.kont f B σ.st.S.A.length σ.st.S.P.length [] G.stages [] q.env σ₁ ∧
          Traversed P m G c q.next q.kont f B σ.st.S.A.length σ.st.S.P.length (.running σ₁) h₂ st) := by
  have hi := init_contentInv hP
  obtain ⟨e, B₀, hstk⟩ := user_stack hP hr₀ hq hu
  obtain ⟨f, B', hB⟩ : ∃ f B', σ.st.S.stk c = f :: B' := by rw [hstk]; cases q.calls <;> exact ⟨_, _, rfl⟩
  have hk := run_kInvCA (Ext.empty_lawful m) hP.disjoint hr₀ hi.1.kernel
  obtain ⟨g₁, g₂⟩ := protocol_start (f := f) (B := e :: B₀) hg.funs hP.disjoint hG (controlLive_run (Ext.empty_lawful m) hi.2 hr₀) hk (run_idsBound hP hr₀).2
    (names_run_at hg hr₀ hq hu.begun) hq hu hcur hstk hB hr
  exact ⟨f, e :: B₀, hstk, SC.view_top hB, g₁, g₂⟩

/-- **The O3 of a withdrawal is legal when it is due, on every execution of a program** (B5.5.3–4; S1 §62.1–5): the kernel conditions, the encapsulation and the termination contract hold in the state where the
region asks for it, and the frame that has taken the reservation is the current one, after the exits of the nested calls and a recursive return included. The only premise on the contracts is that they let a
reservation end (`ReservationsEnd`). Without operation of a mutex, no authority of the library restricts it (S2 C22). -/
theorem withdrawal_legal (hE : ReservationsEnd Θ) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hn : ∀ x ∈ h, ¬ x.2.Locks) {y : Way}
    {e : Nat × Nat} {rest au : List (Nat × Nat)} {v : Env} (hi : LeavingInv G c i K f B y (e :: rest) au v σ) :
    ∃ q, σ.Q c = some q ∧ (σ.st.S.view c).top = f ∧ Legal c (.release e.2 : Demand Θ) σ.st ∧ ((q.cur = .leave y ∧ request P q = none) ∨ request P q = some (.core (.release e.2))) :=
  leaving_legal hE (run_library hr hn) hi

/-! ## Two withdrawals (B5.5.4) -/

/-- **The effects of the ends of two distinct authorities that a frame holds commute** (B5.5.4; S1 §62.1–4): each end keeps the kernel conditions of the other, and both orders give one state. The reverse order of the acquisitions remains the designated one: this says nothing of
the events, nor of an interference, nor of S1 §62.5. -/
theorem releases_commute {s : S3} {a b : Nat} {x y : Authority} {g g' : Nat} (hab : a ≠ b) (hx : s.A[a]? = some x) (hy : s.A[b]? = some y) (hxf : x.holder = .frame g) (hyf : y.holder = .frame g') (ha : ReleasePre s a) (hb : ReleasePre s b) :
    ReleasePre (releaseEff s a) b ∧ ReleasePre (releaseEff s b) a ∧ releaseEff (releaseEff s a) b = releaseEff (releaseEff s b) a := by
  have eff : ∀ {s : S3} {a : Nat} {x : Authority} {g : Nat}, s.A[a]? = some x → x.holder = .frame g → releaseEff s a = { s with A := s.A.set a { x with active := false } } := fun {s a x g} hx hg => by
    unfold releaseEff; rw [hx]; simp [hg]
  have other : ∀ {a b : Nat} {x y : Authority}, a ≠ b → s.A[b]? = some y → (s.A.set a { x with active := false })[b]? = some y := fun hab hy => by rw [List.getElem?_set_ne hab]; exact hy
  have keeps : ∀ {a b : Nat} {x y : Authority} {g g' : Nat}, a ≠ b → s.A[a]? = some x → s.A[b]? = some y → x.holder = .frame g → y.holder = .frame g' → ReleasePre s b → ReleasePre (releaseEff s a) b := by
    intro a b x y g g' hab hx hy hxf hyf hb
    rw [eff hx hxf]
    have org : ∀ j, ({ s with A := s.A.set a { x with active := false } } : S3).org j = s.org j := fun j => by
      show ((s.A.set a { x with active := false })[j]?).bind (·.origin) = (s.A[j]?).bind (·.origin)
      by_cases hj : a = j
      · subst hj; rw [List.getElem?_set_self (lt_of_getElem? hx), hx]; rfl
      · rw [List.getElem?_set_ne hj]
    have anc : ∀ j, ({ s with A := s.A.set a { x with active := false } } : S3).ancs j = s.ancs j := fun j => congrArg (fun o => Access.chain o j) (funext org)
    have hby := other (x := x) hab hy
    obtain ⟨z, hz, hza⟩ := hb.active
    cases hy.symm.trans hz
    have hd := hb.derived
    have hr := hb.holderRight
    rw [hy] at hd hr
    have hr : HolderRight s y.holder := hr
    refine ⟨⟨y, hby, hza⟩, by show OptP ((s.A.set a _)[b]?) _ False; rw [hby]; exact hd, by show OptP ((s.A.set a _)[b]?) _ False; rw [hby]; show HolderRight _ y.holder; rw [hyf] at hr ⊢; exact hr, fun j hj hm hact => ?_, fun q hq hu hm => ?_⟩
    · rw [anc] at hm
      obtain ⟨z, hz, za⟩ := hact
      have hz : (s.A.set a { x with active := false })[j]? = some z := hz
      by_cases hj' : a = j
      · subst hj'; rw [List.getElem?_set_self (lt_of_getElem? hx)] at hz; cases hz; cases za
      · rw [List.getElem?_set_ne hj'] at hz
        exact hb.noActiveDesc j (by simpa using hj) hm ⟨z, hz, za⟩
    · have := hb.anchors q hq (S3.Usable.congr (s := s) (s' := { s with A := s.A.set a { x with active := false } }) rfl rfl rfl |>.1 hu) hm
      rw [hy] at this
      show ((s.A.set a _)[b]?).map _ = _
      rw [hby]; exact this
  refine ⟨keeps hab hx hy hxf hyf hb, keeps hab.symm hy hx hyf hxf ha, ?_⟩
  rw [eff hx hxf, eff hy hyf, eff (s := { s with A := s.A.set a { x with active := false } }) (other hab hy) hyf, eff (s := { s with A := s.A.set b { y with active := false } }) (other hab.symm hx) hxf]
  show ({ s with A := (s.A.set a _).set b _ } : S3) = { s with A := (s.A.set b _).set a _ }
  rw [List.set_comm _ _ hab]

end

end Ern.ControlFlow
