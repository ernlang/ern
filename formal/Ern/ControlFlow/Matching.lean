import Ern.ControlFlow.Interrupt
import Ern.ControlFlow.Assign

/-!
# The reservations of a protocol and the designations of their operands (B5.4.1; B6.3.4)

Each reservation that a protocol holds is matched with the O1 of the actual history that has acquired it: the stage that asked for it, the authority and the place that its operand designated in the state of this request, and the fresh identity.
The operand still designates them afterwards, because no later stage binds its name. Nothing is assumed of the success of a request.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {P : Program Θ Empty} {m : Mach}

/-- The name `y` has the value `w` for what the control evaluates at the level of the continuations `K`: at this level, or inside a part that spares `y`. -/
def Valued (y : Nat) (w : LVal) (K : List (Kont Θ Empty)) (q : Ctl Θ Empty) : Prop :=
  (q.kont.map Kont.bare = K.map Kont.bare ∧ q.env y = some w) ∨ ∃ p, Within y w (.seq p :: K) q

/-- The operand `o` designates `u` at the level of the continuations `K`, whatever the depth of the control. -/
def Denotes (o : Opd) (u : LVal) (K : List (Kont Θ Empty)) (q : Ctl Θ Empty) : Prop :=
  ∃ e : Env, o.eval e = some u ∧ ∀ y ∈ o.name?, ∃ w, e y = some w ∧ Valued y w K q

theorem Denotes.eval {o : Opd} {u : LVal} {K : List (Kont Θ Empty)} {q : Ctl Θ Empty} (h : Denotes o u K q) (hk : q.kont.map Kont.bare = K.map Kont.bare) : o.eval q.env = some u := by
  obtain ⟨e, h₁, h₂⟩ := h
  have key : ∀ y ∈ o.name?, q.env y = e y := fun y hy => by
    obtain ⟨w, h₃, h₄ | ⟨p, -, ⟨-, -, N, K', h₄, -, h₅⟩ | ⟨M, I, N, K', h₄, -, -, h₅⟩⟩⟩ := h₂ y hy
    · rw [h₃]; exact h₄.2
    all_goals
      have h₆ := congrArg List.length hk; have h₇ := congrArg List.length h₅
      rw [h₄] at h₆
      simp only [List.length_map, List.length_append, List.length_cons] at h₆ h₇; omega
  cases o with
  | lit => exact h₁
  | var y => exact (key y rfl).trans h₁
  | nth y i =>
    show (match q.env y with | some (.desigs l) => _ | _ => _) = _; rw [key y rfl]; exact h₁

theorem denotes_level {o : Opd} {u : LVal} {K : List (Kont Θ Empty)} {q : Ctl Θ Empty} (h : o.eval q.env = some u) (hs : ∀ y ∈ o.name?, ∀ w, q.env y = some w → Valued y w K q) : Denotes o u K q := by
  refine ⟨q.env, h, fun y hy => ?_⟩
  cases o with
  | lit => cases hy
  | var x =>
    obtain rfl : x = y := Option.some.inj hy
    exact ⟨u, h, hs x rfl u h⟩
  | nth x i =>
    obtain rfl : x = y := Option.some.inj hy
    have h : (match q.env x with | some (.desigs l) => l[i]?.map fun t => LVal.desig t.1 t.2 | _ => none) = some u := h
    cases hw : q.env x with
    | none => rw [hw] at h; cases h
    | some w => exact ⟨w, rfl, hs x rfl w hw⟩

variable {G : Guarded Θ Empty} {c i f : Nat} {K : List (Kont Θ Empty)} {B : List Nat} {N M : Nat}

/-- No stage after a reservation binds the name of its operand (B5.4.1): the designation is fixed once. -/
def Guarded.Steady (G : Guarded Θ Empty) : Prop := G.stages.Pairwise fun t t' => ∀ o x, t = .ask (.derive o .observe) x → ∀ y ∈ o.name?, t'.plan.Spares y

theorem seq_start {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) {q : Ctl Θ Empty} (hq : σ.Q a.ctx = some q) (hu : q.phase.User) {p₁ p₂ : Plan Θ Empty} (hcur : q.cur = .run (.seq p₁ p₂)) :
    σ'.Q a.ctx = some { q with cur := .run p₁, kont := .seq p₂ :: q.kont } := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  simp only at hcur hu; subst hcur
  obtain ⟨q'', ht, hq'', -⟩ := step_local h hq hu (by cases ph <;> first | exact hu.elim | rfl)
  have : tauStep (⟨ph, env, pay, .run (.seq p₁ p₂), k, n⟩ : Ctl Θ Empty) = some ⟨ph, env, pay, .run p₁, .seq p₂ :: k, n⟩ := by cases ph <;> first | exact hu.elim | rfl
  rw [hq'', ← ht, this]

/-- A transition keeps the value of a name that the stages left spare, at the level of the protocol. -/
theorem valued_step {done l : List (SiteStage Θ Empty)} {au : List (Nat × Nat)} {v : Env} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hG : G.Formed) (hi : EarlyInv G c i K f B N M done l au v σ)
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) {q q' : Ctl Θ Empty} (hq : σ.Q c = some q) (hq' : σ'.Q c = some q') {y : Nat} {w : LVal} (hl : ∀ t ∈ l, t.plan.Spares y)
    (hs : Valued y w (.scope (G.act i) :: K) q) : Valued y w (.scope (G.act i) :: K) q' := by
  by_cases hac : a.ctx = c
  · subst hac
    rcases hs with ⟨hk, hy⟩ | ⟨p, hw⟩
    · obtain ⟨q₀, hq₀, hu, -, -, hpos⟩ := hi.pos
      cases Option.some.inj (hq.symm.trans hq₀)
      have hlen := congrArg List.length hk
      -- the next part starts
      have start : ∀ {p₁ p₂ : Plan Θ Empty}, q.cur = .run (.seq p₁ p₂) → p₁.Spares y → Valued y w (.scope (G.act i) :: K) q' := fun {p₁ p₂} hcur hp => by
        rw [Option.some.inj (hq'.symm.trans (seq_start h hq hu hcur))]
        exact .inr ⟨p₂, hu.begun, .inl ⟨hy, hp, [], .seq p₂ :: q.kont, rfl, fun _ h => absurd h List.not_mem_nil, by rw [List.map_cons, List.map_cons, hk]⟩⟩
      cases hpos with
      | @start l _ hcur =>
        cases l with
        | nil =>
          obtain ⟨p, hp⟩ := hG.boundary
          exact start (p₁ := .skip) (p₂ := p) (by rw [hcur, ← hp]; rfl) trivial
        | cons t l => exact start (p₁ := t.plan) (p₂ := staging l G.rest) hcur (hl t (.head _))
      | inside hin =>
        obtain ⟨M', K', hk₁, hk₂, -⟩ := hin
        have h₂ := congrArg List.length hk₂; have h₁ := congrArg List.length hk₁
        simp only [List.length_map, List.length_append, List.length_cons] at hlen h₁ h₂; omega
      | asking _ hk₂ | passed _ hk₂ =>
        have h₂ := congrArg List.length hk₂
        simp only [List.length_map, List.length_cons] at hlen h₂; omega
    · rcases within_step_env (Ext.empty_lawful m) hi.live h hq hw hq' with hw' | ⟨κ, K', h₁, ⟨h₂, h₃⟩ | ⟨-, p', h₃⟩⟩
      · exact .inr ⟨p, hw'⟩
      · rw [List.map_cons] at h₁
        obtain ⟨rfl, rfl⟩ := List.cons.inj h₁
        exact .inl ⟨h₂, h₃ p rfl⟩
      · rw [List.map_cons] at h₁
        obtain ⟨h₁, -⟩ := List.cons.inj h₁
        rw [h₃] at h₁; cases h₁
  · cases Option.some.inj ((hq'.symm.trans (others_same h c (Ne.symm hac))).trans hq); exact hs

/-- **The acquisition of a reservation in the history** (B5.4.1; B6.3.4, points 1 to 5): the activation of the protocol, at the stage that writes the operand `o` and the name `y`, has performed the O1 `Observe` on the authority `b` and the place `p` that `o` designates there; its fresh identity is `e`,
bound to `y`, held by the frame `f`; and `o` still designates them for the protocol. -/
structure Matched (G : Guarded Θ Empty) (c i : Nat) (K : List (Kont Θ Empty)) (h : List (Config (Ctl Θ Empty) × Act Θ Empty)) (done : List (SiteStage Θ Empty)) (v : Env) (q : Ctl Θ Empty) (y e : Nat) (o : Opd) (b p : Nat) : Prop where
  stage : .ask (.derive o .observe) (some y) ∈ done
  event : ∃ h₁ σa ob ls fr h₂ qa p', h = h₁ ++ (σa, .op c (.core (.derive b p .observe)) ob ls fr) :: h₂ ∧ σa.Q c = some qa ∧ qa.cur = .run (.op (.derive o .observe) (some y) .skip .skip) ∧
    qa.kont.map Kont.bare = (Kont.seq p' :: .scope (G.act i) :: K).map Kont.bare ∧ o.eval qa.env = some (.desig b p) ∧ σa.st.S.A.length = e
  bound : v y = some (.desig e p)
  still : Denotes o (.desig b p) (.scope (G.act i) :: K) q

/-- **One transition keeps the correspondence** (B6.3.4), for the reservations that the protocol holds and for the one that it takes. -/
theorem matched_step (hG : G.Formed) (hst : G.Steady) {done l done' l' : List (SiteStage Θ Empty)} {au au' : List (Nat × Nat)} {v v' : Env} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hi : EarlyInv G c i K f B N M done l au v σ) (hs : Step P (Ext.empty Θ) m σ a (.running σ')) (hli : Links G c i K done l au v σ a done' l' au' v') {q q' : Ctl Θ Empty} (hq : σ.Q c = some q) (hq' : σ'.Q c = some q')
    (hm : ∀ e ∈ au, ∃ o b p, Matched G c i K h done v q e.1 e.2 o b p) : ∀ e ∈ au', ∃ o b p, Matched G c i K (h ++ [(σ, a)]) done' v' q' e.1 e.2 o b p := by
  obtain ⟨hv, hli⟩ := hli
  have spares : ∀ {o : Opd} {x : Option Nat}, .ask (.derive o .observe) x ∈ done → ∀ y ∈ o.name?, ∀ t ∈ l, t.plan.Spares y := fun hd y hy t ht => by
    have := hst; unfold Guarded.Steady at this; rw [hi.stages] at this
    exact (List.pairwise_append.1 this).2.2 _ hd t ht _ _ rfl y hy
  have old : ∀ {e : Nat × Nat}, e ∈ au → (∀ t ∈ done, t ∈ done') → ∃ o b p, Matched G c i K (h ++ [(σ, a)]) done' v' q' e.1 e.2 o b p := fun {e} he hd => by
    obtain ⟨o, b, p, h₁, ⟨h₂, σa, ob, ls, fr, h₃, qa, p', rfl, g⟩, h₄, en, h₅, h₆⟩ := hm e he
    refine ⟨o, b, p, hd _ h₁, ⟨h₂, σa, ob, ls, fr, h₃ ++ [(σ, a)], qa, p', by simp, g⟩, (hv e he).trans h₄, en, h₅, fun y hy => ?_⟩
    obtain ⟨w, g₁, g₂⟩ := h₆ y hy
    exact ⟨w, g₁, valued_step hG hi hs hq hq' (spares h₁ y hy) g₂⟩
  rcases hli with ⟨rfl, t, rfl⟩ | ⟨o, y, b, p, ob, ls, fr, q₀, rfl, rfl, rfl, rfl, hq₀, hcur, hk, ho, hb⟩
  · exact fun e he => old he fun t ht => List.mem_append_left _ ht
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact old he fun t ht => List.mem_append_left _ ht
    · rw [List.mem_singleton.1 he]
      cases Option.some.inj (hq.symm.trans hq₀)
      refine ⟨o, b, p, List.mem_append_right _ (.head _), ⟨h, σ, ob, ls, fr, [], q, _, rfl, hq, hcur, hk, ho, rfl⟩, hb, q.env, ho, fun z hz => ?_⟩
      have hzy : z ≠ y := fun e => by
        have hmem : (.ask (.derive o .observe) (some y) : SiteStage Θ Empty) ∈ G.stages := by rw [hi.stages]; simp
        have hav : o.Avoids y := by
          rcases hG.shape _ hmem with ⟨_, h⟩ | ⟨o', y', h | h, hy', hav⟩ <;> cases h
          exact hav _ hy'
        cases o with
        | lit => cases hz
        | var x | nth x _ => exact hav ((Option.some.inj hz).trans e)
      have hlit : ∃ w, q.env z = some w := by
        cases o with
        | lit => cases hz
        | var x => obtain rfl : x = z := Option.some.inj hz; exact ⟨_, ho⟩
        | nth x k =>
          obtain rfl : x = z := Option.some.inj hz
          have ho : (match q.env x with | some (.desigs l) => l[k]?.map fun t => LVal.desig t.1 t.2 | _ => none) = some _ := ho
          cases hw : q.env x with
          | none => rw [hw] at ho; cases ho
          | some w => exact ⟨w, rfl⟩
      obtain ⟨w, hw⟩ := hlit
      refine ⟨w, hw, valued_step hG hi hs hq hq' (fun t ht => ?_) (.inr ⟨staging l' G.rest, ?_⟩)⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨fun e => hzy (Option.some.inj e).symm, trivial, trivial⟩
        · have := hst; unfold Guarded.Steady at this; rw [hi.stages] at this
          exact (List.pairwise_cons.1 (List.pairwise_append.1 this).2.1).1 t ht _ _ rfl z hz
      · obtain ⟨q₁, hq₁, hu, -⟩ := hi.pos
        cases Option.some.inj (hq.symm.trans hq₁)
        exact ⟨hu.begun, .inl ⟨hw, by rw [hcur]; exact ⟨fun e => hzy (Option.some.inj e).symm, trivial, trivial⟩, [], q.kont, rfl, fun _ h => absurd h List.not_mem_nil, hk⟩⟩

/-- **The correspondence on every execution, up to the boundary** (B5.4.1; B6.3.4): from the start of an occurrence of the protocol, as long as it is before its boundary, or at it, each reservation that it holds is matched with its O1; otherwise the history has gone through its boundary, or a transfer has abandoned it. -/
theorem matched_run (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hG : G.Formed) (hst : G.Steady) (hn : G.Names (upTo N M)) {σ₀ : Config (Ctl Θ Empty)} {v₀ : Env} (h₀ : EarlyInv G c i K f B N M [] G.stages [] v₀ σ₀)
    {σ : Config (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) :
    (∃ done l au v, EarlyInv G c i K f B N M done l au v σ ∧ reservedOf G.names (framesOf K).length c h = au.map (·.2) ∧ ∀ q, σ.Q c = some q → ∀ e ∈ au, ∃ o b p, Matched G c i K h done v q e.1 e.2 o b p) ∨
      ∃ h₁ x h₂, h = h₁ ++ x :: h₂ ∧ x.2.ctx = c ∧ Run (Step P (Ext.empty Θ) m) (.running σ₀) h₁ (.running x.1) ∧ Run (Step P (Ext.empty Θ) m) (.running x.1) (x :: h₂) (.running σ) ∧
        ((∃ au v q, EarlyInv G c i K f B N M G.stages [] au v x.1 ∧ reservedOf G.names (framesOf K).length c h₁ = au.map (·.2) ∧ x.1.Q c = some q ∧ q.cur = .run G.rest ∧ q.kont.map Kont.bare = (Kont.scope (G.act i) :: K).map Kont.bare ∧ ∀ e ∈ au, ∃ o b p, Matched G c i K h₁ G.stages v q e.1 e.2 o b p) ∨ x.2.req? = none ∧ ∃ w l y au v σ', .eval w :: l <:+ G.stages ∧ y ∈ w.eval.ways ∧ LeavingInv G c i K f B y au.reverse au v σ') := by
  have key : ∀ {s : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s h (.running σ) → ∀ {σ₁ : Config (Ctl Θ Empty)} {hp : List (Config (Ctl Θ Empty) × Act Θ Empty)} {done l : List (SiteStage Θ Empty)} {au : List (Nat × Nat)} {v : Env},
      s = .running σ₁ → Run (Step P (Ext.empty Θ) m) (.running σ₀) hp (.running σ₁) → EarlyInv G c i K f B N M done l au v σ₁ → reservedOf G.names (framesOf K).length c hp = au.map (·.2) → (∀ q, σ₁.Q c = some q → ∀ e ∈ au, ∃ o b p, Matched G c i K hp done v q e.1 e.2 o b p) →
      (∃ done l au v, EarlyInv G c i K f B N M done l au v σ ∧ reservedOf G.names (framesOf K).length c (hp ++ h) = au.map (·.2) ∧ ∀ q, σ.Q c = some q → ∀ e ∈ au, ∃ o b p, Matched G c i K (hp ++ h) done v q e.1 e.2 o b p) ∨
        ∃ h₁ x h₂, hp ++ h = h₁ ++ x :: h₂ ∧ x.2.ctx = c ∧ Run (Step P (Ext.empty Θ) m) (.running σ₀) h₁ (.running x.1) ∧ Run (Step P (Ext.empty Θ) m) (.running x.1) (x :: h₂) (.running σ) ∧
        ((∃ au v q, EarlyInv G c i K f B N M G.stages [] au v x.1 ∧ reservedOf G.names (framesOf K).length c h₁ = au.map (·.2) ∧ x.1.Q c = some q ∧ q.cur = .run G.rest ∧ q.kont.map Kont.bare = (Kont.scope (G.act i) :: K).map Kont.bare ∧ ∀ e ∈ au, ∃ o b p, Matched G c i K h₁ G.stages v q e.1 e.2 o b p) ∨ x.2.req? = none ∧ ∃ w l y au v σ', .eval w :: l <:+ G.stages ∧ y ∈ w.eval.ways ∧ LeavingInv G c i K f B y au.reverse au v σ') := by
    intro s h hr
    generalize hs' : RunState.running σ = s' at hr
    induction hr with
    | nil =>
      intro σ₁ hp done l au v e hrp hi hd hm
      cases hs'.trans e
      rw [List.append_nil]; exact .inl ⟨done, l, au, v, hi, hd, hm⟩
    | @cons σ₁ a s₁ s₂ h hst' hr ih =>
      intro σ₁' hp done l au v e hrp hi hd hm
      cases e
      cases s₁ with
      | stopped σ₂ => cases hr; cases hs'
      | running σ₂ =>
        rcases early_step_links hP hdd hG hn hi hst' with ⟨done', l', au', v', hi', hd', hli⟩ | ⟨hc, rfl, q, hq, hcur, hk⟩ | ⟨hc, hnr, w, l', y, rfl, hy, hi'⟩
        · obtain ⟨q₀, hq₀, -⟩ := hi.pos
          have := ih hs' rfl (hrp.append (.cons hst' (.nil _))) hi' (hp := hp ++ [(σ₁, a)]) (by rw [reservedOf_snoc, hd]; exact hd'.symm) fun q' hq' => matched_step hG hst hi hst' hli hq₀ hq' (hm q₀ hq₀)
          rwa [List.append_assoc] at this
        · have hdn : done = G.stages := by have := hi.stages; rw [List.append_nil] at this; exact this.symm
          subst hdn; subst hs'
          exact .inr ⟨hp, (σ₁, a), h, rfl, hc, hrp, .cons hst' hr, .inl ⟨au, v, q, hi, hd, hq, hcur, hk, hm q hq⟩⟩
        · subst hs'
          exact .inr ⟨hp, (σ₁, a), h, rfl, hc, hrp, .cons hst' hr, .inr ⟨hnr, w, l', y, au, v, _, ⟨done, hi.stages.symm⟩, hy, hi'⟩⟩
  have := key hr (hp := []) rfl (.nil _) h₀ rfl fun _ _ _ h => nomatch h
  simpa using this

end

end Ern.ControlFlow
