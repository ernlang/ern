import Ern.ControlFlow.Correspondence

/-!
# What an abandoned construction leaves (B5.4.2; B5.5.3–4; B6.4)

A transfer that abandons a protocol before its engagement ends the reservations that are still due, and does nothing else: the places, their contents, their owners, the dependences and every other authority are those of the state where the transfer was selected. The effects of the
expressions already evaluated, those of a nested production included, are therefore still there when the transfer goes on; the direct moves have not been made.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- `st'` is `st`, but for the authorities of `l`, which can have ended. -/
structure SameBut (l : List Nat) (st st' : Shared) : Prop where
  places : st'.S.P = st.S.P ∧ st'.S.dead = st.S.dead ∧ st'.S.stk = st.S.stk
  contents : st'.S.I = st.S.I ∧ st'.V = st.V
  anchors : st'.S.D = st.S.D
  others : ∀ j, j ∉ l → st'.S.A[j]? = st.S.A[j]?
  ended : ∀ j ∈ l, ∀ y, st.S.A[j]? = some y → st'.S.A[j]? = some y ∨ st'.S.A[j]? = some { y with active := false }

section
variable {st st' st'' : Shared} {l : List Nat} {c f : Nat}

theorem SameBut.refl : SameBut l st st := ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, fun _ _ => rfl, fun _ _ _ h => .inl h⟩

theorem SameBut.trans (h : SameBut l st st') (h' : SameBut l st' st'') : SameBut l st st'' where
  places := ⟨h'.places.1.trans h.places.1, h'.places.2.1.trans h.places.2.1, h'.places.2.2.trans h.places.2.2⟩
  contents := ⟨h'.contents.1.trans h.contents.1, h'.contents.2.trans h.contents.2⟩
  anchors := h'.anchors.trans h.anchors
  others j hj := (h'.others j hj).trans (h.others j hj)
  ended j hj y hy := by
    rcases h.ended j hj y hy with h₁ | h₁ <;> rcases h'.ended j hj _ h₁ with h₂ | h₂
    · exact .inl h₂
    · exact .inr h₂
    · exact .inr h₂
    · exact .inr h₂

/-- **The O3 of a due reservation ends this authority, and nothing else** (S1 §62; B5.5.2): it is held by a frame, so that no dependence goes with it. -/
theorem due_ended {e p : Nat} {o : Obs} {w : Edge × Option LVal} (hr : Outstanding st.S f e p) (hs : Succ c (.release e : Demand Θ) st o w st') : SameBut [e] st st' := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (releaseEff (st.S.view c) e) := hS
  obtain ⟨_, ⟨y, hy, -, -, yh, -⟩, -⟩ := hr.held
  rw [releaseEff_eq (s := st.S.view c) hy] at hS
  refine ⟨⟨by rw [hS]; rfl, by rw [hS]; rfl, by rw [hS]; rfl⟩, ⟨by rw [hS]; rfl, hs.2.2.2.1⟩, ?_, fun j hj => ?_, fun j hj z hz => ?_⟩
  · rw [hS]; funext q
    show (if y.holder = .place q then _ else st.S.D q) = _
    rw [yh]; exact ite_eq_right nofun
  · rw [hS]; exact List.getElem?_set_ne fun h => hj (List.mem_singleton.2 h.symm)
  · obtain rfl := List.mem_singleton.1 hj
    cases Option.some.inj (hy.symm.trans hz)
    rw [hS]; exact .inr (List.getElem?_set_self (lt_of_getElem? hy))

end

section
variable {P : Program Θ Empty} {m : Mach} {G : Guarded Θ Empty} {c i f : Nat} {K : List (Kont Θ Empty)} {B : List Nat} {y : Way} {au : List (Nat × Nat)} {v : Env}

/-- **The withdrawal keeps what the preparation has done** (B5.4.2; B5.5.3; B6.4), in a program whose other contexts have no control: from the selection of the transfer, as long as the region is being left, and when it is left, the state is that of the selection, but for the reservations of the protocol. The places where nested productions
have left their values, the values, their holders and their duties are unchanged. -/
theorem withdrawal_keeps (hP : P.Local) (hdd : DDSound Θ.ks.toK) {σ σ' : Config (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ) h (.running σ')) {rest : List (Nat × Nat)}
    (hi : LeavingInv G c i K f B y rest au v σ) (hsub : ∀ e ∈ rest, e ∈ au) (hal : ∀ d, d ≠ c → σ.Q d = none) :
    (SameBut (au.map (·.2)) σ.st σ'.st ∧ ∃ rest', LeavingInv G c i K f B y rest' au v σ') ∨
      ∃ h₁ h₂ σ₁ q, h = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ (.running σ') ∧ SameBut (au.map (·.2)) σ.st σ₁.st ∧ σ₁.Q c = some q ∧ q.phase.User ∧ q.cur = .leave y ∧ q.kont.map Kont.bare = K.map Kont.bare := by
  generalize hs : RunState.running σ = s at hr
  generalize hs' : RunState.running σ' = s' at hr
  induction hr generalizing σ rest with
  | nil => cases hs.trans hs'.symm; exact .inl ⟨.refl, _, hi⟩
  | @cons σ₀ a s₁ s₂ h hst hr ih =>
    cases hs; cases hs'
    cases s₁ with
    | stopped => cases hr
    | running σ₁ =>
      have hal' : ∀ d, d ≠ c → σ₁.Q d = none := fun d hd => by
        have hac : a.ctx = c := Classical.byContradiction fun hac => by
          have := hal _ hac
          cases hst with
          | tau h | op h | failed h | complete h => exact absurd (this.symm.trans h) nofun
        have hn : ¬ a.Launches := fun hl => by
          obtain ⟨q, hq, -, -, -, hpos⟩ := hi.pos
          obtain ⟨-, cl, x, hcur⟩ := launches_at hst hl (hac ▸ hq)
          rcases hpos with ⟨hc, -⟩ | ⟨hc, -⟩ <;> (rw [hcur] at hc; cases hc)
        exact (others_same hst hn d (fun e => hd (e.trans hac))).trans (hal d hd)
      have same : a.req? = none → σ₁.st = σ₀.st := fun hn => by cases hst <;> first | rfl | cases hn
      -- the rest of the run
      have next : ∀ {rest' : List (Nat × Nat)}, SameBut (au.map (·.2)) σ₀.st σ₁.st → LeavingInv G c i K f B y rest' au v σ₁ → (∀ e ∈ rest', e ∈ au) →
          (SameBut (au.map (·.2)) σ₀.st σ'.st ∧ ∃ rest', LeavingInv G c i K f B y rest' au v σ') ∨
            ∃ h₁ h₂ σ₂ q, (σ₀, a) :: h = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) (.running σ₀) h₁ (.running σ₂) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₂) h₂ (.running σ') ∧ SameBut (au.map (·.2)) σ₀.st σ₂.st ∧ σ₂.Q c = some q ∧ q.phase.User ∧ q.cur = .leave y ∧
              q.kont.map Kont.bare = K.map Kont.bare := fun hk hi' hsub' => by
        rcases ih hi' hsub' hal' rfl rfl with ⟨g₁, g₂⟩ | ⟨h₁, h₂, σ₂, q, rfl, g₁, g₂, g₃, g₄⟩
        · exact .inl ⟨hk.trans g₁, g₂⟩
        · exact .inr ⟨(σ₀, a) :: h₁, h₂, σ₂, q, rfl, .cons hst g₁, g₂, hk.trans g₃, g₄⟩
      rcases leaving_step hP hdd hi hst with ⟨hi', hn⟩ | ⟨e, rest', o, ls, n, rfl, rfl, hi'⟩ | ⟨-, -, -, hst', q, hq, hu, hcur, hk⟩
      · have hn : a.req? = none := hn.resolve_left fun hac => by
          have := hal _ hac
          cases hst with
          | tau h | op h | failed h | complete h => exact absurd (this.symm.trans h) nofun
        exact next (same hn ▸ .refl) hi' hsub
      · obtain ⟨-, p, -, hO⟩ := hi.taken e (.head _)
        obtain ⟨q, hq, hu, -⟩ := hi.pos
        have hs : ∃ w, Succ c (.release e.2 : Demand Θ) σ₀.st o w σ₁.st := by
          cases hst with
          | op _ _ _ hout => obtain ⟨res, hs, -⟩ := hout; exact ⟨_, hs⟩
        obtain ⟨w, hs⟩ := hs
        have hk := due_ended hO hs
        have he : e ∈ au := hsub e (.head _)
        refine next ⟨hk.places, hk.contents, hk.anchors, fun j hj => hk.others j fun h => hj (by rw [List.mem_singleton.1 h]; exact List.mem_map_of_mem he), fun j _ z hz => ?_⟩ hi' fun e' he' => hsub e' (.tail _ he')
        by_cases hj : j = e.2
        · exact hk.ended j (List.mem_singleton.2 hj) z hz
        · exact .inl ((hk.others j fun h => hj (List.mem_singleton.1 h)).trans hz)
      · exact .inr ⟨[(σ₀, a)], h, σ₁, q, rfl, .cons hst (.nil _), hr, hst' ▸ .refl, hq, hu, hcur, hk⟩

end

/-! ## Literals without a `&mut` field

The lemmas of the engagement for the literals whose references are `&x` only: the statements that do not mention the other form. -/

section
variable {L : Literal Θ Empty} {T : ResultSlot Θ} {s : UnitShape} {st st' : Shared} {c f N : Nat} {V₀ : Content} {env : Env} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

theorem Literal.moves_plain (hL : ∀ x ∈ L.fields, ∀ o h t, x.takes ≠ .lend o h t) {v : Moving} : v ∈ L.moves ↔ v.lends = false ∧ ∃ x ∈ L.fields, x.takes = .move v.src v.held v.taken := by
  rw [Literal.mem_moves]
  obtain ⟨o, h, t, b⟩ := v
  cases b with
  | false => exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | true => exact ⟨fun ⟨x, hx, ht⟩ => absurd ht (hL x hx o h t), nofun⟩

theorem built_step_plain (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hd : d.Engagement) (hr : Receives T s f st.S) (hf : f ∈ st'.S.frames) {x : Field Θ Empty} (hx : ∀ o h t, x.takes ≠ .lend o h t) (h : x.Built T s V₀ st env)
    (hn : ∀ o y a, x.takes = .share o y → x.takes.right env = some a → ¬ d.Engages a) (hq : ∀ l ∈ region st.S (T.place + x.part), ¬ ActsOn st.S d l) : x.Built T s V₀ st' env :=
  built_step hk hk' hs hd hr hf h (fun a hp ha => by
    cases ht : x.takes with
    | share o y => exact hn o y a ht ha
    | lend o y t => exact absurd ht (hx o y t)
    | move | copy | nested => rw [ht] at hp; cases hp) hq

theorem waiting_step_plain (hL : L.Formed) (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hf : f ∈ st'.S.frames) (h : Waiting L T f V₀ N st env)
    (hd : (∃ b, d = .release b) ∨ ∃ b p m, d = .derive b p m) (hr : ¬ d.Derives T.auth) (hn : ∀ x ∈ L.fields, (∀ o h t, x.takes ≠ .move o h t) → ∀ a, x.takes.gives env = some a → ¬ d.Engages a) : Waiting L T f V₀ N st' env :=
  waiting_step hL hk hk' hs hf h hd hr fun x hx hv => hn x hx fun _ _ _ e => hv _ (e.trans Moving.of_move)

end

end Ern.ControlFlow
