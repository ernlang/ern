import Ern.ControlFlow.Rendered

/-!
# The reason of a return and the alternative that is delivered (B5.1.1–3, B4.6.1)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B5.1.2–3. For every activation of a function with a channel, on every prefix of every execution of a grounded program, on both machines, without verdict nor progress:

* `renders_start`, `renders_run`: the O6 of its call starts an activation that `Renders` describes, up to its final O4;
* `return_selected`: where a return is selected, its result is entirely prepared, its reason is `Error` exactly for the alternative `failure` that the discriminant of `P` carries, and this alternative is known by the
  construction, or by the only O9 of this discriminant in the activation;
* `renders_run`: once selected, the return does not change up to the delivery, whatever the closings, the actions, the nested calls and the other contexts do;
* `delivered_reason`: the final O4 puts in the destination of the caller the alternative that has selected the reason.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The place of the result among those of the frame -/

section
variable {X : Type}

private theorem sums_le : ∀ {l : List UnitShape} {k k' : Nat} {s : UnitShape}, l[k]? = some s → k < k' → ((l.take k).map List.length).sum + s.length ≤ ((l.take k').map List.length).sum
  | [], _, _, _, h, _ => by cases h
  | t :: l, 0, k' + 1, s, h, _ => by cases h; simp
  | t :: l, k + 1, k' + 1, s, h, hk => by
    have := sums_le (l := l) (k := k) (k' := k') h (Nat.lt_of_succ_lt_succ hk)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
  | _, _, 0, _, _, hk => absurd hk (Nat.not_lt_zero _)

/-- The places of the schema follow each other, in their order (B4.5.1). -/
theorem Func.place_next {g : Func Θ X} {k k' : Nat} {s : UnitShape} (h : g.parts[k]? = some s) (hk : k < k') : g.place k + s.length ≤ g.place k' := sums_le h hk

/-- The place of the result is the one of this rank (B4.5.1). -/
theorem Func.stage_part {g : Func Θ X} {s : UnitShape} (h : g.sig.result = some s) : g.parts[g.stage]? = some s := by
  unfold Func.parts Func.stage
  rw [show 1 + g.schema.slots + g.homes.length = (g.schema.slots + g.homes.length) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp), List.length_replicate, show g.schema.slots + g.homes.length - g.schema.slots = g.homes.length by omega,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, h]
  rfl

/-- Another place of the frame has no element of the place of the result. -/
theorem Func.place_aside {g : Func Θ X} (hg : g.Formed) {s : UnitShape} (h : g.sig.result = some s) {k : Nat} (hk : k < g.parts.length) (hne : k ≠ g.stage) :
    ¬ (g.place g.stage ≤ g.place k ∧ g.place k < g.place g.stage + s.length) := by
  rcases Nat.lt_or_ge k g.stage with hlt | hge
  · have h₁ := Func.place_next (List.getElem?_eq_getElem hk) hlt
    have h₂ := List.length_pos_iff.2 (hg.2.2.2.1 _ (List.getElem_mem hk)).1
    omega
  · have := Func.place_next (Func.stage_part h) (show g.stage < k by omega)
    omega

/-- The place of the result, in the frame that starts at `a` and `p` (B4.5.1). -/
def Func.slotAt (g : Func Θ X) (a p : Nat) : ResultSlot Θ := g.slot.rebase a p

end

/-! ## The start of the activation (B4.5.1) -/

section
variable {P : Program Θ Empty} {m : Mach} {h : Channel} {s : UnitShape}

/-- The status that an entry declares names identities that exist when the user code starts (B1.6; B5.9.1): a condition of formation, on the declarations alone. -/
def Program.StatusIn (P : Program Θ Empty) : Prop := ∀ t, P.status = some t → P.scope.place t.p ∧ P.scope.place t.d

/-- The prologue of an activation is a sequence of installations that designate nothing of the place of the result (B4.5.1–3), and names shown identities only. -/
private theorem prologue_aside {g : Func Θ Empty} (hr : g.sig.result = some s) {a p : Nat} {R : IdSet} {O : Own} (hO : ∀ x : Option Nat, x = none → ∀ y ∈ O.names, x ≠ some y)
    (hR : ∀ k < g.parts.length, k ≠ g.stage → (g.designate a p k).Inside R) (hstage : ∀ k < s.length, ¬ R.place (p + g.place g.stage + k)) {t : Entering} (ht : t.Inside R) :
    (g.prologue a p t : Plan Θ Empty).Installs (g.slotAt a p) s ∧ (g.prologue a p t : Plan Θ Empty).Inside R O := by
  have hlen := g.parts_length
  have hres : g.sig.result.toList.length = 1 := by rw [hr]; rfl
  have nil : ∀ y ∈ O.names, (none : Option Nat) ≠ some y := hO none rfl
  -- a shown value is no element of the place of the result
  have out : ∀ {v : LVal}, v.Inside R → ∀ k < s.length, (Opd.lit v) ≠ (g.slotAt a p).out k := fun hv k hk e => by
    unfold ResultSlot.out at e; cases e; exact hstage k hk hv.2
  have data : ∀ (vs : List Nat) (k : Nat), (Opd.lit (.data vs)) ≠ (g.slotAt a p).out k := fun vs k e => by unfold ResultSlot.out at e; cases e
  have write : ∀ {v : LVal} {vs : List Nat}, v.Inside R → (Plan.op (.write (.lit v) (.lit (.data vs))) none .skip .skip : Plan Θ Empty).Installs (g.slotAt a p) s ∧
      (Plan.op (.write (.lit v) (.lit (.data vs))) none .skip .skip : Plan Θ Empty).Inside R O := fun {v vs} hv => by
    refine ⟨⟨fun o ho k hk => ?_, nofun, trivial, trivial⟩, .inl ⟨fun o ho => ?_, nofun, trivial⟩, nil, trivial, trivial⟩ <;>
      (simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl)
    · exact out hv k hk
    · exact data vs k
    · exact hv
    · trivial
  have h0 := write (vs := [g.schema.cell]) (hR 0 (by omega) (by unfold Func.stage; omega))
  refine ⟨⟨h0.1, ?_⟩, h0.2, ?_⟩
  all_goals
    have := ht.args
    generalize t.args = l at this
    induction l with
    | nil => trivial
    | cons v l ih =>
      refine ⟨?_, ih fun w hw => this w (.tail _ hw)⟩
      have hv := this v (.head _)
      have hd : ∀ {m}, (g.sig.params[v.1]?).map Param.mode = some m → m.byValue → (g.designate a p (g.home v.1)).Inside R := by
        intro m hm hb
        obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hm
        have := Func.home_lt (g := g) hq hb
        exact hR _ (by omega) (by unfold Func.stage; omega)
      unfold Func.installs
      split
      · rename_i hm
        first
          | (refine ⟨fun o ho k hk => ?_, nofun, trivial, trivial⟩
             simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho
             rcases ho with rfl | rfl
             · exact out hv k hk
             · exact out (hd hm rfl) k hk)
          | (refine ⟨.inl ⟨fun o ho => ?_, nofun, trivial⟩, nil, trivial, trivial⟩
             simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho
             rcases ho with rfl | rfl
             · exact hv
             · exact hd hm rfl)
      · rename_i hm
        first
          | (refine ⟨fun o ho k hk => ?_, nofun, trivial, trivial⟩
             simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho
             rcases ho with rfl | rfl
             · exact out (hd hm rfl) k hk
             · exact out hv k hk)
          | (refine ⟨.inl ⟨fun o ho => ?_, nofun, trivial⟩, nil, trivial, trivial⟩
             simp only [Head.opds, List.mem_cons, List.not_mem_nil, or_false] at ho
             rcases ho with rfl | rfl
             · exact hd hm rfl
             · exact hv)
      · trivial

/-- The bindings of a callee are shown, but that of the place of its result (B4.5.1). -/
private theorem env_aside {g : Func Θ Empty} (hr : g.sig.result = some s) {a p : Nat} {R : IdSet} (hR : ∀ k < g.parts.length, k ≠ g.stage → (g.designate a p k).Inside R) {t : Entering}
    (ht : t.Inside R) : EnvIn R ((g.slotAt a p).own s (g.env a p t)) (g.env a p t) := by
  refine ⟨fun x hx v hv => ?_, fun _ _ => rfl⟩
  have hx : x ≠ g.schema.result := fun e => hx (e ▸ .head _)
  have hlen := g.parts_length
  have hres : g.sig.result.toList.length = 1 := by rw [hr]; rfl
  have key : ∀ (l : List (Nat × LVal)) (env : Env), install env l x = some v → (∃ n ∈ l, n = (x, v)) ∨ env x = some v := by
    intro l
    induction l with
    | nil => exact fun env h => .inr h
    | cons n l ih =>
      intro env h
      rcases ih (bind env (some n.1) (some n.2)) h with ⟨n', hn', e⟩ | h
      · exact .inl ⟨n', .tail _ hn', e⟩
      · by_cases hn : x = n.1
        · subst hn
          rw [show bind env (some n.1) (some n.2) n.1 = some n.2 by simp [bind]] at h
          cases h; exact .inl ⟨n, .head _, rfl⟩
        · rw [bind_other fun e => hn (Option.some.inj e).symm] at h; exact .inr h
  rcases key _ _ hv with ⟨n, hn, rfl⟩ | h
  · simp only [Func.names, List.mem_append, List.mem_filterMap, List.mem_map] at hn
    rcases hn with ⟨m, -, hv⟩ | ⟨m, hm, e⟩ | ⟨s', -, e⟩ | ⟨m, hm, e⟩
    · obtain ⟨w', hw', e⟩ := Option.map_eq_some_iff.1 hv
      cases e
      obtain ⟨q, hq, hv⟩ := Option.bind_eq_some_iff.1 hw'
      split at hv
      · rename_i hb
        cases hv
        have := Func.home_lt (g := g) hq hb
        exact hR _ (by omega) (by unfold Func.stage; omega)
      · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hv
        exact ht.args w (List.mem_of_find?_eq_some hw)
    · cases e; exact ht.implicit _ (List.of_mem_zip hm).2
    · cases e; exact absurd rfl hx
    · cases e
      have := List.mem_zipIdx hm
      refine hR _ ?_ ?_
      · unfold Func.localAt Func.stage; omega
      · unfold Func.localAt; omega
  · cases h

/-- **The O6 of a call starts an activation whose returns are those of its body** (B4.5.1; B4.6.1): nothing is prepared yet, and no control names the place of its result, which is new. -/
theorem renders_start (hdd : DDSound Θ.ks.toK) {g : Func Θ Empty} (hg : g.Channeled h s) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {q : Ctl Θ Empty} {cl : Call} {t : Entering} {B : List Nat}
    (hl : ControlLive σ) (hk : KInvCA σ.st.S) (hn : NamesExisting σ) (hq : σ.Q a.ctx = some q) (hu : q.phase.User) (hcur : q.cur = .run (.call cl)) (hent : P.entering q.env cl = some (g, t))
    (hstk : σ.st.S.stk a.ctx = q.calls ++ B) (hst : ∀ t, P.status = some t → t.p < σ.st.S.P.length ∧ t.d < σ.st.S.P.length) (hstep : Step P (Ext.empty Θ) m σ a (.running σ')) :
    Renders (g.slotAt σ.st.S.A.length σ.st.S.P.length) h s P a.ctx ⟨σ.st.S.nF, cl.site, g.name, t.ceded g.sig, q.env, q.pay, g.delivery σ.st.S.A.length σ.st.S.P.length t, false⟩ q.kont B 0 none σ' := by
  have hent' : P.select q.env cl.fn = some g ∧ cl.bound q.env = some t ∧ t.Fits g.sig := entering_some.1 hent
  obtain ⟨hgm, -, hform, -⟩ := resolve_some (select_some.1 hent'.1).2.1
  have hk' : KInvCA σ'.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons hstep (.nil _)) hk
  have hl' := controlLive_step (Ext.empty_lawful m) hl hstep
  have ht₀ : tauStep q = none := by obtain ⟨ph, env, pay, cur, k, n⟩ := q; simp only at hcur hu; subst hcur; cases ph <;> first | exact hu.elim | rfl
  have hreq : request P q = some (.core (.enter (t.ceded g.sig) g.frame)) := by
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hcur hu hent; subst hcur
    cases ph <;> first | exact hu.elim | simp [request, hent]
  obtain ⟨d, o, ls, fr, ha, hr, hs, hq'⟩ := step_performs hstep hq hu ht₀
  rw [hreq] at hr; cases hr
  replace hq' := hq' (by rw [hcur]; nofun)
  rw [ctl_call hu hcur hent] at hq'
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : σ'.st.S = enterEffC σ.st.S a.ctx (t.ceded g.sig) (g.frame.at σ.st.S.P.length) := hS
  have hpart := Func.stage_part hg.result
  have hkl : g.stage < g.parts.length := (List.getElem?_eq_some_iff.1 hpart).1
  have he := enterEffC_effect hpre
  rw [← hS] at he
  have hA' : σ'.st.S.A.length = σ.st.S.A.length + g.parts.length := by rw [← Func.roots hform]; exact he.auths
  have hP' : σ'.st.S.P.length = σ.st.S.P.length + g.frame.length := he.places.trans (by simp [UnitShape.at])
  -- what is shown
  have hold : (shownBut σ.st.S []).Le ((g.slotAt σ.st.S.A.length σ.st.S.P.length).hide s σ'.st.S) :=
    ⟨fun b hb => ⟨by have := hb.1; omega, fun e => by have := hb.1; have e : b = σ.st.S.A.length + g.stage := e; omega⟩,
      fun p hp => ⟨by have := hp.1; omega, fun e => by have := hp.1; have e : σ.st.S.P.length + g.place g.stage ≤ p ∧ _ := e; omega⟩⟩
  have hpl : ∀ k < g.parts.length, g.place k < g.frame.length := fun k hk => Func.place_lt hform hk
  have hnew : ∀ k < g.parts.length, k ≠ g.stage → (g.designate σ.st.S.A.length σ.st.S.P.length k).Inside ((g.slotAt σ.st.S.A.length σ.st.S.P.length).hide s σ'.st.S) := fun k hk hne =>
    ⟨⟨by show σ.st.S.A.length + k < σ'.st.S.A.length; omega, fun e => by have e : σ.st.S.A.length + k = σ.st.S.A.length + g.stage := e; omega⟩,
      ⟨by show σ.st.S.P.length + g.place k < σ'.st.S.P.length; have := hpl k hk; omega, fun e => Func.place_aside hform hg.result hk hne (by
        have e₁ : σ.st.S.P.length + g.place g.stage ≤ σ.st.S.P.length + g.place k := e.1
        have e₂ : σ.st.S.P.length + g.place k < σ.st.S.P.length + g.place g.stage + s.length := e.2
        exact ⟨by omega, by omega⟩)⟩⟩
  -- the operands name what existed
  obtain ⟨M, K', hkt, hb, he', hp, hc, hkk⟩ := (hn a.ctx q hq).2 hu
  rw [over_none] at he' hc
  rw [hcur] at hc
  have htin : t.Inside ((g.slotAt σ.st.S.A.length σ.st.S.P.length).hide s σ'.st.S) := (Call.bound_in he' hc hent'.2.1).mono hold
  have hau : ∀ i, (g.aside s).auth i → ((g.slotAt σ.st.S.A.length σ.st.S.P.length).hide s σ'.st.S).auth (σ.st.S.A.length + i) := fun i hi =>
    ⟨by show σ.st.S.A.length + i < σ'.st.S.A.length; have := hi.1; omega, fun e => hi.2 (by have e : σ.st.S.A.length + i = σ.st.S.A.length + g.stage := e; omega)⟩
  have hap : ∀ j, (g.aside s).place j → ((g.slotAt σ.st.S.A.length σ.st.S.P.length).hide s σ'.st.S).place (σ.st.S.P.length + j) := fun j hj =>
    ⟨by show σ.st.S.P.length + j < σ'.st.S.P.length; have := hj.1; omega, fun e => hj.2 (by
      have e₁ : σ.st.S.P.length + g.place g.stage ≤ σ.st.S.P.length + j := e.1
      have e₂ : σ.st.S.P.length + j < σ.st.S.P.length + g.place g.stage + s.length := e.2
      exact ⟨by omega, by omega⟩)⟩
  have hbody : (g.body.rebase σ.st.S.A.length σ.st.S.P.length).Inside ((g.slotAt σ.st.S.A.length σ.st.S.P.length).hide s σ'.st.S)
      ((g.slotAt σ.st.S.A.length σ.st.S.P.length).own s (g.env σ.st.S.A.length σ.st.S.P.length t)) := by
    refine Plan.Inside.rebase (R₀ := g.aside s) (O₀ := g.slot.own s fun _ => none) (O := (g.slotAt σ.st.S.A.length σ.st.S.P.length).own s (g.env σ.st.S.A.length σ.st.S.P.length t)) hau hap ⟨rfl, fun _ h => h.elim, ?_⟩ hg.isolated
    rintro o ⟨k, hk, rfl⟩
    exact ⟨k, hk, (g.slot.out_rebase).symm⟩
  have hpro := prologue_aside (O := (g.slotAt σ.st.S.A.length σ.st.S.P.length).own s (g.env σ.st.S.A.length σ.st.S.P.length t)) hg.result (fun x hx y _ => by rw [hx]; nofun) hnew
    (fun k hk hh => hh.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩) htin
  refine ⟨hl', hk', ⟨(hform.2.2.2.1 s (List.mem_of_getElem? hpart)), ?_, ?_⟩, ?_, ⟨_, hq', hu, ?_, ⟨[], rfl⟩, ⟨g.env σ.st.S.A.length σ.st.S.P.length t, [], _, rfl, rfl, env_aside hg.result hnew htin, nofun,
    ⟨hpro.2, fun y _ => nofun, hbody⟩, trivial⟩, ?_⟩, fun d hd q₁ hq₁ => ?_, fun t' ht' => ?_⟩
  · show Lodged σ'.st.S σ.st.S.nF (σ.st.S.A.length + g.stage) (σ.st.S.P.length + g.place g.stage)
    rw [hS]; exact (frame_placed hform hk hpre hkl).1.lodged
  · show Grafted σ'.st.S.P (σ.st.S.P.length + g.place g.stage) s
    rw [hS]; exact Func.grafted hform (parents_before hk.1.1.2) hpart
  · show Childless σ'.st.S (σ.st.S.A.length + g.stage)
    rw [hS]; exact (frame_placed hform hk hpre hkl).1.childless
  · show σ'.st.S.stk a.ctx = σ.st.S.nF :: q.calls ++ B
    rw [hS, PreservationAux.enter_stk hpre.callerLive]; simp [hstk]
  · exact .entering rfl rfl hpro.1 hg.rends.rebase
  · rw [others_same hstep (fun hl => by rw [ha] at hl; exact hl) d hd] at hq₁
    exact ⟨(hn d q₁ hq₁).1, fun hu₁ => ((hn d q₁ hq₁).2 hu₁).mono hold⟩
  · have := hst t' ht'
    show t'.p < σ.st.S.P.length + g.place g.stage ∧ t'.d < σ.st.S.P.length + g.place g.stage
    omega

/-! ## Along an execution -/

section
variable {T : ResultSlot Θ} {c : Nat} {I : Invocation} {K : List (Kont Θ Empty)} {B : List Nat}

/-- The number of O9 of the discriminant of `P` that a history has done (B5.1.3). -/
def discriminations (T : ResultSlot Θ) (h : Channel) (c : Nat) (hist : List (Config (Ctl Θ Empty) × Act Θ Empty)) : Nat := hist.countP (discriminates T h c)

/-- **An activation of a function with a channel, on every prefix** (B4.6.1; B5.1.2–3), whatever the contexts that act: it is still there, with the return that it has selected, if any, or it has performed the final O4 of this
return. From the selection to the state before this O4, the leaves of `P` stay `Init`, with their ordinary contents. The O9 of the discriminant are counted on the actual history. -/
theorem renders_run (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hf : h.Formed s) (hord : Ordinary Θ (T.place + h.disc)) {s₀ st : RunState (Ctl Θ Empty)} {hist : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) s₀ hist st) : ∀ {σ : Config (Ctl Θ Empty)} {n : Nat} {δ : Option Way}, s₀ = .running σ → Renders T h s P c I K B n δ σ →
      (∀ σ', st = .running σ' ∨ st = .stopped σ' → ∃ δ', Renders T h s P c I K B (n + discriminations T h c hist) δ' σ' ∧ ∀ w, δ = some w → δ' = some w ∧ SameStage T s σ.st σ'.st) ∨
        ∃ h₁ h₂ σ₂ σ₃ a q o ls k w, hist = h₁ ++ (σ₂, a) :: h₂ ∧ Run (Step P (Ext.empty Θ) m) s₀ h₁ (.running σ₂) ∧ Step P (Ext.empty Θ) m σ₂ a (.running σ₃) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₃) h₂ st ∧
          Renders T h s P c I K B (n + discriminations T h c h₁) (some w) σ₂ ∧ (∀ w', δ = some w' → w' = w ∧ SameStage T s σ.st σ₂.st) ∧ σ₂.Q c = some q ∧ q.kont = .frame I :: K ∧ a = .op c (.core I.request) o ls k ∧
          Succ c (I.request : Demand Θ) σ₂.st o (result σ₂.st.S (I.request : Demand Θ) o) σ₃.st ∧ Chosen T h s w (n + discriminations T h c h₁) σ₂.st := by
  induction hr with
  | nil =>
    intro σ n δ e hi
    subst e
    exact .inl fun σ' h => by rcases h with h | h <;> cases h; exact ⟨δ, hi, fun _ h => ⟨h, .of_eq rfl⟩⟩
  | @cons σ₀ a s₁ s₂ hist hst hr ih =>
    intro σ n δ e hi
    cases e
    cases s₁ with
    | stopped σ₁ =>
      have hs : σ₁ = σ₀ ∧ discriminates T h c (σ₀, a) = false := by cases hst <;> exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hn⟩ := hs
      cases hr
      refine .inl fun σ' h => ?_
      rcases h with h | h <;> cases h
      refine ⟨δ, ?_, fun _ h => ⟨h, .of_eq rfl⟩⟩
      unfold discriminations; rw [List.countP_cons, hn]; exact hi
    | running σ₁ =>
      have hcount : ∀ l, n + (discriminates T h c (σ₀, a)).toNat + discriminations T h c l = n + discriminations T h c ((σ₀, a) :: l) := fun l => by
        unfold discriminations; rw [List.countP_cons]; cases discriminates T h c (σ₀, a) <;> simp <;> omega
      rcases renders_step hP hdd hf hord hi hst with ⟨δ₁, hi₁, hδ₁⟩ | ⟨q, o, ls, k, w, rfl, hq, hk, ha, hs, hch, hn⟩
      · rcases ih rfl hi₁ with g | ⟨h₁, h₂, σ₂, σ₃, a', q, o, ls, k, w, rfl, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀⟩
        · refine .inl fun σ' h => ?_
          obtain ⟨δ', g₁, g₂⟩ := g σ' h
          exact ⟨δ', by rw [← hcount]; exact g₁, fun w hw => ⟨(g₂ w (hδ₁ w hw).1).1, (hδ₁ w hw).2.trans (g₂ w (hδ₁ w hw).1).2⟩⟩
        · exact .inr ⟨(σ₀, a) :: h₁, h₂, σ₂, σ₃, a', q, o, ls, k, w, rfl, .cons hst g₁, g₂, g₃, by rw [← hcount]; exact g₄, fun w' hw' => ⟨(g₅ w' (hδ₁ w' hw').1).1, (hδ₁ w' hw').2.trans (g₅ w' (hδ₁ w' hw').1).2⟩, g₆, g₇, g₈, g₉, by rw [← hcount]; exact g₁₀⟩
      · refine .inr ⟨[], hist, σ₀, σ₁, a, q, o, ls, k, w, rfl, .nil _, hst, hr, hi, fun w' hw' => ⟨(Option.some.inj hw').symm, .of_eq rfl⟩, hq, hk, ha, hs, hch⟩

/-! ## The selection (B5.1.2–3) -/

/-- **Where a return is selected, its result is prepared and its reason is that of its alternative** (B5.1.2–3), whatever way the control has reached it, an implicit return included. The control is at a transfer to the returns of the activation
itself, neither in one of its actions nor in a call that it has opened. The index `n` counts the O9 of the discriminant of `P` since the O6 (`renders_run`). -/
theorem return_selected {n : Nat} {δ : Option Way} {σ : Config (Ctl Θ Empty)} (hi : Renders T h s P c I K B n δ σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q) {w : Way} {o : Option Opd}
    (hcur : q.cur = .run (.exit w o)) (hw : w.target = T.ret) {N : List (Kont Θ Empty)} (hN : q.kont = N ++ .frame I :: K) (hlev : ∀ κ ∈ N, ¬ κ.Apart) : o = none ∧ Chosen T h s w n σ.st := by
  obtain ⟨q₀, hq₀, -, -, -, -, hstand⟩ := hi.pos
  cases Option.some.inj (hq.symm.trans hq₀)
  -- no marker above the delimiter
  have level : ∀ {N₁ M : List (Kont Θ Empty)} {κ : Kont Θ Empty}, κ.Apart → q.kont.map Kont.bare = N₁ ++ κ :: (M ++ (Kont.frame I :: K).map Kont.bare) → False := fun {N₁ M κ} hκ hk => by
    rw [hN, List.map_append, show N₁ ++ κ :: (M ++ (Kont.frame I :: K).map Kont.bare) = (N₁ ++ κ :: M) ++ (Kont.frame I :: K).map Kont.bare by simp] at hk
    have h₁ := List.append_cancel_right hk
    have : κ ∈ N.map Kont.bare := by rw [h₁]; simp
    obtain ⟨κ₀, h₂, h₃⟩ := List.mem_map.1 this
    exact hlev κ₀ h₂ (apart_bare.1 (h₃ ▸ hκ))
  cases hstand with
  | entering hc | fronts hc =>
    first
      | (rw [hcur] at hc; cases hc; done)
      | (obtain ⟨r, i, J, -, hc, -⟩ := hc; rw [hcur] at hc; cases hc)
  | installing hs =>
    obtain ⟨_, _, -, -, -, p, hc, hp⟩ := hs
    rw [hcur] at hc; cases hc; exact hp.elim
  | runs hs =>
    cases hs with
    | body hc | opening hc | start hc => rw [hcur] at hc; cases hc
    | inside _ _ _ hc => rw [hcur] at hc; exact absurd hw hc.view.1
    | @away N₁ M Kt κ A hk ht _ hκ =>
      obtain ⟨J, rfl, -⟩ := ht.clear
      exact (level (N₁ := N₁) (κ := κ) (M := M ++ J ++ [.block T.ret none]) (by cases κ <;> first | trivial | exact hκ.elim) (by rw [hk]; simp)).elim
  | @establishing _ r i _ J l hr hJ hp hk =>
    cases hp with
    | start hc =>
      rw [hcur] at hc
      cases l with
      | cons => cases hc
      | nil =>
        have hc : Cur.run (.exit w o) = .run (r.final T) := hc
        rcases known_chosen hr hk with ⟨x, e, hsel, hch⟩ | ⟨t₁, t₂, e₁, e₂, hsel, -⟩
        · unfold Returning.final at hc; rw [hsel] at hc; cases hc; exact ⟨rfl, hch⟩
        · unfold Returning.final at hc; rw [hsel] at hc; cases hc
    | asking hc | passed hc => rw [hcur] at hc; cases hc
  | selected hc _ _ hch => rw [hcur] at hc; cases hc; exact ⟨rfl, hch⟩
  | @leaves _ w' _ hs =>
    cases hs with
    | path _ _ hc => rcases hc with hc | ⟨_, _, hc⟩ <;> rw [hcur] at hc <;> cases hc
    | @away N₁ J v A a t hk => exact (level (N₁ := N₁) (κ := .closing (some w') v A a t) (M := J ++ [.block T.ret none]) trivial (by rw [hk]; simp)).elim
  | landed hc => rw [hcur] at hc; cases hc

/-- No part of the body gives a transfer to the returns: only its constructs do (B5.1.2). -/
private theorem refuses {X : Type} {A : Option Way → Prop} {w : Way} (hw : w.target = T.ret) (hA : ¬ A (some w)) : ∀ {M : List (Kont Θ X)}, (∀ κ ∈ M, Clears T κ) → ¬ accepts T h s A M (some w)
  | [], _ => hA
  | κ :: M, hM => by
    have ih := refuses (M := M) hw hA fun κ hκ => hM κ (.tail _ hκ)
    cases κ with
    | block ℓ x =>
      have : w.target ≠ ℓ := hM _ (.head _) w hw
      intro H
      have H : landing ℓ (accepts T h s A M) (some w) := H
      unfold landing at H; simp only [this, ite_false] at H; exact ih H
    | closing | frame => exact id
    | _ => exact ih

private theorem Tail.refuses {X : Type} {Kb Kt : List (Kont Θ X)} {A : Option Way → Prop} (ht : Tail T h s Kb Kt A) {w : Way} (hw : w.target = T.ret) : ¬ A (some w) := by
  induction ht with
  | base => exact id
  | stage _ _ _ hM _ ih => exact Ern.ControlFlow.refuses hw ih hM

/-- Where the control leaves by a transfer to the returns, or closes an activation by it, at the level of the activation, this return is the selected one and its result is prepared (B5.1.2–3). -/
theorem departed_prepared {n : Nat} {δ : Option Way} {σ : Config (Ctl Θ Empty)} (hi : Renders T h s P c I K B n δ σ) {y : Way} (hy : y.target = T.ret) {q : Ctl Θ Empty} (hq : σ.Q c = some q)
    (hcur : q.cur = .leave y ∨ ∃ A t, q.cur = .close (some y) A t) {N : List (Kont Θ Empty)} (hN : q.kont = N ++ .frame I :: K) (hlev : ∀ κ ∈ N, ¬ κ.Apart) : δ = some y ∧ Chosen T h s y n σ.st := by
  obtain ⟨q₀, hq₀, -, -, -, -, hstand⟩ := hi.pos
  cases Option.some.inj (hq.symm.trans hq₀)
  have norun : ∀ {p : Plan Θ Empty}, q.cur ≠ .run p := fun h => by rcases hcur with h' | ⟨_, _, h'⟩ <;> rw [h] at h' <;> cases h'
  have level : ∀ {N₁ M : List (Kont Θ Empty)} {κ : Kont Θ Empty}, κ.Apart → q.kont.map Kont.bare = N₁ ++ κ :: (M ++ (Kont.frame I :: K).map Kont.bare) → False := fun {N₁ M κ} hκ hk => by
    rw [hN, List.map_append, show N₁ ++ κ :: (M ++ (Kont.frame I :: K).map Kont.bare) = (N₁ ++ κ :: M) ++ (Kont.frame I :: K).map Kont.bare by simp] at hk
    have h₁ := List.append_cancel_right hk
    have : κ ∈ N.map Kont.bare := by rw [h₁]; simp
    obtain ⟨κ₀, h₂, h₃⟩ := List.mem_map.1 this
    exact hlev κ₀ h₂ (apart_bare.1 (h₃ ▸ hκ))
  cases hstand with
  | entering hc | selected hc | landed hc => exact absurd hc norun
  | installing hs => obtain ⟨_, _, -, -, -, p, hc, -⟩ := hs; exact absurd hc norun
  | fronts hs => obtain ⟨_, _, _, -, hc, -⟩ := hs; exact absurd hc norun
  | establishing _ _ hp => cases hp with
    | start hc | asking hc | passed hc => exact absurd hc norun
  | runs hs =>
    cases hs with
    | body hc | start hc => exact absurd hc norun
    | opening hc => rcases hcur with h' | ⟨_, _, h'⟩ <;> rw [hc] at h' <;> cases h'
    | inside _ ht hM hc =>
      refine absurd ?_ (refuses (T := T) (h := h) (s := s) hy (ht.refuses hy) hM)
      rcases hcur with h' | ⟨_, _, h'⟩ <;> rw [h'] at hc <;> exact hc
    | @away N₁ M Kt κ A hk ht _ hκ =>
      obtain ⟨J, rfl, -⟩ := ht.clear
      exact (level (N₁ := N₁) (κ := κ) (M := M ++ J ++ [.block T.ret none]) (by cases κ <;> first | trivial | exact hκ.elim) (by rw [hk]; simp)).elim
  | @leaves _ w' _ hs hch =>
    cases hs with
    | path _ _ hc =>
      have : w' = y := by
        rcases hc with hc | ⟨_, _, hc⟩ <;> rcases hcur with h' | ⟨_, _, h'⟩ <;> rw [hc] at h' <;> cases h' <;> rfl
      subst this; exact ⟨rfl, hch⟩
    | @away N₁ J v A a t hk => exact (level (N₁ := N₁) (κ := .closing (some w') v A a t) (M := J ++ [.block T.ret none]) trivial (by rw [hk]; simp)).elim

/-- **The result is entirely prepared before a protocol is withdrawn for its propagation** (B5.3.2; B5.5.3): when a transfer to the returns abandons a protocol of the activation, at any depth of nested protocols, this return is selected, with its
reason, and `P` is prepared. The withdrawal of a reservation comes after. -/
theorem withdrawn_prepared {n : Nat} {δ : Option Way} {σ : Config (Ctl Θ Empty)} (hi : Renders T h s P c I K B n δ σ) {G : Guarded Θ Empty} {i f : Nat} {K' : List (Kont Θ Empty)} {B' : List Nat} {y : Way}
    {rest au : List (Nat × Nat)} {v : Env} (hl : LeavingInv G c i K' f B' y rest au v σ) (hy : y.target = T.ret) {q : Ctl Θ Empty} (hq : σ.Q c = some q) {N : List (Kont Θ Empty)}
    (hN : q.kont = N ++ .frame I :: K) (hlev : ∀ κ ∈ N, ¬ κ.Apart) : δ = some y ∧ Chosen T h s y n σ.st := by
  obtain ⟨q₁, hq₁, -, -, -, hpos⟩ := hl.pos
  cases Option.some.inj (hq.symm.trans hq₁)
  exact departed_prepared hi hy hq (hpos.imp (·.1) fun h => ⟨_, _, h.1⟩) hN hlev

/-- **The reason is `Error` exactly for the alternative `failure`** (B5.1.2): of a content that carries one of the two codes. `Ok(Err(e))` carries the alternative `success`, and a content that is none of the codes has no alternative. -/
theorem Chosen.error_iff {w : Way} {n : Nat} {st : Shared} (hf : h.Formed s) (hc : Chosen T h s w n st) {v : Nat} (hv : st.V (T.place + h.disc) = some v) {x : Alternative} (hx : h.Carries v x) :
    w.reason = .error ↔ x = .failure := by
  have hr : w.reason = x.reason := by
    rcases hc.known with ⟨-, y, hy, hr⟩ | ⟨-, v', hv', hr⟩
    · rw [hy] at hv; cases hv
      rw [hr, Channel.Carries.unique hf (x := y) (y := x) rfl hx]
    · rw [hv'] at hv; cases hv; exact hr x hx
  rw [hr]; cases x <;> simp [Alternative.reason]

end

/-! ## The delivery (B4.6.1; B5.3.3) -/

section
variable {T : ResultSlot Θ}

/-- **The alternative that is delivered is the one that has selected the reason** (B5.1.3; B5.3.3; S1 §63.2): the final O4 puts the content of the discriminant of `P` on the leaf of the destination that is the discriminant of a value of the
same shape there, and every leaf of the destination that corresponds to one of `P` is `Init`. -/
theorem delivered_reason {c f r D : Nat} {st st' : Shared} {o : Obs} {ow : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c (.transfer T.auth T.place r D : Demand Θ) st o ow st') (hst : Staged T s f st.S)
    (hf : h.Formed s) {l : Nat} (hl : s.locate st.S.P D h.disc = some l) : st'.V l = st.V (T.place + h.disc) ∧ st'.S.I l = .init := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hdl := disc_lt hf
  have hcr : corr st.S.P T.place D (T.place + h.disc) = some l := (corr_locate hst.shape hst.grafted (parents_before hk.1.1.2) D hdl).trans hl
  have hm := hst.mem hk.1.1.2 hdl hf.2.1
  refine ⟨(succ_transfer hk hs).1.1 _ hm l hcr, ?_⟩
  rw [hS]; exact ite_eq_left (corr_region hk hpre.dstUsable.lt hpre.sameShape hm hcr)

end

/-! ## From the start of a program (B1.6) -/

/-- Before the entry, only the boot control exists; after it, the identities of the declarations exist (B1.6). -/
theorem scope_boot {hist : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) hist (.running σ)) :
    ((S3.init P.statics).A.length + P.prep.length + (rootIdx P.locals.toShape).length ≤ σ.st.S.A.length ∧ (S3.init P.statics).P.length + P.locals.length ≤ σ.st.S.P.length) ∨
      (∀ d, d ≠ 0 → σ.Q d = none) ∧ ∃ q n, σ.Q 0 = some q ∧ q.phase = .prep n := by
  let Done : SC → Prop := fun S => (S3.init P.statics).A.length + P.prep.length + (rootIdx P.locals.toShape).length ≤ S.A.length ∧ (S3.init P.statics).P.length + P.locals.length ≤ S.P.length
  let J : Config (Ctl Θ Empty) → Prop := fun σ => Done σ.st.S ∨ (∀ d, d ≠ 0 → σ.Q d = none) ∧ ∃ q n, σ.Q 0 = some q ∧ q.phase = .prep n ∧ n ≤ P.prep.length ∧
    (S3.init P.statics).A.length + n ≤ σ.st.S.A.length ∧ (S3.init P.statics).P.length ≤ σ.st.S.P.length
  suffices J σ from this.imp_right fun ⟨h, q, n, hq, hp, _⟩ => ⟨h, q, n, hq, hp⟩
  have h0 : J P.init := .inr ⟨fun d hd => by simp [Program.init, hd], bootCtl, 0, by simp [Program.init], rfl, Nat.zero_le _, Nat.le_refl _, Nat.le_refl _⟩
  refine (hr.invariant (Inv := J) (fun σ a σ' hσ h => ?_) (fun σ₁ h => by rcases h with h | h <;> cases h; exact h0)).2 σ (.inl rfl)
  rcases h with h | h
  · have hc : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
    rcases hσ with hd | ⟨hd, q, n, hq, hph, hn, hA, hpl⟩
    · exact .inl ⟨Nat.le_trans hd.1 hc.auths, Nat.le_trans hd.2 hc.places⟩
    · have hgA := Nat.le_trans hA hc.auths
      have hgP := Nat.le_trans hpl hc.places
      have hd' : a.ctx = 0 → ∀ d, d ≠ 0 → σ'.Q d = none := fun hac d hne =>
        (others_same h (fun hl => by have := (launches_at h hl (hac ▸ hq)).1; rw [hph] at this; exact this) d (hac ▸ hne)).trans (hd d hne)
      by_cases hac : a.ctx = 0
      · have hd' := hd' hac
        cases h with
        | tau hq₀ ht =>
          simp only [Act.ctx] at hac; subst hac
          cases Option.some.inj (hq₀.symm.trans hq)
          have := (tauStep_iff.1 ht).1; rw [hph] at this; exact this.elim
        | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); rw [hp] at hph; cases hph
        | failed => exact (by assumption : Empty).elim
        | @op d q₀ r o out hq₀ hr _ hout =>
          simp only [Act.ctx] at hac; subst hac
          cases Option.some.inj (hq₀.symm.trans hq)
          cases r with
          | ext x => exact x.elim
          | core d' =>
            have hself := next_core (E := Ext.empty Θ) hr hout (st := out.st)
            obtain ⟨res, hs, hw, -, hf, hrt⟩ := hout
            obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
            have hq' : (σ.next 0 ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ out.st).Q 0 = some (resumeDone P q res.1 res.2) := by
              have hres := hs.2.2.2.2.2
              rw [← hres] at hself
              refine hself.trans (ite_eq_right fun h => ?_)
              have : d' = .finish := by cases d' <;> first | rfl | cases h
              subst this
              have := (finish_end hr).1; rw [hph] at this; cases this
            obtain ⟨ph, env, pay, cur, k, nx⟩ := q
            simp only at hph; subst hph
            simp only [request] at hr
            split at hr
            · rename_i src rg md hget
              cases hr
              have hlt := (List.getElem?_eq_some_iff.1 hget).1
              have hph' : (resumeDone P (⟨.prep n, env, pay, cur, k, nx⟩ : Ctl Θ Empty) res.1 res.2).phase = .prep (n + 1) := by unfold resumeDone; simp only [hlt, ite_true]
              refine .inr ⟨hd' rfl, _, n + 1, hq', hph', hlt, ?_, hgP⟩
              show _ ≤ out.st.S.A.length
              rw [hS]; show _ ≤ (σ.st.S.A ++ [_]).length
              rw [List.length_append]; simp only [List.length_singleton]; omega
            · rename_i hget
              cases hr
              have hge := List.getElem?_eq_none_iff.1 hget
              have he := enterEffC_effect hpre
              have hS' : out.st.S = enterEffC σ.st.S 0 P.params P.locals := hS
              rw [← hS'] at he
              exact .inl ⟨by show _ ≤ out.st.S.A.length; have := he.auths; omega, by show _ ≤ out.st.S.P.length; have := he.places; omega⟩
      · exfalso
        have : ∃ q, σ.Q a.ctx = some q := by
          cases h with
          | tau h | op h | failed h | complete h => exact ⟨_, h⟩
        rw [hd _ hac] at this; obtain ⟨_, h⟩ := this; cases h
  · cases h <;> exact hσ

/-- The identities of the declarations exist once the declared user code has started (B1.6). -/
theorem scope_run {hist : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) hist (.running σ))
    (hb : ∀ q, σ.Q 0 = some q → q.phase.Begun) :
    (S3.init P.statics).A.length + P.prep.length + (rootIdx P.locals.toShape).length ≤ σ.st.S.A.length ∧ (S3.init P.statics).P.length + P.locals.length ≤ σ.st.S.P.length :=
  (scope_boot hr).resolve_right fun ⟨_, q, n, hq, hp⟩ => hb q hq n hp

/-- **Every call of a function with a channel, at any depth of any execution of a grounded program, starts an activation that `Renders` describes** (B4.5.1; B4.6.1; B5.1.2–3): `renders_run` then says what each of its prefixes is, and
`return_selected` and `delivered_reason` what its return and its delivery are. -/
theorem call_renders (hP : InitContract P) (hg : P.Grounded) (hstat : P.StatusIn) {hist : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) hist (.running σ)) {a : Act Θ Empty} (hstep : Step P (Ext.empty Θ) m σ a (.running σ')) {q : Ctl Θ Empty} (hq : σ.Q a.ctx = some q) (hu : q.phase.User)
    {cl : Call} (hcur : q.cur = .run (.call cl)) {g : Func Θ Empty} {t : Entering} (hent : P.entering q.env cl = some (g, t)) (hc : g.Channeled h s) :
    ∃ B, Renders (g.slotAt σ.st.S.A.length σ.st.S.P.length) h s P a.ctx ⟨σ.st.S.nF, cl.site, g.name, t.ceded g.sig, q.env, q.pay, g.delivery σ.st.S.A.length σ.st.S.P.length t, false⟩ q.kont B 0 none σ' := by
  have hi := init_contentInv hP
  obtain ⟨e, B, hstk⟩ := user_stack hP hr hq hu
  have hsc := ((scope_boot hr).resolve_right fun ⟨h, q₀, n, hq₀, hp⟩ => by
    by_cases hc : a.ctx = 0
    · rw [hc] at hq; cases Option.some.inj (hq.symm.trans hq₀); exact hu.begun n hp
    · rw [h _ hc] at hq; cases hq).2
  exact ⟨e :: B, renders_start hP.disjoint hc (controlLive_run (Ext.empty_lawful m) hi.2 hr) (run_kInvCA (Ext.empty_lawful m) hP.disjoint hr hi.1.kernel) (names_run_at hg hr hq hu.begun) hq hu hcur hent
    hstk (fun t' ht' => ⟨Nat.lt_of_lt_of_le (hstat t' ht').1 hsc, Nat.lt_of_lt_of_le (hstat t' ht').2 hsc⟩) hstep⟩

end

end Ern.ControlFlow
