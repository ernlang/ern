import Ern.ControlFlow.Closed
import Ern.ControlFlow.Verdict

/-!
# What holds on every prefix of a judged plan (B2.8.3, B3.2.1, B3.5.5, B3.9.1)

The prefixes are those of the typed machine from a represented entry. `Contracted.premises` gives this entry and the other premises from the
computed verdict of a source. No request is assumed legal and no end is assumed done.

* `prefix_covered`: the coverage of the contents by the effects of O3, O4 and O8;
* `prefix_names`: the names of the plan designate the live identities, each once; an absent role has no fact;
* `transfer_roles`: an O4 takes what a part of its source holds, owns or depends on to the corresponding name;
* `inserted_end`: each end of rights, individual or not, is legal, and it ends what it designates;
* `landing_result`: at the first landing of a closing, the rights and the supports of the result, apart from `ClosedAt`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {Γ : Decls} {G : Rules} {D : Plan Θ Empty} {P : Program Θ Empty} {σ₀ σ : Config (Ctl Θ Empty)}
  {q₀ : Ctl Θ Empty} {R : Reserve} {f cap : Nat} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}

/-! ## The names and the identities (B3.2.1) -/

/-- The correspondence between the roles of a plan and the identities of a state (B3.2.1). It is partial: a name has at most one identity,
and `none` when its role is absent. -/
structure Corresponds (Γ : Decls) (G : Rules) (D : Plan Θ Empty) (ρ : Naming) (s : S3) (t : Atom → Bool) : Prop where
  /-- Two names of one kind with one identity are the same. -/
  authority : ∀ a b i, ρ.aut a = some i → ρ.aut b = some i → a = b
  place : ∀ p q i, ρ.plc Γ D.skel p = some i → ρ.plc Γ D.skel q = some i → p = q
  obligation : ∀ i j o, ρ.pin i = some o → ρ.pin j = some o → i = j
  /-- Each live identity has a name of the plan. -/
  authorities : ∀ i, s.Active i → ∃ a ∈ auths Γ D.skel G, ρ.aut a = some i
  places : ∀ i, s.Usable i → ∃ p ∈ store Γ D.skel, ρ.plc Γ D.skel p = some i
  obligations : ∀ o z, s.pins[o]? = some z → z.active = true → ∃ i ∈ pinners D.skel, ρ.pin i = some o
  /-- The facts tell which roles are live: an absent role, or one whose identity is dead, has none. -/
  active : ∀ a ∈ auths Γ D.skel G, t (.act a) = true ↔ ∃ i, ρ.aut a = some i ∧ s.Active i
  live : ∀ p ∈ store Γ D.skel, t (.live p) = true ↔ ∃ i, ρ.plc Γ D.skel p = some i ∧ s.Usable i
  absent : ∀ a ∈ auths Γ D.skel G, t (.act a) = false → ∀ g, g.Role Γ D.skel G → (g = .excl a ∨ g = .framed a ∨ (∃ p, g = .held a p ∨ g = .foot a p) ∨ ∃ o, g = .org a o) →
    t g = false

theorem Rep.corresponds {ρ : Naming} {val : NKey → Option LVal} {N : NKey → Prop} {st : Shared} {t : Atom → Bool}
    (hp : Rep Γ D.skel Θ G N ρ val st t) : Corresponds Γ G D ρ st.S.flat t where
  authority := hp.names.autInj
  place _ _ _ := hp.names.plcInj
  obligation := hp.names.pinInj
  authorities i hi := let ⟨a, ha⟩ := hp.names.auts i hi; ⟨a, (hp.names.autIn _ _ ha).1, ha⟩
  places i hi := let ⟨p, hq⟩ := hp.names.plcs i hi; ⟨p, Naming.plc_store hq, hq⟩
  obligations o z hz ha := let ⟨⟨i, hi⟩, _⟩ := hp.names.pins o z hz ha; ⟨i, (hp.names.pinIn _ _ hi).1, hi⟩
  active _ ha := hp.roles.act ha
  live _ hq := hp.roles.live hq
  absent a ha hf g hg h := by
    refine Bool.eq_false_iff.2 fun ht => ?_
    have hm := (hp.roles g hg).1 ht
    have : ∃ i, ρ.aut a = some i ∧ st.S.flat.Active i := by
      rcases h with rfl | rfl | ⟨p, rfl | rfl⟩ | ⟨o, rfl⟩
      · obtain ⟨i, y, h₁, h₂, h₃, -⟩ := hm; exact ⟨i, h₁, y, h₂, h₃⟩
      · obtain ⟨i, y, h₁, h₂, h₃, -⟩ := hm; exact ⟨i, h₁, y, h₂, h₃⟩
      · obtain ⟨i, y, _, h₁, h₂, h₃, -⟩ := hm; exact ⟨i, h₁, y, h₂, h₃⟩
      · obtain ⟨i, y, _, h₁, h₂, h₃, -⟩ := hm; exact ⟨i, h₁, y, h₂, h₃⟩
      · obtain ⟨i, y, _, h₁, h₂, h₃, -⟩ := hm; exact ⟨i, h₁, y, h₂, h₃⟩
    rw [(hp.roles.act ha).2 this] at hf; cases hf

/-- **On every prefix, the roles of the plan correspond to the identities of the state** (B3.2.1, B3.6.1), at a node whose least solution
represents the state. -/
theorem prefix_names (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀)
    (hr : Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ)) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User) :
    ∃ n ρ val t, (D.flow Γ G).Reached n ∧ At D n q ∧ ((D.flow Γ G).Flows n).Has t ∧ Rep Γ D.skel Θ G D.Read ρ val σ.st t ∧ Gives q.env val ∧
      val nPay = q.pay ∧ Corresponds Γ G D ρ σ.st.S.flat t := by
  obtain ⟨-, q', hq', hc⟩ := carried_run hj hb h₀ hr
  rw [hq] at hq'; cases hq'
  have hc : Carried Γ G D q σ.st := hc.resolve_right (by rintro (h | h) <;> rw [h] at hu <;> exact hu)
  obtain ⟨n, ρ, val, t, hn, hf, hT⟩ := hc.here
  exact ⟨n, ρ, val, t, hn, hT.at_, hf, hT.rep, hT.env, hT.pay, hT.rep.corresponds⟩

/-! ## The coverage of the contents (B3.9.1) -/

/-- **The verdict covers the effects on the contents** (B3.9.1), on every prefix: that of an O3 at the head of the control, individual or
explicit, of an O4 and of an O8, on the point of the prefix. The premise `NoUncoveredAt` of the content results is thus established. -/
theorem prefix_covered (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀)
    (hr : Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ)) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User) :
    (∀ o x alt fail, q.cur = .run (.op (.release o) x alt fail) → NoUncoveredAt .typed 0 (fun env s => env = q.env ∧ s = σ.st) (.release o : Head Θ Empty)) ∧
    (∀ o x alt fail, q.cur = .run (.op (.fin (.release o)) x alt fail) → NoUncoveredAt .typed 0 (fun env s => env = q.env ∧ s = σ.st) (.fin (.release o) : Head Θ Empty)) ∧
    (∀ o d x alt fail, q.cur = .run (.op (.transfer o d) x alt fail) → NoUncoveredAt .typed 0 (fun env s => env = q.env ∧ s = σ.st) (.transfer o d : Head Θ Empty)) ∧
    ∀ y d x alt fail, q.cur = .run (.op (.install y d) x alt fail) → NoUncoveredAt .typed 0 (fun env s => env = q.env ∧ s = σ.st) (.install y d : Head Θ Empty) :=
  have h := fun {hd x alt fail} => attains_covered (hd := hd) (x := x) (alt := alt) (fail := fail) hj hb h₀ ⟨h, σ, hr, hq, rfl, hu⟩
  ⟨fun _ _ _ _ => h, fun _ _ _ _ => h, fun _ _ _ _ _ => h, fun _ _ _ _ _ => h⟩

/-! ## The transport of an O4 (B3.3.1, B3.9.1) -/

/-- What an O4 from the place `j` to the place `j'` makes of the part `r` of its source, whose name is `h` (S1 §63; B3.3.1): the corresponding
name designates the place that holds, owns and depends on what `r` did, and `r` holds nothing. -/
def Transported (Γ : Decls) (D : Plan Θ Empty) (ρ : Naming) (S S' : SC) (p p' h : Ref) (r : Nat) : Prop :=
  ∃ h' r', Γ.corr D.skel p p' h = some h' ∧ ρ.plc Γ D.skel h' = some r' ∧ (∀ b, HeldBy S b r → HeldBy S' b r') ∧ (∀ b, ¬ HeldBy S' b r) ∧
    (∀ (u : Nat) (pl : Place), S.P[u]? = some pl → pl.owner = .place r → (S'.P[u]?).map (·.owner) = some (.place r')) ∧ ∀ x ∈ S.D r, x ∈ S'.D r'

/-- The names of the corresponding positions follow the actual effect of an O4 (`succ_transfer`). -/
theorem transfer_roles {ρ : Naming} {val : NKey → Option LVal} {N : NKey → Prop} {st st' : Shared} {t : Atom → Bool} {i₁ j i₂ j' : Nat} {ob : Obs}
    {w : Edge × Option LVal} (hp : Rep Γ D.skel Θ G N ρ val st t) {p p' h : Ref} {r : Nat} (hsrc : ρ.plc Γ D.skel p = some j) (hdst : ρ.plc Γ D.skel p' = some j')
    (hs : Succ 0 (.transfer i₁ j i₂ j' : Demand Θ) st ob w st') (hh : ρ.plc Γ D.skel h = some r) (hpart : Γ.Part D.skel h p) :
    Transported Γ D ρ st.S st'.S p p' h r := by
  obtain ⟨-, hheld, hown, hdep⟩ := succ_transfer hp.inv.kernel hs
  have hrj : partOf st.S.P r j := (hp.names.part hh).2 ⟨p, hpart, hsrc⟩
  have hpre : TransferPreC Θ.ks.toK st.S 0 j j' := (kout_ok hs.1 hs.2.2.1).1
  obtain ⟨q, hq⟩ : ∃ q, Access.corr st.S.P j j' r = some q := by
    have := hpre.sameShape.1 r (List.mem_range.2 hrj.1) hrj
    cases e : Access.corr st.S.P j j' r with
    | none =>
      have e' : Access.corr (st.S.view 0).P j j' r = none := e
      rw [e'] at this; exact this.elim
    | some q => exact ⟨q, rfl⟩
  obtain ⟨h', hc, hq'⟩ := (hp.names.corr hsrc hdst hh hpart).1 hq
  have hd : j' < st.S.P.length := hpre.dstUsable.lt
  have hqd : partOf st.S.P q j' := corr_partOf (s := st.S.flat) hp.wf hd _ _ _ (Nat.lt_succ_self _) hq
  have apart : ∀ {x}, partOf st.S.P x j → ¬ partOf st.S.P x j' := fun {x} h₁ h₂ => by
    obtain ⟨l, hl⟩ := footprint_ne (P := st.S.flat.P) hp.names_order _ _ (Nat.le_refl _) h₁.1
    obtain ⟨g₁, g₂, g₃⟩ := mem_footprint.1 hl
    exact hpre.disjoint ⟨l, mem_footprint.2 ⟨g₁, g₂, SyncInitAux.partOf_trans hp.wf g₃ h₁⟩, mem_footprint.2 ⟨g₁, g₂, SyncInitAux.partOf_trans hp.wf g₃ h₂⟩⟩
  refine ⟨h', q, hc, hq', fun b hb => (hheld b q).2 (.inr ⟨r, hb, hrj, hq⟩), fun b hb => ?_, fun u pl hu ho => ?_, fun x hx => ?_⟩
  · rcases (hheld b r).1 hb with ⟨-, h⟩ | ⟨r₀, -, -, h⟩
    · exact h hrj
    · exact apart hrj (corr_partOf (s := st.S.flat) hp.wf hd _ _ _ (Nat.lt_succ_self _) h)
  · have h₁ : heldIn st.S.P j pl.owner := by rw [ho]; exact hrj
    rw [hown u, hu, Option.map_some, Option.map_some, ite_eq_left h₁, ho]
    simp [mvTo, hq]
  · exact (hdep q x).2 ⟨fun h => apart h hqd, .inr ⟨r, hrj, hq, hx⟩⟩

/-- **An O4 of a judged plan takes the roles of its source to the corresponding positions** (B3.2.3, B3.3.1), on every prefix: its demand is
formed and legal, and after each of its successes the same names designate the same identities, with the holders, the owners and the
dependencies transported. -/
theorem prefix_transfer (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀)
    (hr : Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ)) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User) {o d : Opd}
    {x : Option Nat} {alt fail : Plan Θ Empty} (hc : q.cur = .run (.op (.transfer o d) x alt fail)) :
    ∃ ρ t p p' i₁ j i₂ j', request P q = some (.core (.transfer i₁ j i₂ j')) ∧ Legal 0 (.transfer i₁ j i₂ j' : Demand Θ) σ.st ∧
      ρ.plc Γ D.skel p = some j ∧ ρ.plc Γ D.skel p' = some j' ∧ Corresponds Γ G D ρ σ.st.S.flat t ∧
      ∀ ob w st', Succ 0 (.transfer i₁ j i₂ j' : Demand Θ) σ.st ob w st' → (∃ t', Corresponds Γ G D ρ st'.S.flat t') ∧
        ∀ h r, ρ.plc Γ D.skel h = some r → Γ.Part D.skel h p → Transported Γ D ρ σ.st.S st'.S p p' h r := by
  obtain ⟨-, q', hq', hcr⟩ := carried_run hj hb h₀ hr
  rw [hq] at hq'; cases hq'
  have hcr : Carried Γ G D q σ.st := hcr.resolve_right (by rintro (h | h) <;> rw [h] at hu <;> exact hu)
  obtain ⟨n, ρ, val, t, hn, hf, hT⟩ := hcr.here
  have ho := static_true hj hn hf
  have hs : tauStep q = none := by
    cases hs : tauStep q with
    | none => rfl
    | some q' => obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 hs <;> rw [hc] at h <;> cases h
  rcases hT.still ho hu hs with h | h | ⟨h', x', a, f', i, hc₁, hn₁, a₀, f₀, hi⟩ | ⟨i, A, p, u, h, -⟩ | ⟨wy, F, A, e, t₀, t', h, -⟩ | ⟨wy, F, A, u, h, -⟩
  · rw [h.1] at hc; cases hc
  · rw [h] at hc; cases hc
  · rw [hc] at hc₁; cases hc₁
    obtain ⟨-, -, -, -, hhd⟩ := op_site (Γ := Γ) hi
    have hob : ∀ c ∈ demands Γ D.skel G i (.transfer o d : Head Θ Empty), c.2.True t := fun c hc' =>
      ho c (mem_obls (by rw [hn₁]; simp only; rw [hhd]; exact hc'))
    obtain ⟨r, h₁, h₂, a, p, i₁, j, a', p', i₂, j', rfl, hr₁, hr₂, -, htr⟩ := ready_transfer hT.rep hT.env hob
    refine ⟨ρ, t, p, p', i₁, j, i₂, j', ?_, h₂, hr₁.plc, hr₂.plc, hT.rep.corresponds, fun ob w st' hs' =>
      ⟨⟨(headEff (Θ := Θ) (X := Empty) Γ D.skel G i (.transfer o d) x).tick t, ?_⟩, fun h r hh hpart =>
      transfer_roles hT.rep hr₁.plc hr₂.plc hs' hh hpart⟩⟩
    · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      cases hc; cases ph <;> first | exact h₁ | exact hu.elim
    · exact (advance_transfer (i₀ := i) (X := Empty) (hb.declares.sound hb.disjoint) hT.rep hs' hr₁ hr₂ htr x).corresponds
  all_goals rw [hc] at h; cases h

/-! ## The inserted ends (B3.5.5, B3.7.3) -/

/-- The control is at the end of rights `e`: one that the designation has placed in the plan or on an edge of a closing (B3.5.5), or one of the
source. -/
def EndsAt (q : Ctl Θ Empty) (e : EndOp) : Prop :=
  (∃ x a f, q.cur = .run (.op (.fin e) x a f)) ∨ ∃ w A T, q.cur = .close w A (.fin e :: T)

/-- What a successful end leaves (S1 §62, §69): the authority is over, or the leaves of the place are not initialized and have no content. -/
def Over (r : Demand Θ) (st st' : Shared) : Prop := match r with
  | .release a => ¬ st'.S.flat.Active a
  | .endV p => ∀ l ∈ region st.S p, st'.S.I l = .uninit ∧ st'.V l = none
  | _ => False

/-- **Each inserted end is legal and valid on the executions** (B3.5.5, B3.7.3): on every prefix of a judged plan, the end at the head of the
control has its demand; the authority that an O3 designates is active and the place of an O12 is usable, the end is admissible at its
boundary, and after each of its successes what it designates is over. -/
theorem inserted_end (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀)
    (hr : Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ)) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User) {e : EndOp}
    (he : EndsAt q e) : ∃ r, e.request q.env = some r ∧ request P q = some (.core r) ∧ Legal 0 r σ.st ∧
      (match r with
        | .release a => σ.st.S.flat.Active a ∧ Θ.EndAdmissible ⟨0, σ.st⟩ (carrier σ.st a) (.release a)
        | .endV p => σ.st.S.flat.Usable p ∧ EndsOK 0 r σ.st (.endV p)
        | _ => False) ∧ ∀ ob w st', Succ 0 r σ.st ob w st' → Over r σ.st st' := by
  have hat : Attains P σ₀ q σ.st := ⟨h, σ, hr, hq, rfl, hu⟩
  have hreq : request P q = (e.request q.env).map .core := by
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    rcases he with ⟨x, a, f, hc⟩ | ⟨w, A, T, hc⟩ <;> cases hc <;> cases ph <;> first | rfl | exact hu.elim
  obtain ⟨r, h₁, h₂, -⟩ : ∃ r, request P q = some (.core r) ∧ Legal 0 r σ.st ∧ ¬ Fails 0 r σ.st := by
    rcases attains_moves hj hb h₀ hat with h | h | ⟨q', h⟩ | h
    · rcases he with ⟨x, a, f, hc⟩ | ⟨w, A, T, hc⟩ <;> rw [h.1] at hc <;> cases hc
    · rcases he with ⟨x, a, f, hc⟩ | ⟨w, A, T, hc⟩ <;> rw [h] at hc <;> cases hc
    · obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 h <;>
        rcases he with ⟨x, a, f, hc⟩ | ⟨w, A, T, hc⟩ <;> rw [hc] at h <;> cases h
    · exact h
  obtain ⟨n, ρ, val, t, -, -, -, hp, -⟩ := prefix_names hj hb h₀ hr hq hu
  have hv := hp.solo.view
  rw [hreq] at h₁
  obtain ⟨r', hr', e'⟩ := Option.map_eq_some_iff.1 h₁
  cases e'
  refine ⟨r, hr', by rw [hreq, hr']; rfl, h₂, ?_⟩
  cases e with
  | release o =>
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hr'
    have hk : ReleasePre (σ.st.S.view 0) x.1 := h₂.1
    refine ⟨⟨by have := hk.active; rw [hv] at this; exact this, h₂.2.2⟩, fun ob w st' hs => ?_⟩
    exact fun h => (succ_release hs).2.2.2.2 0 h
  | endV o =>
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hr'
    have hk : EndUsePre Θ.ks.toK (σ.st.S.view 0) x.2 := h₂.1
    refine ⟨⟨by have := hk.usable; rw [hv] at this; exact this, h₂.2.2⟩, fun ob w st' hs l hl => ?_⟩
    obtain ⟨hS, hV, -⟩ := succ_parts hs
    refine ⟨?_, by rw [hV]; exact ite_eq_left (.inl hl)⟩
    rw [hS]; show (if l ∈ footprint (σ.st.S.view 0).P x.2 then _ else _) = _
    exact ite_eq_left hl

/-! ## The result at the first landing (B2.8.3, B8.1) -/

/-- The rights and the supports of the value `v` in the state `S` (S1 §43, §44, §52; B2.8.3): an authority that it designates and that is active
has active origins and a live holder; a place that it designates and that is usable has active anchors, as each place that contains it. -/
structure Supported (S : S3) (v : LVal) : Prop where
  rights : ∀ j x, v.comp j = some x → S.Active x.1 → (∀ o ∈ S.ancs x.1, S.Active o) ∧ OptP (S.A[x.1]?) (fun y => HolderLive S y.holder) False
  supports : ∀ j x, v.comp j = some x → S.Usable x.2 → ∀ q, S.Usable q → partOf S.P x.2 q → ∀ o ∈ S.D q, S.Active o

/-- The facts of the node `n` decide what the value `v` of the name `k` gives (B3.6.1): an authority or a place that they attribute to a component
of `v` is that of the state, it is live exactly when they say so, and it is live when the judgment guarantees it. -/
structure Attributed (Γ : Decls) (G : Rules) (D : Plan Θ Empty) (n : Node) (t : Atom → Bool) (k : NKey) (v : LVal) (S : S3) : Prop where
  right : ∀ j a, a ∈ auths Γ D.skel G → t (.right k j a) = true → ∃ x, v.comp j = some x ∧ (t (.act a) = true ↔ S.Active x.1) ∧
    ((Query.fact (.act a)).Must ((D.flow Γ G).Flows n) → S.Active x.1)
  place : ∀ j p, p ∈ store Γ D.skel → t (.place k j p) = true → ∃ x, v.comp j = some x ∧ (t (.live p) = true ↔ S.Usable x.2) ∧
    ((Query.fact (.live p)).Must ((D.flow Γ G).Flows n) → S.Usable x.2)

theorem Rep.supported {ρ : Naming} {val : NKey → Option LVal} {N : NKey → Prop} {st : Shared} {t : Atom → Bool} (hp : Rep Γ D.skel Θ G N ρ val st t) (v : LVal) :
    Supported st.S.flat v where
  rights j x _ hx := by
    refine ⟨hp.i2.ancs_active hx, ?_⟩
    obtain ⟨y, hy, ya⟩ := hx
    rw [hy]; exact hp.wf.holders _ y hy ya
  supports j x _ _ q hq _ := hp.i3 q hq

theorem Rep.attributed {ρ : Naming} {val : NKey → Option LVal} {N : NKey → Prop} {st : Shared} {t : Atom → Bool} (hp : Rep Γ D.skel Θ G N ρ val st t) {n : Node}
    (hf : ((D.flow Γ G).Flows n).Has t) {k : NKey} {v : LVal} (hk : val k = some v) : Attributed Γ G D n t k v st.S.flat where
  right j a ha ht := by
    obtain ⟨v', x, h₁, h₂, h₃⟩ := hp.keys.right k j a ht
    rw [hk] at h₁; cases h₁
    have h : t (.act a) = true ↔ st.S.flat.Active x.1 := (hp.roles.act ha).trans
      ⟨fun ⟨i, hi, hx⟩ => by rw [h₃] at hi; cases hi; exact hx, fun hx => ⟨_, h₃, hx⟩⟩
    exact ⟨x, h₂, h, fun hm => h.1 (Query.must_holds hf true hm)⟩
  place j p hq ht := by
    obtain ⟨v', x, h₁, h₂, h₃⟩ := hp.keys.place k j p ht
    rw [hk] at h₁; cases h₁
    have h : t (.live p) = true ↔ st.S.flat.Usable x.2 := (hp.roles.live hq).trans
      ⟨fun ⟨i, hi, hx⟩ => by rw [h₃] at hi; cases hi; exact hx, fun hx => ⟨_, h₃, hx⟩⟩
    exact ⟨x, h₂, h, fun hm => h.1 (Query.must_holds hf true hm)⟩

/-- A landing of a judged plan is in the user code: the return of the entry is not a landing, since its control had resumed before. -/
theorem landing_user (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀)
    (hr : Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ)) {q q₁ : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User)
    {w : Option Way} {K : List (Kont Θ Empty)} {h' : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ₁ : Config (Ctl Θ Empty)}
    (hl : Landing P (.empty Θ) .typed 0 σ w K h' σ₁ q₁) : q₁.phase.User := by
  rcases List.eq_nil_or_concat h' with rfl | ⟨l, ⟨σ₂, a⟩, rfl⟩
  · have : σ₁ = σ := by have := hl.run; cases this; rfl
    subst this
    have := hl.control
    rw [hq] at this; cases this; exact hu
  · have hrun := hl.run
    rw [List.concat_eq_append] at hrun
    obtain ⟨s, hr₂, hs⟩ := Run.split hrun
    cases hs with | cons hs hn => ?_
    cases hn
    have hfirst := hl.first (σ₂, a) (by simp)
    have hc₁ := hl.control
    obtain ⟨ha, q₂, hq₂, hi⟩ := carried_run hj hb h₀ (hr.append hr₂)
    -- the control before the last step has the evaluation and the continuations of the landing if it leaves the user code
    have back : ∀ q', σ₁.Q 0 = some q' → q'.phase.User ∨ (q₂.cur = q'.cur ∧ q₂.kont = q'.kont) := by
      cases hs with
      | @tau c q₃ q₄ hq₃ ht =>
        obtain rfl : c = 0 := Classical.byContradiction fun hn => by rw [ha c hn] at hq₃; cases hq₃
        rw [hq₂] at hq₃; cases hq₃
        intro q' h; simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at h; subst h
        obtain ⟨hu, ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ := tauStep_iff.1 ht <;> exact .inl hu
      | @op c q₃ r o out hq₃ hreq ho hsu =>
        obtain rfl : c = 0 := Classical.byContradiction fun hn => by rw [ha c hn] at hq₃; cases hq₃
        rw [hq₂] at hq₃; cases hq₃
        cases r with
        | ext x => exact x.elim
        | core d =>
          have hself := next_core (E := Ext.empty Θ) hreq hsu (st := out.st)
          obtain ⟨res, hs', hw, -, hfr, hrt⟩ := hsu
          have hres := hs'.2.2.2.2.2
          rw [← hres] at hself
          intro q' h
          have h := hself.symm.trans h
          split at h
          · cases h
          cases Option.some.inj h
          rcases hi with hi | h | h
          · by_cases hd : q₂.Done
            · rcases request_user hi.user hreq with ⟨_, _, _, _, h, -⟩ | ⟨h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
                ⟨_, _, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨h, -⟩
              · rw [hd.1] at h; cases h
              · obtain ⟨ph, env, pay, cur, k, nx⟩ := q₂
                cases h; cases hd.1; cases hd.2; exact .inr ⟨rfl, rfl⟩
              iterate 4 rw [hd.1] at h; cases h
              · rw [hd.2] at h; cases h
              · rw [hd.1] at h; cases h
              · rw [hi.entry] at h; cases h
            · exact .inl (hi.op hj (hb.declares.sound hb.disjoint) hd (fun n hn _ => hb.served h₀.opens (hr.append hr₂) hq₂ hi.user hn) hreq ho hs').user
          all_goals
            obtain ⟨ph, env, pay, cur, K, nx⟩ := q₂
            cases h; cases hreq
      | @failed _ _ x => exact x.elim
      | @complete q₃ hq₃ hp =>
        rw [hq₂] at hq₃; cases hq₃
        intro q' h
        have h : { q₂ with phase := .completed } = q' := by simpa [Config.next, CtlChange.apply] using h
        subst h; exact .inr ⟨rfl, rfl⟩
    refine (back q₁ hc₁).resolve_right fun ⟨e₁, e₂⟩ => hfirst q₂ hq₂ ?_
    obtain ⟨g₁, g₂⟩ := hl.resumed
    exact ⟨e₁.trans g₁, by cases w <;> (simp only at g₂ ⊢; rw [e₂]; exact g₂)⟩

/-- **The rights and the supports of the result at the first landing** (B2.8.3, B8.1). A closing of a judged plan that departs from `q` with the
payload `v` and lands in `σ₁`: the payload is the result there, under the name `k` that the continuation reads; the facts of the landing node
decide which of its rights and places are live, and what is live is supported. `closed_at_landing` gives the six components of `ClosedAt` on the same state,
from other premises: neither result is used by the other. -/
theorem landing_result (hj : Static Γ G D) (hb : Backs Γ G D P R cap σ₀) (h₀ : Entered Γ G D R f σ₀ q₀)
    (hr : Run (Step P (.empty Θ) .typed) (.running σ₀) h (.running σ)) {q q₁ : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User)
    {w : Option Way} {L : List Nat} {K : List (Kont Θ Empty)} (hd : Leaving q w L K) {h' : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ₁ : Config (Ctl Θ Empty)}
    (hl : Landing P (.empty Θ) .typed 0 σ w K h' σ₁ q₁) {v : LVal} (hv : q.pay = some v) :
    ∃ n t, (D.flow Γ G).Reached n ∧ At D n q₁ ∧ ((D.flow Γ G).Flows n).Has t ∧ Supported σ₁.st.S.flat v ∧
      (w = none → q₁.pay = some v ∧ Attributed Γ G D n t nPay v σ₁.st.S.flat) ∧
      ∀ w', w = some w' → ∀ x, K = .block w'.target (some x) :: q₁.kont → q₁.env x = some v ∧ Attributed Γ G D n t (nVar x) v σ₁.st.S.flat := by
  have hstart : q₀.Starts := ⟨h₀.opens.user, by simp [Ctl.live, h₀.opens.plan, h₀.opens.start, Cur.live, liveK], formed_start h₀.opens.plan h₀.opens.start h₀.formed⟩
  have hcl := closed_at_landing (Ext.empty_lawful _) hb.disjoint hr h₀.opens.live h₀.opens.inv h₀.opens.control hstart hq hd hl
  have hrun := hr.append hl.run
  have hu₁ : q₁.phase.User := landing_user hj hb h₀ hr hq hu hl
  obtain ⟨n, ρ, val, t, hn, hat, hf, hp, he, hpay, -⟩ := prefix_names hj hb h₀ hrun hl.control hu₁
  refine ⟨n, t, hn, hat, hf, hp.supported v, fun e => ?_, fun w' e x hK => ?_⟩
  · subst e
    have : q₁.pay = some v := hcl.continuation.2.trans hv
    exact ⟨this, hp.attributed hf (hpay.trans this)⟩
  · subst e
    have : q₁.env x = some v := hcl.continuation.2 (some x) x v hK rfl hv
    exact ⟨this, hp.attributed hf ((he.1 x).trans this)⟩

end

end Ern.ControlFlow
