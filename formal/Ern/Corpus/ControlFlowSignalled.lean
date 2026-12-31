import Ern.Corpus.ControlFlowPosted

/-!
# Control flow corpus: two contexts and two initialized `Atomic` statics (test module)

`static flag: Atomic = 0; static word: Atomic = 3`, and `let k = launch watch(&flag, &word); store release word 7; store release flag 1; join k`, where `watch` loads both.

* `signal`, with the declared contents of its statics (B1.6): `signal_formed`, `start_overlay`, `prepared`, `flagged_starts`: the start of the entry, after the two derivations of the preparation;
* `watching`: the public contract of the task, which says nothing of the values that it loads: `watch_holds`;
* `signal_accepted`: the program is accepted with its concurrent terms, on both machines.

What the task reads is in `ControlFlowSources`. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Signalled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-- The two statics are `Atomic`. -/
abbrev Φ : List Nat := [0, 1]

/-- The base: two leaves, initialized. -/
def twoFlags : Statics := [((none, none, 0), true), ((none, none, 0), true)]

/-- Two places of the base, with a yielded `Observe` on each one. -/
def handed : Pat where
  ext := 2
  A := [foreign, foreign, ⟨.observe, some 0, [0], .frame 1, true⟩, ⟨.observe, some 1, [1], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩]
  I := [.init, .init]
  D := [[], []]
  dead := [false, false]
  solo := false

/-- **The contract of the task** (B7.1): it observes the two places, whatever they hold, and leaves everything as it is. -/
def watching : Errand where
  sig := { params := [⟨.observe, leaf⟩, ⟨.observe, leaf⟩] }
  q := handed
  V := [none, none]
  t := ⟨[(0, .desig 2 0), (1, .desig 3 1)], [], none⟩
  who := [(0, true), (1, true), (0, false), (1, false)]
  sites := [(0, 0), (1, 0)]
  needs := [(0, .observe), (1, .observe)]
  flags := [0, 1]

/-- `watch(f, w)`: `load acquire f; load acquire w`. -/
def watch : Func (Θo Φ) Empty where
  name := 21
  sig := { params := [⟨.observe, leaf⟩, ⟨.observe, leaf⟩] }
  schema := { params := [10, 11] }
  body := .seq (once (.observe (.var 10) .acquire) (some 30)) (once (.observe (.var 11) .acquire) (some 31))

def hires : List (Hire Φ) := [{ F := watch, K := watching }]
def terms : Roll := [(21, watching)]

theorem watch_holds : ∀ x ∈ hires, x.Holds := by decide +kernel

def watching₁ : Launch (Θo Φ) Empty where
  site := { fn := .code 21, site := 1, args := [{ param := 0, opd := .var 1, held := 20, taken := 21 }, { param := 1, opd := .var 2, held := 23, taken := 24 }] }
  task := 22

def names : Names := [(1, .desig 2 0), (2, .desig 3 1)]

/-- `launch watch(&flag, &word); store release word 7; store release flag 1; join`. -/
def signal : Program (Θo Φ) Empty where
  statics := twoFlags
  initV := fun _ => none
  initObs := fun l => if l = 0 then some 0 else if l = 1 then some 3 else none
  prep := [(0, [0], .observe), (1, [1], .observe)]
  params := [2, 3]
  locals := []
  entryEnv := Roles.look names
  entry := series [watching₁.plan watch.sig, once (.store (.var 2) (some .release) (datum 7)), once (.store (.var 1) (some .release) (datum 1)), once (.join (.var 22))]
  funs := [watch]

def front : Front where
  shape := []
  names := names
  sheet := { hints := [{ site := 1, case := 0, ia := [2, 3, 4, 5], iq := [0, 1], codes := [] }] }

/-- What the entry receives: the two places of the base, and an observation of each one. -/
def flagged₀ : Pat := ⟨2, [⟨.modify, none, [0], .frame 0, true⟩, ⟨.modify, none, [1], .frame 0, true⟩, ⟨.observe, some 0, [0], .frame 1, true⟩, ⟨.observe, some 1, [1], .frame 1, true⟩], [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩], [.init, .init], [[], []], [false, false], false, false⟩

/-- The data of the entry at its start. -/
def _root_.Ern.Corpus.ControlFlow.Roles.Front.flagged (E : Front) : Pass where
  p := flagged₀.extend (.frame 1) E.shape
  V := List.replicate (2 + E.shape.length) none
  env := E.names

/-- What is fixed for the entry. -/
def _root_.Ern.Corpus.ControlFlow.Roles.Front.flagging (E : Front) (ts : Roll) : Loom Φ where
  K := { sums := plainSums }
  n := 4 + (tops E.shape).length
  errands := hired ts
  hints := E.sheet.hints
  flags := Φ

/-- The state after the first derivation of the preparation. -/
def ready : SC := (SC.ofS3 (S3.init twoFlags)).set (deriveEff ((SC.ofS3 (S3.init twoFlags)).view 0) 0 [0] .observe)
/-- The same after the second one. -/
def ready₂ : SC := ready.set (deriveEff (ready.view 0) 1 [1] .observe)

theorem ready_fit : Fit flagged₀ id id (entry ready₂ 0 [2, 3]) 0 := by
  have two : ∀ q < flagged₀.P.length, q = 0 ∨ q = 1 := fun q hq => by have : q < 2 := hq; omega
  have inner : ∀ i, flagged₀.Inner i → i = 2 ∨ i = 3 := fun i hi => by have h₁ : 2 ≤ i := hi.1; have h₂ : i < 4 := hi.2; omega
  have hA : (entry ready₂ 0 [2, 3]).A = [⟨.modify, none, [0], .frame 0, true⟩, ⟨.modify, none, [1], .frame 0, true⟩, ⟨.observe, some 0, [0], .frame 1, true⟩, ⟨.observe, some 1, [1], .frame 1, true⟩] := by decide +kernel
  have hP : (entry ready₂ 0 [2, 3]).P = [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩] := by decide +kernel
  have hD : ∀ r, (entry ready₂ 0 [2, 3]).D r = [] := fun r => by show (if _ then [] else _) = _; split <;> rfl
  have htop : ((entry ready₂ 0 [2, 3]).view 0).top = 1 := by decide +kernel
  have p1 : ∀ {q : Nat} {r : Place}, flagged₀.P[q]? = some r → (q = 0 ∨ q = 1) ∧ r = ⟨none, .frame 0, 0⟩ := fun {q r} h => by
    rcases two q (lt_of_getElem? h) with rfl | rfl <;> cases h <;> exact ⟨by simp, rfl⟩
  have none_ : ∀ {r t : Nat}, parentOf [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩] r ≠ some t := fun {r t} h => by
    match r with
    | 0 => cases h
    | 1 => cases h
    | r + 2 => cases h
  exact {
    down := ⟨fun i o h => (by
      match i with
      | 0 => cases h
      | 1 => cases h
      | 2 => cases h; decide
      | 3 => cases h; decide
      | i + 4 => cases h), fun q r h => absurd h none_⟩
    lenA := fun i hi => by rw [hA]; exact hi
    injA := fun _ _ _ _ e => e
    lenP := fun i hi => by rw [hP]; exact hi
    injP := fun _ _ _ _ e => e
    extern := fun i hi => by
      have hi : i < 2 := hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> exact ⟨by decide, by decide +kernel⟩
    base := fun _ o ho i hi => by
      have ho : o < 2 := ho
      have : o = 0 ∨ o = 1 := by omega
      rcases this with rfl | rfl <;> rcases inner i hi with rfl | rfl <;> decide +kernel
    row := fun i y hi hy => by
      rcases inner i ⟨hi, lt_of_getElem? hy⟩ with rfl | rfl
      · cases hy
        refine ⟨⟨.observe, some 0, [0], .frame 1, true⟩, by rw [hA]; rfl, rfl, fun _ => ⟨rfl, rfl, fun n e => .inl (by cases e; rfl), ?_, fun o e => by cases e; decide, fun l => ⟨fun h => ⟨l, h, by cases List.mem_singleton.1 h; decide, rfl⟩, fun ⟨k, h, _, e⟩ => e ▸ h⟩⟩⟩
        show (if 1 = 1 then _ else _); rw [ite_eq_left rfl, htop]
      · cases hy
        refine ⟨⟨.observe, some 1, [1], .frame 1, true⟩, by rw [hA]; rfl, rfl, fun _ => ⟨rfl, rfl, fun n e => .inl (by cases e; rfl), ?_, fun o e => by cases e; decide, fun l => ⟨fun h => ⟨l, h, by cases List.mem_singleton.1 h; decide, rfl⟩, fun ⟨k, h, _, e⟩ => e ▸ h⟩⟩⟩
        show (if 1 = 1 then _ else _); rw [ite_eq_left rfl, htop]
    spot := fun q r h => by
      obtain ⟨hq, rfl⟩ := p1 h
      have hz : (entry ready₂ 0 [2, 3]).P[id q]? = some ⟨none, .frame 0, 0⟩ := by rw [hP]; rcases hq with rfl | rfl <;> rfl
      refine ⟨_, hz, .inl rfl, ?_, ?_, fun _ => ?_⟩
      · show (if 0 = 1 then _ else _); rw [ite_eq_right (by decide), htop]; decide
      · rcases hq with rfl | rfl <;> decide +kernel
      · rcases hq with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide⟩
    owners := fun q o r h e => by obtain ⟨-, rfl⟩ := p1 h; cases e
    holders := fun i q y hi hy e => by
      rcases inner i ⟨hi, lt_of_getElem? hy⟩ with rfl | rfl <;> cases hy <;> cases e
    kids := fun r q hq h => by rw [hP] at h; exact absurd h none_
    order := fun q r t h => absurd h none_
    init := fun q hq _ => by rcases two q hq with rfl | rfl <;> decide +kernel
    deps := fun q hq => by
      have h₁ : (entry ready₂ 0 [2, 3]).D (id q) = [] := hD _
      have h₂ : flagged₀.s.D q = [] := by rcases two q hq with rfl | rfl <;> rfl
      rw [h₁, h₂]
      exact ⟨fun x => ⟨nofun, fun ⟨_, h, _⟩ => by cases h⟩, nofun⟩
    pins := fun q hq => by rcases two q hq with rfl | rfl <;> decide +kernel
    shut := fun b y hy ya hne => by
      rw [hA] at hy
      match b with
      | 0 => cases hy; exact ⟨nofun, by rw [htop]; decide, fun _ _ => nofun⟩
      | 1 => cases hy; exact ⟨nofun, by rw [htop]; decide, fun _ _ => nofun⟩
      | 2 => exact absurd rfl (hne 2 ⟨by decide, by decide⟩)
      | 3 => exact absurd rfl (hne 3 ⟨by decide, by decide⟩)
      | b + 4 => cases hy
    apart := fun r z hz hn => by
      rw [hP] at hz
      match r with
      | 0 => exact absurd rfl (hn 0 (by decide))
      | 1 => exact absurd rfl (hn 1 (by decide))
      | r + 2 => cases hz }

/-! ## The start (B1.6) -/

/-- The program of the statics alone, whose contents are ordinary: what the overlay of the atomic contents reads. -/
def plain₀ : Program Θf Empty := { statics := twoFlags, initV := signal.initObs, params := [], locals := [], entryEnv := fun _ => none, entry := .skip }

theorem flags_at {l v : Nat} (h : signal.initObs l = some v) : l = 0 ∧ v = 0 ∨ l = 1 ∧ v = 3 := by
  have h : (if l = 0 then some 0 else if l = 1 then some 3 else none) = some v := h
  split at h
  · rename_i e; cases h; exact .inl ⟨e, rfl⟩
  · split at h
    · rename_i e; cases h; exact .inr ⟨e, rfl⟩
    · cases h

theorem flags_low {l : Nat} (h : l < 2) : signal.initObs l ≠ none := by
  have : l = 0 ∨ l = 1 := by omega
  rcases this with rfl | rfl <;> exact nofun

theorem signal_formed : InitContract signal where
  disjoint := show DDSound (Θo Φ).ks.toK from fun _ _ h => h.elim
  statics := by decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt fun hl => (by decide : ∀ l < 2, ¬ ContentLeaf (Θo Φ) (SC.ofS3 (S3.init twoFlags)) l) l hl h⟩
  valid l v h := by cases h
  observed l := ⟨fun h => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
    have hl : l < 2 := by rcases flags_at hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    exact (by decide : ∀ l < 2, ObservedLeaf (Θo Φ) (SC.ofS3 (S3.init twoFlags)) l) l hl, fun h => flags_low h.2.1.lt⟩
  typed l v h := by show v < 100; rcases flags_at h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  holders a q h := absurd h (init_no_holder _ a q)

theorem plain_formed : InitContract plain₀ where
  disjoint := show DDSound Θf.ks.toK from fun _ _ h => h.elim
  statics := by decide
  sources l := ⟨fun h => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
    have hl : l < 2 := by rcases flags_at hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    exact (by decide : ∀ l < 2, ContentLeaf Θf (SC.ofS3 (S3.init twoFlags)) l) l hl, fun h => flags_low h.2.1.lt⟩
  valid l v h := by show v < 100; rcases flags_at h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  observed := And.left (plain_start (fun _ => rfl) fun l hl _ => (by decide : ∀ l < 2, Ordinary Θf l) l hl)
  typed := And.right (plain_start (fun _ => rfl) fun l hl _ => (by decide : ∀ l < 2, Ordinary Θf l) l hl)
  holders a q h := absurd h (init_no_holder _ a q)

/-- The declared contents are an overlay of the state of the start. -/
theorem start_overlay : Overlay Φ signal.initShared signal.initObs where
  same l hl := by
    cases h : signal.initObs l with
    | none => rfl
    | some v => rcases flags_at h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact absurd (by decide) hl
  mild l _ h := by rcases flags_at h with ⟨-, e⟩ | ⟨-, e⟩ <;> cases e
  stored := let ⟨⟨_, _, h⟩, _⟩ := init_contentInv plain_formed; h
  valid l v h := by rcases flags_at h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- What the preparation leaves: the two derived authorities, and an overlay of the contents. -/
theorem prepared {o₁ o₂ : Obs} {w₁ w₂ : Edge × Option LVal} {s₁ s₂ : Shared} (h₁ : Succ 0 (.bootDerive 0 [0] .observe : Demand (Θo Φ)) signal.initShared o₁ w₁ s₁) (h₂ : Succ 0 (.bootDerive 1 [1] .observe : Demand (Θo Φ)) s₁ o₂ w₂ s₂) :
    (s₁.S = ready ∧ s₁.L = ⟨[], []⟩) ∧ s₂.S = ready₂ ∧ s₂.L = ⟨[], []⟩ ∧ KInvCA s₂.S ∧ Sane Φ s₂ ∧ ∃ V, Overlay Φ s₂ V := by
  obtain ⟨⟨hk, hat, hst⟩, -⟩ := init_contentInv signal_formed
  have dd : DDSound (Θo Φ).ks.toK := fun _ _ h => h.elim
  obtain ⟨V₁, hV₁, -, hL₁⟩ := dry_step (F := Φ) (d := .bootDerive 0 [0] .observe) trivial start_overlay (fun _ _ _ e => by cases e) hk hat h₁
  have hk₁ := Quiet.succ_kernel dd hk h₁
  obtain ⟨hst₁, hat₁⟩ := storedInv_preserved hk hat hst h₁
  obtain ⟨V₂, hV₂, -, hL₂⟩ := dry_step (F := Φ) (d := .bootDerive 1 [1] .observe) trivial hV₁ (fun _ _ _ e => by cases e) hk₁ hat₁ h₂
  obtain ⟨hst₂, hat₂⟩ := storedInv_preserved hk₁ hat₁ hst₁ h₂
  have e₁ : s₁.S = ready := by rw [(kout_ok h₁.1 h₁.2.2.1).2.2.2]; rfl
  have e₂ : s₂.S = ready₂ := by rw [(kout_ok h₂.1 h₂.2.2.1).2.2.2]; show s₁.S.set (deriveEff (s₁.S.view 0) 1 [1] .observe) = _; rw [e₁]; rfl
  exact ⟨⟨e₁, hL₁⟩, e₂, hL₂.trans hL₁, Quiet.succ_kernel dd hk₁ h₂, ⟨hst₂, hat₂, hL₂.trans hL₁, valid_succ h₂ (valid_succ h₁ signal_formed.valid)⟩, V₂, hV₂⟩

variable {m : Mach} {ρ : Roster}

/-- **The state after the O6 of the entry is that of its data** (B1.6). -/
theorem flagged_starts {st₁ : Shared} (hS₁ : st₁.S = ready₂) (hL : st₁.L = ⟨[], []⟩) (hstored : StoredInv Θf st₁ ∧ HeldAtLeaf st₁.S) (hk : KInvCA st₁.S) (hm : ∀ l ∈ Φ, st₁.V l ≠ some 49) {o : Obs} {w : Edge × Option LVal} {st : Shared} (hx : Succ 0 (.bootEnter [2, 3] [] : Demand Θf) st₁ o w st) :
    Stands (front.flagging terms) (entryGround (Φ := Φ) terms ρ signal) plainSense front.flagged (fun _ => false) id ⟨signal.entryEnv, none, st⟩ := by
  have hA : st₁.S.A.length = 4 := by rw [hS₁]; decide +kernel
  have hPl : st₁.S.P = [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩] := by rw [hS₁]; decide +kernel
  have hzP : st₁.S.P.length = 2 := by rw [hPl]; rfl
  have hD₁ : ∀ r, st₁.S.D r = [] := fun r => by rw [hS₁]; rfl
  have hstk : st₁.S.stk 0 = [0] := by rw [hS₁]; decide +kernel
  have hnF : st₁.S.nF = 1 := by rw [hS₁]; decide +kernel
  have hs' : Succ 0 (.enter [2, 3] front.shape : Demand Θf) st₁ o (result st₁.S (.enter [2, 3] front.shape : Demand Θf) o) st := by
    obtain ⟨g₁, g₂, g₃, g₄, g₅, -⟩ := hx
    have hk' : opStepC Θf.ks.toK (.enter [2, 3] (front.shape.at st₁.S.P.length)) 0 st₁.S (.ok st.S) := g₃
    exact ⟨g₁, ⟨encap_of_no_entry hL (Guarded.ok_iff.1 hk').1, trivial⟩, hk', g₄, g₅, rfl⟩
  obtain ⟨hH, hV, hsk⟩ := Here.entered hs' (by rw [hS₁]; exact ready_fit) (by decide) nofun hk hL hstored (fun e => nomatch (show false = true from e)) ⟨by rw [hS₁]; decide +kernel, fun e => nomatch (show false = true from e)⟩ fun r _ x hx => by rw [hD₁] at hx; cases hx
  rw [hstk, hnF] at hsk
  have ho : ∀ n, onto id n n = id := fun n => funext fun i => by unfold onto; split <;> simp <;> omega
  have hH : Here front.flagged.p id id st 0 := by rw [hA, hzP] at hH; rw [show flagged₀.A.length = 4 from rfl, show flagged₀.P.length = 2 from rfl, ho, ho] at hH; exact hH
  have hS : st.S = enterEffC st₁.S 0 [2, 3] (front.shape.at st₁.S.P.length) := (kout_ok hs'.1 hs'.2.2.1).2.2.2
  have hD : ∀ r, st.S.D r = [] := fun r => by
    rw [hS]; show (if st₁.S.P.length ≤ r then _ else _) = _
    split
    · rfl
    · exact hD₁ r
  have hC : st.S.C.length = 1 := by rw [hS]; show (st₁.S.C.modify _ _).length = 1; rw [List.length_modify, hS₁]; decide +kernel
  have hbase : ∀ q < 2, st.S.P[q]? = some ⟨none, .frame 0, 0⟩ := fun q hq => by
    refine succ_framed (z := ⟨none, .frame 0, 0⟩) hs' ?_ rfl
    rw [hPl]
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> rfl
  have low : ∀ {k}, k < front.flagged.p.P.length → k < 2 := fun hk => hk
  refine ⟨rfl, ⟨fun _ _ => rfl, by decide⟩, ?_, fun k hk hlf => ?_, fun x => ?_, fun e he => ?_, fun _ _ => rfl, nofun, fun _ => ⟨hC, rfl⟩, fun l hl => ?_, fun _ i j hij _ => hij, ⟨Nat.zero_le _, fun q hq => ?_, fun l hl => ?_, nofun⟩⟩
  · rw [Pat.quit_none]
    refine ⟨hH, fun i y n hi hy ya hh => ?_, fun k hk _ => ⟨_, 0, hbase k (low hk), rfl⟩, fun o ho i hi => Nat.lt_of_lt_of_le ho hi.1, fun r _ _ => hD r, fun e => absurd (show false = true from e) nofun⟩
    have hi : 2 ≤ i := hi
    have hl : i < 4 := lt_of_getElem? hy
    have : i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl <;> cases hy <;> cases hh
  · rw [Pass.fills_at hk, Pass.content_free (E := fun _ => false) fun j kd _ _ e => (by cases e)]
    have hnone : front.flagged.V.getD k none = none := by rcases (show k = 0 ∨ k = 1 by have := low hk; omega) with rfl | rfl <;> rfl
    rw [hnone]
    show st.V k ≠ some 49
    rw [hV]
    exact hm k (by rcases (show k = 0 ∨ k = 1 by have := low hk; omega) with rfl | rfl <;> decide)
  · show Roles.look names x = (Roles.look names x).map _
    cases hlk : Roles.look names x with
    | none => rfl
    | some v =>
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hlk
      have := List.mem_of_find?_eq_some ht
      simp only [names, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> rfl
  · have he : e ∈ names := he
    simp only [names, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  · cases hl; exact hsk
  · exact ⟨_, hbase q (List.mem_range.1 hq), rfl⟩
  · show l < st.S.P.length
    have : ∃ z, st.S.P[l]? = some z := ⟨_, hbase l (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; omega)⟩
    obtain ⟨z, hz⟩ := this
    exact lt_of_getElem? hz

/-! ## The acceptance -/

theorem run_ends {A : Type} {o : Option A} {p : A → Prop} (h : OptP o p False) : ∃ x, o = some x ∧ p x := by
  cases o with
  | none => exact h.elim
  | some x => exact ⟨x, rfl, h⟩

/-- What is computed for the entry: its data are settled, its text is simple, and its execution on the data ends in data that its O7 can close. -/
theorem signal_settled : (front.flagging terms).settled front.flagged := by decide +kernel
theorem signal_simple : (front.flagging terms).simple (·.isNone) signal.entry = true ∧ planLit signal.entry = true := by decide +kernel
theorem signal_ends : ∃ O, (front.flagging terms).exec front.sheet.fuel false signal.entry [{ R := front.flagged }] = some O ∧ ∀ x ∈ O, x.1 = none ∧ x.2.R.closes := run_ends (by decide +kernel)

theorem signal_sited : signal.Sited := by
  have h₁ : signal.sigs 21 = some watch.sig := congrArg (Option.map Func.sig) (resolves (P := signal) (F := watch) rfl (by decide +kernel))
  have ops : ∀ {h : Head (Θo Φ) Empty} {x : Option Nat}, Sited signal.sigs (once h x) := .op .skip .skip
  refine ⟨series_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals first | exact ops | exact .launch h₁ (by decide) (by decide) (silent_sited rfl)
  · cases List.mem_singleton.1 hg; exact .seq ops ops

theorem signal_drawn : (front.flagging terms).Drawn signal.entry := ⟨by repeat' first | exact trivial | exact rfl | constructor, nofun⟩

/-- What holds before the `n`-th preparation: the contents of the start, and the authorities derived since. -/
def Ready : Nat → Point → Prop
  | 0, pt => pt.st = signal.initShared
  | 1, pt => ∃ o w, Succ 0 (.bootDerive 0 [0] .observe : Demand (Θo Φ)) signal.initShared o w pt.st
  | _ + 2, pt => ∃ s₁ o₁ w₁ o₂ w₂, Succ 0 (.bootDerive 0 [0] .observe : Demand (Θo Φ)) signal.initShared o₁ w₁ s₁ ∧ Succ 0 (.bootDerive 1 [1] .observe : Demand (Θo Φ)) s₁ o₂ w₂ pt.st

theorem Ready.calm : ∀ {n : Nat} {pt : Point}, Ready n pt → pt.st.S.C.length = 1
  | 0, pt, h => by rw [show pt.st = signal.initShared from h]; decide +kernel
  | 1, pt, ⟨_, _, h⟩ => by rw [show pt.st.S = ready by rw [(kout_ok h.1 h.2.2.1).2.2.2]; rfl]; decide +kernel
  | _ + 2, pt, ⟨_, _, _, _, _, h₁, h₂⟩ => by rw [(prepared h₁ h₂).2.1]; decide +kernel

/-- **The program is accepted with its concurrent terms** (B1.6; B1.7; B7.1), on both machines. -/
theorem signal_accepted (m : Mach) : SafeConcurrent (concert (Φ := Φ) terms) (fun ρ => Woven.weaving (entryWeave (Φ := Φ) terms m ρ)) (Ext.empty (Θo Φ)) m signal := by
  have hset := signal_settled
  have hsim := signal_simple
  obtain ⟨O, hO, hex⟩ := signal_ends
  have hT : ∀ ρ, Tends (entryWeave (Φ := Φ) terms m ρ) (front.flagging terms) (entryGround (Φ := Φ) terms ρ signal) plainSense := fun ρ => entry_tends (G := front.flagging terms) ⟨⟨fun _ => rfl, fun _ => rfl⟩, plainCodes_reads⟩ ⟨⟨fun _ h => h, rfl⟩, rfl, rfl, rfl, rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩
  refine Front.composed (G := front.flagging terms) watch_holds signal_formed signal_sited ⟨rfl, rfl⟩ ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩ hT hsim signal_drawn hO
    (fun ρ n => ⟨fun as l pt => as = [] ∧ l = [] ∧ Ready n pt, fun as l pt s' ⟨h₀, h₁, h₂⟩ hr => by rw [alone_rests h₂.calm hr]; exact ⟨h₀, h₁, h₂⟩⟩)
    (fun _ => ⟨rfl, rfl, rfl⟩) (fun ρ n src rg md h as l pt hp => ?_) (fun ρ as l pt hp => ?_) (fun ρ => ?_) ⟨nofun, nofun⟩
  · match n with
    | 0 =>
      cases h
      obtain ⟨has, hl, h₁⟩ := hp
      have h₁ : pt.st = signal.initShared := h₁
      rw [h₁]
      have hpre : DerivePre (signal.initShared.S.view 0) 0 [0] .observe := by decide +kernel
      exact ⟨⟨hpre, encap_of_no_entry rfl hpre, trivial⟩, fun o w st' hs => ⟨has, hl, o, w, hs⟩⟩
    | 1 =>
      cases h
      obtain ⟨has, hl, o₁, w₁, h₁⟩ := hp
      have e₁ : pt.st.S = ready := by rw [(kout_ok h₁.1 h₁.2.2.1).2.2.2]; rfl
      have hpre : DerivePre (pt.st.S.view 0) 1 [1] .observe := by rw [e₁]; decide +kernel
      exact ⟨⟨hpre, encap_of_no_entry h₁.2.2.2.2.1 hpre, trivial⟩, fun o w st' hs => ⟨has, hl, pt.st, o₁, w₁, o, w, h₁, hs⟩⟩
    | n + 2 => cases h
  · obtain ⟨rfl, rfl, s₁, o₁, w₁, o₂, w₂, h₁, h₂⟩ := hp
    obtain ⟨-, hS, hL, hk, hsa, V, hV⟩ := prepared h₁ h₂
    have hck : EnterCheck pt.st.S 0 [2, 3] := by rw [hS]; decide +kernel
    have hpre : EnterPreC pt.st.S 0 [2, 3] [] := (enter_checks hk (upward_ok (s := front.shape) nofun pt.st.S.P.length)).2 hck
    refine ⟨⟨hpre, encap_of_no_entry hL hpre, trivial⟩, fun o w st' hs => ?_⟩
    obtain ⟨V', hV', hsu, hL'⟩ := dry_step (F := Φ) (d := .bootEnter [2, 3] []) trivial hV (fun _ _ _ e => by cases e) hk hsa.held hs
    have hst := flagged_starts (ρ := ρ) (st₁ := pt.st.over V) hS rfl ⟨hV.stored, hsa.held⟩ hk hV.mild hsu
    have hsa' : Sane Φ st' := hsa.next hk hs (hL'.trans hL)
    exact ⟨⟨_, .head _, rfl, _, .refl, hset, _, _, V', hsa', hV', hst⟩, hsa'.lib⟩
  · show ∀ as l pt, _
    rintro as l pt ⟨R, hR, -, env₀, -, hp⟩
    exact Loom.quits (pt := { pt with env := env₀ }) plainCodes_reads ⟨rfl, _, _, _, rfl⟩ (hex _ (mem_leaving.1 hR)).2 hp

end Ern.Corpus.ControlFlow.Signalled
