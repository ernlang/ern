import Ern.ControlFlow.Sequential
import Ern.Corpus.ControlFlowPaths
import Ern.Corpus.ControlFlowEndings

/-!
# Control flow corpus: the programs that no contract makes acceptable (test module)

An accepted program reaches each O7 of a call with what its contract owes (`accepted_relinquished`, `accepted_covered`). An execution that reaches this O7 without it refutes the acceptance, whatever the table of the contracts and the
domain of the facts are:

* `sweep`: one pass over the operations of context 0 alone, with a value that it accumulates; `sinceEnter`: what the history shows since the O6 that has opened the frame `g`;
* `unpaid_refused`: the receiver of an `end self` function keeps a duty that no operation has discharged (B5.6.4);
* `retained_refused`: a place of the caller has a new dependence, and the contract of the function declares none (B4.7.2; B6.9.4).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Refused

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

/-- The O6 that opens the frame `g`. -/
def isEnter (g : Nat) (r : Rec (capΘ at4 sat ends) Empty) : Bool := match r.act with
  | .op _ (.core (.enter _ _)) _ _ _ => decide (r.pre.S.nF = g)
  | _ => false

/-- What a history shows since the O6 that opens the frame `g`: the state before it, and the records from it on. Two such O6 give nothing. -/
abbrev Since (at4 : List Nat) (sat : Sat) (ends : EndPoint → EndPart → Boundary → Prop) := Option (Option (Shared × List (Rec (capΘ at4 sat ends) Empty)))

def sinceEnter (g : Nat) (b : Since at4 sat ends) (r : Rec (capΘ at4 sat ends) Empty) : Since at4 sat ends := match b with
  | none => if isEnter g r then some (some (r.pre, [r])) else none
  | some none => some none
  | some (some (st, l)) => if isEnter g r then some none else some (some (st, l ++ [r]))

theorem since_lost {g : Nat} : ∀ l : List (Rec (capΘ at4 sat ends) Empty), l.foldl (sinceEnter g) (some none) = some none
  | [] => rfl
  | _ :: l => since_lost l

theorem since_after {g : Nat} : ∀ (l : List (Rec (capΘ at4 sat ends) Empty)) {st st' : Shared} {l₀ l' : List (Rec (capΘ at4 sat ends) Empty)}, l.foldl (sinceEnter g) (some (some (st, l₀))) = some (some (st', l')) → st' = st ∧ l' = l₀ ++ l
  | [], _, _, _, _, h => by cases h; exact ⟨rfl, (List.append_nil _).symm⟩
  | r :: l, st, st', l₀, l', h => by
    rw [List.foldl_cons, show sinceEnter g (some (some (st, l₀))) r = if isEnter g r then some none else some (some (st, l₀ ++ [r])) from rfl] at h
    split at h
    · rw [since_lost] at h; cases h
    · obtain ⟨h₁, h₂⟩ := since_after l h
      exact ⟨h₁, by rw [h₂, List.append_assoc]; rfl⟩

theorem since_split {g : Nat} : ∀ (rs : List (Rec (capΘ at4 sat ends) Empty)) {x : Rec (capΘ at4 sat ends) Empty} {rs' l : List (Rec (capΘ at4 sat ends) Empty)} {st : Shared}, isEnter g x = true →
    (rs ++ x :: rs').foldl (sinceEnter g) none = some (some (st, l)) → x.pre = st ∧ l = x :: rs'
  | [], x, rs', l, st, hx, h => by
    rw [List.nil_append, List.foldl_cons, show sinceEnter g none x = some (some (x.pre, [x])) from ite_eq_left hx] at h
    obtain ⟨h₁, h₂⟩ := since_after rs' h
    exact ⟨h₁.symm, h₂⟩
  | r :: rs, x, rs', l, st, hx, h => by
    rw [List.cons_append, List.foldl_cons] at h
    by_cases hr : isEnter g r = true
    · exfalso
      rw [show sinceEnter g none r = some (some (r.pre, [r])) from ite_eq_left hr, List.foldl_append, List.foldl_cons] at h
      have opened : ∀ (l : List (Rec (capΘ at4 sat ends) Empty)) (b : Option (Shared × List (Rec (capΘ at4 sat ends) Empty))), ∃ b', l.foldl (sinceEnter g) (some b) = some b' := by
        intro l
        induction l with
        | nil => exact fun b => ⟨b, rfl⟩
        | cons y l ih =>
          intro b
          cases b with
          | none => exact ih none
          | some b =>
            obtain ⟨s, l₁⟩ := b
            rw [List.foldl_cons, show sinceEnter g (some (some (s, l₁))) y = if isEnter g y then some none else some (some (s, l₁ ++ [y])) from rfl]
            split <;> exact ih _
      obtain ⟨b, hb⟩ := opened rs (some (r.pre, [r]))
      rw [hb] at h
      cases b with
      | none => rw [show sinceEnter g (some none) x = some none from rfl, since_lost] at h; cases h
      | some b => rw [show sinceEnter g (some (some b)) x = some none from ite_eq_left hx, since_lost] at h; cases h
    · rw [show sinceEnter g none r = none from ite_eq_right hr] at h
      exact since_split rs hx h

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

/-- One pass of `n` transitions of context 0 alone, for the machine with typed observations, with the answers `a`: `f` folded on the records, and the last configuration (`walk`). -/
def sweep {β : Type} (P : Program (capΘ at4 sat ends) Empty) (f : β → Rec (capΘ at4 sat ends) Empty → β) : Nat → List Bool → Config (Ctl (capΘ at4 sat ends) Empty) → β → Option (β × Config (Ctl (capΘ at4 sat ends) Empty))
  | 0, _, σ, b => some (b, σ)
  | n + 1, a, σ, b => if Ready P .typed 0 (foresee P σ a).1 σ then
      force (advance P 0 (foresee P σ a).1 σ).2.st fun st => sweep P f n (foresee P σ a).2 ⟨(advance P 0 (foresee P σ a).1 σ).2.Q, st⟩ (f b ⟨(advance P 0 (foresee P σ a).1 σ).1, σ.st, st⟩)
    else none

theorem sweep_spec {β : Type} {P : Program (capΘ at4 sat ends) Empty} {f : β → Rec (capΘ at4 sat ends) Empty → β} : ∀ {n : Nat} {a : List Bool} {σ σ' : Config (Ctl (capΘ at4 sat ends) Empty)} {b b' : β}, sweep P f n a σ b = some (b', σ') →
    Runs P .typed σ (Paths.schedule P n a σ) ∧ after P σ (Paths.schedule P n a σ) = σ' ∧ b' = (records (trace P σ (Paths.schedule P n a σ)) σ'.st).foldl f b
  | 0, a, σ, σ', b, b', h => by cases h; exact ⟨trivial, rfl, rfl⟩
  | n + 1, a, σ, σ', b, b', h => by
    unfold sweep at h
    split at h
    · rename_i hr
      rw [Force.eq] at h
      obtain ⟨h₁, h₂, h₃⟩ := sweep_spec h
      refine ⟨⟨hr, h₁⟩, h₂, ?_⟩
      rw [h₃]
      show _ = (records ((σ, _) :: trace P _ _) σ'.st).foldl f b
      cases n with
      | zero => cases h₂; rfl
      | succ n => rfl
    · cases h

/-! ## The O7 of a call -/

/-- `n` transitions of context 0 with the answers `a` reach a configuration whose next transition is the O7 of the function `f`, opened in the frame `g` with the authorities `xs`; `k` holds of the state before the O6, of the records from it on, and of the state after this O7. -/
def leaving (P : Program (capΘ at4 sat ends) Empty) (f g n : Nat) (a : List Bool) (xs : List Nat) (k : Shared → List (Rec (capΘ at4 sat ends) Empty) → Shared → Bool) : Bool := match sweep P (sinceEnter g) n a P.init none with
  | some (some (some (st, l)), σ) => decide (Ready P .typed 0 .none σ) && (match (advance P 0 .none σ).1 with
      | .op 0 (.core .exit) _ _ _ => true
      | _ => false) &&
    (match σ.Q 0 with
      | some q => (match q.kont with
        | .frame I :: _ => decide (I.fn = f ∧ I.frame = g ∧ I.ceded = xs)
        | _ => false) && decide (q.phase = .entry)
      | none => false) && force (advance P 0 .none σ).2.st fun st' => k st l st'
  | _ => false

/-- The execution that `leaving` finds, on both machines. -/
theorem leaving_run {P : Program (capΘ at4 sat ends) Empty} {f g n : Nat} {a : List Bool} {xs : List Nat} {k : Shared → List (Rec (capΘ at4 sat ends) Empty) → Shared → Bool} (h : leaving P f g n a xs k = true) (m : Mach) :
    ∃ (hs : List (Config (Ctl (capΘ at4 sat ends) Empty) × Act (capΘ at4 sat ends) Empty)) (σ σ' : Config (Ctl (capΘ at4 sat ends) Empty)) (o : Obs) (ls : List Label) (fr : Option Nat) (q : Ctl (capΘ at4 sat ends) Empty) (I : Invocation) (ks : List (Kont (capΘ at4 sat ends) Empty))
      (st : Shared) (l : List (Rec (capΘ at4 sat ends) Empty)), Run (Step P (Ext.empty _) m) (.running P.init) hs (.running σ) ∧ Step P (Ext.empty _) m σ (.op 0 (.core .exit) o ls fr) (.running σ') ∧ σ.Q 0 = some q ∧ q.phase = .entry ∧ q.kont = .frame I :: ks ∧
      I.fn = f ∧ I.frame = g ∧ I.ceded = xs ∧ (records hs σ.st).foldl (sinceEnter g) none = some (some (st, l)) ∧ k st l σ'.st = true := by
  unfold leaving at h
  split at h
  case h_2 => cases h
  rename_i st l σ hw
  obtain ⟨h₁, h₂, h₃⟩ := sweep_spec hw
  have hr := runs_run (runs_any m h₁)
  rw [h₂] at hr
  rw [Force.eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hrd, hex⟩, hq⟩, hk⟩ := h
  have hst := advance_step (ready_any hrd m)
  generalize (advance P 0 .none σ).1 = act at hst hex
  generalize (advance P 0 .none σ).2 = σ' at hst hk
  split at hex
  case h_2 => cases hex
  rename_i o ls fr
  cases hq₀ : σ.Q 0 with
  | none => rw [hq₀] at hq; cases hq
  | some q =>
    rw [hq₀] at hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨hk', hph⟩ := hq
    split at hk'
    case h_2 => cases hk'
    rename_i I ks hk₀
    obtain ⟨h₄, h₅, h₆⟩ := of_decide_eq_true hk'
    exact ⟨_, σ, σ', o, ls, fr, q, I, ks, st, l, hr, hst, hq₀, hph, hk₀, h₄, h₅, h₆, h₃.symm, hk⟩

/-- The table of an accepted program gives a contract to each function that its execution has entered (B4.3). -/
theorem entered_pact {Θ : Contracts} {P : Program Θ Empty} {m : Mach} {D : Dom Θ Empty} (hS : SafeAccepted D (Ext.empty Θ) m P) {hs : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) hs (.running σ)) (hone : Unlaunched hs) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hph : q.phase = .entry) {I : Invocation} {ks : List (Kont Θ Empty)} (hk : q.kont = .frame I :: ks) : ∃ K, D.pacts I.fn = some K := by
  obtain ⟨h₀, h₁, os, -, hm, -⟩ := accepted_calls hS hr hone hq (by rw [hph]; trivial)
  have hn := hm.contracts
  rw [hk] at hn
  match os, hn with
  | y :: _, hn => exact ⟨_, hn.1.2.1⟩

/-! ## A duty that nothing discharges -/

/-- The only place whose leaves are those of the authority `x` is `p`. -/
def onlyPlace (st : Shared) (x p : Nat) : Bool := match st.S.A[x]? with
  | some y => (List.range st.S.P.length).all fun r => !(y.footprint.all (fun l => decide (l ∈ region st.S r)) && (region st.S r).all fun l => decide (l ∈ y.footprint)) || decide (r = p)
  | none => false

/-- The receiver `p`, received by the authority `x`, bears a duty before the O6, and this duty has no course on the operations of the call (`Course`; B5.6.4). -/
def unpaid (due : Shared → Nat → Bool) (x p : Nat) (st : Shared) (l : List (Rec (capΘ at4 sat ends) Empty)) (_ : Shared) : Bool :=
  bearing due st p && decide (p < st.S.P.length) && onlyPlace st x p && decide (course due emptied ((l.filter (·.ownOp 0)).map .bare) p = none)

/-- **A program that ends a call of an `end self` function whose receiver keeps an undischarged duty is not accepted**, for any contracts and any domain of facts (B5.6.4: "Mutation is not proof of discharge"; B2.3.2). The contracts
of the resources are fixed for the whole program: neither a contract of the function nor a fact can declare that this operation discharges the duty. -/
theorem unpaid_refused {P : Program (capΘ at4 sat ends) Empty} {due : Shared → Nat → Bool} (hdue : ∀ st r, Owing (capΘ at4 sat ends) st r ↔ due st r = true) {f g n x p : Nat} {a : List Bool} {F : Func (capΘ at4 sat ends) Empty} {s : UnitShape}
    (hF : P.resolve f = some F) (hs : F.sig = { params := [⟨.move, s⟩], endSelf := true }) (h : leaving P f g n a [x] (unpaid due x p) = true) (m : Mach) (D : Dom (capΘ at4 sat ends) Empty) (hbars : P.Bars false true := by decide) :
    ¬ SafeAccepted D (Ext.empty _) m P := by
  intro hS
  obtain ⟨hst, σ, σ', o, ls, fr, q, I, ks, st, l, hr, hex, hq, hph, hk, hfn, hfg, hced, hl, hu⟩ := leaving_run h m
  simp only [unpaid, Bool.and_eq_true, decide_eq_true_eq] at hu
  obtain ⟨⟨⟨hb, hp⟩, hx⟩, hcourse⟩ := hu
  obtain ⟨K, hK⟩ := entered_pact hS hr (hbars.unlaunched hr) hq hph hk
  have hsig : K.sig = F.sig := by
    obtain ⟨G, hG, hV⟩ := hS.verified _ _ (hfn ▸ hK)
    cases hF.symm.trans hG; exact hV.sig.symm
  obtain ⟨lam, t, st₀, past, r, i, hnF, hc, hadm, ⟨G, o₀, st₁, rs, rs', hrs, hpast⟩, hrec, -, -, hR⟩ := accepted_relinquished hS hr (hbars.unlaunched hr) hex hq hk hK (by rw [hsig, hs])
  -- the O6 of the frame `g` is that of this invocation
  have hrs' := hrs
  rw [hrs] at hl
  obtain ⟨e, rfl⟩ := since_split rs (x := Rec.of 0 (.enter (t.ceded G.sig) G.frame) o₀ st₀ st₁) (decide_eq_true (hnF.trans hfg)) hl
  obtain rfl : st₀ = st := e
  -- the receiver
  rw [hsig, hs] at hadm hc hR
  rw [hced] at hc
  unfold Entering.receiver at hrec
  obtain ⟨⟨x', r'⟩, hd, rfl⟩ := Option.map_eq_some_iff.1 hrec
  obtain ⟨⟨i₀, v⟩, hfind, hv⟩ := Option.bind_eq_some_iff.1 hd
  have hi₀ : i₀ = 0 := by have := List.find?_some hfind; exact of_decide_eq_true this
  subst hi₀
  have hmem := List.mem_of_find?_eq_some hfind
  have hbind : (⟨x', r', .modify, some s⟩ : ReborrowBinding) ∈ t.bindings { params := [⟨.move, s⟩], endSelf := true } := by
    unfold Entering.bindings
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hmem, ?_⟩))
    simp only at hv
    simp [Passing.yielded, hv]
  have hx' : x' = x := by
    have : x' ∈ t.ceded { params := [⟨.move, s⟩], endSelf := true } := by
      unfold Entering.ceded
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨_, hmem, ?_⟩))
      simp only at hv
      simp [Sig.yields, hv]
    rw [hc] at this; exact List.mem_singleton.1 this
  subst hx'
  obtain ⟨⟨ls', ⟨y, hy, -, -, -, -, yl⟩, hls⟩, hlt, -⟩ := hadm.bindings _ hbind
  unfold onlyPlace at hx
  rw [hy] at hx
  have hr' : r' = p := by
    have := List.all_eq_true.1 hx r' (List.mem_range.2 hlt)
    have e₁ : (y.footprint.all fun l => decide (l ∈ region st₀.S r')) = true := List.all_eq_true.2 fun l hl => decide_eq_true ((hls l).1 (yl ▸ hl))
    have e₂ : ((region st₀.S r').all fun l => decide (l ∈ y.footprint)) = true := List.all_eq_true.2 fun l hl => decide_eq_true (yl ▸ (hls l).2 hl)
    rw [e₁, e₂] at this
    exact of_decide_eq_true this
  subst hr'
  -- no course
  have hnew : ∀ y ∈ past ++ [Rec.of 0 .exit o σ.st σ'.st], ∀ e, ¬ y.Creates e := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · refine (records_genuine hr (c := 0) y ?_).2.2 (hbars.unlaunched hr)
      show y ∈ records hst σ.st
      rw [hrs']; rw [hpast] at hy
      exact List.mem_append_right _ (List.mem_filter.1 hy).1
    · cases List.mem_singleton.1 hy; exact fun _ => nofun
  refine loss_refused (.inl ⟨hp, .inl rfl⟩) ((bearing_iff due hdue).1 hb) (fun o hcr => ?_) (fun _ _ => Handed.none hnew) hR
  have := course_complete due emptied hdue emptied_iff hcr
  rw [List.map_append, hpast] at this
  unfold course at this hcourse
  rw [List.foldl_append, hcourse] at this
  cases this

/-! ## A dependence that nothing declares -/

/-- After the O7 the part `r` of the surviving place `q` bears the dependence `x`, which `r` did not bear before the O6 (B4.7.2). -/
def retained (due : Shared → Nat → Bool) (q r : Nat) (x : Dependence) (st : Shared) (_ : List (Rec (capΘ at4 sat ends) Empty)) (st' : Shared) : Bool :=
  decide (q < st.S.P.length ∧ st'.S.flat.Usable q ∧ Belongs st'.S q r ∧ x ∈ ownDeps due st' r) && !(decide (Belongs st.S q r) && sameDep due st st' r x)

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
/-- `sameDep` evaluates `SameDep`. -/
theorem sameDep_iff {due : Shared → Nat → Bool} (hdue : ∀ st r, Owing (capΘ at4 sat ends) st r ↔ due st r = true) {st st' : Shared} {r : Nat} {x : Dependence} : sameDep due st st' r x = true ↔ SameDep (capΘ at4 sat ends) st st' r x := by
  cases x with
  | anchor x => simp only [sameDep, List.any_eq_true, decide_eq_true_eq]; rfl
  | _ => exact decide_eq_true_iff.trans (mem_ownDeps due hdue)

/-- **A program where a place of the caller has a new dependence, although the contract of the function declares none, is not accepted** (B4.7.2, "Each outcome's bound must cover actual dependencies"; B6.9.4; S1 §64, §79). -/
theorem retained_refused {P : Program (capΘ at4 sat ends) Empty} {due : Shared → Nat → Bool} (hdue : ∀ st r, Owing (capΘ at4 sat ends) st r ↔ due st r = true) {f g n q r : Nat} {xs : List Nat} {a : List Bool} {x : Dependence}
    (h : leaving P f g n a xs (retained due q r x) = true) (m : Mach) (D : Dom (capΘ at4 sat ends) Empty) (hD : ∀ K ∈ D.pacts f, ∀ i lam c t st s y, ¬ K.bound i lam c t st s y) (hb : P.Bars false true := by decide) : ¬ SafeAccepted D (Ext.empty _) m P := by
  intro hS
  obtain ⟨hst, σ, σ', o, ls, fr, q₀, I, ks, st, l, hr, hex, hq, hph, hk, hfn, hfg, -, hl, hu⟩ := leaving_run h m
  simp only [retained, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hu
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := hu
  obtain ⟨K, hK⟩ := entered_pact hS hr (hb.unlaunched hr) hq hph hk
  obtain ⟨lam, t, st₀, hnF, -, -, ⟨G, o₀, st₁, rs, rs', hrs⟩, i, -, hcov⟩ := accepted_covered hS hr (hb.unlaunched hr) hex hq hk hK
  rw [hrs] at hl
  obtain ⟨e, -⟩ := since_split rs (x := Rec.of 0 (.enter (t.ceded G.sig) G.frame) o₀ st₀ st₁) (decide_eq_true (hnF.trans hfg)) hl
  obtain rfl : st₀ = st := e
  rcases hcov.place q r x ⟨h₁, h₂⟩ h₃ ((mem_ownDeps due hdue).1 h₄) with ⟨g₁, g₂⟩ | ⟨_, -, -, _, -, hb⟩
  · rw [decide_eq_true g₁, (sameDep_iff hdue).2 g₂] at h₅; cases h₅
  · exact hD K (hfn ▸ hK) _ _ _ _ _ _ _ hb

end

end Ern.Corpus.ControlFlow.Refused
