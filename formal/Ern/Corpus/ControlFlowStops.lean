import Ern.Corpus.ControlFlowBased
import Ern.Corpus.ControlFlowPlay

/-!
# Control flow corpus: a permitted stop in a call (test module)

* `quits`: a function that stops by `trap`; `quitting`: its contract, which permits this stop on a prefix without effect on the caller, and promises nothing else;
* `quit_accepted`: a caller that permits a stop is accepted with it;
* `quit_stops`: the execution stops in the open call, and the stop is one that the contract and the entry permit (`accepted_stop`). There is no delivery and no O7;
* `quit_refused`: against a contract that permits no stop, the same function has no verification.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Items

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet Facts

/-- No parameter and no result. -/
def bare : Sig := {}

def quits : Func Θc Empty where
  name := 1
  sig := bare
  body := .trap

/-- **A contract that permits a stop** (B4.3, "Prefix effects"; B1-D01), if `may`: at the stop, no operation of the activation has acted on an old leaf. After a return, which no implementation has to reach,
the state of the caller is as before. -/
def quitting (may : Bool) : Pact Θc Empty where
  sig := bare
  Param := Unit
  pre _ _ t st := t = ⟨[], [], none⟩ ∧ Calm st
  during _ _ _ st h := Within st.S.P.length (fun _ => False) h
  halts _ _ _ st h _ := may = true ∧ Within st.S.P.length (fun _ => False) h
  post _ c _ st _ _ st' := Settled Θc st c [] (fun _ => False) st'

def pacts₅ (may : Bool) (f : Nat) : Option (Pact Θc Empty) := if f = 1 then some (quitting may) else none
abbrev table₅ (may : Bool) : Table Θc Empty := { pacts := pacts₅ may, rely := fun _ s s' => s' = s }

/-- The domain of an entry that permits a stop, if `may`. -/
abbrev stopping (may : Bool) : Dom Θc Empty := domOf (pacts₅ may) (· = []) (fun _ => True) (fun _ _ => may = true) fun _ _ _ _ => True

section
variable {st₀ : Shared} {c : Nat} {m : Mach}

abbrev use₅' (may : Bool) (c : Nat) (st₀ : Shared) : Engaged Θc Empty := ⟨quitting may, (), c, ⟨[], [], none⟩, st₀⟩

def T₁ (st₀ : Shared) (c : Nat) (pt : Point) : Prop := Since Θc st₀ c [] (fun _ => False) pt.st
def T₀ (st₀ : Shared) (c : Nat) (pt : Point) : Prop := T₁ st₀ c pt ∧ Item pt.st st₀.S.nF ⟨st₀.S.A.length + 0, st₀.S.P.length + 0, .modify, [], none⟩

theorem quits_codes (h₀ : Calm st₀) : Derives (uses (pacts₅ true) (use₅' true c st₀)) (Ext.empty Θc) m c (T₀ st₀ c)
    (.run (quits.code st₀.S.A.length st₀.S.P.length ⟨[], [], none⟩)) (one fun _ => False) [] := by
  refine d_seq (d_seq (B := T₁ st₀ c) (u_op (T := fun _ => False) (Rs := []) (fun _ => .rfl) fun pt ⟨hsi, hp⟩ => ?_) d_skip)
    (d_block (.conseq (.refl _) (.trap (Out := one fun _ => False) (kept (T₁ st₀ c)) ?_) (.refl _) fun _ h => h))
  · have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
    have hact : ∀ l < st₀.S.P.length, ActsOn pt.st.S (.write st₀.S.A.length st₀.S.P.length [0] : Demand Θc) l → False := fun l hl ha => by have := hp.cell.mem.1 ha; simp only at this; omega
    refine ⟨_, rfl, hp.write rfl rfl hsi.calm hsi.top hf (by decide), hact, nofun, fun o w st' _ hs => ?_⟩
    obtain ⟨rfl, -⟩ := hp.written hsi.calm hs
    exact ⟨rfl, since_step (wΘ_dd _) h₀.quiet hsi hs trivial hact nofun nofun⟩
  · rintro L pt ⟨⟨h, rfl, hh⟩, -⟩ h' hm
    cases List.mem_singleton.1 hm; exact ⟨rfl, hh⟩

/-- **`quits` is verified against the contract that permits its stop** (B4.3). -/
theorem quits_verified (m : Mach) : Verified (table₅ true) (Ext.empty Θc) m (quitting true) quits := by
  refine ⟨rfl, by decide, .trap, nofun, fun c lam t st had hpre _ hk => ?_⟩
  obtain ⟨rfl, hcalm⟩ := hpre
  refine ⟨uses (pacts₅ true) (use₅' true c st), T₀ st c, one fun _ => False, [], ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => h, quits_codes hcalm, settled_nil _, fun _ => rfl, fun o w st' _ hs => ?_, ?_,
    fun L h hm hd => hd h hm, fun L h hm hd => hd h hm, fun _ _ _ _ ht => absurd ht (Crew.mayTrap_bare fun _ => rfl), fun d hd k Rs pt hg => hg d hd, fun B hB h pt hp _ => ?_⟩
  · replace hs : Succ c (.enter [] quits.frame : Demand Θc) st o w st' := hs
    obtain ⟨g₁, g₂, -⟩ := enters (T := fun _ => False) (F := quits) (by decide) (n := 1) rfl rfl (by decide) hcalm hs
    exact ⟨⟨_, rfl, Within.snoc .nil fun _ _ ha => ha.elim⟩, g₁, (g₂ 0 (by decide)).1⟩
  · rintro B L pt ⟨⟨h, rfl, hh⟩, -⟩ h' hm
    cases List.mem_singleton.1 hm; exact hh
  · cases hB; exact hp.2.elim

end

/-- The entry calls `quits`, and does nothing else. -/
def quitSite : Site Θc Empty := { fn := 1 }
def quit : Program Θc Empty := based 1 0 (fun _ => none) (quitSite.plan bare) [quits]

def W₀ (pt : Point) : Prop := Since Θc (b₁ 1) 0 [1] (· = 0) pt.st

theorem quit_derived (m : Mach) (may : Bool) : Derives (stopping may) (Ext.empty Θc) m 0 W₀ (.run (quitSite.plan bare)) (one W₀) [] := by
  refine d_seq d_skip (.call (K := quitting may) (B := W₀) (kept _) (kept _) rfl rfl fun _ => ⟨?_, fun s => ⟨[], fun _ _ _ => trivial⟩⟩)
  rintro L pt ⟨rfl, hsi⟩
  have hsi : Since Θc (b₁ 1) 0 [1] (· = 0) pt.st := hsi
  have hs := hsi.calm
  refine ⟨⟨[], [], none⟩, rfl, ⟨_, rfl, rfl, trivial⟩, ⟨⟨.refl _, nofun, rfl, rfl⟩, nofun, nofun, ?_, fun s hp => encap_of_no_entry hs.lib hp⟩, (), ⟨rfl, hs⟩, fun _ _ _ _ => trivial, fun h hi => hi.1, fun i h st' _ hp _ _ => ⟨rfl, ?_⟩⟩
  · exact enter_check (ps := []) hs (by rw [hsi.stack]; nofun) hsi.top nofun
  · exact since_call (b₁_calm (v := 1) (by decide)).quiet hsi hp nofun fun _ _ h => h.elim

/-- **The caller is accepted** (B1.7, B4.3): it permits a stop, so it can call a function whose contract permits one. -/
theorem quit_accepted (m : Mach) (may : Bool) {F : Func Θc Empty} (hn : F.name = 1) (hV : Verified (table₅ may) (Ext.empty Θc) m (quitting may) F) :
    SafeAccepted (stopping may) (Ext.empty Θc) m (based 1 0 (fun _ => none) (quitSite.plan bare) [F]) := by
  have r₁ : (based 1 0 (fun _ => none) (quitSite.plan bare) [F]).resolve 1 = some F := by
    unfold Program.resolve
    rw [show ((based 1 0 (fun _ => none) (quitSite.plan bare) [F]).funs.filter fun g => decide (g.name = 1)) = [F] by simp [based, hn]]
    exact ite_eq_left hV.formed
  have s₁ : (based 1 0 (fun _ => none) (quitSite.plan bare) [F]).sigs 1 = some bare := by show Option.map _ (Program.resolve _ 1) = _; rw [r₁]; exact congrArg some hV.sig
  obtain ⟨g₁, g₂, -, -⟩ := based_items (v := 1) (n := 0) (T := (· = 0)) (by decide) (by decide) rfl rfl (by decide)
  refine based_accepted (A := W₀) (C := W₀) (by decide) ⟨.site (s := quitSite) (g := bare) s₁ (by decide) (by decide) nofun, fun G hG => ?_⟩ (fun f K hK => ?_) g₁ g₂ (quit_derived m may) fun pt hp => ⟨_, hp⟩
  · rw [List.mem_singleton.1 hG]
    refine hV.sited.mono fun f g hg => ?_
    by_cases hf : f = 1
    · subst f; cases hg; exact s₁
    · rw [show Table.sigs (table₅ may) f = none by simp [Table.sigs, pacts₅, hf]] at hg; cases hg
  · unfold pacts₅ at hK
    split at hK
    · cases hK; subst f; exact ⟨F, r₁, hV⟩
    · cases hK

/-- The control of context 0 is at a `trap` of the entry phase, with one open call. -/
def InCall (σ : Config (Ctl Θc Empty)) : Prop := OptP (σ.Q 0) (fun q => q.phase = .entry ∧ q.calls = [2] ∧ (match q.cur with | .run .trap => True | _ => False)) False

instance (σ : Config (Ctl Θc Empty)) : Decidable (InCall σ) := by
  unfold InCall
  cases σ.Q 0 with
  | none => exact isFalse id
  | some q => exact (by unfold OptP; exact instDecidableAnd (dq := instDecidableAnd (dq := by split <;> infer_instance)))

theorem quit_reaches (m : Mach) : ∃ h σ q, Run (Step quit (Ext.empty Θc) m) (.running quit.init) h (.running σ) ∧ σ.Q 0 = some q ∧ q.calls = [2] ∧
    Step quit (Ext.empty Θc) m σ (.trap 0) (.stopped σ) := by
  have key : (playing quit m 0 11 quit.init).map (fun σ => decide (InCall σ)) = some true := by cases m <;> decide +kernel
  obtain ⟨σ, hσ, h⟩ := Option.map_eq_some_iff.1 key
  obtain ⟨h', hr⟩ := playing_run hσ
  have h := of_decide_eq_true h
  unfold InCall at h
  cases hq : σ.Q 0 with
  | none => rw [hq] at h; exact h.elim
  | some q =>
    rw [hq] at h
    obtain ⟨hp, hc, ht⟩ := h
    have hcur : q.cur = .run .trap := by
      split at ht
      · assumption
      · exact ht.elim
    exact ⟨h', σ, q, hr, hq, hc, .trap hq (by rw [hp]; trivial) hcur⟩

/-- **A stop inside a call, permitted by its contract** (B4.3, B1-D01; B4-O19): the accepted program stops while the call is open, without delivery nor O7. The open invocation has the contract `quitting`,
which permits this stop on the actual history, and the entry permits it too. The conclusions of `accepted_stop` hold here with an invocation, and with contracts whose stops are not empty. -/
theorem quit_stops (m : Mach) : ∃ h σ, Run (Step quit (Ext.empty Θc) m) (.running quit.init) h (.running σ) ∧ Step quit (Ext.empty Θc) m σ (.trap 0) (.stopped σ) ∧
    ∃ (x : OpenCall Θc) (os : List (OpenCall Θc)) (h₁ : _) (q : _), Modular (table₅ true) quit 0 (records h₁ σ.st) σ q (x :: os) ∧ x.1.pact = quitting true ∧ x.1.Halts x.2 .trap ∧ (stopping true).stops [] .trap := by
  obtain ⟨h, σ, q, hr, hq, hc, hs⟩ := quit_reaches m
  obtain ⟨h₀, h₁, q', os, -, hq', hm, hx, -⟩ := accepted_stop (quit_accepted m true rfl (quits_verified m)) hr (accepted_unlaunched (quit_accepted m true rfl (quits_verified m)) (fun _ => rfl) hr) hs
  cases Option.some.inj (hq.symm.trans hq')
  have hfr := hm.frames
  rw [hc] at hfr
  match os, hfr, hm, hx with
  | x :: os, _, hm, hx =>
    refine ⟨h, σ, hr, hs, x, os, h₁, q, hm, ?_, hx x (.head _), rfl⟩
    have hn := hm.contracts
    match framesOf q.kont, hn with
    | I :: _, hn =>
      have : pacts₅ true I.fn = some x.1.pact := hn.1.2.1
      unfold pacts₅ at this
      split at this
      · exact (Option.some.inj this).symm
      · cases this

/-- **The classification is not empty of content** (B4.3): against the contract that permits no stop, the same function has no verification. -/
theorem quit_refused (m : Mach) : ¬ Verified (table₅ false) (Ext.empty Θc) m (quitting false) quits := fun hV => by
  obtain ⟨h, σ, q, hr, -, -, hs⟩ := quit_reaches m
  obtain ⟨-, -, -, -, -, -, -, -, L, hL⟩ := accepted_stop (quit_accepted m false rfl hV) hr (accepted_unlaunched (quit_accepted m false rfl hV) (fun _ => rfl) hr) hs
  cases hL

end Ern.Corpus.ControlFlow.Items
