import Ern.Corpus.ControlFlowTogether
import Ern.Corpus.ControlFlowArguments
import Ern.Corpus.ControlFlowPlay
import Ern.Corpus.ControlFlowGlobal

/-!
# Control flow corpus: undeclared requirements and effects (test module)

The direct part of CF-T44 and B4-T17 (B4.8, "A hidden global requirement, unreported surviving authority or hidden duty invalidates substitution"):

* `requirement_hidden`: a function that needs a global access has no verification against a contract that does not declare it;
* `consuming_accepted`: a caller that consumes the result of a call, then relies on what the contract says of another place, is accepted for each function verified against the contract;
* `sly_violates`, `sly_unverified`: a function that delivers the promised result, and leaves another content in the place that it modifies, violates the contract. The consumption of the result hides nothing;
* `honest_accepted`: the twin.

The effect on a prefix without return is `spill_unverified`, and the declared access `global_accepted`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Items

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet Facts

/-- **An undeclared global requirement** (CF-T44, B4-T17): the signature of a verified function is the public one, so `setter`, which needs an access to the global leaf, is verified against no contract
that omits it, whatever the table. -/
theorem requirement_hidden {T : Table Θc Empty} {m : Mach} {K : Pact Θc Empty} (hK : K.sig.implicit = []) : ¬ Verified T (Ext.empty Θc) m K setter := fun h => by
  have := congrArg Sig.implicit h.sig
  rw [hK] at this; cases this

/-! ## A caller that consumes the result -/

/-- The entry of `together` up to the call; then the result moves to the place 1, the global leaf is read, and the entry stops by `trap` if it contains less than 8. -/
def consumes : Plan Θc Empty :=
  .seq (op1 (.write (.var 1) (num 8))) (.seq (outer.plan blends) (.seq (op1 (.transfer (.var 3) (.var 1))) (.seq (op1 (.readV (.var 0)) (some 60))
    (.seq (op1 (.pure (.below 8) [.var 60]) (some 61)) (.cond (.var 61) .trap .skip)))))

def consuming (F : Func Θc Empty) : Program Θc Empty := based 1 2 deskEnv consumes [F, gives]

def C₁₃ (pt : Point) : Prop := Desk [] [] [] [] (some 5) (some 5) none (some 8) pt
def C₁₄ (pt : Point) : Prop := pt.env 60 = some (.data [8]) ∧ Since Θc (b₁ 1) 0 [1] (· = 0) pt.st

section
variable {m : Mach}

theorem c13 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₁₂ (.run (op1 (.transfer (.var 3) (.var 1)))) (one C₁₃) [] := by
  refine t_op fun pt hd => ?_
  obtain ⟨htop, hf⟩ := hd.mem
  have hs := hd.since.calm
  have he : pt.env 3 = some (.desig 4 3) := (hd.names 3 (by decide)).trans rfl
  have he' : pt.env 1 = some (.desig 2 1) := (hd.names 1 (by decide)).trans rfl
  have hreq : (Head.transfer (.var 3) (.var 1) : Head Θc Empty).request pt.env = some (.core (.transfer 4 3 2 1)) := by simp [Head.request, Opd.eval, he, he', LVal.desig?]
  refine ⟨_, hreq, hd.iD.move hd.iX rfl rfl rfl rfl hs htop hf rfl rfl, fun o w st' _ hsu => ?_⟩
  obtain ⟨rfl, g₁, g₂⟩ := hd.iD.moved hd.iX hs rfl (by decide) hsu
  have ac : ∀ l, ActsOn pt.st.S (.transfer 4 3 2 1 : Demand Θc) l → l = 3 ∨ l = 1 := fun l ha => ha.imp hd.iD.cell.mem.1 hd.iX.cell.mem.1
  exact ⟨rfl, hd.act hsu trivial (fun ha => by have := ac _ ha; omega) nofun nofun (fun _ _ => rfl) (.inr fun _ => g₂) (.inl ⟨nofun, fun ha => (by have := ac _ ha; omega), rfl, rfl⟩)
    (.inr fun _ => g₁) (.inl ⟨nofun, rfl, rfl⟩)⟩

theorem c14 : Derives (tops pacts₃) (Ext.empty Θc) m 0 C₁₃ (.run (op1 (.readV (.var 0)) (some 60))) (one C₁₄) [] := by
  refine t_op fun pt hd => ?_
  obtain ⟨htop, hf⟩ := hd.mem
  have he : pt.env 0 = some (.desig 1 0) := (hd.names 0 (by decide)).trans rfl
  have hreq : (Head.readV (.var 0) : Head Θc Empty).request pt.env = some (.core (.readV 1 0)) := by simp [Head.request, Opd.eval, he, LVal.desig?]
  refine ⟨_, hreq, hd.iY.read rfl hd.since.calm htop hf rfl (by decide), fun o w st' ho hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := hd.iY.seen rfl ho hs
  exact ⟨rfl, rfl, hd.since⟩

theorem c15 : Derives (tops pacts₃) (Ext.empty Θc) m 0 C₁₄ (.run (op1 (.pure (.below 8) [.var 60]) (some 61))) (one D₁₄) [] := by
  refine t_op fun pt ⟨h60, hsi⟩ => ?_
  have hreq : (Head.pure (.below 8) [.var 60] : Head Θc Empty).request pt.env = some (.core (.pure (.below 8) [.data [8]])) := by simp [Head.request, evalAll, Opd.eval, h60]
  refine ⟨_, hreq, legal_of_check hsi.calm.lib ⟨by decide, by decide, projects_data⟩, fun o w st' _ hs => ?_⟩
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  exact ⟨rfl, rfl, hsi⟩

theorem consumes_derived : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₀ (.run consumes) (one D₁₅) [] :=
  d_seq o1 (d_seq (d_seq d_skip (d_seq o2 (d_seq (d_seq (d_seq d_skip (d_seq o3 o4)) o5) (d_seq d_skip (d_seq o6 (d_seq d_skip (d_seq o7 (d_seq o8 (d_seq o9 (d_seq o10 (d_seq o11 o12)))))))))))
    (d_seq c13 (d_seq c14 (d_seq c15 (d_cond (A₁ := fun _ => False) (A₂ := D₁₅) (fun pt hp => ⟨false, by simp [testOf, Opd.eval, hp.1, LVal.one?], hp.2⟩)
      (.conseq (fun _ _ h => h) (.trap (Out := one D₁₅) (kept _) fun _ _ h => h.2.elim) (.refl _) fun _ h => h) d_skip)))))

/-- **The caller is accepted with every function that is verified against `mixing`** (B4.3): it excludes its `trap` by the content that the contract promises for the global leaf, which the function modifies. -/
theorem consuming_accepted {F : Func Θc Empty} (hn : F.name = 1) (hV : Verified table₃ (Ext.empty Θc) m mixing F) : SafeAccepted (tops pacts₃) (Ext.empty Θc) m (consuming F) := by
  obtain ⟨r₁, r₂⟩ := based_resolve (v := 1) (n := 2) (env := deskEnv) (p := consumes) (F := F) (G := gives) hn rfl hV.formed (by decide)
  have s₁ : (consuming F).sigs 1 = some blends := by show Option.map _ ((consuming F).resolve 1) = _; rw [show (consuming F).resolve 1 = _ from r₁]; exact congrArg some hV.sig
  have s₂ : (consuming F).sigs 2 = some produces := by show Option.map _ ((consuming F).resolve 2) = _; rw [show (consuming F).resolve 2 = _ from r₂]; rfl
  obtain ⟨g₁, g₂, g₃, g₄⟩ := based_items (v := 1) (n := 2) (T := (· = 0)) (by decide) (by decide) rfl rfl (by decide)
  refine based_accepted (A := D₀) (C := D₁₅) (by decide) ⟨?_, fun G hG => ?_⟩ (fun f K hK => ?_) g₁
    ⟨fun _ _ => rfl, g₂, (g₃ 0 (by decide)).1, (g₃ 1 (by decide)).1, (g₃ 2 (by decide)).1, g₄⟩ consumes_derived fun pt hp => ⟨_, hp⟩
  · refine .seq (.op .skip .skip) (.seq (.site (s := outer) (g := blends) s₁ outer_formed (by decide) fun w hw => ?_) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.cond .trap .skip)))))
    have hw : w ∈ outer.args := hw
    unfold outer at hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact .skip
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact .seq (.site (s := inner) (g := produces) s₂ (by decide) (by decide) nofun) (.op .skip .skip)
      · rw [List.mem_singleton.1 hw]; exact .skip
  · rcases List.mem_cons.1 hG with rfl | hG
    · refine hV.sited.mono fun f g hg => ?_
      by_cases h₁ : f = 1
      · subst f; cases hg; exact s₁
      · by_cases h₂ : f = 2
        · subst f; cases hg; exact s₂
        · rw [show Table.sigs table₃ f = none by simp [Table.sigs, pacts₃, h₁, h₂]] at hg; cases hg
    · rw [List.mem_singleton.1 hG]; exact .op .skip .skip
  · unfold pacts₃ at hK
    split at hK
    · cases hK; subst f; exact ⟨F, r₁, hV⟩
    · split at hK
      · cases hK; subst f; exact ⟨gives, r₂, gives_verified m⟩
      · cases hK

end

/-- The twin: `mixes` declares what it does, and the caller is accepted with it. -/
theorem honest_accepted (m : Mach) : SafeAccepted (tops pacts₃) (Ext.empty Θc) m (consuming mixes) := consuming_accepted rfl (mixes_verified m)

/-- The same signature and the same result: it writes 5 in the place that it modifies, where the contract promises the moved content. -/
def sly : Func Θc Empty := { mixes with body := .seq (op1 (.readV (.var 20)) (some 30)) (.seq (op1 (.write (.var 22) (num 5))) (.seq (op1 (.readV (.var 21)) (some 31)) (op1 (.write (.var 23) (.var 31))))) }

/-- **The violation, on an execution** (CF-T44, B4-T17): each request is legal; the caller has received the promised result, 5, and has consumed it: it is in the place 1. The global leaf contains 5 and not
8, and the caller is at its `trap`. -/
theorem sly_violates (m : Mach) : ∃ h σ, Run (Step (consuming sly) (Ext.empty Θc) m) (.running (consuming sly).init) h (.running σ) ∧ Calls.AtTrap σ ∧ σ.st.V 1 = some 5 ∧ σ.st.S.I 3 = .moved ∧
    σ.st.V 0 = some 5 := by
  have key : (playing (consuming sly) m 0 93 (consuming sly).init).map (fun σ => decide (Calls.AtTrap σ ∧ σ.st.V 1 = some 5 ∧ σ.st.S.I 3 = .moved ∧ σ.st.V 0 = some 5)) = some true := by
    cases m <;> decide +kernel
  obtain ⟨σ, hσ, h⟩ := Option.map_eq_some_iff.1 key
  obtain ⟨h', hr⟩ := playing_run hσ
  exact ⟨h', σ, hr, of_decide_eq_true h⟩

/-- **So this function has no verification against the contract**: with one, the caller would be accepted, and it would not reach its `trap`. -/
theorem sly_unverified (m : Mach) : ¬ Verified table₃ (Ext.empty Θc) m mixing sly := by
  intro hV
  obtain ⟨h, σ, hr, ht, -⟩ := sly_violates m
  unfold Calls.AtTrap at ht
  cases hq : σ.Q 0 with
  | none => rw [hq] at ht; exact ht
  | some q =>
    rw [hq] at ht
    obtain ⟨hph, hc⟩ := ht
    have hcur : q.cur = .run .trap := by
      split at hc
      · assumption
      · exact hc.elim
    obtain ⟨-, -, -, -, -, -, -, -, L, hL⟩ := accepted_stop (consuming_accepted rfl hV) hr (accepted_unlaunched (consuming_accepted rfl hV) (fun _ => rfl) hr) (.trap hq (by rw [hph]; trivial) hcur)
    exact hL

end Ern.Corpus.ControlFlow.Items
