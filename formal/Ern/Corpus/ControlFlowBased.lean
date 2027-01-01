import Ern.Corpus.ControlFlowUses

/-!
# Control flow corpus: programs on one global leaf (test module)

* `based`: a program with one global leaf, on which the boot derives a `Modify` authority that it yields to the entry, and an entry frame of `n + 1` leaves;
* `based_items`: what the entry holds after its O6;
* `based_accepted`: the acceptance of such a program, from the derivation of its entry and the verification of its functions.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Items

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet Facts

/-- One global leaf that contains `v`, an entry with the authority 1 on it, the authorities 2 to `n + 2` on its places 1 to `n + 1`, and the functions `fs`. -/
def based (v n : Nat) (env : Env) (p : Plan Θc Empty) (fs : List (Func Θc Empty)) : Program Θc Empty where
  statics := [((none, none, 0), true)]
  initV := fun l => if l = 0 then some v else none
  prep := [(0, [0], .modify)]
  params := [1]
  locals := List.replicate (n + 1) (none, 0)
  entryEnv := env
  entry := p
  funs := fs

section
variable {v n : Nat} {env : Env} {p : Plan Θc Empty} {fs : List (Func Θc Empty)}

/-- The states of the start. -/
def b₀ (v : Nat) : Shared := (based v 0 (fun _ => none) .skip []).initShared
def b₁ (v : Nat) : Shared := effect 0 (.bootDerive 0 [0] .modify : Demand Θc) .none (b₀ v)
def b₂ (v n : Nat) : Shared := effect 0 (.bootEnter [1] (List.replicate (n + 1) (none, 0)) : Demand Θc) .none (b₁ v)

theorem based_init (hv : v < 100) : InitContract (based v n env p fs) where
  disjoint := wΘ_dd _
  statics := by show StaticsOK [((none, none, 0), true)]; decide
  sources l := by
    show (if l = 0 then some v else none) ≠ none ↔ _
    constructor
    · intro h
      have hl : l = 0 := Decidable.byContradiction fun hn => h (ite_eq_right hn)
      subst hl
      have key : isLeaf (b₀ 0).S.P 0 ∧ (b₀ 0).S.flat.Usable 0 := by decide
      exact ⟨key.1, key.2, rfl, ordinary 0⟩
    · intro h
      have hl : l < 1 := h.2.1.lt
      rw [ite_eq_left (by omega)]; nofun
  valid l w h := by
    have h : (if l = 0 then some v else none) = some w := h
    split at h
    · cases h; exact hv
    · cases h
  observed := And.left (plain_start (fun _ => rfl) fun _ _ _ => ordinary _)
  typed := And.right (plain_start (fun _ => rfl) fun _ _ _ => ordinary _)
  holders a q h := absurd h (init_no_holder _ a q)

theorem b₀_calm (hv : v < 100) : Calm (b₀ v) := by
  refine ⟨(init_contentInv (based_init (n := 0) (env := fun _ => none) (p := .skip) (fs := []) hv)).1.kernel, rfl, fun j y hy => ?_, fun q pl hq => ?_, fun _ => rfl, rfl⟩
  · have : j < 1 := lt_of_getElem? hy
    obtain rfl : j = 0 := by omega
    cases hy; exact ⟨0, rfl⟩
  · have : q < 1 := lt_of_getElem? hq
    obtain rfl : q = 0 := by omega
    cases hq; exact ⟨0, rfl⟩

theorem based_succ {c : Nat} {d : Demand Θc} {st : Shared} (hl : Legal c d st) (he : Enabled d st) (hf : ¬ Fails c d st) (ho : Adm .raw d st .none) :
    Succ c d st .none (result st.S d .none) (effect c d .none st) := ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 hf _).2 rfl, rfl, rfl, rfl⟩

/-- The preparation is legal: the kernel does not read the content of the leaf. -/
theorem based_prep : Legal 0 (.bootDerive 0 [0] .modify : Demand Θc) (b₀ v) := by
  have hp : KPre 0 (.bootDerive 0 [0] .modify : Demand Θc) (b₀ 0) := by show DerivePre _ _ _ _; decide +kernel
  have hp : KPre 0 (.bootDerive 0 [0] .modify : Demand Θc) (b₀ v) := hp
  exact ⟨hp, encap_of_no_entry rfl hp, trivial⟩

theorem base_shape : region (b₁ 0).S 0 = [0] ∧ (b₁ 0).S.stk 0 ≠ [] := by decide

theorem b₁_calm (hv : v < 100) : Calm (b₁ v) := calm_step (wΘ_dd _) (b₀_calm hv) (based_succ (based_prep) trivial id ⟨rfl, trivial⟩) trivial

/-- A function whose frame is that of the entry: the places of a frame do not depend on who opens it. -/
def shell (n : Nat) : Func Θc Empty where
  name := 0
  sig := {}
  schema := { locals := (List.range n).map fun k => (k, leaf1) }
  body := .skip

/-- What the entry has after its O6 (B1.6): the global leaf with its content, and its own blank places. The hypotheses are checks on the number of places. -/
theorem based_items (hv : v < 100) (hF : (shell n).Formed) (hfr : (shell n).frame = List.replicate (n + 1) (none, 0)) (hlen : (shell n).parts.length = n + 1)
    (hpl : ∀ k < n + 1, (shell n).place k = k) {T : Nat → Prop} : Legal 0 (.bootEnter [1] (List.replicate (n + 1) (none, 0)) : Demand Θc) (b₁ v) ∧ Since Θc (b₁ v) 0 [1] T (b₂ v n) ∧
      (∀ k < n + 1, Item (b₂ v n) 1 ⟨2 + k, 1 + k, .modify, [], none⟩ ∧ Lodged (b₂ v n).S 1 (2 + k) (1 + k)) ∧ Item (b₂ v n) 1 ⟨1, 0, .modify, [], some v⟩ := by
  have hs := b₁_calm hv
  have hc : Cell (b₁ v).S 0 := base_shape.1
  have hr : (b₁ v).S.A[1]? = some ⟨.modify, some 0, [0], .frame 0, true⟩ := rfl
  have hi : Item (b₁ v) 0 ⟨1, 0, .modify, [], some v⟩ := by
    refine ⟨⟨⟨_, hr, rfl, rfl, rfl, .head _⟩, fun j z hz _ ho => ?_⟩, hc, rfl, rfl⟩
    have : j < 2 := lt_of_getElem? hz
    match j, this with
    | 0, _ => cases hz; cases ho
    | 1, _ => cases hz; cases ho
  have hck : EnterCheck (b₁ v).S 0 [1] := enter_check hs (f := 0) base_shape.2 rfl fun a ha => by
    rw [List.mem_singleton.1 ha]; exact ⟨_, 0, hr, rfl, rfl, rfl, fun _ => by decide⟩
  have hp : KPre 0 (.enter [1] (shell n).frame : Demand Θc) (b₁ v) := (enter_checks hs.kernel (hF.frame_shape _)).2 hck
  have hl : Legal 0 (.enter [1] (shell n).frame : Demand Θc) (b₁ v) := ⟨hp, encap_of_no_entry hs.lib hp, trivial⟩
  have hat : (shell n).frame.at (b₁ v).S.P.length = List.replicate (n + 1) (none, 0) := by rw [hfr]; simp [UnitShape.at]
  have he : effect 0 (.enter [1] (shell n).frame : Demand Θc) .none (b₁ v) = b₂ v n := by
    show (⟨enterEffC _ _ _ ((shell n).frame.at (b₁ v).S.P.length), _, _⟩ : Shared) = _
    rw [hat]; rfl
  have hsu := based_succ hl trivial id ⟨rfl, trivial⟩
  rw [he] at hsu
  obtain ⟨g₁, g₂, g₃⟩ := enters (T := T) hF hfr hlen hpl hs hsu
  have hp' : KPre 0 (.bootEnter [1] (List.replicate (n + 1) (none, 0)) : Demand Θc) (b₁ v) := by
    show EnterPreC _ _ _ _
    rw [← hat]; exact hp
  exact ⟨⟨hp', encap_of_no_entry hs.lib hp', trivial⟩, g₁, g₂, g₃ 0 _ hi rfl (.head _)⟩

/-- **The acceptance of such a program** (B1.7, B4.3), whatever the stops `W` that its entry permits; `tops` permits none. -/
theorem based_accepted {m : Mach} {pacts : Nat → Option (Pact Θc Empty)} {W : List (Layer Θc Empty) → Halt → Prop} {A C : Point → Prop} (hv : v < 100) (hsi : (based v n env p fs).Sited)
    (hver : ∀ f K, pacts f = some K → ∃ F, (based v n env p fs).resolve f = some F ∧ Verified { pacts := pacts, rely := fun _ s s' => s' = s } (Ext.empty Θc) m K F)
    (hent : Legal 0 (.bootEnter [1] (List.replicate (n + 1) (none, 0)) : Demand Θc) (b₁ v)) (hA : A ⟨env, none, b₂ v n⟩)
    (hj : Derives (domOf pacts (· = []) (fun _ => True) W fun _ _ _ _ => True) (Ext.empty Θc) m 0 A (.run p) (one C) []) (hC : ∀ pt, C pt → ∃ T, Since Θc (b₁ v) 0 [1] T pt.st) :
    SafeAccepted (domOf pacts (· = []) (fun _ => True) W fun _ _ _ _ => True) (Ext.empty Θc) m (based v n env p fs) := by
  refine ⟨based_init hv, hsi, hver, nofun, ⟨fun k pt => pt = ⟨fun _ => none, none, if k = 0 then b₀ v else b₁ v⟩, A, C, one C, [],
    ⟨⟨rfl, rfl⟩, fun n pt st' h hr => (by have hr : st' = pt.st := hr; subst hr; exact h), ?_, ?_, ?_⟩, hj, fun _ h => by cases h; rfl, fun _ => rfl, settled_nil _⟩, nofun, nofun⟩
  · rintro k src rg md hn pt ⟨-, rfl⟩
    cases k with
    | zero =>
      cases hn
      refine ⟨based_prep, fun o w st' hs => ⟨rfl, ?_⟩⟩
      have ho : o = .none := hs.1
      subst ho
      obtain ⟨-, -, -, rfl⟩ := succ_effect hs
      rfl
    | succ k => cases hn
  · rintro pt ⟨-, rfl⟩
    refine ⟨hent, fun o w st' hs => ⟨rfl, ?_⟩⟩
    have ho : o = .none := hs.1
    subst ho
    obtain ⟨-, -, -, rfl⟩ := succ_effect hs
    exact hA
  · rintro pt ⟨-, hp⟩
    obtain ⟨T, hsi⟩ := hC pt hp
    exact since_exit_legal (b₁_calm hv) hsi (by
      intro q hq j z hz _ ho
      rw [List.mem_singleton.1 hq] at ho
      have : j < 2 := lt_of_getElem? hz
      match j, this with
      | 0, _ => cases hz; cases ho
      | 1, _ => cases hz; cases ho) base_shape.2 (fun _ h => h.elim) fun _ => trivial

/-- The resolution of a name among two functions. -/
theorem based_resolve {F G : Func Θc Empty} (hF : F.name = 1) (hG : G.name = 2) (fF : F.Formed) (fG : G.Formed) :
    (based v n env p [F, G]).resolve 1 = some F ∧ (based v n env p [F, G]).resolve 2 = some G := by
  have h₁ : ((based v n env p [F, G]).funs.filter fun g => decide (g.name = 1)) = [F] := by simp [based, hF, hG]
  have h₂ : ((based v n env p [F, G]).funs.filter fun g => decide (g.name = 2)) = [G] := by simp [based, hF, hG]
  unfold Program.resolve
  rw [h₁, h₂]
  exact ⟨ite_eq_left fF, ite_eq_left fG⟩

end

end Ern.Corpus.ControlFlow.Items
