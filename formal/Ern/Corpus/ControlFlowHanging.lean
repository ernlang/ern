import Ern.Corpus.ControlFlowGlobal

/-!
# Control flow corpus: a permitted effect on a prefix without a return (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.13.3 and B4.3, on both machines.

* `hanging`: a function that writes 5 through a right that it has, then does not end; `hanging_verified`: it is verified against `sets`, whose relation on the prefixes permits the write. The relation on the returns says nothing here: no return is reached;
* `hanging_accepted`: the program that calls it is accepted. Contrast: `hanging_silent` (`ControlFlowSilent`), where the interface does not permit the effect;
* `completion_undecided`: the declaration of completion is not refuted by the judgment, nor established by it: `sets` promises none, and a finite prefix proves no divergence (B4.3; B6.13.3).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Items

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet Facts

section
variable {pacts : Nat → Option (Pact Θc Empty)} {e : Engaged Θc Empty} {m : Mach} {c : Nat}

/-- A loop whose body does nothing has no exit: any fact holds after it (B1.7, row Repetition). -/
theorem d_hang {A B : Point → Prop} : Derives (uses pacts e) (Ext.empty Θc) m c A (.run (.loop .skip)) (one B) [] :=
  .loop (kept A) d_skip (fun B' hB => by cases hB; exact .refl _) fun w B' hB => by cases hB

end

/-- `setter`, which does not return. -/
def hanging : Func Θc Empty where
  name := 2
  sig := global
  schema := { implicit := [10] }
  body := .seq (op1 (.write (.var 10) (num 5))) (.loop .skip)

theorem hanging_codes {st₀ : Shared} {c b G : Nat} {u : Option Nat} {m : Mach} (hG : Had st₀ c b G u) : Derives (uses pacts₂ (use₂ c b G st₀)) (Ext.empty Θc) m c (G₀ st₀ c b G u)
    (.run (hanging.code st₀.S.A.length st₀.S.P.length ⟨[], [(b, G)], none⟩)) (one (G₃ st₀ c b G)) [] := by
  refine d_seq (d_seq (G_provider hG 0 rfl) d_skip) (d_block (d_seq (B := G₃ st₀ c b G) (u_op (Rs := []) during₂ fun pt ⟨h10, hsi, hi⟩ => ?_) d_hang))
  have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
  have hreq : (Head.write (.var 10) (num 5) : Head Θc Empty).request pt.env = some (.core (.write b G [5])) := by simp [Head.request, Opd.eval, h10, LVal.desig?, LVal.data?]
  have hact : ∀ l < st₀.S.P.length, ActsOn pt.st.S (.write b G [5] : Demand Θc) l → l = G := fun l _ ha => hi.cell.mem.1 ha
  refine ⟨_, hreq, hi.write rfl rfl hsi.calm hsi.top hf (by decide), hact, nofun, fun o w st' _ hs => ?_⟩
  obtain ⟨rfl, hi'⟩ := hi.written hsi.calm hs
  exact ⟨rfl, since_step (wΘ_dd _) hG.owed.calm.quiet hsi hs trivial hact nofun nofun, hi'.leaf⟩

/-- **A write that the contract permits, on a prefix that does not return** (B6.13.3). -/
theorem hanging_verified (m : Mach) : Verified table₂ (Ext.empty Θc) m sets hanging :=
  global_verified rfl (by decide) rfl rfl rfl (.seq (.op .skip .skip) (.loop .skip)) (fun _ _ _ _ => rfl) hanging_codes

/-- The verification holds with a promise of completion as without one: it does not decide it. -/
theorem completion_undecided (m : Mach) : sets.eligible.completes = false ∧ ∀ b, Verified table₂ (Ext.empty Θc) m { sets with eligible := { completes := b } } hanging :=
  ⟨rfl, fun _ => verified_eligible (hanging_verified m) _⟩

def hung : Program Θc Empty := based 1 0 (fun x => if x = 10 then some (.desig 1 0) else none) transmits [relay, hanging]

theorem hanging_accepted (m : Mach) : SafeAccepted (tops pacts₂) (Ext.empty Θc) m hung := by
  obtain ⟨r₁, r₂⟩ := based_resolve (v := 1) (n := 0) (env := fun x => if x = 10 then some (.desig 1 0) else none) (p := transmits) (F := relay) (G := hanging) rfl rfl (by decide) (by decide)
  have s₁ : hung.sigs 1 = some global := by show Option.map _ (hung.resolve 1) = _; rw [show hung.resolve 1 = _ from r₁]; rfl
  have s₂ : hung.sigs 2 = some global := by show Option.map _ (hung.resolve 2) = _; rw [show hung.resolve 2 = _ from r₂]; rfl
  obtain ⟨g₁, g₂, -, g₄⟩ := based_items (v := 1) (n := 0) (T := (· = 0)) (by decide) (by decide) rfl rfl (by decide)
  refine based_accepted (A := H₀) (C := H₅) (by decide) ⟨?_, fun F hF => ?_⟩ (fun f K hK => ?_) g₁ ⟨rfl, g₂, g₄⟩ transmits_derived fun pt hp => ⟨_, hp⟩
  · exact .seq (.site (s := { passes with fn := 1 }) (g := global) s₁ (by decide) (by decide) nofun) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.cond .trap .skip)))
  · rcases List.mem_cons.1 hF with rfl | hF
    · exact .site (s := passes) (g := global) s₂ (by decide) (by decide) nofun
    · rw [List.mem_singleton.1 hF]; exact .seq (.op .skip .skip) (.loop .skip)
  · unfold pacts₂ at hK
    split at hK
    · cases hK
      rcases ‹f = 1 ∨ f = 2› with rfl | rfl
      · exact ⟨relay, r₁, relay_verified m⟩
      · exact ⟨hanging, r₂, hanging_verified m⟩
    · cases hK

end Ern.Corpus.ControlFlow.Items
