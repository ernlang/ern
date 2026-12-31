import Ern.Corpus.ControlFlowUnits
import Ern.Corpus.ControlFlowRejoined

/-!
# Control flow corpus: an accepted program where one step reads two atomic units (test module)

`Units.paired`: `p.a = 5; p.b = 6; p`, where the two parts are `Atomic` leaves (B1.4.6–8; B8.3; B8.4; S2 C31, C36, C42).

* `Here.behold`: the ordinary read of an aggregate with `Atomic` leaves is legal under the exclusive right;
* `paired_accepted`: the program is accepted, on both machines, whatever this read observes.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Units

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Woven

/-! ## The read of an aggregate with `Atomic` leaves, under an exclusive right -/

section
variable {Φ : List Nat} {p : Pat} {α π : Nat → Nat} {st : Shared} {c : Nat} {V : Content} {i q : Nat}

/-- Each leaf of the place `q` is initialized, readable through `i`, and exclusive to the frame (S1 §66; S2 C42). -/
def _root_.Ern.Corpus.ControlFlow.Roles.Pat.beholds (p : Pat) (i q : Nat) : Prop := (p.Inner i ∧ q < p.P.length ∧ p.s.Usable q ∧ p.s.ExercisableAt i .observe ∧ p.s.ExercisableAt i .modify) ∧
  (∀ k ∈ footprint p.P q, k < p.P.length ∧ p.s.Usable k ∧ isLeaf p.P k ∧ effective p.s i k = some .modify ∧ p.s.I k = .init) ∧ ∀ b < p.A.length, (p.s.ExercisableAt b .observe → p.ext ≤ b) ∧ (p.s.ExercisableAt b .modify → p.ext ≤ b)

instance (p : Pat) (i q : Nat) : Decidable (p.beholds i q) := by unfold Pat.beholds; infer_instance

/-- **The read of an aggregate whose leaves can be `Atomic`** (B1.4.6–8; S1 §66; S2 C36, C42): it is legal under the exclusive right. -/
theorem _root_.Ern.Corpus.ControlFlow.Roles.Here.behold (h : Here p α π (st.over V) c) (hV : Overlay Φ st V) (hL : st.L = ⟨[], []⟩) (hp : p.beholds i q) : Legal c (.readV (α i) (π q) : Demand (Θo Φ)) st := by
  obtain ⟨⟨hi, hq, hu, he, he'⟩, hk, hin⟩ := hp
  have hf := h.fit
  have hkr : KInvCA st.S := h.kernel
  have hreg : ∀ {l}, l ∈ region st.S (π q) → ∃ k ∈ footprint p.P q, π k = l := fun hl => (hf.region (q := q) h.kernel hq).1 hl
  have hu' : st.S.flat.Usable (π q) := hf.usable h.live hu
  have hleg : Legal c (.readV (α i) (π q) : Demand Θf) (st.over V) := by
    refine read_ok h.kernel h.lib h.live hu' (hf.exercised h.kernel he hi.1 (in_ext fun b hb => (hin b hb).1)) (fun l hl => ?_) (fun l hl => ?_) fun l hl => ?_ <;> obtain ⟨k, hkm, rfl⟩ := hreg hl <;> obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hk k hkm
    · rw [hf.eff_own h.kernel he hi h₁, h₄]; nofun
    · exact (hf.init k h₁ h₃).trans h₅
    · have hcl : ContentLeaf Θf st.S (π k) := ⟨(hf.leaf h₁).2 h₃, hf.usable h.live h₂, (hf.init k h₁ h₃).trans h₅, ordinaryF _⟩
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((hV.stored.vInvO (π k)).2 hcl)
      exact ⟨v, hv, hV.valid _ v hv⟩
  have hpre : KPre c (.readV (α i) (π q) : Demand (Θo Φ)) st := hleg.1
  have nosync : ∀ {l}, (Θo Φ).ks.SharedDiscipline l ≠ some .synchronized := fun {l} h => by
    have h : (if l ∈ Φ then some (Discipline.atomic 4 4) else none) = some .synchronized := h
    split at h <;> cases h
  refine ⟨hpre, encap_of_no_entry hL hpre, hu', fun l _ h => absurd h nosync, fun l hl _ => ?_, fun l hl ho => ?_⟩
  · obtain ⟨k, hkm, rfl⟩ := hreg hl
    obtain ⟨h₁, -, -, h₄, -⟩ := hk k hkm
    exact ⟨hf.exercised h.kernel he' hi.1 (in_ext fun b hb => (hin b hb).2), (hf.eff_own h.kernel he hi h₁).trans h₄⟩
  · obtain ⟨-, -, -, -, hv⟩ := hleg.2
    rw [← hV.same l (ordinary_iff.1 ho)]
    exact hv l hl (ordinaryF l)

end

/-! ## The acceptance of `paired` -/

/-- The data of the entry: its frame, with the aggregate and its two parts. -/
def front : Front where
  shape := [(none, 0), (some 0, 0), (some 0, 0)]
  names := [(3, .desig 0 0), (1, .desig 0 1), (2, .desig 0 2)]
  sheet := {}

/-- What is fixed for the entry. -/
def loom : Loom Φ := front.loom []

/-- The data after the write of `a`, and after the write of `b`. -/
def once₁ : List Branch := (eachOne (loom.pose · (.write (.var 1) (datum 5)) none) [{ R := front.woven }]).getD []
def once₂ : List Branch := (eachOne (loom.pose · (.write (.var 2) (datum 6)) none) once₁).getD []

/-- The two writes, on the data. -/
theorem poses : eachOne (loom.pose · (.write (.var 1) (datum 5)) none) [{ R := front.woven }] = some once₁ ∧ eachOne (loom.pose · (.write (.var 2) (datum 6)) none) once₁ = some once₂ := by decide +kernel

/-- What the data of the read have: the aggregate is the role 0 of the pattern, exclusive to the entry; no context has been created; and the end is legal. -/
theorem beheld : ∀ c ∈ once₂, (Roles.look c.R.env 3 = some (.desig 0 0) ∧ c.R.kids = [] ∧ c.fog = [] ∧ c.R.closes) ∧ ∀ E ∈ c.R.endings, (c.R.p.quit E).beholds 0 0 := by decide +kernel

/-- What is computed for the start. -/
theorem front_settled : (Upward front.shape ∧ paired.locals = front.shape.at 0 ∧ (∀ e ∈ front.names, inside (tops front.shape).length e.2 = true ∧ plainLit e.2 = true) ∧ ∀ l ∈ Φ, l < front.shape.length) ∧ loom.settled front.woven ∧ ∀ k < front.woven.p.P.length, front.woven.p.s.pframe k = some 1 := by
  unfold Upward; decide +kernel

theorem paired_formed : InitContract paired := init_of rfl fun _ => rfl

theorem paired_sited : paired.Sited := by
  have ops : ∀ {h : Head (Θo Φ) Empty} {x : Option Nat}, Sited paired.sigs (once h x) := .op .skip .skip
  refine ⟨series_sited fun p hp => ?_, nofun⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ops

section
variable {m : Mach} {ρ : Roster}

/-- What is fixed for the entry: no function is called, and no task is launched. -/
abbrev weave (m : Mach) (ρ : Roster) : Weave (Θo Φ) := manned (Φ := Φ) (fun _ _ => none) [] m [] ρ

theorem tends : Tends (weave m ρ) loom (entryGround (Φ := Φ) [] ρ paired) (entrySense paired.plain) := Front.tends (E := front) (acts := []) rfl

/-- The facts that the data `Cs` are. -/
abbrev facts (Cs : List Branch) : Guise (weave m ρ) := loom.facts (entryGround (Φ := Φ) [] ρ paired) (entrySense paired.plain) tends Cs

/-- After the read, the name of its result is of no use: the facts are those of the data before it, whatever this name has. -/
def after : Guise (weave m ρ) where
  holds as l pt := ∃ env, (facts (m := m) (ρ := ρ) once₂).holds as l { pt with env := env }
  steady _ l pt s' := fun ⟨env, h⟩ hr => ⟨env, (facts once₂).steady _ l { pt with env := env } s' h hr⟩

/-- **The read of the two units, in the entry** (S2 C36, C42): it is legal, and nothing changes but the name of its result. -/
theorem read_poses : Poses (weave m ρ) m (facts once₂) (.readV (.var 3)) (some 9) after := by
  rintro as l pt ho ⟨c, hc, e₀, env₀, hv, hset, E, α, V, hsa, hV, hst⟩
  obtain ⟨⟨hlk, hkids, hfog, -⟩, hbh⟩ := beheld c hc
  have hH := hst.among.here
  have hα : α 0 = 0 := (hst.lits.1 0 (by decide +kernel)).trans ((entrySense_same (P := paired.plain) rfl).1 0)
  have hq : (entrySense paired.plain).q 0 = 0 := (entrySense_same (P := paired.plain) rfl).2 0
  have hleg : Legal 0 (.readV (α 0) ((entrySense paired.plain).q 0) : Demand (Θo Φ)) pt.st := hH.behold hV hsa.lib (hbh E hst.ending)
  have he : env₀ 3 = some (.desig (α 0) ((entrySense paired.plain).q 0)) := by
    have := hst.env 3; rw [hlk] at this; exact this
  refine ⟨.readV (α 0) ((entrySense paired.plain).q 0), ?_, hleg, trivial, fun o w st' ha hs => ?_⟩
  · show ((pt.env 3).bind LVal.desig?).map _ = _
    rw [hv.1 3 _ he]; rfl
  · have hs' : st' = pt.st := by
      obtain ⟨S₁, V₁, L₁⟩ := st'
      cases (show S₁ = _ from (kout_ok hs.1 hs.2.2.1).2.2.2); cases (show V₁ = _ from hs.2.2.2.1); cases (show L₁ = _ from hs.2.2.2.2.1); rfl
    have hw : w = result pt.st.S (.readV (α 0) ((entrySense paired.plain).q 0) : Demand (Θo Φ)) o := hs.2.2.2.2.2
    have hsh : Shape pt.st.S (.readV (α 0) ((entrySense paired.plain).q 0) : Demand (Θo Φ)) o := ha.1
    have hlv : pt.st.S.Live 0 := live_top hH.live
    subst hs'
    have howed : (weave m ρ).owed (l ++ [Rec.of 0 (.readV (α 0) ((entrySense paired.plain).q 0)) o pt.st pt.st]) :=
      tends.owed ho ⟨⟨w, hs⟩, hH.kernel, Aside.idle (show lifeOf pt.st.S 0 ≠ some .done by rw [live_iff_life.1 hlv]; nofun) (fun l hl => absurd hl List.not_mem_nil), Crew.orderly_free trivial, live_iff_life.1 hlv, hst.home (W := weave m ρ) hset (tends (m := m)), hst.lone, hst.among.clean, hst.grown.1, hH.known, fun _ => ⟨rfl, rfl⟩⟩
    refine ⟨?_, howed, pt.env, c, hc, e₀, env₀, hv, hset, E, α, V, hsa, hV, hst⟩
    rw [hw]
    cases o with
    | content vs => rfl
    | _ => exact hsh.elim

/-- A code that has its normal exit only. -/
def onward (T : Guise (weave m ρ)) : Option Way → Guise (weave m ρ)
  | none => T
  | some _ => .never _

/-- No authority is reserved to the code (B4.6.2). -/
theorem unreserved {P : Guise (weave m ρ)} {k : Ask (Θo Φ) Empty} : Minds (weave m ρ) P k := ⟨[], fun _ _ _ _ _ _ hr => by cases hr⟩

/-- **The judgment of the entry** (B4.3; B7.1). -/
theorem entry_weft {b : Bool} : Weft (weave m ρ) m b [] (facts [{ R := front.woven }]) paired.entry (onward after) := by
  have dn : ∀ {A B : Guise (weave m ρ)} {p q : Plan (Θo Φ) Empty} {C : Guise (weave m ρ)}, Weft (weave m ρ) m b [] A p (onward B) → Weft (weave m ρ) m b [] B q (onward C) → Weft (weave m ρ) m b [] A (.seq p q) (onward C) := fun h₁ h₂ => .seq h₁ h₂ fun _ _ _ _ _ h => h.elim
  exact dn (.op (h := .write (.var 1) (datum 5)) (Loom.poses_sound (h := .write (.var 1) (datum 5)) poses.1 fun _ h => h) unreserved) (dn (.op (h := .write (.var 2) (datum 6)) (Loom.poses_sound (h := .write (.var 2) (datum 6)) poses.2 fun _ h => h) unreserved) (.op (h := .readV (.var 3)) read_poses unreserved))

end

/-- The forms of its text. -/
theorem entry_frag {m : Mach} {ρ : Roster} : Frag (weave m ρ) (·.isNone) paired.entry :=
  ⟨⟨rfl, rfl, rfl, nofun⟩, ⟨rfl, rfl, rfl, nofun⟩, ⟨rfl, rfl, rfl, nofun⟩⟩

/-- **The program is accepted with its concurrent terms** (B1.7; B7.1), on both machines, whatever its read of the two units observes. -/
theorem paired_accepted (m : Mach) : SafeConcurrent (concert (Φ := Φ) []) (fun ρ => weaving (weave m ρ)) (Ext.empty (Θo Φ)) m paired := by
  have hC : paired.initShared.S.C.length = 1 := rfl
  have hsg : ∀ ρ, (weaving (weave m ρ)).table.sigs = paired.sigs := fun ρ => hired_sigs (Φ := Φ) (m := m) (ρ := ρ) (P := paired) (hs := []) (ts := []) rfl (fun _ h => absurd h List.not_mem_nil) rfl
  have hd : ∀ (b : Bool) (ρ : Roster), Derives (weaving (weave m ρ)) (Ext.empty (Θo Φ)) m 0 (under (weave m ρ) b [] (facts [{ R := front.woven }])) (.run paired.entry) (outs (weave m ρ) b [] (·.isNone) (onward after)) [] := fun b ρ => entry_weft _ entry_frag
  refine Program.composed (Φ := Φ) (R := fun _ _ => none) (hs := []) (A₀ := fun ρ => facts (m := m) (ρ := ρ) [{ R := front.woven }]) (Q₀ := fun ρ => onward (after (m := m) (ρ := ρ))) (fun _ h => absurd h List.not_mem_nil) paired_formed paired_sited (fun f K hK => by cases hK) hsg (fun ρ f K hK => by cases hK) hd
    (fun ρ _ => ⟨fun as l pt => as = [] ∧ l = [] ∧ pt = ⟨fun _ => none, none, paired.initShared⟩, fun as l pt s' h hr => ?_⟩) (fun _ => ⟨rfl, rfl, rfl⟩) (fun ρ n src rg md h => by cases h) (fun ρ as l pt hp => ?_) (fun ρ => ?_) ⟨nofun, by unfold Program.Channeled; exact nofun⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [alone_rests hC hr]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨⟨hk, -, -⟩, -⟩ := init_contentInv paired_formed
    have hstk : paired.initShared.S.stk 0 = [0] := rfl
    have hpre : EnterPreC paired.initShared.S 0 paired.params paired.locals := ⟨by rw [hstk]; nofun, nofun, upward_ok front_settled.1.1 0, nofun, enter_anchored hk (by rw [hstk]; nofun) nofun⟩
    refine ⟨⟨hpre, encap_of_no_entry rfl hpre, trivial⟩, fun o w st' hx => ?_⟩
    obtain ⟨α, V, hsa, hV, hst⟩ := Front.starts (E := front) (acts := []) (ts := []) (ρ := ρ) paired_formed ⟨rfl, rfl, fun _ => rfl⟩ front_settled.1 front_settled.2 hx
    exact ⟨⟨_, .head _, rfl, _, .refl, front_settled.2.1, _, α, V, hsa, hV, hst⟩, hsa.lib⟩
  · unfold Epilogue
    rintro as l pt ⟨env, c, hc, -, env₀, -, hp⟩
    exact Loom.quits (pt := { pt with env := env₀ }) (hT := tends) plainCodes_reads ⟨rfl, _, _, _, rfl⟩ (beheld c hc).1.2.2.2 hp

theorem paired_grounded : paired.Grounded := series_grounded (names := front.names) (fun _ => rfl) (by decide) (n := 1) (m := 3) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

end Ern.Corpus.ControlFlow.Units
