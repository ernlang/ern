import Ern.Corpus.ControlFlowServed

/-!
# Control flow corpus: programs accepted against public contracts (test module)

* `Offer`: a function with its public contract on roles, and the private data of its verification;
* `Offer.verified`: the function is verified against its contract (`Verified`), if its cases pass their check;
* `accepted_by_terms`: a program whose functions are so verified, and whose entry passes the same check on its own frame, is accepted (`SafeAccepted`), against these public contracts only. The entry reads its calls by the contracts too.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Straight

/-- A function and its public contract, with what its verification keeps private. -/
structure Offer where
  F : Func Θf Empty
  T : Terms
  sheets : Nat → Sheet := fun _ => {}

/-- The contracts of the functions `os`, by their names. An ambiguous name has none. -/
def offered (os : List Offer) (f : Nat) : Option Terms := match os.filter fun o => decide (o.F.name = f) with
  | [o] => some o.T
  | _ => none

/-- What the functions `os` need of each other: they are formed, with the signatures of their contracts, and their cases pass the check. -/
structure Agreed (os : List Offer) (ties : Nat → Entering → Pat → List (Option Nat) → Bool) : Prop where
  formed : ∀ o ∈ os, o.F.Formed ∧ o.F.sig = o.T.sig
  channeled : ∀ o ∈ os, ∀ h ∈ o.F.sig.channel, ∃ s, o.F.Channeled h s
  serves : ∀ o ∈ os, ∀ (k : Nat) (C : Case), o.T.cases[k]? = some C → C.Serves o.F (offered os) ties (o.sheets k)

/-- The table of the public contracts. -/
def tabled (os : List Offer) (assoc : Nat → Nat → Entering → Shared → Prop) : Table Θf Empty := { pacts := fun f => (offered os f).map Terms.pact, rely := fun _ s s' => s' = s, assoc := assoc }

section
variable {os : List Offer} {ties : Nat → Entering → Pat → List (Option Nat) → Bool} {assoc : Nat → Nat → Entering → Shared → Prop} {P : Program Θf Empty} {m : Mach} {E : Front}

theorem offered_some {f : Nat} {T : Terms} (h : offered os f = some T) : ∃ o ∈ os, o.F.name = f ∧ o.T = T ∧ os.filter (fun o => decide (o.F.name = f)) = [o] := by
  unfold offered at h
  split at h
  · rename_i o ho
    cases h
    have : o ∈ os.filter fun o => decide (o.F.name = f) := by rw [ho]; exact .head _
    exact ⟨o, (List.mem_filter.1 this).1, by simpa using (List.mem_filter.1 this).2, rfl, ho⟩
  · cases h

theorem offered_resolve (hP : P.funs = os.map (·.F)) (ha : Agreed os ties) (f : Nat) : P.resolve f = match os.filter fun o => decide (o.F.name = f) with
    | [o] => some o.F
    | _ => none := by
  unfold Program.resolve
  rw [hP, List.filter_map]
  rw [show ((fun g : Func Θf Empty => decide (g.name = f)) ∘ fun x : Offer => x.F) = fun o => decide (o.F.name = f) from rfl]
  cases h : os.filter fun o => decide (o.F.name = f) with
  | nil => rfl
  | cons o l =>
    cases l with
    | nil =>
      have : o ∈ os.filter fun o => decide (o.F.name = f) := by rw [h]; exact .head _
      exact ite_eq_left (ha.formed o (List.mem_filter.1 this).1).1
    | cons => rfl

/-- The signatures of the contracts are those of the program. -/
theorem offered_sigs (hP : P.funs = os.map (·.F)) (ha : Agreed os ties) : (tabled os assoc).sigs = P.sigs := by
  funext f
  show ((offered os f).map Terms.pact).map (·.sig) = (P.resolve f).map (·.sig)
  rw [offered_resolve hP ha]
  unfold offered
  cases h : os.filter fun o => decide (o.F.name = f) with
  | nil => rfl
  | cons o l =>
    cases l with
    | nil =>
      have : o ∈ os.filter fun o => decide (o.F.name = f) := by rw [h]; exact .head _
      exact congrArg some (ha.formed o (List.mem_filter.1 this).1).2.symm
    | cons => rfl

/-- The private associations of the table, as the data of the sites show them. -/
def Shows (ties : Nat → Entering → Pat → List (Option Nat) → Bool) (assoc : Nat → Nat → Entering → Shared → Prop) : Prop :=
  ∀ (r : Sense) (f c : Nat) (t : Entering) (p : Pat) (V : List (Option Nat)) (α : Nat → Nat) (st : Shared), Reads r.v → ties f t p V = true → Here p α r.q st c → Contents p r.q r.v V st → assoc f c (t.on ⟨α, r.q, r.v⟩) st

theorem tabled_ok (h : Shows ties assoc) : Tabled (tabled os assoc) (offered os) ties := ⟨fun f K hK => by show (offered os f).map _ = _; rw [hK]; rfl, h, fun _ _ _ h => h⟩

/-- **The conformity to a public contract, for each instance of its parameters** (B4.3): the function implements it from every state that satisfies the public condition of the O6 and the precondition. -/
def Conforms (os : List Offer) (assoc : Nat → Nat → Entering → Shared → Prop) (m : Mach) (o : Offer) : Prop := ∀ (lam : Nat × Sense) (c : Nat) (t : Entering) (st : Shared), Admits (Θ := Θf) o.T.sig c t st → o.T.pact.pre lam c t st →
  ∃ D A Out O, Implements (tabled os assoc) (Ext.empty Θf) m o.F ⟨o.T.pact, lam, c, t, st⟩ D A Out O

theorem Agreed.conforms (ha : Agreed os ties) (hshow : Shows ties assoc) {o : Offer} (ho : o ∈ os) : Conforms os assoc m o := fun _ _ _ _ hadm hpre =>
  Terms.implements (tabled_ok hshow) (ha.formed o ho).2 (ha.serves o ho) hadm hpre

/-- **Each function is verified against its public contract** (B4.3). -/
theorem Agreed.verified (ha : Agreed os ties) (hshow : Shows ties assoc) (hP : P.funs = os.map (·.F)) (hs : P.Sited) {f : Nat} {K : Pact Θf Empty} (hK : (tabled os assoc).pacts f = some K) :
    ∃ F, P.resolve f = some F ∧ Verified (tabled os assoc) (Ext.empty Θf) m K F := by
  obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.1 (show (offered os f).map Terms.pact = some K from hK)
  obtain ⟨o, ho, hn, rfl, hfil⟩ := offered_some hT
  obtain ⟨h₁, h₂⟩ := ha.formed o ho
  refine ⟨o.F, by rw [offered_resolve hP ha, hfil], h₂, h₁, ?_, fun h hh => ha.channeled o ho h (by rw [h₂]; exact hh), fun c lam t st hadm hpre _ _ => ?_⟩
  · rw [offered_sigs hP ha]; exact hs.2 o.F (by rw [hP]; exact List.mem_map.2 ⟨o, ho, rfl⟩)
  · exact Terms.implements (tabled_ok hshow) h₂ (fun k C hC => ha.serves o ho k C hC) hadm hpre

/-! ## Pieces of the programs -/

/-- Plans in sequence. -/
def chained : List (Plan Θf Empty) → Plan Θf Empty
  | [] => .skip
  | [p] => p
  | p :: l => .seq p (chained l)

/-- An external authority of a pattern: only its activity is known. -/
def foreign : Authority := ⟨.modify, none, [], .frame 0, true⟩

/-! ## The entry (B1.6) -/

/-- The entry receives nothing. -/
def alone₀ : Case := { q := ⟨0, [], [], [], [], []⟩, V := [], t := ⟨[], [], none⟩, q' := ⟨0, [], [], [], [], []⟩, V' := [] }

/-- What is private to the check of an entry: the shape of its frame, its names, and the cases of its sites. -/
structure Front where
  shape : UnitShape
  names : Names
  sheet : Sheet := {}

/-- The data of the entry at its start: its frame alone. -/
def Front.start (E : Front) : Run := { p := alone₀.q.extend (.frame 1) E.shape, V := List.replicate E.shape.length none, env := E.names }

def Front.stage (E : Front) (terms : Nat → Option Terms) (ties : Nat → Entering → Pat → List (Option Nat) → Bool) : Stage := { K := {}, n := (tops E.shape).length, via := E.sheet.via, terms := terms, ties := ties, hints := E.sheet.hints }

/-- **The check of an entry**: its path ends normally, and no content of its frame owes its end there. -/
def Front.Passes (E : Front) (P : Program Θf Empty) (terms : Nat → Option Terms) (ties : Nat → Entering → Pat → List (Option Nat) → Bool) : Prop :=
  (Upward E.shape ∧ P.locals = E.shape.at 0 ∧ (∀ e ∈ E.names, inside (tops E.shape).length e.2 = true ∧ plainLit e.2 = true)) ∧ (simple terms (·.isNone) P.entry = true ∧ planAll plainLit P.entry = true) ∧
  OptP ((E.stage terms ties).exec E.sheet.fuel P.entry E.start) (fun x => x.1 = none ∧ ∀ k < x.2.p.P.length, x.2.p.s.pframe k = some 1 → x.2.V.getD k none ≠ some 49) False

instance (E : Front) (P : Program Θf Empty) (terms : Nat → Option Terms) (ties : Nat → Entering → Pat → List (Option Nat) → Bool) : Decidable (E.Passes P terms ties) := by
  unfold Front.Passes Upward; infer_instance

/-! ### Literals that do not change -/

theorem opd_same (o : Opd) : onOpd id o = o := by cases o <;> rfl
theorem end_same (e : EndOp) : onEnd id e = e := by cases e <;> simp [onEnd, opd_same]
theorem opds_same (l : List Opd) : l.map (onOpd id) = l := (List.map_congr_left fun o _ => opd_same o).trans (List.map_id' l)
theorem opt_same (o : Option Opd) : o.map (onOpd id) = o := by cases o <;> simp [opd_same]
theorem scope_same (d : ScopeDecl) : onScope id d = d := by
  obtain ⟨i, r, u, ns, es⟩ := d
  have h₁ : (es.map fun e => (e.1, onEnd id e.2)) = es := (List.map_congr_left fun e _ => by rw [end_same]).trans (List.map_id' es)
  cases u <;> simp [onScope, opd_same, h₁]
theorem call_same (c : Call) : onCall id c = c := by
  obtain ⟨s, f, as, is, d⟩ := c
  have h₁ : (as.map fun e => (e.1, onOpd id e.2)) = as := (List.map_congr_left fun e _ => by rw [opd_same]).trans (List.map_id' as)
  have h₂ : onCallee id f = f := by cases f <;> simp [onCallee, opd_same]
  simp [onCall, h₁, h₂, opds_same, opt_same]
theorem head_same (h : Head Θf Empty) : onHead id h = h := by
  cases h with
  | split d rs => simp only [onHead, opd_same]; congr 1; exact (List.map_congr_left fun l _ => opds_same l).trans (List.map_id' rs)
  | _ => simp [onHead, opd_same, end_same, opds_same]
theorem act_same (d : ActDecl) : onAct id d = d := by
  obtain ⟨s, e, ps, r⟩ := d
  have h₁ : (ps.map fun e => (e.1, onOpd id e.2)) = ps := (List.map_congr_left fun e _ => by rw [opd_same]).trans (List.map_id' ps)
  simp [onAct, h₁, scope_same]
theorem plan_same : ∀ p : Plan Θf Empty, onPlan id p = p
  | .skip | .trap => rfl
  | .op _ _ q r | .seq q r | .cond _ q r | .edge _ q r => by simp only [onPlan, plan_same q, plan_same r, head_same, opd_same]
  | .loop q | .block _ _ q | .scope _ q | .register _ q => by simp only [onPlan, plan_same q, scope_same, act_same]
  | .exit _ _ | .intro _ _ | .call _ => by simp only [onPlan, opt_same, opd_same, call_same]

/-! ### The acceptance (B1.7; B4.3) -/

/-- The interpretation of the codes of a program: they are contents. -/
def plainCodes (v : Nat) : Nat := if v < 50 then v else 0

theorem plainCodes_reads : Reads plainCodes := fun v => by unfold plainCodes; split <;> simp_all

/-- The entry has no caller, whose roles would stand for something. -/
def nowhere : Sense := ⟨fun _ => 0, fun _ => 0, plainCodes⟩

/-- The interpretation of the roles in the frame of the entry. -/
def entrySense (P : Program Θf Empty) : Sense := alone₀.sense nowhere P.initShared

theorem entrySense_same (h₀ : P.statics = []) : (∀ i, (entrySense P).a i = i) ∧ ∀ i, (entrySense P).q i = i := by
  have hS : P.initShared.S = SC.ofS3 (S3.init []) := by unfold Program.initShared; rw [h₀]
  constructor
  · intro i
    show onto (fun _ => 0) 0 P.initShared.S.A.length i = i
    rw [hS]; show onto (fun _ => 0) 0 0 i = i; unfold onto; simp
  · intro i
    show onto (fun _ => 0) 0 P.initShared.S.P.length i = i
    rw [hS]; show onto (fun _ => 0) 0 0 i = i; unfold onto; simp

/-- The state after the O6 of the entry is the one of its data. -/
theorem front_at (hP : InitContract P) (h₀ : P.statics = [] ∧ P.params = [] ∧ ∀ x, P.entryEnv x = look E.names x) (hu : Upward E.shape) (hl : P.locals = E.shape.at 0) (hn : ∀ e ∈ E.names, inside (tops E.shape).length e.2 = true ∧ plainLit e.2 = true)
    {o : Obs} {w : Edge × Option LVal} {st : Shared} (hs : Succ 0 (.bootEnter P.params P.locals : Demand Θf) P.initShared o w st) :
    At (entrySense P) 0 (tops E.shape).length (some ⟨alone₀, nowhere, P.initShared⟩) E.start [] ⟨P.entryEnv, none, st⟩ := by
  obtain ⟨hst, hps, henv⟩ := h₀
  have hS : P.initShared.S = SC.ofS3 (S3.init []) := by unfold Program.initShared; rw [hst]
  have hA : P.initShared.S.A = [] := by rw [hS]; rfl
  have hPl : P.initShared.S.P = [] := by rw [hS]; rfl
  have hstk : P.initShared.S.stk 0 = [0] := by rw [hS]; rfl
  -- it is an O6 without parameter
  have hs' : Succ 0 (.enter [] E.shape : Demand Θf) P.initShared o (result P.initShared.S (.enter [] E.shape : Demand Θf) o) st := by
    rw [hps, hl] at hs
    obtain ⟨g₁, g₂, g₃, g₄, g₅, -⟩ := hs
    have hk : opStepC Θf.ks.toK (.enter [] (E.shape.at P.initShared.S.P.length)) 0 P.initShared.S (.ok st.S) := by rw [hPl]; exact g₃
    exact ⟨g₁, ⟨encap_of_no_entry rfl (Guarded.ok_iff.1 hk).1, trivial⟩, hk, g₄, g₅, rfl⟩
  obtain ⟨⟨hk, hal, hst'⟩, -⟩ := init_contentInv hP
  have hq : Fit alone₀.q (fun _ => 0) (fun _ => 0) (entry P.initShared.S 0 []) 0 := {
    down := ⟨fun i o h => by simp [alone₀, S3.org, Pat.s] at h, fun q r h => by simp [alone₀, parentOf] at h⟩
    lenA := fun i hi => absurd hi (Nat.not_lt_zero _)
    injA := fun i hi => absurd hi (Nat.not_lt_zero _)
    lenP := fun i hi => absurd hi (Nat.not_lt_zero _)
    injP := fun i hi => absurd hi (Nat.not_lt_zero _)
    extern := fun i hi => absurd hi (Nat.not_lt_zero _)
    row := fun i y _ h => by simp [alone₀] at h
    spot := fun q r h => by simp [alone₀] at h
    owners := fun q o r h => by simp [alone₀] at h
    holders := fun i q y _ h => by simp [alone₀] at h
    kids := fun r q hq => absurd hq (Nat.not_lt_zero _)
    order := fun q r t h => by simp [alone₀, parentOf] at h
    init := fun q hq => absurd hq (Nat.not_lt_zero _)
    deps := fun q hq => absurd hq (Nat.not_lt_zero _)
    pins := fun q hq => absurd hq (Nat.not_lt_zero _)
    shut := fun b y h => by rw [(entry_nil _ _).2.1, hA] at h; simp at h
    apart := fun r z h => by rw [(entry_nil _ _).1, hPl] at h; simp at h }
  have hcalm : Calm 0 P.initShared := by
    refine ⟨hk, rfl, fun d hd => ?_, ⟨hst', hal⟩, fun x hx => ?_, fun r hr => ?_⟩
    · rw [hS]; unfold SC.stk SC.ofS3
      cases d with
      | zero => exact absurd rfl hd
      | succ d => rfl
    · rw [hS] at hx; cases hx
    · rw [hPl] at hr; exact absurd hr (Nat.not_lt_zero _)
  have hlive : (P.initShared.S.view 0).top ∈ P.initShared.S.frames := by rw [SC.view_top hstk]; exact SC.mem_frames.2 ⟨0, by rw [hstk]; exact .head _⟩
  have hneat : alone₀.q.neat := by decide
  obtain ⟨hh, hV, -⟩ := Here.enter hs' hq hneat hu hk rfl hcalm.stored hcalm.alone hcalm.pinned
  have hw := Within.start (c := 0) hs' (by rw [hstk]; nofun) hq nofun
  let r : Sense := entrySense P
  obtain ⟨hra, hrq⟩ : (∀ i, r.a i = i) ∧ ∀ i, r.q i = i := entrySense_same hst
  have hzero : P.initShared.S.P.length = 0 := by rw [hPl]; rfl
  refine ⟨rfl, r.a, fun _ _ => rfl, by simp [Front.start, Pat.extend, alone₀], hh, fun k hk hlf => ?_, fun x => ?_, fun e he => ?_, nofun, fun b hb => ?_, nofun, nofun⟩
  · have hk' : k < E.shape.length := by simpa [Front.start, Pat.extend, alone₀, grafts] using hk
    have hVk : E.start.V.getD k none = none := by show (List.replicate _ none).getD k none = none; rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hk']; rfl
    rw [hVk]
    intro e
    have hc := (hh.stored.1.vInvO (r.q k)).1 (by rw [e]; nofun)
    have hun := hh.fit.init k hk hlf
    have : st.S.I (r.q k) = .uninit := hun.trans (by show ([] ++ List.replicate E.shape.length InitSt.uninit).getD k .uninit = _; rw [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hk']; rfl)
    exact absurd (this.symm.trans hc.2.2.1) nofun
  · show P.entryEnv x = _
    rw [henv]
    show look E.names x = (look E.names x).map (LVal.on r)
    cases hlk : look E.names x with
    | none => rfl
    | some v =>
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hlk
      have := (hn t (List.mem_of_find?_eq_some ht)).2
      obtain ⟨n, v⟩ := t
      cases v with
      | data vs => exact congrArg some (congrArg LVal.data ((List.map_congr_left fun v hv => plainCodes_reads.lit (of_decide_eq_true (List.all_eq_true.1 this v hv))).trans (List.map_id' vs)).symm)
      | desig a q => show some (LVal.desig a q) = some (.desig (r.a a) (r.q q)); rw [hra, hrq]
      | desigs l => refine congrArg some (congrArg LVal.desigs ?_); exact ((List.map_congr_left fun t _ => Prod.ext (hra t.1) (hrq t.2)).trans (List.map_id' l)).symm
  · have : E.start.p.A.length = (tops E.shape).length := by simp [Front.start, Pat.extend, alone₀]
    rw [this]; exact (hn e he).1
  · cases hb
    refine ⟨hw, fun k hk => absurd hk (Nat.not_lt_zero _), fun x _ l hl => ?_, nofun⟩
    have hl : l < P.initShared.S.P.length := hl
    omega

/-- The O7 of the entry is that of a callee (S1 §73). -/
theorem boot_exits {st : Shared} (h : Legal 0 (.exit : Demand Θf) st) (hL : st.L = ⟨[], []⟩) : Legal 0 (.bootExit : Demand Θf) st := ⟨h.1, encap_of_no_entry hL h.1, h.2.2⟩

/-- The table of the entry. -/
def entryOwing (os : List Offer) (assoc : Nat → Nat → Entering → Shared → Prop) : Owing Θf := { pacts := (tabled os assoc).pacts, assoc := assoc }

/-- **A program whose functions keep their public contracts, and whose entry passes its check, is accepted** (B1.7; B4.3). -/
theorem accepted_by_terms (ha : Agreed os ties) (hshow : Shows ties assoc) (hP : InitContract P) (hs : P.Sited) (hfun : P.funs = os.map (·.F)) (h₀ : (P.statics = [] ∧ P.params = [] ∧ ∀ x, P.entryEnv x = look E.names x) ∧ P.prep = [] ∧ P.status = none)
    (hE : E.Passes P (offered os) ties) : SafeAccepted (owing (entryOwing os assoc)) (Ext.empty Θf) m P := by
  obtain ⟨⟨hu, hl, hn⟩, ⟨hsim, hplain⟩, hpath⟩ := hE
  obtain ⟨h₀, hprep, hstat⟩ := h₀
  cases hex : (E.stage (offered os) ties).exec E.sheet.fuel P.entry E.start with
  | none => rw [hex] at hpath; exact hpath.elim
  | some x =>
    rw [hex] at hpath
    obtain ⟨w, R⟩ := x
    obtain ⟨rfl, hown⟩ : w = none ∧ _ := hpath
    let r : Sense := entrySense P
    obtain ⟨hra, hrq⟩ : (∀ i, r.a i = i) ∧ ∀ i, r.q i = i := entrySense_same h₀.1
    have hzero : P.initShared.S.P.length = 0 := by unfold Program.initShared; rw [h₀.1]; rfl
    have hW : Owes (entryOwing os assoc) (E.stage (offered os) ties) r (some ⟨alone₀, nowhere, P.initShared⟩) 0 := by
      refine ⟨rfl, nofun, fun h => ⟨fun _ b hb => ?_, fun _ => trivial⟩, fun b hb => ?_, ⟨plainCodes_reads, nofun, fun q i _ => by rw [hrq, hrq]⟩, nofun, (tabled_ok hshow).pacts, fun f t p V α st h₁ h₂ h₃ => hshow r f 0 t p V α st plainCodes_reads h₁ h₂ h₃⟩
      · cases hb; intro x _ l hl; have hl : l < P.initShared.S.P.length := hl; omega
      · cases hb; exact ⟨rfl, rfl⟩
    have hsame : onPlan (LVal.on r) P.entry = P.entry := by
      rw [plan_agree (φ := LVal.on r) (ψ := id) (P := plainLit) (fun v hv => ?_) _ hplain, plan_same]
      cases v with
      | data vs => exact congrArg LVal.data ((List.map_congr_left fun v hm => plainCodes_reads.lit (of_decide_eq_true (List.all_eq_true.1 hv v hm))).trans (List.map_id' vs))
      | desig a q => show LVal.desig _ _ = .desig a q; rw [hra, hrq]
      | desigs l => exact congrArg LVal.desigs ((List.map_congr_left fun t _ => Prod.ext (hra t.1) (hrq t.2)).trans (List.map_id' l))
    have hTri := exec_sound (mc := m) (c := 0) (b := false) (ds := []) hW _ hex
    rw [hsame] at hTri
    have hfrag : Frag (entryOwing os assoc) (·.isNone) P.entry := by
      have := simple_frag (W := entryOwing os assoc) (tabled_ok (assoc := assoc) hshow).pacts (φ := LVal.on r) _ _ hsim
      rwa [hsame] at this
    let B₀ : Nat → (owing (entryOwing os assoc)).Fact := fun _ => ⟨fun L pt => L = [] ∧ pt = ⟨fun _ => none, none, P.initShared⟩, fun _ _ h _ hm => by rw [h.1] at hm; cases hm⟩
    let C : (owing (entryOwing os assoc)).Fact := under (entryOwing os assoc) false [] (At r 0 (E.stage (offered os) ties).n (some ⟨alone₀, nowhere, P.initShared⟩) R)
    refine ⟨hP, hs, fun f K hK => ha.verified hshow hfun hs hK, ⟨B₀, _, C, _, [], ⟨⟨rfl, rfl⟩, fun n => Straight.kept _ [], fun n src rg md h => ?_, fun pt hp => ?_, ?_⟩, hTri _ hfrag, fun C' hC => ?_, fun w => rfl, nofun⟩, ?_, ?_⟩
    · rw [hprep] at h; cases h
    · obtain ⟨-, rfl⟩ := hp
      obtain ⟨⟨hk, -, -⟩, -⟩ := init_contentInv hP
      have hstk : P.initShared.S.stk 0 = [0] := by unfold Program.initShared; rw [h₀.1]; rfl
      have hpre : EnterPreC P.initShared.S 0 P.params P.locals := by
        rw [h₀.2.1, hl]
        exact ⟨by rw [hstk]; nofun, nofun, by rw [hzero]; exact upward_ok hu 0, nofun, enter_anchored hk (by rw [hstk]; nofun) nofun⟩
      exact ⟨⟨hpre, encap_of_no_entry rfl hpre, trivial⟩, fun o w st' hx => ⟨[], rfl, trivial, front_at hP h₀ hu hl hn hx⟩⟩
    · rw [hstat]
      rintro pt ⟨l, -, -, hat⟩
      obtain ⟨-, α, -, -, hh, hV, -, -, -, hserv, -⟩ := hat
      have hw := (hserv _ rfl).within
      have hstk : pt.st.S.stk 0 = P.initShared.S.nF :: 0 :: [] := by
        have := hw.stacks 0
        rw [ite_eq_left rfl, show P.initShared.S.stk 0 = [0] by unfold Program.initShared; rw [h₀.1]; rfl] at this; exact this
      exact boot_exits (hh.exits hstk fun k hk hp hlf e => hown k hk hp ((hV.due plainCodes_reads hk hlf).1 e)) hh.lib
    · exact (Option.some.inj ((out_at (w := none) rfl).symm.trans hC)).symm
    · rw [hstat]; exact nofun
    · unfold Program.Channeled; rw [hstat]; exact nofun

/-! ## The formation of these programs -/

theorem chained_sited {S : Nat → Option Sig} : ∀ {l : List (Plan Θf Empty)}, (∀ p ∈ l, Sited S p) → Sited S (chained l)
  | [], _ => .skip
  | [p], h => h p (.head _)
  | p :: q :: l, h => .seq (h p (.head _)) (chained_sited (l := q :: l) fun x hx => h x (.tail _ hx))

/-- The literals of the entry and its bindings designate what its O6 creates (B4.5.1). -/
theorem front_grounded {names : Names} (hP : ∀ x, P.entryEnv x = look names x) (hfun : ∀ g ∈ P.funs, g.Local) {n m : Nat} (hle : (upTo n m).Le P.scope) (hE : P.entry.Inside (upTo n m) .none) (hn : ∀ t ∈ names, t.2.Inside (upTo n m)) : P.Grounded := by
  refine ⟨hfun, Plan.Inside.mono hle hE, fun y v hv => ?_⟩
  rw [hP] at hv
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hv
  exact LVal.Inside.mono hle (hn t (List.mem_of_find?_eq_some ht))

end

/-! ## The entries that an execution reaches -/

/-- The control is at a call of the function `f`. -/
def atCall (f : Nat) (σ : Config (Ctl Θf Empty)) : Bool := match σ.Q 0 with
  | some q => (match q.cur with
    | .run (.call cl) => decide (cl.fn.target q.env = some f) && decide (q.phase = .entry)
    | _ => false)
  | none => false

/-- An execution of `P` reaches an entry of a function of contract `T`, whose precondition holds in a state that satisfies `φ`. -/
def Entered (P : Program Θf Empty) (m : Mach) (T : Terms) (φ : Shared → Prop) : Prop := ∃ h σ t lam, Ern.ControlFlow.Run (Step P (Ext.empty _) m) (.running P.init) h (.running σ) ∧ T.pact.pre lam 0 t σ.st ∧ φ σ.st

/-- The precondition of each call of an accepted program holds at the O6 that its execution reaches (B1.7; B4.3). -/
theorem entered_at {P : Program Θf Empty} {m : Mach} {D : Dom Θf Empty} (hS : SafeAccepted D (Ext.empty Θf) m P) {f : Nat} {T : Terms} (hK : D.pacts f = some T.pact) (n : Nat) (a : List Bool) {φ : Shared → Prop} [DecidablePred φ]
    (h : ((Paths.walk P .typed n a P.init []).map fun t => atCall f t.2 && decide (φ t.2.st)) = some true) : Entered P m T φ := by
  obtain ⟨⟨l, σ⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₂, h₃⟩ := Bool.and_eq_true_iff.1 h₂
  have hr := Ern.Corpus.ControlFlow.runs_run (Paths.runs_any m (Paths.walk_spec h₁).1)
  rw [(Paths.walk_spec h₁).2.2] at hr
  unfold atCall at h₂
  split at h₂
  · rename_i q hq
    split at h₂
    · rename_i cl hc
      obtain ⟨g₁, g₂⟩ := Bool.and_eq_true_iff.1 h₂
      obtain ⟨K, F, t, lam, hf, -, -, hp, -, -, -, hpre⟩ := accepted_selects hS hr hq (by rw [of_decide_eq_true g₂]; trivial) hc
      cases hf.symm.trans (of_decide_eq_true g₁)
      cases hp.symm.trans hK
      exact ⟨_, σ, t, lam, hr, hpre, of_decide_eq_true h₃⟩
    · cases h₂
  · cases h₂

end Ern.Corpus.ControlFlow.Roles
