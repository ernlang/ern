import Ern.Corpus.ControlFlowManned

/-!
# Control flow corpus: an entry that delivers a status beside live contexts (test module)

As `ControlFlowManned`, for a program whose base has one leaf, which receives the administrative status of the entry (B1.6; B5.9.1; B7.13): the boot control derives an authority on it and yields it to the entry, whose code respects it (B4.6.2).

* `posted_starts`: the preparation and the O6 of the entry lead to its data;
* `Pass.posts`, `Loom.posted`: the O4 of the status on the data, whichever created contexts live;
* `Loom.leaves_status`: after the O7 the status is autonomous in the base;
* `Front.reporting`: such a program is accepted with its concurrent terms.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

/-- Without `Atomic` leaf, an overlay of the state is the state. -/
theorem Overlay.plain {s : Shared} {V : Content} (h : Overlay [] s V) (hL : s.L = ⟨[], []⟩) : s.over V = s := by
  obtain ⟨S, V₀, L⟩ := s
  cases (show L = _ from hL)
  exact congrArg (fun V => (⟨S, V, ⟨[], []⟩⟩ : Shared)) (funext fun l => h.same l List.not_mem_nil)

/-- And the state is one of them. -/
theorem Sane.overlay {s : Shared} (h : Sane [] s) : Overlay [] s s.V := ⟨fun _ _ => rfl, nofun, by
  obtain ⟨S, V₀, L⟩ := s
  cases (show L = _ from h.lib)
  exact h.stored, h.valid⟩

theorem Sane.over {s : Shared} (h : Sane [] s) : s.over s.V = s := h.overlay.plain h.lib

/-! ## The start -/

/-- The base: one leaf, not initialized. -/
def onePost : Statics := [((none, none, 0), false)]

/-- What the entry receives: the leaf of the base, and an authority derived from that of the base. -/
def posted₀ : Pat := ⟨1, [⟨.modify, none, [0], .frame 0, true⟩, ⟨.modify, some 0, [0], .frame 1, true⟩], [⟨none, .frame 0, 0⟩], [.uninit], [[]], [false], false, false⟩

/-- The names of the roles are the identities. -/
def plainSense : Sense := ⟨id, id, plainCodes⟩

/-- The data of an entry with a status at its start: the leaf of the base and its authority, and its frame. -/
def Front.manned (E : Front) : Pass where
  p := posted₀.extend (.frame 1) E.shape
  V := List.replicate (1 + E.shape.length) none
  env := E.names

/-- What is fixed for an entry with a status: the code respects the authority of the status. -/
def Front.posting (E : Front) (ts : Roll) (acts : List (ActDecl × Plan Θf Empty) := []) : Loom [] where
  n := 2 + (tops E.shape).length
  errands := hired ts
  hints := E.sheet.hints
  dest := [1]
  acts := acts

/-- The state after the preparation. -/
def readyBase : SC := (SC.ofS3 (S3.init onePost)).set (deriveEff ((SC.ofS3 (S3.init onePost)).view 0) 0 [0] .modify)

section
variable {hs : List (Hire [])} {ts : Roll} {P : Program Θf Empty} {m : Mach} {ρ : Roster}

theorem ready_fit : Fit posted₀ id id (entry readyBase 0 [1]) 0 := by
  have two : ∀ i < posted₀.A.length, i = 0 ∨ i = 1 := fun i hi => by have : i < 2 := hi; omega
  have one : ∀ q < posted₀.P.length, q = 0 := fun q hq => by have : q < 1 := hq; omega
  have inner : ∀ i, posted₀.Inner i → i = 1 := fun i hi => by have h₁ : 1 ≤ i := hi.1; have h₂ : i < 2 := hi.2; omega
  have hA : (entry readyBase 0 [1]).A = [⟨.modify, none, [0], .frame 0, true⟩, ⟨.modify, some 0, [0], .frame 1, true⟩] := by decide +kernel
  have hP : (entry readyBase 0 [1]).P = [⟨none, .frame 0, 0⟩] := by decide +kernel
  have hD : ∀ r, (entry readyBase 0 [1]).D r = [] := fun r => by show (if _ then [] else _) = _; split <;> rfl
  have htop : ((entry readyBase 0 [1]).view 0).top = 1 := by decide +kernel
  have p1 : ∀ {q : Nat} {r : Place}, posted₀.P[q]? = some r → q = 0 ∧ r = ⟨none, .frame 0, 0⟩ := fun {q r} h => by
    have := one q (lt_of_getElem? h); subst this; cases h; exact ⟨rfl, rfl⟩
  exact {
    down := ⟨fun i o h => (by
      match i with
      | 0 => cases h
      | 1 => cases h; decide
      | i + 2 => cases h), fun q r h => (by
      match q with
      | 0 => cases h
      | q + 1 => cases h)⟩
    lenA := fun i hi => by rw [hA]; exact hi
    injA := fun _ _ _ _ e => e
    lenP := fun i hi => by rw [hP]; exact hi
    injP := fun _ _ _ _ e => e
    extern := fun i hi => by have : i = 0 := Nat.lt_one_iff.1 hi; subst this; exact ⟨by decide, by decide +kernel⟩
    base := fun _ o ho i hi => by have : o = 0 := Nat.lt_one_iff.1 ho; subst this; rw [inner i hi]; decide +kernel
    row := fun i y hi hy => by
      have : i = 1 := inner i ⟨hi, lt_of_getElem? hy⟩
      subst this; cases hy
      refine ⟨⟨.modify, some 0, [0], .frame 1, true⟩, by rw [hA]; rfl, rfl, fun _ => ⟨rfl, rfl, fun n e => .inl (by cases e; rfl), ?_, fun o e => by cases e; decide, fun l => ⟨fun h => ⟨l, h, by cases List.mem_singleton.1 h; decide, rfl⟩, fun ⟨k, h, _, e⟩ => e ▸ h⟩⟩⟩
      show (if 1 = 1 then _ else _); rw [ite_eq_left rfl, htop]
    spot := fun q r h => by
      obtain ⟨rfl, rfl⟩ := p1 h
      refine ⟨_, by rw [hP]; rfl, .inl rfl, ?_, by decide +kernel, fun _ => ⟨by decide +kernel, by decide +kernel, by decide⟩⟩
      show (if 0 = 1 then _ else _); rw [ite_eq_right (by decide), htop]; decide
    owners := fun q o r h e => by obtain ⟨rfl, rfl⟩ := p1 h; cases e
    holders := fun i q y hi hy e => by
      have : i = 1 := inner i ⟨hi, lt_of_getElem? hy⟩
      subst this; cases hy; cases e
    kids := fun r q hq h => by
      rw [hP] at h
      match r with
      | 0 => cases h
      | r + 1 => cases h
    order := fun q r t h => by
      match q with
      | 0 => cases h
      | q + 1 => cases h
    init := fun q hq _ => by rw [one q hq]; decide +kernel
    deps := fun q hq => by rw [one q hq]; exact ⟨fun x => by rw [show (entry readyBase 0 [1]).D (id 0) = [] from hD _]; exact ⟨nofun, fun ⟨_, h, _⟩ => by cases h⟩, nofun⟩
    pins := fun q hq => by rw [one q hq]; decide +kernel
    shut := fun b y hy ya hne => by
      rw [hA] at hy
      match b with
      | 0 => cases hy; exact ⟨nofun, by rw [htop]; decide, fun _ _ => nofun⟩
      | 1 => exact absurd rfl (hne 1 ⟨by decide, by decide⟩)
      | b + 2 => cases hy
    apart := fun r z hz hn => by
      rw [hP] at hz
      match r with
      | 0 => exact absurd rfl (hn 0 (by decide))
      | r + 1 => cases hz }

/-- Such a program is formed (B1.6), if it declares no content. -/
theorem posted_formed (h₀ : P.statics = onePost) (hv : ∀ l, P.initV l = none) (ho : ∀ l, P.initObs l = none := by exact fun _ => rfl) : InitContract P where
  disjoint := show DDSound Θf.ks.toK from fun _ _ h => h.elim
  statics := by rw [h₀]; decide
  sources l := ⟨fun h => absurd (hv l) h, fun ⟨_, hl, hi, _⟩ => by
    have hS : P.initShared.S = SC.ofS3 (S3.init onePost) := by unfold Program.initShared; rw [h₀]
    rw [hS] at hl hi
    have : l < 1 := hl.lt
    obtain rfl : l = 0 := by omega
    cases (show InitSt.uninit = .init from hi)⟩
  valid l v h := by rw [hv] at h; cases h
  observed := (plain_start ho fun l hl hi => by
    have hS : P.initShared.S = SC.ofS3 (S3.init onePost) := by unfold Program.initShared; rw [h₀]
    rw [h₀] at hl; rw [hS] at hi
    obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
    cases (show InitSt.uninit = .init from hi)).1
  typed := (plain_start ho fun l hl hi => by
    have hS : P.initShared.S = SC.ofS3 (S3.init onePost) := by unfold Program.initShared; rw [h₀]
    rw [h₀] at hl; rw [hS] at hi
    obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
    cases (show InitSt.uninit = .init from hi)).2
  holders a q h := absurd h (init_no_holder _ a q)

/-- What the preparation leaves (B1.6): the base, and the authority on its leaf. -/
theorem posted_ready (hP : InitContract P) (h₀ : P.statics = onePost) {o : Obs} {w : Edge × Option LVal} {st : Shared} (hs : Succ 0 (.bootDerive 0 [0] .modify : Demand Θf) P.initShared o w st) :
    st.S = readyBase ∧ st.L = ⟨[], []⟩ ∧ KInvCA st.S ∧ StoredInv Θf st ∧ HeldAtLeaf st.S := by
  obtain ⟨⟨hk, hal, hst⟩, -⟩ := init_contentInv hP
  have hS : P.initShared.S = SC.ofS3 (S3.init onePost) := by unfold Program.initShared; rw [h₀]
  refine ⟨?_, hs.2.2.2.2.1, Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs, storedInv_preserved hk hal hst hs⟩
  rw [(kout_ok hs.1 hs.2.2.1).2.2.2]
  show P.initShared.S.set (deriveEff (P.initShared.S.view 0) 0 [0] .modify) = _
  rw [hS]; rfl

/-- **The state after the O6 of the entry is that of its data** (B1.6), whatever its frame is. -/
theorem posted_starts {E : Front} {acts : List (ActDecl × Plan Θf Empty)} (hu : Upward E.shape) (hl : P.locals = E.shape.at 1) (hn : ∀ e ∈ E.names, inside (2 + (tops E.shape).length) e.2 = true ∧ plainLit e.2 = true) (h₀ : P.statics = onePost ∧ P.params = [1] ∧ ∀ x, P.entryEnv x = look E.names x)
    (hset : (E.posting ts acts).settled E.manned) (hhome : ∀ k < E.manned.p.P.length, k ≠ 0 → E.manned.p.s.pframe k = some 1) {st₁ : Shared} (hr : st₁.S = readyBase ∧ st₁.L = ⟨[], []⟩ ∧ KInvCA st₁.S ∧ StoredInv Θf st₁ ∧ HeldAtLeaf st₁.S) :
    Legal 0 (.bootEnter P.params P.locals : Demand Θf) st₁ ∧ ∀ {o : Obs} {w : Edge × Option LVal} {st : Shared}, Succ 0 (.bootEnter P.params P.locals : Demand Θf) st₁ o w st →
      Stands (E.posting ts acts) (entryGround (Φ := []) ts ρ P) plainSense E.manned (fun _ => false) id ⟨P.entryEnv, none, st⟩ := by
  obtain ⟨hst, hps, henv⟩ := h₀
  obtain ⟨hS₁, hL, hk, hstored⟩ := hr
  have hA : st₁.S.A.length = 2 := by rw [hS₁]; decide +kernel
  have hPl : st₁.S.P = [⟨none, .frame 0, 0⟩] := by rw [hS₁]; decide +kernel
  have hzP : st₁.S.P.length = 1 := by rw [hPl]; rfl
  have hD₁ : ∀ r, st₁.S.D r = [] := fun r => by rw [hS₁]; rfl
  have hstk : st₁.S.stk 0 = [0] := by rw [hS₁]; decide +kernel
  have hnF : st₁.S.nF = 1 := by rw [hS₁]; decide +kernel
  have hck : EnterCheck st₁.S 0 [1] := by rw [hS₁]; decide +kernel
  have hpre : EnterPreC st₁.S 0 P.params P.locals := by
    have := (enter_checks hk (upward_ok hu st₁.S.P.length)).2 hck
    rw [hps, hl]; rwa [hzP] at this
  refine ⟨⟨hpre, encap_of_no_entry hL hpre, trivial⟩, fun {o w st} hx => ?_⟩
  have hs' : Succ 0 (.enter [1] E.shape : Demand Θf) st₁ o (result st₁.S (.enter [1] E.shape : Demand Θf) o) st := by
    rw [hps, hl] at hx
    obtain ⟨g₁, g₂, g₃, g₄, g₅, -⟩ := hx
    have hk' : opStepC Θf.ks.toK (.enter [1] (E.shape.at st₁.S.P.length)) 0 st₁.S (.ok st.S) := by rw [hzP]; exact g₃
    exact ⟨g₁, ⟨encap_of_no_entry hL (Guarded.ok_iff.1 hk').1, trivial⟩, hk', g₄, g₅, rfl⟩
  obtain ⟨hH, hV, hsk⟩ := Here.entered hs' (by rw [hS₁]; exact ready_fit) (by decide) hu hk hL hstored (fun e => nomatch (show false = true from e)) ⟨by rw [hS₁]; decide +kernel, fun e => nomatch (show false = true from e)⟩ fun r _ x hx => by rw [hD₁] at hx; cases hx
  rw [hstk, hnF] at hsk
  have ho : ∀ n, onto id n n = id := fun n => funext fun i => by unfold onto; split <;> simp <;> omega
  have hH : Here E.manned.p id id st 0 := by rw [hA, hzP] at hH; rw [show posted₀.A.length = 2 from rfl, show posted₀.P.length = 1 from rfl, ho, ho] at hH; exact hH
  have hS : st.S = enterEffC st₁.S 0 [1] (E.shape.at st₁.S.P.length) := (kout_ok hs'.1 hs'.2.2.1).2.2.2
  have hD : ∀ r, st.S.D r = [] := fun r => by
    rw [hS]; show (if st₁.S.P.length ≤ r then _ else _) = _
    split
    · rfl
    · exact hD₁ r
  have hC : st.S.C.length = 1 := by rw [hS]; show (st₁.S.C.modify _ _).length = 1; rw [List.length_modify, hS₁]; decide +kernel
  have hbase : st.S.P[0]? = some ⟨none, .frame 0, 0⟩ := succ_framed hs' (by rw [hPl]; rfl) rfl
  have hs₂ := hset.2
  rw [ite_eq_right (show ¬ (E.posting ts acts).sent = true from nofun)] at hs₂
  have hs₂ := hs₂.1 _ (mem_endings (n := 0) (E := fun _ => false) fun _ _ => rfl)
  rw [Pat.quit_none] at hs₂
  have hlen : E.manned.p.P.length = 1 + E.shape.length := by simp [Front.manned, Pat.extend, posted₀, grafts]; omega
  have hun : ∀ k < E.manned.p.P.length, E.manned.p.s.I k = .uninit := fun k hk => by
    rw [hlen] at hk
    show ([InitSt.uninit] ++ List.replicate E.shape.length InitSt.uninit).getD k InitSt.uninit = InitSt.uninit
    rw [show [InitSt.uninit] ++ List.replicate E.shape.length InitSt.uninit = List.replicate (1 + E.shape.length) InitSt.uninit from List.replicate_append_replicate (n := 1), List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hk]; rfl
  refine ⟨rfl, ⟨fun _ _ => rfl, by simp [Front.posting, Front.manned, Pat.extend, posted₀]; omega⟩, ?_, fun k hk hlf => ?_, fun x => ?_, fun e he => ?_, fun _ _ => rfl, nofun, fun _ => ⟨hC, rfl⟩, fun l hl => ?_, fun _ i j hij _ => hij, ⟨Nat.zero_le _, fun q hq => ?_, nofun, nofun⟩⟩
  · rw [Pat.quit_none]
    refine ⟨hH, fun i y n hi hy ya hh => ?_, fun k hk hne => ?_, fun o ho i hi => Nat.lt_of_lt_of_le ho hi.1, fun r _ _ => hD r, fun e => absurd (show false = true from e) nofun⟩
    · have := hs₂.2.1 i (lt_of_getElem? hy) hi y hy ya
      rw [hh] at this; exact absurd this (Nat.not_lt_zero _)
    · by_cases h : k = 0
      · subst h; exact ⟨_, 0, hbase, rfl⟩
      · exact absurd (hhome k hk h) hne
  · rw [Pass.fills_at hk, Pass.content_free (E := fun _ => false) fun j kd _ _ e => (by cases e)]
    have hnone : E.manned.V.getD k none = none := by
      show (List.replicate _ none).getD k none = none
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [hnone]
    intro e
    have hc := (hH.stored.1.vInvO k).1 (by rw [show st.V k = some 49 from e]; nofun)
    exact absurd (((hH.fit.init k hk hlf).trans (hun k hk)).symm.trans hc.2.2.1) nofun
  · show P.entryEnv x = (look E.names x).map _
    rw [henv]
    cases hlk : look E.names x with
    | none => rfl
    | some v =>
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hlk
      have := (hn t (List.mem_of_find?_eq_some ht)).2
      obtain ⟨n, v⟩ := t
      cases v with
      | data vs => exact congrArg some (congrArg LVal.data ((List.map_congr_left fun v hv => plainCodes_reads.lit (of_decide_eq_true (List.all_eq_true.1 this v hv))).trans (List.map_id' vs)).symm)
      | desig a q => rfl
      | desigs l => exact congrArg some (congrArg LVal.desigs (List.map_id' l).symm)
  · exact inside_mono (by simp [Front.manned, Pat.extend, posted₀]; omega) (hn e he).1
  · cases hl
    exact hsk
  · have hq : q ∈ List.range P.statics.length := hq
    rw [hst] at hq
    cases List.mem_singleton.1 (show q ∈ [0] from hq)
    exact ⟨_, hbase, rfl⟩

/-! ## The status (B1.6; B5.9.1) -/

/-- The data after the O4 of the status, from the place `q`. -/
def Pass.posted (R : Pass) (q : Nat) : Pass := { R with p := R.p.paint [q] [0], V := (R.V.set q none).set 0 (R.V.getD q none) }

/-- **The status can go from the place `q`, by the authority `a`, to the leaf of the base** (B4.6.1, step 3; B5.9.1; S1 §63), whichever created contexts have ended: `q` is a leaf of the frame with a known content without duty, which no created context can change; the leaves move alone, and nothing is held by them. -/
def Pass.posts (R : Pass) (a q : Nat) : Prop := (OptP (R.V.getD q none) (· ≠ 49) False ∧ q ≠ 0 ∧ R.p.s.pframe q = some 1 ∧ R.V.length = R.p.P.length ∧ R.p.solo = false) ∧ (∀ kd ∈ R.kids, kd.leaves q = none ∧ kd.leaves 0 = none) ∧
  (∀ E ∈ R.endings, (R.p.quit E).shifts a q 1 0 ∧ (∀ k < R.p.A.length, ¬ (R.p.quit E).bears q k)) ∧ ∀ k ∈ [q, 0], isLeaf R.p.P k ∧ R.p.s.D k = [] ∧ (∀ z ∈ R.p.P, z.owner ≠ .place k) ∧ ∀ y ∈ R.p.A, y.active = true → y.holder ≠ .place k

instance decPostedPosts (R : Pass) (a q : Nat) : Decidable (R.posts a q) := by unfold Pass.posts; infer_instance

theorem getD_set {A : Type} {l : List A} {i k : Nat} {v d : A} : (l.set i v).getD k d = if k = i ∧ i < l.length then v else l.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = k
  · subst h
    by_cases h' : i < l.length
    · simp [h']
    · simp [h']
  · rw [ite_eq_right h, ite_eq_right fun e => h e.1.symm]

theorem Pat.paint_quit {p : Pat} {src dst : List Nat} {E : Nat → Bool} : (p.paint src dst).quit E = (p.quit E).paint src dst := rfl

variable {G : Loom []} {W : Weave Θf} {U : Ground []} {r : Sense}

/-- **The O4 of the status on the data** (B4.6.1, step 3; B5.9.1), while the created contexts live: it is legal, it touches the own things of the entry only, it is disciplined, and it leads to the next data. -/
theorem Stands.posts {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {pt : Point} (h : Stands G U r R E α pt) (hr : Reads r.v ∧ ∀ i, r.q i = i) (hU : U.ctx = 0 ∧ U.frame = some (1, [0]) ∧ 0 ∈ U.based) {a q : Nat} (hp : R.posts a q) :
    Legal 0 (.transfer (α a) q (α 1) 0 : Demand Θf) pt.st ∧ ∀ o w st', Succ 0 (.transfer (α a) q (α 1) 0 : Demand Θf) pt.st o w st' →
      Aside 0 [] [] pt.st st' ∧ Homeward pt.st.S q 0 ∧ Stands G U r (R.posted q) E α { pt with st := st' } := by
  obtain ⟨⟨hv, hq0, hown, hlen, hsolo⟩, hkids, hsh, hloose⟩ := hp
  obtain ⟨hrv, hrq⟩ := hr
  obtain ⟨hc0, hfr, hba⟩ := hU
  obtain ⟨hsh, hbr⟩ := hsh E (h.ending)
  have hAm := h.among
  rw [hc0] at hAm
  have hH := hAm.here
  have hk := hH.kernel
  have hstk : pt.st.S.stk 0 = [1, 0] := by have := h.lone _ hfr; rwa [hc0] at this
  obtain ⟨z₀, hz₀, hz₀f⟩ := h.grown.2.1 0 hba
  have hnd := hk.1.1.1.nodup
  have hq : q < R.p.P.length := hsh.1.1
  have h0 : 0 < R.p.P.length := hsh.1.2.1
  have loose : ∀ k ∈ [q, 0], Loose pt.st.S k := fun k hk' => by
    obtain ⟨g₁, g₂, g₃, g₄⟩ := hloose k hk'
    have hkl : k < R.p.P.length := by
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exact hq
      · cases List.mem_singleton.1 hk'; exact h0
    have := hH.loose (k := k) ⟨hkl, g₁⟩ g₂ g₃ fun y hy ya => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
      rw [Pat.quit_get] at hi
      obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hi
      obtain ⟨-, -, -, e, e'⟩ := quit_same y₀ E
      rw [e]; exact g₄ y₀ (List.mem_of_getElem? hy₀) (e' ya)
    rwa [hrq] at this
  have lq := loose q (.head _)
  have l0 := loose 0 (.tail _ (.head _))
  have hleg := hH.shift_legal hsh (.inr fun k hk' hb => absurd hb (hbr k (by rw [← Pat.quit_len (p := R.p) (E := E)]; exact hk')))
  rw [hrq, hrq] at hleg
  have fq : pt.st.S.flat.pframe q = some 1 := by
    have := hH.fit.frame (pframe_iff.1 ((S3.pframe_congr (s := R.p.s) (s' := (R.p.quit E).s) rfl q).trans hown))
    rw [hrq, SC.view_top hstk] at this; exact this
  have f0 : pt.st.S.flat.pframe 0 = some 0 := pframe_iff.2 (.frame hz₀ hz₀f)
  refine ⟨hleg, fun o w st' hs => ?_⟩
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = transferEffC pt.st.S 0 q 0 := hS
  have hV : st'.V = moveContents pt.st.S q 0 pt.st.V := hs.2.2.2.1
  obtain ⟨A', k₁, k₂, k₃⟩ := loose_phases (c := 0) (vs := [(q, 0)]) (T := pt.st.S) (V := pt.st.V) (fun v hv => by cases List.mem_singleton.1 hv; exact ⟨lq, l0.leaf.1, l0.leaf.2⟩) (by simpa using hq0)
  have hm : Moved [(q, 0)] pt.st st' := ⟨⟨A', k₁, hS.trans k₂⟩, hV.trans k₃, hs.2.2.2.2.1⟩
  have hk' : KInvCA st'.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs
  have hC : st'.S.C = pt.st.S.C := by rw [hS.trans k₂]
  have hlf : ∀ b, lifeOf st'.S b = lifeOf pt.st.S b := fun b => by unfold lifeOf; rw [hC]
  have hsk : ∀ b, st'.S.stk b = pt.st.S.stk b := fun b => by unfold SC.stk; rw [hC]
  have hAm' := hAm.painted hm hk' (storedInv_preserved hk hH.stored.2 hH.stored.1 hs) hsolo (src := [q]) (dst := [0]) (fun k _ hm' => by rw [hrq] at hm'; exact hm') (fun k _ hm' => by rw [hrq] at hm'; exact hm')
    (fun k hm' => by rw [hrq]; exact hm') (fun k hm' => by rw [hrq]; exact hm')
  refine ⟨(Aside.still (a := 0) (s := pt.st) rfl rfl rfl).painted hm (fun v hv => ?_) (fun v hv => .inl ?_), ?_, h.pay, h.lits, by rw [hc0]; exact hAm', fun k hk₀ hlf' => ?_, h.env, h.inside, h.few, fun j kd hj => ?_, fun hG => ?_, fun l hl => (hsk _).trans (h.lone l hl), h.mono, h.grown.next hs⟩
  · cases List.mem_singleton.1 hv; exact ⟨1, by rw [hstk]; exact .head _, fq⟩
  · cases List.mem_singleton.1 hv; exact ⟨0, by rw [hstk]; exact .tail _ (.head _), f0⟩
  · -- the frame of the base is an ancestor of that of the entry
    show OptP (pt.st.S.flat.pframe q) (fun f => OptP (pt.st.S.flat.pframe 0) (fun g => pt.st.S.ancestorC g f) False) False
    rw [fq, f0]
    refine ⟨SC.mem_frames.2 ⟨0, by rw [hstk]; exact .head _⟩, .inr ?_⟩
    have hpar : pt.st.S.parC 1 = some 0 := by
      rw [ReparentAux.parC_of_mem hnd (d := 0) (by rw [hstk]; exact .head _), hstk]; rfl
    rw [chain_cons hpar (by decide)]; exact .head _
  · have hk₀ : k < R.p.P.length := hk₀
    rw [Pass.fills_at (R := R.posted q) hk₀]
    show match (R.posted q).content E k with | some v => st'.V (r.q k) = some (r.v v) | none => st'.V (r.q k) ≠ some 49
    have hV' : st'.V (r.q k) = if k = 0 then pt.st.V q else if k = q then none else pt.st.V k := by
      rw [hrq, hm.cells]
      show (match ([(q, 0)] : List (Nat × Nat)).find? fun v => decide (v.2 = k) with | some v => pt.st.V v.1 | none => if k ∈ [q] then none else pt.st.V k) = _
      by_cases e : k = 0
      · subst e; rfl
      · rw [ite_eq_right e, List.find?_cons_of_neg (by simpa using fun h => e h.symm), List.find?_nil]
        simp only [List.mem_singleton]
    have free : ∀ (V : Pass) {k : Nat}, V.kids = R.kids → (∀ kd ∈ R.kids, kd.leaves k = none) → V.content E k = V.V.getD k none := fun _ {_} e hk => Pass.content_free fun j kd hj _ _ => hk kd (List.mem_of_getElem? (e ▸ hj))
    have old : ∀ {k}, k < R.p.P.length → isLeaf R.p.P k → match R.content E k with | some v => pt.st.V (r.q k) = some (r.v v) | none => pt.st.V (r.q k) ≠ some 49 := fun {k} hk hl => by
      have := h.contents k hk hl; rwa [Pass.fills_at hk] at this
    rw [hV']
    by_cases e : k = 0
    · subst e
      rw [ite_eq_left rfl, free (R.posted q) rfl fun kd hj => (hkids kd hj).2, show (R.posted q).V.getD 0 none = R.V.getD q none by show ((R.V.set q none).set 0 _).getD 0 none = _; rw [getD_set, ite_eq_left ⟨rfl, by rw [List.length_set, hlen]; exact h0⟩]]
      have := old hq (hloose q (.head _)).1
      rwa [free R rfl fun kd hj => (hkids kd hj).1, hrq] at this
    · rw [ite_eq_right e]
      by_cases e' : k = q
      · subst e'
        rw [ite_eq_left rfl, free (R.posted k) rfl fun kd hj => (hkids kd hj).1, show (R.posted k).V.getD k none = none by show ((R.V.set k none).set 0 _).getD k none = _; rw [getD_set, ite_eq_right fun h => e h.1, getD_set, ite_eq_left ⟨rfl, by rw [hlen]; exact hq⟩]]
        nofun
      · rw [ite_eq_right e', show (R.posted q).content E k = R.content E k from ?_]
        · have := old hk₀ hlf'; rwa [hrq] at this
        · unfold Pass.content
          rw [show (R.posted q).V.getD k none = R.V.getD k none by show ((R.V.set q none).set 0 _).getD k none = _; rw [getD_set, ite_eq_right fun h => e h.1, getD_set, ite_eq_right fun h => e' h.1]]; rfl
  · obtain ⟨u, hu⟩ := h.kids j kd hj
    exact ⟨u, hu.cast, hu.ctx, hu.task, hu.linked, by rw [hlf]; exact hu.known, by rw [hlf]; exact hu.ended, hu.met⟩
  · rw [hC]; exact h.count hG

/-- A leaf that moves alone owns nothing. -/
theorem Loose.bare {S : SC} {x : Nat} (h : Loose S x) : ∀ {r : Nat}, ¬ OwnedIn S.P x r := fun {r} hr => by
  induction hr with
  | @direct q o pl hq ho hp => cases partOf_leaf h.leaf.1 hp; exact h.owns q pl hq ho
  | step _ _ _ ih => exact ih

/-- **After the O7 the status is autonomous in the base** (B1.6; B5.9.1; B7.13), whichever created contexts live. -/
theorem Stands.leaves_status {q : Nat} {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {pt : Point} (h : Stands G U r (R.posted q) E α pt) (hr : Reads r.v ∧ ∀ i, r.q i = i) (hU : U.ctx = 0 ∧ U.frame = some (1, [0]) ∧ 0 ∈ U.based) {a : Nat} (hp : R.posts a q)
    {o : Obs} {w : Edge × Option LVal} {st' : Shared} (hs : Succ 0 (.bootExit : Demand Θf) pt.st o w st') : Autonomous (Θ := Θf) st' 0 := by
  obtain ⟨⟨hv, hq0, hown, hlen, hsolo⟩, hkids, hsh, hloose⟩ := hp
  obtain ⟨hrv, hrq⟩ := hr
  obtain ⟨hc0, hfr, hba⟩ := hU
  obtain ⟨hsh, -⟩ := hsh E (h.ending)
  have hAm := h.among
  rw [hc0] at hAm
  have hH := hAm.here
  have hstk : pt.st.S.stk 0 = [1, 0] := by have := h.lone _ hfr; rwa [hc0] at this
  obtain ⟨z₀, hz₀, hz₀f⟩ := h.grown.2.1 0 hba
  have h0 : 0 < R.p.P.length := hsh.1.2.1
  obtain ⟨g₁, g₂, g₃, g₄⟩ := hloose 0 (.tail _ (.head _))
  have l0 : Loose pt.st.S 0 := by
    have := hH.loose (k := 0) ⟨h0, g₁⟩ g₂ g₃ fun y hy ya => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
      rw [Pat.quit_get] at hi
      obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hi
      obtain ⟨-, -, -, e, e'⟩ := quit_same y₀ E
      rw [e]; exact g₄ y₀ (List.mem_of_getElem? hy₀) (e' ya)
    rwa [hrq] at this
  have hu0 : pt.st.S.flat.Usable 0 := by
    have := hH.fit.usable (q := 0) hH.live ((S3.Usable.congr (s := (R.p.quit E).s) (s' := ((R.posted q).p.quit E).s) rfl rfl rfl).2 hsh.1.2.2.2)
    rwa [hrq] at this
  have f0 : pt.st.S.flat.pframe 0 = some 0 := pframe_iff.2 (.frame hz₀ hz₀f)
  have hI0 : pt.st.S.I 0 = .init := by
    have := hH.fit.init 0 h0 g₁
    rw [hrq] at this
    rw [this]; show ((List.range R.p.P.length).map fun k => if k ∈ [0] then InitSt.init else if k ∈ [q] then .moved else R.p.s.I k).getD 0 .uninit = _
    rw [getD_range h0]; rfl
  have hV0 : pt.st.V 0 ≠ some 49 := by
    have := h.contents 0 h0 g₁
    rw [Pass.fills_at (R := R.posted q) h0, Pass.content_free (R := R.posted q) fun j kd hj _ _ => (hkids kd (List.mem_of_getElem? hj)).2, show (R.posted q).V.getD 0 none = R.V.getD q none by show ((R.V.set q none).set 0 _).getD 0 none = _; rw [getD_set, ite_eq_left ⟨rfl, by rw [List.length_set, hlen]; exact h0⟩], hrq] at this
    cases hq : R.V.getD q none with
    | none => rw [hq] at hv; exact hv.elim
    | some v =>
      rw [hq] at hv this
      have this : pt.st.V 0 = some (r.v v) := this
      rw [this]; exact fun e => hv (hrv.due.1 (Option.some.inj e))
  obtain ⟨hP, -⟩ := exit_pops hH.kernel hs hstk
  obtain ⟨hPl, hdd⟩ := hP.places
  have hne : pt.st.S.flat.pframe 0 ≠ some 1 := by rw [f0]; decide
  have hreg : region st'.S 0 = [0] := by show footprint st'.S.P 0 = _; rw [hPl]; exact footprint_leaf l0.leaf.1 l0.leaf.2
  have hV : st'.V 0 = pt.st.V 0 := hP.cells 0 fun _ _ => hne
  refine ⟨(died hH.kernel hP.pop ⟨hPl, hdd⟩).2 ⟨hu0, hne⟩, fun l hl => ?_, fun s hs' hus => ?_, fun s hs' => ?_⟩
  · rw [hreg] at hl; cases List.mem_singleton.1 hl; rw [hP.rest.1]; exact hI0
  · rw [hPl] at hs'
    obtain rfl : s = 0 := hs'.elim (fun h => partOf_leaf l0.leaf.1 h) fun h => (l0.bare h).elim
    refine ⟨fun c k => Classical.byContradiction fun hn => ?_, by rw [hP.deps, l0.deps]; rfl, fun x y hy ya hh => ?_⟩
    · obtain ⟨-, l, hl, e⟩ := owing_iff.1 ⟨hus, c, k, hn⟩
      rw [hreg] at hl; cases List.mem_singleton.1 hl
      exact hV0 (hV.symm.trans e)
    · rw [hP.auths] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      have key : ((exitG (pt.st.S.view 0) (pt.st.S.view 0).F.tail x z).active = true → z.active = true) ∧ (exitG (pt.st.S.view 0) (pt.st.S.view 0).F.tail x z).holder = z.holder := by
        unfold exitG; split
        · split
          · exact ⟨id, rfl⟩
          · exact ⟨id, rfl⟩
        · exact ⟨nofun, rfl⟩
      exact l0.holds x z hz (key.1 ya) (key.2.symm.trans hh)
  · rw [hPl] at hs'; exact (l0.bare hs').elim

/-! ## The acceptance (B1.7; B7.1) -/

/-- **What is computed for an entry with a status**: its execution on the data, by the public contracts of what it launches, ends normally, in data from which its status goes to the base and its O7 is legal. -/
def Front.Posts (E : Front) (P : Program Θf Empty) (ts : Roll) (a q : Nat) (acts : List (ActDecl × Plan Θf Empty) := []) : Prop :=
  (Upward E.shape ∧ P.locals = E.shape.at 1 ∧ (∀ e ∈ E.names, inside (2 + (tops E.shape).length) e.2 = true ∧ plainLit e.2 = true)) ∧ ((E.posting ts acts).simple (·.isNone) P.entry = true ∧ planLit P.entry = true) ∧
  ((E.posting ts acts).settled E.manned ∧ (∀ k < E.manned.p.P.length, k ≠ 0 → E.manned.p.s.pframe k = some 1) ∧ a < (E.posting ts acts).n) ∧
  match (E.posting ts acts).exec E.sheet.fuel false P.entry [{ R := E.manned }] with
  | some O => ∀ x ∈ O, x.1 = none ∧ x.2.R.posts a q ∧ (E.posting ts acts).settled (x.2.R.posted q) ∧ (x.2.R.posted q).closes
  | none => False

instance Front.decPosts (E : Front) (P : Program Θf Empty) (ts : Roll) (a q : Nat) (acts : List (ActDecl × Plan Θf Empty)) : Decidable (E.Posts P ts a q acts) := by
  unfold Front.Posts Upward
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_))
  split <;> infer_instance

/-- **A program whose tasks keep their public contracts, and whose entry passes its check against them and delivers its status, is accepted with its concurrent terms** (B1.7; B5.9.1; B7.1; B7.13), on each machine: the acceptance covers every interleaving. -/
theorem Front.reporting {E : Front} {acts : List (ActDecl × Plan Θf Empty)} {a q : Nat} (hh : ∀ x ∈ hs, x.Holds) (hP : InitContract P) (hsi : P.Sited) (hfun : P.funs = hs.map (·.F) ∧ ts = roll hs) (h₀ : P.statics = onePost ∧ P.params = [1] ∧ ∀ x, P.entryEnv x = look E.names x)
    (hprep : P.prep = [(0, [0], .modify)]) (hstat : P.status = some { a := a, p := q, r := 1, d := 0 }) (hE : E.Posts P ts a q acts) (hd : (E.posting ts acts).Drawn P.entry) :
    SafeConcurrent (concert (Φ := []) ts) (fun ρ => weaving (entryWeave (Φ := []) ts m ρ [1])) (Ext.empty Θf) m P := by
  obtain ⟨⟨hu, hl, hn⟩, hsim, ⟨hset, hhome, han⟩, hex⟩ := hE
  split at hex
  · rename_i O hO
    have hT : ∀ ρ, Tends (entryWeave (Φ := []) ts m ρ [1]) (E.posting ts acts) (entryGround (Φ := []) ts ρ P) plainSense := fun ρ => entry_tends (G := E.posting ts acts) ⟨⟨fun _ => rfl, fun _ => rfl⟩, plainCodes_reads⟩ ⟨⟨nofun, rfl⟩, rfl, rfl, rfl, rfl, fun x hx => by cases List.mem_singleton.1 hx; show 1 < 2 + _; omega, rfl⟩
    have hS : P.initShared.S = SC.ofS3 (S3.init onePost) := by unfold Program.initShared; rw [h₀.1]
    have hU : ∀ ρ, (entryGround (Φ := []) ts ρ P).ctx = 0 ∧ (entryGround (Φ := []) ts ρ P).frame = some (1, [0]) ∧ 0 ∈ (entryGround (Φ := []) ts ρ P).based := fun ρ => ⟨rfl, rfl, by show 0 ∈ List.range P.statics.length; rw [h₀.1]; decide⟩
    let Ready : Nat → Point → Prop := fun n pt => pt.env = (fun _ => none) ∧ pt.pay = none ∧ if n = 0 then pt.st = P.initShared else ∃ o w, Succ 0 (.bootDerive 0 [0] .modify : Demand Θf) P.initShared o w pt.st
    have calm : ∀ n pt, Ready n pt → pt.st.S.C.length = 1 := fun n pt ⟨_, _, h⟩ => by
      split at h
      · rw [h, hS]; rfl
      · obtain ⟨o, w, h⟩ := h
        rw [(posted_ready hP h₀.1 h).1]; decide +kernel
    refine Front.composed (G := E.posting ts acts) hh hP hsi hfun ⟨⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩ hT hsim hd hO (fun ρ n => ⟨fun as l pt => as = [] ∧ l = [] ∧ Ready n pt, fun as l pt s' ⟨h₀, h₁, h₂⟩ hr => by rw [alone_rests (calm n pt h₂) hr]; exact ⟨h₀, h₁, h₂⟩⟩)
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun ρ n src rg md h as l pt hp => ?_) (fun ρ as l pt hp => ?_) (fun ρ => ?_) ⟨by rw [hstat]; intro t ht; cases ht; exact .head _, by unfold Program.Channeled; rw [hstat]; intro t ht; cases ht; exact nofun⟩
    · rw [hprep] at h
      match n with
      | 0 =>
        cases h
        obtain ⟨has, hl, h₁, h₂, h₃⟩ := hp
        have h₃ : pt.st = P.initShared := h₃
        rw [h₃]
        have hpre : DerivePre (P.initShared.S.view 0) 0 [0] .modify := by rw [hS]; decide +kernel
        exact ⟨⟨hpre, encap_of_no_entry rfl hpre, trivial⟩, fun o w st' hs => ⟨has, hl, h₁, h₂, o, w, hs⟩⟩
      | n + 1 => cases h
    · rw [hprep] at hp
      obtain ⟨rfl, rfl, -, -, o₁, w₁, h₁⟩ := hp
      obtain ⟨g₁, g₂⟩ := posted_starts (ts := ts) (acts := acts) (ρ := ρ) hu hl hn h₀ hset hhome (posted_ready hP h₀.1 h₁)
      exact ⟨g₁, fun o w st' hs => by
        have hst := g₂ hs
        have hsa : Sane [] st' := ⟨hst.among.here.stored.1, hst.among.here.stored.2, hst.among.here.lib, valid_succ (F := []) hs (valid_succ (F := []) h₁ hP.valid)⟩
        exact ⟨⟨_, .head _, rfl, _, .refl, hset, _, _, st'.V, hsa, hsa.overlay, by rw [show ((⟨P.entryEnv, none, st'⟩ : Point).st.over st'.V) = st' from hsa.over]; exact hst⟩, hsa.lib⟩⟩
    · unfold Epilogue
      rw [hstat]
      refine ⟨(E.posting ts acts).facts (entryGround (Φ := []) ts ρ P) plainSense (hT ρ) ((leaving O none).map fun c => { c with R := c.R.posted q }), fun as l pt ho ⟨c, hR, has, env₀, hv, hset', E₁, α, V, hsa, hV, hst⟩ => ?_, fun as l pt ⟨R', hR', _, env₀, _, hp⟩ => ?_⟩
      · obtain ⟨-, hps, hset₂, -⟩ := hex _ (mem_leaving.1 hR)
        rw [show ({ pt with env := env₀ } : Point).st.over V = pt.st from hV.plain hsa.lib] at hst
        obtain ⟨g₁, g₂⟩ := hst.posts ⟨plainCodes_reads, fun _ => rfl⟩ (hU ρ) hps
        have e₁ : α a = a := hst.lits.1 a han
        have e₂ : α 1 = 1 := hst.lits.1 1 (by show 1 < 2 + _; omega)
        rw [e₁, e₂] at g₁ g₂
        refine ⟨g₁, fun o w st' hs => ?_⟩
        obtain ⟨k₁, k₂, k₃⟩ := g₂ o w st' hs
        have hsa' : Sane [] st' := ⟨k₃.among.here.stored.1, k₃.among.here.stored.2, k₃.among.here.lib, valid_succ (F := []) hs hsa.valid⟩
        refine ⟨⟨fun y hy => ?_, Crew.governed_snoc ho.2 (fun d' o' e => ?_) (confinedF _)⟩, _, List.mem_map_of_mem hR, has, env₀, hv, hset₂, E₁, α, st'.V, hsa', hsa'.overlay, by rw [show (({ pt with env := env₀, st := st' } : Point).st.over st'.V) = st' from hsa'.over]; exact k₃⟩
        · rcases List.mem_append.1 hy with hy | hy
          · exact ho.1 y hy
          · cases List.mem_singleton.1 hy; exact k₁
        · cases (show (⟨.op _ (.core (.transfer a q 1 0)) _ _ _, pt.st, st'⟩ : Rec Θf Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); exact .inl k₂
      · obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hR'
        obtain ⟨-, hps, -, hcl⟩ := hex _ (mem_leaving.1 hR)
        obtain ⟨g₁, g₂⟩ := Loom.quits (pt := { pt with env := env₀ }) (hT := hT ρ) plainCodes_reads ⟨rfl, _, _, _, rfl⟩ hcl hp
        obtain ⟨-, E₁, α, V, hsa, hV, hst⟩ := hp
        rw [show ({ pt with env := env₀ } : Point).st.over V = pt.st from hV.plain hsa.lib] at hst
        exact ⟨g₁, fun o w st' hs => ⟨g₂ o w st' hs, hst.leaves_status ⟨plainCodes_reads, fun _ => rfl⟩ (hU ρ) hps hs, .success, nofun⟩⟩
  · exact hex.elim

end

end Ern.Corpus.ControlFlow.Roles
