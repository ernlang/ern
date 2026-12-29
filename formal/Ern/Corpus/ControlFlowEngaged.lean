import Ern.Corpus.ControlFlowSentOff

/-!
# Control flow corpus: a launch and an awaiting on the data (test module)

* `Kid.finds`, `Kid.offers`, `Kid.lends`: what the creator checks at a launch without transfer (B7.3; B7.4): its operands are those of the contract, the roles of the contract are found on them, its precondition holds, the C4 is legal for every formed function of this signature, and the entry needs are satisfied (B7.2.2);
* `Loom.send`, `Loom.send_sound`: the launch; `Loom.await`, `Loom.await_sound`: the C8 that observes the end of a created context (B7.12).

Nothing here consults the body of the launched function. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

/-! ## The operands -/

/-- The designation that the operand `x` is, if it is one. -/
def _root_.Ern.ControlFlow.Entering.names (t : Entering) (x : Nat) : Option (Nat × Nat) := (t.args.find? fun v => decide (v.1 = x)).bind fun v => v.2.desig?

theorem named_of {t : Entering} {x : Nat} : t.named x = (t.names x).getD (0, 0) := rfl

theorem names_on' {t : Entering} {r : Sense} {x : Nat} : (t.on r).names x = (t.names x).map fun d => (r.a d.1, r.q d.2) := by
  unfold Entering.names Entering.on
  simp only [List.find?_map]
  have : ((fun v : Nat × LVal => decide (v.1 = x)) ∘ fun v : Nat × LVal => (v.1, v.2.on r)) = fun v => decide (v.1 = x) := rfl
  rw [this]
  cases t.args.find? fun v => decide (v.1 = x) with
  | none => rfl
  | some v => obtain ⟨n, v⟩ := v; cases v <;> rfl

theorem lent_on {t : Entering} {g : Sig} {r : Sense} : (t.on r).lent g = (t.lent g).map r.a := by
  have : ∀ v : Nat × LVal, g.lends (v.1, v.2.on r) = (g.lends v).map r.a := fun v => by
    unfold Sig.lends
    cases g.params[v.1]? with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      split
      · rfl
      · obtain ⟨n, v⟩ := v; cases v <;> rfl
  unfold Entering.lent Entering.on
  simp only [List.map_append, List.map_map, List.filterMap_map, List.map_filterMap]
  congr 1
  exact filterMap_same fun v _ => this v

theorem boards_on {t : Entering} {g : Sig} {r : Sense} (h : t.Boards g) : (t.on r).Boards g := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨by simpa [Entering.on, Function.comp_def] using h₁, fun v hv => ?_, by simpa [Entering.on] using h₃, by simp [Entering.on, h₄], h₅⟩
  obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
  have := h₂ v hv'
  obtain ⟨n, v⟩ := v
  cases v <;> first | rfl | exact this

/-- Without a parameter by value nothing is transferred (B7.3). -/
theorem moves_none {F : Func Θf Empty} {t : Entering} (h : ∀ q ∈ F.sig.params, q.mode.byValue = false) : F.moves t = [] := by
  unfold Func.moves
  refine List.filterMap_eq_nil_iff.2 fun v _ => ?_
  cases hq : F.sig.params[v.1]? with
  | none => rfl
  | some q => simp only [Option.bind_some]; rw [h q (List.mem_of_getElem? hq)]; rfl

/-! ## The checks of a launch -/

namespace Kid
variable (kd : Kid)

/-- The roles of the contract, as roles of the creator. -/
def sense : Sense := ⟨(kd.ia.getD · 0), (kd.iq.getD · 0), kd.code⟩

/-- The role `i` of the contract is found on the operands, as the contract says (B7.3). -/
def findsAuth (R : Pass) (t : Entering) (i : Nat) : Prop := match kd.K.who[i]? with
  | some (x, false) => (t.names x).map (·.1) = some (kd.ia.getD i 0)
  | some (x, true) => ∃ d ∈ t.names x, R.p.holds d.1 ∧ R.p.s.org d.1 = some (kd.ia.getD i 0)
  | none => False

instance decEngagedFindsAuth (R : Pass) (t : Entering) (i : Nat) : Decidable (kd.findsAuth R t i) := by unfold findsAuth; split <;> infer_instance

/-- The place `k` of the contract is found on the operands. -/
def findsSite (R : Pass) (t : Entering) (k : Nat) : Prop := match kd.K.sites[k]? with
  | some (x, j) => ∃ d ∈ t.names x, d.2 < R.p.P.length ∧ ∃ p ∈ kd.K.sig.params[x]?, p.shape.locate R.p.P d.2 j = some (kd.iq.getD k 0)
  | none => False

instance decEngagedFindsSite (R : Pass) (t : Entering) (k : Nat) : Decidable (kd.findsSite R t k) := by unfold findsSite; split <;> infer_instance

/-- **The operands `t` are those of the contract, and its roles, places and codes are found on them.** -/
def finds (R : Pass) (t : Entering) : Prop := (kd.K.t.on kd.sense = t ∧ lowEntering kd.K.q.A.length kd.K.q.P.length kd.K.t) ∧ (∀ i < kd.K.q.A.length, kd.findsAuth R t i) ∧ (∀ k < kd.K.q.P.length, kd.findsSite R t k) ∧
  (∀ e ∈ kd.K.codes, e.2 < kd.K.q.P.length ∧ (kd.iq.getD e.2 0 < R.p.P.length ∧ isLeaf R.p.P (kd.iq.getD e.2 0)) ∧ ∀ E ∈ endings R.kids.length, R.content E (kd.iq.getD e.2 0) = some (kd.code e.1)) ∧ (∀ e ∈ kd.K.codes, 50 ≤ e.1) ∧ ∀ e ∈ kd.codes, (kd.K.codes.lookup e.1).isSome = true ∧ e.2 ≠ 49

instance decEngagedFinds (R : Pass) (t : Entering) : Decidable (kd.finds R t) := by unfold finds; infer_instance

/-- The place `k` of the contract has the content that the contract asks for, if the created contexts `E` have ended. -/
def fillsAt (R : Pass) (E : Nat → Bool) (k : Nat) : Prop := match kd.K.V.getD k none with
  | some v => R.content E (kd.iq.getD k 0) = some (kd.code v)
  | none => R.content E (kd.iq.getD k 0) ≠ some 49

instance decEngagedFillsAt (R : Pass) (E : Nat → Bool) (k : Nat) : Decidable (kd.fillsAt R E k) := by unfold fillsAt; split <;> infer_instance

/-- **The precondition of the contract holds** (B7.3), on the places and the contents of the creator. -/
def offers (R : Pass) : Prop := (∀ k < kd.K.q.P.length, kd.iq.getD k 0 < R.p.P.length ∧ (R.p.s.pframe (kd.iq.getD k 0) ≠ some 1 ∨ OptP (R.p.P[kd.iq.getD k 0]?) (fun z => z.owner = .frame 1) False) ∧ ∀ E ∈ endings R.kids.length, kd.fillsAt R E k) ∧
  (∀ j < kd.K.q.A.length, kd.ia.getD j 0 < R.p.A.length ∧ ∀ o < kd.K.q.ext, kd.K.q.ext ≤ j → kd.ia.getD o 0 < kd.ia.getD j 0)

instance decEngagedOffers (R : Pass) : Decidable (kd.offers R) := by unfold offers; infer_instance

/-- The need `n` of the contract is satisfied by a yielded role (B7.2.2). -/
def serves (R : Pass) (n : Nat × Mode) : Prop := n.1 < kd.K.q.P.length ∧ ∃ i ∈ kd.received, OptP (R.p.A[i]?) (fun y => n.2.le y.mode) False ∧ ∀ E ∈ endings R.kids.length, Access.Allows (effective (R.p.quit E).s i (kd.iq.getD n.1 0)) n.2

instance decEngagedServes (R : Pass) (n : Nat × Mode) : Decidable (kd.serves R n) := by unfold serves; infer_instance

/-- **The yields are bound as the signature asks, the creation is legal, and the entry needs are satisfied** (B4.4.1; B7.2.2; B7.4; S2 C4). -/
def lends (R : Pass) (t : Entering) : Prop := (t.Fits kd.K.sig ∧ t.Boards kd.K.sig ∧ t.ceded kd.K.sig = kd.received ∧ kd.received = t.lent kd.K.sig ∧ t.dest = none ∧ ∀ q ∈ kd.K.sig.params, q.mode.byValue = false) ∧
  (∀ a ∈ t.ceded kd.K.sig, ∃ b ∈ t.bindings kd.K.sig, b.auth = a) ∧ (∀ i ∈ kd.received, R.p.holds i ∧ ∃ j < kd.K.q.A.length, kd.ia.getD j 0 = i ∧ kd.K.q.hides j) ∧
  (∀ E ∈ endings R.kids.length, (∀ b ∈ t.bindings kd.K.sig, (R.p.quit E).binds b) ∧ (R.p.quit E).cedes kd.K.q (t.ceded kd.K.sig) kd.ia kd.iq) ∧ (∀ n ∈ kd.K.needs, kd.serves R n) ∧ (∀ k ∈ kd.K.eff, k < kd.K.q.P.length) ∧ ∀ k ∈ kd.reach, R.V.getD k none ≠ some 49

instance decEngagedLends (R : Pass) (t : Entering) : Decidable (kd.lends R t) := by unfold lends; infer_instance

end Kid

/-- The data after the launch: the yielded roles are of the new context, and what it can change is unknown. -/
def Pass.sending (R : Pass) (kd : Kid) (x : Option Nat) : Pass where
  p := R.p.give (R.kids.length + 2) kd.received
  V := (List.range R.p.P.length).map fun k => if k ∈ kd.reach then none else R.V.getD k none
  env := bindOn R.env x (some (.data [R.kids.length + 1]))
  kids := R.kids ++ [kd]

/-- The created context of a launch at the site of `H`, for the contract `K`. -/
def Hint.kid (H : Hint) (K : Errand) : Kid := ⟨K, H.ia, H.iq, H.codes, false⟩

/-- **A launch without transfer on the data**, by the public contract of its function only (B7.1; B7.3). -/
def Loom.send (G : Loom) (R : Pass) (cl : Call) (x : Option Nat) (H : Hint) : Option Pass :=
  if G.sent = false ∧ callAll (inside G.n) cl = true ∧ R.kids.length + 1 < 49 then
    match cl.bound (look R.env), cl.fn with
    | some t, .code f => (G.errands f).bind fun K => if ((H.kid K).finds R t ∧ (H.kid K).offers R ∧ (H.kid K).lends R t) ∧ G.settled (R.sending (H.kid K) x) then some (R.sending (H.kid K) x) else none
    | _, _ => none
  else none

section
variable {W : Weave Θf} {G : Loom} {U : Ground} {r : Sense} {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {pt : Point} {t : Entering} {kd : Kid}

theorem mem_of_lookup {l : List (Nat × Nat)} {k v : Nat} (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  exact List.mem_append_right _ (.head _)

theorem quit_home {y : Authority} (h : y.holder = .frame 1) (E : Nat → Bool) : y.quit E = y := by
  obtain ⟨_, _, _, hd, _⟩ := y
  cases (show hd = .frame 1 from h); rfl

/-- **The roles that the contract reads on the operands and on the state are those of the creator** (B7.1; B7.3). -/
theorem Kid.finds.agree (hf : kd.finds R t) (h : Stands G U r R E α pt) (hν : Reads r.v) :
    (∀ i < kd.K.q.A.length, (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).a i = α (kd.ia.getD i 0)) ∧ (∀ k < kd.K.q.P.length, (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).q k = r.q (kd.iq.getD k 0)) ∧
      (∀ v, (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).v v = r.v (kd.code v)) ∧ t.on ⟨α, r.q, r.v⟩ = kd.K.t.on (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st) := by
  obtain ⟨⟨ht, hlow⟩, ha, hq, hc, hc', hcd⟩ := hf
  have hF := h.among.here.fit
  have hk := h.among.here.kernel
  have hw : WF3 pt.st.S.flat := hk.1.1.2
  have hA : ∀ i < kd.K.q.A.length, (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).a i = α (kd.ia.getD i 0) := fun i hi => by
    have := ha i hi
    unfold Kid.findsAuth at this
    show (match kd.K.who[i]? with
      | some (x, false) => ((t.on ⟨α, r.q, r.v⟩).named x).1
      | some (x, true) => (pt.st.S.flat.org ((t.on ⟨α, r.q, r.v⟩).named x).1).getD 0
      | none => 0) = _
    cases hwi : kd.K.who[i]? with
    | none => rw [hwi] at this; exact this.elim
    | some y =>
      obtain ⟨x, b⟩ := y
      rw [hwi] at this
      cases b with
      | false =>
        obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 this
        show ((t.on ⟨α, r.q, r.v⟩).named x).1 = _
        rw [named_of, names_on', hd, ← e]; rfl
      | true =>
        obtain ⟨d, hd, hh, ho⟩ := this
        show (pt.st.S.flat.org ((t.on ⟨α, r.q, r.v⟩).named x).1).getD 0 = _
        rw [named_of, names_on', hd]
        show (pt.st.S.flat.org (α d.1)).getD 0 = _
        obtain ⟨y, hy, ya, yh⟩ := hh.row
        have hyE : (R.p.quit E).A[d.1]? = some y := by
          rw [Pat.quit_get, hy]
          exact congrArg some (quit_home yh E)
        obtain ⟨z, hz, -, hr⟩ := hF.row d.1 y hh.1.1 hyE
        have e₁ : y.origin = some (kd.ia.getD i 0) := by
          have := ho
          unfold S3.org at this
          rw [show R.p.s.A[d.1]? = some y from hy] at this; exact this
        have e₂ := (hr ya).2.1
        rw [e₁] at e₂
        have : pt.st.S.flat.org (α d.1) = some (α (kd.ia.getD i 0)) := by unfold S3.org; rw [show pt.st.S.flat.A[α d.1]? = some z from hz]; exact e₂
        rw [this]; rfl
  have hQ : ∀ k < kd.K.q.P.length, (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).q k = r.q (kd.iq.getD k 0) := fun k hk' => by
    have := hq k hk'
    unfold Kid.findsSite at this
    show (match kd.K.sites[k]? with
      | some (x, j) => ((kd.K.sig.params[x]?).bind fun p => p.shape.locate pt.st.S.P ((t.on ⟨α, r.q, r.v⟩).named x).2 j).getD 0
      | none => 0) = _
    cases hsi : kd.K.sites[k]? with
    | none => rw [hsi] at this; exact this.elim
    | some y =>
      obtain ⟨x, j⟩ := y
      rw [hsi] at this
      obtain ⟨d, hd, hdl, p, hp, hl⟩ := this
      show ((kd.K.sig.params[x]?).bind fun p => p.shape.locate pt.st.S.P ((t.on ⟨α, r.q, r.v⟩).named x).2 j).getD 0 = _
      rw [Option.mem_def.1 hp, named_of, names_on', hd]
      show (p.shape.locate pt.st.S.P (r.q d.2) j).getD 0 = _
      rw [(hF.sites.locate (s := p.shape) hF.order (d := d.2) hdl _ j (Nat.lt_succ_self _)).1, show (R.p.quit E).P = R.p.P from rfl, hl]; rfl
  have hV : ∀ v, (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).v v = r.v (kd.code v) := fun v => by
    show (if v < 50 then v else match kd.K.codes.lookup v with
      | some k => (pt.st.V ((kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).q k)).getD 0
      | none => 0) = _
    unfold Kid.code
    by_cases hv : v < 50
    · rw [ite_eq_left hv, ite_eq_left hv, hν.lit hv]
    · rw [ite_eq_right hv, ite_eq_right hv]
      cases hl : kd.K.codes.lookup v with
      | none =>
        cases hl' : kd.codes.lookup v with
        | none => exact (hν.lit (v := 0) (by omega)).symm
        | some c =>
          have := (hcd (v, c) (mem_of_lookup hl')).1
          rw [hl] at this; cases this
      | some k =>
        obtain ⟨g₁, ⟨g₂, g₃⟩, g₄⟩ := hc (v, k) (mem_of_lookup hl)
        have hco := h.contents _ g₂ g₃
        rw [Pass.fills_at g₂, g₄ E (mem_endings h.few)] at hco
        show (pt.st.V ((kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).q k)).getD 0 = _
        rw [hQ k g₁, show pt.st.V (r.q (kd.iq.getD k 0)) = _ from hco]
        show r.v (kd.code v) = _
        unfold Kid.code; rw [ite_eq_right hv]
  refine ⟨hA, hQ, hV, ?_⟩
  have hon : ∀ (r₁ r₂ : Sense) (t : Entering), (t.on r₁).on r₂ = t.on ⟨r₂.a ∘ r₁.a, r₂.q ∘ r₁.q, r₂.v ∘ r₁.v⟩ := fun r₁ r₂ t => by
    unfold Entering.on
    simp only [List.map_map, Entering.mk.injEq]
    refine ⟨List.map_congr_left fun v _ => ?_, List.map_congr_left fun v _ => rfl, by cases t.dest <;> rfl⟩
    obtain ⟨n, v⟩ := v
    refine Prod.ext rfl ?_
    cases v with
    | data l => exact congrArg LVal.data (List.map_map ..)
    | desig => rfl
    | desigs l => exact congrArg LVal.desigs (List.map_map ..)
  conv => lhs; rw [← ht]
  rw [hon]
  exact hlow.agree (fun i hi => (hA i hi).symm) (fun k hk => (hQ k hk).symm) (funext fun v => (hV v).symm)

/-- The end of the other created contexts does not change what a creation gives. -/
theorem Pat.give_quit {p : Pat} {n : Nat} {ys : List Nat} (hE : E n = false) (hys : ∀ i ∈ ys, p.holds i) : (p.quit E).give (n + 2) ys = (p.give (n + 2) ys).quit E := by
  have : ((p.quit E).give (n + 2) ys).A = ((p.give (n + 2) ys).quit E).A := List.ext_getElem? fun i => by
    rw [Pat.give_get, Pat.quit_get, Pat.quit_get, Pat.give_get]
    cases hy : p.A[i]? with
    | none => rfl
    | some y =>
      show some (if i ∈ ys then _ else _) = some (Authority.quit (if i ∈ ys then _ else _) E)
      by_cases hi : i ∈ ys
      · obtain ⟨y', hy', -, yh⟩ := (hys i hi).row
        cases hy.symm.trans hy'
        rw [ite_eq_left hi, ite_eq_left hi]
        show some ({ y.quit E with holder := .frame (n + 2) } : Authority) = some (if E n = true then _ else _)
        rw [quit_home yh, ite_eq_right (by rw [hE]; exact Bool.false_ne_true)]
      · rw [ite_eq_right hi, ite_eq_right hi]
  show ({ p with A := ((p.quit E).give (n + 2) ys).A } : Pat) = { p with A := ((p.give (n + 2) ys).quit E).A }
  rw [this]

/-- A role that the frame holds itself is one whichever created contexts have ended. -/
theorem Pat.holds.quit {p : Pat} {i : Nat} (h : p.holds i) (E : Nat → Bool) : (p.quit E).holds i := by
  obtain ⟨y, hy, ya, yh⟩ := h.row
  refine ⟨⟨h.1.1, by rw [Pat.quit_len]; exact h.1.2⟩, ?_⟩
  rw [Pat.quit_get, hy]
  show OptP (some (y.quit E)) _ _
  rw [quit_home yh]; exact ⟨ya, yh⟩

/-- The contents after a launch: those that the new context can change are unknown. -/
theorem Pass.sending_content {x : Option Nat} {k : Nat} (hE : E R.kids.length = false) (hk : k < R.p.P.length) :
    (R.sending kd x).content E k = R.content E k ∨ (R.sending kd x).content E k = none ∧ k ∈ kd.reach ∧ R.content E k = R.V.getD k none := by
  unfold Pass.content
  have h₁ : (R.sending kd x).kids.zipIdx = R.kids.zipIdx ++ [(kd, R.kids.length)] := by
    show (R.kids ++ [kd]).zipIdx = _
    rw [List.zipIdx_append]; simp
  have h₂ : ((R.sending kd x).kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none) = R.kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none := by
    rw [h₁, List.findSome?_append]
    have : ([(kd, R.kids.length)].findSome? fun x : Kid × Nat => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none) = none := by
      simp [hE]
    rw [this, Option.or_none]
  rw [h₂]
  cases R.kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none with
  | some v => exact .inl rfl
  | none =>
    have : (R.sending kd x).V.getD k none = if k ∈ kd.reach then none else R.V.getD k none := getD_range hk
    dsimp only
    rw [this]
    by_cases hm : k ∈ kd.reach
    · exact .inr ⟨ite_eq_left hm, hm, rfl⟩
    · exact .inl (ite_eq_right hm)

/-- **The precondition of the contract holds at the launch** (B7.3), on the identities of the creator. -/
theorem Kid.offers.enlisted (hf : kd.finds R t) (ho : kd.offers R) (hl : kd.lends R t) (h : Stands G U r R E α pt) (hG : G.sent = false) (hν : Reads r.v) : kd.K.Enlisted (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st) U.ctx (t.on ⟨α, r.q, r.v⟩) pt.st := by
  obtain ⟨sA, sQ, sV, sT⟩ := hf.agree h hν
  obtain ⟨o₁, o₂⟩ := ho
  obtain ⟨⟨-, -, l₁, l₂, -⟩, -, l₃, l₄, -⟩ := hl
  have hH := h.among.here
  have hE := mem_endings h.few
  have hlent : (t.on ⟨α, r.q, r.v⟩).lent kd.K.sig = kd.received.map α := by rw [lent_on, ← l₂]
  have hcd := hf.2.2.2.2.2
  refine ⟨sT, ?_, hH.live, fun a ha y hy => ?_, fun k hk hlf => ?_, fun v => ?_, hH.lib, hH.stored, ⟨hH.pinned.1, hH.known⟩, fun k hk => ?_, fun o ho i hi => ?_, h.among.clean⟩
  · rw [hlent]
    have := (hH.cede (l₄ E hE).2)
    rw [l₁] at this
    exact this.congr sA sQ
  · rw [hlent] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y', hy', ya, yh⟩ := ((l₃ i hi).1.quit E).row
    obtain ⟨z, hz, -, hr⟩ := hH.fit.row i y' ((l₃ i hi).1.quit E).1.1 hy'
    cases hz.symm.trans hy
    have := (hr ya).2.2.2.1
    rw [yh] at this; exact this
  · obtain ⟨g₁, -, g₂⟩ := o₁ k hk
    have hc := g₂ E hE
    have hlf' : isLeaf R.p.P (kd.iq.getD k 0) := by
      have hs := (hH.cede (l₄ E hE).2).leaf (q := k) hk
      have := hs.2 hlf
      have hen : (entry pt.st.S U.ctx ((t.ceded kd.K.sig).map α)).P = pt.st.S.P := (enter_grafts pt.st.S U.ctx ((t.ceded kd.K.sig).map α) []).2.1
      rw [hen] at this
      exact (hH.fit.leaf (q := kd.iq.getD k 0) g₁).1 this
    have hco := h.contents _ g₁ hlf'
    rw [Pass.fills_at g₁] at hco
    unfold Kid.fillsAt at hc
    rw [sQ k hk]
    cases hv : kd.K.V.getD k none with
    | some v =>
      rw [hv] at hc
      dsimp only at hc
      rw [hc] at hco
      show pt.st.V _ = some ((kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).v v)
      rw [sV]; exact hco
    | none =>
      rw [hv] at hc
      dsimp only at hc
      show pt.st.V _ ≠ some 49
      cases hc' : R.content E (kd.iq.getD k 0) with
      | none => rw [hc'] at hco; exact hco
      | some c =>
        rw [hc'] at hco hc
        rw [show pt.st.V (r.q (kd.iq.getD k 0)) = some (r.v c) from hco]
        exact fun e => hc (congrArg some (hν.due.1 (Option.some.inj e)))
  · rw [sV]
    unfold Kid.code
    split
    · rename_i hv; exact hν.lit hv
    · cases hl : kd.codes.lookup v with
      | none => rw [show r.v ((none : Option Nat).getD 0) = 0 from hν.lit (v := 0) (by omega)]; decide
      | some c =>
        have hc := (hcd (v, c) (mem_of_lookup hl)).2
        have := hν c
        show r.v c < 49
        split at this <;> omega
  · obtain ⟨g₁, g₂, -⟩ := o₁ k hk
    rw [sQ k hk]
    rcases g₂ with hp | hp
    · exact h.among.far _ g₁ fun e => hp ((S3.pframe_congr (s := R.p.s) (s' := (R.p.quit E).s) rfl _).symm.trans e)
    · obtain ⟨z, hz⟩ : ∃ z, R.p.P[kd.iq.getD k 0]? = some z := ⟨_, List.getElem?_eq_getElem g₁⟩
      rw [hz] at hp
      obtain ⟨z', hz', -, hi, -⟩ := hH.fit.spot _ z hz
      rw [show z.owner = .frame 1 from hp] at hi
      exact ⟨z', _, hz', hi⟩
  · have hol := (hH.cede (l₄ E hE).2).extern o ho
    rw [sA o hol.1, sA i hi.2]
    exact h.mono hG _ _ ((o₂ i hi.2).2 o ho hi.1) (o₂ i hi.2).1

/-- **The creation is legal for every formed function of the signature** (B7.3; B7.5; S2 C4). -/
theorem Kid.lends.legal (hl : kd.lends R t) (h : Stands G U r R E α pt) {F : Func Θf Empty} (hs : F.sig = kd.K.sig) (hF : F.Formed) :
    F.departs (t.on ⟨α, r.q, r.v⟩) = .launch (kd.received.map α) F.frame [] ∧ Legal U.ctx (.launch (kd.received.map α) F.frame [] : Demand Θf) pt.st := by
  obtain ⟨⟨hfit, -, l₁, l₂, l₅, l₆⟩, hced, l₃, l₄, -⟩ := hl
  have hH := h.among.here
  have hk := hH.kernel
  have hE := mem_endings h.few
  obtain ⟨B, hB⟩ := running_stack hk hH.live
  have hc : pt.st.S.stk U.ctx ≠ [] := by rw [hB]; nofun
  have hck := (hH.admits (q := kd.K.q) (ia := kd.ia) (iq := kd.iq) (ν := r.v) hfit (l₄ E hE).1 hced (fun d hd => by rw [l₅] at hd; cases hd) (fun d hd => by rw [l₅] at hd; cases hd) (l₄ E hE).2
    fun a ha => by rw [l₁] at ha; obtain ⟨j, -, e, hj⟩ := (l₃ a ha).2; exact ⟨j, e, hj⟩).check
  rw [Entering.ceded_on, l₁] at hck
  have hpre : KPre U.ctx (.launch (kd.received.map α) F.frame [] : Demand Θf) pt.st := (spawn_checks hk (hF.frame_shape _)).2 hck
  refine ⟨?_, hpre, encap_of_no_entry hH.lib hpre, ⟨nofun, nofun⟩⟩
  unfold Func.departs
  rw [hs, lent_on, ← l₂, moves_none (by rw [hs]; exact l₆)]

/-- **The creation is disciplined** (B7.2.2; B7.4; B7.33): nothing is transferred, and the created context has the capability of each entry need of its contract. -/
theorem Kid.lends.lending {C : Crew Θf Empty} (hl : kd.lends R t) (hfi : kd.finds R t) (h : Stands G U r R E α pt) (hν : Reads r.v) {sh : UnitShape} {o : Obs} {w : Edge × Option LVal} {st' : Shared} (hs : Succ U.ctx (.launch (kd.received.map α) sh [] : Demand Θf) pt.st o w st')
    {f : Nat} (hc : C.cast pt.st.S.C.length = some ⟨f, U.ctx, t.on ⟨α, r.q, r.v⟩, pt.st⟩) (hK : C.tasks f = some kd.K.task) : C.Lending U.ctx (kd.received.map α) sh [] pt.st := by
  obtain ⟨-, sQ, -, -⟩ := hfi.agree h hν
  obtain ⟨-, -, l₃, l₄, l₇, -⟩ := hl
  have hH := h.among.here
  have hk := hH.kernel
  have hE := mem_endings h.few
  obtain ⟨B, hB⟩ := running_stack hk hH.live
  have hstk : pt.st.S.stk U.ctx ≠ [] := by rw [hB]; nofun
  obtain ⟨F, -, -, -⟩ := spawn_facts hk hstk hs
  have hS : st'.S = spawnEff pt.st.S U.ctx (kd.received.map α) (sh.at pt.st.S.P.length) := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hk' : KInvCA st'.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs
  refine ⟨nofun, nofun, fun u K' hu hK' n hn => ?_, fun u K' hu hK' v _ hv => ?_, nofun⟩
  · rw [hc] at hu; cases hu
    rw [hK] at hK'; cases hK'
    obtain ⟨n, hn', rfl⟩ := List.mem_map.1 (show n ∈ kd.K.needs.map _ from hn)
    obtain ⟨g₁, i, hi, g₂, g₃⟩ := l₇ n hn'
    obtain ⟨y, hy, ya, yh⟩ := (l₃ i hi).1.row
    rw [hy] at g₂
    have hyE : (R.p.quit E).A[i]? = some y := by rw [Pat.quit_get, hy]; exact congrArg some (quit_home yh E)
    have hii := ((l₃ i hi).1.quit E).1
    obtain ⟨z, hz, hza, hr⟩ := hH.fit.row i y hii.1 hyE
    have za := hza.trans ya
    have zm : n.2.le z.mode := by rw [(hr ya).1]; exact g₂
    have hzl := lt_of_getElem? hz
    show Access.Allows (cap (spawnEff pt.st.S U.ctx (kd.received.map α) (sh.at pt.st.S.P.length)) pt.st.L.reg pt.st.S.C.length ((kd.K.sense _ pt.st).q n.1)) n.2
    rw [← hS, sQ n.1 g₁]
    have hz' : st'.S.A[α i]? = some { z with holder := .frame pt.st.S.nF } := by
      rw [F.old _ hzl, hz]; exact congrArg some (ite_eq_left (List.mem_map_of_mem hi))
    have htop : (st'.S.view pt.st.S.C.length).top = pt.st.S.nF := SC.view_top (rest := []) (by rw [F.stk, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl])
    refine cap_covers_of hk'.1.1.1 (.base (y := { z with holder := .frame pt.st.S.nF }) (fun e he => by rw [hH.lib] at he; cases he) hz' za zm (by rw [htop])) ?_
    have e₁ : effective st'.S.flat (α i) (r.q (kd.iq.getD n.1 0)) = effective pt.st.S.flat (α i) (r.q (kd.iq.getD n.1 0)) := by
      rw [← entered_effective (S := pt.st.S) (c := U.ctx) (ps := kd.received.map α) (ls := sh.at pt.st.S.P.length) hzl]
      exact effective_of_A (by rw [hS]; rfl) _ _
    have hq : kd.iq.getD n.1 0 < R.p.P.length := ((l₄ E hE).2.2.2.1.1 n.1 g₁).1
    rw [e₁, hH.fit.eff_own hk (.base hyE ya (Mode.le_refl _) yh) hii hq]
    exact g₃ E hE
  · rw [hc] at hu; cases hu
    rw [hK] at hK'; cases hK'
    cases hv

/-- **A launch of the plan on the data is a launch of the plan that is executed** (B7.3; B7.5): the precondition of the contract, the legality and the discipline of the C4 hold, for every formed function of the signature, and its success leads to the points of the next data. -/
theorem Loom.send_sound {m : Mach} {hT : Tends W G U r} {R' : Pass} {cl : Call} {x : Option Nat} {H : Hint} (hs : G.send R cl x H = some R') : Sending W m (G.fact U r hT R) (onCall (LVal.on r) cl) x (G.fact U r hT R') := by
  unfold Loom.send at hs
  split at hs
  · rename_i hc
    obtain ⟨hG, hcl, hlen⟩ := hc
    split at hs
    · rename_i t f ht hfn
      obtain ⟨K, hK, hs⟩ := Option.bind_eq_some_iff.1 hs
      split at hs
      · rename_i hcond
        obtain ⟨⟨hfi, hof, hle⟩, hset'⟩ := hcond
        cases hs
        refine ⟨f, K.task, by show onCallee _ cl.fn = _; rw [hfn]; rfl, hT.tasks.2.2 f K hK, ?_⟩
        rintro l pt ho ⟨hset, E, α, hst⟩
        rw [hT.ctx]
        have hν := hT.known.reads
        have hH := hst.among.here
        have hk := hH.kernel
        obtain ⟨hcnt, hc0⟩ := hst.count hG
        have hEn : E R.kids.length = false := hst.few _ (Nat.le_refl _)
        have hE := mem_endings hst.few
        obtain ⟨-, sQ, sV, -⟩ := hfi.agree hst hν
        have hys : ∀ i ∈ (H.kid K).received, R.p.holds i := fun i hi => (hle.2.2.1 i hi).1
        refine ⟨t.on ⟨α, r.q, r.v⟩, by rw [call_agree (fun v hv => (on_agree hst.lits.1 hv).symm) hcl, bound_on hst.env, ht]; rfl, hT.assoc _ _ _, boards_on hle.1.2.1, hof.enlisted hfi hle hst hG hν, fun F hF₁ hF₂ => ?_⟩
        obtain ⟨hdep, hleg⟩ := hle.legal hst hF₁ hF₂
        rw [hdep]
        refine ⟨hleg, fun o w st' _ hsu hcast => ?_⟩
        obtain ⟨B, hB⟩ := running_stack hk hH.live
        have hstk : pt.st.S.stk U.ctx ≠ [] := by rw [hB]; nofun
        obtain ⟨Fa, hV, hL, hw⟩ := spawn_facts hk hstk hsu
        have hsolo : R.p.solo = false := by
          have := hset.2
          rw [ite_eq_right (by rw [hG]; exact Bool.false_ne_true)] at this
          exact (this.1 E hE).1
        obtain ⟨hAs, hAm⟩ := hst.among.sent (n := R.kids.length) hsolo (fun i hi => (hys i hi).quit E) hsu (by unfold kidOf; omega)
        rw [Pat.give_quit hEn hys] at hAm
        obtain ⟨p₁, p₂⟩ := hT.plain hG
        have hsk : st'.S.stk U.ctx = pt.st.S.stk U.ctx := by rw [Fa.stk]; exact ite_eq_left Fa.creator
        have hlv := live_iff_life.1 (live_top hH.live)
        refine ⟨hT.owed ho ⟨⟨w, hsu⟩, hk, by rw [p₁, p₂]; exact hAs, hle.lending hfi hst hν hsu hcast (hT.tasks.2.2 f K hK), by rw [Fa.life _ (by rw [hlv]; nofun)]; exact hlv, hst.home hset hT, hst.lone, hst.among.clean, hst.grown, hH.known, fun e => by rw [hG] at e; cases e⟩, hset', E, α, ?_⟩
        have hlA : (R.sending (H.kid K) x).p.A.length = R.p.A.length := Pat.give_len
        obtain ⟨n₁, n₂⟩ := env_next (x := x) (v := some (.data [R.kids.length + 1])) (α' := α) (n' := (R.sending (H.kid K) x).p.A.length) hst.env hst.inside (fun _ _ => rfl) (Nat.le_of_eq hlA.symm) fun u hu => by cases hu; rfl
        refine ⟨hst.pay, ⟨hst.lits.1, by rw [hlA]; exact hst.lits.2⟩, hAm, fun k hk' hlf => ?_, ?_, n₂, fun j hj => hst.few j (by
          have : (R.sending (H.kid K) x).kids.length = R.kids.length + 1 := by show (R.kids ++ [_]).length = _; simp
          omega), fun j kd hj => ?_, fun _ => ⟨by
          show _ = 1 + (R.kids ++ [_]).length
          rw [Fa.len, hcnt]; simp; omega, hc0⟩, fun g hg => by rw [← hst.lone g hg]; exact hsk, fun hG i j hij hj => hst.mono hG i j hij (hlA ▸ hj), Nat.le_trans hst.grown (succ_extends hsu).len⟩
        · -- the contents
          have hco := hst.contents k hk' hlf
          rw [Pass.fills_at (R := R) hk'] at hco
          rw [Pass.fills_at (R := R.sending (H.kid K) x) hk']
          rw [hV]
          rcases Pass.sending_content (kd := H.kid K) (x := x) hEn hk' with e | ⟨e, hre, e'⟩
          · rw [e]; exact hco
          · rw [e]
            show pt.st.V (r.q k) ≠ some 49
            rw [e'] at hco
            have hne := hle.2.2.2.2.2.2 k hre
            cases hv : R.V.getD k none with
            | none => rw [hv] at hco; exact hco
            | some c =>
              rw [hv] at hco hne
              rw [show pt.st.V (r.q k) = some (r.v c) from hco]
              exact fun e => hne (congrArg some (hν.due.1 (Option.some.inj e)))
        · intro y
          have := n₁ y
          rw [hw, hcnt]
          have hlit : LVal.on ⟨α, r.q, r.v⟩ (.data [R.kids.length + 1]) = .data [1 + R.kids.length] := by
            show LVal.data [r.v (R.kids.length + 1)] = _
            rw [hν.lit (by omega), Nat.add_comm]
          rw [Option.map_some, hlit] at this; exact this
        · -- the created contexts
          rcases Nat.lt_or_ge j R.kids.length with hj' | hj'
          · rw [show (R.sending (H.kid K) x).kids[j]? = R.kids[j]? from List.getElem?_append_left hj'] at hj
            obtain ⟨u, hu⟩ := hst.kids j kd hj
            exact ⟨u, hu.cast, hu.ctx, hu.task, hu.linked, by rw [Fa.life _ hu.known]; exact hu.known, by rw [Fa.life _ hu.known]; exact hu.ended, hu.met⟩
          · have hjl := lt_of_getElem? hj
            have : (R.sending (H.kid K) x).kids.length = R.kids.length + 1 := by show (R.kids ++ [_]).length = _; simp
            obtain rfl : j = R.kids.length := by omega
            rw [show (R.sending (H.kid K) x).kids[R.kids.length]? = some (H.kid K) from by show (R.kids ++ [_])[_]? = _; simp] at hj
            cases hj
            have hkid : pt.st.S.C.length = kidOf R.kids.length := by unfold kidOf; omega
            refine ⟨⟨f, U.ctx, t.on ⟨α, r.q, r.v⟩, pt.st⟩, by rw [hT.tasks.2.1, ← hkid]; exact hcast, hkid, by rw [hT.tasks.1]; exact hT.tasks.2.2 f K hK, ⟨fun t' ht' => sQ t' (hle.2.2.2.2.2.1 t' ht'), fun t' _ v _ => sV v, by rw [lent_on, ← hle.1.2.2.2.1]⟩, by rw [← hkid, Fa.fresh]; nofun, ?_, fun e => by cases e⟩
            rw [← hkid, Fa.fresh, hEn]; exact ⟨nofun, nofun⟩
      · cases hs
    · cases hs
  · cases hs

end

/-! ## The observation of an end (B7.12) -/

/-- The data once the `j`-th created context has been awaited: what it had received is ended with it, and its contents are those that its contract leaves. -/
def Pass.awaited (R : Pass) (j : Nat) (kd : Kid) : Pass where
  p := R.p.quit fun n => decide (n = j)
  V := (List.range R.p.P.length).map fun k => (kd.leaves k).getD (R.V.getD k none)
  env := R.env
  kids := R.kids.set j { kd with met := true }

/-- **An awaiting on the data** (B7.12; S2 C8): the target is the `j`-th created context, whose end only gives the next data. -/
def Loom.await (G : Loom) (R : Pass) (o : Opd) : Option Pass :=
  if G.sent = false ∧ Opd.All (inside G.n) o = true then
    match (o.eval (look R.env)).bind LVal.one? with
    | some (j + 1) => (R.kids[j]?).bind fun kd =>
        if j + 1 < 49 ∧ (∀ E ∈ endings R.kids.length, E j = true → (R.awaited j kd).p.quit E = R.p.quit E ∧ (R.awaited j kd).fills E = R.fills E) ∧ G.settled (R.awaited j kd) then some (R.awaited j kd) else none
    | _ => none
  else none

section
variable {W : Weave Θf} {G : Loom} {U : Ground} {r : Sense} {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {pt : Point} {s s' : Shared} {a : Nat}

/-- A step that changes nothing touches the own things of its context only. -/
theorem Aside.still (hS : s'.S = s.S) (hV : s'.V = s.V) (hL : s'.L = s.L) : Aside a [] [] s s' :=
  ⟨fun _ _ hy _ _ => by rw [hS]; exact hy, fun _ _ hy _ => .inl (by rw [← hS]; exact hy), fun _ _ hz => .inl (by rw [← hS]; exact hz), fun r _ _ => by rw [hS, hV]; exact ⟨rfl, fun _ => .rfl, fun _ => ⟨id, id, fun _ => ⟨rfl, rfl⟩⟩⟩,
    fun r hr x hx => .inl (by rw [hS] at hr hx; exact ⟨hr, hx⟩), by rw [hS], hL, nofun, fun _ _ _ => by rw [hS], fun h => by rw [hS]; exact h, nofun⟩

/-- A C8 that succeeds observes a completed context, and changes nothing (S2 C8). -/
theorem join_ok {S S' : SC} {c d : Nat} (h : JoinStep S c d (.ok S')) : lifeOf S d = some .done ∧ S' = S := by
  cases h with
  | ok _ h =>
    refine ⟨?_, rfl⟩
    unfold lifeOf
    cases hx : S.C[d]? with
    | none => rw [hx] at h; exact h.elim
    | some x => rw [hx] at h; exact congrArg some h

/-- **An awaiting of the plan on the data is one of the plan that is executed**: it is legal, whether its target has completed or not, and its success leads to the points of the next data. -/
theorem Loom.await_sound {m : Mach} {hT : Tends W G U r} {R' : Pass} {o : Opd} (ha : G.await R o = some R') : Asks W m (G.fact U r hT R) (onHead (LVal.on r) (.join o)) none (G.fact U r hT R') := by
  unfold Loom.await at ha
  split at ha
  · rename_i hc
    obtain ⟨hG, hin⟩ := hc
    split at ha
    · rename_i j hj
      obtain ⟨kd, hkd, ha⟩ := Option.bind_eq_some_iff.1 ha
      split at ha
      · rename_i hcond
        obtain ⟨hj49, hsame, hset'⟩ := hcond
        cases ha
        rintro l pt ho ⟨hset, E, α, hst⟩
        rw [hT.ctx]
        have hν := hT.known.reads
        have hH := hst.among.here
        have hk := hH.kernel
        obtain ⟨hcnt, hc0⟩ := hst.count hG
        have hjl := lt_of_getElem? hkd
        have hreq : (onHead (LVal.on r) (.join o) : Head Θf Empty).request pt.env = some (.core (.join (j + 1))) := by
          show ((((onOpd (LVal.on r) o).eval pt.env)).bind LVal.one?).map _ = _
          rw [opd_agree (fun v hv => (on_agree hst.lits.1 hv).symm) hin, eval_on hst.env]
          obtain ⟨v, hv, hone⟩ := Option.bind_eq_some_iff.1 hj
          rw [hv]
          cases v with
          | data l =>
            match l, hone with
            | [n], hone =>
              cases hone
              show some (Req.core (Demand.join (r.v (j + 1)))) = _
              rw [hν.lit (by omega)]
          | desig => cases hone
          | desigs => cases hone
        have hlv := live_top hH.live
        have hpre : KPre U.ctx (.join (j + 1) : Demand Θf) pt.st := ⟨hlv, fun e => by have := List.getElem?_eq_none_iff.1 e; omega⟩
        refine ⟨.join (j + 1), hreq, ⟨hpre, encap_of_no_entry hH.lib hpre, trivial⟩, trivial, fun ob w st' _ hs => ?_⟩
        have hstep := hs.2.2.1
        obtain ⟨hd, hS⟩ := join_ok (show JoinStep pt.st.S U.ctx (j + 1) (.ok st'.S) from hstep)
        have hV : st'.V = pt.st.V := hs.2.2.2.1
        have hL : st'.L = pt.st.L := hs.2.2.2.2.1
        have hw : w = (.normal, none) := hs.2.2.2.2.2
        have hst' : st' = pt.st := by
          obtain ⟨S₁, V₁, L₁⟩ := st'
          cases (show S₁ = _ from hS); cases (show V₁ = _ from hV); cases (show L₁ = _ from hL); rfl
        subst hst'
        obtain ⟨u, hu⟩ := hst.kids j kd hkd
        have hEj : E j = true := hu.ended.2 hd
        obtain ⟨e₁, e₂⟩ := hsame E (mem_endings hst.few) hEj
        obtain ⟨p₁, p₂⟩ := hT.plain hG
        refine ⟨by rw [hw], hT.owed ho ⟨⟨w, hs⟩, hk, by rw [p₁, p₂]; exact Aside.still rfl rfl rfl, trivial, live_iff_life.1 hlv, hst.home hset hT, hst.lone, hst.among.clean, hst.grown, hH.known, fun e => by rw [hG] at e; cases e⟩, hset', E, α, ?_⟩
        rw [hw]
        have hlA : (R.awaited j kd).p.A.length = R.p.A.length := Pat.quit_len
        refine ⟨hst.pay, ⟨hst.lits.1, by rw [hlA]; exact hst.lits.2⟩, by rw [e₁]; exact hst.among, by rw [e₂]; exact hst.contents, hst.env, fun t ht => by rw [hlA]; exact hst.inside t ht, fun j' hj' => hst.few j' (by
          have : (R.awaited j kd).kids.length = R.kids.length := List.length_set ..
          omega), fun j' kd' hj' => ?_, fun _ => ⟨by show _ = 1 + (R.kids.set j _).length; rw [List.length_set]; exact hcnt, hc0⟩, hst.lone, fun hG i i' hij hi' => hst.mono hG i i' hij (hlA ▸ hi'), hst.grown⟩
        have hj' : (R.kids.set j { kd with met := true })[j']? = some kd' := hj'
        by_cases e : j' = j
        · subst e
          rw [List.getElem?_set_self hjl] at hj'
          cases hj'
          exact ⟨u, hu.cast, hu.ctx, hu.task, ⟨hu.linked.places, hu.linked.codes, hu.linked.auths⟩, hu.known, hu.ended, fun _ => hEj⟩
        · rw [List.getElem?_set_ne (Ne.symm e)] at hj'
          exact hst.kids j' kd' hj'
      · cases ha
    · cases ha
  · cases ha

end

end Ern.Corpus.ControlFlow.Roles
