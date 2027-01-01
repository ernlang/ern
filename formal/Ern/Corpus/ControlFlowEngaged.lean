import Ern.Corpus.ControlFlowFreight

/-!
# Control flow corpus: a launch and an awaiting on the data (test module)

* `Kid.finds`, `Kid.offers`, `Kid.lends`: what the creator checks at a launch (B7.3; B7.4): its operands are those of the contract, the roles of the contract are found on them, its precondition holds, the C4 or the C5 is legal for every formed function of this signature, and the entry needs are satisfied (B7.2.2);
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
theorem moves_none {F : Func (Θo Φ) Empty} {t : Entering} (h : ∀ q ∈ F.sig.params, q.mode.byValue = false) : F.moves t = [] := by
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
def finds (R : Pass) (t : Entering) : Prop := (kd.K.t.on kd.sense = t.bare kd.K.sig ∧ lowEntering kd.K.q.A.length kd.K.q.P.length kd.K.t) ∧ (∀ i < kd.K.q.A.length, kd.findsAuth R t i) ∧ (∀ k < kd.K.q.P.length, kd.findsSite R t k) ∧
  (∀ e ∈ kd.K.codes, e.2 < kd.K.q.P.length ∧ (kd.iq.getD e.2 0 < R.p.P.length ∧ isLeaf R.p.P (kd.iq.getD e.2 0)) ∧ ∀ E ∈ R.endings, R.content E (kd.iq.getD e.2 0) = some (kd.code e.1)) ∧ (∀ e ∈ kd.K.codes, 50 ≤ e.1) ∧ (∀ e ∈ kd.codes, ((kd.K.codes.lookup e.1).isSome = true ∨ ∃ g ∈ kd.K.gifts, g.2 = e.1) ∧ e.2 ≠ 49) ∧
  ∀ g ∈ kd.K.gifts, ∃ d ∈ t.names g.1, (d.2 < R.p.P.length ∧ isLeaf R.p.P d.2) ∧ ∀ E ∈ R.endings, R.content E d.2 = some (kd.code g.2)

instance decEngagedFinds (R : Pass) (t : Entering) : Decidable (kd.finds R t) := by unfold finds; infer_instance

/-- The place `k` of the contract has the content that the contract asks for, if the created contexts `E` have ended. -/
def fillsAt (R : Pass) (E : Nat → Bool) (k : Nat) : Prop := match kd.K.V.getD k none with
  | some v => R.content E (kd.iq.getD k 0) = some (kd.code v)
  | none => R.content E (kd.iq.getD k 0) ≠ some 49

instance decEngagedFillsAt (R : Pass) (E : Nat → Bool) (k : Nat) : Decidable (kd.fillsAt R E k) := by unfold fillsAt; split <;> infer_instance

/-- **The precondition of the contract holds** (B7.3), on the places and the contents of the creator. -/
def offers (R : Pass) : Prop := (∀ k < kd.K.q.P.length, kd.iq.getD k 0 < R.p.P.length ∧ (R.p.s.pframe (kd.iq.getD k 0) ≠ some 1 ∨ OptP (R.p.P[kd.iq.getD k 0]?) (fun z => z.owner = .frame 1) False) ∧ ∀ E ∈ R.endings, kd.fillsAt R E k) ∧
  (∀ j < kd.K.q.A.length, kd.ia.getD j 0 < R.p.A.length ∧ ∀ o < kd.K.q.ext, kd.K.q.ext ≤ j → kd.ia.getD o 0 < kd.ia.getD j 0)

instance decEngagedOffers (R : Pass) : Decidable (kd.offers R) := by unfold offers; infer_instance

/-- The need `n` of the contract is satisfied by a yielded role (B7.2.2). -/
def serves (R : Pass) (n : Nat × Mode) : Prop := n.1 < kd.K.q.P.length ∧ ∃ i ∈ kd.received, OptP (R.p.A[i]?) (fun y => n.2.le y.mode) False ∧ ∀ E ∈ R.endings, Access.Allows (effective (R.p.quit E).s i (kd.iq.getD n.1 0)) n.2

instance decEngagedServes (R : Pass) (n : Nat × Mode) : Decidable (kd.serves R n) := by unfold serves; infer_instance

/-- The role `k` is a whole storage of the frame, or of the one that it suspends. -/
def _root_.Ern.Corpus.ControlFlow.Roles.Pat.roots (p : Pat) (k : Nat) : Prop := OptP (p.P[k]?) (fun z => z.parent = none ∧ ∀ n, z.owner = .frame n → n = 1 ∨ p.nest = true) False

instance decEngagedRoots (p : Pat) (k : Nat) : Decidable (p.roots k) := by
  unfold Pat.roots
  cases p.P[k]? with
  | none => exact .isFalse id
  | some z => exact match h : z.owner with
    | .frame n => decidable_of_iff (z.parent = none ∧ (n = 1 ∨ p.nest = true)) (and_congr_right fun _ => ⟨fun h' m e => by rw [h] at e; cases e; exact h', fun h' => h' n h⟩)
    | .place _ => decidable_of_iff (z.parent = none) ⟨fun h' => ⟨h', fun _ e => by rw [h] at e; cases e⟩, (·.1)⟩

/-- A launch without value (B4.4.1; B7.4): the yields are bound as the signature asks, and the contract receives whole storages. -/
def plain (R : Pass) (t : Entering) : Prop := (t.Fits kd.K.sig ∧ t.ceded kd.K.sig = kd.received ∧ t.dest = none ∧ ∀ q ∈ kd.K.sig.params, q.mode.byValue = false) ∧ (∀ a ∈ t.ceded kd.K.sig, ∃ b ∈ t.bindings kd.K.sig, b.auth = a) ∧
  (∀ E ∈ R.endings, ∀ b ∈ t.bindings kd.K.sig, (R.p.quit E).binds b) ∧ ∀ k < kd.K.q.P.length, parentOf kd.K.q.P k = none → R.p.roots (kd.iq.getD k 0)

instance decEngagedPlain (R : Pass) (t : Entering) : Decidable (kd.plain R t) := by unfold plain; infer_instance

/-- A launch with values (B7.3–5; S2 C5): each one is a leaf that can be transferred, apart from what is yielded, and the contract gives a code to its content. -/
def laden (R : Pass) (t : Entering) : Prop := (∀ E ∈ R.endings, (∀ i ∈ kd.received, (R.p.quit E).clears kd.received (t.loads kd.K.sig) i) ∧ ∀ k ∈ t.loads kd.K.sig, (R.p.quit E).frees k) ∧
  ((t.loads kd.K.sig).Nodup ∧ ∀ k ∈ t.loads kd.K.sig, (∀ j < kd.K.q.P.length, kd.iq.getD j 0 ≠ k) ∧ ∀ kd' ∈ R.kids, kd'.spares k) ∧ (∀ i < kd.K.sig.params.length, kd.K.sig.valued i = true → ∃ g ∈ kd.K.gifts, g.1 = i) ∧ ∀ q ∈ kd.K.sig.params, q.mode.byValue = true → q.shape = [(none, 0)]

instance decEngagedLaden (R : Pass) (t : Entering) : Decidable (kd.laden R t) := by unfold laden; infer_instance

/-- **The yields and the transfers are those of the signature, the creation is legal, and the entry needs are satisfied** (B4.4.1; B7.2.2; B7.4; S2 C4, C5). -/
def lends (R : Pass) (t : Entering) : Prop := (t.Boards kd.K.sig ∧ kd.received = t.lent kd.K.sig) ∧ (∀ i ∈ kd.received, R.p.holds i ∧ ∃ j < kd.K.q.A.length, kd.ia.getD j 0 = i ∧ kd.K.q.hides j) ∧
  (∀ E ∈ R.endings, (R.p.quit E).cedes kd.K.q kd.received kd.ia kd.iq) ∧ (∀ n ∈ kd.K.needs, kd.serves R n) ∧ ((∀ k ∈ kd.K.eff, k < kd.K.q.P.length) ∧ ∀ k ∈ kd.reach, R.V.getD k none ≠ some 49) ∧ (kd.plain R t ∨ kd.laden R t)

instance decEngagedLends (R : Pass) (t : Entering) : Decidable (kd.lends R t) := by unfold lends; infer_instance

/-- The contract declares the `Atomic` places that it receives, says nothing of their contents, and no value comes from one (S2 C35). -/
def tells (t : Entering) (N : Known) (flags : List Nat) : Prop := (∀ k < kd.K.q.P.length, kd.iq.getD k 0 ∈ flags ↔ k ∈ kd.K.flags) ∧ (∀ k ∈ kd.K.flags, kd.K.V.getD k none = none) ∧ (∀ c ∈ kd.K.codes, c.2 ∉ kd.K.flags) ∧ (∀ k ∈ t.loads kd.K.sig, k ∉ flags) ∧ (∀ g ∈ kd.K.gifts, ∀ d ∈ t.names g.1, d.2 ∉ flags) ∧
  ∀ e ∈ kd.K.near, e.1 + e.2 < kd.K.q.P.length ∧ N.next (kd.iq.getD e.1 0) e.2 = true ∧ kd.iq.getD (e.1 + e.2) 0 = kd.iq.getD e.1 0 + e.2

instance decEngagedTells (t : Entering) (N : Known) (flags : List Nat) : Decidable (kd.tells t N flags) := by unfold tells; infer_instance

end Kid

/-- The operands that a launch transfers, with the authorities that they name (B7.3; B7.5). -/
def _root_.Ern.ControlFlow.Entering.freights (t : Entering) (g : Sig) : List (Nat × Nat) := t.args.filterMap fun v => if g.valued v.1 then v.2.desig? else none

/-- **The launch respects the reserved roles `ds`** (B4.6.2; B5.9.1): none of them is yielded, and the frame exercises another authority, which it holds itself, on each source. -/
def Kid.heeds (kd : Kid) (R : Pass) (t : Entering) (ds : List Nat) : Prop := ∀ x ∈ ds, x ∉ kd.received ∧ ∀ v ∈ t.freights kd.K.sig, v.1 ≠ x ∧ (v.2 < R.p.P.length ∧ isLeaf R.p.P v.2) ∧
  ∀ E ∈ R.endings, (R.p.quit E).holds v.1 ∧ OptP ((R.p.quit E).A[v.1]?) (fun y => y.mode = .modify) False ∧ effective (R.p.quit E).s v.1 v.2 = some .modify

instance decEngagedHeeds (kd : Kid) (R : Pass) (t : Entering) (ds : List Nat) : Decidable (kd.heeds R t ds) := by unfold Kid.heeds; infer_instance

/-- The data after the launch: the yielded roles are of the new context, what it can change is unknown, and the sources `ks` of the values are moved. -/
def Pass.sending (R : Pass) (kd : Kid) (x : Option Nat) (ks : List Nat) : Pass where
  p := (R.p.give (R.kids.length + 2) kd.received).paint ks []
  V := (List.range R.p.P.length).map fun k => if k ∈ kd.reach ∨ k ∈ ks then none else R.V.getD k none
  env := bindOn R.env x (some (.data [R.kids.length + 1]))
  kids := R.kids ++ [kd]

/-- The created context of a launch at the site of `H`, for the contract `K`. -/
def Hint.kid (H : Hint) (K : Errand) : Kid := ⟨K, H.ia, H.iq, H.codes, false⟩

/-- **A launch on the data**, by the public contract of its function only (B7.1; B7.3). -/
def Loom.send (G : Loom Φ) (R : Pass) (cl : Call) (x : Option Nat) (H : Hint) : Option Pass :=
  if G.sent = false ∧ callAll (inside G.n) cl = true ∧ R.kids.length + 1 < 49 then
    match cl.bound (look R.env), cl.fn with
    | some t, .code f => (G.errands f).bind fun K => if ((H.kid K).finds R t ∧ (H.kid K).offers R ∧ (H.kid K).lends R t ∧ (H.kid K).heeds R t G.dest ∧ (H.kid K).tells t G.K G.flags) ∧ G.settled (R.sending (H.kid K) x (t.loads K.sig)) then some (R.sending (H.kid K) x (t.loads K.sig)) else none
    | _, _ => none
  else none

section
variable {Φ : List Nat} {W : Weave (Θo Φ)} {G : Loom Φ} {U : Ground Φ} {r : Sense} {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {pt : Point} {t : Entering} {kd : Kid}

theorem mem_of_lookup {l : List (Nat × Nat)} {k v : Nat} (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  exact List.mem_append_right _ (.head _)

theorem quit_home {y : Authority} (h : y.holder = .frame 1) (E : Nat → Bool) : y.quit E = y := by
  obtain ⟨_, _, _, hd, _⟩ := y
  cases (show hd = .frame 1 from h); rfl

/-- **The roles that the contract reads on the operands and on the state are those of the creator** (B7.1; B7.3). -/
theorem Kid.finds.agree (hf : kd.finds R t) (h : Stands G U r R E α pt) (hν : Reads r.v) :
    (∀ i < kd.K.q.A.length, (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).a i = α (kd.ia.getD i 0)) ∧ (∀ k < kd.K.q.P.length, (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).q k = r.q (kd.iq.getD k 0)) ∧
      (∀ v, (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).v v = r.v (kd.code v)) ∧ (t.on ⟨α, r.q, r.v⟩).bare kd.K.sig = kd.K.t.on (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st) := by
  obtain ⟨⟨ht, hlow⟩, ha, hq, hc, hc', hcd, hgf⟩ := hf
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
      | none => match kd.K.gifts.find? fun g => decide (g.2 = v) with
        | some g => (pt.st.V ((t.on ⟨α, r.q, r.v⟩).named g.1).2).getD 0
        | none => 0) = _
    unfold Kid.code
    by_cases hv : v < 50
    · rw [ite_eq_left hv, ite_eq_left hv, hν.lit hv]
    · rw [ite_eq_right hv, ite_eq_right hv]
      cases hl : kd.K.codes.lookup v with
      | none =>
        dsimp only
        cases hg : kd.K.gifts.find? fun g => decide (g.2 = v) with
        | some g =>
          -- the content of a transferred value
          have hgv : g.2 = v := by simpa using List.find?_some hg
          obtain ⟨d, hd, ⟨g₂, g₃⟩, g₄⟩ := hgf g (List.mem_of_find?_eq_some hg)
          have hco := h.contents _ g₂ g₃
          rw [Pass.fills_at g₂, g₄ E (h.ending)] at hco
          show (pt.st.V ((t.on ⟨α, r.q, r.v⟩).named g.1).2).getD 0 = _
          rw [named_of, names_on', Option.mem_def.1 hd]
          show (pt.st.V (r.q d.2)).getD 0 = _
          rw [show pt.st.V (r.q d.2) = _ from hco]
          show r.v (kd.code g.2) = _
          unfold Kid.code; rw [ite_eq_right (by rw [hgv]; exact hv), hgv]
        | none =>
          cases hl' : kd.codes.lookup v with
          | none => exact (hν.lit (v := 0) (by omega)).symm
          | some c =>
            rcases (hcd (v, c) (mem_of_lookup hl')).1 with h' | ⟨g, hg', e⟩
            · rw [hl] at h'; cases h'
            · exact absurd (List.find?_eq_none.1 hg g hg') (by simpa using e)
      | some k =>
        obtain ⟨g₁, ⟨g₂, g₃⟩, g₄⟩ := hc (v, k) (mem_of_lookup hl)
        have hco := h.contents _ g₂ g₃
        rw [Pass.fills_at g₂, g₄ E (h.ending)] at hco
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
  rw [bare_on, ← ht, hon]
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

/-- The contents after a launch: those that the new context can change are unknown, and the sources of the values have none. -/
theorem Pass.sending_content {x : Option Nat} {ks : List Nat} {k : Nat} (hE : E R.kids.length = false) (hk : k < R.p.P.length) (hsp : k ∈ ks → ∀ kd' ∈ R.kids, kd'.spares k) :
    (k ∈ ks ∧ (R.sending kd x ks).content E k = none) ∨ k ∉ ks ∧ ((R.sending kd x ks).content E k = R.content E k ∨ (R.sending kd x ks).content E k = none ∧ k ∈ kd.reach ∧ R.content E k = R.V.getD k none) := by
  unfold Pass.content
  have h₁ : (R.sending kd x ks).kids.zipIdx = R.kids.zipIdx ++ [(kd, R.kids.length)] := by
    show (R.kids ++ [kd]).zipIdx = _
    rw [List.zipIdx_append]; simp
  have h₂ : ((R.sending kd x ks).kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none) = R.kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none := by
    rw [h₁, List.findSome?_append]
    have : ([(kd, R.kids.length)].findSome? fun x : Kid × Nat => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none) = none := by
      simp [hE]
    rw [this, Option.or_none]
  rw [h₂]
  have hV : (R.sending kd x ks).V.getD k none = if k ∈ kd.reach ∨ k ∈ ks then none else R.V.getD k none := getD_range hk
  by_cases hs : k ∈ ks
  · refine .inl ⟨hs, ?_⟩
    have : (R.kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none) = none := List.findSome?_eq_none_iff.2 fun y hy => by
      split
      · rename_i hc; exact hsp hs y.1 (List.fst_mem_of_mem_zipIdx hy) hc.1
      · rfl
    rw [this]
    exact hV.trans (ite_eq_left (.inr hs))
  · refine .inr ⟨hs, ?_⟩
    cases R.kids.zipIdx.findSome? fun x => if x.1.met = false ∧ E x.2 = true then x.1.leaves k else none with
    | some v => exact .inl rfl
    | none =>
      show (R.sending kd x ks).V.getD k none = R.V.getD k none ∨ (R.sending kd x ks).V.getD k none = none ∧ _ ∧ _
      rw [hV]
      by_cases hm : k ∈ kd.reach
      · exact .inr ⟨ite_eq_left (.inl hm), hm, rfl⟩
      · exact .inl (ite_eq_right fun h => h.elim hm hs)

theorem loads_on {g : Sig} {r : Sense} : (t.on r).loads g = (t.loads g).map r.q := by
  unfold Entering.loads Entering.on
  rw [List.filterMap_map, List.map_filterMap]
  refine filterMap_same fun v _ => ?_
  show (if g.valued v.1 then (v.2.on r).desig?.map (·.2) else none) = _
  split
  · obtain ⟨n, v⟩ := v; cases v <;> rfl
  · rfl

/-- The sources of the transfers of a launch are those of its operands (B7.5). -/
theorem moves_loads {F : Func (Θo Φ) Empty} {g : Sig} (hs : F.sig = g) : (F.moves t).map (·.2.1) = t.loads g := by
  subst hs
  unfold Func.moves Entering.loads
  rw [List.map_filterMap]
  refine filterMap_same fun v _ => ?_
  unfold Sig.valued
  cases F.sig.params[v.1]? with
  | none => rfl
  | some q => simp only [Option.bind_some, Option.any_some]; split <;> cases v.2.desig? <;> rfl

/-- **The yields of a launch are legal** (S1 §72; S2 C4), with values or without. -/
theorem Kid.lends.check (hl : kd.lends R t) (h : Stands G U r R E α pt) : EnterCheck pt.st.S U.ctx (kd.received.map α) := by
  obtain ⟨-, l₃, l₄, -, -, hp⟩ := hl
  have hH := h.among.here
  have hk := hH.kernel
  have hE := h.ending
  rcases hp with ⟨⟨hfit, l₁, l₅, l₆⟩, hced, hb, hrt⟩ | ⟨hc, -⟩
  · have hck := (hH.admits (q := kd.K.q) (ia := kd.ia) (iq := kd.iq) (ν := r.v) hfit (hb E hE) hced (fun d hd => by rw [l₅] at hd; cases hd) (fun d hd => by rw [l₅] at hd; cases hd) (by rw [l₁]; exact l₄ E hE)
      (fun a ha => by rw [l₁] at ha; obtain ⟨j, -, e, hj⟩ := (l₃ a ha).2; exact ⟨j, e, hj⟩) (fun _ k hk₀ hp => by
        have hrt := hrt k hk₀ hp
        unfold Pat.roots at hrt
        cases hz : R.p.P[kd.iq.getD k 0]? with
        | none => rw [hz] at hrt; exact hrt.elim
        | some z =>
          rw [hz] at hrt
          obtain ⟨z', hz', hs⟩ := hH.fit.stem hz
          unfold parentOf; rw [hz']; show z'.parent = none
          rcases hs with this | ⟨_, ⟨_, n, h₁, h₂⟩, _⟩
          · rw [this, hrt.1]; rfl
          · -- a place of the suspended frame, whose parent is known
            obtain ⟨f, rest, -, hfar, -⟩ := h.among.nested ((hrt.2 n h₁).resolve_left h₂)
            obtain ⟨z₁, hz₁, -, hzp⟩ := hfar (kd.iq.getD k 0) (lt_of_getElem? hz) (fun e => by
              have := pframe_iff.2 (.frame (s := (R.p.quit E).s) (show R.p.P[kd.iq.getD k 0]? = some z from hz) h₁)
              rw [this] at e; cases e; exact h₂ rfl)
            cases (show pt.st.S.P[r.q (kd.iq.getD k 0)]? = some z' from hz').symm.trans hz₁
            rw [hzp, show parentOf (R.p.quit E).P (kd.iq.getD k 0) = z.parent by unfold parentOf; rw [show (R.p.quit E).P[kd.iq.getD k 0]? = some z from hz]; rfl, hrt.1]; rfl)).check
    rwa [Entering.ceded_on, l₁] at hck
  · have hsh : ∀ n, ShapeOK n (UnitShape.at [] n).toShape := fun n i hi => (List.not_mem_nil hi).elim
    have := hH.ships (ks := t.loads kd.K.sig) (vs := []) (hc E hE).1 (hc E hE).2 hsh nofun nofun ⟨.nil, .nil⟩ nofun
    exact (spawn_checks hk (hsh _)).1 this.1

/-- The sources of the values, in the state (B7.5): each one moves alone, and they are distinct. -/
theorem Kid.lends.sources (hl : kd.lends R t) (h : Stands G U r R E α pt) : (∀ k ∈ t.loads kd.K.sig, Loose pt.st.S (r.q k) ∧ k < R.p.P.length ∧ (∀ j < kd.K.q.P.length, kd.iq.getD j 0 ≠ k) ∧ (∀ kd' ∈ R.kids, kd'.spares k) ∧ pt.st.S.flat.pframe (r.q k) = some (pt.st.S.view U.ctx).top) ∧ ((t.loads kd.K.sig).map r.q).Nodup := by
  obtain ⟨-, -, -, -, -, hp⟩ := hl
  have hH := h.among.here
  have hE := h.ending
  rcases hp with ⟨⟨-, -, -, l₆⟩, -⟩ | ⟨hc, ⟨hn, hap⟩, -⟩
  · have : t.loads kd.K.sig = [] := List.filterMap_eq_nil_iff.2 fun v _ => ite_eq_right (by
      unfold Sig.valued
      cases hq : kd.K.sig.params[v.1]? with
      | none => nofun
      | some q => rw [Option.any_some, l₆ q (List.mem_of_getElem? hq)]; nofun)
    rw [this]; exact ⟨nofun, .nil⟩
  · refine ⟨fun k hk => ?_, ?_⟩
    · obtain ⟨g₁, ⟨g₂, -⟩, -⟩ := hH.fare ((hc E hE).2 k hk)
      exact ⟨g₁, ((hc E hE).2 k hk).1.1.1, (hap k hk).1, (hap k hk).2, g₂⟩
    · refine List.pairwise_map.2 (hn.imp_of_mem fun {a b} ha hb hne e => hne ?_)
      exact hH.fit.injP a ((hc E hE).2 a ha).1.1.1 b ((hc E hE).2 b hb).1.1.1 e

/-- **The precondition of the contract holds at the launch** (B7.3), on the identities of the creator. -/
theorem Kid.offers.enlisted (hf : kd.finds R t) (ho : kd.offers R) (hl : kd.lends R t) (h : Stands G U r R E α pt) (hva : ∀ l v, pt.st.V l = some v → v < 100) (hG : G.sent = false) (hν : Reads r.v) (hnr : ∀ e ∈ kd.K.near, e.1 + e.2 < kd.K.q.P.length ∧ r.q (kd.iq.getD (e.1 + e.2) 0) = r.q (kd.iq.getD e.1 0) + e.2) : kd.K.flat.Enlisted [] (kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st) U.ctx (t.on ⟨α, r.q, r.v⟩) pt.st := by
  obtain ⟨sA, sQ, sV, sT⟩ := hf.agree h hν
  obtain ⟨o₁, o₂⟩ := ho
  have hck := hl.check h
  obtain ⟨hsrc, hsn⟩ := hl.sources h
  obtain ⟨⟨l₁, l₂⟩, l₃, l₄, -, -, hp⟩ := hl
  have hH := h.among.here
  have hE := h.ending
  have hlent : (t.on ⟨α, r.q, r.v⟩).lent kd.K.flat.sig = kd.received.map α := by show (t.on ⟨α, r.q, r.v⟩).lent kd.K.sig = _; rw [lent_on, ← l₂]
  obtain ⟨hcd, hgf⟩ := hf.2.2.2.2.2
  refine ⟨sT, boards_on l₁, by rw [hlent]; exact hck, ⟨fun y hy => ?_, by rw [loads_on]; exact hsn, fun i hi => ?_⟩, ?_, hH.live, fun a ha y hy => ?_, fun k hk hlf => ?_, fun v => ?_, ⟨hH.stored.1, hH.stored.2, hH.lib, hva⟩, ⟨fun _ _ => ⟨nofun, nofun⟩, nofun⟩, ⟨hH.pinned.1, hH.known⟩, fun k hk => ?_, fun o ho i hi => ?_, h.among.clean, fun e he => (by
    obtain ⟨n₁, n₂⟩ := hnr e he
    rw [sQ _ n₁, sQ _ (Nat.lt_of_le_of_lt (Nat.le_add_right ..) n₁)]; exact n₂)⟩
  · rw [loads_on] at hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    obtain ⟨g₁, g₂, g₃, -⟩ := hsrc k hk
    refine ⟨g₁, fun j hj e => ?_⟩
    rw [sQ j hj] at e
    exact g₃ j hj (hH.fit.injP _ (o₁ j hj).1 k g₂ e)
  · -- the content of a value
    have hi : kd.K.sig.valued i = true := hi
    rcases hp with ⟨⟨-, -, -, l₆⟩, -⟩ | ⟨-, -, hg, -⟩
    · exfalso
      unfold Sig.valued at hi
      cases hq : kd.K.sig.params[i]? with
      | none => rw [hq] at hi; cases hi
      | some q => rw [hq, Option.any_some, l₆ q (List.mem_of_getElem? hq)] at hi; cases hi
    · obtain ⟨g, hg', e⟩ := hg i (by
        unfold Sig.valued at hi
        cases hq : kd.K.sig.params[i]? with
        | none => rw [hq] at hi; cases hi
        | some q => exact lt_of_getElem? hq) hi
      refine ⟨g, hg', e, ?_⟩
      obtain ⟨d, hd, ⟨g₂, g₃⟩, g₄⟩ := hgf g hg'
      have hco := h.contents _ g₂ g₃
      rw [Pass.fills_at g₂, g₄ E hE] at hco
      subst e
      rw [named_of, names_on', Option.mem_def.1 hd]
      show pt.st.V (r.q d.2) = some ((kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).v g.2)
      rw [sV]; exact hco
  · rw [hlent]
    exact (hH.cede (l₄ E hE)).congr sA sQ
  · rw [hlent] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y', hy', ya, yh⟩ := ((l₃ i hi).1.quit E).row
    obtain ⟨z, hz, -, hr⟩ := hH.fit.row i y' ((l₃ i hi).1.quit E).1.1 hy'
    cases hz.symm.trans hy
    have := (hr ya).2.2.2.1
    rw [yh] at this; exact this
  · have hk : k < kd.K.q.P.length := hk
    show match kd.K.V.getD k none with | some v => pt.st.V ((kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).q k) = some ((kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).v v) | none => pt.st.V ((kd.K.sense (t.on ⟨α, r.q, r.v⟩) pt.st).q k) ≠ some 49
    obtain ⟨g₁, -, g₂⟩ := o₁ k hk
    have hc := g₂ E hE
    have hlf' : isLeaf R.p.P (kd.iq.getD k 0) := by
      have hs := (hH.cede (l₄ E hE)).leaf (q := k) hk
      have := hs.2 hlf
      have hen : (entry pt.st.S U.ctx (kd.received.map α)).P = pt.st.S.P := (enter_grafts pt.st.S U.ctx (kd.received.map α) []).2.1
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
  · have hol := (hH.cede (l₄ E hE)).extern o ho
    rw [sA o hol.1, sA i hi.2]
    exact h.mono hG _ _ ((o₂ i hi.2).2 o ho hi.1) (o₂ i hi.2).1

/-- **The creation is legal for every formed function of the signature** (B7.3; B7.5; S2 C4, C5), with its values. -/
theorem Kid.lends.legal (hl : kd.lends R t) (h : Stands G U r R E α pt) {F : Func (Θo Φ) Empty} (hs : F.sig = kd.K.sig) (hF : F.Formed) :
    F.departs (t.on ⟨α, r.q, r.v⟩) = .launch (kd.received.map α) F.frame (F.moves (t.on ⟨α, r.q, r.v⟩)) ∧ Legal U.ctx (.launch (kd.received.map α) F.frame (F.moves (t.on ⟨α, r.q, r.v⟩)) : Demand Θf) pt.st := by
  have hck := hl.check h
  obtain ⟨-, hsn⟩ := hl.sources h
  obtain ⟨⟨l₁, l₂⟩, -, -, -, -, hp⟩ := hl
  have hH := h.among.here
  have hk := hH.kernel
  have hE := h.ending
  refine ⟨by unfold Func.departs; rw [hs, lent_on, ← l₂], ?_⟩
  rcases hp with ⟨⟨-, -, -, l₆⟩, -⟩ | ⟨hc, -, -, hsh⟩
  · rw [moves_none (by rw [hs]; exact l₆)]
    have hpre : KPre U.ctx (.launch (kd.received.map α) F.frame [] : Demand Θf) pt.st := (spawn_checks hk (hF.frame_shape _)).2 hck
    exact ⟨hpre, encap_of_no_entry hH.lib hpre, ⟨nofun, nofun⟩⟩
  · have hb : (t.on ⟨α, r.q, r.v⟩).Boards F.sig := by rw [hs]; exact boards_on l₁
    obtain ⟨p₁, -, p₃, p₄⟩ := launch_positions hF hb
    have hsrcs : (F.moves (t.on ⟨α, r.q, r.v⟩)).map (·.2.1) = (t.loads kd.K.sig).map r.q := by rw [moves_loads hs, loads_on]
    refine hH.ships (ks := t.loads kd.K.sig) (hc E hE).1 (hc E hE).2 hF.frame_shape (fun v hv => ?_) (fun v hv n => p₃ n v hv) ⟨by rw [hsrcs]; exact hsn, p₄⟩ fun v hv => ?_
    · have : v.2.1 ∈ (t.loads kd.K.sig).map r.q := by rw [← hsrcs]; exact List.mem_map_of_mem hv
      obtain ⟨k, hk', e⟩ := List.mem_map.1 this; exact ⟨k, hk', e.symm⟩
    · obtain ⟨x, -, q, a, hq, hm, -, -, e⟩ := p₁ v hv
      rw [e]; exact dock_leaf hF hk hq hm (hsh q (by rw [← hs]; exact List.mem_of_getElem? hq) hm)

/-- **What the creation changes** (B7.5; S1 §63; S2 C4, C5): it is the creation without the values, and their moves. -/
theorem Kid.lends.moved (hl : kd.lends R t) (h : Stands G U r R E α pt) {F : Func (Θo Φ) Empty} (hs : F.sig = kd.K.sig) (hF : F.Formed) {o : Obs} {w : Edge × Option LVal} {st' : Shared} (hsu : Succ U.ctx (.launch (kd.received.map α) F.frame (F.moves (t.on ⟨α, r.q, r.v⟩)) : Demand Θf) pt.st o w st') :
    ∃ o₀ st₀, Succ U.ctx (.launch (kd.received.map α) F.frame [] : Demand Θf) pt.st o₀ w st₀ ∧ Moved (boards pt.st.S (F.moves (t.on ⟨α, r.q, r.v⟩))) st₀ st' ∧ (∀ x, x ∈ (boards pt.st.S (F.moves (t.on ⟨α, r.q, r.v⟩))).map (·.1) ↔ x ∈ (t.loads kd.K.sig).map r.q) ∧
      ∀ v ∈ boards pt.st.S (F.moves (t.on ⟨α, r.q, r.v⟩)), pt.st.S.P.length ≤ v.2 := by
  have hck := hl.check h
  obtain ⟨hsrc, hsn⟩ := hl.sources h
  obtain ⟨⟨l₁, l₂⟩, l₃, -, -, -, hp⟩ := hl
  have hH := h.among.here
  have hk := hH.kernel
  obtain ⟨B, hB⟩ := running_stack hk hH.live
  have hc : pt.st.S.stk U.ctx ≠ [] := by rw [hB]; nofun
  have hpre : KPre U.ctx (.launch (kd.received.map α) F.frame [] : Demand Θf) pt.st := (spawn_checks hk (hF.frame_shape _)).2 hck
  obtain ⟨w₀, st₀, hs₀⟩ := launch_succ (c := U.ctx) (ps := kd.received.map α) (sh := F.frame) (vs := []) ⟨hpre, encap_of_no_entry hH.lib hpre, ⟨nofun, nofun⟩⟩
  have hb : (t.on ⟨α, r.q, r.v⟩).Boards F.sig := by rw [hs]; exact boards_on l₁
  obtain ⟨p₁, -, -, p₄⟩ := launch_positions hF hb
  have hsrcs : (F.moves (t.on ⟨α, r.q, r.v⟩)).map (·.2.1) = (t.loads kd.K.sig).map r.q := by rw [moves_loads hs, loads_on]
  have hP₀ : st₀.S.P = (spawnCreate pt.st.S U.ctx (F.frame.at pt.st.S.P.length)).P := by
    obtain ⟨F₀, -⟩ := spawn_facts hk hc hs₀
    exact F₀.places.trans (spawned_eff (ps := []) (sh := F.frame) hk.1.1.1 hc).places.symm
  obtain ⟨hm, rfl⟩ := loads_facts hk hc hsu hs₀ (fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    exact hH.fit.lenA i (by rw [Pat.quit_len]; exact (l₃ i hi).1.1.2)) (fun v hv => by
    have : v.2.1 ∈ (t.loads kd.K.sig).map r.q := by rw [← hsrcs]; exact List.mem_map_of_mem hv
    obtain ⟨k, hk', e⟩ := List.mem_map.1 this
    rw [← e]; exact (hsrc k hk').1) (fun v hv => by
    obtain ⟨x, -, q, a, hq, hm, -, -, e⟩ := p₁ v hv
    have hsh : q.shape = [(none, 0)] := by
      rcases hp with ⟨⟨-, -, -, l₆⟩, -⟩ | ⟨-, -, -, hsh⟩
      · rw [l₆ q (by rw [← hs]; exact List.mem_of_getElem? hq)] at hm; cases hm
      · exact hsh q (by rw [← hs]; exact List.mem_of_getElem? hq) hm
    rw [hP₀, e]; exact dock_leaf hF hk hq hm hsh) ⟨by rw [hsrcs]; exact hsn, p₄⟩
  refine ⟨_, st₀, hs₀, hm, fun x => ?_, fun v hv => ?_⟩
  · rw [← hsrcs]; unfold boards; rw [List.map_map]; exact Iff.rfl
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv; exact Nat.le_add_right ..

/-- The contract reads the same roles, places and codes in the ordinary reading of the state. -/
theorem Errand.sense_over {K : Errand} {t : Entering} {s : Shared} {V : Content} (hV : Overlay Φ s V) (h₁ : ∀ c ∈ K.codes, (K.sense t s).q c.2 ∉ Φ) (h₂ : ∀ g ∈ K.gifts, (t.named g.1).2 ∉ Φ) : K.sense t (s.over V) = K.sense t s := by
  have : (K.sense t (s.over V)).v = (K.sense t s).v := funext fun n => by
    show (if n < 50 then n else match K.codes.lookup n with
      | some k => (V ((K.sense t s).q k)).getD 0
      | none => match K.gifts.find? fun g => decide (g.2 = n) with
        | some g => (V (t.named g.1).2).getD 0
        | none => 0) = if n < 50 then n else match K.codes.lookup n with
      | some k => (s.V ((K.sense t s).q k)).getD 0
      | none => match K.gifts.find? fun g => decide (g.2 = n) with
        | some g => (s.V (t.named g.1).2).getD 0
        | none => 0
    split
    · rfl
    · cases hl : K.codes.lookup n with
      | some k =>
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hl
        dsimp only
        rw [hV.same _ (h₁ (n, k) (by rw [e]; exact List.mem_append_right _ (.head _)))]
      | none =>
        dsimp only
        cases hf : K.gifts.find? fun g => decide (g.2 = n) with
        | some g => dsimp only; rw [hV.same _ (h₂ g (List.mem_of_find?_eq_some hf))]
        | none => rfl
  show (⟨(K.sense t s).a, (K.sense t s).q, (K.sense t (s.over V)).v⟩ : Sense) = _
  rw [this]

/-- **The creation touches no `Atomic` leaf** (B7.5; S2 C35): what it moves is ordinary, and what it creates is new. -/
theorem Kid.lends.dry {s : Shared} {V : Content} {env : Env} {pay : Option LVal} (hl : kd.lends R t) (hT : ∀ k, r.q k ∈ Φ ↔ k ∈ G.flags) (htl : kd.tells t G.K G.flags) (h : Stands G U r R E α ⟨env, pay, s.over V⟩) {F : Func (Θo Φ) Empty} (hs : F.sig = kd.K.sig) (hF : F.Formed) :
    (.launch (kd.received.map α) F.frame (F.moves (t.on ⟨α, r.q, r.v⟩)) : Demand (Θo Φ)).Dry Φ s U.ctx := by
  obtain ⟨hsrc, hsn⟩ := hl.sources h
  obtain ⟨⟨l₁, l₂⟩, -, -, -, -, hp⟩ := hl
  have hH := h.among.here
  have hk : KInvCA s.S := hH.kernel
  obtain ⟨B, hB⟩ : ∃ B, s.S.stk U.ctx = (s.S.view U.ctx).top :: B := running_stack hk hH.live
  have hsrcs : (F.moves (t.on ⟨α, r.q, r.v⟩)).map (·.2.1) = (t.loads kd.K.sig).map r.q := by rw [moves_loads hs, loads_on]
  refine launch_dry hF (by rw [hs]; exact boards_on l₁) hk (by rw [hB]; nofun) h.grown.2.2.1 (fun v hv => ?_) (by rw [hsrcs]; exact hsn) fun q hq hm => ?_
  · have : v.2.1 ∈ (t.loads kd.K.sig).map r.q := by rw [← hsrcs]; exact List.mem_map_of_mem hv
    obtain ⟨k, hk', e⟩ := List.mem_map.1 this
    rw [← e]; exact ⟨(hsrc k hk').1, fun hF => htl.2.2.2.1 k hk' ((hT k).1 hF)⟩
  · rw [hs] at hq
    rcases hp with ⟨⟨-, -, -, l₆⟩, -⟩ | ⟨-, -, -, hsh⟩
    · rw [l₆ q hq] at hm; cases hm
    · exact hsh q hq hm

/-- **The creation is disciplined** (B7.2.2; B7.4; B7.33): the values move alone, no right of another context reaches them, and the created context has the capability of each entry need of its contract. -/
theorem Kid.lends.lending {C : Crew (Θo Φ) Empty} (hl : kd.lends R t) (hfi : kd.finds R t) {s : Shared} {V : Content} {env : Env} {pay : Option LVal} (hL₀ : s.L = ⟨[], []⟩) (h : Stands G U r R E α ⟨env, pay, s.over V⟩) (hν : Reads r.v) {F : Func (Θo Φ) Empty} (hsg : F.sig = kd.K.sig) (hF : F.Formed) {o : Obs} {w : Edge × Option LVal} {st' : Shared}
    (hsu : Succ U.ctx (.launch (kd.received.map α) F.frame (F.moves (t.on ⟨α, r.q, r.v⟩)) : Demand Θf) (s.over V) o w st')
    {f : Nat} (hc : C.cast s.S.C.length = some ⟨f, U.ctx, t.on ⟨α, r.q, r.v⟩, s⟩) (hK : C.tasks f = some (kd.K.task Φ)) : C.Lending U.ctx (kd.received.map α) F.frame (F.moves (t.on ⟨α, r.q, r.v⟩)) s := by
  obtain ⟨-, sQ, -, -⟩ := hfi.agree h hν
  have sQ : ∀ k < kd.K.q.P.length, (kd.K.sense (t.on ⟨α, r.q, r.v⟩) s).q k = r.q (kd.iq.getD k 0) := sQ
  obtain ⟨o₀, st₀, hs₀, hmv, hsm, -⟩ := hl.moved h hsg hF hsu
  have hleg := (hl.legal h hsg hF).2
  obtain ⟨⟨l₁, l₂⟩, l₃, l₄, l₇, -, hp⟩ := hl
  have hH := h.among.here
  have hk : KInvCA s.S := hH.kernel
  have hE := h.ending
  obtain ⟨B, hB⟩ : ∃ B, s.S.stk U.ctx = (s.S.view U.ctx).top :: B := running_stack hk hH.live
  have hstk : s.S.stk U.ctx ≠ [] := by rw [hB]; nofun
  obtain ⟨F₀, -, -, -⟩ := spawn_facts (st := s.over V) hk hstk hs₀
  have F₀ : Spawned s.S st₀.S U.ctx (kd.received.map α) F.frame := F₀
  have hS₀ : st₀.S = spawnEff s.S U.ctx (kd.received.map α) (F.frame.at s.S.P.length) := (kout_ok hs₀.1 hs₀.2.2.1).2.2.2
  have hS : st'.S = launchEff s.S U.ctx (kd.received.map α) (F.frame.at s.S.P.length) (boards s.S (F.moves (t.on ⟨α, r.q, r.v⟩))) := (kout_ok hsu.1 hsu.2.2.1).2.2.2
  have hk' : KInvCA st'.S := Quiet.succ_kernel (st := s.over V) (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hsu
  obtain ⟨A', hr, hSm⟩ := hmv.kernel
  have hneeds : ∀ u K', C.cast s.S.C.length = some u → C.tasks u.fn = some K' → ∀ n ∈ K'.needs (K'.Lam u) u.creator u.args u.before,
      Access.Allows (cap (launchEff s.S U.ctx (kd.received.map α) (F.frame.at s.S.P.length) (boards s.S (F.moves (t.on ⟨α, r.q, r.v⟩)))) s.L.reg s.S.C.length n.1) n.2 := fun u K' hu hK' n hn => by
    rw [hc] at hu; cases hu
    rw [hK] at hK'; cases hK'
    obtain ⟨n, hn', rfl⟩ := List.mem_map.1 (show n ∈ kd.K.needs.map _ from hn)
    obtain ⟨g₁, i, hi, g₂, g₃⟩ := l₇ n hn'
    obtain ⟨y, hy, ya, yh⟩ := (l₃ i hi).1.row
    rw [hy] at g₂
    have hyE : (R.p.quit E).A[i]? = some y := by rw [Pat.quit_get, hy]; exact congrArg some (quit_home yh E)
    have hii := ((l₃ i hi).1.quit E).1
    obtain ⟨z, hz, hza, hrw⟩ := hH.fit.row i y hii.1 hyE
    have za := hza.trans ya
    have zm : n.2.le z.mode := by rw [(hrw ya).1]; exact g₂
    have hzl := lt_of_getElem? hz
    rw [← hS]
    show Access.Allows (cap st'.S s.L.reg s.S.C.length ((kd.K.sense _ s).q n.1)) n.2
    rw [sQ n.1 g₁]
    have hz₀ : st₀.S.A[α i]? = some { z with holder := .frame s.S.nF } := by
      rw [F₀.old _ hzl, show s.S.A[α i]? = some z from hz]; exact congrArg some (ite_eq_left (List.mem_map_of_mem hi))
    have hz' : st'.S.A[α i]? = some { z with holder := .frame s.S.nF } := by
      obtain ⟨z', k, -, -, -, -, e⟩ := hr.2 _ _ hz₀
      rw [hSm]; exact k.trans (congrArg some (e za))
    have htop : (st'.S.view s.S.C.length).top = s.S.nF := SC.view_top (rest := []) (by
      rw [show st'.S.stk s.S.C.length = st₀.S.stk s.S.C.length by rw [hSm]; rfl, F₀.stk, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl])
    refine cap_covers_of hk'.1.1.1 (.base (y := { z with holder := .frame s.S.nF }) (fun e he => by rw [hL₀] at he; cases he) hz' za zm (by rw [htop])) ?_
    have e₁ : effective st'.S.flat (α i) (r.q (kd.iq.getD n.1 0)) = effective s.S.flat (α i) (r.q (kd.iq.getD n.1 0)) := by
      rw [hSm, hr.effective, ← entered_effective (S := s.S) (c := U.ctx) (ps := kd.received.map α) (ls := F.frame.at s.S.P.length) hzl]
      exact effective_of_A (by rw [hS₀]; rfl) _ _
    have hq : kd.iq.getD n.1 0 < R.p.P.length := ((l₄ E hE).2.2.1.1 n.1 g₁).1
    rw [e₁, show effective s.S.flat (α i) (r.q (kd.iq.getD n.1 0)) = _ from hH.fit.eff_own hk (.base hyE ya (Mode.le_refl _) yh) hii hq]
    exact g₃ E hE
  have hreturns : ∀ u K', C.cast s.S.C.length = some u → C.tasks u.fn = some K' → ∀ v ∈ u.args.args, v.1 ∈ K'.returns → ∀ d ∈ v.2.desig?, ∀ q ∈ List.range s.S.P.length,
      (launchEff s.S U.ctx (kd.received.map α) (F.frame.at s.S.P.length) (boards s.S (F.moves (t.on ⟨α, r.q, r.v⟩)))).flat.Usable q → d.1 ∉ (launchEff s.S U.ctx (kd.received.map α) (F.frame.at s.S.P.length) (boards s.S (F.moves (t.on ⟨α, r.q, r.v⟩)))).D q := fun u K' hu hK' v _ hv => by
    rw [hc] at hu; cases hu
    rw [hK] at hK'; cases hK'
    cases hv
  rcases hp with ⟨⟨-, -, -, l₆⟩, -⟩ | ⟨hcl, -⟩
  · rw [moves_none (by rw [hsg]; exact l₆)] at hneeds hreturns ⊢
    exact ⟨nofun, nofun, hneeds, hreturns, nofun⟩
  · refine hH.lades (ks := t.loads kd.K.sig) (hcl E hE).1 (hcl E hE).2 (fun v hv => ?_) hleg hneeds hreturns
    have : v.2.1 ∈ (t.on ⟨α, r.q, r.v⟩).loads kd.K.sig := by rw [← moves_loads hsg]; exact List.mem_map_of_mem hv
    rw [loads_on] at this
    obtain ⟨k, hk', e⟩ := List.mem_map.1 this; exact ⟨k, hk', e.symm⟩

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
        obtain ⟨⟨hfi, hof, hle, -, htl⟩, hset'⟩ := hcond
        cases hs
        refine ⟨f, K.task Φ, by show onCallee _ cl.fn = _; rw [hfn]; rfl, hT.tasks.2.2 f K hK, ?_⟩
        rintro l pt ho ⟨hset, E, α, V, hsa, hV, hst⟩
        rw [hT.ctx]
        have hν := hT.known.reads
        have hH := hst.among.here
        have hk : KInvCA pt.st.S := hH.kernel
        obtain ⟨hcnt, hc0⟩ := hst.count hG
        have hcnt : pt.st.S.C.length = 1 + R.kids.length := hcnt
        have hEn : E R.kids.length = false := hst.few _ (Nat.le_refl _)
        have hE := hst.ending
        obtain ⟨-, sQ, sV, -⟩ := hfi.agree hst hν
        have sQ : ∀ k < K.q.P.length, (K.sense (t.on ⟨α, r.q, r.v⟩) (pt.st.over V)).q k = r.q ((H.kid K).iq.getD k 0) := sQ
        have sV : ∀ v, (K.sense (t.on ⟨α, r.q, r.v⟩) (pt.st.over V)).v v = r.v ((H.kid K).code v) := sV
        have hgf : ∀ g ∈ K.gifts, ((t.on ⟨α, r.q, r.v⟩).named g.1).2 ∉ Φ := fun g hg hF => by
          obtain ⟨d, hd, -⟩ := hfi.2.2.2.2.2.2 g hg
          rw [named_of, names_on', Option.mem_def.1 hd] at hF
          exact htl.2.2.2.2.1 g hg d hd ((hT.flags d.2).1 hF)
        have hsen : K.sense (t.on ⟨α, r.q, r.v⟩) (pt.st.over V) = K.sense (t.on ⟨α, r.q, r.v⟩) pt.st := Errand.sense_over hV (fun c hc hF => by
          have hF : (K.sense (t.on ⟨α, r.q, r.v⟩) (pt.st.over V)).q c.2 ∈ Φ := hF
          obtain ⟨g₁, -, -⟩ := hfi.2.2.2.1 c hc
          rw [sQ c.2 g₁] at hF
          exact htl.2.2.1 c hc ((htl.1 c.2 g₁).1 ((hT.flags _).1 hF))) hgf
        have hen : K.Enlisted Φ (K.sense (t.on ⟨α, r.q, r.v⟩) pt.st) U.ctx (t.on ⟨α, r.q, r.v⟩) pt.st := by
          have h := hof.enlisted hfi hle hst hV.valid hG hν fun e he => (let ⟨n₁, n₂, n₃⟩ := htl.2.2.2.2.2 e he; ⟨n₁, (congrArg r.q n₃).trans (hT.known.near _ _ n₂)⟩)
          have h : K.flat.Enlisted [] (K.sense (t.on ⟨α, r.q, r.v⟩) (pt.st.over V)) U.ctx (t.on ⟨α, r.q, r.v⟩) (pt.st.over V) := h
          refine (hsen ▸ h).raw hV hsa ⟨fun k hk' => ?_, hst.grown.2.2.1⟩ htl.2.1 fun i hi => ?_
          · rw [← hsen, sQ k hk', hT.flags]; exact htl.1 k hk'
          · obtain ⟨g, hg, e, -⟩ := h.loads.2.2 i hi
            rw [← e]; exact hgf g hg
        rw [hsen] at sQ sV
        have hys : ∀ i ∈ (H.kid K).received, R.p.holds i := fun i hi => (hle.2.1 i hi).1
        refine ⟨t.on ⟨α, r.q, r.v⟩, by rw [call_agree (fun v hv => (on_agree hst.lits.1 hv).symm) hcl, bound_on (r := ⟨α, r.q, r.v⟩) (env := pt.env) hst.env, ht]; rfl, hT.assoc _ _ _, boards_on hle.1.1, hen, fun F hF₁ hF₂ => ?_⟩
        obtain ⟨hdep, hleg⟩ := hle.legal hst hF₁ hF₂
        rw [hdep]
        have hdry := hle.dry hT.flags htl hst hF₁ hF₂
        refine ⟨dry_legal hdry hV hsa.stored (encap_of_no_entry hsa.lib ((dry_kpre hdry).1 hleg.1)) hleg, fun o w s₁ _ hsu₀ hcast => ?_⟩
        obtain ⟨V', hV', hsu, hL'⟩ := dry_step hdry hV (fun _ _ _ e => by cases e) hk hsa.held hsu₀
        have hsa' : Sane Φ s₁ := hsa.next hk hsu₀ (hL'.trans hsa.lib)
        obtain ⟨st', hst₁⟩ : ∃ st', st' = s₁.over V' := ⟨_, rfl⟩
        rw [← hst₁] at hsu
        obtain ⟨B, hB⟩ : ∃ B, pt.st.S.stk U.ctx = (pt.st.S.view U.ctx).top :: B := running_stack hk hH.live
        have hstk : pt.st.S.stk U.ctx ≠ [] := by rw [hB]; nofun
        obtain ⟨o₀, st₀, hs₀, hmv, hsm, hdm⟩ := hle.moved hst hF₁ hF₂ hsu
        have hmv : Moved (boards pt.st.S (F.moves (t.on ⟨α, r.q, r.v⟩))) st₀ st' := hmv
        have hsm : ∀ x, x ∈ (boards pt.st.S (F.moves (t.on ⟨α, r.q, r.v⟩))).map (·.1) ↔ x ∈ (t.loads K.sig).map r.q := hsm
        have hdm : ∀ v ∈ boards pt.st.S (F.moves (t.on ⟨α, r.q, r.v⟩)), pt.st.S.P.length ≤ v.2 := hdm
        obtain ⟨hsrc, -⟩ := hle.sources hst
        obtain ⟨Fa, hVa, hL, hw⟩ := spawn_facts (st := pt.st.over V) hk hstk hs₀
        have Fa : Spawned pt.st.S st₀.S U.ctx ((H.kid K).received.map α) F.frame := Fa
        have hw : w = (.normal, some (.data [pt.st.S.C.length])) := hw
        obtain ⟨A', hrh, hSm⟩ := hmv.kernel
        have hlife : ∀ b, lifeOf st'.S b = lifeOf st₀.S b := fun b => by rw [hSm]; rfl
        have hlenC : st'.S.C.length = pt.st.S.C.length + 1 := by rw [hSm]; exact Fa.len
        have hsrcs : ∀ k < R.p.P.length, r.q k ∈ (boards pt.st.S (F.moves (t.on ⟨α, r.q, r.v⟩))).map (·.1) ↔ k ∈ t.loads K.sig := fun k hk₀ => by
          rw [hsm]
          refine ⟨fun hm => ?_, List.mem_map_of_mem⟩
          obtain ⟨k', hk', e⟩ := List.mem_map.1 hm
          exact hH.fit.injP k' (hsrc k' hk').2.1 k hk₀ e ▸ hk'
        have hnd : ∀ k < R.p.P.length, r.q k ∉ (boards pt.st.S (F.moves (t.on ⟨α, r.q, r.v⟩))).map (·.2) := fun k hk₀ hm => by
          obtain ⟨v, hv, e⟩ := List.mem_map.1 hm
          have := hdm v hv
          have : r.q k < pt.st.S.P.length := hH.fit.lenP k hk₀
          omega
        have hsolo : R.p.solo = false := by
          have := hset.2
          rw [ite_eq_right (by rw [hG]; exact Bool.false_ne_true)] at this
          exact (this.1 E hE).1
        obtain ⟨hAs, hAm⟩ := hst.among.sent (n := R.kids.length) hsolo (fun i hi => (hys i hi).quit E) hs₀ (by unfold kidOf; omega)
        rw [Pat.give_quit hEn hys] at hAm
        have hAs := hAs.painted hmv (fun v hv => by
          obtain ⟨k, hk', e⟩ := List.mem_map.1 ((hsm v.1).1 (List.mem_map_of_mem hv))
          rw [← e]; exact ⟨_, by show _ ∈ pt.st.S.stk U.ctx; rw [hB]; exact .head _, (hsrc k hk').2.2.2.2⟩) fun v hv => .inr (hdm v hv)
        have hAm : Among ((R.sending (H.kid K) x (t.loads K.sig)).p.quit E) α r.q kidOf st' U.ctx :=
          hAm.painted hmv (Quiet.succ_kernel (st := pt.st.over V) (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hsu) (storedInv_preserved (st := pt.st.over V) hk hH.stored.2 hH.stored.1 hsu) hsolo (src := t.loads K.sig) (dst := [])
            (fun k hk₀ hm => (hsrcs k hk₀).1 hm) (fun k hk₀ hm => absurd hm (hnd k hk₀)) (fun k hk₀ => (hsrcs k (hsrc k hk₀).2.1).2 hk₀) nofun
        obtain ⟨p₁, p₂⟩ := hT.plain hG
        have hsk : st'.S.stk U.ctx = pt.st.S.stk U.ctx := by rw [show st'.S.stk U.ctx = st₀.S.stk U.ctx by rw [hSm]; rfl, Fa.stk]; exact ite_eq_left Fa.creator
        have hlv : lifeOf pt.st.S U.ctx = some .live := live_iff_life.1 (live_top hH.live)
        refine ⟨hT.owed ho ⟨⟨w, hsu₀⟩, hk, by rw [p₁, p₂]; exact Aside.raw (hst₁ ▸ hAs) hV hV' ⟨hsa.stored, hsa'.stored⟩ hL', hle.lending hfi hsa.lib hst hν hF₁ hF₂ hsu hcast (hT.tasks.2.2 f K hK), by rw [show lifeOf s₁.S _ = lifeOf st'.S _ by rw [hst₁]; rfl, hlife, Fa.life _ (by rw [hlv]; nofun)]; exact hlv, hst.home hset hT, hst.lone, hst.among.clean, hst.grown.1, hH.known, fun e => by rw [hG] at e; cases e⟩, hset', E, α, V', hsa', hV', ?_⟩
        show Stands G U r _ E α ⟨_, _, s₁.over V'⟩
        rw [← hst₁]
        have hlA : (R.sending (H.kid K) x (t.loads K.sig)).p.A.length = R.p.A.length := Pat.give_len
        obtain ⟨n₁, n₂⟩ := env_next (x := x) (v := some (.data [R.kids.length + 1])) (α' := α) (n' := (R.sending (H.kid K) x (t.loads K.sig)).p.A.length) hst.env hst.inside (fun _ _ => rfl) (Nat.le_of_eq hlA.symm) fun u hu => by cases hu; rfl
        refine ⟨hst.pay, ⟨hst.lits.1, by rw [hlA]; exact hst.lits.2⟩, hAm, fun k hk' hlf => ?_, ?_, n₂, fun j hj => hst.few j (by
          have : (R.sending (H.kid K) x (t.loads K.sig)).kids.length = R.kids.length + 1 := by show (R.kids ++ [_]).length = _; simp
          omega), fun j kd hj => ?_, fun _ => ⟨by
          show _ = 1 + (R.kids ++ [_]).length
          rw [hlenC, hcnt]; simp; omega, hc0⟩, fun g hg => by rw [← hst.lone g hg]; exact hsk, fun hG i j hij hj => hst.mono hG i j hij (hlA ▸ hj), by rw [hst₁]; exact Ground.Rooted.next (s := pt.st) (s' := s₁) hst.grown hsu₀⟩
        · -- the contents
          have hco := hst.contents k hk' hlf
          rw [Pass.fills_at (R := R) hk'] at hco
          rw [Pass.fills_at (R := R.sending (H.kid K) x (t.loads K.sig)) hk']
          have hcell : st'.V (r.q k) = if k ∈ t.loads K.sig then none else V (r.q k) := by
            rw [hmv.cells, hVa]
            unfold loadV
            have : ((boards pt.st.S (F.moves (t.on ⟨α, r.q, r.v⟩))).find? fun v => decide (v.2 = r.q k)) = none := List.find?_eq_none.2 fun v hv e => hnd k hk' (by rw [← of_decide_eq_true e]; exact List.mem_map_of_mem hv)
            rw [this]
            exact ite_congr (propext (hsrcs k hk')) (fun _ => rfl) fun _ => rfl
          show match (R.sending (H.kid K) x (t.loads K.sig)).content E k with
            | some v => st'.V (r.q k) = some (r.v v)
            | none => st'.V (r.q k) ≠ some 49
          rw [hcell]
          rcases Pass.sending_content (kd := H.kid K) (x := x) (ks := t.loads K.sig) hEn hk' (fun hm => (hsrc k hm).2.2.2.1) with ⟨hm, e⟩ | ⟨hm, e | ⟨e, hre, e'⟩⟩
          · rw [e, ite_eq_left hm]; nofun
          · rw [e, ite_eq_right hm]; exact hco
          · rw [e, ite_eq_right hm]
            show V (r.q k) ≠ some 49
            rw [e'] at hco
            have hne := hle.2.2.2.2.1.2 k hre
            cases hv : R.V.getD k none with
            | none => rw [hv] at hco; exact hco
            | some c =>
              rw [hv] at hco hne
              rw [show V (r.q k) = some (r.v c) from hco]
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
          · rw [show (R.sending (H.kid K) x (t.loads K.sig)).kids[j]? = R.kids[j]? from List.getElem?_append_left hj'] at hj
            obtain ⟨u, hu⟩ := hst.kids j kd hj
            exact ⟨u, hu.cast, hu.ctx, hu.task, hu.linked, by rw [hlife, Fa.life _ hu.known]; exact hu.known, by rw [hlife, Fa.life _ hu.known]; exact hu.ended, hu.met⟩
          · have hjl := lt_of_getElem? hj
            have : (R.sending (H.kid K) x (t.loads K.sig)).kids.length = R.kids.length + 1 := by show (R.kids ++ [_]).length = _; simp
            obtain rfl : j = R.kids.length := by omega
            rw [show (R.sending (H.kid K) x (t.loads K.sig)).kids[R.kids.length]? = some (H.kid K) from by show (R.kids ++ [_])[_]? = _; simp] at hj
            cases hj
            have hkid : pt.st.S.C.length = kidOf R.kids.length := by unfold kidOf; omega
            refine ⟨⟨f, U.ctx, t.on ⟨α, r.q, r.v⟩, pt.st⟩, by rw [hT.tasks.2.1, ← hkid]; exact hcast, hkid, by rw [hT.tasks.1]; exact hT.tasks.2.2 f K hK, ⟨fun t' ht' => sQ t' (hle.2.2.2.2.1.1 t' ht'), fun t' _ v _ => sV v, by rw [lent_on, ← hle.1.2]⟩, by rw [← hkid, hlife, Fa.fresh]; nofun, ?_, fun e => by cases e⟩
            rw [← hkid, hlife, Fa.fresh, hEn]; exact ⟨nofun, nofun⟩
      · cases hs
    · cases hs
  · cases hs

theorem declared_bare {env : Env} : ∀ ns : List Need, declared env ns (List.replicate ns.length []) = some (ns.map (⟨·, []⟩))
  | [] => rfl
  | n :: ns => by
    show (routeOf env []).bind (fun R => (declared env ns (List.replicate ns.length [])).map (⟨n, R⟩ :: ·)) = _
    rw [declared_bare ns]; rfl

theorem moves_freights {F : Func (Θo Φ) Empty} {g : Sig} (hs : F.sig = g) : (F.moves t).map (fun v => (v.1, v.2.1)) = t.freights g := by
  subst hs
  unfold Func.moves Entering.freights
  rw [List.map_filterMap]
  refine filterMap_same fun v _ => ?_
  unfold Sig.valued
  cases F.sig.params[v.1]? with
  | none => rfl
  | some q => simp only [Option.bind_some, Option.any_some]; split <;> cases v.2.desig? <;> rfl

theorem freights_on {g : Sig} {r : Sense} : (t.on r).freights g = (t.freights g).map fun v => (r.a v.1, r.q v.2) := by
  unfold Entering.freights Entering.on
  rw [List.filterMap_map, List.map_filterMap]
  refine filterMap_same fun v _ => ?_
  show (if g.valued v.1 then (v.2.on r).desig? else none) = _
  split
  · obtain ⟨n, v⟩ := v; cases v <;> rfl
  · rfl

/-- **A launch that respects the reserved roles on the data respects their authorities in the state** (B4.6.2), with one route for each value. -/
theorem Loom.send_heeds {hT : Tends W G U r} {R' : Pass} {cl : Call} {x : Option Nat} {H : Hint} {f : Nat} {K : Errand} {F : Func (Θo Φ) Empty} (hs : G.send R cl x H = some R') (hf : cl.fn = .code f) (hK : G.errands f = some K) (hF : F.sig = K.sig) :
    ∃ n, ∀ l pt, (G.fact U r hT R).holds l pt → ∀ d ∈ W.dest, Disciplined d (pt.st.S.view W.ctx) pt.env (.launch (onCall (LVal.on r) cl) F) (List.replicate n []) := by
  unfold Loom.send at hs
  split at hs
  · rename_i hc
    obtain ⟨hG, hcl, -⟩ := hc
    split at hs
    · rename_i t f' ht hfn
      cases hf.symm.trans hfn
      obtain ⟨K', hK', hs⟩ := Option.bind_eq_some_iff.1 hs
      cases hK.symm.trans hK'
      split at hs
      · rename_i hcond
        obtain ⟨⟨-, -, hle, hhd, -⟩, -⟩ := hcond
        refine ⟨(t.freights K.sig).length, fun l pt hp d hd => ?_⟩
        rw [hT.dest.1] at hd
        obtain ⟨d, hdg, rfl⟩ := List.mem_map.1 hd
        obtain ⟨h₁, h₂⟩ := hhd d hdg
        obtain ⟨-, E, α, V, -, -, hst⟩ := hp
        have hH := hst.among.here
        have hE := hst.ending
        have hα := hst.lits.1 d (hT.dest.2 d hdg)
        have hdl : d < R.p.A.length := Nat.lt_of_lt_of_le (hT.dest.2 d hdg) hst.lits.2
        have hb : (onCall (LVal.on r) cl).bound pt.env = some (t.on ⟨α, r.q, r.v⟩) := by rw [call_agree (fun v hv => (on_agree hst.lits.1 hv).symm) hcl, bound_on hst.env, ht]; rfl
        have hfr : (F.moves (t.on ⟨α, r.q, r.v⟩)).map (fun v => (v.1, v.2.1)) = (t.freights K.sig).map fun v => (α v.1, r.q v.2) := by rw [moves_freights hF, freights_on]
        have hn : (Ask.launch (onCall (LVal.on r) cl) F).needs pt.env = some (((t.freights K.sig).map fun v => (α v.1, r.q v.2)).map fun v => .access v.1 [v.2] .modify) := by
          show ((onCall (LVal.on r) cl).bound pt.env).map _ = _
          rw [hb, ← hfr, List.map_map]; rfl
        refine ⟨_, by unfold Ask.uses; rw [hn, Option.bind_some, show List.replicate (t.freights K.sig).length [] = List.replicate (((t.freights K.sig).map fun v => (α v.1, r.q v.2)).map fun v => Need.access v.1 [v.2] .modify).length [] by rw [List.length_map, List.length_map]]; exact declared_bare _,
          fun dm hdm => ⟨fun u hu => ?_, fun u hu => ?_, fun hc => ?_⟩⟩
        · obtain ⟨n₁, hu₁, rfl⟩ := List.mem_map.1 hu
          obtain ⟨n₂, hu₂, rfl⟩ := List.mem_map.1 hu₁
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu₂
          obtain ⟨-, ⟨g₁, g₂⟩, g₃⟩ := h₂ v hv
          obtain ⟨k₁, k₂, k₃⟩ := g₃ E hE
          obtain ⟨y, hy, ya, yh⟩ := k₁.row
          rw [hy] at k₂
          obtain ⟨z, hz, hza, hr⟩ := hH.fit.row _ y k₁.1.1 hy
          obtain ⟨m₁, -, -, m₄, -⟩ := hr ya
          rw [yh] at m₄
          refine ⟨.base (y := z) hz (hza.trans ya) (by rw [m₁, show y.mode = .modify from k₂]; exact Mode.le_refl _) (by rw [hT.ctx]; exact m₄), fun p hp l hl => ?_⟩
          cases List.mem_singleton.1 hp
          have hl : l ∈ footprint pt.st.S.P (r.q v.2) := hl
          rw [show footprint pt.st.S.P (r.q v.2) = [r.q v.2] from footprint_leaf ((hH.fit.leaf (q := v.2) g₁).2 g₂) (hH.fit.lenP v.2 g₁)] at hl
          cases List.mem_singleton.1 hl
          show Access.Allows (effective pt.st.S.flat (α v.1) (r.q v.2)) .modify
          show Access.Allows (effective (pt.st.over V).S.flat (α v.1) (r.q v.2)) .modify
          rw [hH.fit.eff_own hH.kernel (.base (m := .modify) hy ya (by rw [show y.mode = .modify from k₂]; exact Mode.le_refl _) yh) k₁.1 g₁, k₃]; exact Mode.le_refl _
        · obtain ⟨n₁, hu₁, rfl⟩ := List.mem_map.1 hu
          obtain ⟨n₂, hu₂, rfl⟩ := List.mem_map.1 hu₁
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu₂
          obtain ⟨g₀, -, g₃⟩ := h₂ v hv
          intro hm
          rw [List.mem_singleton.1 (show r.a d ∈ [α v.1] from hm)] at hα
          exact g₀ (hH.fit.injA _ (g₃ E hE).1.1.2 _ (by rw [Pat.quit_len]; exact hdl) hα.symm)
        · have hdm : (((onCall (LVal.on r) cl).bound pt.env).bind fun t => if t.Boards F.sig then some (Req.core (F.departs t)) else none) = some (.core dm) := hdm
          rw [hb, Option.bind_some] at hdm
          split at hdm
          · cases hdm
            rcases hc with hc | hc
            · have hc : r.a d ∈ (t.on ⟨α, r.q, r.v⟩).lent F.sig := hc
              rw [hF, lent_on, show t.lent K.sig = _ from hle.1.2.symm] at hc
              obtain ⟨i, hi, e⟩ := List.mem_map.1 hc
              have : i = d := hH.fit.injA i (by rw [Pat.quit_len]; exact (hle.2.1 i hi).1.1.2) d (by rw [Pat.quit_len]; exact hdl) (e.trans hα.symm)
              exact h₁ (this ▸ hi)
            · exact hc
          · cases hdm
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
def Loom.await (G : Loom Φ) (R : Pass) (o : Opd) : Option Pass :=
  if G.sent = false ∧ Opd.All (inside G.n) o = true then
    match (o.eval (look R.env)).bind LVal.one? with
    | some (j + 1) => (R.kids[j]?).bind fun kd =>
        if j + 1 < 49 ∧ (∀ E ∈ R.endings, E j = true → (R.awaited j kd).p.quit E = R.p.quit E ∧ (R.awaited j kd).fills E = R.fills E) ∧ G.settled (R.awaited j kd) then some (R.awaited j kd) else none
    | _ => none
  else none

section
variable {Φ : List Nat} {W : Weave (Θo Φ)} {G : Loom Φ} {U : Ground Φ} {r : Sense} {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {pt : Point} {s s' : Shared} {a : Nat}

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
        rintro l pt ho ⟨hset, E, α, V, hsa, hV, hst⟩
        rw [hT.ctx]
        have hν := hT.known.reads
        have hH := hst.among.here
        have hk : KInvCA pt.st.S := hH.kernel
        obtain ⟨hcnt, hc0⟩ := hst.count hG
        have hcnt : pt.st.S.C.length = 1 + R.kids.length := hcnt
        have hjl := lt_of_getElem? hkd
        have hreq : (onHead (LVal.on r) (.join o) : Head (Θo Φ) Empty).request pt.env = some (.core (.join (j + 1))) := by
          show ((((onOpd (LVal.on r) o).eval pt.env)).bind LVal.one?).map _ = _
          rw [opd_agree (fun v hv => (on_agree hst.lits.1 hv).symm) hin, eval_on (r := ⟨α, r.q, r.v⟩) (env := pt.env) hst.env]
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
        have hlv : pt.st.S.Live U.ctx := live_top hH.live
        have hpre : KPre U.ctx (.join (j + 1) : Demand (Θo Φ)) pt.st := ⟨hlv, fun e => by have := List.getElem?_eq_none_iff.1 e; omega⟩
        refine ⟨.join (j + 1), hreq, ⟨hpre, encap_of_no_entry hsa.lib hpre, trivial⟩, trivial, fun ob w st' _ hs => ?_⟩
        have hstep := hs.2.2.1
        obtain ⟨hd, hS⟩ := join_ok (show JoinStep pt.st.S U.ctx (j + 1) (.ok st'.S) from hstep)
        have hVe : st'.V = pt.st.V := hs.2.2.2.1
        have hL : st'.L = pt.st.L := hs.2.2.2.2.1
        have hw : w = (.normal, none) := hs.2.2.2.2.2
        have hst' : st' = pt.st := by
          obtain ⟨S₁, V₁, L₁⟩ := st'
          cases (show S₁ = _ from hS); cases (show V₁ = _ from hVe); cases (show L₁ = _ from hL); rfl
        subst hst'
        obtain ⟨u, hu⟩ := hst.kids j kd hkd
        have hEj : E j = true := hu.ended.2 hd
        obtain ⟨e₁, e₂⟩ := hsame E (hst.ending) hEj
        obtain ⟨p₁, p₂⟩ := hT.plain hG
        refine ⟨by rw [hw], hT.owed ho ⟨⟨w, hs⟩, hk, by rw [p₁, p₂]; exact Aside.still rfl rfl rfl, trivial, live_iff_life.1 hlv, hst.home hset hT, hst.lone, hst.among.clean, hst.grown.1, hH.known, fun e => by rw [hG] at e; cases e⟩, hset', E, α, V, hsa, hV, ?_⟩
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
