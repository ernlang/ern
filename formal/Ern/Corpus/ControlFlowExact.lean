import Ern.Corpus.ControlFlowPoints

/-!
# Control flow corpus: exact contracts (test module)

The acceptance of a witness whose executions are finite (B1.7, B4.3). The contract of each function is the strongest one: its precondition says that the activation is safe from the state before its O6, its calls included, and its relation on an outcome is what every
return from this state satisfies.

* `Act`, `inl`: an activation from its O6 to its O7, whose nested calls are read in the same way, up to a depth;
* `pact`: this contract, with a declared bound and a declared ending if there are ones: both are obligations at each return (B4.7.2; B5.6.4);
* `pact_verified`: each function of the program is verified against its contract; the derivation of the callers reads the contracts only;
* `accepted`: a program whose start and entry have their precondition is accepted.

Such a contract fixes nothing of what a client could prove without it: it is a tool for the witnesses on given states, and no abstraction. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Points

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

variable {Θ : Contracts}

/-- What is declared for the functions of a program, by their names: the routes of what they ask, in the frame that starts at the given authority and place, their bound and their ending. The entry has the routes `entry`. -/
structure Declared (Θ : Contracts) where
  routes : Nat → Nat → Nat → Ask Θ Empty → Routes
  frees : Nat → Nat → Nat → ScopeDecl → Routes
  entry : (Ask Θ Empty → Routes) × (ScopeDecl → Routes)
  bounds : Nat → Option (Reply → Unit → Nat → Entering → Shared → Allowance) := fun _ => none
  endings : Nat → Option (Ending Θ Empty Unit) := fun _ => none

section
variable (P : Program Θ Empty) (m : Mach) (Δ : Declared Θ)

/-- What an activation of `F`, called in the state `st`, owes to its result authority. -/
def watch (F : Func Θ Empty) (t : Entering) (st : Shared) : Watching Θ := ⟨t.dest.map (·.1), Δ.routes F.name st.S.A.length st.S.P.length, Δ.frees F.name st.S.A.length st.S.P.length⟩

/-- What a return owes besides the relation of its outcome: the declared bound, and the obligations of an `end self` receiver. -/
def Extra (F : Func Θ Empty) (t : Entering) (st : Shared) (i : Reply) (h : Past Θ Empty) (st' : Shared) : Prop :=
  (∀ B ∈ Δ.bounds F.name, Covers Θ (B i () 0 t st) F.sig t st st') ∧ (F.sig.endSelf = true →
    ∃ e, Δ.endings F.name = some e ∧ ∃ p, t.receiver = some p ∧ Covers Θ (e.bound i () 0 t st) F.sig t st st' ∧ Relinquished e.discharges (e.bound i () 0 t st) F.sig t p st i h st')

/-- The end of an activation of `F` from the state `st` before its O6: its O7 is legal, and gives an outcome with `R`. -/
def Gone (F : Func Θ Empty) (t : Entering) (R : Reply → Past Θ Empty → Shared → Prop) (h : Past Θ Empty) (st₁ : Shared) : Prop := Legal 0 (.exit : Demand Θ) st₁ ∧
  ∀ o w st', Succ 0 (.exit : Demand Θ) st₁ o w st' → ∃ i, F.sig.Gives t st' i ∧ R i (h ++ [Rec.of 0 .exit o st₁ st']) st'

def closes (F : Func Θ Empty) (t : Entering) (st : Shared) (R : Reply → Past Θ Empty → Shared → Prop) : Option Way → Fact Θ
  | some _ => fun _ _ => False
  | none => fun L pt => ∃ h, L = [.entered h] ∧ match F.delivery st.S.A.length st.S.P.length t with
    | none => Gone F t R h pt.st
    | some v => Legal 0 (v.demand : Demand Θ) pt.st ∧ ∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ 0 (v.demand : Demand Θ) pt.st o w st' → Gone F t R (h ++ [Rec.of 0 v.demand o pt.st st']) st'

/-- An activation of `F`, from the state `st` before its O6, asks only for legal and disciplined requests, up to its O7, and each of its returns satisfies `R` (B4.6.1). Its calls are read by `κ`. -/
def Act (κ : Watching Θ → Call → Fact Θ → Fact Θ) (F : Func Θ Empty) (t : Entering) (st : Shared) (R : Reply → Past Θ Empty → Shared → Prop) : Prop :=
  ∃ n, ∀ o w st₁, Adm m (.enter (t.ceded F.sig) F.frame : Demand Θ) st o → Succ 0 (.enter (t.ceded F.sig) F.frame : Demand Θ) st o w st₁ →
    wp (κ (watch Δ F t st)) (watch Δ F t st) m 0 (fun f => (P.resolve f).isSome = true) n (.run (F.code st.S.A.length st.S.P.length t)) (closes m F t st R)
      [.entered [Rec.of 0 (.enter (t.ceded F.sig) F.frame) o st st₁]] ⟨F.env st.S.A.length st.S.P.length t, none, st₁⟩

/-- The reading of a call by the activation that it opens, up to `k` nested ones. -/
def inl : Nat → Watching Θ → Call → Fact Θ → Fact Θ
  | 0, _, _, _ => fun _ _ => False
  | k + 1, W, cl, Q => fun L pt => ∃ t F, cl.bound pt.env = some t ∧ P.resolve cl.fn = some F ∧ Admits (Θ := Θ) F.sig 0 t pt.st ∧ (∀ s, W.ok 0 (.call cl F.sig s) (W.routes (.call cl F.sig s)) pt) ∧
      Act P m Δ (inl k) F t pt.st fun i h st' => Extra Δ F t pt.st i h st' ∧ Q (extend h L) ⟨pt.env, pt.pay, st'⟩

/-- **The exact contract** of `F` (B4.3). -/
def exact (F : Func Θ Empty) : Pact Θ Empty where
  sig := F.sig
  Param := Unit
  pre _ c t st := c = 0 ∧ ∃ k, Act P m Δ (inl P m Δ k) F t st (Extra Δ F t st)
  during _ _ _ _ _ := True
  halts _ _ _ _ _ _ := False
  post _ _ t st i h st' := ∀ k R, Act P m Δ (inl P m Δ k) F t st R → R i h st'
  ending := Δ.endings F.name

/-- The contract of `F`: the exact one, with its declared bound if there is one (B4.7.2). -/
def pact (F : Func Θ Empty) : Pact Θ Empty := match Δ.bounds F.name with
  | none => exact P m Δ F
  | some B => (exact P m Δ F).bounded B

/-- The table of these contracts. -/
def pactsOf (f : Nat) : Option (Pact Θ Empty) := (P.resolve f).map (pact P m Δ)

end

section
variable {P : Program Θ Empty} {m : Mach} {Δ : Declared Θ}

theorem gone_mono {F : Func Θ Empty} {t : Entering} {R R' : Reply → Past Θ Empty → Shared → Prop} (h : ∀ i h st', R i h st' → R' i h st') {hs : Past Θ Empty} {st₁ : Shared} (hg : Gone F t R hs st₁) : Gone F t R' hs st₁ :=
  ⟨hg.1, fun o w st' hsu => let ⟨i, h₁, h₂⟩ := hg.2 o w st' hsu; ⟨i, h₁, h _ _ _ h₂⟩⟩

theorem act_mono {κ : Watching Θ → Call → Fact Θ → Fact Θ} (hκ : ∀ W cl (Q Q' : Fact Θ), (∀ L pt, Q L pt → Q' L pt) → ∀ L pt, κ W cl Q L pt → κ W cl Q' L pt) {F : Func Θ Empty} {t : Entering} {st : Shared}
    {R R' : Reply → Past Θ Empty → Shared → Prop} (hR : ∀ i h st', R i h st' → R' i h st') (ha : Act P m Δ κ F t st R) : Act P m Δ κ F t st R' := by
  obtain ⟨n, hn⟩ := ha
  refine ⟨n, fun o w st₁ ho hs => wp_mono (hκ _) (fun w L pt h => ?_) (hn o w st₁ ho hs)⟩
  cases w with
  | some => exact h.elim
  | none =>
    obtain ⟨hs, rfl, h⟩ := h
    refine ⟨hs, rfl, ?_⟩
    cases hv : F.delivery st.S.A.length st.S.P.length t with
    | none => rw [hv] at h; exact gone_mono hR h
    | some v => rw [hv] at h; exact ⟨h.1, fun o w st' ho hsu => gone_mono hR (h.2 o w st' ho hsu)⟩

theorem inl_mono : ∀ k W cl (Q Q' : Fact Θ), (∀ L pt, Q L pt → Q' L pt) → ∀ L pt, inl P m Δ k W cl Q L pt → inl P m Δ k W cl Q' L pt
  | 0, _, _, _, _, _, _, _, h => h.elim
  | k + 1, _, _, _, _, hQ, _, _, ⟨t, F, h₁, h₂, h₃, h₄, h₅⟩ => ⟨t, F, h₁, h₂, h₃, h₄, act_mono (inl_mono k) (fun _ _ _ h => ⟨h.1, hQ _ _ h.2⟩) h₅⟩

theorem pact_sig (F : Func Θ Empty) : (pact P m Δ F).sig = F.sig := by unfold pact; split <;> rfl

/-- **The reading of a call by its activation gives the reading by its contract**, with what several readings establish together. -/
theorem joins {J : Type} {k₀ : Nat} {k : J → Nat} {W : Watching Θ} : Joins (inl P m Δ k₀ W) (byPact (pactsOf P m Δ) W 0) (fun j => inl P m Δ (k j) W) := by
  intro cl Q₀ Q₁ Q hQ L pt h h'
  cases k₀ with
  | zero => exact h.elim
  | succ k₀ =>
    obtain ⟨t, F, h₁, h₂, h₃, h₄, h₅⟩ := h
    have hj : ∀ j, ∃ k', Act P m Δ (inl P m Δ k') F t pt.st fun i h st' => Extra Δ F t pt.st i h st' ∧ Q j (extend h L) ⟨pt.env, pt.pay, st'⟩ := fun j => by
      have : inl P m Δ (k j) W cl (Q j) L pt := h' j
      cases hk : k j with
      | zero => rw [hk] at this; exact this.elim
      | succ k' =>
        rw [hk] at this
        obtain ⟨t', F', g₁, g₂, -, -, g₅⟩ := this
        cases h₁.symm.trans g₁; cases h₂.symm.trans g₂
        exact ⟨k', g₅⟩
    have hpre : ∃ k, Act P m Δ (inl P m Δ k) F t pt.st (Extra Δ F t pt.st) := ⟨k₀, act_mono (inl_mono k₀) (fun _ _ _ h => h.1) h₅⟩
    have hpost : ∀ i h st', (∀ k R, Act P m Δ (inl P m Δ k) F t pt.st R → R i h st') → Q₁ (extend h L) ⟨pt.env, pt.pay, st'⟩ := fun i h st' hp =>
      hQ _ _ (hp _ _ h₅).2 fun j => let ⟨k', g⟩ := hj j; (hp k' _ g).2
    refine ⟨pact P m Δ F, t, by unfold pactsOf; rw [h₂]; rfl, h₁, by rw [pact_sig]; exact h₃, fun s => by rw [pact_sig]; exact h₄ s, ?_⟩
    unfold pact
    split
    · exact ⟨(), ⟨rfl, hpre⟩, fun _ => id, fun i h st' _ hp => hpost i h st' hp⟩
    · exact ⟨(), ⟨rfl, hpre⟩, fun _ => id, fun i h st' _ hp => hpost i h st' hp.1⟩

/-- **Each function is verified against its exact contract** (B4.3; B4.7.2; B5.6.4), its bound and its ending included. -/
theorem pact_verified {F : Func Θ Empty} (hF : F.Formed) (hs : Sited (Table.sigs ⟨pactsOf P m Δ, fun _ s s' => s' = s⟩) F.body) (hch : ∀ h ∈ F.sig.channel, ∃ s, F.Channeled h s)
    (hfit : ∀ a p t, Fits (Known (pactsOf P m Δ)) alone (F.code a p t)) : Verified ⟨pactsOf P m Δ, fun _ s s' => s' = s⟩ (Ext.empty Θ) m (pact P m Δ F) F := by
  refine ⟨(pact_sig F).symm, hF, hs, by rw [pact_sig]; exact hch, fun c lam t st had hpre hk => ?_⟩
  have hS : (fun f => (P.resolve f).isSome = true) = Known (pactsOf P m Δ) := by funext f; unfold Known pactsOf; rw [Option.isSome_map]
  have hform : ∀ h ∈ F.sig.channel, ∀ s ∈ F.sig.result, h.Formed s := fun h hh s hs => by
    obtain ⟨s', hc⟩ := hch h hh
    have := hc.result.symm.trans hs; cases this; exact hc.formed
  -- the common part of the two contracts
  obtain ⟨rfl, k₀, n₀, hbase⟩ : c = 0 ∧ ∃ k, Act P m Δ (inl P m Δ k) F t st (Extra Δ F t st) := by
    revert lam; unfold pact; split <;> exact fun _ h => h
  have hpost : ∀ i h st', (∀ k R, Act P m Δ (inl P m Δ k) F t st R → R i h st') → Extra Δ F t st i h st' → (⟨pact P m Δ F, lam, 0, t, st⟩ : Engaged Θ Empty).Post i h st' := fun i h st' h₁ h₂ => by
    revert lam
    unfold pact
    split
    · exact fun lam _ => ⟨h₁, h₂.2⟩
    · rename_i B hB; exact fun lam _ => ⟨⟨h₁, h₂.1 B hB⟩, h₂.2⟩
  have hdur : ∀ h, (⟨pact P m Δ F, lam, 0, t, st⟩ : Engaged Θ Empty).During h := by
    revert lam; unfold pact; split <;> exact fun _ _ _ _ => trivial
  let J := { x : Nat × (Reply → Past Θ Empty → Shared → Prop) // Act P m Δ (inl P m Δ x.1) F t st x.2 }
  obtain ⟨N, hN⟩ : ∃ N : J → Nat, ∀ j o w st₁, Adm m (.enter (t.ceded F.sig) F.frame : Demand Θ) st o → Succ 0 (.enter (t.ceded F.sig) F.frame : Demand Θ) st o w st₁ →
      wp (inl P m Δ j.1.1 (watch Δ F t st)) (watch Δ F t st) m 0 (fun f => (P.resolve f).isSome = true) (N j) (.run (F.code st.S.A.length st.S.P.length t)) (closes m F t st j.1.2)
        [.entered [Rec.of 0 (.enter (t.ceded F.sig) F.frame) o st st₁]] ⟨F.env st.S.A.length st.S.P.length t, none, st₁⟩ := ⟨fun j => j.2.choose, fun j => j.2.choose_spec⟩
  rw [hS] at hN
  refine implements_of_wp (W := watch Δ F t st) n₀ (fun d hd => ?_) hdur (hfit _ _ _) fun o w st₁ ho hsu => ?_
  · exact Option.mem_def.2 (by show t.dest.map (·.1) = some d.1; rw [Option.mem_def.1 hd]; rfl)
  · have hb := hbase o w st₁ ho hsu
    rw [hS] at hb
    refine wp_joins (J := J) (joins (k₀ := k₀) (k := fun j => j.1.1)) n₀ N _ (closes m F t st (Extra Δ F t st)) _ (fun j => closes m F t st j.1.2) (fun w' L pt h h' => ?_) _ _ hb fun j => ?_
    · cases w' with
      | some => exact h.elim
      | none =>
        obtain ⟨hs, rfl, h⟩ := h
        refine ⟨hs, rfl, ?_⟩
        have gone : ∀ {hs : Past Θ Empty} {st₂ : Shared}, Gone F t (Extra Δ F t st) hs st₂ → (∀ j : J, Gone F t j.1.2 hs st₂) → (⟨pact P m Δ F, lam, 0, t, st⟩ : Engaged Θ Empty).Leaves hs st₂ := fun g g' => by
          refine ⟨g.1, fun o w st' hs => ?_⟩
          obtain ⟨i, h₁, h₂⟩ := g.2 o w st' hs
          refine ⟨i, by show (pact P m Δ F).sig.Gives t st' i; rw [pact_sig]; exact h₁, hpost _ _ _ (fun k R hR => ?_) h₂⟩
          obtain ⟨i', h₃, h₄⟩ := (g' ⟨(k, R), hR⟩).2 o w st' hs
          cases Sig.Gives.unique hform h₁ h₃; exact h₄
        have hj : ∀ j : J, match F.delivery st.S.A.length st.S.P.length t with
            | none => Gone F t j.1.2 hs pt.st
            | some v => Legal 0 (v.demand : Demand Θ) pt.st ∧ ∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ 0 (v.demand : Demand Θ) pt.st o w st' → Gone F t j.1.2 (hs ++ [Rec.of 0 v.demand o pt.st st']) st' := fun j => by
          obtain ⟨hs', e, g⟩ := h' j
          cases e; exact g
        show match F.delivery st.S.A.length st.S.P.length t with | none => _ | some v => _
        cases hv : F.delivery st.S.A.length st.S.P.length t with
        | none => rw [hv] at h; simp only [hv] at hj; exact gone h hj
        | some v => rw [hv] at h; simp only [hv] at hj; exact ⟨h.1, fun o w st' ho hs => gone (h.2 o w st' ho hs) fun j => (hj j).2 o w st' ho hs⟩
    · exact hN j o w st₁ ho hsu

/-! ## The acceptance of a program (B1.6; B1.7) -/

variable (P Δ) in
/-- What the entry owes to the authority of its status. -/
def watchEntry : Watching Θ := ⟨P.status.map (·.r), Δ.entry.1, Δ.entry.2⟩

variable (P) in
/-- The end of the entry (B1.6; B5.9.1): the O7 is legal; or the delivery of the status, then the O7, are, and the status that remains is autonomous and carries an alternative. -/
def finish : Option Way → Fact Θ
  | some _ => fun _ _ => False
  | none => fun _ pt => match P.status with
    | none => Legal 0 (.bootExit : Demand Θ) pt.st
    | some t => Legal 0 (t.demand : Demand Θ) pt.st ∧ ∀ o w st', Succ 0 (t.demand : Demand Θ) pt.st o w st' → Legal 0 (.bootExit : Demand Θ) st' ∧
        ∀ o w st'', Succ 0 (.bootExit : Demand Θ) st' o w st'' → Autonomous (Θ := Θ) st'' t.d ∧ ∃ x, t.Carries st'' x

variable (P) in
/-- The start of a program with `r` preparations left (B1.6). -/
def boots (A : Fact Θ) : Nat → Shared → Prop
  | 0, st => Legal 0 (.bootEnter P.params P.locals : Demand Θ) st ∧ ∀ o w st', Succ 0 (.bootEnter P.params P.locals : Demand Θ) st o w st' → A [] ⟨P.entryEnv, none, st'⟩
  | r + 1, st => ∀ src rg md, P.prep[P.prep.length - (r + 1)]? = some (src, rg, md) → Legal 0 (.bootDerive src rg md : Demand Θ) st ∧ ∀ o w st', Succ 0 (.bootDerive src rg md : Demand Θ) st o w st' → boots A r st'

/-- **A program whose start and entry have their precondition is accepted** (B1.7; B4.3), against contracts that its functions implement. The formation of the program and of its sites is apart. -/
theorem accepted_by {pacts : Nat → Option (Pact Θ Empty)} {W : Watching Θ} (hW : ∀ t ∈ P.status, t.r ∈ W.dest) (hP : InitContract P) (hs : P.Sited) (hver : ∀ f K, pacts f = some K → ∃ F, P.resolve f = some F ∧ Verified ⟨pacts, fun _ s s' => s' = s⟩ (Ext.empty Θ) m K F)
    (hch : P.Channeled) (hentry : Fits (Known pacts) alone P.entry) {n : Nat} (h : boots P (wp (byPact pacts W 0) W m 0 (Known pacts) n (.run P.entry) (finish P)) P.prep.length P.initShared) : SafeAccepted (dom pacts W) (Ext.empty Θ) m P := by
  let A : Fact Θ := wp (byPact pacts W 0) W m 0 (Known pacts) n (.run P.entry) (finish P)
  refine ⟨hP, hs, hver, ⟨fun n _ pt => pt.env = (fun _ => none) ∧ pt.pay = none ∧ n ≤ P.prep.length ∧ boots P A (P.prep.length - n) pt.st, A, finish P none, outs alone (finish P), [], ⟨?_, ?_, ?_, ?_, ?_⟩,
    (wp_derives n).1 _ alone _ hentry, fun C' hC => (outs_some hC).2, fun w => rfl, fun _ h => nomatch h⟩, fun t ht k Rs pt hg => hg t.r (hW t ht), hch⟩
  · exact ⟨rfl, rfl, Nat.zero_le _, h⟩
  · exact fun n pt st' h hr => by have hr : st' = pt.st := hr; subst hr; exact h
  · rintro i src rg md hp pt ⟨h₁, h₂, h₃, h₄⟩
    have hlt : i < P.prep.length := (List.getElem?_eq_some_iff.1 hp).1
    obtain ⟨r, hr⟩ : ∃ r, P.prep.length - i = r + 1 := ⟨P.prep.length - i - 1, by omega⟩
    rw [hr] at h₄
    obtain ⟨g₁, g₂⟩ := h₄ src rg md (by rw [show P.prep.length - (r + 1) = i by omega]; exact hp)
    exact ⟨g₁, fun o w st' hs => ⟨h₁, h₂, hlt, by rw [show P.prep.length - (i + 1) = r by omega]; exact g₂ o w st' hs⟩⟩
  · rintro pt ⟨-, -, -, h₄⟩
    rw [Nat.sub_self] at h₄; exact h₄
  · cases hst : P.status with
    | none => intro pt hp; have hp : finish P none [] pt := hp; unfold finish at hp; rw [hst] at hp; exact hp
    | some t =>
      have hp : ∀ pt, finish P none [] pt → _ := fun pt hp => by unfold finish at hp; rw [hst] at hp; exact hp
      refine ⟨fun _ pt => Legal 0 (.bootExit : Demand Θ) pt.st ∧ ∀ o w st'', Succ 0 (.bootExit : Demand Θ) pt.st o w st'' → Autonomous (Θ := Θ) st'' t.d ∧ ∃ x, t.Carries st'' x,
        fun pt st' h hr => by have hr : st' = pt.st := hr; subst hr; exact h, fun pt h => ⟨(hp pt h).1, fun o w st' hs => (hp pt h).2 o w st' hs⟩, fun pt h => h⟩

/-- The same, against the exact contracts of the functions. -/
theorem accepted (hP : InitContract P) (hs : P.Sited) (hfun : ∀ f F, P.resolve f = some F → F.Formed ∧ Sited P.sigs F.body ∧ (∀ h ∈ F.sig.channel, ∃ s, F.Channeled h s) ∧
      ∀ a p t, Fits (fun f => (P.resolve f).isSome = true) alone (F.code a p t)) (hch : P.Channeled) (hentry : Fits (fun f => (P.resolve f).isSome = true) alone P.entry) {k n : Nat}
    (h : boots P (wp (inl P m Δ k (watchEntry P Δ)) (watchEntry P Δ) m 0 (fun f => (P.resolve f).isSome = true) n (.run P.entry) (finish P)) P.prep.length P.initShared) :
    SafeAccepted (dom (pactsOf P m Δ) (watchEntry P Δ)) (Ext.empty Θ) m P := by
  have hS : (fun f => (P.resolve f).isSome = true) = Known (pactsOf P m Δ) := by funext f; unfold Known pactsOf; rw [Option.isSome_map]
  have hsigs : Table.sigs ⟨pactsOf P m Δ, fun _ s s' => s' = s⟩ = P.sigs := by
    funext f; show ((P.resolve f).map _).map _ = _; rw [Option.map_map]; unfold Program.sigs
    exact congrArg (fun g => (P.resolve f).map g) (funext fun F => pact_sig F)
  have hboots : ∀ r st, boots P (wp (inl P m Δ k (watchEntry P Δ)) (watchEntry P Δ) m 0 (fun f => (P.resolve f).isSome = true) n (.run P.entry) (finish P)) r st → boots P (wp (byPact (pactsOf P m Δ) (watchEntry P Δ) 0) (watchEntry P Δ) m 0 (Known (pactsOf P m Δ)) n (.run P.entry) (finish P)) r st := fun r => by
    induction r with
    | zero =>
      refine fun st h => ⟨h.1, fun o w st' hs => ?_⟩
      have h := h.2 o w st' hs
      rw [hS] at h
      exact wp_joins (J := Empty) (κ := fun j => j.elim) (fun cl Q₀ Q₁ Q hQ L pt g _ => joins (J := Empty) (k := fun j => j.elim) cl Q₀ Q₁ Q hQ L pt g fun j => j.elim) n (fun j => j.elim) _ _ _ (fun j => j.elim) (fun _ _ _ g _ => g) [] _ h
        fun j => j.elim
    | succ r ih => exact fun st h src rg md hp => ⟨(h src rg md hp).1, fun o w st' hs => ih _ ((h src rg md hp).2 o w st' hs)⟩
  refine accepted_by (fun t ht => ?_) hP hs (fun f K hK => ?_) hch (hS ▸ hentry) (hboots _ _ h)
  · show t.r ∈ P.status.map (·.r); rw [Option.mem_def.1 ht]; rfl
  · obtain ⟨F, hF, rfl⟩ := Option.map_eq_some_iff.1 hK
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hfun f F hF
    exact ⟨F, hF, pact_verified h₁ (by rw [hsigs]; exact h₂) h₃ (hS ▸ h₄)⟩

end

end Ern.Corpus.ControlFlow.Points
