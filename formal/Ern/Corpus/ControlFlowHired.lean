import Ern.Corpus.ControlFlowSeated

/-!
# Control flow corpus: the verification of a function that a launch starts (test module)

* `Errand.loom`, `Errand.start`: the data of a created context, from its public contract and its function;
* `Errand.Serves`: what is computed: the start, the execution of the code on the data, and the conditions of the C7 at each normal end;
* `Errand.undertaken`: such a function is verified against its contract of task (`Undertaken`), for every use, every interleaving that the contract tolerates and both machines.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

/-- What the operations of a created context have satisfied (B7.1; B7.2; B4.7.2): the guarantee of its contract; no dependence made at a place that was there before it; no creation; the discipline; and each anchor is active. -/
structure Errand.Led (K : Errand) (u : TaskUse) (C : Crew Θf Empty) (h : Past Θf Empty) : Prop where
  gives : ∀ y ∈ h, K.Gives (K.sense u.args u.before) u.args u.before y.pre y.post
  mild : ∀ y ∈ h, Mild u.before.S.P.length y
  quiet : ∀ y ∈ h, ∀ e, ¬ y.Creates e
  governs : C.Governed u.ctx h
  tidy : ∀ r < (lastOf u.before h).S.P.length, ∀ x ∈ (lastOf u.before h).S.D r, (lastOf u.before h).S.flat.Active x

/-- The relations of the contract on such a history. -/
theorem Errand.Led.during {K : Errand} {u : TaskUse} {C : Crew Θf Empty} {h : Past Θf Empty} (hl : K.Led u C h) : K.task.During u C h where
  prefix_ := trivial
  gives := hl.gives
  governs := hl.governs
  covers := covers_seats hl.mild hl.quiet fun _ r x _ hb hx => hl.tidy r hb.lt x hx
  declares := Crew.declares_none hl.quiet
  answers := fun ⟨_, _, _, _, ⟨⟨r, hr, hd⟩, _⟩, _⟩ => absurd hd (hl.quiet r hr _)

/-- What is fixed for the created context. -/
def Errand.loom (K : Errand) (F : Func Θf Empty) : Loom where
  K := { own := K.q.P.length }
  n := K.q.A.length + (tops F.frame).length
  sent := true
  first := K.q.P.length
  L := K.eff
  Y := K.t.lent K.sig

/-- The contract as a case, for the names of the function. -/
def Errand.case (K : Errand) : Case := { q := K.q, V := K.V, t := K.t, q' := K.q, V' := K.V }

/-- The code of the value that arrives at the place `k` of the pattern, if there is one (B7.5). -/
def Errand.gift (K : Errand) (F : Func Θf Empty) (k : Nat) : Option Nat := (K.gifts.find? fun g => K.sig.valued g.1 && decide (K.q.P.length + F.place (F.home g.1) = k)).map (·.2)

/-- The data after the creation. -/
def Errand.start (K : Errand) (F : Func Θf Empty) : Pass where
  p := K.launched F
  V := (List.range (K.q.P.length + F.frame.length)).map fun k => if k < K.q.P.length then K.V.getD k none else K.gift F k
  env := namesOn F K.case

/-- The conditions of the start. -/
def Errand.Opens (K : Errand) (F : Func Θf Empty) : Prop := (K.q.neat ∧ Upward F.frame ∧ K.q.solo = false ∧ lowEntering K.q.A.length K.q.P.length K.t ∧ (∀ a ∈ K.t.lent K.sig, a < K.q.A.length) ∧ ∀ k ∈ K.eff, k < K.q.P.length) ∧
  (∀ e ∈ namesOn F K.case, inside (K.q.A.length + (tops F.frame).length) e.2 = true) ∧ (planAll plainLit F.body = true ∧ F.schema.cell < 50) ∧ (K.loom F).settled (K.start F) ∧ (K.q.extend (.frame 1) F.frame).settled 0 ∧ ((∀ i < K.sig.params.length, K.sig.valued i = true → ∃ g ∈ K.gifts, g.1 = i) ∧ (K.gifts.map (·.1)).Nodup ∧ ∀ k ∈ K.docks F, k < K.q.P.length + F.frame.length ∧ isLeaf (K.q.extend (.frame 1) F.frame).P k) ∧
  ∀ k < (K.q.extend (.frame 1) F.frame).P.length, (K.q.extend (.frame 1) F.frame).s.pframe k ≠ some 1 → k < K.q.P.length

instance decHiredOpens (K : Errand) (F : Func Θf Empty) : Decidable (K.Opens F) := by
  unfold Errand.Opens Pat.neat Upward
  infer_instance

/-- The conditions of the C7 (B7.11): nothing is due, nothing is yielded, and the contents are those that the contract declares. -/
def Errand.Closes (K : Errand) (R : Pass) : Prop := R.p.ending ∧ (∀ i ∈ K.t.lent K.sig, R.p.Inner i) ∧ (∀ k ∈ K.eff, (k < R.p.P.length ∧ HasRight R.p.s .modify k ∧ R.p.s.pframe k ≠ some 1) ∧ isLeaf R.p.P k ∧ (K.V'.getD k none = none ∨ R.V.getD k none = K.V'.getD k none)) ∧
  ∀ k < R.p.P.length, R.p.s.pframe k = some 1 → R.V.getD k none ≠ some 49

instance decHiredCloses (K : Errand) (R : Pass) : Decidable (K.Closes R) := by unfold Errand.Closes; infer_instance

/-- **What is computed for a function that a launch starts.** -/
def Errand.Serves (K : Errand) (F : Func Θf Empty) (fuel : Nat) : Prop := K.Opens F ∧ (K.loom F).simple (·.isNone) (F.code K.q.A.length K.q.P.length ⟨[], [], none⟩) = true ∧
  match (K.loom F).exec fuel false (F.code K.q.A.length K.q.P.length ⟨[], [], none⟩) [{ R := K.start F }] with
  | some O => ∀ x ∈ O, K.Closes x.2.R
  | none => False

instance decHiredServes (K : Errand) (F : Func Θf Empty) (fuel : Nat) : Decidable (K.Serves F fuel) := by
  unfold Errand.Serves
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_)
  split <;> infer_instance

/-- The interference that the table allows around the created context `u` is one that its contract tolerates (B7.1). -/
def Ringed (T : Table Θf Empty) (u : TaskUse) : Prop := ∀ s s', T.rely u.ctx s s' → s' = s ∨ (IdsBound s'.S ∧ (∃ (b : Nat) (d : Demand Θf) (o : Obs) (w : Edge × Option LVal), b ≠ u.ctx ∧ Succ b d s o w s') ∧ Tolerates u.before s s')

section
variable {T : Table Θf Empty} {K : Errand} {F : Func Θf Empty} {u : TaskUse}

/-- What is fixed around the created context. -/
def Errand.ground (T : Table Θf Empty) (u : TaskUse) : Ground := { ctx := u.ctx, tasks := T.tasks, cast := T.cast, frame := some (u.before.S.nF, []), old := u.before.S.P.length }

/-- The judgment of the created context. -/
def Errand.weave (T : Table Θf Empty) (K : Errand) (u : TaskUse) : Weave Θf := { ctx := u.ctx, rely := T.rely, pacts := T.pacts, assoc := T.assoc, tasks := T.tasks, cast := T.cast, owed := K.Led u T.crew }

/-- The interpretation of the roles of the created context. -/
def Errand.view (K : Errand) (u : TaskUse) : Sense := K.shift (K.sense u.args u.before) u.before

theorem Errand.tends (hop : K.Opens F) (hen : K.Enlisted (K.sense u.args u.before) u.creator u.args u.before) (hr : Ringed T u) (ha : ∀ f c t s, T.assoc f c t s) : Tends (K.weave T u) (K.loom F) (Errand.ground T u) (K.view u) := by
  obtain ⟨⟨hn, hu, hsolo, hlow, hla, hle⟩, -⟩ := hop
  refine ⟨rfl, ⟨hen.reads, nofun, fun q i h => ?_⟩, rfl, fun i hi => Nat.lt_of_lt_of_le (hla i hi) (Nat.le_add_right ..), fun s s' h => ?_, nofun, fun k hk => ?_, fun _ => ⟨_, rfl⟩, ⟨rfl, rfl, nofun⟩, fun _ _ _ => ha _ _ _ _, nofun, ⟨rfl, nofun⟩, fun {l d o s s'} hl ho => ?_⟩
  · have h : (decide (K.q.P.length ≤ q) || false) = true := h
    rw [Bool.or_false] at h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (of_decide_eq_true h)
    show onto _ K.q.P.length _ _ = onto _ K.q.P.length _ _ + i
    rw [Nat.add_assoc, onto_new, onto_new, Nat.add_assoc]
  · rcases hr s s' h with e | ⟨h₁, h₂, h₃⟩
    · exact .inl e
    · exact .inr ⟨h₁, h₂, h₃⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    show _ ≤ onto _ K.q.P.length _ (K.q.P.length + j)
    rw [onto_new]; exact Nat.le_add_right ..
  · have hk' : KInvCA s'.S := let ⟨_, hs⟩ := ho.step; Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) ho.kernel hs
    obtain ⟨w, hs⟩ := ho.step
    have e₁ : K.eff.map (K.view u).q = K.eff.map (K.sense u.args u.before).q := List.map_congr_left fun k hk => onto_old (hle k hk)
    have e₂ : (K.t.lent K.sig).map (K.view u).a = u.args.lent K.sig := by
      conv => rhs; rw [← lent_bare, hen.args, lent_on]
      exact List.map_congr_left fun i hi => onto_old (hla i hi)
    have hA := ho.aside
    rw [show (K.loom F).L = K.eff from rfl, show (K.loom F).Y = K.t.lent K.sig from rfl, e₁, e₂] at hA
    obtain ⟨hC, hfr⟩ := ho.still rfl
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy e => ?_, Crew.governed_snoc hl.governs (fun d' o' e => ?_) (confinedF _), fun r hr x hx => ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hl.gives y hy
      · cases List.mem_singleton.1 hy
        exact ⟨hA, hC, fun hd => by have := ho.life.symm.trans hd; cases this⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hl.mild y hy
      · cases List.mem_singleton.1 hy
        exact fun q r x hq hx => hA.seats ho.kernel hk' hs ho.known (Nat.lt_of_lt_of_le hq ho.grown) (ho.home q hq) hx
    · rcases List.mem_append.1 hy with hy | hy
      · exact hl.quiet y hy e
      · cases List.mem_singleton.1 hy
        show ¬ d.fresh s.S = some e
        rw [hfr]; nofun
    · cases (show (⟨.op _ (.core d) _ _ _, s, s'⟩ : Rec Θf Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); exact ho.orderly
    · rw [lastOf_snoc] at hr hx ⊢
      have hu' : s'.S.flat.Usable r := Classical.byContradiction fun hu => by
        have := hA.clean ho.clean r hr hu
        rw [show (Rec.of _ d o s s' : Rec Θf Empty).post = s' from rfl, this] at hx; cases hx
      exact hk'.1.2.1.1.2.2.1 r hu' x hx

/-- **Every state that the creation can give is one of the start** (B7.5), with the values that it has transferred. -/
theorem Errand.starts (hop : K.Opens F) (hen : K.Enlisted (K.sense u.args u.before) u.creator u.args u.before) (hk : KInvCA u.before.S) (hF : F.Formed) (hs : F.sig = K.sig) {o : Obs} {w : Edge × Option LVal} {st : Shared} (hsu : Succ u.creator (u.depart F) u.before o w st) :
    Stands (K.loom F) (Errand.ground T u) (K.view u) (K.start F) (fun _ => false) (K.view u).a ⟨F.env u.auth u.place u.args, none, st⟩ := by
  obtain ⟨⟨hn, hu, hsolo, hlow, hla, hle⟩, henv, -, -, hset, ⟨hgv, hgn, hdk⟩, hhome⟩ := hop
  obtain ⟨hAm, hV, hVd, hstk, hAl, hPl⟩ := Errand.arrives (κ := kidOf) hen hk hF hs hsu hn hu hsolo hset hhome hdk
  have lP : (K.start F).p.P.length = K.q.P.length + F.frame.length := grafts_len
  have lA : (K.start F).p.A.length = K.q.A.length + (tops F.frame).length := by simp [Errand.start, Errand.launched, Pat.paint, Pat.extend]
  have hargs : u.args.bare K.sig = K.t.on (K.view u) := by
    refine hen.args.trans ?_
    exact hlow.agree (fun i hi => (onto_old hi).symm) (fun k hk => (onto_old hk).symm) rfl
  refine ⟨rfl, ⟨fun _ _ => rfl, by rw [lA]; exact Nat.le_refl _⟩, by rw [Pat.quit_none]; exact hAm, fun k hk' hlf => ?_, fun x => ?_, fun e he => by rw [lA]; exact henv e he, fun _ _ => rfl, nofun, nofun, fun f hf => by cases hf; exact hstk, nofun, by show _ ≤ st.S.P.length; rw [hPl]; exact Nat.le_add_right .., nofun⟩
  · have hVk : ((K.start F).fills fun _ => false).getD k none = (K.start F).V.getD k none := (Pass.fills_at hk').trans (Pass.content_free nofun)
    rw [hVk]
    have : (K.start F).V.getD k none = _ := getD_range (by rw [← lP]; exact hk')
    rw [this]
    by_cases hkm : k < K.q.P.length
    · rw [ite_eq_left hkm]
      show match K.V.getD k none with
        | some v => st.V (onto _ K.q.P.length u.before.S.P.length k) = some _
        | none => st.V (onto _ K.q.P.length u.before.S.P.length k) ≠ some 49
      rw [onto_old hkm, hV _ (hen.seen.lenP k hkm |> fun h => by rwa [show (entry u.before.S u.creator (u.args.lent K.sig)).P = u.before.S.P from (enter_grafts _ _ _ []).2.1] at h) fun hm => (hen.loads.1 _ hm).2 k hkm rfl]
      refine hen.contents k hkm fun x hx e => hlf x (by rw [lP]; omega) ?_
      exact (grafts_parent_old hx).trans e
    · rw [ite_eq_right hkm]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hkm)
      have hq : (K.view u).q (K.q.P.length + j) = u.before.S.P.length + j := onto_new
      cases hg : K.gift F (K.q.P.length + j) with
      | some v =>
        -- a value has arrived there
        obtain ⟨g, hg', rfl⟩ := Option.map_eq_some_iff.1 hg
        have hgm := List.mem_of_find?_eq_some hg'
        have hgc := List.find?_some hg'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hgc
        obtain ⟨hgv', hge⟩ := hgc
        show st.V ((K.view u).q (K.q.P.length + j)) = some ((K.sense u.args u.before).v g.2)
        obtain ⟨g₁, hg₁, e₁, e₂⟩ := hen.loads.2.2 g.1 hgv'
        have : g₁ = g := inj_of_nodup hgn hg₁ hgm e₁
        subst this
        rw [hq, show j = F.place (F.home g₁.1) by omega, hVd _ hgv']; exact e₂
      | none =>
        have hnd : K.q.P.length + j ∉ K.docks F := fun hm => by
          obtain ⟨i, hi, e⟩ := List.mem_map.1 hm
          obtain ⟨hi₁, hi₂⟩ := List.mem_filter.1 hi
          obtain ⟨g, hg₁, rfl⟩ := hgv i (List.mem_range.1 hi₁) hi₂
          have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 hg) g hg₁
          simp only [hi₂, Bool.true_and, decide_eq_true_eq] at this
          exact this e
        have hun : st.S.I ((K.view u).q (K.q.P.length + j)) = .uninit := (hAm.here.fit.init _ hk' hlf).trans (by
          show ((K.launched F).I).getD (K.q.P.length + j) .uninit = _
          have : ((K.launched F).I).getD (K.q.P.length + j) .uninit = _ := getD_range (f := fun k => if k ∈ K.docks F then InitSt.init else if k ∈ [] then .moved else (K.q.extend (.frame 1) F.frame).s.I k) hk'
          rw [this, ite_eq_right hnd, ite_eq_right List.not_mem_nil]
          show (K.q.I ++ List.replicate F.frame.length InitSt.uninit).getD _ .uninit = _
          rw [getD_grown hn.1, ite_eq_right hkm])
        intro e
        have := (hAm.here.stored.1.vInvO ((K.view u).q (K.q.P.length + j))).1 (by rw [e]; nofun)
        have := hun.symm.trans this.2.2.1; cases this
  · show F.env _ _ u.args x = _
    rw [← env_bare, hs, hargs]
    exact env_on (C := K.case) (r := K.view u) (fun b => onto_new) (fun b => onto_new) x

/-- **The C7 of the created context** (B7.11): it is legal at each normal end, it satisfies the guarantee, and it leaves what the contract declares. -/
theorem Errand.closes (hop : K.Opens F) (hen : K.Enlisted (K.sense u.args u.before) u.creator u.args u.before) (hes : K.sig.endSelf = false) {R : Pass} (hcl : K.Closes R) {E : Nat → Bool} {α : Nat → Nat} {pt : Point} (hset : (K.loom F).settled R)
    (hst : Stands (K.loom F) (Errand.ground T u) (K.view u) R E α pt) {h : Past Θf Empty} (hl : K.Led u T.crew h) (hc0 : u.ctx ≠ 0) :
    Legal u.ctx (.finish : Demand Θf) pt.st ∧ ∀ o w st', Succ u.ctx (.finish : Demand Θf) pt.st o w st' → K.task.During u T.crew (h ++ [Rec.of u.ctx .finish o pt.st st']) ∧ K.task.Post u T.crew (h ++ [Rec.of u.ctx .finish o pt.st st']) st' := by
  obtain ⟨⟨hn, hu, hsolo, hlow, hla, hle⟩, -⟩ := hop
  obtain ⟨c₁, c₂, c₃, c₄⟩ := hcl
  have hs := hset.2
  rw [ite_eq_left (show (K.loom F).sent = true from rfl)] at hs
  obtain ⟨hk₀, -, hun, -⟩ := hs
  have hAm := hst.among
  rw [hun.quit] at hAm
  have hstk : _ = [u.before.S.nF] := hst.lone _ rfl
  have hν := hen.reads
  have cont : ∀ k < R.p.P.length, isLeaf R.p.P k → match R.V.getD k none with
      | some v => pt.st.V ((K.view u).q k) = some ((K.view u).v v)
      | none => pt.st.V ((K.view u).q k) ≠ some 49 := fun k hk hlf => by
    have := hst.contents k hk hlf
    rw [Pass.fills_at hk, Pass.content_free fun j kd hj => by rw [hk₀] at hj; cases hj] at this; exact this
  have hd : ∀ k < R.p.P.length, R.p.s.pframe k = some 1 → isLeaf R.p.P k → pt.st.V ((K.view u).q k) ≠ some 49 := fun k hk hp hlf e => by
    have h₁ := cont k hk hlf
    have h₂ := c₄ k hk hp
    cases hv : R.V.getD k none with
    | none => rw [hv] at h₁; exact h₁ e
    | some v =>
      rw [hv] at h₁ h₂
      exact h₂ (congrArg some (hν.due.1 (Option.some.inj (h₁.symm.trans e))))
  refine ⟨hAm.finishes c₁ hc0 hstk hd, fun o w st' hsu => ?_⟩
  obtain ⟨hA, hC, hdone, hVs⟩ := hAm.ended (L := K.eff) (Y := K.t.lent K.sig) c₁ hstk hsu hd c₂ fun k hk => (c₃ k hk).1
  have hk := hAm.here.kernel
  have hk' : KInvCA st'.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hsu
  have e₁ : K.eff.map (K.view u).q = K.eff.map (K.sense u.args u.before).q := List.map_congr_left fun k hk => onto_old (hle k hk)
  have e₂ : (K.t.lent K.sig).map α = u.args.lent K.sig := by
    conv => rhs; rw [← lent_bare, hen.args, lent_on]
    refine List.map_congr_left fun i hi => ?_
    exact (hst.lits.1 i (Nat.lt_of_lt_of_le (hla i hi) (Nat.le_add_right ..))).trans (onto_old (hla i hi))
  rw [e₁, e₂] at hA
  have hleft : K.Left₁ (K.sense u.args u.before) st' := fun k hk => by
    obtain ⟨⟨g₁, -, g₂⟩, g₃, g₄⟩ := c₃ k hk
    cases hv : K.V'.getD k none with
    | none => trivial
    | some v =>
      rw [hv] at g₄
      have := cont k g₁ g₃
      rw [g₄.resolve_left nofun] at this
      show st'.V ((K.sense u.args u.before).q k) = _
      rw [← show (K.view u).q k = (K.sense u.args u.before).q k from onto_old (hle k hk), hVs k g₁ g₂ g₃]
      exact this
  have hled : K.Led u T.crew (h ++ [Rec.of u.ctx .finish o pt.st st']) := by
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy e => ?_, Crew.governed_snoc hl.governs (fun d' o' e => ?_) (confinedF _), fun r hr x hx => ?_⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hl.gives y hy
      · cases List.mem_singleton.1 hy; exact ⟨hA, hC, fun _ => hleft⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact hl.mild y hy
      · cases List.mem_singleton.1 hy
        refine fun q r x hq hx => hA.seats hk hk' hsu hAm.here.known (Nat.lt_of_lt_of_le hq hst.grown.1) (fun ⟨f, hf, e⟩ => ?_) hx
        rw [show pt.st.S.stk (Errand.ground T u).ctx = [u.before.S.nF] from hstk] at hf
        cases List.mem_singleton.1 hf
        obtain ⟨k, hk₁, rfl, hp⟩ := hAm.here.fit.framed (r := q) (by rw [SC.view_top hstk]; exact pframe_iff.1 e)
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hset.1 k hk₁ (pframe_iff.2 hp))
        have : (K.view u).q (K.q.P.length + j) = u.before.S.P.length + j := onto_new
        rw [show (K.loom F).first = K.q.P.length from rfl, this] at hq
        exact absurd hq (Nat.not_lt.2 (Nat.le_add_right ..))
    · rcases List.mem_append.1 hy with hy | hy
      · exact hl.quiet y hy e
      · cases List.mem_singleton.1 hy; nofun
    · cases (show (⟨.op _ (.core .finish) _ _ _, pt.st, st'⟩ : Rec Θf Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); trivial
    · rw [lastOf_snoc] at hr hx ⊢
      have hu' : st'.S.flat.Usable r := Classical.byContradiction fun hu => by
        have := hA.clean hAm.clean r hr hu
        rw [show (Rec.of _ _ o pt.st st' : Rec Θf Empty).post = st' from rfl, this] at hx; cases hx
      exact hk'.1.2.1.1.2.2.1 r hu' x hx
  have hdu := hled.during
  refine ⟨hdu, hleft, ?_, fun e => absurd (hes.symm.trans e) nofun, hdu.declares⟩
  have := hdu.covers
  rw [lastOf_snoc] at this; exact this

theorem Errand.led_nil {C : Crew Θf Empty} (hen : K.Enlisted (K.sense u.args u.before) u.creator u.args u.before) (hk : KInvCA u.before.S) : K.Led u C [] := by
  refine ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, Crew.governed_nil, fun r hr x hx => ?_⟩
  have hu' : u.before.S.flat.Usable r := Classical.byContradiction fun hu => by
    have := hen.clean r hr hu
    rw [show lastOf u.before ([] : Past Θf Empty) = u.before from rfl, this] at hx; cases hx
  exact hk.1.2.1.1.2.2.1 r hu' x hx

/-- **A function whose code has such an execution is verified against its contract of task** (B7.1; B7.5; B7.11), for every use that the precondition allows, under the interference that the contract tolerates. -/
theorem Errand.undertaken {m : Mach} {fuel : Nat} (hsv : K.Serves F fuel) (hsig : F.sig = K.sig) (hF : F.Formed) (hsi : Sited T.sigs F.body) (hsil : K.sig.result = none ∧ K.sig.channel = none ∧ K.sig.endSelf = false) (hr : ∀ u, T.cast u.ctx = some u → u.fn = F.name → KInvCA u.before.S → Ringed T u) (ha : ∀ f c t s, T.assoc f c t s) :
    Undertaken T (Ext.empty Θf) m K.task F := by
  refine ⟨hsig, hF, hsi, ⟨hsil.1, hsil.2.1⟩, fun u hfn hcast _ hen _ hk => ?_⟩
  have hen : K.Enlisted (K.sense u.args u.before) u.creator u.args u.before := hen
  obtain ⟨hop, hsim, hex⟩ := hsv
  split at hex
  · rename_i O hO
    have hT := Errand.tends (T := T) (F := F) hop hen (hr u hcast hfn hk) ha
    have hc0 : u.ctx ≠ 0 := by
      have := hk.1.1.1.initial
      intro e
      have e : u.before.S.C.length = 0 := e
      rw [List.getElem?_eq_none (by omega)] at this; exact this
    have hcode : onPlan (LVal.on (K.view u)) (F.code K.q.A.length K.q.P.length ⟨[], [], none⟩) = F.served u.auth u.place := by
      obtain ⟨-, -, hplain, -⟩ := hop
      exact code_on (r := K.view u) hen.reads (fun b => onto_new) (fun b => onto_new) hplain.1 hplain.2 ⟨[], [], none⟩
    have hW := Loom.exec_sound (m := m) (b := true) (hT := hT) (ds := []) nofun _ (fun e => by cases e) (Loom.simple.lists rfl hsim) hO (fun w => w.isNone) (Loom.simple_frag (fun f K' h => by cases h) _ _ hsim)
    rw [hcode] at hW
    refine ⟨weaving (K.weave T u), _, _, [], ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => h, hW, fun _ h => absurd h List.not_mem_nil, fun _ => rfl, fun o w st _ hsu => ?_, fun B L pt h => B.2.1 L pt h, fun L h hm hD => (hD h hm).during, fun _ _ _ h => h.elim, fun B hB h pt hp _ => ?_⟩
    · refine ⟨[], [], ⟨rfl, rfl⟩, Errand.led_nil hen hk, _, .head _, rfl, _, .refl, hop.2.2.2.1, _, _, Errand.starts hop hen hk hF hsig hsu⟩
    · obtain ⟨-, rfl⟩ := outs_some hB
      obtain ⟨as, h', ⟨-, hL⟩, ho, R, hR, -, env₀, -, hset, E, α, hst⟩ := hp
      cases hL
      exact Errand.closes hop hen hsil.2.2 (hex _ (mem_leaving.1 hR)) hset hst ho hc0
  · exact hex.elim

end

end Ern.Corpus.ControlFlow.Roles
