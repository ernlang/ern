import Ern.Corpus.ControlFlowActed

/-!
# Control flow corpus: the verification of a function by its cases (test module)

A function is verified against a public contract on roles by a finite check of each case: the path of its code on the pattern that the O6 gives, the delivery of its result, and what its O7 leaves (B4.3; B4.6.1). `Terms.implements`: the check gives the conformity for every use of the contract, in every state that satisfies its
precondition.

* `Case.start`, `Case.stage`: the activation at its start;
* `Here.anchored`: the destination of the caller is ordered with the anchors that are not of the callee (S1 §63.6–7);
* `Case.Closes`: the check of the end, the relinquishment of an `end self` receiver included (B5.6.4).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Straight

/-! ## The anchors at the delivery -/

theorem chain_linear {org : Nat → Option Nat} : ∀ n i, i < n → ∀ x ∈ i :: chain org i, ∀ y ∈ i :: chain org i, x = y ∨ x ∈ chain org y ∨ y ∈ chain org x
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, hn => fun x hx y hy => by
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl rfl
      · exact .inr (.inr hy)
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact .inr (.inl hx)
      · obtain ⟨o, ho, hlt, hx⟩ := mem_chain hx
        obtain ⟨o', ho', -, hy⟩ := mem_chain hy
        cases ho.symm.trans ho'
        exact chain_linear n o (by omega) x (List.mem_cons.2 hx) y (List.mem_cons.2 hy)

section
variable {p : Pat} {α π : Nat → Nat} {st : Shared} {c : Nat}

/-- **The anchors that the caller has given are ordered with a place of its frame** (S1 §44, §63.6–7): the root of the chain is not held by the callee. -/
theorem Here.anchored (h : Here p α π st c) {f g : Nat} {rest : List Nat} (hstk : st.S.stk c = f :: g :: rest) {k : Nat} (hk : k < p.A.length) (hr : p.rooted k) (ha : st.S.flat.Active (α k)) : EffAnchorOKC st.S (α k) (some g) := by
  have hkk := h.kernel
  have hw : WF3 st.S.flat := hkk.1.1.2
  have hf := h.fit
  have htop : (st.S.view c).top = f := SC.view_top hstk
  have hsolo : p.solo = true := hr.1
  obtain ⟨z, g', hz, za, zo, hg, hm⟩ := anchor_active hkk ha
  have hh₀ : st.S.flat.org (st.S.flat.effAnchor (α k)) = none := effAnchor_root hw (α k)
  -- the root is not a role of the callee
  have hout : Outside p α (st.S.flat.effAnchor (α k)) := by
    obtain ⟨-, hx, t, ht, hte⟩ := hr
    have hta : α t ∈ α k :: st.S.flat.ancs (α k) := by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact .head _
      · refine .tail _ ?_
        have hke : p.ext ≤ k := Nat.le_of_not_lt fun e => by rw [show p.s.ancs k = [] from chain_none (hx k e)] at ht; cases ht
        obtain ⟨y, hy⟩ : ∃ y, p.A[k]? = some y := ⟨_, List.getElem?_eq_getElem hk⟩
        obtain ⟨z', h₁, h₂, -⟩ := hf.row k y hke hy
        obtain ⟨v, hv, va⟩ := ha
        cases (show st.S.A[α k]? = some v from hv).symm.trans h₁
        exact (hf.anc_image (fun b y t hy ho => ⟨hw.origins b y t hy ho, fun ya => (hkk.1.2.1.1.2.1 b y t hy ho).elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya⟩⟩) hx _ k (Nat.lt_succ_self _) hke ⟨y, hy, h₂.symm.trans va⟩ t ht).1
    rcases chain_linear _ (α k) (Nat.lt_succ_self _) _ (List.mem_cons.2 (effAnchor_mem st.S.flat (α k))) (α t) hta with e | hm' | hm'
    · rw [e]; exact hf.outside_ext hte
    · exact hf.outside_chain hsolo hkk _ (α t) (Nat.lt_succ_self _) (hf.extern t hte).2 (hf.outside_ext hte) _ hm'
    · rw [show Access.chain st.S.flat.org (st.S.flat.effAnchor (α k)) = [] from chain_none hh₀] at hm'; cases hm'
  have hne : g' ≠ f := by
    obtain ⟨-, h₂, h₃⟩ := hf.shut _ z hz za hout
    cases hzh : z.holder with
    | frame x => rw [hzh] at hg h₂; cases hg; exact fun e => h₂ (by rw [htop, e])
    | place q =>
      rw [hzh] at hg h₃
      intro e
      obtain ⟨t, ht, rfl, -⟩ := hf.framed (show FrameOf st.S.flat q (st.S.view c).top by rw [htop, ← e]; exact pframe_iff.1 hg)
      exact h₃ t ht rfl
  unfold EffAnchorOKC
  rw [hz]; simp only [OptP]; rw [hg]
  -- one live context
  have h₀ : c = 0 := Classical.byContradiction fun hne => by
    have := hkk.1.1.1.nonempty 0 (live_zero hkk)
    exact this (h.alone hsolo 0 fun e => hne e.symm)
  subst h₀
  have hs : st.S.Sole := by
    refine ⟨?_, fun d hd => Classical.byContradiction fun hne => hkk.1.1.1.nonempty d hd (h.alone hsolo d hne)⟩
    have := hkk.1.1.1.initial
    cases h : st.S.C[0]? with
    | none => rw [h] at this; exact this.elim
    | some x =>
      rw [h] at this
      obtain ⟨stk, life, par⟩ := x
      obtain ⟨h₁, h₂⟩ : life = .live ∧ par = none := this
      subst h₁; subst h₂; exact ⟨stk, rfl⟩
  show st.S.ancestorC g' g
  have hdec := single_decreasing hs hkk.1.1.1
  rw [single_ancestorC hs hdec]
  rw [single_frames hs, hstk] at hm
  unfold ancestor
  rw [hstk] at hdec ⊢
  have hfg : f ≠ g := fun e => by
    have := (List.pairwise_cons.1 hdec).1 g (.head _); omega
  rw [List.dropWhile_cons_of_pos (by simpa using hfg), List.dropWhile_cons_of_neg (by simp)]
  exact (List.mem_cons.1 hm).resolve_left hne

end

/-! ## The start of an activation -/

/-- The values designate roles of the case. -/
def lowIn (n m : Nat) : LVal → Bool
  | .data _ => true
  | .desig a q => decide (a < n ∧ q < m)
  | .desigs l => l.all fun t => decide (t.1 < n ∧ t.2 < m)

def lowEntering (n m : Nat) (t : Entering) : Prop := (∀ v ∈ t.args, lowIn n m v.2 = true) ∧ (∀ d ∈ t.implicit, d.1 < n ∧ d.2 < m) ∧ ∀ d ∈ t.dest, d.1 < n ∧ d.2 < m

instance (n m : Nat) (t : Entering) : Decidable (lowEntering n m t) := by unfold lowEntering; infer_instance

theorem lowEntering.agree {n m : Nat} {t : Entering} (h : lowEntering n m t) {r r' : Sense} (ha : ∀ i < n, r.a i = r'.a i) (hq : ∀ k < m, r.q k = r'.q k) (hv : r.v = r'.v) : t.on r = t.on r' := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have one : ∀ {v : LVal}, lowIn n m v = true → v.on r = v.on r' := fun {v} h => by
    cases v with
    | data vs => simp only [LVal.on, hv]
    | desig a q => obtain ⟨g₁, g₂⟩ := of_decide_eq_true h; simp only [LVal.on, ha a g₁, hq q g₂]
    | desigs l => exact congrArg LVal.desigs (List.map_congr_left fun t ht => by obtain ⟨g₁, g₂⟩ := of_decide_eq_true (List.all_eq_true.1 h t ht); rw [ha _ g₁, hq _ g₂])
  unfold Entering.on
  congr 1
  · exact List.map_congr_left fun v hv => by rw [one (h₁ v hv)]
  · exact List.map_congr_left fun d hd => by rw [ha _ (h₂ d hd).1, hq _ (h₂ d hd).2]
  · cases hd : t.dest with
    | none => rfl
    | some d => simp only [Option.map_some, ha _ (h₃ d hd).1, hq _ (h₃ d hd).2]

/-- What a function keeps private for a case: the routes that it declares, the cases of its own sites, and its new roles that survive its O7. -/
structure Sheet where
  fuel : Nat := 60
  via : List (Nat × List Opd) := []
  hints : List Hint := []
  ex : List Nat := []

/-- The names of the parameters, on the roles. -/
def namesOn (F : Func Θf Empty) (C : Case) : Names := (F.names C.q.A.length C.q.P.length C.t).reverse

section
variable {F : Func Θf Empty} {C : Case} {r : Sense} {N M : Nat}

theorem designate_on (ha : ∀ b, r.a (C.q.A.length + b) = N + b) (hq : ∀ b, r.q (C.q.P.length + b) = M + b) (k : Nat) : (F.designate C.q.A.length C.q.P.length k).on r = F.designate N M k := by
  show LVal.desig _ _ = .desig _ _; rw [ha, hq]

theorem names_on (ha : ∀ b, r.a (C.q.A.length + b) = N + b) (hq : ∀ b, r.q (C.q.P.length + b) = M + b) : F.names N M (C.t.on r) = (F.names C.q.A.length C.q.P.length C.t).map fun v => (v.1, v.2.on r) := by
  have hv : ∀ i, F.value N M (C.t.on r) i = (F.value C.q.A.length C.q.P.length C.t i).map (LVal.on r) := fun i => by
    unfold Func.value
    cases F.sig.params[i]? with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      split
      · rw [← designate_on ha hq]; rfl
      · show ((C.t.args.map fun v => (v.1, v.2.on r)).find? _).map _ = ((C.t.args.find? _).map _).map _
        rw [List.find?_map]
        cases hf : C.t.args.find? fun x => decide (x.1 = i) with
        | none => rw [show C.t.args.find? ((fun x => decide (x.1 = i)) ∘ fun v => (v.1, v.2.on r)) = none from hf]; rfl
        | some v => rw [show C.t.args.find? ((fun x => decide (x.1 = i)) ∘ fun v => (v.1, v.2.on r)) = some v from hf]; rfl
  unfold Func.names
  simp only [List.map_append, List.map_map, List.map_filterMap, hv]
  congr 1
  · exact filterMap_same fun n _ => by cases F.value C.q.A.length C.q.P.length C.t n.2 <;> rfl
  · congr 1
    · show (F.schema.implicit.zip (C.t.implicit.map _)).map _ = _
      rw [List.zip_map_right, List.map_map]; rfl
    · congr 1
      · cases F.sig.result with
        | none => rfl
        | some s => show [_] = [_]; rw [← designate_on ha hq]; rfl
      · exact List.map_congr_left fun n _ => by rw [← designate_on ha hq]; rfl

/-- The bindings of the callee are the images of the names of the roles. -/
theorem env_on (ha : ∀ b, r.a (C.q.A.length + b) = N + b) (hq : ∀ b, r.q (C.q.P.length + b) = M + b) (x : Nat) : F.env N M (C.t.on r) x = (look (namesOn F C) x).map (LVal.on r) := by
  have key : ∀ (l : List (Nat × LVal)) (e : Env) (y : Nat), install e l y = match l.reverse.find? fun t => decide (t.1 = y) with
      | some v => some v.2
      | none => e y := fun l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons v l ih =>
      intro e y
      show install (bind e (some v.1) (some v.2)) l y = _
      rw [ih, List.reverse_cons, List.find?_append]
      cases l.reverse.find? fun t => decide (t.1 = y) with
      | some w => rfl
      | none =>
        show (if y = v.1 then some v.2 else e y) = _
        by_cases h : v.1 = y
        · rw [ite_eq_left h.symm]; simp [h]
        · rw [ite_eq_right (Ne.symm h)]; simp [h]
  unfold Func.env
  rw [key, names_on ha hq, ← List.map_reverse, List.find?_map]
  unfold look namesOn
  rw [show ((fun t : Nat × LVal => decide (t.1 = x)) ∘ fun v : Nat × LVal => (v.1, v.2.on r)) = fun t => decide (t.1 = x) from rfl]
  cases (F.names C.q.A.length C.q.P.length C.t).reverse.find? fun t => decide (t.1 = x) <;> rfl

end

/-- The place `k` is a part of the receiver. -/
def Case.receives (C : Case) (k : Nat) : Prop := ∃ d ∈ C.t.receiver, partOf C.q.P k d

instance (C : Case) (k : Nat) : Decidable (C.receives k) := by unfold Case.receives; infer_instance

/-- The data of the activation after its O6. -/
def Case.start (C : Case) (F : Func Θf Empty) : Run where
  p := C.q.extend (.frame 1) F.frame
  V := (List.range (C.q.P.length + F.frame.length)).map fun k => if k < C.q.P.length then C.V.getD k none else none
  env := namesOn F C
  solid := true
  duties := if F.sig.endSelf then ((List.range C.q.P.length).filter fun k => decide (C.V.getD k none = some 49 ∧ C.receives k)).map fun k => (k, some k) else []

/-- What is fixed for the activation. -/
def Case.stage (C : Case) (F : Func Θf Empty) (terms : Nat → Option Terms) (ties : Nat → Entering → Pat → List (Option Nat) → Bool) (S : Sheet) : Stage where
  K := { sums := C.sums, near := C.near, own := C.q.P.length, out := C.homes }
  n := C.q.A.length + (tops F.frame).length
  dest := C.t.dest.map (·.1)
  via := S.via
  terms := terms
  ties := ties
  hints := S.hints
  m := C.q.P.length
  eff := C.eff

/-- The O4 of the delivery (B4.6.1, step 3). -/
def handing (v : Delivery) : Head Θf Empty := .transfer (.lit (.desig v.a v.p)) (.lit (.desig v.r v.d))

/-- The stage of the delivery, which exercises the authority of the result. -/
def Stage.last (G : Stage) : Stage := { G with dest := none }

/-- **The path of an activation**: its code, then the delivery of its result. -/
def Case.path (C : Case) (F : Func Θf Empty) (terms : Nat → Option Terms) (ties : Nat → Entering → Pat → List (Option Nat) → Bool) (S : Sheet) : Option Run :=
  ((C.stage F terms ties S).exec S.fuel (F.code C.q.A.length C.q.P.length C.t) (C.start F)).bind fun x => match x.1 with
    | some _ => none
    | none => match F.delivery C.q.A.length C.q.P.length C.t with
      | none => some x.2
      | some v => (C.stage F terms ties S).last.act x.2 (handing v) none

/-- The conditions of the start. -/
def Case.Opens (C : Case) (F : Func Θf Empty) : Prop := (C.q.neat ∧ Upward F.frame ∧ lowEntering C.q.A.length C.q.P.length C.t ∧ ∀ a ∈ C.t.ceded F.sig, C.q.Inner a) ∧ (∀ e ∈ namesOn F C, inside (C.q.A.length + (tops F.frame).length) e.2 = true) ∧
  (∀ d ∈ (C.start F).duties, ∀ k ∈ d.2, (C.start F).owes k) ∧ (planAll plainLit F.body = true ∧ F.schema.cell < 50) ∧ (∀ x ∈ C.near, x.1 + x.2 < C.q.P.length) ∧ ∀ k ∈ C.homes, k < C.q.P.length

instance (C : Case) (F : Func Θf Empty) : Decidable (C.Opens F) := by
  unfold Case.Opens Pat.neat Upward
  infer_instance

/-- The alternative that the contents of the destination give (B5.1.1–3). -/
def Case.Gives (C : Case) (g : Sig) : Prop := match g.channel with
  | none => C.i = .returned
  | some h => ∃ x ∈ [Alternative.success, .failure], C.i = x.reply ∧ h.code x < 50 ∧ ∃ d ∈ C.t.dest, d.2 < C.q.P.length ∧ ∃ s ∈ g.result, ∃ l ∈ s.locate C.q'.P d.2 h.disc, isLeaf C.q'.P l ∧ C.V'.getD l none = some (h.code x)

instance (C : Case) (g : Sig) : Decidable (C.Gives g) := by unfold Case.Gives; split <;> infer_instance

/-- The place `k` is in the charge of the error (B5.6.4). -/
def Case.charges (C : Case) (g : Sig) (k : Nat) : Prop := ∃ h ∈ g.channel, ∃ d ∈ C.t.dest, d.2 < C.q.P.length ∧ ∃ s ∈ g.result, ∃ j ∈ h.failureParts, ∃ l ∈ s.locate C.q'.P d.2 j, partOf C.q'.P k l

instance (C : Case) (g : Sig) (k : Nat) : Decidable (C.charges g k) := by unfold Case.charges; infer_instance

/-- The duty `d` of the receiver has been discharged, or a declared survivor has it, in the charge of an error. -/
def Case.settles (C : Case) (g : Sig) (d : Nat × Option Nat) : Prop := ∀ k ∈ d.2, k < C.q.P.length ∧ Run.owes ⟨C.q', C.V', [], none, [], false, []⟩ k ∧ (∃ R ∈ C.rets, R.site = k ∧ R.duty = true) ∧ (C.i = .failure → C.charges g k)

instance (C : Case) (g : Sig) (d : Nat × Option Nat) : Decidable (C.settles g d) := by unfold Case.settles; infer_instance

/-- The record `y'` of an authority after an error, whose record was `y` before the call: if the receiver held it and it is still active, it is in the charge of the error. -/
def Case.yieldsRow (C : Case) (g : Sig) (p : Nat) (y y' : Authority) : Prop := y.active = true → y'.active = true → match y.holder with
  | .place u => partOf C.q.P u p → match y'.holder with
    | .place u' => u' < C.q.P.length ∧ C.charges g u'
    | .frame _ => False
  | .frame _ => True

instance (C : Case) (g : Sig) (p : Nat) (y y' : Authority) : Decidable (C.yieldsRow g p y y') := by
  unfold Case.yieldsRow
  refine @instDecidableForall _ _ _ (@instDecidableForall _ _ _ ?_)
  split
  · refine @instDecidableForall _ _ _ ?_
    split <;> infer_instance
  · infer_instance

/-- What an error does with the rights of the receiver: those that are still active are in its charge. -/
def Case.yieldsBack (C : Case) (g : Sig) (p : Nat) : Prop := C.i = .failure → ∀ j < C.q.A.length, C.q.ext ≤ j → ∀ y ∈ C.q.A[j]?, ∀ y' ∈ C.q'.A[j]?, C.yieldsRow g p y y'

instance (C : Case) (g : Sig) (p : Nat) : Decidable (C.yieldsBack g p) := by unfold Case.yieldsBack; infer_instance

/-- **The receiver of an `end self` function is relinquished** (B5.6.4; B6.8.3), on the roles, for the duties `du` at the end of the path. -/
def Case.Relinquishes (C : Case) (g : Sig) (du : List (Nat × Option Nat)) : Prop := ∃ p ∈ C.t.receiver, p < C.q.P.length ∧ (∀ k < C.q.P.length, ¬ OwnedIn C.q'.P p k ∧ ¬ OwnedIn C.q.P p k) ∧ (∀ k ∈ footprint C.q'.P p, C.q'.s.I k ≠ .init) ∧
  (∀ k < C.q.P.length, partOf C.q.P k p → C.V.getD k none = some 49 → ∃ d ∈ du, d.1 = k) ∧ (∀ d ∈ du, C.settles g d) ∧ C.yieldsBack g p

instance (C : Case) (g : Sig) (du : List (Nat × Option Nat)) : Decidable (C.Relinquishes g du) := by unfold Case.Relinquishes; infer_instance

/-- The contents of the end are those of the case, and no leaf of the frame owes its end. -/
def Case.fills (C : Case) (R : Run) : Prop := (∀ k < C.q.P.length, match C.V'.getD k none with
    | some v => R.V.getD k none = some v
    | none => R.V.getD k none ≠ some 49) ∧ ∀ k < R.p.P.length, R.p.s.pframe k = some 1 → R.V.getD k none ≠ some 49

instance (C : Case) (R : Run) : Decidable (C.fills R) := by
  unfold Case.fills
  refine @instDecidableAnd _ _ (@Nat.decidableBallLT _ _ fun k _ => ?_) _
  split <;> infer_instance

/-- **The end of the path is the outcome of the case.** -/
def Case.Closes (C : Case) (g : Sig) (ex : List Nat) (R : Run) : Prop := (R.p.departs C.q' (List.range C.q.A.length ++ ex) ∧ C.q'.P.length = C.q.P.length ∧ C.q'.ext = C.q.ext ∧ C.q.A.length ≤ C.q'.A.length ∧ ex.length + C.q.A.length = C.q'.A.length ∧ ∀ i ∈ ex, C.q.A.length ≤ i) ∧
  (C.fills R ∧ C.q.covered C.q' C.V C.V' C.rets) ∧ C.Gives g ∧ (g.endSelf = true → C.Relinquishes g R.duties)

instance (C : Case) (g : Sig) (ex : List Nat) (R : Run) : Decidable (C.Closes g ex R) := by unfold Case.Closes; infer_instance

/-- The plan is one of those that a path derives (`Frag`), and the functions that it names have a contract. -/
def simple (terms : Nat → Option Terms) : (Option Way → Bool) → Plan Θf Empty → Bool
  | A, .skip => A none
  | A, .op _ _ .skip .skip => A none
  | A, .seq p q => simple terms (fun | none => true | some w => A (some w)) p && simple terms A q
  | A, .cond _ p q => simple terms A p && simple terms A q
  | A, .block ℓ _ p => A none && simple terms (fun | none => true | some w => decide (w.target = ℓ) || A (some w)) p
  | A, .exit w none => A (some w)
  | A, .edge _ _ q => simple terms A q
  | A, .scope _ p => simple terms A p
  | A, .call cl => A none && match cl.fn with
    | .code f => (terms f).isSome
    | .held _ _ => true
  | _, _ => false

theorem simple_frag {W : Owing Θf} {terms : Nat → Option Terms} (hp : ∀ f K, terms f = some K → W.pacts f = some K.pact) {φ : LVal → LVal} : ∀ (p : Plan Θf Empty) (A : Option Way → Bool), simple terms A p = true → Frag W A (onPlan φ p)
  | .skip, _, h => h
  | .op hd x p q, A, h => by
    cases p <;> first | (cases h; done) | skip
    cases q <;> first | (cases h; done) | skip
    exact ⟨h, rfl, rfl⟩
  | .seq p q, A, h | .cond _ p q, A, h => by
    simp only [simple, Bool.and_eq_true] at h
    exact ⟨simple_frag hp p _ h.1, simple_frag hp q _ h.2⟩
  | .block ℓ x p, A, h => by
    simp only [simple, Bool.and_eq_true] at h
    exact ⟨h.1, simple_frag hp p _ h.2⟩
  | .exit w o, A, h => by
    cases o with
    | some => cases h
    | none => exact ⟨rfl, h⟩
  | .edge _ _ q, A, h => simple_frag hp q A h
  | .scope _ p, A, h => simple_frag hp p A h
  | .call cl, A, h => by
    simp only [simple, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    show known W (onCallee φ cl.fn)
    cases hf : cl.fn with
    | code f =>
      rw [hf] at h
      obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 h.2
      exact ⟨_, hp f K hK⟩
    | held => trivial
  | .loop _, _, h | .trap, _, h | .intro _ _, _, h | .register _ _, _, h => by cases h

/-- **The check of a case of a function**, against the contracts `terms` of its callees. -/
def Case.Serves (C : Case) (F : Func Θf Empty) (terms : Nat → Option Terms) (ties : Nat → Entering → Pat → List (Option Nat) → Bool) (S : Sheet) : Prop := (C.Opens F ∧ simple terms (·.isNone) (F.code C.q.A.length C.q.P.length C.t) = true) ∧ OptP (C.path F terms ties S) (C.Closes F.sig S.ex) False

instance (C : Case) (F : Func Θf Empty) (terms : Nat → Option Terms) (ties : Nat → Entering → Pat → List (Option Nat) → Bool) (S : Sheet) : Decidable (C.Serves F terms ties S) := by unfold Case.Serves; infer_instance

/-! ## The conformity (B4.3) -/

/-- The contracts and the associations that a table gives to the callees. -/
structure Tabled (T : Table Θf Empty) (terms : Nat → Option Terms) (ties : Nat → Entering → Pat → List (Option Nat) → Bool) : Prop where
  pacts : ∀ f K, terms f = some K → T.pacts f = some K.pact
  assoc : ∀ (r : Sense) (f c : Nat) (t : Entering) (p : Pat) (V : List (Option Nat)) (α : Nat → Nat) (st : Shared), Reads r.v → ties f t p V = true → Here p α r.q st c → Contents p r.q r.v V st → T.assoc f c (t.on ⟨α, r.q, r.v⟩) st
  rely : ∀ c s s', T.rely c s s' → s' = s
  alone : T.tasks = (fun _ => none) ∧ T.cast = fun _ => none

/-- The interpretation of the roles in the frame that the O6 opens. -/
def Case.sense (C : Case) (r : Sense) (st : Shared) : Sense := ⟨onto r.a C.q.A.length st.S.A.length, onto r.q C.q.P.length st.S.P.length, r.v⟩

/-- What the invocation owes. -/
def Case.owing (C : Case) (T : Table Θf Empty) (r : Sense) (t : Entering) (st : Shared) : Owing Θf := ⟨T.pacts, T.assoc, Unchanged C r st, t.dest.map (·.1)⟩

section
variable {T : Table Θf Empty} {terms : Nat → Option Terms} {ties : Nat → Entering → Pat → List (Option Nat) → Bool} {C : Case} {F : Func Θf Empty} {r : Sense} {c : Nat} {t : Entering} {st₀ : Shared} {S : Sheet} {g : Sig} {T' : Terms}

theorem tops_lt {s : UnitShape} : (tops s).length ≤ s.length := Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- What the activation owes at each point, for its stage and for that of its delivery. -/
theorem owes_stage (hT : Tabled T terms ties) (ho : Offered C r F.sig c t st₀) (hop : C.Opens F) (hlive : (st₀.S.view c).top ∈ st₀.S.frames) : Owes (C.owing T r t st₀) (C.stage F terms ties S) (C.sense r st₀) (some ⟨C, r, st₀⟩) c := by
  obtain ⟨⟨hn, hu, hlow, hin⟩, -, -, -, hnear, hhome⟩ := hop
  refine ⟨?_, fun d hd => ?_, fun h => ?_, fun b hb => ?_, ⟨ho.reads, ho.sums, fun q i h => ?_⟩, fun b hb R' l α st hh hsv k hk hr ha => ?_, hT.pacts, fun f t p V α st h₁ h₂ h₃ => hT.assoc (C.sense r st₀) f c t p V α st ho.reads h₁ h₂ h₃, rfl⟩
  · show t.dest.map (·.1) = (C.t.dest.map (·.1)).map _
    rw [ho.args]
    cases hd : C.t.dest with
    | none => simp [Entering.on, hd]
    | some d => simp [Entering.on, hd, Case.sense, onto_old (hlow.2.2 d hd).1]
  · obtain ⟨d, hd', rfl⟩ := Option.map_eq_some_iff.1 (show C.t.dest.map (·.1) = some _ from hd)
    exact Nat.lt_of_lt_of_le (hlow.2.2 d hd').1 (Nat.le_add_right ..)
  · exact ⟨fun h b hb => by cases hb; exact h, fun h => h _ rfl⟩
  · cases hb; exact ⟨rfl, rfl⟩
  · unfold Known.next at h
    rw [Bool.or_eq_true] at h
    by_cases hq : C.q.P.length ≤ q
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
      show onto _ _ _ _ = onto _ _ _ _ + i
      rw [Nat.add_assoc, onto_new, onto_new, Nat.add_assoc]
    · have hm : (q, i) ∈ C.near := by
        rcases h with h | h
        · exact absurd (of_decide_eq_true h) hq
        · exact List.contains_iff_mem.1 h
      have := hnear _ hm
      show onto _ _ _ _ = onto _ _ _ _ + i
      rw [onto_old (show q + i < C.q.P.length from this), onto_old (Nat.lt_of_not_le hq)]
      exact ho.near _ hm
  · have hw := (hsv _ rfl).within
    obtain ⟨B, hB⟩ := live_stack hlive ho.calm.alone
    have hstk : st.S.stk c = st₀.S.nF :: (st₀.S.view c).top :: B := by rw [hw.stacks, ite_eq_left rfl, hB]
    have hfr : FrameOf st.S.flat ((C.sense r st₀).q b) (st₀.S.view c).top := by
      rw [show (C.sense r st₀).q b = r.q b from onto_old (hhome b hb)]
      have key : ∀ {x f}, FrameOf st₀.S.flat x f → FrameOf st.S.flat x f := fun {x f} hx => by
        induction hx with
        | @frame x f z hz ho => exact .frame ((hw.spares.spots x (lt_of_getElem? hz)).trans hz) ho
        | @place x o' f z hz ho _ ih => exact .place ((hw.spares.spots x (lt_of_getElem? hz)).trans hz) ho ih
      exact key (pframe_iff.1 (ho.homes b hb))
    rw [pframe_iff.2 hfr]
    exact hh.anchored hstk hk hr ha

/-- **The data of the start are those of each state that the O6 gives.** -/
theorem opens_at (hf : F.sig = g) (ho : Offered C r g c t st₀) (hop : C.Opens F) (hlive : (st₀.S.view c).top ∈ st₀.S.frames) {o : Obs} {w : Edge × Option LVal} {st : Shared} (hs : Succ c (.enter (t.ceded F.sig) F.frame : Demand Θf) st₀ o w st) :
    At (C.sense r st₀) c (C.q.A.length + (tops F.frame).length) (some ⟨C, r, st₀⟩) (C.start F) [Rec.of c (.enter (t.ceded F.sig) F.frame) o st₀ st] ⟨F.env st₀.S.A.length st₀.S.P.length t, none, st⟩ := by
  subst hf
  obtain ⟨⟨hn, hu, hlow, hin⟩, henv, hdu, hplain, -⟩ := hop
  obtain ⟨hh, hV, hstk⟩ := Here.enter hs ho.seen hn hu ho.calm.kernel ho.calm.lib ho.calm.stored ho.calm.alone ho.calm.pinned
  obtain ⟨B, hB⟩ := live_stack hlive ho.calm.alone
  have hceded : ∀ a ∈ t.ceded F.sig, ∃ i, C.q.Inner i ∧ a = r.a i := fun a ha => by
    rw [ho.args, Entering.ceded_on] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact ⟨i, hin i hi, rfl⟩
  have hw := Within.start (c := c) hs (by rw [hB]; nofun) ho.seen hceded
  have hargs : t = C.t.on (C.sense r st₀) := by
    rw [ho.args]
    exact hlow.agree (fun i hi => (onto_old hi).symm) (fun k hk => (onto_old hk).symm) rfl
  have lP : (C.start F).p.P.length = C.q.P.length + F.frame.length := grafts_len
  have lA : (C.start F).p.A.length = C.q.A.length + (tops F.frame).length := by simp [Case.start, Pat.extend]
  have hcont : Contents (C.start F).p (C.sense r st₀).q r.v (C.start F).V st := fun k hk hl => by
    have hVk : (C.start F).V.getD k none = _ := getD_range (by rw [← lP]; exact hk)
    rw [hVk]
    by_cases hkm : k < C.q.P.length
    · rw [ite_eq_left hkm]
      show match C.V.getD k none with
        | some v => st.V (onto r.q C.q.P.length st₀.S.P.length k) = some (r.v v)
        | none => st.V (onto r.q C.q.P.length st₀.S.P.length k) ≠ some 49
      rw [onto_old hkm, hV]
      refine ho.contents k hkm fun x hx e => hl x (by rw [lP]; omega) ?_
      exact (grafts_parent_old hx).trans e
    · rw [ite_eq_right hkm]
      have hge : C.q.P.length ≤ k := Nat.le_of_not_lt hkm
      have hun : st.S.I ((C.sense r st₀).q k) = .uninit := (hh.fit.init k hk hl).trans (by
        show (C.q.I ++ List.replicate F.frame.length InitSt.uninit).getD k .uninit = _
        rw [getD_grown hn.1, ite_eq_right hkm])
      intro e
      have := (hh.stored.1.vInvO ((C.sense r st₀).q k)).1 (by rw [e]; nofun)
      have := hun.symm.trans this.2.2.1; cases this
  refine ⟨rfl, _, fun i _ => rfl, by rw [lA]; exact Nat.le_refl _, hh, hcont, fun x => ?_, fun e he => by rw [lA]; exact henv e he, nofun, fun b hb => ?_, fun _ => ⟨fun _ _ => rfl, fun j => ?_, fun j => ?_⟩, nofun⟩
  · show F.env _ _ t x = _
    rw [hargs]
    exact env_on (r := C.sense r st₀) (fun b => onto_new) (fun b => onto_new) x
  · cases hb
    refine ⟨hw, fun k _ _ => congrFun hV _, fun x hx l _ _ => ?_, fun d hd => ?_⟩
    · cases List.mem_singleton.1 hx; exact congrFun hV l
    · have howe := hdu d hd
      have hd : d ∈ (C.start F).duties := hd
      unfold Case.start at hd
      dsimp only at hd
      split at hd
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hd
        have hkm := List.mem_range.1 (List.mem_filter.1 hk).1
        have := (howe k rfl).owing (r := C.sense r st₀) hh hcont ho.reads
        rw [show (C.sense r st₀).q k = r.q k from onto_old hkm] at this
        show Course (r.q k) [_] (some ((C.sense r st₀).q k))
        rw [show (C.sense r st₀).q k = r.q k from onto_old hkm]
        exact .borne (h := []) .start ⟨this, rfl⟩
      · cases hd
  · obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    have hS : st.S = enterEffC st₀.S c (t.ceded F.sig) (F.frame.at st₀.S.P.length) := hS
    obtain ⟨-, h₂, h₃, -⟩ := enter_grafts st₀.S c (t.ceded F.sig) F.frame
    have hAl : (entry st₀.S c (t.ceded F.sig)).A.length = st₀.S.A.length := by show (mapI _ 0 st₀.S.A ++ []).length = _; simp [length_mapI]
    show onto r.a C.q.A.length st₀.S.A.length ((C.start F).p.A.length + j) = st.S.A.length + j
    rw [lA, Nat.add_assoc, onto_new, hS, h₃, List.length_append, List.length_map, hAl, Nat.add_assoc]
  · obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    have hS : st.S = enterEffC st₀.S c (t.ceded F.sig) (F.frame.at st₀.S.P.length) := hS
    obtain ⟨h₁, h₂, -⟩ := enter_grafts st₀.S c (t.ceded F.sig) F.frame
    show onto r.q C.q.P.length st₀.S.P.length ((C.start F).p.P.length + j) = st.S.P.length + j
    rw [lP, Nat.add_assoc, onto_new, hS, h₁, grafts_len, h₂, Nat.add_assoc]

theorem _root_.Ern.ControlFlow.Covers.mono {B B' : Allowance} {st st' : Shared} (h : Covers Θf B st st') (hb : ∀ s x, B s x → B' s x) : Covers Θf B' st st' :=
  ⟨fun q r x h₁ h₂ h₃ => (h.place q r x h₁ h₂ h₃).imp id fun ⟨u, h₁, h₂, x', h₃, h₄⟩ => ⟨u, h₁, h₂, x', h₃, hb _ _ h₄⟩, fun d x h₁ h₂ => (h.context d x h₁ h₂).imp id (hb _ _)⟩

/-- An O6 without parameter is always possible. -/
theorem nil_check {S : SC} {c : Nat} (hk : KInvCA S) (hc : S.stk c ≠ []) : EnterCheck S c [] :=
  ⟨hc, nofun, (by intro i hi; cases hi), nofun, enter_anchored hk hc nofun⟩

theorem _root_.Ern.ControlFlow.Entering.receiver_on {t : Entering} {r : Sense} : (t.on r).receiver = t.receiver.map r.q := by
  unfold Entering.receiver Entering.on
  simp only [List.find?_map]
  rw [show ((fun v : Nat × LVal => decide (v.1 = 0)) ∘ fun v : Nat × LVal => (v.1, v.2.on r)) = fun v => decide (v.1 = 0) from rfl]
  cases t.args.find? fun v => decide (v.1 = 0) with
  | none => rfl
  | some v => obtain ⟨n, v⟩ := v; cases v <;> rfl

/-- The end of the path: the O7 is legal, and leaves the outcome of the case, which its contract admits (B4.6.1, steps 4 and 5; B4.7.2; B5.6.4). -/
theorem closes_leaves (hf : F.sig = T'.sig) (ho : Offered C r T'.sig c t st₀) (hck : EnterCheck st₀.S c (t.ceded T'.sig)) (hop : C.Opens F) (hlive : (st₀.S.view c).top ∈ st₀.S.frames) {k₀ : Nat} (hC : T'.cases[k₀]? = some C) {R : Run} (hcl : C.Closes F.sig S.ex R) {h : Past Θf Empty} {pt : Point} {n : Nat}
    (hat : At (C.sense r st₀) c n (some ⟨C, r, st₀⟩) R h pt) (hpc : Paced (fun s s' => s' = s) st₀ h pt.st) : (⟨T'.pact, (k₀, r), c, t, st₀⟩ : Engaged Θf Empty).Leaves {} h pt.st := by
  obtain ⟨⟨hdep, z₁, z₂, z₃, z₄, z₅⟩, ⟨⟨hfl, hown⟩, hcov⟩, hgive, hrel⟩ := hcl
  obtain ⟨-, α, h₁, h₂, hh, hV, -, -, -, hserv, -⟩ := hat
  have hs := hserv _ rfl
  have hw := hs.within
  have hcalm := ho.calm
  obtain ⟨B, hB⟩ := live_stack hlive hcalm.alone
  have hc₀ : st₀.S.stk c ≠ [] := by rw [hB]; nofun
  have hstk : pt.st.S.stk c = st₀.S.nF :: (st₀.S.view c).top :: B := by rw [hw.stacks, ite_eq_left rfl, hB]
  have htop : (pt.st.S.view c).top = st₀.S.nF := SC.view_top hstk
  have hq : ∀ {k}, k < C.q.P.length → (C.sense r st₀).q k = r.q k := fun hk => onto_old hk
  have hold : ∀ {k}, k < C.q.P.length → k < R.p.P.length := fun hk => Nat.lt_of_lt_of_le hk hw.sizes.2.2
  have hceded : ∀ a ∈ t.ceded T'.sig, ∃ i, C.q.Inner i ∧ a = r.a i := fun a ha => by
    rw [ho.args, Entering.ceded_on] at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    exact ⟨i, hop.1.2.2.2 i (hf ▸ hi), rfl⟩
  refine ⟨hh.exits hdep.1.1 hstk fun k hk hp hl e => hown k hk hp ((hV.due ho.reads hk hl).1 e), fun o w st' hx => ?_⟩
  have hx : Succ c (.exit : Demand Θf) pt.st o w st' := hx
  have hia : ∀ j, (List.range C.q.A.length ++ S.ex).getD j 0 = if j < C.q.A.length then j else S.ex.getD (j - C.q.A.length) 0 := fun j => by
    rw [List.getD_eq_getElem?_getD]
    split
    · rename_i hj; rw [List.getElem?_append_left (by simpa using hj), List.getElem?_range hj]; rfl
    · rename_i hj; rw [List.getElem?_append_right (by simpa using hj), List.length_range, ← List.getD_eq_getElem?_getD]
  have L := hh.leaves hw hcalm hlive hx hdep ⟨z₁, z₂, z₃, fun j hj => by rw [hia, ite_eq_left hj], fun j hj hge => by
    have hj' : j - C.q.A.length < S.ex.length := by have hj : j < C.q'.A.length := hj; have hge : C.q.A.length ≤ j := hge; omega
    rw [hia, ite_eq_right (Nat.not_lt.2 hge), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    exact z₅ _ (List.getElem_mem _)⟩
  obtain ⟨hP, -, -, -, -, -, -, -, -, -, -, hVx⟩ := exit_facts hh.kernel hx hstk
  -- the contents of the places that existed
  have hVold : ∀ {l}, l < st₀.S.P.length → st'.V l = pt.st.V l := fun {l} hl => hVx l fun _ _ hfr => by
    obtain ⟨k, hk, e, hp⟩ := hh.fit.framed (by rw [htop]; exact hfr)
    rcases Nat.lt_or_ge k C.q.P.length with hlt | hge
    · obtain ⟨-, hs₁⟩ := hdep.2.2.1.1
      have := (hs₁ k (by rw [z₁]; exact hlt) _ (List.getElem?_eq_getElem hk)).2.1
      exact this (pframe_iff.2 hp)
    · subst e; exact absurd hl (Nat.not_lt.2 (hw.new.2 k hk hge))
  obtain ⟨eP, -⟩ := entry_nil st'.S c
  have hleaf : ∀ {k}, k < C.q.P.length → isLeaf C.q'.P k → isLeaf R.p.P k := fun {k} hk hl => by
    have h₃ := (L.fit.leaf (by rw [z₁]; exact hk)).2 hl
    rw [eP, hP, ← hq hk] at h₃
    exact (hh.fit.leaf (hold hk)).1 h₃
  have hcont : Contents C.q' r.q r.v C.V' st' := fun k hk hl => by
    rw [z₁] at hk
    have h₃ := hV k (hold hk) (hleaf hk hl)
    have h₄ := hfl k hk
    rw [hVold (hw.known.2 k hk), ← hq hk]
    cases hv : C.V'.getD k none with
    | none => rw [hv] at h₄; exact fun e => h₄ ((hV.due ho.reads (hold hk) (hleaf hk hl)).1 e)
    | some v => rw [hv] at h₄; have h₄ : R.V.getD k none = some v := h₄; rw [h₄] at h₃; exact h₃
  have hret : Returned C r c st₀ (h ++ [Rec.of c .exit o pt.st st']) st' := by
    have hl' : st'.S.stk c = (st₀.S.view c).top :: B := (L.stacks c).trans hB
    refine ⟨⟨_, L⟩, by rw [SC.view_top hl']; exact SC.mem_frames_of (c := c) (by rw [hl']; exact .head _), hcont, ho.reads, fun k hk hn => (hVold (hw.known.2 k hk)).trans (hs.kept k hk hn), fun x hx l hl hn => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact hs.prefixes x hx l hl hn
    · cases List.mem_singleton.1 hx; exact (hVold hl).trans (hs.still hl hn)
  have hsites := L.fit.sites
  rw [eP] at hsites
  have hloc : ∀ {s : UnitShape} {d j l : Nat}, d < C.q.P.length → s.locate C.q'.P d j = some l → s.locate st'.S.P (r.q d) j = some (r.q l) ∧ l < C.q'.P.length := fun {s d j l} hd e => by
    obtain ⟨g₁, g₂⟩ := hsites.locate L.fit.order (s := s) (by rw [z₁]; exact hd) _ j (Nat.lt_succ_self _)
    exact ⟨by rw [g₁, e]; rfl, g₂ l e⟩
  have hargd : ∀ d ∈ C.t.dest, (r.a d.1, r.q d.2) ∈ t.dest := fun d hd => by rw [ho.args]; show C.t.dest.map _ = _; rw [Option.mem_def.1 hd]; rfl
  refine ⟨C.i, ?_, ⟨C, hC, ho.args, rfl, hret⟩, ?_, fun he => ?_, Crew.declares_bare fun _ => rfl⟩
  · show T'.sig.Gives t st' C.i
    unfold Case.Gives at hgive
    unfold Sig.Gives
    rw [← hf]
    cases hch : F.sig.channel with
    | none => rw [hch] at hgive; exact hgive
    | some ch =>
      rw [hch] at hgive
      obtain ⟨x, -, hi, hsm, d, hd, hdl, s, hsr, l, hl, hlf, hv⟩ := hgive
      obtain ⟨g₁, g₂⟩ := hloc hdl (Option.mem_def.1 hl)
      have := hcont l g₂ hlf
      rw [hv] at this
      exact ⟨x, hi, _, hargd d hd, s, hsr, _, g₁, _, this, ho.reads.lit hsm⟩
  · exact L.covers_own hcalm hc₀ ho.seen hceded ho.reads ho.contents hcont hcov fun s x h => ⟨C, hC, h⟩
  · -- the receiver of an `end self` function
    obtain ⟨p, hp, hpl, hnone, hcons, hall, hset, hback⟩ := hrel (by rw [hf]; exact he)
    have hrec : t.receiver = some (r.q p) := by rw [ho.args, Entering.receiver_on, Option.mem_def.1 hp]; rfl
    have hu₀ : st₀.S.P.length ≤ st'.S.P.length := by rw [hP]; exact hw.grown.1.len
    have hw₀ : WF3 st₀.S.flat := hcalm.kernel.1.1.2
    have hw' : WF3 st'.S.flat := L.calm.kernel.1.1.2
    have hc' : st'.S.stk c ≠ [] := by rw [L.stacks]; exact hc₀
    have hP₀ : (entry st₀.S c (t.ceded T'.sig)).P = st₀.S.P := List.append_nil _
    have hsites₀ := ho.seen.sites
    rw [hP₀] at hsites₀
    have hk₀ := entry_kernel hcalm.kernel hck
    have hk' := entry_kernel L.calm.kernel (nil_check L.calm.kernel hc')
    have hle : ∀ {k}, k < C.q.P.length → k < C.q'.P.length := fun h => by rw [z₁]; exact h
    -- what belongs to the receiver is a part of it
    have parts₀ : ∀ {x}, Belongs st₀.S (r.q p) x → st₀.S.flat.Usable x → ∃ k < C.q.P.length, x = r.q k ∧ partOf C.q.P k p := fun {x} hx hux => by
      rcases hx with hx | hx
      · obtain ⟨k, rfl, hk⟩ := (hsites₀.part (parents_before hw₀) hpl).1 hx
        exact ⟨k, hk.1, rfl, hk⟩
      · obtain ⟨k, hk, -, h⟩ := ho.seen.ownedIn hk₀ hpl ((entry_usable hcalm.kernel hc₀).2 hux) (by rw [hP₀]; exact hx)
        exact absurd h (hnone k hk).2
    have parts' : ∀ {x}, Belongs st'.S (r.q p) x → st'.S.flat.Usable x → ∃ k < C.q.P.length, x = r.q k ∧ partOf C.q'.P k p := fun {x} hx hux => by
      rcases hx with hx | hx
      · obtain ⟨k, rfl, hk⟩ := (hsites.part (parents_before hw') (hle hpl)).1 hx
        exact ⟨k, by rw [← z₁]; exact hk.1, rfl, hk⟩
      · obtain ⟨k, hk, -, h⟩ := L.fit.ownedIn hk' (hle hpl) ((entry_usable L.calm.kernel hc').2 hux) (by rw [eP]; exact hx)
        exact absurd h (hnone k (by rw [← z₁]; exact hk)).1
    -- the leaves of the receiver are not initialized after the call
    have empty : ∀ {l}, l ∈ region st'.S (r.q p) → st'.S.I l ≠ .init := fun {l} hl => by
      obtain ⟨k, hk, rfl⟩ := (hsites.region (parents_before hw') (hle hpl)).1 hl
      have := L.fit.init k (region_lt hk) (mem_footprint.1 hk).2.1
      rw [(entry_nil st'.S c).2.2.1 _ (Nat.lt_of_lt_of_le (hw.known.2 k (by rw [← z₁]; exact region_lt hk)) hu₀) |>.1] at this
      have this : st'.S.I (r.q k) = _ := this
      rw [this]; exact hcons k hk
    -- a place that owes its end after the call
    have owes' : ∀ {k}, k < C.q.P.length → Run.owes ⟨C.q', C.V', [], none, [], false, []⟩ k → Owing Θf st' (r.q k) := fun {k} hk h => by
      obtain ⟨g₁, g₂, g₃, g₄⟩ := h
      have hpush := PreservationAux.enter_push (ps := []) (ls := []) L.calm.kernel.1.1.1 hc'
      have hu := (entry_usable L.calm.kernel hc').1 (L.fit.usable (by rw [show ((entry st'.S c []).view c).top = st'.S.nF from entered_top hc']; exact (hpush.mem _).2 (.inl rfl)) g₂)
      have hlf := leaf_of g₃
      have hlS : isLeaf st'.S.P (r.q k) := by have := (L.fit.leaf g₁).2 hlf; rw [eP] at this; exact this
      refine owing_iff.2 ⟨hu, r.q k, by show _ ∈ footprint st'.S.P (r.q k); rw [footprint_leaf hlS (hsites.len k g₁)]; exact .head _, ?_⟩
      have := hcont k g₁ hlf
      rw [show C.V'.getD k none = some 49 from g₄] at this
      rw [show st'.V (r.q k) = some (r.v 49) from this, ho.reads.lit (by decide)]
    have charged : ∀ {k}, k < C.q.P.length → C.charges F.sig k → Charged T'.sig t st'.S (r.q k) := fun {k} hk h => by
      obtain ⟨ch, hch, d, hd, hdl, s, hsr, j, hj, l, hl, hp'⟩ := h
      obtain ⟨g₁, g₂⟩ := hloc hdl (Option.mem_def.1 hl)
      exact ⟨ch, hf ▸ hch, _, hargd d hd, s, hf ▸ hsr, j, hj, _, g₁, .inl ((hsites.part (parents_before hw') g₂).2 ⟨k, rfl, hp'⟩)⟩
    -- a duty of the receiver, and its course
    have follow : ∀ x, Belongs st₀.S (r.q p) x → Bearer Θf st₀ x → ∃ d ∈ R.duties, Course x (h ++ [Rec.of c .exit o pt.st st']) (d.2.map r.q) := fun x hx hb => by
      obtain ⟨hux, l, hl, hv⟩ := owing_iff.1 hb.1
      obtain ⟨k, hk, rfl, hkp⟩ := parts₀ hx hux
      obtain ⟨t', ht', rfl⟩ := (hsites₀.region (parents_before hw₀) hk).1 hl
      have htl := region_lt ht'
      have hpt : partOf st₀.S.P (r.q t') (r.q k) := (hsites₀.part (parents_before hw₀) hk).2 ⟨t', rfl, (mem_footprint.1 ht').2.2⟩
      have hlf₀ : isLeaf st₀.S.P (r.q t') := (mem_footprint.1 hl).2.1
      have e : r.q t' = r.q k := Classical.byContradiction fun hne => hb.2 _ hpt hne (owing_iff.2 ⟨usable_of_partOf hw₀ _ _ _ (Nat.lt_succ_self _) hpt hux, _, by
        show _ ∈ footprint st₀.S.P (r.q t'); rw [footprint_leaf hlf₀ (hsites₀.len t' htl)]; exact .head _, hv⟩)
      have := hsites₀.inj t' htl k hk e
      subst this
      obtain ⟨d, hd, hdk⟩ := hall t' hk hkp ((ho.contents.due ho.reads hk (mem_footprint.1 ht').2.1).1 hv)
      have hcr := hs.course d hd
      rw [hdk] at hcr
      refine ⟨d, hd, ?_⟩
      cases hd₂ : d.2 with
      | none => rw [hd₂] at hcr; exact .after hcr
      | some q =>
        rw [hd₂] at hcr
        obtain ⟨g₁, g₂, -⟩ := hset d hd q hd₂
        have hcr : Course (r.q t') h (some ((C.sense r st₀).q q)) := hcr
        rw [hq g₁] at hcr
        exact .borne hcr ⟨owes' g₁ g₂, rfl⟩
    refine ⟨r.q p, hrec, ?_, (hpc.op hx).stationary⟩
    refine ⟨⟨fun x hx ho' => ?_, fun l hl => empty hl⟩, fun x hx hb => .inl ?_, fun hi => ⟨fun x q hx hb hcr => ?_, fun a y y' u hy ya yh hb hy' ya' => ?_⟩⟩
    · obtain ⟨hux, l, hl, hv⟩ := owing_iff.1 ho'
      obtain ⟨k, hk, rfl, hkp⟩ := parts' hx hux
      have hpp : partOf st'.S.P (r.q k) (r.q p) := (hsites.part (parents_before hw') (hle hpl)).2 ⟨k, rfl, hkp⟩
      obtain ⟨h₁, h₂, h₃⟩ := mem_footprint.1 hl
      have hlr : l ∈ region st'.S (r.q p) := mem_footprint.2 ⟨h₁, h₂, SyncInitAux.partOf_trans hw' h₃ hpp⟩
      exact empty hlr ((L.calm.stored.1.vInvO l).1 (by rw [hv]; nofun)).2.2.1
    · obtain ⟨d, hd, hcr⟩ := follow x hx hb
      refine ⟨_, hcr, fun q e => ?_⟩
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨g₁, g₂, ⟨R', hR', g₃, g₄⟩, -⟩ := hset d hd k hk
      have ho' := owes' g₁ g₂
      have hl₀ := hw.known.2 k g₁
      exact ⟨r.q k, ⟨hl₀, ho'.1⟩, .inl ⟨Nat.lt_of_lt_of_le hl₀ hu₀, .inl rfl⟩, ho', C, hC, R', hR', by rw [g₃], g₄, by rw [g₃]⟩
    · obtain ⟨d, hd, hcr'⟩ := follow x hx hb
      have := hcr'.unique hcr
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 this
      obtain ⟨g₁, -, -, g₄⟩ := hset d hd k hk
      exact charged g₁ (g₄ hi)
    · have hhl := hw₀.holders a y hy ya
      rw [yh] at hhl
      obtain ⟨k, hk, rfl, hkp⟩ := parts₀ hb hhl
      have hn : a ∉ t.ceded T'.sig := fun hm => by
        have := hck.params a hm
        rw [show (st₀.S.view c).A[a]? = some y from hy] at this
        have := this.2.1; rw [yh] at this; cases this
      have hey : (entry st₀.S c (t.ceded T'.sig)).A[a]? = some y := (entered_get (lt_of_getElem? hy)).trans (by rw [hy, Option.map_some, ite_eq_right hn])
      rcases inside_or C.q r.a a with ⟨j, hj, rfl⟩ | hout
      · obtain ⟨z, hz⟩ : ∃ z, C.q.A[j]? = some z := ⟨_, List.getElem?_eq_getElem hj.2⟩
        obtain ⟨v, e₁, e₂, e₃⟩ := ho.seen.row j z hj.1 hz
        cases hey.symm.trans e₁
        have za := e₂.symm.trans ya
        obtain ⟨-, -, k₃, k₄, -⟩ := e₃ za
        obtain ⟨z', hz'⟩ : ∃ z, C.q'.A[j]? = some z := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hj.2 z₃)⟩
        obtain ⟨v', e₁', e₂', e₃'⟩ := L.fit.row j z' (by rw [z₂]; exact hj.1) hz'
        rw [(entry_nil st'.S c).2.1] at e₁'
        have hsame := L.same j hj.2
        rw [hsame] at e₁'
        cases (show st'.S.A[r.a j]? = some y' from hy').symm.trans e₁'
        have za' := e₂'.symm.trans ya'
        obtain ⟨-, -, -, k₄', -⟩ := e₃' za'
        have hrow := hback hi j hj.2 hj.1 z hz z' hz' za za'
        have hzh : z.holder = .place k := (image_place (st := ⟨entry st₀.S c (t.ceded T'.sig), fun _ => none, ⟨[], []⟩⟩) k₄ ho.seen hk (fun r e => ho.seen.holders j r z hj.1 hz e) k₃).1 yh
        rw [hzh] at hrow
        have hrow := hrow hkp
        cases hh' : z'.holder with
        | frame => rw [hh'] at hrow; exact hrow.elim
        | place u' =>
          rw [hh'] at hrow k₄'
          exact ⟨_, k₄', charged hrow.1 hrow.2⟩
      · exact absurd yh ((ho.seen.shut a y hey ya hout).2.2 k hk)

theorem delivery_on {r : Sense} {N M : Nat} (ha : ∀ b, r.a (C.q.A.length + b) = N + b) (hq : ∀ b, r.q (C.q.P.length + b) = M + b) :
    F.delivery N M (C.t.on r) = (F.delivery C.q.A.length C.q.P.length C.t).map fun v => ⟨r.a v.a, r.q v.p, r.a v.r, r.q v.d⟩ := by
  unfold Func.delivery
  cases F.sig.result with
  | none => rfl
  | some s =>
    show (C.t.dest.map _).map _ = (C.t.dest.map _).map _
    cases C.t.dest with
    | none => rfl
    | some d => simp only [Option.map_some, ha, hq]

/-- **A function whose cases pass the check conforms to its contract** (B4.3; DS-B4-1), for every use: whatever the identities and the contents that the roles stand for, in every state that satisfies the precondition. -/
theorem Terms.implements {T' : Terms} (hT : Tabled T terms ties) {m : Mach} (hf : F.sig = T'.sig) {sheets : Nat → Sheet} (hcases : ∀ (k : Nat) (C : Case), T'.cases[k]? = some C → C.Serves F terms ties (sheets k))
    {lam : Nat × Sense} (hadm : Admits (Θ := Θf) T'.sig c t st₀) (hpre : T'.pact.pre lam c t st₀) : ∃ D A Out O, Implements T (Ext.empty Θf) m F ⟨T'.pact, lam, c, t, st₀⟩ D A Out O := by
  obtain ⟨k₀, r⟩ := lam
  obtain ⟨C, hC, ho⟩ := hpre
  obtain ⟨⟨hop, hsimple⟩, hpath⟩ := hcases k₀ C hC
  have hlive : (st₀.S.view c).top ∈ st₀.S.frames := by
    have := hadm.check.callerLive
    cases hB : st₀.S.stk c with
    | nil => exact absurd hB this
    | cons f B => rw [SC.view_top hB]; exact SC.mem_frames.2 ⟨c, by rw [hB]; exact .head _⟩
  have ho' : Offered C r F.sig c t st₀ := hf ▸ ho
  have hW := owes_stage (S := sheets k₀) hT ho' hop hlive
  have hsense : C.t.on (C.sense r st₀) = t := by
    rw [ho.args]; exact hop.1.2.2.1.agree (fun i hi => onto_old hi) (fun k hk => onto_old hk) rfl
  have hcode : onPlan (LVal.on (C.sense r st₀)) (F.code C.q.A.length C.q.P.length C.t) = F.code st₀.S.A.length st₀.S.P.length t := by
    rw [code_on (r := C.sense r st₀) ho.reads (fun b => onto_new) (fun b => onto_new) hop.2.2.2.1.1 hop.2.2.2.1.2, hsense]
  cases hpt : C.path F terms ties (sheets k₀) with
  | none => rw [hpt] at hpath; exact hpath.elim
  | some R =>
    rw [hpt] at hpath
    have hcl : C.Closes F.sig (sheets k₀).ex R := hpath
    obtain ⟨⟨w, R₁⟩, hex, hend⟩ := Option.bind_eq_some_iff.1 hpt
    cases w with
    | some => cases hend
    | none =>
      have hTri := exec_sound (mc := m) (c := c) (b := true) (ds := []) hW _ hex
      rw [hcode] at hTri
      refine implements_of_path (W := C.owing T r t st₀) ⟨rfl, rfl, hT.rely⟩ hT.alone (fun d hd => ?_) (fun h hh C' hC' => ?_) ?_ hTri (fun o w st _ hs => ?_) fun h pt hat hpc => ?_
      · show t.dest.map (·.1) = some d.1
        rw [Option.mem_def.1 hd]; rfl
      · cases (show T'.cases[k₀]? = some C' from hC').symm.trans hC; exact hh
      · show Frag _ _ (F.code st₀.S.A.length st₀.S.P.length t)
        rw [← hcode]; exact simple_frag hT.pacts _ _ hsimple
      · have := opens_at rfl ho' hop hlive hs
        refine ⟨?_, this⟩
        obtain ⟨-, α, -, -, -, -, -, -, -, hserv, -⟩ := this
        exact (hserv _ rfl).prefixes
      · have hdel := delivery_on (F := F) (C := C) (r := C.sense r st₀) (N := st₀.S.A.length) (M := st₀.S.P.length) (fun b => onto_new) (fun b => onto_new)
        rw [hsense] at hdel
        show match F.delivery st₀.S.A.length st₀.S.P.length t with
          | none => _
          | some v => _
        rw [hdel]
        cases hv : F.delivery C.q.A.length C.q.P.length C.t with
        | none =>
          rw [hv] at hend; cases hend
          exact closes_leaves hf ho hadm.check hop hlive hC hcl hat hpc
        | some v =>
          rw [hv] at hend
          have hend : (C.stage F terms ties (sheets k₀)).last.act R₁ (handing v) none = some R := hend
          let W' : Owing Θf := { C.owing T r t st₀ with dest := none }
          have hW' : Owes W' (C.stage F terms ties (sheets k₀)).last (C.sense r st₀) (some ⟨C, r, st₀⟩) c := by
            exact ⟨rfl, nofun, hW.owed, hW.base, hW.known, hW.out, hW.pacts, hW.assoc, hW.sub⟩
          obtain ⟨hask, -⟩ := act_sound (mc := m) (c := c) hW' hend
          obtain ⟨d', e₁, e₂, -, e₃⟩ := hask h pt hat
          cases e₁
          refine ⟨e₂, fun o w st' ho' hs' => ?_⟩
          obtain ⟨-, g₁, g₂⟩ := e₃ o w st' ho' hs'
          exact ⟨g₁, closes_leaves hf ho hadm.check hop hlive hC hcl g₂ (hpc.op hs')⟩

end

end Ern.Corpus.ControlFlow.Roles
