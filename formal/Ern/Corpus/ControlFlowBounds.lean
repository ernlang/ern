import Ern.Corpus.ControlFlowTogether
import Ern.Corpus.ControlFlowPlay
import Ern.ControlFlow.Bounds

/-!
# Control flow corpus: the bounds of the dependencies of a call (test module)

* `attach`: a function that gives its receiver a dependency on its source, by an O5 without a store (B4.7.2). `attach_unverified`: it has no verification against a contract whose bound omits
  this dependency, since the caller could then end the source, which is illegal while the receiver keeps it;
* `loose_verified`, `loose_accepted`: the function without the O5 is verified, and the same caller is accepted;
* `either_loose`, `one_source`: a bound with two sources. A function that attaches nothing satisfies it; and the execution of `attach` has one O5, one anchor and no new authority, which this bound covers
  and the empty one does not;
* `spill_unverified`: a function that has an undeclared effect and never returns violates the relation on the prefixes, although no bound of a return is ever read.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Items

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet Facts

/-! ## A surviving dependency that the bound omits -/

/-- A receiver to modify, and an observed source. -/
def tie : Sig := { params := [⟨.modify, leaf1⟩, ⟨.observe, leaf1⟩] }

def attach : Func Θc Empty where
  name := 1
  sig := tie
  schema := { params := [10, 11] }
  body := op1 (.depend (.var 10) (.var 11))

/-- What the caller owes. -/
structure Tied (t : Entering) (st : Shared) (a q b x : Nat) : Prop where
  args : t = ⟨[(0, .desig a q), (1, .desig b x)], [], none⟩
  calm : Calm st
  idle : Idle st.S [a, b]
  cells : Cell st.S q ∧ Cell st.S x
  apart : q ≠ x

/-- The contract without its bound: no operation acts on an old leaf, no stop is permitted, and if the receiver has no dependency after the return, the state of the caller is as before. It says
nothing of a dependency that remains: this is the part of the bound. -/
def tying : Pact Θc Empty where
  sig := tie
  Param := Unit
  pre _ _ t st := ∃ a q b x, Tied t st a q b x
  during _ _ _ st h := Within st.S.P.length (fun _ => False) h
  halts _ _ _ _ _ _ := False
  post _ c t st _ _ st' := Extends st.S.P st'.S.P ∧ ∀ a q, (0, LVal.desig a q) ∈ t.args → st'.S.D q = [] → Settled Θc st c (t.ceded tie) (fun _ => False) st'

/-- The contract with an empty bound: it declares that no dependency remains. -/
def freeing : Pact Θc Empty := tying.bounded fun _ _ _ _ _ _ _ => False

def pacts₄ (f : Nat) : Option (Pact Θc Empty) := if f = 1 then some freeing else none

/-- The site: the receiver is the temporary 2, and the source is the local 1 through the authority named 40. -/
def ties : Site Θc Empty where
  fn := 1
  args := [{ param := 0, opd := .var 2, held := 42, taken := 43 }, { param := 1, opd := .var 40, held := 44, taken := 45 }]

/-- The caller derives an authority on its local, passes a reborrow of it as the source, and ends it after the call. -/
def tiedPlan : Plan Θc Empty := .seq (op1 (.derive (.var 1) .observe) (some 40)) (.seq (ties.plan tie) (op1 (.release (.var 40))))

def B₁ (pt : Point) : Prop := ∃ s, pt.env 40 = some (.desig s 1) ∧ 4 < s ∧ Desk [s] [] [] [] none none none (some 1) pt ∧ Loan pt.st s 1 2 .observe none
def B₂ (pt : Point) : Prop := ∃ s h, pt.env 40 = some (.desig s 1) ∧ pt.env 42 = some (.desig h 2) ∧ 4 < s ∧ s < h ∧ Desk [s] [h] [] [] none none none (some 1) pt ∧ Loan pt.st s 1 2 .observe none ∧
  Loan pt.st h 2 3 .observe none
/-- The source `s` with its reborrow `b`. -/
structure Twice (st : Shared) (s b : Nat) : Prop where
  item : Item st 1 ⟨s, 1, .observe, [b], none⟩
  record : st.S.A[s]? = some ⟨.observe, some 2, [1], .frame 1, true⟩
  loan : Loan st b 1 s .observe none
def B₃ (pt : Point) : Prop := ∃ s h b, pt.env 40 = some (.desig s 1) ∧ pt.env 42 = some (.desig h 2) ∧ pt.env 44 = some (.desig b 1) ∧ 4 < s ∧ s < h ∧ h < b ∧
  Desk [s] [h] [] [] none none none (some 1) pt ∧ Twice pt.st s b ∧ Loan pt.st h 2 3 .observe none
def B₄ (pt : Point) : Prop := ∃ s b, pt.env 40 = some (.desig s 1) ∧ pt.env 44 = some (.desig b 1) ∧ 4 < s ∧ s < b ∧ Desk [s] [] [] [] none none none (some 1) pt ∧ Twice pt.st s b
def B₅ (pt : Point) : Prop := ∃ s b t, pt.env 40 = some (.desig s 1) ∧ pt.env 44 = some (.desig b 1) ∧ pt.env 43 = some (.desig t 2) ∧ 4 < s ∧ s < b ∧ b < t ∧
  Desk [s] [t] [] [] none none none (some 1) pt ∧ Twice pt.st s b ∧ Loan pt.st t 2 3 .modify none
def B₆ (pt : Point) : Prop := Since Θc (b₁ 1) 0 [1] (· = 0) pt.st

section
variable {m : Mach} {st st' : Shared} {d : Demand Θc} {o : Obs} {w : Edge × Option LVal}

theorem Twice.keep {s b : Nat} (h : Twice st s b) (hs' : Calm st) (hk' : KInvCA st'.S) (hs : Succ 0 d st o w st') (hd : Local? d) (hn : ∀ a p m, d = .derive a p m → a ≠ s ∧ a ≠ b)
    (hr : ∀ a, d = .release a → a ≠ s ∧ a ≠ b) (ha : ¬ ActsOn st.S d 1) : Twice st' s b :=
  ⟨h.item.keep hs' hk' hs hd (fun _ _ e => (hn _ _ _ e).1 rfl) (fun e => (hr _ e).1 rfl) ha, record_keep hs' hs hd h.record fun e => (hr _ e).1 rfl,
    h.loan.keep hs' hk' hs hd (fun _ _ e => (hn _ _ _ e).2 rfl) (fun e => (hr _ e).2 rfl) ha⟩

theorem p1 : Derives (tops pacts₄) (Ext.empty Θc) m 0 D₀ (.run (op1 (.derive (.var 1) .observe) (some 40))) (one B₁) [] :=
  derives pickX fun pt hd => ⟨_, _, _, _, _, _, _, _, _, hd, hd.iX, fun w o st' hs hk hl hi _ => ⟨_, rfl, hd.long,
    hd.act hs trivial id (fun _ _ _ e => by cases e; exact .inr (by decide)) nofun (low (by decide) _) (.inr fun _ => hi) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩)
      (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inl ⟨not_derive (by decide), rfl, rfl⟩), hl⟩⟩

theorem p2 : Derives (tops pacts₄) (Ext.empty Θc) m 0 B₁ (.run (op1 (.derive (.var 2) .observe) (some 42))) (one B₂) [] :=
  derives pickT fun pt ⟨s, h40, hh, hd, hl⟩ => ⟨_, _, _, _, _, _, _, _, _, hd, hd.iT, fun w o st' hs hk hl' hi _ => ⟨s, _, h40, rfl, hh, lt_of_getElem? hl.record,
    hd.act hs trivial id (fun _ _ _ e => by cases e; exact .inr (by decide)) nofun (low (by decide) _) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inr fun _ => hi)
      (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inl ⟨not_derive (by decide), rfl, rfl⟩), hl.keep hd.since.calm hk hs trivial (not_derive (by omega)) nofun id, hl'⟩⟩

/-- The reservation of the source is a reborrow of the authority that the caller has derived. -/
theorem p3 : Derives (tops pacts₄) (Ext.empty Θc) m 0 B₂ (.run (op1 (.derive (.var 40) .observe) (some 44))) (one B₃) [] := by
  refine t_op fun pt ⟨s, h, h40, h42, hs4, hsh, hd, hl, hl'⟩ => ?_
  obtain ⟨htop, hf⟩ := hd.mem
  have hreq : (Head.derive (.var 40) .observe : Head Θc Empty).request pt.env = some (.core (.derive s 1 .observe)) := by simp [Head.request, Opd.eval, h40, LVal.desig?]
  refine ⟨_, hreq, hl.item.derive rfl hd.since.calm htop hf (.inl rfl), fun o w st' _ hs => ?_⟩
  have hk' := succ_kernel (wΘ_dd _) hd.since.calm.kernel hs
  obtain ⟨rfl, g₁, g₂, g₃⟩ := hl.item.derived hd.since.calm hk' htop hs
  exact ⟨rfl, s, h, _, h40, h42, rfl, hs4, hsh, lt_of_getElem? hl'.record,
    hd.act hs trivial id (fun _ _ _ e => by cases e; exact .inr (by omega)) nofun (low (by decide) _) (.inl ⟨not_derive (by omega), id, rfl, rfl⟩) (.inl ⟨not_derive (by omega), id, rfl, rfl⟩)
      (.inl ⟨not_derive (by omega), id, rfl, rfl⟩) (.inl ⟨not_derive (by omega), rfl, rfl⟩),
    ⟨g₁, record_keep hd.since.calm hs trivial hl.record nofun, ⟨g₂, g₃⟩⟩, hl'.keep hd.since.calm hk' hs trivial (not_derive (by omega)) nofun id⟩

theorem p4 : Derives (tops pacts₄) (Ext.empty Θc) m 0 B₃ (.run (op1 (.release (.var 42)))) (one B₄) [] :=
  gives_back fun pt ⟨s, h, b, h40, h42, h44, hs4, hsh, hhb, hd, htw, hl⟩ => ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, h42, hl, fun o w st' hs => by
    have hk := succ_kernel (wΘ_dd _) hd.since.calm.kernel hs
    refine ⟨s, b, h40, h44, hs4, by omega, hd.act hs trivial id nofun (fun a e => by cases e; omega) (fun _ _ => rfl) (.inl ⟨nofun, id, rfl, rfl⟩) (.inr fun hk => ?_) (.inl ⟨nofun, id, rfl, rfl⟩)
      (.inl ⟨nofun, rfl, rfl⟩), htw.keep hd.since.calm hk hs trivial nofun (fun a e => by cases e; omega) id⟩
    have := (hd.iT.back hd.since.calm hk (by show h ≠ 3; omega) hs).2
    simpa using this⟩

theorem p5 : Derives (tops pacts₄) (Ext.empty Θc) m 0 B₄ (.run (op1 (.derive (.var 2) .modify) (some 43))) (one B₅) [] :=
  derives pickT fun pt ⟨s, b, h40, h44, hs4, hsb, hd, htw⟩ => ⟨_, _, _, _, _, _, _, _, _, hd, hd.iT, fun w o st' hs hk hl' hi _ => ⟨s, b, _, h40, h44, rfl, hs4, hsb, lt_of_getElem? htw.loan.record,
    hd.act hs trivial id (fun _ _ _ e => by cases e; exact .inr (by decide)) nofun (low (by decide) _) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inr fun _ => hi)
      (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inl ⟨not_derive (by decide), rfl, rfl⟩), htw.keep hd.since.calm hk hs trivial (fun _ _ _ e => by cases e; omega) nofun id, hl'⟩⟩

/-- With an empty bound, the receiver has no dependency after the return: the state of the caller is as before the call. -/
theorem freed {t : Entering} {st₁ st₂ : Shared} {h : Past Θc Empty} {i : Reply} {a q b x : Nat} (ht : Tied t st₁ a q b x) (hp : freeing.post () 0 t st₁ i h st₂) :
    Settled Θc st₁ 0 [a, b] (fun _ => False) st₂ := by
  obtain ⟨hp, hc⟩ := hp
  obtain rfl := ht.args
  refine hp.2 a q (.head _) (List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_)
  rcases hc (.place q) ⟨⟨a, q, .modify, some leaf1⟩, .head _, rfl, rfl⟩ (.anchor y) ⟨q, .inl ⟨Nat.lt_of_lt_of_le ht.cells.1.lt hp.1.len, .inl rfl⟩, hy⟩ with ⟨r, -, hr⟩ | h
  · rw [ht.calm.quiet.deps r] at hr; cases hr
  · exact h

theorem p6 : Derives (tops pacts₄) (Ext.empty Θc) m 0 B₅ (.run (.call (ties.call tie))) (one (fun pt => ∃ s, pt.env 40 = some (.desig s 1) ∧ 4 < s ∧
    Desk [s] [] [] [] none none none (some 1) pt ∧ Loan pt.st s 1 2 .observe none)) [] := by
  refine t_call (K := freeing) rfl fun pt ⟨s, b, t, h40, h44, h43, hs4, hsb, hbt, hd, htw, hl⟩ => ?_
  obtain ⟨htop, hf⟩ := hd.mem
  have hs := hd.since.calm
  have hstk : pt.st.S.stk 0 ≠ [] := by rw [hd.since.stack]; nofun
  have hT : Tied ⟨[(0, .desig t 2), (1, .desig b 1)], [], none⟩ pt.st t 2 b 1 := ⟨rfl, hs, fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hl.idle
    · rw [List.mem_singleton.1 hp]; exact htw.loan.idle, ⟨hl.item.cell, htw.loan.item.cell⟩, by decide⟩
  refine ⟨⟨[(0, .desig t 2), (1, .desig b 1)], [], none⟩, (),
    by show Call.bound pt.env (ties.call tie) = _; simp [Call.bound, Site.call, ties, Site.yielded, Site.modeOf, tie, capture, desigsOf, Opd.eval, h43, h44],
    ⟨⟨.refl _, fun v hv => ?_, rfl, rfl⟩, fun k hk => ?_, nofun, ?_, fun s hp => encap_of_no_entry hs.lib hp⟩, ⟨t, 2, b, 1, hT⟩, fun _ h => h, fun i h' st' _ hp => ?_⟩
  · simp at hv; rcases hv with rfl | rfl <;> exact rfl
  · have hk : k ∈ [(⟨t, 2, .modify, some leaf1⟩ : ReborrowBinding), ⟨b, 1, .observe, some leaf1⟩] := hk
    simp at hk
    rcases hk with rfl | rfl
    · exact hl.holds htop
    · exact htw.loan.holds htop
  · refine enter_check (ps := [t, b]) hs hstk htop fun a ha => ?_
    simp at ha
    rcases ha with rfl | rfl
    · exact hl.origin (by simp; omega)
    · exact ⟨_, s, htw.loan.record, rfl, rfl, rfl, nofun⟩
  · have g := freed hT hp
    have hb := hd.back (vX := none) (vT := none) (vD := none) (vY := some 1) g (fun a ha => by simp at ha; omega) (.inl ⟨id, rfl⟩) (.inl ⟨id, rfl⟩) (.inl ⟨id, rfl⟩) (.inl ⟨id, rfl⟩)
    refine ⟨s, h40, hs4, ?_, ?_⟩
    · simpa [show s ≠ t by omega, show s ≠ b by omega] using hb
    · have := htw.item.settled (u := none) hs.kernel g (by simp; omega) (.inl ⟨id, rfl⟩)
      exact ⟨by simpa using this, (g.old s (lt_of_getElem? htw.record) (by simp; omega)).trans htw.record⟩

theorem p7 : Derives (tops pacts₄) (Ext.empty Θc) m 0 (fun pt => ∃ s, pt.env 40 = some (.desig s 1) ∧ 4 < s ∧ Desk [s] [] [] [] none none none (some 1) pt ∧ Loan pt.st s 1 2 .observe none)
    (.run (op1 (.release (.var 40)))) (one B₆) [] :=
  gives_back fun pt ⟨s, h40, hs4, hd, hl⟩ => ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, h40, hl, fun o w st' hs => since_step (wΘ_dd _) (b₁_calm (v := 1) (by decide)).quiet hd.since hs trivial
    (fun _ _ ha => ha.elim) nofun fun a e => by cases e; show 2 ≤ s; omega⟩

theorem tied_derived : Derives (tops pacts₄) (Ext.empty Θc) m 0 D₀ (.run tiedPlan) (one B₆) [] :=
  d_seq p1 (d_seq (d_seq d_skip (d_seq p2 (d_seq d_skip (d_seq p3 (d_seq d_skip (d_seq p4 (d_seq p5 p6))))))) p7)

end

/-- The caller with the function `F`. -/
def tiedTo (F : Func Θc Empty) : Program Θc Empty := based 1 2 deskEnv tiedPlan [F]

/-- **The caller is accepted with every function that is verified against the contract**, since it reads this contract only (B4.3). -/
theorem tied_accepted {m : Mach} {F : Func Θc Empty} (hn : F.name = 1) (hV : Verified ⟨pacts₄, fun _ s s' => s' = s⟩ (Ext.empty Θc) m freeing F) : SafeAccepted (tops pacts₄) (Ext.empty Θc) m (tiedTo F) := by
  have r₁ : (tiedTo F).resolve 1 = some F := by
    unfold Program.resolve
    rw [show ((tiedTo F).funs.filter fun g => decide (g.name = 1)) = [F] by simp [tiedTo, based, hn]]
    exact ite_eq_left hV.formed
  have s₁ : (tiedTo F).sigs 1 = some tie := by show Option.map _ ((tiedTo F).resolve 1) = _; rw [r₁]; exact congrArg some hV.sig
  obtain ⟨g₁, g₂, g₃, g₄⟩ := based_items (v := 1) (n := 2) (T := (· = 0)) (by decide) (by decide) rfl rfl (by decide)
  refine based_accepted (A := D₀) (C := B₆) (by decide) ⟨?_, fun G hG => ?_⟩ (fun f K hK => ?_) g₁
    ⟨fun _ _ => rfl, g₂, (g₃ 0 (by decide)).1, (g₃ 1 (by decide)).1, (g₃ 2 (by decide)).1, g₄⟩ tied_derived fun pt hp => ⟨_, hp⟩
  · exact .seq (.op .skip .skip) (.seq (.site (s := ties) (g := tie) s₁ (by decide) (by decide) fun w hw => by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact .skip
      · rw [List.mem_singleton.1 hw]; exact .skip) (.op .skip .skip))
  · rw [List.mem_singleton.1 hG]
    refine hV.sited.mono fun f g hg => ?_
    by_cases hf : f = 1
    · subst f; cases hg; exact s₁
    · rw [show Table.sigs ⟨pacts₄, _⟩ f = none by simp [Table.sigs, pacts₄, hf]] at hg; cases hg
  · unfold pacts₄ at hK
    split at hK
    · cases hK; subst f; exact ⟨F, r₁, hV⟩
    · cases hK

/-! ## The omission in the bound -/

/-- The next request of context 0 ends the authority `a`. -/
def Asks (P : Program Θc Empty) (a : Nat) (σ : Config (Ctl Θc Empty)) : Prop := OptP (σ.Q 0) (fun q => match request P q with
  | some (.core (.release b)) => b = a
  | _ => False) False

instance (P : Program Θc Empty) (a : Nat) (σ : Config (Ctl Θc Empty)) : Decidable (Asks P a σ) := by
  unfold Asks
  cases σ.Q 0 with
  | none => exact isFalse id
  | some q => exact (by unfold OptP; dsimp only; split <;> infer_instance)

/-- **A dependency survives the call** (B4.7.2, "While the dependency remains, ending the source fails"; S1 §62, §64, §73): each request until there is legal, the O5 and the O7 included; after the return the
receiver depends on the authority of the caller, on which the O7 has reanchored it; the O3 that the caller asks is then refused. The O5 acts on no leaf: no relation on the prefixes tells it. -/
theorem attach_breaks (m : Mach) : ∃ h σ, Run (Step (tiedTo attach) (Ext.empty Θc) m) (.running (tiedTo attach).init) h (.running σ) ∧ Asks (tiedTo attach) 5 σ ∧
    Actual Θc σ.st (.place 2) (.anchor 5) ∧ ¬ ReleasePre (σ.st.S.view 0) 5 ∧ ∀ (S : SC) a q x l, ¬ ActsOn S (.depend a q x : Demand Θc) l := by
  have key : (playing (tiedTo attach) m 0 39 (tiedTo attach).init).map (fun σ => decide (Asks (tiedTo attach) 5 σ ∧ (2 < σ.st.S.P.length ∧ 5 ∈ σ.st.S.D 2) ∧ ¬ ReleasePre (σ.st.S.view 0) 5)) = some true := by
    cases m <;> decide +kernel
  obtain ⟨σ, hσ, h⟩ := Option.map_eq_some_iff.1 key
  obtain ⟨h', hr⟩ := playing_run hσ
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := of_decide_eq_true h
  exact ⟨h', σ, hr, h₁, ⟨2, .inl ⟨h₂, .inl rfl⟩, h₃⟩, h₄, fun _ _ _ _ _ h => h⟩

/-- **An actual surviving dependency that the bound omits invalidates the contract** (B4.7.2, "Each outcome's bound must cover actual dependencies"; S1 §79): with a verification of `attach` against the empty
bound, its caller would be accepted, and an accepted program asks for nothing illegal. -/
theorem attach_unverified (m : Mach) : ¬ Verified ⟨pacts₄, fun _ s s' => s' = s⟩ (Ext.empty Θc) m freeing attach := by
  intro hV
  obtain ⟨h, σ, hr, ha, -, hn, -⟩ := attach_breaks m
  unfold Asks at ha
  cases hq : σ.Q 0 with
  | none => rw [hq] at ha; exact ha
  | some q =>
    rw [hq] at ha
    cases hreq : request (tiedTo attach) q with
    | none => simp only [OptP, hreq] at ha
    | some r =>
      cases r with
      | ext x => exact x.elim
      | core d =>
        have hd : d = .release 5 := by cases d <;> simp only [OptP, hreq] at ha <;> first | exact ha.elim | exact congrArg _ ha
        subst hd
        exact hn ((accepted_run (tied_accepted rfl hV) hr).2 q _ hq hreq).1.1

/-! ## The function without the O5 -/

/-- The same signature, without the O5. -/
def loose : Func Θc Empty := { attach with body := .skip }

/-- A call with this public effect gives its caller no dependency (B4.7.2): the empty bound covers it. -/
theorem covers_settled {B : Allowance} {g : Sig} {t : Entering} {st st' : Shared} {c : Nat} {ps : List Nat} {T : Nat → Prop} (h : Settled Θc st c ps T st')
    (hl : ∀ d, st'.S.Live d → st.S.Live d) : Covers Θc B g t st st' := by
  have hq := h.calm.quiet
  have held : ∀ {a : Nat} {y : Authority} {r : Nat}, st'.S.A[a]? = some y → y.holder = .place r → False := fun ha hr => by obtain ⟨g, hg⟩ := hq.held _ _ ha; rw [hg] at hr; cases hr
  have owned : ∀ {q r : Nat}, OwnedIn st'.S.P q r → False := fun ho => by
    induction ho with
    | _ => rename_i hpl hown _ <;> first | (obtain ⟨g, hg⟩ := hq.owned _ _ hpl; rw [hg] at hown; cases hown) | assumption
  intro s hs x hx
  cases s with
  | context d => exact absurd (hl d hs.1) hs.2
  | place q =>
    refine False.elim ?_
    cases x with
    | holds a => obtain ⟨y, r, h₁, -, h₂, -⟩ := hx; exact held h₁ h₂
    | origin x => obtain ⟨a, y, r, h₁, -, h₂, -⟩ := hx; exact held h₁ h₂
    | direct l => obtain ⟨a, y, r, h₁, -, h₂, -⟩ := hx; exact held h₁ h₂
    | indirect l => obtain ⟨a, y, r, h₁, -, h₂, -⟩ := hx; exact held h₁ h₂
    | owns r => exact owned hx.1
    | anchor x => obtain ⟨r, -, hr⟩ := hx; rw [hq.deps r] at hr; cases hr
    | duty r => obtain ⟨-, -, c, k, hn⟩ := hx; exact hn (by cases k <;> trivial)
    | pin o => obtain ⟨ob, ho, -⟩ := hx; rw [hq.pins] at ho; cases ho
    | parent f => exact hx

abbrev use₄ (c a q b x : Nat) (st₀ : Shared) : Engaged Θc Empty := ⟨freeing, (), c, ⟨[(0, .desig a q), (1, .desig b x)], [], none⟩, st₀⟩

section
variable {st₀ : Shared} {c a q b x : Nat} {m : Mach}

/-- An activation that has had no effect outside its frame, and has created no context. -/
def N₁ (st₀ : Shared) (c a b : Nat) (pt : Point) : Prop := Since Θc st₀ c [a, b] (fun _ => False) pt.st ∧ ∀ d, pt.st.S.Live d → st₀.S.Live d
def N₀ (st₀ : Shared) (c a b : Nat) (pt : Point) : Prop := N₁ st₀ c a b pt ∧ Item pt.st st₀.S.nF ⟨st₀.S.A.length + 0, st₀.S.P.length + 0, .modify, [], none⟩

theorem loose_codes (h₀ : Calm st₀) : Derives (uses pacts₄ (use₄ c a q b x st₀)) (Ext.empty Θc) m c (N₀ st₀ c a b)
    (.run (loose.code st₀.S.A.length st₀.S.P.length ⟨[(0, .desig a q), (1, .desig b x)], [], none⟩)) (one (N₁ st₀ c a b)) [] := by
  refine d_seq (d_seq (B := N₁ st₀ c a b) (u_op (T := fun _ => False) (Rs := []) (fun _ => .rfl) fun pt ⟨⟨hsi, hl⟩, hp⟩ => ?_) (d_seq d_skip (d_seq d_skip d_skip))) (d_block d_skip)
  have hf : st₀.S.nF ∈ pt.st.S.frames := hsi.frames.2 (.inl rfl)
  have hact : ∀ l < st₀.S.P.length, ActsOn pt.st.S (.write st₀.S.A.length st₀.S.P.length [0] : Demand Θc) l → False := fun l hl ha => by have := hp.cell.mem.1 ha; simp only at this; omega
  refine ⟨_, rfl, hp.write rfl rfl hsi.calm hsi.top hf (by decide), hact, nofun, fun o w st' _ hs => ?_⟩
  obtain ⟨rfl, -⟩ := hp.written hsi.calm hs
  exact ⟨rfl, since_step (wΘ_dd _) h₀.quiet hsi hs trivial hact nofun nofun, fun d hd => hl d ((succ_live hs d).1 hd)⟩

/-- **The function without the O5 is verified against the contract with the empty bound** (B4.7.2). -/
theorem loose_verified (m : Mach) : Verified ⟨pacts₄, fun _ s s' => s' = s⟩ (Ext.empty Θc) m freeing loose := by
  refine ⟨rfl, by decide, .skip, nofun, fun c lam t st had hpre hk => ?_⟩
  obtain ⟨a, q, b, x, hT⟩ := hpre
  obtain rfl := hT.args
  refine ⟨uses pacts₄ (use₄ c a q b x st), N₀ st c a b, one (N₁ st c a b), [], rfl, fun _ _ h => h, loose_codes hT.calm, settled_nil _, fun _ => rfl, fun o w st' _ hs => ?_, ?_,
    fun L h hm hd => hd h hm, fun L h hm hd => hd h hm, fun d hd k Rs pt hg => hg d hd, fun B hB h pt hp => ?_⟩
  · replace hs : Succ c (.enter [a, b] loose.frame : Demand Θc) st o w st' := hs
    obtain ⟨g₁, g₂, -⟩ := enters (T := fun _ => False) (F := loose) (by decide) (n := 1) rfl rfl (by decide) hT.calm hs
    exact ⟨⟨_, rfl, Within.snoc .nil fun _ _ ha => ha.elim⟩, ⟨g₁, fun d hd => (succ_live hs d).1 hd⟩, (g₂ 0 (by decide)).1⟩
  · rintro B L pt ⟨⟨h, rfl, hh⟩, -⟩ h' hm
    cases List.mem_singleton.1 hm; exact hh
  · cases hB
    obtain ⟨-, hsi, hl⟩ := hp
    obtain ⟨g₁, g₂⟩ := leaves hT.calm hsi hT.idle had.check.callerLive
    exact ⟨g₁, fun o w st' hs => ⟨.returned, rfl, ⟨⟨(g₂ o w st' hs).1.grown, fun a' q' _ _ => (g₂ o w st' hs).1⟩, covers_settled (g₂ o w st' hs).1 fun d hd => hl d ((succ_live hs d).1 hd)⟩, nofun⟩⟩

end

/-- The same caller with this function is accepted: what `attach_unverified` refuses is the dependency that the bound omits, and nothing else. -/
theorem loose_accepted (m : Mach) : SafeAccepted (tops pacts₄) (Ext.empty Θc) m (tiedTo loose) := tied_accepted rfl (loose_verified m)

/-! ## Alternative sources (B4.7.2) -/

/-- The bound that declares two alternative sources for the receiver `q`: the authority of the caller, and the one of the base. -/
def either : Allowance := fun s x => s = .place 2 ∧ (x = .anchor 5 ∨ x = .anchor 1)

/-- **A bound with alternatives asks for no dependency** (B4.7.2, "Alternative sources in a bound create neither simultaneous authorities nor fictitious O5 requests"): the function that attaches nothing is
verified against the bound with two sources, by the derivation of the empty bound. -/
theorem either_loose (m : Mach) : Verified ⟨pacts₄, fun _ s s' => s' = s⟩ (Ext.empty Θc) m (tying.bounded fun _ _ _ _ _ => either) loose :=
  verified_larger (B := fun _ _ _ _ _ _ _ => False) (fun _ _ _ _ _ _ _ h => h.elim) (loose_verified m)

/-- The transition is an O5. -/
def isDepend : Act Θc Empty → Bool
  | .op _ (.core (.depend _ _ _)) _ _ _ => true
  | _ => false

/-- What `Covers` reads for `either`, on two states without stored authority, owned storage nor pin, and with the same live contexts. -/
def CoveredCheck (S S' : SC) : Prop := (∀ a ∈ List.range S'.A.length, OptP (S'.A[a]?) (fun y => ∃ f ∈ List.range S'.nF, y.holder = .frame f) True) ∧
  (∀ q ∈ List.range S'.P.length, OptP (S'.P[q]?) (fun pl => ∃ f ∈ List.range S'.nF, pl.owner = .frame f) True) ∧ S'.pins = [] ∧ (∀ c ∈ List.range S'.C.length, S'.Live c → S.Live c) ∧
  ∀ q ∈ List.range S'.P.length, partOf S'.P q 2 → S'.D q = [5]

instance (S S' : SC) : Decidable (CoveredCheck S S') := by unfold CoveredCheck; infer_instance

theorem covers_of_check {st st' : Shared} {b : Nat} (h : CoveredCheck st.S st'.S) : Covers Θc either tie ⟨[(0, .desig b 2), (1, .desig 7 1)], [], none⟩ st st' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have held : ∀ {a : Nat} {y : Authority} {r : Nat}, st'.S.A[a]? = some y → y.holder = .place r → False := fun ha hr => by
    have := h₁ _ (List.mem_range.2 (lt_of_getElem? ha)); rw [ha] at this
    obtain ⟨f, -, hf⟩ := this; rw [hf] at hr; cases hr
  have owned : ∀ {q r : Nat}, OwnedIn st'.S.P q r → False := fun ho => by
    induction ho with
    | _ =>
      rename_i hpl hown _
      first
        | (have := h₂ _ (List.mem_range.2 (lt_of_getElem? hpl)); rw [hpl] at this
           obtain ⟨f, -, hf⟩ := this; rw [hf] at hown; cases hown)
        | assumption
  intro s hs x hx
  cases s with
  | context d =>
    refine absurd (h₄ d (List.mem_range.2 ?_) hs.1) hs.2
    have := hs.1; unfold SC.Live at this
    cases hc : st'.S.C[d]? with
    | none => rw [hc] at this; exact this.elim
    | some z => exact lt_of_getElem? hc
  | place q =>
    obtain ⟨k, hk, hm, rfl⟩ := hs
    have hk : k ∈ [(⟨b, 2, .modify, some leaf1⟩ : ReborrowBinding), ⟨7, 1, .observe, some leaf1⟩] := hk
    simp at hk
    rcases hk with rfl | rfl
    · cases x with
      | holds a => obtain ⟨y, r, k₁, -, k₂, -⟩ := hx; exact (held k₁ k₂).elim
      | origin x => obtain ⟨a, y, r, k₁, -, k₂, -⟩ := hx; exact (held k₁ k₂).elim
      | direct l => obtain ⟨a, y, r, k₁, -, k₂, -⟩ := hx; exact (held k₁ k₂).elim
      | indirect l => obtain ⟨a, y, r, k₁, -, k₂, -⟩ := hx; exact (held k₁ k₂).elim
      | owns r => exact (owned hx.1).elim
      | anchor x =>
        obtain ⟨r, hb, hr⟩ := hx
        rcases hb with hb | hb
        · rw [h₅ r (List.mem_range.2 hb.1) hb] at hr
          exact .inr ⟨rfl, .inl (congrArg _ (List.mem_singleton.1 hr))⟩
        · exact (owned hb).elim
      | duty r => obtain ⟨-, -, c, k, hn⟩ := hx; exact (hn (by cases k <;> trivial)).elim
      | pin o => obtain ⟨ob, ho, -⟩ := hx; rw [h₃] at ho; cases ho
      | parent f => exact hx.elim
    · cases hm

/-- **One actual dependence for two declared sources** (B4.7.2; B4-T15), on the execution of the call of `attach`, from the state before its O6 to the state after its O7: the execution issues one O5; the
receiver depends on 5 and not on 1; the bound with two sources covers the actual dependences, and the empty one does not; the active authorities are those of before, without the two yielded ones. This is a
fact on this execution: `attach` is not verified here against the bound. -/
theorem one_source (m : Mach) : ∃ h h' σ σ', Run (Step (tiedTo attach) (Ext.empty Θc) m) (.running (tiedTo attach).init) h (.running σ) ∧
    Run (Step (tiedTo attach) (Ext.empty Θc) m) (.running σ) h' (.running σ') ∧ (h'.map Prod.snd).countP isDepend = 1 ∧ σ.st.S.stk 0 = [1, 0] ∧ σ'.st.S.stk 0 = [1, 0] ∧
    σ.st.S.D 2 = [] ∧ σ'.st.S.D 2 = [5] ∧ Covers Θc either tie ⟨[(0, .desig 8 2), (1, .desig 7 1)], [], none⟩ σ.st σ'.st ∧
    ¬ Covers Θc (fun _ _ => False) tie ⟨[(0, .desig 8 2), (1, .desig 7 1)], [], none⟩ σ.st σ'.st ∧
    (List.range σ'.st.S.A.length).filter (fun a => decide (σ'.st.S.flat.Active a)) =
      ((List.range σ.st.S.A.length).filter fun a => decide (σ.st.S.flat.Active a)).filter (· ∉ [8, 7]) := by
  have key : (playing (tiedTo attach) m 0 24 (tiedTo attach).init).map (fun σ => (playing (tiedTo attach) m 0 14 σ).map fun σ' => decide ((played (tiedTo attach) 0 14 σ).countP isDepend = 1 ∧
      σ.st.S.stk 0 = [1, 0] ∧ σ'.st.S.stk 0 = [1, 0] ∧ (∀ q ∈ List.range σ.st.S.P.length, σ.st.S.D q = []) ∧ (2 < σ.st.S.P.length ∧ 2 < σ'.st.S.P.length) ∧
      σ'.st.S.D 2 = [5] ∧ CoveredCheck σ.st.S σ'.st.S ∧
      (List.range σ'.st.S.A.length).filter (fun a => decide (σ'.st.S.flat.Active a)) =
        ((List.range σ.st.S.A.length).filter fun a => decide (σ.st.S.flat.Active a)).filter (· ∉ [8, 7]))) = some (some true) := by
    cases m <;> decide +kernel
  obtain ⟨σ, hσ, h⟩ := Option.map_eq_some_iff.1 key
  obtain ⟨σ', hσ', h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₁, hr₁⟩ := playing_run hσ
  obtain ⟨h₂, hr₂, e₂⟩ := playing_acts hσ'
  obtain ⟨k₀, k₁, k₂, k₃, ⟨k₄, k₄'⟩, k₅, k₆, k₈⟩ := of_decide_eq_true h
  refine ⟨h₁, h₂, σ, σ', hr₁, hr₂, by rw [e₂]; exact k₀, k₁, k₂, k₃ 2 (List.mem_range.2 k₄), k₅, covers_of_check k₆, fun hc => ?_, k₈⟩
  rcases hc (.place 2) ⟨⟨8, 2, .modify, some leaf1⟩, .head _, rfl, rfl⟩ (.anchor 5) ⟨2, .inl ⟨k₄', .inl rfl⟩, by rw [k₅]; exact .head _⟩ with ⟨r, hb, hr⟩ | h
  · have hlt : r < σ.st.S.P.length := by
      rcases hb with hb | hb
      · exact hb.1
      · cases hb with
        | direct hpl _ _ => exact lt_of_getElem? hpl
        | step hpl _ _ => exact lt_of_getElem? hpl
    rw [k₃ r (List.mem_range.2 hlt)] at hr; cases hr
  · exact h

/-! ## An effect on a prefix, without return -/

/-- The same signature: it writes the receiver, which the contract does not declare, then loops. -/
def spill : Func Θc Empty := { attach with body := .seq (op1 (.write (.var 10) (num 5))) (.loop .skip) }

/-- The next request of context 0 is the O10 of 5 on the leaf 2, in the frame 2. -/
def Spills (P : Program Θc Empty) (σ : Config (Ctl Θc Empty)) : Prop := OptP (σ.Q 0) (fun q => tauStep q = none ∧ q.phase = .entry ∧ q.calls = [2] ∧ match request P q with
  | some (.core (.write a p v)) => a = 8 ∧ p = 2 ∧ v = [5]
  | _ => False) False

instance (P : Program Θc Empty) (σ : Config (Ctl Θc Empty)) : Decidable (Spills P σ) := by
  unfold Spills
  cases σ.Q 0 with
  | none => exact isFalse id
  | some q => exact (by unfold OptP; dsimp only; exact instDecidableAnd (dq := instDecidableAnd (dq := instDecidableAnd (dq := by split <;> infer_instance))))

theorem records_last : ∀ (h : List (Config (Ctl Θc Empty) × Act Θc Empty)) (σ : Config (Ctl Θc Empty)) (a : Act Θc Empty) (e : Shared), records (h ++ [(σ, a)]) e = records h σ.st ++ [⟨a, σ.st, e⟩]
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | _ :: y :: h, σ, a, e => congrArg (_ :: ·) (records_last (y :: h) σ a e)

theorem records_pre : ∀ (h : List (Config (Ctl Θc Empty) × Act Θc Empty)) (e : Shared), ∀ r ∈ records h e, ∃ x ∈ h, r.pre = x.1.st
  | [], _, _, hr => nomatch hr
  | x :: h, e, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨x, .head _, rfl⟩
    · obtain ⟨y, hy, e⟩ := records_pre h e r hr
      exact ⟨y, .tail _ hy, e⟩

/-- **An undeclared effect on a prefix violates the contract, and no return is needed to tell it** (B4.3, "Prefix effects"; B4.7.2): the relation on the prefixes is that of `attach`, whose defect is in
the bound of its return; here an operation acts on an old leaf, before any outcome to which a bound would apply. -/
theorem spill_unverified (m : Mach) : ¬ Verified ⟨pacts₄, fun _ s s' => s' = s⟩ (Ext.empty Θc) m freeing spill := by
  intro hV
  have key : (playing (tiedTo spill) m 0 36 (tiedTo spill).init).map (fun σ => decide (Spills (tiedTo spill) σ ∧ Ready (tiedTo spill) m 0 .none σ ∧ 2 ∈ region σ.st.S 2 ∧
      OptP ((advance (tiedTo spill) 0 .none σ).2.Q 0) (fun q => q.phase = .entry ∧ q.calls = [2]) False)) = some true := by cases m <;> decide +kernel
  have seen : ∀ k < 37, ((playing (tiedTo spill) m 0 k (tiedTo spill).init).map fun σ => decide (σ.st.S.nF = 2 → 2 < σ.st.S.P.length)) = some true := by cases m <;> decide +kernel
  obtain ⟨σ, hσ, h⟩ := Option.map_eq_some_iff.1 key
  obtain ⟨hsp, hrd, hcell, hq'⟩ := of_decide_eq_true h
  obtain ⟨h', hr, hk⟩ := playing_seen hσ
  have long : ∀ k < 37, ∀ σ', playing (tiedTo spill) m 0 k (tiedTo spill).init = some σ' → σ'.st.S.nF = 2 → 2 < σ'.st.S.P.length := fun k hk σ' e => by
    have := seen k hk; rw [e] at this; exact of_decide_eq_true (Option.some.inj this)
  unfold Spills at hsp
  cases hq : σ.Q 0 with
  | none => rw [hq] at hsp; exact hsp
  | some q =>
    rw [hq] at hsp
    obtain ⟨ht, hph, hcl, hreq⟩ := hsp
    cases hrq : request (tiedTo spill) q with
    | none => simp only [hrq] at hreq
    | some r =>
      cases r with
      | ext x => exact x.elim
      | core d =>
        have hd : d = .write 8 2 [5] := by cases d <;> simp only [hrq] at hreq <;> first | exact hreq.elim | (obtain ⟨rfl, rfl, rfl⟩ := hreq; rfl)
        subst hd
        have hst := advance_step hrd
        have hadv : (advance (tiedTo spill) 0 .none σ).1 = .op 0 (.core (.write 8 2 [5])) .none (labels σ.st.S 0 (.write 8 2 [5] : Demand Θc) .none) none := by simp only [advance, hq, ht, hrq]
        rw [hadv] at hst
        generalize (advance (tiedTo spill) 0 .none σ).2 = σ' at hst hq'
        cases hqq : σ'.Q 0 with
        | none => rw [hqq] at hq'; exact hq'
        | some q' =>
          rw [hqq] at hq'
          obtain ⟨hp', hc'⟩ := hq'
          obtain ⟨h₀, h₁, os, hsplit, hm, -⟩ := accepted_calls (tied_accepted rfl hV) (hr.append (.cons hst (.nil _))) hqq (by rw [hp']; trivial)
          have hfr := hm.frames
          rw [hc'] at hfr
          match os, hfr, hm with
          | (⟨pact, lam, ctx, args, st⟩, hist) :: os, hfr, hm =>
            have hnF : st.S.nF = 2 := (List.cons.inj hfr).1
            have hpact : pact = freeing := by
              have hn := hm.contracts
              match framesOf q'.kont, hn with
              | I :: _, hn =>
                have := hn.1.2.1
                unfold Dom.table at this
                replace this : pacts₄ I.fn = some pact := this
                unfold pacts₄ at this
                split at this
                · exact (Option.some.inj this).symm
                · cases this
            subst hpact
            obtain ⟨rs₁, r₀, rs₂, hrs, ⟨F, o, hr₀⟩, -, hh⟩ := hm.actual _ (.head _)
            have hdur := hm.during _ (.head _)
            rcases List.eq_nil_or_concat h₁ with rfl | ⟨h₂, x, rfl⟩
            · have : rs₁ ++ r₀ :: rs₂ = [] := hrs.symm
              simp at this
            · rw [List.concat_eq_append, ← List.append_assoc] at hsplit
              obtain ⟨e₁, e₂⟩ := List.append_inj' hsplit rfl
              cases e₂
              rw [List.concat_eq_append] at hrs
              have hmem₀ : r₀ ∈ records (h₂ ++ [(σ, .op 0 (.core (.write 8 2 [5])) .none (labels σ.st.S 0 (.write 8 2 [5] : Demand Θc) .none) none)]) σ'.st := by rw [hrs]; simp
              obtain ⟨y, hy, hpre⟩ := records_pre _ _ _ hmem₀
              have hlen : 2 < st.S.P.length := by
                have hst' : st = y.1.st := by rw [← hpre, hr₀]; rfl
                rw [hst']
                rw [hst'] at hnF
                rcases List.mem_append.1 hy with hy | hy
                · obtain ⟨k, hk', e⟩ := hk y (by rw [e₁]; exact List.mem_append_right _ hy)
                  exact long k (by omega) _ e hnF
                · rw [List.mem_singleton.1 hy] at hnF ⊢; exact long 36 (by decide) _ hσ hnF
              rw [records_last] at hrs
              have hlast : (⟨.op 0 (.core (.write 8 2 [5])) .none (labels σ.st.S 0 (.write 8 2 [5] : Demand Θc) .none) none, σ.st, σ'.st⟩ : Rec Θc Empty) ∈ r₀ :: rs₂ := by
                have := congrArg List.getLast? hrs
                rw [List.getLast?_append, List.getLast?_append] at this
                have hne : (r₀ :: rs₂).getLast? = some ((r₀ :: rs₂).getLast nofun) := List.getLast?_eq_some_getLast _
                rw [hne] at this
                have hl := List.getLast_mem (l := r₀ :: rs₂) nofun
                rw [← Option.some.inj this] at hl; exact hl
              have hin := List.mem_filter.2 ⟨hlast, (by simp [Rec.ownOp] : Rec.ownOp 0 _ = true)⟩
              rw [← hh] at hin
              exact hdur _ hin _ _ rfl 2 hlen hcell

end Ern.Corpus.ControlFlow.Items
