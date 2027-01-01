import Ern.ControlFlow.Rivals
import Ern.ControlFlow.Lifetime

/-!
# Two configurations that one transition makes evolve (B1.5; B1.1.3; B7.3; B7.11; S1 §49; S2 C4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5 and B1.1.3. Two configurations, of which the second one has not seen some steps: some contexts have there, renamed, the same control and the same frames.

* `succ_stacks`: what a request does of the frames of each context;
* `Likeness`: the relation of two configurations;
* `Likeness.again`: a request of a context that has the same control in both is done again in the second one, with the same observation, and the relation holds after it; `Likeness.local_again`: the same for a step without request;
* `Likeness.aside`, `Likeness.local_aside`: the relation after a step of the first one only, for the other contexts.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The frames (S1 §72, §73; S2 C2–C7) -/

/-- The frames of the requesting context after its request, whose new frame is `f`. -/
def Demand.restack (f : Nat) : Demand Θ → List Nat → List Nat
  | .enter _ _, l | .bootEnter _ _, l => f :: l
  | .exit, l | .bootExit, l => l.tail
  | .finish, _ => []
  | _, l => l

/-- **What a request does of the frames of each context** (S1 §72, §73; S2 C2–C7): its own ones change as its form says; the context that it creates has its initial frame; the others keep theirs. -/
theorem succ_stacks {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c d st o w st') :
    st'.S.stk c = d.restack st.S.nF (st.S.stk c) ∧ (d.Launches → st'.S.stk st.S.C.length = [st.S.nF]) ∧ ∀ e, e ≠ c → (d.Launches → e ≠ st.S.C.length) → st'.S.stk e = st.S.stk e := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hfr := hk.1.1.1
  have same : ∀ {S S' : SC}, S'.C = S.C → ∀ e, S'.stk e = S.stk e := fun h e => by unfold SC.stk; rw [h]
  have plain : st'.S.C = st.S.C → (∀ l, d.restack st.S.nF l = l) → ¬ d.Launches → st'.S.stk c = d.restack st.S.nF (st.S.stk c) ∧ (d.Launches → st'.S.stk st.S.C.length = [st.S.nF]) ∧ ∀ e, e ≠ c → (d.Launches → e ≠ st.S.C.length) → st'.S.stk e = st.S.stk e :=
    fun h h₁ h₂ => ⟨by rw [h₁]; exact same h c, fun h => absurd h h₂, fun e _ _ => same h e⟩
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, st.S.stk c ≠ [] → ∀ e, (enterEffC st.S c ps ls).stk e = if e = c then st.S.nF :: st.S.stk c else st.S.stk e := fun hc e => PreservationAux.enter_stk hc e
  cases d with
  | cas => exact plain (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl)) (fun _ => rfl) id
  | enter ps s =>
    refine ⟨by rw [hS]; exact (entered hpre.callerLive c).trans (ite_eq_left rfl), fun h => h.elim, fun e he _ => by rw [hS]; exact (entered hpre.callerLive e).trans (ite_eq_right he)⟩
  | bootEnter ps s =>
    refine ⟨by rw [hS]; exact (entered hpre.callerLive c).trans (ite_eq_left rfl), fun h => h.elim, fun e he _ => by rw [hS]; exact (entered hpre.callerLive e).trans (ite_eq_right he)⟩
  | exit | bootExit =>
    have hp := exitEffC_pop (s := st.S) (c := c) hfr.nodup hpre.hasCaller
    exact ⟨by rw [hS]; exact (hp.stk c).trans (ite_eq_left rfl), fun h => h.elim, fun e he _ => by rw [hS]; exact (hp.stk e).trans (ite_eq_right he)⟩
  | finish =>
    have hp := termEffC_pop (s := st.S) (c := c) hfr.nodup hpre.initialOnly fun e => by have := hpre.hasParent; rw [e] at this; exact this
    refine ⟨by rw [hS]; refine (hp.stk c).trans ((ite_eq_left rfl).trans ?_); exact List.eq_nil_of_length_eq_zero (by rw [List.length_tail, hpre.initialOnly]), fun h => h.elim, fun e he _ => by rw [hS]; exact (hp.stk e).trans (ite_eq_right he)⟩
  | launch ps s vs =>
    have hC : st'.S.C = st.S.C ++ [⟨[st.S.nF], .live, (st.S.stk c).head?⟩] := by rw [hS]; exact launchEff_C _ _ _ _ _
    have old : ∀ e, e < st.S.C.length → st'.S.stk e = st.S.stk e := fun e he => by unfold SC.stk; rw [hC, List.getElem?_append_left he]
    have hc : c < st.S.C.length := by
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hpre.creator
      exact ReparentAux.stk_lt hf
    refine ⟨old c hc, fun _ => ?_, fun e _ he => ?_⟩
    · unfold SC.stk; rw [hC, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    · by_cases hlt : e < st.S.C.length
      · exact old e hlt
      · have := he trivial
        unfold SC.stk
        rw [hC, List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega), List.getElem?_eq_none (by omega)]
  | mutex op =>
    cases op with
    | acquire m s => exact plain (by rw [hS]; simp only [effS]; split <;> rfl) (fun _ => rfl) id
    | _ => exact plain (by rw [hS]; rfl) (fun _ => rfl) id
  | release => exact plain (by rw [hS]; rfl) (fun _ => rfl) id
  | _ => exact plain (by rw [hS]; rfl) (fun _ => rfl) id

/-- What a request does of the number of the obligations of O15 (S1 §74). -/
theorem succ_pins {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') :
    ((∃ a p, d = .pin a p) → st'.S.pins.length = st.S.pins.length + 1) ∧ ((∀ a p, d ≠ .pin a p) → st'.S.pins.length = st.S.pins.length) := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  rw [hS]
  cases d with
  | pin a p => exact ⟨fun _ => by show (st.S.pins ++ [_]).length = _; simp, fun h => absurd rfl (h a p)⟩
  | unpin a p t => exact ⟨fun ⟨_, _, h⟩ => (nomatch h), fun _ => by show (st.S.pins.modify _ _).length = _; simp⟩
  | cas => exact ⟨fun ⟨_, _, h⟩ => (nomatch h), fun _ => by cases o <;> first | rfl | (rename_i b; cases b <;> rfl)⟩
  | release a => exact ⟨fun ⟨_, _, h⟩ => (nomatch h), fun _ => by show (releaseEff _ _).pins.length = _; unfold releaseEff; split <;> rfl⟩
  | install x a p => exact ⟨fun ⟨_, _, h⟩ => (nomatch h), fun _ => by show (storeEff _ _ _).pins.length = _; unfold storeEff; split <;> rfl⟩
  | launch ps s vs =>
    refine ⟨fun ⟨_, _, h⟩ => (nomatch h), fun _ => ?_⟩
    have sent : ∀ (vs : List (Nat × Nat)) (T : SC), (transfersEff c T vs).pins = T.pins := fun vs => by
      induction vs with
      | nil => exact fun _ => rfl
      | cons v vs ih => exact fun T => ih _
    show (launchEff st.S c ps _ _).pins.length = _
    cases boards st.S vs with
    | nil => rfl
    | cons v vs => exact congrArg List.length (sent (v :: vs) _)
  | mutex op =>
    refine ⟨fun ⟨_, _, h⟩ => (nomatch h), fun _ => ?_⟩
    cases op with
    | acquire m s => simp only [effS]; split <;> rfl
    | unlock m g => show (releaseEff _ _).pins.length = _; unfold releaseEff; split <;> rfl
    | _ => rfl
  | _ => exact ⟨fun ⟨_, _, h⟩ => (nomatch h), fun _ => rfl⟩

/-- What a request does of the authorities that the entries of the locks protect (S2 C13, C16–C18): none but a registration changes their list. -/
theorem succ_guards {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') (hd : ∀ m, d ≠ .mutex (.create m)) : st'.L.reg.map (·.guarded) = st.L.reg.map (·.guarded) := by
  have hL := hs.2.2.2.2.1
  have set : ∀ (i : Option Nat) (g : Option Nat), (SyncReg.grants st.L.reg i g).map (·.guarded) = st.L.reg.map (·.guarded) := fun i g => by
    cases i with
    | none => rfl
    | some i =>
      cases he : st.L.reg[i]? with
      | none => unfold SyncReg.grants; simp [he]
      | some e =>
        rw [SyncReg.grants_eq he, List.map_set]
        refine List.ext_getElem? fun j => ?_
        rw [List.getElem?_set]
        split
        · rename_i h; subst h
          split
          · rw [List.getElem?_map, he]; rfl
          · rename_i h; exact absurd (by simpa using lt_of_getElem? he) h
        · rfl
  cases d with
  | mutex op =>
    cases op with
    | create m => exact absurd rfl (hd m)
    | acquire | unlock | recover => rw [hL]; exact set _ _
  | _ => rw [hL]; rfl

/-! ## The relation -/

/-- **Two configurations of which the second one has not seen some steps** (B1.5; B1.1.3), under the renaming `φ` of the authorities `RA` and of the places `R`; `C`, `H` and `U` are the leaves of `Twin`, and `K` the contexts that have done the same in both.

* `into`, `single`, `held`, `spread`: the authorities `RA` have an image each, that exists; the stored ones are among them, and cover corresponding leaves;
* `control`, `stacks`: the controls and the frames of the contexts `K` are, renamed, the same;
* `first`: if the initial context is one of them, there are as many contexts, and as many obligations of O15, in both;
* `guards`: the entries of the locks protect the same authorities. -/
structure Likeness (φ : Relabel) (RA R C H U K : Nat → Prop) (σ σ' : Config (Ctl Θ Empty)) : Prop where
  twin : Twin φ R C H U σ.st σ'.st
  into : ∀ a, RA a → a < σ.st.S.A.length ∧ φ.auth a < σ'.st.S.A.length
  single : ∀ a b, RA a → RA b → φ.auth a = φ.auth b → a = b
  held : ∀ x l, HeldBy σ.st.S x l → RA x
  spread : Spread φ R σ.st.S σ'.st.S
  control : ∀ c, K c → σ'.Q c = (σ.Q c).map (·.over φ)
  stacks : ∀ c, K c → σ'.st.S.stk c = (σ.st.S.stk c).map φ.frame
  first : K 0 → σ'.st.S.C.length = σ.st.S.C.length ∧ σ'.st.S.pins.length = σ.st.S.pins.length
  guards : σ'.st.L.reg.map (·.guarded) = σ.st.L.reg.map (·.guarded)

/-- The renaming translates the blocks that the request creates (S1 §49; S2 C4). -/
structure Relabel.Blocks (φ : Relabel) (st st' : Shared) (d : Demand Θ) : Prop where
  auth : ∀ i < d.mints, φ.auth (st.S.A.length + i) = st'.S.A.length + i
  place : ∀ j < d.laid.length, φ.place (st.S.P.length + j) = st'.S.P.length + j
  frame : 0 < d.frames → φ.frame st.S.nF = st'.S.nF

section
variable {P : Program Θ Empty} {φ : Relabel} {RA R C H U K : Nat → Prop} {σ σ' : Config (Ctl Θ Empty)} {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {q : Ctl Θ Empty}

/-- The frame of a function is one of these blocks. -/
theorem Relabel.Blocks.shifts {g : Func Θ Empty} (hg : g.Formed) (hb : φ.Blocks st st' d) (hl : d.laid = g.frame) (hm : d.mints = (rootIdx (g.frame.at 0).toShape).length) : φ.Shifts st.S.A.length st'.S.A.length g.parts.length st.S.P.length st'.S.P.length g.frame.length :=
  ⟨fun i hi => hb.auth i (by rw [hm, Func.roots hg]; exact hi), fun j hj => hb.place j (by rw [hl]; exact hj)⟩

/-- The O6 of a call and the O14 of a unit are requests of their own forms only (B1.1.7; B2.2.1; B4.4.2). -/
theorem request_makes (hu : q.phase.User) (hq : request P q = some (.core d)) : (∀ ps u, d = .enter ps u → ∃ cl, q.cur = .run (.call cl)) ∧ ∀ pr ow u, d = .alloc pr ow u → ∃ A p, q.cur = .opening A p := by
  have head : ∀ {hd : Head Θ Empty} {env : Env}, hd.request env = some (.core d) → (∀ ps u, d ≠ .enter ps u) ∧ ∀ pr ow u, d ≠ .alloc pr ow u := fun {hd env} h => by
    constructor <;> intros <;> intro e <;> subst e
    all_goals
      cases hd with
      | fin e =>
        obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.1 h
        cases h
        cases e <;> obtain ⟨t, -, h⟩ := Option.map_eq_some_iff.1 hd <;> cases h
      | _ => simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  have ends : ∀ {e : EndOp} {env : Env}, e.request env = some d → (∀ ps u, d ≠ .enter ps u) ∧ ∀ pr ow u, d ≠ .alloc pr ow u := fun {e env} h => by
    cases e <;> (obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨nofun, nofun⟩)
  rcases request_user hu hq with ⟨hd, x, p, r', -, h⟩ | ⟨-, -, -, h⟩ | ⟨A, p, u, d', hc, hA, h', h⟩ | ⟨_, _, e, _, _, -, h', h⟩ | ⟨w, A, u, -, -, h⟩ | ⟨cl, t, hc, -, h⟩ | ⟨I, k, -, -, h⟩ | ⟨cl, x, t, -, -, h⟩ | ⟨-, -, -, h⟩
  · exact ⟨fun ps u e => absurd e ((head h).1 ps u), fun pr ow u e => absurd e ((head h).2 pr ow u)⟩
  · cases h; rcases epilogue_cases P with ⟨-, h⟩ | ⟨t, -, h⟩ <;> rw [h] <;> exact ⟨nofun, nofun⟩
  · cases h
    refine ⟨fun ps u' e => ?_, fun _ _ _ _ => ⟨A, p, hc⟩⟩
    obtain ⟨_, _, e', -⟩ := Activation.created_eq (A := A) (S := SC.ofS3 (S3.init [])) (o := .none) hA h'
    rw [e] at e'; cases e'
  · cases h; exact ⟨fun ps u e => absurd e ((ends h').1 ps u), fun pr ow u e => absurd e ((ends h').2 pr ow u)⟩
  · cases h; exact ⟨nofun, nofun⟩
  · cases h; exact ⟨fun _ _ _ => ⟨cl, hc⟩, nofun⟩
  · cases h; unfold Invocation.request; split <;> exact ⟨nofun, nofun⟩
  · cases h; exact ⟨nofun, nofun⟩
  · cases h; exact ⟨nofun, nofun⟩

/-- **The control after the same request** (B1.2; B1.5): it is, renamed, the same, whatever the request creates. -/
theorem resumed_over (hloc : P.Local) (hb : φ.Blocks st st' d) (hq : request P q = some (.core d)) (hph : ∀ n, q.phase ≠ .prep n) (hpre : KPre c d st) (hin : ∀ A p u, q.cur = .opening A p → A.decl.unit = some u → ∀ x ∈ u.parts, x.2 < u.shape.length)
    (hres : (∀ ps u, d ≠ .enter ps u) → (∀ pr ow u, d ≠ .alloc pr ow u) → result st'.S (d.over φ) o = ((result st.S d o).1, (result st.S d o).2.map φ.val)) :
    resumeDone P (q.over φ) (result st'.S (d.over φ) o).1 (result st'.S (d.over φ) o).2 = (resumeDone P q (result st.S d o).1 (result st.S d o).2).over φ := by
  by_cases hu : q.phase.User
  · by_cases hcall : ∃ cl, q.cur = .run (.call cl)
    · obtain ⟨cl, hcur⟩ := hcall
      obtain ⟨t, ht, rfl⟩ : ∃ t, P.entering q.env cl = some t ∧ d = .enter (t.2.ceded t.1.sig) t.1.frame := by
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at hcur; subst hcur
        cases ph <;> first
          | exact hu.elim
          | (obtain ⟨t, ht, h⟩ := Option.map_eq_some_iff.1 hq; cases h; exact ⟨t, ht, rfl⟩)
      obtain ⟨h₁, -, -⟩ := entering_some.1 ht
      obtain ⟨-, h₂, -⟩ := select_some.1 h₁
      obtain ⟨hm, -, hg, -⟩ := resolve_some h₂
      exact called_over hu hcur ht hg (hloc _ hm) (hb.shifts hg rfl rfl) (hb.frame Nat.one_pos) _
    · by_cases hop : ∃ A p, q.cur = .opening A p
      · obtain ⟨A, p, hcur⟩ := hop
        obtain ⟨u, hA, hd⟩ : ∃ u, A.decl.unit = some u ∧ u.request q.env = some d := by
          obtain ⟨ph, env, pay, cur, k, nx⟩ := q
          simp only at hcur; subst hcur
          cases ph <;> first
            | exact hu.elim
            | (obtain ⟨d', hd', h⟩ := Option.map_eq_some_iff.1 hq; cases h; obtain ⟨u, hu', hd'⟩ := Option.bind_eq_some_iff.1 hd'; exact ⟨u, hu', hd'⟩)
        obtain ⟨pr, ow, rfl, -⟩ := Activation.created_eq (S := st.S) (o := o) hA hd
        have h₁ : 0 < (rootIdx (u.shape.at 0).toShape).length := by rw [← roots_at u.shape st.S.P.length, hpre.oneRoot]; exact Nat.one_pos
        have h₂ : 0 < u.shape.length := List.length_pos_iff.2 fun e => hpre.nonempty (by rw [e]; rfl)
        exact opened_over hu hcur hA (hin A p u hcur hA) (hb.auth 0 h₁) (fun j hj => hb.place j hj) (hb.place 0 h₂) _
      · obtain ⟨g₁, g₂⟩ := request_makes hu hq
        rw [hres (fun ps u e => hcall (g₁ ps u e)) (fun pr ow u e => hop (g₂ pr ow u e))]
        exact resumeDone_over hph (fun cl e => hcall ⟨cl, e⟩) (fun A p e => hop ⟨A, p, e⟩) _ _
  · -- the delivery of the status of the entry is behind: only its O7 remains
    have hd : q.phase = .delivered ∧ d = .bootExit := by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      cases ph with
      | prep n => exact absurd rfl (hph n)
      | entry | body => exact absurd trivial hu
      | returned | completed => cases cur <;> cases hq
      | delivered => cases cur with
        | run p => cases p with
          | skip => cases k with
            | nil => cases hq; exact ⟨rfl, rfl⟩
            | cons => cases hq
          | _ => cases hq
        | _ => cases hq
    obtain ⟨h₁, rfl⟩ := hd
    rw [hres nofun nofun]
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at h₁; subst h₁; rfl

theorem succ_contentInv (hdd : DDSound Θ.ks.toK) {s : Shared} {w : Edge × Option LVal} (hi : ContentInv Θ st) (hs : Succ c d st o w s) : ContentInv Θ s :=
  let ⟨h₁, h₂⟩ := storedInv_preserved hi.kernel hi.heldAtLeaf hi.stored hs
  ⟨lrun_kInvCA hdd (succ_trace hs).restricted.run hi.kernel, h₂, h₁⟩

/-- The same observation is one that the typed machine admits for the renamed request (B1.4.6–8; B1.8). -/
theorem Likeness.admits (h : Likeness φ RA R C H U K σ σ') (hi : ContentInv Θ σ.st) (hl : Legal c d σ.st) (hl' : Legal c (d.over φ) σ'.st) (hin : d.Inside ⟨RA, R⟩) (hadm : Adm .typed d σ.st o)
    (hobs : ∀ l, R l → (Ordinary Θ (φ.place l) ↔ Ordinary Θ l) ∧ (¬ Ordinary Θ l → φ.place l = l)) (hread : ∀ p, (∃ a, d = .readV a p ∨ ∃ u, d = .follow a p u) → ∀ l ∈ region σ.st.S p, Ordinary Θ l → C l) : Adm .typed (d.over φ) σ'.st o := by
  have hd := descends_of hi.kernel
  have reg : ∀ {p}, R p → region σ'.st.S (φ.place p) = (region σ.st.S p).map φ.place := fun hp => h.twin.trees.region hd hp
  -- an ordinary read
  have ordinary : ∀ {a p : Nat} {vs : List Nat}, R p → (∀ l ∈ region σ.st.S p, Ordinary Θ l → C l) → (∀ l ∈ region σ.st.S p, Ordinary Θ l → OptP (σ.st.V l) (fun v => Θ.Valid l v) False) → (∀ l ∈ region σ'.st.S (φ.place p), Ordinary Θ l → OptP (σ'.st.V l) (fun v => Θ.Valid l v) False) →
      Adm .typed (.readV a p : Demand Θ) σ.st (.content vs) → vs.length = (region σ'.st.S (φ.place p)).length ∧ ∀ l ∈ region σ'.st.S (φ.place p), (Ordinary Θ l → assoc (region σ'.st.S (φ.place p)) vs l = σ'.st.V l) ∧ (¬ Ordinary Θ l → ∀ v, assoc (region σ'.st.S (φ.place p)) vs l = some v → LeafDom Θ .typed l v) := by
    intro a p vs hp hC h₁ h₂ ⟨h₃, h₄⟩
    rw [reg hp] at h₂ ⊢
    refine ⟨by rw [List.length_map]; exact h₃, fun l' hl' => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    have hR := h.twin.trees.region_mem hp hl
    have has : assoc ((region σ.st.S p).map φ.place) vs (φ.place l) = assoc (region σ.st.S p) vs l := assoc_over fun a ha e => h.twin.trees.inj l a hR (h.twin.trees.region_mem hp ha) e
    rw [has]
    refine ⟨fun ho => ?_, fun ho v hv => ?_⟩
    · have ho' := (hobs l hR).1.1 ho
      have g₁ := h₁ l hl ho'
      have g₂ := h₂ _ hl' ho
      rw [(h₄ l hl).1 ho']
      cases hv : σ.st.V l with
      | none => rw [hv] at g₁; exact g₁.elim
      | some v =>
        cases hv' : σ'.st.V (φ.place l) with
        | none => rw [hv'] at g₂; exact g₂.elim
        | some v' => rw [h.twin.contents l hR (hC l hl ho') v v' hv hv']
    · have ho' : ¬ Ordinary Θ l := fun h' => ho ((hobs l hR).1.2 h')
      rw [(hobs l hR).2 ho']; exact (h₄ l hl).2 ho' v hv
  -- an observed unit
  have unit : ∀ {p : Nat} {Q : Nat → Prop}, R p → (∀ l ∈ region σ.st.S p, ¬ Ordinary Θ l) → (∀ l ∈ region σ.st.S p, Q l) → ∀ l ∈ region σ'.st.S (φ.place p), Q l := by
    intro p Q hp ho hQ l' hl'
    rw [reg hp] at hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hl'
    rw [(hobs l (h.twin.trees.region_mem hp hl)).2 (ho l hl)]; exact hQ l hl
  have single : ∀ {p : Nat} {Q : Nat → Prop}, OptP (unitOf (region σ.st.S p)) Q False → (∀ l, Q l → AtomicLeaf Θ.ks l) → ∀ l ∈ region σ.st.S p, ¬ Ordinary Θ l := by
    intro p Q hu hQ l hl ho
    cases hr : unitOf (region σ.st.S p) with
    | none => rw [hr] at hu; exact hu
    | some l' =>
      rw [hr] at hu; rw [unitOf_eq hr] at hl; cases List.mem_singleton.1 hl
      exact ho.1 (hQ l hu)
  have atomic : ∀ {l : Nat}, (∃ sz al, Θ.ks.SharedDiscipline l = some (.atomic sz al)) → AtomicLeaf Θ.ks l := fun ⟨_, _, e⟩ => by simp [AtomicLeaf, e, Discipline.cls]
  -- the leaves that a transfer observes
  have conveyed : ∀ {p : Nat}, R p → (region σ'.st.S (φ.place p)).filter (fun l => decide (¬ Ordinary Θ l)) = ((region σ.st.S p).filter fun l => decide (¬ Ordinary Θ l)).map φ.place := fun {p} hp => by
    rw [reg hp, List.filter_map]
    refine congrArg (List.map φ.place) (List.filter_congr fun l hl => ?_)
    exact decide_eq_decide.2 (not_congr (hobs l (h.twin.trees.region_mem hp hl)).1)
  have relays : ∀ {ls : List Nat}, Relays ls o → Relays (ls.map φ.place) o := fun {ls} h => by
    cases o with
    | none => rw [show ls = [] from h]; rfl
    | content vs => exact ⟨fun e => h.1 (List.map_eq_nil_iff.1 e), by rw [List.length_map]; exact h.2⟩
    | _ => exact h.elim
  cases d with
  | readV a p =>
    cases o with
    | content vs => exact ordinary (a := a) hin.2 (hread p ⟨a, .inl rfl⟩) hl.2.2.2.2.2 hl'.2.2.2.2.2 hadm
    | _ => exact hadm.1.elim
  | follow a p u =>
    cases o with
    | content vs => exact ordinary (a := a) hin.2 (hread p ⟨a, .inr ⟨u, rfl⟩⟩) hl.2.2.2.2.2 hl'.2.2.2.2.2 hadm
    | _ => exact hadm.1.elim
  | observe a p ord =>
    cases o with
    | val v => exact ⟨trivial, unit hin.2 (single hl.1 fun l hl => atomic hl.atomic) hadm.2⟩
    | _ => exact hadm.1.elim
  | rmw a p ord f args =>
    cases o with
    | val v =>
      obtain ⟨l, sz, al, hreg, hdis, -⟩ := (hl.1 0).discipline
      exact ⟨trivial, unit hin.1.2 (fun l' hl' ho => by rw [hreg] at hl'; cases List.mem_singleton.1 hl'; exact ho.1 (atomic ⟨sz, al, hdis⟩)) hadm.2⟩
    | _ => exact hadm.1.elim
  | cas a p sc fl q e n =>
    cases o with
    | cas v b => exact ⟨trivial, unit hin.2 (single hl.1.2 fun l hl => atomic hl.atomic) hadm.2.1, hadm.2.2⟩
    | _ => exact hadm.1.elim
  | mutex op => cases op <;> exact ⟨hadm.1, trivial⟩
  | transfer a src a' dst =>
    refine ⟨?_, trivial⟩
    show Relays ((region σ'.st.S (φ.place src)).filter _) o
    rw [conveyed hin.1.2]; exact relays hadm.1
  | launch ps s vs =>
    refine ⟨?_, trivial⟩
    show Relays ((vs.map fun v => (φ.auth v.1, φ.place v.2.1, v.2.2)).flatMap fun v => (region σ'.st.S v.2.1).filter _) o
    rw [List.flatMap_map, show (vs.flatMap fun v => (region σ'.st.S (φ.place v.2.1)).filter fun l => decide (¬ Ordinary Θ l)) = (Demand.relayed σ.st.S (.launch ps s vs : Demand Θ)).map φ.place from ?_]
    · exact relays hadm.1
    · show _ = (vs.flatMap _).map _
      rw [List.map_flatMap, List.flatMap_def, List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left fun v hv => conveyed (hin.2 v hv).2)
  | _ => exact ⟨hadm.1, trivial⟩

/-- What the renaming does of the request of a creation (B7.3; B7.5). -/
theorem born_over (hloc : P.Local) (hq : request P q = some (.core d)) (hb : φ.Blocks st st' d) (hC : d.Launches → st'.S.C.length = st.S.C.length) : P.born (q.over φ) st'.S = (P.born q st.S).map fun x => (x.1, x.2.over φ) := by
  rcases born_cases hq st.S with ⟨h, hn⟩ | ⟨cl, x, t, hu, hcur, ht, hd, h⟩
  · rw [h]
    have away : ∀ cl x, q.phase.User → q.cur = .run (.launch cl x) → False := fun cl x hu hcur => by
      obtain ⟨t, ht, hr⟩ := launch_request hu hcur hq
      exact hn _ _ _ (congrArg Req.core hr)
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    unfold Program.born
    cases cur with
    | run p => cases p with
      | launch cl x => cases ph <;> first | rfl | exact (away cl x trivial rfl).elim
      | _ => cases ph <;> rfl
    | _ => cases ph <;> rfl
  · cases hd
    obtain ⟨h₁, -, -⟩ := launching_some.1 ht
    obtain ⟨-, h₂, -⟩ := select_some.1 h₁
    obtain ⟨hm, -, hg, -⟩ := resolve_some h₂
    rw [h]
    have ht' : P.launching (φ.env q.env) (cl.over φ) = some (t.1, t.2.over φ) := by rw [Program.launching_over, ht]; rfl
    have key : P.born (q.over φ) st'.S = some (st'.S.C.length, t.1.launched st'.S.A.length st'.S.P.length (t.2.over φ)) := by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hcur ht'; subst hcur
      cases ph with
      | entry | body => show (P.launching (φ.env env) (cl.over φ)).map _ = _; rw [ht']; rfl
      | _ => exact hu.elim
    rw [key, hC trivial, ← Func.launched_over hg (hloc _ hm) (hb.shifts hg rfl rfl)]; rfl

/-- **A request of a context that both configurations know alike is done again in the second one** (B1.5; B1.1.3; S2 C4), with the same observation: its image is a transition of the typed machine there, and the relation holds after it, for the blocks that it creates and for the context that it creates. The legality and the enablement of the image are premises. -/
theorem Likeness.again (hbl : Blind Θ) (hloc : P.Local) (hdd : DDSound Θ.ks.toK) (hfix : (P.epilogue : Demand Θ).over φ = P.epilogue) (h : Likeness φ RA R C H U K σ σ') (hi : ContentInv Θ σ.st) (hi' : ContentInv Θ σ'.st)
    {s : Shared} {w : Edge × Option LVal} (hc : K c) (hq : σ.Q c = some q) (hr : request P q = some (.core d)) (hph : ∀ n, q.phase ≠ .prep n) (hs : Succ c d σ.st o w s) (hadm : Adm .typed d σ.st o)
    (hl' : Legal c (d.over φ) σ'.st) (hf' : ¬ Fails c (d.over φ) σ'.st) (he' : Enabled (d.over φ) σ'.st) (hin : d.Inside ⟨RA, R⟩) (hparts : ∀ A p u, q.cur = .opening A p → A.decl.unit = some u → ∀ x ∈ u.parts, x.2 < u.shape.length)
    (hd : d.Unbooted) (hns : ¬ d.Stores) (hcr : ∀ m, d ≠ .mutex (.create m)) (hb : φ.Blocks σ.st σ'.st d) (hobs : ∀ l, R l → (Ordinary Θ (φ.place l) ↔ Ordinary Θ l) ∧ (¬ Ordinary Θ l → φ.place l = l))
    (hread : ∀ p, (∃ a, d = .readV a p ∨ ∃ u, d = .follow a p u) → ∀ l ∈ region σ.st.S p, Ordinary Θ l → C l) (h0 : d.Launches ∨ (∃ a p, d = .pin a p) → K 0)
    (hfol : ∀ a p u, d = .follow a p u → ∀ l ∈ region σ.st.S p, U l) (hmut : ∀ op, d = .mutex op → ∀ q, slotAt Θ.L σ.st.S op.value.2 = some q → H q) {C' H' U' : Nat → Prop}
    (hC : ∀ l, C' l → C (broughtFrom (d.where_ σ.st.S) (d.carries σ.st.S) l)) (hH : ∀ l, H' l → H (broughtFrom (d.where_ σ.st.S) (d.carries σ.st.S) l)) (hU : ∀ l, U' l → U (broughtFrom (d.where_ σ.st.S) (d.carries σ.st.S) l) ∧ ¬ d.Unmakes) :
    ∃ σ'', Step P (Ext.empty Θ) .typed σ' (.op c (.core (d.over φ)) o (labels σ'.st c (d.over φ) o) ((P.born q σ.st.S).map Prod.fst)) (.running σ'') ∧ Succ c (d.over φ) σ'.st o (result σ'.st.S (d.over φ) o) σ''.st ∧
      Likeness φ (fun a => RA a ∨ σ.st.S.A.length ≤ a ∧ a < s.S.A.length) (fun p => R p ∨ σ.st.S.P.length ≤ p ∧ p < s.S.P.length) C' H' U' (fun e => K e ∨ d.Launches ∧ e = σ.st.S.C.length)
        (σ.next c ⟨if d.retires then none else some (resumeDone P q w.1 w.2), P.born q σ.st.S⟩ s) σ'' := by
  have hw := hs.2.2.2.2.2
  have hlegal : Legal c d σ.st := hs.legal
  have hq' : σ'.Q c = some (q.over φ) := by rw [h.control c hc, hq]; rfl
  have hr' : request P (q.over φ) = some (.core (d.over φ)) := by rw [request_over hfix, hr]; rfl
  have ho' := h.admits hi hlegal hl' hin hadm hobs hread
  have hpre := (kout_ok hs.1 hs.2.2.1).1
  have hC' : d.Launches → σ'.st.S.C.length = σ.st.S.C.length := fun e => (h.first (h0 (.inl e))).1
  have hborn := born_over hloc hr hb hC'
  -- the results
  have hres : (∀ ps u, d ≠ .enter ps u) → (∀ pr ow u, d ≠ .alloc pr ow u) → result σ'.st.S (d.over φ) o = ((result σ.st.S d o).1, (result σ.st.S d o).2.map φ.val) := fun h₁ h₂ =>
    h.twin.result hbl hi.kernel hi'.kernel hi.stored hi'.stored h.spread (Demand.Inside.mono (R := ⟨RA, R⟩) (R' := ⟨fun _ => True, R⟩) ⟨fun _ _ => trivial, fun _ h => h⟩ hin) hlegal hl' h₁ h₂ hb.auth hC' (fun e => (h.first (h0 (.inr e))).2)
      (fun a p u e l hl => by
        subst e
        have hR := h.twin.trees.region_mem hin.2 hl
        refine ⟨hfol a p u rfl l hl, usable_of_partOf hi.kernel.1.1.2 _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 hl).2.2 hlegal.2.2.1, ?_⟩
        have hl₂ : φ.place l ∈ region σ'.st.S (φ.place p) := by rw [show region σ'.st.S (φ.place p) = (region σ.st.S p).map φ.place from h.twin.trees.region (descends_of hi.kernel) hin.2]; exact List.mem_map_of_mem hl
        exact usable_of_partOf hi'.kernel.1.1.2 _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 hl₂).2.2 hl'.2.2.1) hmut
  have hrsm := resumed_over (o := o) hloc hb hr hph hpre hparts hres
  have hstep := step_native (E := Ext.empty Θ) (m := .typed) hq' hr' hl' he' hf' ho'
  have hs' : Succ c (d.over φ) σ'.st o (result σ'.st.S (d.over φ) o) (effect c (d.over φ) o σ'.st) :=
    ⟨ho'.1, hl'.2, ((kout_agrees ho'.1 he').1 hl'.1 hf' _).2 rfl, rfl, rfl, rfl⟩
  have hnew : (P.born (q.over φ) σ'.st.S).map Prod.fst = (P.born q σ.st.S).map Prod.fst := by rw [hborn]; cases P.born q σ.st.S <;> rfl
  rw [hnew] at hstep
  refine ⟨_, hstep, hs', ?_⟩
  have hj := succ_contentInv hdd hi hs
  have hj' := succ_contentInv hdd hi' hs'
  obtain ⟨g₁, -, -, -⟩ := succ_grows hs hd
  obtain ⟨g₁', -, -, -⟩ := succ_grows hs' ((Demand.unbooted_over φ).2 hd)
  rw [Demand.mints_over] at g₁'
  have hret : (d.over φ).retires = d.retires := by cases d <;> rfl
  have hheld : ∀ x l, HeldBy s.S x l → HeldBy σ.st.S x (broughtFrom (d.where_ σ.st.S) (d.carries σ.st.S) l) := fun x l hx => (succ_held hi.kernel hi hs hns hx).1
  have hcle : c < σ.st.S.C.length ∨ ¬ d.Launches := by
    cases d with
    | launch ps u vs =>
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ (show LaunchPre Θ.ks.toK σ.st.S c ps (u.at σ.st.S.P.length) (boards σ.st.S vs) from hpre).creator
      exact .inl (ReparentAux.stk_lt hf)
    | _ => exact .inr id
  refine ⟨h.twin.step hi.kernel hj.kernel hi'.kernel hi hi' hj.stored hj'.stored hs hs' hd hns hb.place (.inl hin) h.held h.single hC hH hU, fun a ha => ?_, fun a b ha hb' e => ?_, fun x l hx => .inl (h.held x _ (hheld x l hx)), ?_, fun e he => ?_, fun e he => ?_, fun h0' => ?_, ?_⟩
  · -- the images of the authorities
    rcases ha with ha | ⟨h₁, h₂⟩
    · obtain ⟨g₂, g₃⟩ := h.into a ha
      exact ⟨by show a < s.S.A.length; omega, by show _ < (effect c (d.over φ) o σ'.st).S.A.length; omega⟩
    · refine ⟨h₂, ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
      rw [hb.auth j (by omega)]; show _ < (effect c (d.over φ) o σ'.st).S.A.length; omega
  · rcases ha with ha | ⟨h₁, h₂⟩ <;> rcases hb' with hb' | ⟨h₃, h₄⟩
    · exact h.single a b ha hb' e
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₃
      rw [hb.auth j (by omega)] at e; have := (h.into a ha).2; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
      rw [hb.auth j (by omega)] at e; have := (h.into b hb').2; omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h₁
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₃
      rw [hb.auth i (by omega), hb.auth j (by omega)] at e; omega
  · -- what the stored authorities cover
    intro x l hx y y' hy hy'
    have hx₀ := hheld x l hx
    obtain ⟨z, hz, -⟩ := id hx₀
    obtain ⟨z₁, hz₁, e₁, -⟩ := succ_record hs hz
    cases Option.some.inj (hz₁.symm.trans hy)
    have hlt := (h.into x (h.held x _ hx₀)).2
    obtain ⟨z', hz'⟩ : ∃ z', σ'.st.S.A[φ.auth x]? = some z' := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨z₂, hz₂, e₂, -⟩ := succ_record hs' hz'
    cases Option.some.inj (hz₂.symm.trans hy')
    obtain ⟨g₂, g₃⟩ := h.spread x _ hx₀ z z' hz hz'
    exact ⟨by rw [e₁, e₂]; exact g₂, fun l hl => .inl (g₃ l (e₁ ▸ hl))⟩
  · -- the controls
    show (Config.next σ' c _ _).Q e = _
    rw [hborn, hret]
    have hself : (if d.retires then none else some (resumeDone P (q.over φ) (result σ'.st.S (d.over φ) o).1 (result σ'.st.S (d.over φ) o).2)) = (if d.retires then none else some (resumeDone P q w.1 w.2)).map (·.over φ) := by
      rw [hrsm, hw]; split <;> rfl
    rw [hself]
    show CtlChange.apply _ c σ'.Q e = (CtlChange.apply _ c σ.Q e).map (·.over φ)
    have old : e ≠ c → K e → σ'.Q e = (σ.Q e).map (·.over φ) := fun _ hk => h.control e hk
    rcases born_cases hr σ.st.S with ⟨hbn, hn⟩ | ⟨cl, x, t, -, -, -, hdl, hbn⟩
    · have hke : K e := he.resolve_right fun ⟨hl, _⟩ => by cases d <;> first | exact hl.elim | exact hn _ _ _ rfl
      rw [hbn]
      show setAt σ'.Q c _ e = (setAt σ.Q c _ e).map _
      by_cases hec : e = c
      · subst hec; rw [setAt_same, setAt_same]
      · rw [setAt_ne _ _ hec, setAt_ne _ _ hec]; exact old hec hke
    · rw [hbn]
      show setAt (setAt σ'.Q c _) σ.st.S.C.length _ e = (setAt (setAt σ.Q c _) σ.st.S.C.length _ e).map _
      by_cases hel : e = σ.st.S.C.length
      · subst hel; rw [setAt_same, setAt_same]; rfl
      · have hke : K e := he.resolve_right fun hl => hel hl.2
        rw [setAt_ne _ _ hel, setAt_ne _ _ hel]
        by_cases hec : e = c
        · subst hec; rw [setAt_same, setAt_same]
        · rw [setAt_ne _ _ hec, setAt_ne _ _ hec]; exact old hec hke
  · -- the frames
    obtain ⟨k₁, k₂, k₃⟩ := succ_stacks hi.kernel hs
    obtain ⟨k₁', k₂', k₃'⟩ := succ_stacks hi'.kernel hs'
    have hlo : ∀ {d : Demand Θ}, (d.over φ).Launches ↔ d.Launches := fun {d} => by cases d <;> exact Iff.rfl
    show (effect c (d.over φ) o σ'.st).S.stk e = (s.S.stk e).map φ.frame
    by_cases hec : e = c
    · subst hec
      rw [k₁, k₁', h.stacks e hc]
      have hfr : 0 < d.frames → φ.frame σ.st.S.nF = σ'.st.S.nF := hb.frame
      cases d with
      | enter ps u => show _ :: _ = _ :: _; rw [hfr Nat.one_pos]
      | bootEnter ps u => exact hd.elim
      | exit | bootExit => exact List.map_tail.symm
      | finish => rfl
      | _ => rfl
    · by_cases hel : d.Launches ∧ e = σ.st.S.C.length
      · obtain ⟨hl, rfl⟩ := hel
        rw [k₂ hl, ← hC' hl, k₂' (hlo.2 hl)]
        have : φ.frame σ.st.S.nF = σ'.st.S.nF := hb.frame (by cases d <;> first | exact hl.elim | exact Nat.one_pos)
        rw [List.map_singleton, this]
      · have hke : K e := he.resolve_right hel
        rw [k₃ e hec fun hl he' => hel ⟨hl, he'⟩, k₃' e hec fun hl he' => hel ⟨hlo.1 hl, he'.trans (hC' (hlo.1 hl))⟩]
        exact h.stacks e hke
  · have hk0 : K 0 := h0'.resolve_right fun ⟨hl, he⟩ => hcle.elim (fun h => by omega) fun h => h hl
    obtain ⟨m₁, m₂⟩ := h.first hk0
    have hcr₁ := succ_created hs
    have hcr₂ := succ_created hs'
    have hcc : (d.over φ).Creates = d.Creates := by cases d <;> rfl
    refine ⟨?_, ?_⟩
    · show (effect c (d.over φ) o σ'.st).S.C.length = s.S.C.length
      rw [hcr₁, hcr₂, hcc, m₁]
    · show (effect c (d.over φ) o σ'.st).S.pins.length = s.S.pins.length
      obtain ⟨p₁, p₂⟩ := succ_pins hs
      obtain ⟨p₁', p₂'⟩ := succ_pins hs'
      by_cases hp : ∃ a p, d = .pin a p
      · obtain ⟨a, p, rfl⟩ := hp
        rw [p₁ ⟨a, p, rfl⟩, p₁' ⟨_, _, rfl⟩, m₂]
      · rw [p₂ fun a p e => hp ⟨a, p, e⟩, p₂' fun a p e => hp (by cases d <;> cases e; exact ⟨_, _, rfl⟩), m₂]
  · show (effect c (d.over φ) o σ'.st).L.reg.map _ = s.L.reg.map _
    rw [succ_guards hs hcr, ← h.guards]
    exact succ_guards hs' fun m e => by
      cases d with
      | mutex op => cases op with
        | create m' => exact hcr m' rfl
        | _ => cases e
      | _ => cases e

/-- **The relation after an operation of the first configuration only** (B1.5; B1.1.3), for the contexts `K'`, that are neither the one that acts nor the one that it creates. -/
theorem Likeness.aside (h : Likeness φ RA R C H U K σ σ') (hi : ContentInv Θ σ.st) (hdd : DDSound Θ.ks.toK) {s : Shared} {w : Edge × Option LVal} {self : Option (Ctl Θ Empty)} (hr : request P q = some (.core d)) (hs : Succ c d σ.st o w s) (hns : ¬ d.Stores) (hcr : ∀ m, d ≠ .mutex (.create m))
    {C' H' U' K' : Nat → Prop} (hC : ∀ l, R l → C' l → C l ∧ ¬ d.Alters σ.st.S l) (hH : ∀ l, R l → H' l → H l ∧ ¬ d.Fills σ.st.S l) (hU : ∀ l, R l → U' l → U l ∧ ¬ d.Disturbs σ.st.S l ∧ ¬ d.Unmakes)
    (hK : ∀ e, K' e → K e ∧ e ≠ c ∧ (d.Launches → e ≠ σ.st.S.C.length)) (h0 : d.Launches ∨ (∃ a p, d = .pin a p) → c = 0) : Likeness φ RA R C' H' U' K' (σ.next c ⟨self, P.born q σ.st.S⟩ s) σ' := by
  have hj := succ_contentInv hdd hi hs
  have hle : ∀ a, a < σ.st.S.A.length → a < s.S.A.length := fun a ha => let ⟨_, hy, _⟩ := succ_record hs (List.getElem?_eq_getElem ha); lt_of_getElem? hy
  have hback : ∀ x l, HeldBy s.S x l → HeldBy σ.st.S x (broughtFrom (d.where_ σ.st.S) (d.carries σ.st.S) l) := fun x l hx => (succ_held hi.kernel hi hs hns hx).1
  obtain ⟨-, -, k₃⟩ := succ_stacks hi.kernel hs
  refine ⟨h.twin.left hi.kernel hi hj.stored hs hns hC hH hU, fun a ha => ⟨hle a (h.into a ha).1, (h.into a ha).2⟩, h.single, fun x l hx => h.held x _ (hback x l hx), fun x l hx y y' hy hy' => ?_, fun e he => ?_, fun e he => ?_, fun h0' => ?_, ?_⟩
  · have hx₀ := hback x l hx
    obtain ⟨z, hz, -⟩ := id hx₀
    obtain ⟨z₁, hz₁, e₁, -⟩ := succ_record hs hz
    cases Option.some.inj (hz₁.symm.trans hy)
    obtain ⟨g₂, g₃⟩ := h.spread x _ hx₀ z y' hz hy'
    exact ⟨by rw [e₁]; exact g₂, fun l hl => g₃ l (e₁ ▸ hl)⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hK e he
    rw [h.control e h₁]
    congr 1
    show _ = CtlChange.apply _ c σ.Q e
    rcases born_cases hr σ.st.S with ⟨hbn, -⟩ | ⟨cl, x, t, -, -, -, hdl, hbn⟩
    · rw [hbn]; exact (setAt_ne _ _ h₂).symm
    · rw [hbn]
      have hl : d.Launches := by cases hdl; trivial
      show _ = setAt (setAt σ.Q c _) σ.st.S.C.length _ e
      rw [setAt_ne _ _ (h₃ hl), setAt_ne _ _ h₂]
  · obtain ⟨h₁, h₂, h₃⟩ := hK e he
    show _ = (s.S.stk e).map _
    rw [k₃ e h₂ h₃]; exact h.stacks e h₁
  · obtain ⟨h₁, h₂, -⟩ := hK 0 h0'
    have hnl : ¬ (d.Launches ∨ ∃ a p, d = .pin a p) := fun hx => h₂ (h0 hx).symm
    obtain ⟨m₁, m₂⟩ := h.first h₁
    have hcc : d.Creates = false := by cases d <;> first | rfl | exact absurd (.inl trivial) hnl
    refine ⟨?_, ?_⟩
    · show _ = s.S.C.length; rw [succ_created hs, hcc, m₁]; rfl
    · show _ = s.S.pins.length; rw [(succ_pins hs).2 fun a p e => hnl (.inr ⟨a, p, e⟩), m₂]
  · show _ = s.L.reg.map _; rw [succ_guards hs hcr]; exact h.guards

/-- A step without request of a context that both configurations know alike (B1.1.3). -/
theorem Likeness.local_again (h : Likeness φ RA R C H U K σ σ') {c : Nat} (q' : Ctl Θ Empty) : Likeness φ RA R C H U K (σ.next c ⟨some q', none⟩ σ.st) (σ'.next c ⟨some (q'.over φ), none⟩ σ'.st) where
  twin := h.twin
  into := h.into
  single := h.single
  held := h.held
  spread := h.spread
  control e he := by
    show setAt σ'.Q c _ e = (setAt σ.Q c _ e).map _
    by_cases hec : e = c
    · subst hec; rw [setAt_same, setAt_same]; rfl
    · rw [setAt_ne _ _ hec, setAt_ne _ _ hec]; exact h.control e he
  stacks := h.stacks
  first := h.first
  guards := h.guards

/-- A step without request of the first configuration only (B1.1.3). -/
theorem Likeness.local_aside (h : Likeness φ RA R C H U K σ σ') {c : Nat} {self : Option (Ctl Θ Empty)} {K' : Nat → Prop} (hK : ∀ e, K' e → K e ∧ e ≠ c) : Likeness φ RA R C H U K' (σ.next c ⟨self, none⟩ σ.st) σ' where
  twin := h.twin
  into := h.into
  single := h.single
  held := h.held
  spread := h.spread
  control e he := by rw [h.control e (hK e he).1]; exact congrArg _ (setAt_ne _ _ (hK e he).2).symm
  stacks e he := h.stacks e (hK e he).1
  first h0 := h.first (hK 0 h0).1
  guards := h.guards

/-- Fewer leaves, and fewer contexts. -/
theorem Likeness.fewer (h : Likeness φ RA R C H U K σ σ') {C' H' U' K' : Nat → Prop} (hC : ∀ l, C' l → C l) (hH : ∀ l, H' l → H l) (hU : ∀ l, U' l → U l) (hK : ∀ e, K' e → K e) : Likeness φ RA R C' H' U' K' σ σ' :=
  ⟨h.twin.fewer hC hH hU, h.into, h.single, h.held, h.spread, fun e he => h.control e (hK e he), fun e he => h.stacks e (hK e he), fun h0 => h.first (hK 0 h0), h.guards⟩

end

end Ern.ControlFlow
