import Ern.ControlFlow.Destination
import Ern.ControlFlow.Boot

/-!
# A reservation that is due (B4.4.3, B5.5.1–4, B5.11.3–4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B5.5.1–4.

* `Demand.Designates`: the authorities that a request designates by their identity, an anchor of O5 included. The token of an O13 is not one (B5.11.4; S1 §70.2);
* `Outstanding`: the reservation `h` over the place `p` is active, derived, of own mode `Observe`, held by the frame that has taken it; no authority derives from it, and no
  place, usable or not, has it as an anchor. `outstanding_fresh`: it is so at its O1, by the bound of the identities;
* `outstanding_step`: every step that does not engage it, by deriving from it, ending it, storing it, yielding it or anchoring on it, keeps all this, whatever its context: the reanchoring of an O7, the transport of the dependences by an O4 and the
  transitive ends included;
* `outstanding_legal`: when its frame is current, its O3 is legal, in the state where it is due: nothing is assumed of the other withdrawals;
* `release_comm`, `releases_legal`, `releases_perm`: at one state of S1, the O3 of distinct reservations that are each admissible stay so, and give the same state in any order
  (B5.5.4). Nothing follows from it for the contracts, for the events nor for the designated order.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The designations -/

/-- The request designates the authority `h` by its identity (B5.5.2; B5.11.4): it derives from it, ends it, stores it, yields it, exercises it, or anchors a place on it. The
token of an O13 is opaque to the kernel (S1 §70.2) and is no such designation, and neither is a place. -/
def Demand.Designates (h : Nat) : Demand Θ → Prop
  | .derive a _ _ | .split a _ _ | .release a | .readV a _ | .follow a _ _ | .write a _ _ | .observe a _ _ | .store a _ _ _ | .rmw a _ _ _ _ | .cas a _ _ _ _ _ _ | .pin a _
  | .unpin a _ _ | .bootDerive a _ _ => a = h
  | .install x a _ => x = h ∨ a = h
  | .depend a _ x => a = h ∨ x = h
  | .transfer a _ a' _ => a = h ∨ a' = h
  | .enter ps _ | .bootEnter ps _ => h ∈ ps
  | .launch ps _ vs => h ∈ ps ∨ ∃ v ∈ vs, v.1 = h
  | .mutex o => ∃ d ∈ o.opds, d.1 = h
  | .value _ _ | .pure _ _ | .endV _ | .alloc _ _ _ | .free _ _ | .join _ | .exit | .bootExit | .finish => False

/-- The request gives another role to the authority `h` (B5.5.2): it derives from it, ends it, stores it, yields it, or anchors a place on it. An exercise is not one. -/
def Demand.Engages (h : Nat) : Demand Θ → Prop
  | .derive a _ _ | .split a _ _ | .release a | .install a _ _ | .bootDerive a _ _ => a = h
  | .depend _ _ x => x = h
  | .enter ps _ | .bootEnter ps _ | .launch ps _ _ => h ∈ ps
  | .mutex (.unlock _ g) => g.1 = h
  | _ => False

theorem Demand.Engages.of_names {h : Nat} {d : Demand Θ} (hn : ¬ d.Engages h) : ¬ d.Names h ∧ ¬ d.Derives h := by
  cases d
  case mutex op => exact ⟨by cases op <;> exact hn, id⟩
  all_goals constructor
  all_goals first
    | exact id
    | exact hn

/-- To engage an authority is to designate it. -/
theorem Demand.Engages.designates {h : Nat} {d : Demand Θ} (hd : d.Engages h) : d.Designates h := by
  cases d
  case mutex op => cases op <;> first | exact hd.elim | exact ⟨_, .tail _ (.head _), hd⟩
  all_goals first
    | exact hd.elim
    | exact hd
    | exact .inl hd
    | exact .inr hd

/-- A request that names shown identities only designates no hidden authority (B4.1; B5.5.2). -/
theorem Demand.Inside.not_designates {R : IdSet} {d : Demand Θ} (hd : d.Inside R) {h : Nat} (hh : ¬ R.auth h) : ¬ d.Designates h := by
  cases d
  case launch => exact fun e => e.elim (fun e => hh (hd.1 _ e)) fun ⟨v, hv, e⟩ => hh (e ▸ (hd.2 v hv).1)
  case mutex op => exact fun ⟨d, hd', e⟩ => hh (e ▸ (hd d hd').1)
  all_goals first
    | exact id
    | exact fun e => hh (e ▸ hd.1)
    | exact fun e => hh (e ▸ hd)
    | exact fun e => hh (e ▸ hd.1.1)
    | exact fun e => e.elim (fun e => hh (e ▸ hd.1.1)) fun e => hh (e ▸ hd.2)
    | exact fun e => e.elim (fun e => hh (e ▸ hd.1.1)) fun e => hh (e ▸ hd.2.1)
    | exact fun e => e.elim (fun e => hh (e ▸ hd.1)) fun e => hh (e ▸ hd.2.1)
    | exact fun e => hh (hd _ e)
    | exact fun _ => hd.elim

/-! ## The dependences -/

/-- No place has `h` as an anchor (S1 §44), usable or not. -/
def Unanchored (S : SC) (h : Nat) : Prop := ∀ q, h ∉ S.D q

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

/-- **A step that does not engage `h` anchors nothing on it** (S1 §60–§75), if no authority derives from it: O4 moves the anchors with the value, O5 and O8 add one that the
request designates, and the O7 replaces an anchor by the first survivor of its chain, in which `h` is not. -/
theorem unanchored_step (hs : Succ c d st o w st') {h : Nat} (hu : Unanchored st.S h) (hc : Childless st.S h) (hn : ¬ d.Engages h) : Unanchored st'.S h := by
  obtain ⟨hsh, -, hout, -, -, -⟩ := hs
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hout
  have same : st'.S.D = st.S.D → Unanchored st'.S h := fun e q => by rw [e]; exact hu q
  have part : ∀ {P : Nat → Prop} [DecidablePred P], (st'.S.D = fun q => if P q then [] else st.S.D q) → Unanchored st'.S h := fun e q hx => by
    rw [e] at hx
    replace hx : h ∈ (if _ then [] else st.S.D q) := hx
    split at hx
    · cases hx
    · exact hu q hx
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, st'.S = enterEffC st.S c ps ls → Unanchored st'.S h := fun e =>
    part (P := fun q => st.S.P.length ≤ q) (by rw [e]; rfl)
  have left : st'.S.D = (exitEffC st.S c).D → Unanchored st'.S h := fun e q hx => by
    rw [e] at hx
    replace hx : h ∈ (st.S.D q).map fun x => (firstSurv (st.S.view c) (st.S.view c).F.tail (x :: (st.S.view c).ancs x)).getD x := hx
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hx
    cases hf : firstSurv (st.S.view c) (st.S.view c).F.tail (x :: (st.S.view c).ancs x) with
    | none => rw [hf] at e; exact hu q ((show x = h from e) ▸ hx)
    | some z =>
      rw [hf] at e
      have e : z = h := e
      subst e
      rcases List.mem_cons.1 (List.mem_of_find?_eq_some hf) with e | hz
      · subst e; exact hu q hx
      · exact hc.not_anc _ x (Nat.lt_succ_self x) hz
  cases d with
  | value | pure | readV | follow | observe | join => rw [hS]; exact hu
  | write | store | rmw | pin | unpin => exact same (by rw [hS]; rfl)
  | bootDerive | derive | split => exact same (by rw [hS]; rfl)
  | cas a p sc fl f e n =>
    cases o with
    | cas v b => cases b with
      | false => rw [hS]; exact hu
      | true => exact same (by rw [hS]; rfl)
    | _ => exact hsh.elim
  | release a =>
    obtain ⟨x₀, hx₀, -⟩ := hpre.active
    intro q hx
    rw [show st'.S = st.S.set (releaseEff (st.S.view c) a) from hS, releaseEff_eq hx₀] at hx
    replace hx : h ∈ if x₀.holder = .place q then (st.S.D q).filter (· != a) else st.S.D q := hx
    split at hx
    · exact hu q (List.mem_filter.1 hx).1
    · exact hu q hx
  | install z a p =>
    intro q hx
    have hdh := hpre.derivedHeld
    obtain ⟨y, hy⟩ : ∃ y, (st.S.view c).A[z]? = some y := by
      cases e : (st.S.view c).A[z]? with
      | none => rw [e] at hdh; exact hdh.elim
      | some y => exact ⟨y, rfl⟩
    have hS' : st'.S = st.S.set (storeEff (st.S.view c) z p) := hS
    unfold storeEff at hS'; rw [hy] at hS'
    rw [hS'] at hx
    replace hx : h ∈ if q = p then st.S.D p ++ [z] else st.S.D q := hx
    split at hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hu p hx
      · exact hn (List.mem_singleton.1 hx).symm
    · exact hu q hx
  | depend a p z =>
    intro q hx
    rw [show st'.S = st.S.set (dependEff (st.S.view c) p z) from hS] at hx
    replace hx : h ∈ if q = p then st.S.D p ++ [z] else st.S.D q := hx
    split at hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hu p hx
      · exact hn (List.mem_singleton.1 hx).symm
    · exact hu q hx
  | transfer a src a' dst =>
    intro q hx
    rw [show st'.S = st.S.set (transferEff (st.S.view c) src dst) from hS] at hx
    replace hx : h ∈ if partOf st.S.P q src then [] else st.S.D q ++ movedTo (st.S.view c) src dst q := hx
    split at hx
    · cases hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hu q hx
      · obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hx
        exact hu r hr
  | free p a => exact same (by rw [hS]; rfl)
  | alloc => exact part (P := fun q => st.S.P.length ≤ q) (by rw [hS]; rfl)
  | endV p => exact part (P := fun q => partOf st.S.P q p) (by rw [hS]; rfl)
  | bootEnter => exact entered hS
  | enter => exact entered hS
  | launch ps s vs =>
    intro q hx
    rw [show st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) from hS] at hx
    obtain ⟨q', h'⟩ := (launch_deps _ _ _ _ _).2 q h hx
    exact hu q' h'
  | mutex op =>
    cases op with
    | acquire m s => exact same (by rw [hS]; show (match guardOf Θ.L st.S m.2 with | some g => deriveSyncEff st.S c g | none => st.S).D = _; split <;> rfl)
    | unlock m g =>
      intro q hx
      replace hx : h ∈ (releaseEff (st.S.view c) g.1).D q := by rw [show st'.S = prospectiveUnlock st.S c g.1 from hS] at hx; exact hx
      cases hg : (st.S.view c).A[g.1]? with
      | none => unfold releaseEff at hx; rw [hg] at hx; exact hu q hx
      | some x₀ =>
        rw [releaseEff_eq hg] at hx
        replace hx : h ∈ if x₀.holder = .place q then (st.S.D q).filter (· != g.1) else st.S.D q := hx
        split at hx
        · exact hu q (List.mem_filter.1 hx).1
        · exact hu q hx
    | _ => rw [hS]; exact hu
  | bootExit | exit => exact left (by rw [hS]; rfl)
  | finish => exact left (by rw [hS]; rfl)

/-! ## The reservation -/

/-- The reservation `h` of the place `p`, taken by the frame `f` and still due (B5.5.1–2). -/
structure Outstanding (S : SC) (f h p : Nat) : Prop where
  held : ∃ ls, HeldAuth S h f .observe ls ∧ ∀ l, l ∈ ls ↔ l ∈ region S p
  childless : Childless S h
  unanchored : Unanchored S h
  place : p < S.P.length

theorem Outstanding.lt {S : SC} {f h p : Nat} (r : Outstanding S f h p) : h < S.A.length := by
  obtain ⟨_, ⟨y, hy, -⟩, -⟩ := r.held; exact lt_of_getElem? hy

/-- A due reservation is held by a frame: no place holds it (B6.3.5). -/
theorem Outstanding.unstored {S : SC} {f h p : Nat} (r : Outstanding S f h p) : ∀ l, ¬ HeldBy S h l := fun l ⟨z, hz, _, _, zh⟩ => by
  obtain ⟨_, ⟨y, hy, -, -, yh, -⟩, -⟩ := r.held
  cases Option.some.inj (hy.symm.trans hz); rw [yh] at zh; cases zh

/-- It covers the leaves of its place (B4.4.4). -/
theorem Outstanding.reserves {S : SC} {f h p : Nat} (r : Outstanding S f h p) {l : Nat} (hl : l ∈ region S p) : Reserves S h l := by
  obtain ⟨ls, ⟨y, hy, ya, -, -, ym, yl⟩, hls⟩ := r.held
  exact ⟨y, hy, ya, ym, yl ▸ (hls l).2 hl⟩

/-- **At its O1 a reservation is due** (B4.4.1; B5.5.1; S1 §60): its identity is fresh, so no authority has it as origin and no place as anchor, by the bound of the identities. -/
theorem outstanding_fresh {a p : Nat} (hk' : KInvCA st'.S) (hb : IdsBound st.S) (hp : p < st.S.P.length) (hs : Succ c (.derive a p .observe : Demand Θ) st o w st') (hk : KInvCA st.S) :
    Outstanding st'.S (st.S.view c).top st.S.A.length p := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hA : st'.S.A = st.S.A ++ [⟨.observe, some a, region st.S p, .frame (st.S.view c).top, true⟩] := by rw [hS]; rfl
  refine ⟨⟨region st.S p, ⟨_, by rw [hA, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, rfl, by nofun, rfl, rfl, rfl⟩, fun l => (succ_region hk hs hp l).symm⟩,
    fun j z hz ho => ?_, fun q hq => ?_, Nat.lt_of_lt_of_le hp (succ_extends hs).len⟩
  · have h₁ := hk'.1.1.2.origins j z _ hz ho
    have h₂ := lt_of_getElem? hz
    rw [hA, List.length_append] at h₂
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h₁ (Nat.le_of_lt_succ h₂))
  · rw [show st'.S.D q = st.S.D q by rw [hS]; rfl] at hq
    exact Nat.lt_irrefl _ (hb.deps q _ hq)

/-- **A step that does not engage a due reservation keeps it** (B5.5.1–2), whatever its context: active, with the same mode, the same leaves and the same frame, without
derivative nor anchored place. An own mode `Observe` frees no unit. -/
theorem outstanding_step (hk : KInvCA st.S) (hs : Succ c d st o w st') {f h p : Nat} (r : Outstanding st.S f h p) (hn : ¬ d.Engages h) (hf : f ∈ st'.S.frames) :
    Outstanding st'.S f h p := by
  obtain ⟨ls, hh, hls⟩ := r.held
  obtain ⟨h₁, h₂⟩ := keeps_auth hk hs hh r.childless (Demand.Engages.of_names hn).1 (fun _ _ _ e => (nomatch e)) hf
  exact ⟨⟨ls, h₁, fun l => (hls l).trans (succ_region hk hs r.place l).symm⟩, h₂, unanchored_step hs r.unanchored r.childless hn,
    Nat.lt_of_lt_of_le r.place (succ_extends hs).len⟩

/-- The O3 of a due reservation satisfies its kernel conditions when its frame is current (S1 §62.1–4; B5.5.3). -/
theorem outstanding_release {S : SC} {f h p : Nat} (r : Outstanding S f h p) (ht : (S.view c).top = f) : ReleasePre (S.view c) h := by
  obtain ⟨ls, ⟨y, hy, ya, yo, yh, -, -⟩, -⟩ := r.held
  have hy' : (S.view c).A[h]? = some y := hy
  refine ⟨⟨y, hy, ya⟩, by rw [hy']; exact yo, by rw [hy']; show HolderRight _ y.holder; rw [yh]; exact ht.symm, fun j _ hj => ?_, fun q _ _ hq => absurd hq (r.unanchored q)⟩
  exact absurd hj (r.childless.not_anc _ j (Nat.lt_succ_self j))

/-- The contract for the end of a reservation that a frame holds (B2.3.2; S1 §62.5): the termination contract admits it at its O3. It is a requirement on the contracts of the fragment, not on
an execution. -/
def ReservationsEnd (Θ : Contracts) : Prop := ∀ (pt : EndPoint) (a : Nat), Θ.EndAdmissible pt (.authority a) (.release a)

/-- **The O3 of a due reservation is legal in the state where it is due** (B5.5.3–4; S1 §62.1–5): the kernel conditions, the encapsulation of a fragment without library entry, and the contract of its end. -/
theorem outstanding_legal {st : Shared} (hE : ReservationsEnd Θ) (hL : st.L = ⟨[], []⟩) {f h p : Nat} (r : Outstanding st.S f h p) (ht : (st.S.view c).top = f) :
    Legal c (.release h : Demand Θ) st := by
  have hpre : KPre c (.release h : Demand Θ) st := outstanding_release r ht
  refine ⟨hpre, encap_of_no_entry hL hpre, ?_⟩
  obtain ⟨_, ⟨y, hy, -, -, yh, -⟩, -⟩ := r.held
  show Θ.EndAdmissible ⟨c, st⟩ (carrier st h) (.release h)
  have : carrier st h = .authority h := by
    unfold carrier; rw [hy]
    obtain ⟨m, og, fp, hd, ac⟩ := y
    simp only at yh; subst yh; rfl
  rw [this]; exact hE _ _

end

/-! ## Commutation (B5.5.4) -/

section
variable {s : S3}

/-- The authority `a` has an entry that a frame holds. -/
def FrameHeld (s : S3) (a : Nat) : Prop := ∃ x f, s.A[a]? = some x ∧ x.holder = .frame f

private theorem releaseEff_framed {a : Nat} {x : Authority} {f : Nat} (hx : s.A[a]? = some x) (hf : x.holder = .frame f) :
    releaseEff s a = { s with A := s.A.set a { x with active := false } } := by
  rw [releaseEff_eq hx, hf]
  simp

theorem FrameHeld.release {a b : Nat} (ha : FrameHeld s a) (hb : FrameHeld s b) : FrameHeld (releaseEff s a) b := by
  obtain ⟨x, f, hx, hf⟩ := ha
  obtain ⟨y, g, hy, hg⟩ := hb
  rw [releaseEff_framed hx hf]
  by_cases h : a = b
  · subst h; exact ⟨{ x with active := false }, f, by show (s.A.set a _)[a]? = _; rw [List.getElem?_set_self (lt_of_getElem? hx)], hf⟩
  · exact ⟨y, g, by show (s.A.set a _)[b]? = _; rw [List.getElem?_set_ne h]; exact hy, hg⟩

/-- **The O3 of a reservation keeps the conditions of the O3 of another one, and the two orders give the same state** (B5.5.4; S1 §62.1–4): both are held by frames and admissible at the same state, whatever
their modes. -/
theorem release_comm {a b : Nat} (hab : a ≠ b) (ha : FrameHeld s a) (hb : FrameHeld s b) (pb : ReleasePre s b) :
    ReleasePre (releaseEff s a) b ∧ releaseEff (releaseEff s a) b = releaseEff (releaseEff s b) a := by
  obtain ⟨x, f, hx, hf⟩ := id ha
  obtain ⟨y, g, hy, hg⟩ := id hb
  have hya : (s.A.set a { x with active := false })[b]? = some y := by rw [List.getElem?_set_ne hab]; exact hy
  have hxb : (s.A.set b { y with active := false })[a]? = some x := by rw [List.getElem?_set_ne (Ne.symm hab)]; exact hx
  have horg : ∀ (t : S3) j, t.A = s.A.set a { x with active := false } → t.org j = s.org j := fun t j e => by
    unfold S3.org; rw [e]
    by_cases h : a = j
    · subst h; rw [List.getElem?_set_self (lt_of_getElem? hx), hx]; rfl
    · rw [List.getElem?_set_ne h]
  refine ⟨?_, ?_⟩
  · rw [releaseEff_framed hx hf]
    have hr := pb.holderRight
    rw [hy] at hr
    have hr : HolderRight s y.holder := hr
    have hyo := pb.derived; rw [hy] at hyo
    have hact : ∀ j, ({ s with A := s.A.set a { x with active := false } } : S3).Active j → s.Active j := fun j ⟨z, hz, za⟩ => by
      by_cases h : a = j
      · subst h; replace hz : (s.A.set a _)[a]? = some z := hz
        rw [List.getElem?_set_self (lt_of_getElem? hx)] at hz; cases hz; cases za
      · exact ⟨z, by replace hz : (s.A.set a _)[j]? = some z := hz; rwa [List.getElem?_set_ne h] at hz, za⟩
    obtain ⟨y', hy', ya'⟩ := pb.active
    cases Option.some.inj (hy.symm.trans hy')
    refine ⟨⟨y, hya, ya'⟩, by show OptP ((s.A.set a _)[b]?) _ _; rw [hya]; exact hyo, ?_, fun j hj hb' ha' => ?_, fun q hq hu hd => ?_⟩
    · show OptP ((s.A.set a _)[b]?) _ _; rw [hya]
      show HolderRight _ y.holder
      rw [hg] at hr ⊢; exact hr
    · refine pb.noActiveDesc j (by simpa using hj) ?_ (hact j ha')
      rwa [show ({ s with A := s.A.set a { x with active := false } } : S3).ancs j = s.ancs j from chain_congr fun i _ => horg _ i rfl] at hb'
    · have := pb.anchors q hq ((S3.Usable.congr (s := { s with A := s.A.set a { x with active := false } }) (s' := s) rfl rfl rfl).2 hu) hd
      show ((s.A.set a _)[b]?).map _ = _
      rw [hya]; rw [hy] at this; exact this
  · rw [releaseEff_framed hx hf, releaseEff_framed hy hg, releaseEff_framed (s := { s with A := s.A.set a { x with active := false } }) hya hg,
      releaseEff_framed (s := { s with A := s.A.set b { y with active := false } }) hxb hf]
    show ({ s with A := (s.A.set a _).set b _ } : S3) = { s with A := (s.A.set b _).set a _ }
    rw [List.set_comm _ _ hab]

/-- The state after the O3 of a list, in its order. -/
def releases (s : S3) (l : List Nat) : S3 := l.foldl releaseEff s

/-- Each of the listed authorities is held by a frame and can be ended at this state (S1 §62.1–4). -/
def Releasable (s : S3) (l : List Nat) : Prop := ∀ a ∈ l, FrameHeld s a ∧ ReleasePre s a

/-- After one of them, the others stay so (B5.5.4). -/
theorem Releasable.tail {a : Nat} {l : List Nat} (hn : (a :: l).Nodup) (h : Releasable s (a :: l)) : Releasable (releaseEff s a) l := fun b hb =>
  ⟨(h a (.head _)).1.release (h b (.tail _ hb)).1, (release_comm (fun e => (List.nodup_cons.1 hn).1 (by rw [e]; exact hb)) (h a (.head _)).1 (h b (.tail _ hb)).1 (h b (.tail _ hb)).2).1⟩

/-- **The O3 of a list without repetition whose elements are each admissible at the first state are successively legal** (B5.5.4; S1 §62.1–4), and those that remain keep their entries and their conditions. -/
theorem releases_legal : ∀ {l₁ : List Nat} {s : S3} {a : Nat} {l₂ : List Nat}, (l₁ ++ a :: l₂).Nodup → Releasable s (l₁ ++ a :: l₂) →
    ReleasePre (releases s l₁) a ∧ Releasable (releases s l₁) (a :: l₂)
  | [], _, _, _, _, h => ⟨(h _ (.head _)).2, h⟩
  | b :: l₁, s, a, l₂, hn, h => releases_legal (l₁ := l₁) (s := releaseEff s b) ((List.nodup_cons (a := b) (l := l₁ ++ a :: l₂)).1 hn).2 (Releasable.tail (a := b) (l := l₁ ++ a :: l₂) hn h)

/-- **They give the same state in any order** (B5.5.4). The order that the plan designates stays required: this says nothing of the contracts, of the events nor of the interference. -/
theorem releases_perm {l l' : List Nat} (hp : l.Perm l') : ∀ {s : S3}, l.Nodup → Releasable s l → releases s l = releases s l' := by
  induction hp with
  | nil => exact fun _ _ => rfl
  | cons a _ ih => exact fun hn h => ih (List.nodup_cons.1 hn).2 (h.tail hn)
  | swap a b l =>
    intro s hn h
    have hab : b ≠ a := fun e => (List.nodup_cons.1 hn).1 (e ▸ .head _)
    show releases (releaseEff (releaseEff s b) a) l = releases (releaseEff (releaseEff s a) b) l
    rw [(release_comm hab (h b (.head _)).1 (h a (.tail _ (.head _))).1 (h a (.tail _ (.head _))).2).2]
  | trans p _ i₁ i₂ => exact fun hn h => (i₁ hn h).trans (i₂ (p.nodup_iff.1 hn) fun a ha => h a (p.mem_iff.2 ha))

/-- Due reservations of the current frame satisfy the conditions of these results (B5.5.1, B5.5.4). -/
theorem outstanding_releasable {S : SC} {c f : Nat} (ht : (S.view c).top = f) {l : List Nat} (h : ∀ a ∈ l, ∃ p, Outstanding S f a p) : Releasable (S.view c) l := fun a ha => by
  obtain ⟨p, r⟩ := h a ha
  obtain ⟨_, ⟨y, hy, -, -, yh, -⟩, -⟩ := id r.held
  exact ⟨⟨y, f, hy, yh⟩, outstanding_release r ht⟩

end

end Ern.ControlFlow
