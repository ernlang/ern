import Ern.ControlFlow.Growth
import Ern.ControlFlow.Foreign

/-!
# The stored authorities after a request (B1.1.5; B3.9.1; B6.3.5; S1 §62–§65, §69–§73; S2 C4–C7)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.1.5 and B3.9.1. An authority that a place stores stays there, or moves with its place. Two readings of one leaf in two executions compare what it stores by the origin of its content.

* `Demand.Frees`: the authority that the request ends by its own designation;
* `succ_held`: what a leaf stores after a success was stored where its content comes from;
* `succ_holds`: conversely it is kept, if the storage lives and the request neither ends it nor empties it, for the requests that free no unit;
* `dest_empty`: the destination of a transfer stores nothing.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- The request ends this authority by its designation (S1 §62; S2 C17). -/
def Demand.Frees : Demand Θ → Nat → Prop
  | .release a, x => x = a
  | .mutex (.unlock _ g), x => x = g.1
  | _, _ => False

/-- The request stores an authority (S1 §65). -/
def Demand.Stores : Demand Θ → Prop
  | .install _ _ _ => True
  | _ => False

/-- The request frees a unit (S1 §70). -/
def Demand.Unmakes : Demand Θ → Prop
  | .free _ _ => True
  | _ => False

section
variable {st st' : Shared} {c x l : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

/-- The leaf that stores an authority is one of its own region. -/
theorem HeldBy.leaf {S : SC} (hw : WF3 S.flat) (hL : HeldAtLeaf S) (h : HeldBy S x l) : l ∈ region S l := by
  have hlf := hL x l h
  obtain ⟨y, hy, ya, -, hh⟩ := h
  have := hw.holders x y hy ya
  rw [hh] at this
  exact mem_footprint.2 ⟨this.lt, hlf, this.lt, .inl rfl⟩

/-- **The destination of a transfer stores nothing** (S1 §63.3; B3.9.1): a leaf that stores an authority is initialized. -/
theorem dest_empty {S : SC} {src dst : Nat} (hw : WF3 S.flat) (hc : Conveys S c src dst) (hL : HeldAtLeaf S) (hI : ∀ a q, HeldBy S a q → ∀ r ∈ region S q, S.I r = .init) (h : HeldBy S x l) : l ∉ region S dst := fun hl =>
  hc.dstNotInit l hl (hI x l h l (h.leaf hw hL))

/-- One transfer (S1 §63). -/
theorem conveyed_held {S : SC} {src dst : Nat} (hw : WF3 S.flat) (hwv : WF3 (S.view c)) (hc : Conveys S c src dst) (hL : HeldAtLeaf S) (hI : ∀ a q, HeldBy S a q → ∀ r ∈ region S q, S.I r = .init) :
    HeldBy (transferEffC S c src dst) x l ↔ HeldBy S x ((sourceOf S src dst l).getD l) ∧ (sourceOf S src dst l = none → l ∉ region S src) := by
  have hd : dst < S.P.length := hc.dstUsable.lt
  rw [(conveyed_facts hwv hc).2.2.2.2.2 x l]
  cases e : sourceOf S src dst l with
  | some r =>
    obtain ⟨h₁, h₂⟩ := sourceOf_some e
    have hl : l ∈ region S dst := by
      have := corr_partOf (s := S.flat) hw hd _ r l (Nat.lt_succ_self _) h₂
      refine mem_footprint.2 ⟨this.1, ?_, this⟩
      have hs := hc.sameShape.1 r (List.mem_range.2 (mem_footprint.1 h₁).1) (mem_footprint.1 h₁).2.2
      rw [h₂] at hs
      simp only [OptP, kids_nil_iff.2 (mem_footprint.1 h₁).2.1, List.length_nil] at hs
      exact kids_nil_iff.1 (List.eq_nil_of_length_eq_zero hs)
    simp only [Option.getD_some, reduceCtorEq, false_implies, and_true]
    constructor
    · rintro (⟨h, -⟩ | ⟨r', h, hr, hc'⟩)
      · exact absurd hl (dest_empty hw hc hL hI h)
      · have hr' : r' ∈ region S src := mem_footprint.2 ⟨hr.1, hL _ _ h, hr⟩
        have := sourceOf_corr hw hd hr' hc'
        rw [e] at this; cases this; exact h
    · exact fun h => .inr ⟨r, h, (mem_footprint.1 h₁).2.2, h₂⟩
  | none =>
    simp only [Option.getD_none, true_implies]
    constructor
    · rintro (⟨h, hn⟩ | ⟨r', h, hr, hc'⟩)
      · exact ⟨h, fun hl => hn (mem_footprint.1 hl).2.2⟩
      · have := sourceOf_corr hw hd (mem_footprint.2 ⟨hr.1, hL _ _ h, hr⟩) hc'
        rw [e] at this; cases this
    · exact fun ⟨h, hn⟩ => .inl ⟨h, fun hp => hn (mem_footprint.2 ⟨hp.1, hL _ _ h, hp⟩)⟩

/-! ## Several transfers, one after the other (S1 §63; S2 C5) -/

/-- The leaf whose content the transfers `vs`, one after the other, put on the leaf `l`: `l` itself if there is none. -/
def broughtFrom (S : SC) : List (Nat × Nat) → Nat → Nat
  | [], l => l
  | v :: vs, l => (sourceOf S v.1 v.2 (broughtFrom S vs l)).getD (broughtFrom S vs l)

/-- No transfer of the list leaves the leaf without what it had, but by filling it. -/
def Undrained (S : SC) : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | v :: vs, l => Undrained S vs l ∧ (sourceOf S v.1 v.2 (broughtFrom S vs l) = none → broughtFrom S vs l ∉ region S v.1)

theorem broughtFrom_congr {S S' : SC} (hl : S'.P.length = S.P.length) (hp : parentOf S'.P = parentOf S.P) : ∀ (vs : List (Nat × Nat)) (l : Nat), broughtFrom S' vs l = broughtFrom S vs l
  | [], _ => rfl
  | v :: vs, l => by simp only [broughtFrom, broughtFrom_congr hl hp vs l, sourceOf_congr hl hp]

theorem undrained_congr {S S' : SC} (hl : S'.P.length = S.P.length) (hp : parentOf S'.P = parentOf S.P) : ∀ (vs : List (Nat × Nat)) (l : Nat), Undrained S' vs l ↔ Undrained S vs l
  | [], _ => Iff.rfl
  | v :: vs, l => by
    simp only [Undrained, undrained_congr hl hp vs l, broughtFrom_congr hl hp, sourceOf_congr hl hp]
    unfold region; rw [footprint_congr hl hp]

/-- What the inherited correspondence of a launch gives is this origin. -/
theorem carriedFrom_brought {S : SC} : ∀ (vs : List (Nat × Nat)) (l : Nat), (carriedFrom S vs l).getD l = broughtFrom S vs l
  | [], _ => rfl
  | v :: vs, l => by
    have := carriedFrom_brought (S := S) vs l
    simp only [carriedFrom, broughtFrom]
    rw [← this]
    cases carriedFrom S vs l <;> rfl

theorem transfers_held {k : K} {fin : S3} : ∀ {vs : List (Nat × Nat)} {st : Shared}, ValTransfersPre k fin c st.S vs → TransferPreserveAux.KBase st.S → (∀ v ∈ vs, TransferPreserveAux.FrameOwned st.S.P v.2) → (∀ v ∈ vs, HXfer Θ st.S.P v.1 v.2) →
    HeldAtLeaf st.S → StoredInv Θ st → ∀ {x l : Nat}, HeldBy (transfersEff c st.S vs) x l ↔ HeldBy st.S x (broughtFrom st.S vs l) ∧ Undrained st.S vs l
  | [], _, _, _, _, _, _, _, _, _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩
  | v :: vs, st, ⟨hp, hrest⟩, hk, hown, hx, hL, h, x, l => by
    have hc := valTransfer_conveys hp (hown v (.head _))
    have hwv := (TransferPreserveAux.view_facts_base hk hc.live).1
    obtain ⟨h₁, h₂⟩ := storedInv_conveyed (st' := ⟨transferEffC st.S c v.1 v.2, moveContents st.S v.1 v.2 st.V, st.L⟩) hk.2.1 hwv hc (hx v (.head _)) rfl rfl hL h
    have hlen : (transferEffC st.S c v.1 v.2).P.length = st.S.P.length := transfer_len (st.S.view c) v.1 v.2
    have hpar : parentOf (transferEffC st.S c v.1 v.2).P = parentOf st.S.P := transfer_parentOf (st.S.view c) v.1 v.2
    have ih := transfers_held (st := ⟨transferEffC st.S c v.1 v.2, moveContents st.S v.1 v.2 st.V, st.L⟩) hrest (valTransfer_base hk hp (hown v (.head _)))
      (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) (fun w hw => (hx w (.tail _ hw)).congr hlen hpar) h₂ h₁ (x := x) (l := l)
    show HeldBy (transfersEff c (transferEffC st.S c v.1 v.2) vs) x l ↔ _
    rw [ih, conveyed_held hk.2.1 hwv hc hL h.holderInit]
    simp only [broughtFrom, Undrained, broughtFrom_congr hlen hpar, undrained_congr hlen hpar]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₃, h₂⟩, fun ⟨h₁, h₃, h₂⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩

/-! ## One request -/

/-- The transfers of a request, in their order (S1 §63; S2 C5). -/
def Demand.carries (S : SC) : Demand Θ → List (Nat × Nat)
  | .transfer _ src _ dst => [(src, dst)]
  | .launch _ _ vs => boards S vs
  | _ => []

/-- The places where they are: a launch has created the locals of the new frame. -/
def Demand.where_ (S : SC) : Demand Θ → SC
  | .launch _ s _ => Placing S (s.at S.P.length)
  | _ => S

theorem movedFrom_brought {S : SC} (d : Demand Θ) (l : Nat) : (movedFrom S d l).getD l = broughtFrom (d.where_ S) (d.carries S) l := by
  cases d with
  | launch ps s vs => exact carriedFrom_brought _ _
  | _ => rfl

private theorem launched_held (hk : KInvCA st.S) (hL : HeldAtLeaf st.S) (hi : StoredInv Θ st) {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hp : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs))
    (hx : ∀ v ∈ boards st.S vs, HXfer Θ (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2) :
    HeldBy (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)) x l ↔ HeldBy st.S x (broughtFrom (Placing st.S (s.at st.S.P.length)) (boards st.S vs) l) ∧ Undrained (Placing st.S (s.at st.S.P.length)) (boards st.S vs) l := by
  generalize s.at st.S.P.length = ls at hp hx ⊢
  -- the authorities that are yielded are held by a frame
  have yielded : ∀ a ∈ ps, ∀ q, ¬ HeldBy st.S a q := fun a ha q ⟨y, hy, _, _, hh⟩ => by
    have := hp.params a ha
    rw [show st.S.A[a]? = some y from hy] at this
    rw [this.2.1] at hh; cases hh
  have made : ∀ (ps : List Nat), (∀ a ∈ ps, ∀ q, ¬ HeldBy st.S a q) → ∀ {x l}, HeldBy (spawnEff st.S c ps ls) x l ↔ HeldBy st.S x l := by
    intro ps hps x l
    constructor
    · rintro ⟨y, hy, ya, ho, hh⟩
      rcases enter_get (s := st.S.view c) (ps := ps) (ls := ls) hy with ⟨-, y₀, hy₀, rfl⟩ | ⟨-, i, -, rfl⟩
      · split at hh
        · cases hh
        · rename_i hn; simp only [hn, ite_false] at ya ho; exact ⟨y₀, hy₀, ya, ho, hh⟩
      · exact absurd rfl ho
    · rintro ⟨y, hy, ya, ho, hh⟩
      have hn : x ∉ ps := fun h => hps x h l ⟨y, hy, ya, ho, hh⟩
      refine ⟨y, ?_, ya, ho, hh⟩
      show (mapI (fun j y => if j ∈ ps then { y with holder := Holder.frame st.S.nF } else y) 0 st.S.A ++ _)[x]? = _
      rw [List.getElem?_append_left (by rw [length_mapI]; exact lt_of_getElem? hy), getElem?_mapI, hy]
      simp [hn]
  cases hb : boards st.S vs with
  | nil => rw [hb] at hp; exact (made ps yielded).trans ⟨fun h => ⟨h, trivial⟩, And.left⟩
  | cons v l' =>
    rw [hb] at hp hx
    have hp : SpawnValPre Θ.ks.toK st.S c ps ls (v :: l') := hp
    obtain ⟨hb₀, hown⟩ := launch_base hk hp
    have hlive : st.S.Live c := SC.live_of_stk hp.creatorLive
    obtain ⟨h₁, h₂⟩ := storedInv_fresh (st' := ⟨spawnCreate st.S c ls, st.V, st.L⟩) (ps := []) hk hlive hp.localsOK rfl (fun _ => rfl) rfl (fun q => spawn_usable hk hp.creatorLive q) rfl hL hi
    have key := transfers_held (st := ⟨spawnCreate st.S c ls, st.V, st.L⟩) hp.transfers hb₀ hown hx h₂ h₁ (x := x) (l := l)
    have hsame : HeldBy (yieldEff (transfersEff c (spawnCreate st.S c ls) (v :: l')) ps st.S.nF) x l ↔ HeldBy (transfersEff c (spawnCreate st.S c ls) (v :: l')) x l := by
      constructor
      · rintro ⟨y, hy, ya, ho, hh⟩
        have hy : (mapI (TransferPreserveAux.yieldF ps st.S.nF) 0 (transfersEff c (spawnCreate st.S c ls) (v :: l')).A)[x]? = some y := hy
        rw [getElem?_mapI] at hy
        obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
        unfold TransferPreserveAux.yieldF at ya ho hh
        split at hh
        · cases hh
        · rename_i hn; simp only [hn, ite_false] at ya ho; exact ⟨y₀, hy₀, ya, ho, hh⟩
      · intro h
        have hn : x ∉ ps := fun hx' => yielded x hx' _ ((made [] nofun).1 (key.1 h).1)
        obtain ⟨y, hy, ya, ho, hh⟩ := h
        refine ⟨y, ?_, ya, ho, hh⟩
        show (mapI (TransferPreserveAux.yieldF ps st.S.nF) 0 (transfersEff c (spawnCreate st.S c ls) (v :: l')).A)[x]? = _
        rw [getElem?_mapI, hy]
        simp [TransferPreserveAux.yieldF, hn]
    refine hsame.trans (key.trans ?_)
    rw [broughtFrom_congr (S := Placing st.S ls) (S' := spawnCreate st.S c ls) rfl rfl, undrained_congr (S := Placing st.S ls) (S' := spawnCreate st.S c ls) rfl rfl]
    exact and_congr_left fun _ => made [] nofun

/-- **What a leaf stores after a success** (B1.1.5; B3.9.1; S1 §62–§65, §69–§73; S2 C4–C7) was stored where its content comes from, by an authority that the request has not ended by its designation; and the request has not emptied it. -/
theorem succ_held (hk : KInvCA st.S) (hi : ContentInv Θ st) (hs : Succ c d st o w st') (hd : ¬ d.Stores) (h : HeldBy st'.S x l) :
    HeldBy st.S x (broughtFrom (d.where_ st.S) (d.carries st.S) l) ∧ Undrained (d.where_ st.S) (d.carries st.S) l ∧ ¬ d.Frees x := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have same : st'.S.A = st.S.A → HeldBy st.S x l := fun e => by unfold HeldBy at h ⊢; rw [e] at h; exact h
  have plain : HeldBy st.S x l → (∀ x, ¬ d.Frees x) → d.carries st.S = [] → HeldBy st.S x (broughtFrom (d.where_ st.S) (d.carries st.S) l) ∧ Undrained (d.where_ st.S) (d.carries st.S) l ∧ ¬ d.Frees x := fun h h₁ h₂ => by rw [h₂]; exact ⟨h, trivial, h₁ x⟩
  have added : ∀ l' : List Authority, st'.S.A = st.S.A ++ l' → (∀ y ∈ l', y.origin = none ∨ ∀ q, y.holder ≠ .place q) → HeldBy st.S x l := by
    rintro l' e hl'
    obtain ⟨y, hy, ya, ho, hh⟩ := h
    rw [e] at hy
    rcases Nat.lt_or_ge x st.S.A.length with hx | hx
    · rw [List.getElem?_append_left hx] at hy; exact ⟨y, hy, ya, ho, hh⟩
    · rw [List.getElem?_append_right hx] at hy
      rcases hl' y (List.mem_of_getElem? hy) with h | h
      · exact absurd h ho
      · exact absurd hh (h l)
  have released : ∀ a, st'.S = st.S.set (releaseEff (st.S.view c) a) → HeldBy st.S x l ∧ x ≠ a := by
    intro a e
    obtain ⟨y, hy, ya, ho, hh⟩ := h
    cases hx : (st.S.view c).A[a]? with
    | none =>
      rw [e] at hy
      have hy : (releaseEff (st.S.view c) a).A[x]? = some y := hy
      unfold releaseEff at hy; rw [hx] at hy
      exact ⟨⟨y, hy, ya, ho, hh⟩, fun e => by subst e; rw [show (st.S.view c).A[x]? = some y from hy] at hx; cases hx⟩
    | some z =>
      rw [e] at hy
      have hy : (releaseEff (st.S.view c) a).A[x]? = some y := hy
      rw [releaseEff_eq hx] at hy
      have := (set_get (lt_of_getElem? hx)).symm.trans hy
      split at this
      · cases this; cases ya
      · rename_i hne; exact ⟨⟨y, this, ya, ho, hh⟩, fun e => hne e.symm⟩
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, st'.S = enterEffC st.S c ps ls → HeldBy st.S x l := by
    intro ps ls e
    obtain ⟨y, hy, ya, ho, hh⟩ := h
    rw [e] at hy
    rcases enter_get (s := st.S.view c) (ps := ps) (ls := ls) hy with ⟨-, y₀, hy₀, rfl⟩ | ⟨-, i, -, rfl⟩
    · split at hh
      · cases hh
      · rename_i hn; simp only [hn, ite_false] at ya ho; exact ⟨y₀, hy₀, ya, ho, hh⟩
    · exact absurd rfl ho
  have left : st'.S.A = (exitEff (st.S.view c)).A → HeldBy st.S x l := by
    intro e
    obtain ⟨y, hy, ya, ho, hh⟩ := h
    rw [e] at hy
    obtain ⟨z, hz, rfl⟩ := exit_get hy
    refine ⟨z, hz, exitG_active' hz ya, fun hn => ho ?_, (exitG_same _ _ _ _).2.2 ▸ hh⟩
    rcases exitG_origin (s := st.S.view c) (F₀ := (st.S.view c).F.tail) (a := x) (y := z) with h | ⟨-, h, -⟩
    · exact h.trans hn
    · exact absurd hn h
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact plain (same (by rw [hS]; rfl)) (fun _ => id) rfl
  | cas => exact plain (same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))) (fun _ => id) rfl
  | derive a p md | bootDerive a p md => exact plain (added [_] (by rw [hS]; rfl) fun y hy => .inr fun q => by cases List.mem_singleton.1 hy; nofun) (fun _ => id) rfl
  | split a p rs => exact plain (added _ (by rw [hS]; rfl) fun y hy => .inr fun q => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; nofun) (fun _ => id) rfl
  | alloc pr ow s => exact plain (added _ (by rw [hS]; rfl) fun y hy => .inl (by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; rfl)) (fun _ => id) rfl
  | release a => obtain ⟨h₁, h₂⟩ := released a hS; exact ⟨h₁, trivial, h₂⟩
  | install => exact absurd trivial hd
  | transfer a src a' dst =>
    rw [hS] at h
    have hlive := SC.live_of_hasRight hpre.srcRight
    obtain ⟨h₁, h₂⟩ := (conveyed_held hk.1.1.2 (PreservationAux.view_facts hk hlive).1 (transferPre_conveys hpre) hi.heldAtLeaf hi.stored.holderInit).1 h
    exact ⟨h₁, ⟨trivial, h₂⟩, id⟩
  | endV p => rw [hS] at h; exact plain (endV_held h).1 (fun _ => id) rfl
  | free p a =>
    obtain ⟨y, hy, ya, ho, hh⟩ := h
    rw [hS] at hy
    exact plain ⟨y, (EndFree.free_active (s := st.S.view c) hy ya).1, ya, ho, hh⟩ (fun _ => id) rfl
  | bootEnter ps ls => exact plain (entered hS) (fun _ => id) rfl
  | enter ps s => exact plain (entered hS) (fun _ => id) rfl
  | bootExit | exit | finish => exact plain (left (by rw [hS]; rfl)) (fun _ => id) rfl
  | launch ps s vs =>
    rw [hS] at h
    obtain ⟨h₁, h₂⟩ := (launched_held hk hi.heldAtLeaf hi.stored hpre hs.2.1.2.1).1 h
    exact ⟨h₁, h₂, id⟩
  | mutex op =>
    cases op with
    | create m => exact plain (same (by rw [hS]; rfl)) (fun _ => id) rfl
    | recover m => exact plain (same (by rw [hS]; rfl)) (fun _ => id) rfl
    | unlock m g => obtain ⟨h₁, h₂⟩ := released g.1 hS; exact ⟨h₁, trivial, h₂⟩
    | acquire m s =>
      refine plain ?_ (fun _ => id) rfl
      cases hg : guardOf Θ.L st.S m.2 with
      | none => exact same (by rw [hS]; show (match guardOf Θ.L st.S m.2 with | some g => deriveSyncEff st.S c g | none => st.S).A = _; rw [hg])
      | some g => exact added [_] (by rw [hS]; show (match guardOf Θ.L st.S m.2 with | some g => deriveSyncEff st.S c g | none => st.S).A = _; rw [hg]; rfl) fun y hy => .inr fun q => by cases List.mem_singleton.1 hy; nofun

/-- **Conversely, what a leaf stores is kept** (B1.1.5; B6.3.5; S1 §62–§65, §69, §73), or moves with its place, if the storage of the leaf lives after the step and the request neither empties it nor ends the authority by its designation. A request that frees a unit is apart: it ends the authorities through which it is exercised, wherever they are. -/
theorem succ_holds (hk : KInvCA st.S) (hi : ContentInv Θ st) (hs : Succ c d st o w st') (hd : ¬ d.Stores) (hf : ¬ d.Unmakes) (hu : st'.S.flat.Usable l) (hv : ∀ p, d = .endV p → l ∉ region st.S p)
    (h : HeldBy st.S x (broughtFrom (d.where_ st.S) (d.carries st.S) l)) (hn : Undrained (d.where_ st.S) (d.carries st.S) l) (hx : ¬ d.Frees x) : HeldBy st'.S x l := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hL := hi.heldAtLeaf
  have same : st'.S.A = st.S.A → HeldBy st.S x l → HeldBy st'.S x l := fun e h => by unfold HeldBy at h ⊢; rw [e]; exact h
  have added : ∀ l' : List Authority, st'.S.A = st.S.A ++ l' → HeldBy st.S x l → HeldBy st'.S x l := fun l' e ⟨y, hy, h⟩ => ⟨y, by rw [e, List.getElem?_append_left (lt_of_getElem? hy)]; exact hy, h⟩
  have released : ∀ a, st'.S = st.S.set (releaseEff (st.S.view c) a) → x ≠ a → HeldBy st.S x l → HeldBy st'.S x l := by
    rintro a e hne ⟨y, hy, h⟩
    refine ⟨y, ?_, h⟩
    rw [e]; show (releaseEff (st.S.view c) a).A[x]? = _
    cases hz : (st.S.view c).A[a]? with
    | none => unfold releaseEff; rw [hz]; exact hy
    | some z => rw [releaseEff_eq hz]; exact (set_get (lt_of_getElem? hz)).trans (by rw [ite_eq_right fun e => hne e.symm]; exact hy)
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, EnterPreC st.S c ps ls → st'.S = enterEffC st.S c ps ls → HeldBy st.S x l → HeldBy st'.S x l := by
    rintro ps ls hp e ⟨y, hy, ya, ho, hh⟩
    have hn : x ∉ ps := fun hm => by
      have := hp.params x hm
      rw [show (st.S.view c).A[x]? = some y from hy] at this
      rw [this.2.1] at hh; cases hh
    refine ⟨y, ?_, ya, ho, hh⟩
    rw [e]; show (mapI (fun j y => if j ∈ ps then { y with holder := Holder.frame st.S.nF } else y) 0 st.S.A ++ _)[x]? = _
    rw [List.getElem?_append_left (by rw [length_mapI]; exact lt_of_getElem? hy), getElem?_mapI, hy]
    simp [hn]
  -- the frames that survive the end of the current one
  have survive : ∀ {f p : Nat}, ReparentAux.Pop st.S st'.S c f p → ∀ g ∈ st'.S.frames, g ∈ (st.S.view c).F.tail := by
    intro f p hp g hg
    have hnd := hk.1.1.1.nodup
    obtain ⟨h₁, h₂⟩ := (hp.mem_frames hnd).1 hg
    have hlive := hp.cLive
    have hF : (st.S.view c).F = st.S.stk c ++ st.S.frames.filter fun f => decide (f ∉ st.S.stk c) := by simp only [SC.view, hlive, ite_true]
    have hm := (SC.mem_view_F hlive).2 h₁
    rw [hF, hp.stk_c] at hm ⊢
    exact (List.mem_cons.1 hm).resolve_left h₂
  have left : st'.S.A = (exitEff (st.S.view c)).A → st'.S.P = st.S.P → st'.S.dead = st.S.dead → (∀ f ∈ st'.S.frames, f ∈ (st.S.view c).F.tail) →
      (∀ a ∈ List.range st.S.A.length, Survives (st.S.view c) (st.S.view c).F.tail a → (st.S.view c).org a ≠ none → firstSurv (st.S.view c) (st.S.view c).F.tail ((st.S.view c).ancs a) ≠ none) → HeldBy st.S x l → HeldBy st'.S x l := by
    rintro e e₁ e₂ hfr hor ⟨y, hy, ya, ho, hh⟩
    have hus : ({ st.S.view c with F := (st.S.view c).F.tail } : S3).Usable l := by
      have := hu
      generalize hl : l = l' at this
      clear hh hl
      induction this with
      | frame hp hd ho' hF => exact .frame (show st.S.P[_]? = _ from e₁ ▸ hp) (show st.S.dead _ = _ from e₂ ▸ hd) ho' (hfr _ hF)
      | place hp hd ho' _ ih => exact .place (show st.S.P[_]? = _ from e₁ ▸ hp) (show st.S.dead _ = _ from e₂ ▸ hd) ho' ih
    have hsv : Survives (st.S.view c) (st.S.view c).F.tail x := by
      unfold Survives; rw [show (st.S.view c).A[x]? = some y from hy]; exact ⟨ya, by rw [hh]; exact hus⟩
    refine ⟨exitG (st.S.view c) (st.S.view c).F.tail x y, ?_, exitG_surv hy hsv, fun hn => ?_, (exitG_same _ _ _ _).2.2.trans hh⟩
    · rw [e, exit_A_get, show (st.S.view c).A[x]? = some y from hy]; rfl
    · unfold exitG at hn
      simp only [hsv, ite_true] at hn
      cases hoy : y.origin with
      | none => exact ho hoy
      | some z =>
        rw [hoy] at hn
        refine hor x (List.mem_range.2 (lt_of_getElem? hy)) hsv ?_ hn
        show ((st.S.view c).A[x]?).bind (·.origin) ≠ none
        rw [show (st.S.view c).A[x]? = some y from hy]; exact ho
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact same (by rw [hS]; rfl) h
  | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl)) h
  | derive a p md | bootDerive a p md => exact added [_] (by rw [hS]; rfl) h
  | split a p rs => exact added _ (by rw [hS]; rfl) h
  | alloc pr ow s => exact added _ (by rw [hS]; rfl) h
  | release a => exact released a hS hx h
  | install => exact absurd trivial hd
  | free => exact absurd trivial hf
  | transfer a src a' dst =>
    rw [hS]
    have hlive := SC.live_of_hasRight hpre.srcRight
    exact (conveyed_held hk.1.1.2 (PreservationAux.view_facts hk hlive).1 (transferPre_conveys hpre) hL hi.stored.holderInit).2 ⟨h, hn.2⟩
  | endV p =>
    obtain ⟨y, hy, ya, ho, hh⟩ := h
    have hlive := SC.live_of_hasRight hpre.right
    rw [hS] at hu
    have hlu := (endV_usable hlive).1 hu
    have hnp : ¬ partOf st.S.P l p := fun hp => hv p rfl (mem_footprint.2 ⟨hp.1, hL x l ⟨y, hy, ya, ho, hh⟩, hp⟩)
    refine ⟨y, ?_, ya, ho, hh⟩
    rw [hS]; show (cleanup (endUseS (st.S.view c) p)).A[x]? = _
    rw [EndFree.cleanup_get]
    show ((st.S.A.map _)[x]?).map _ = _
    rw [List.getElem?_map, hy]
    have h₁ : ¬ heldIn st.S.P p y.holder := by rw [hh]; exact hnp
    simp only [Option.map_some]
    have h₂ : (if heldIn (st.S.view c).P p y.holder then { y with active := false } else y) = y := ite_eq_right h₁
    rw [h₂, ite_eq_left (by rw [hh]; exact hlu)]
  | bootEnter ps ls => exact entered hpre hS h
  | enter ps s => exact entered hpre hS h
  | bootExit | exit =>
    exact left (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl) (survive (by rw [hS]; exact exitEffC_pop hk.1.1.1.nodup hpre.hasCaller)) hpre.origins h
  | finish =>
    exact left (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl) (survive (by rw [hS]; exact termEffC_pop hk.1.1.1.nodup hpre.initialOnly fun e => by have := hpre.hasParent; rw [e] at this; exact this)) hpre.origins h
  | launch ps s vs => rw [hS]; exact (launched_held hk hL hi.stored hpre hs.2.1.2.1).2 ⟨h, hn⟩
  | mutex op =>
    cases op with
    | create m => exact same (by rw [hS]; rfl) h
    | recover m => exact same (by rw [hS]; rfl) h
    | unlock m g => exact released g.1 hS hx h
    | acquire m s =>
      cases hg : guardOf Θ.L st.S m.2 with
      | none => exact same (by rw [hS]; show (match guardOf Θ.L st.S m.2 with | some g => deriveSyncEff st.S c g | none => st.S).A = _; rw [hg]) h
      | some g => exact added [_] (by rw [hS]; show (match guardOf Θ.L st.S m.2 with | some g => deriveSyncEff st.S c g | none => st.S).A = _; rw [hg]; rfl) h

end

end Ern.ControlFlow
