import Ern.Corpus.ControlFlowLaden

/-!
# Control flow corpus: programs with atomic leaves, read as ordinary ones (test module)

The contents of the state say nothing of an `Atomic` leaf (B1.1.5): its values are those of the events. The tools of the corpus that execute a plan on roles are for ordinary leaves. A state of a program with atomic leaves is read by them with an overlay: contents that are the actual ones on the ordinary leaves, and that give something
to the atomic ones, so that the inherited invariants of the contents hold for the ordinary contracts.

* `Θo F`: the contracts of the witnesses, where the leaves `F` are atomic; `Θo []` are those of the other modules;
* `Overlay`: such contents; `overlay_next`: they exist after each step, whoever makes it, and are the same where nothing has changed;
* `Demand.Dry`, `dry_legal`, `dry_succ`: a request that touches no atomic leaf is legal, and has its effects, as in an ordinary program.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- The contracts of the witnesses, where the leaves `F` are atomic (S2 C35). -/
abbrev Θo (F : List Nat) : Contracts := capΘ F (fun _ _ _ => True) dueF

example : Θo [] = Θf := rfl

section
variable {F : List Nat} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal} {V : Content}

theorem ordinary_iff {l : Nat} : Ordinary (Θo F) l ↔ l ∉ F := by
  constructor
  · rintro ⟨h, -⟩ hl
    refine h ?_
    show Option.map Discipline.cls (if l ∈ F then some (Discipline.atomic 4 4) else none) = _
    rw [ite_eq_left hl]; rfl
  · intro h
    have e : (Θo F).ks.SharedDiscipline l = none := ite_eq_right h
    refine ⟨fun h' => ?_, by rw [e]; nofun⟩
    have h' : Option.map Discipline.cls ((Θo F).ks.SharedDiscipline l) = some 0 := h'
    rw [e] at h'; cases h'

/-- No leaf is `Synchronized`, so no access relies on a named protocol (B1.4.6–8). -/
theorem protocol_free {a : Nat} {ls : List Nat} : ProtocolOK (Θ := Θo F) st c a ls := fun l _ h => by
  have h : (if l ∈ F then some (Discipline.atomic 4 4) else none) = some .synchronized := h
  split at h <;> cases h

/-- The state with other contents, and without library. -/
def _root_.Ern.ControlFlow.Shared.over (s : Shared) (V : Content) : Shared := ⟨s.S, V, ⟨[], []⟩⟩

/-- **The contents `V` are an overlay of the state** (B1.1.5): those of the state on the ordinary leaves; nothing is due on the others; all are valid; and the inherited invariants of ordinary contents hold. -/
structure Overlay (F : List Nat) (s : Shared) (V : Content) : Prop where
  same : ∀ l, l ∉ F → V l = s.V l
  mild : ∀ l ∈ F, V l ≠ some 49
  stored : StoredInv Θf (s.over V)
  valid : ∀ l v, V l = some v → v < 100

/-- An atomic leaf has no content in the state. -/
theorem atomic_silent (h : StoredInv (Θo F) st) {l : Nat} (hl : l ∈ F) : st.V l = none := Classical.byContradiction fun hn => ordinary_iff.1 ((h.vInvO l).1 hn).2.2.2 hl

/-- What a state holds on the leaf `l`: if it has a content for the ordinary contracts, and the authorities that are stored there. -/
def SameHold (S S' : SC) (l : Nat) : Prop := (ContentLeaf Θf S l ↔ ContentLeaf Θf S' l) ∧ ∀ a, HeldBy S a l ↔ HeldBy S' a l

/-- **After any step there is an overlay**, which is the same as before on the atomic leaves where nothing has changed. -/
theorem overlay_next (V : Content) (hv : ∀ l v, V l = some v → v < 100) (hv' : ∀ l v, st'.V l = some v → v < 100) (hs : StoredInv (Θo F) st') : ∃ V', Overlay F st' V' ∧ ∀ st, Overlay F st V → ∀ l ∈ F, SameHold st.S st'.S l → V' l = V l := by
  classical
  let fill : Nat → Option Nat := fun l => if ContentLeaf Θf st'.S l then (if hh : ∃ a, HeldBy st'.S a l then some (Θf.repr hh.choose) else if V l = none ∨ V l = some 49 then some 0 else V l) else none
  have hfill : ∀ l, (fill l ≠ none ↔ ContentLeaf Θf st'.S l) ∧ fill l ≠ some 49 := fun l => by
    dsimp only [fill]
    split
    · rename_i hc
      split
      · rename_i hh; exact ⟨⟨fun _ => hc, fun _ => nofun⟩, fun e => by have : 50 + hh.choose % 50 = 49 := Option.some.inj e; omega⟩
      · split
        · exact ⟨⟨fun _ => hc, fun _ => nofun⟩, nofun⟩
        · rename_i hv; exact ⟨⟨fun _ => hc, fun _ e => hv (.inl e)⟩, fun e => hv (.inr e)⟩
    · rename_i hc; exact ⟨⟨fun h => absurd rfl h, fun h => absurd h hc⟩, nofun⟩
  refine ⟨fun l => if l ∈ F then fill l else st'.V l, ⟨fun l hl => ite_eq_right hl, fun l hl => ?_, ⟨fun l => ?_, fun a l ha hc => ?_, hs.storedUnique, hs.holderInit⟩, fun l v hl => ?_⟩, fun st h l hl hsame => ?_⟩
  · show (if l ∈ F then fill l else st'.V l) ≠ _; rw [ite_eq_left hl]; exact (hfill l).2
  · show (if l ∈ F then fill l else st'.V l) ≠ none ↔ _
    split
    · exact (hfill l).1
    · rename_i hl
      exact (hs.vInvO l).trans ⟨fun ⟨h₁, h₂, h₃, _⟩ => ⟨h₁, h₂, h₃, ordinaryF l⟩, fun ⟨h₁, h₂, h₃, _⟩ => ⟨h₁, h₂, h₃, ordinary_iff.2 hl⟩⟩
  · show (if l ∈ F then fill l else st'.V l) = _
    split
    · dsimp only [fill]
      have hh : ∃ a, HeldBy st'.S a l := ⟨a, ha⟩
      have hc : ContentLeaf Θf st'.S l := hc
      rw [ite_eq_left hc, dite_eq_left hh, hs.storedUnique _ a l hh.choose_spec ha]
    · rename_i hl
      obtain ⟨h₁, h₂, h₃, -⟩ := hc
      exact hs.storedRepr a l ha ⟨h₁, h₂, h₃, ordinary_iff.2 hl⟩
  · have hl : (if l ∈ F then fill l else st'.V l) = some v := hl
    split at hl
    · dsimp only [fill] at hl
      split at hl
      · split at hl
        · have : 50 + _ % 50 = v := Option.some.inj hl; omega
        · split at hl
          · cases hl; omega
          · exact hv l v hl
      · cases hl
    · exact hv' l v hl
  · show (if l ∈ F then fill l else st'.V l) = _; rw [ite_eq_left hl]
    dsimp only [fill]
    by_cases hc : ContentLeaf Θf st.S l
    · rw [ite_eq_left (hsame.1.1 hc)]
      split
      · rename_i hh; exact (h.stored.storedRepr _ l ((hsame.2 _).2 hh.choose_spec) hc).symm
      · have hv : V l ≠ none := (h.stored.vInvO l).2 hc
        exact ite_eq_right fun h' => h'.elim hv (h.mild l hl)
    · rw [ite_eq_right fun h' => hc (hsame.1.2 h')]
      exact (Classical.byContradiction fun hv => hc ((h.stored.vInvO l).1 hv)).symm

/-! ## The requests that touch no atomic leaf -/

/-- The same request, for the ordinary contracts. -/
def _root_.Ern.ControlFlow.Demand.down : Demand (Θo F) → Demand Θf
  | .value τ v => .value τ v
  | .pure f vs => .pure f vs
  | .readV a p => .readV a p
  | .follow a p s => .follow a p s
  | .write a p vs => .write a p vs
  | .endV p => .endV p
  | .observe a p ord => .observe a p ord
  | .store a p ord vs => .store a p ord vs
  | .rmw a p ord f vs => .rmw a p ord f vs
  | .cas a p s f q e n => .cas a p s f q e n
  | .join d => .join d
  | .derive a p m => .derive a p m
  | .release a => .release a
  | .split a p rs => .split a p rs
  | .transfer a x b y => .transfer a x b y
  | .depend a q x => .depend a q x
  | .install x a p => .install x a p
  | .pin a p => .pin a p
  | .unpin a p o => .unpin a p o
  | .alloc p q s => .alloc p q s
  | .free p a => .free p a
  | .bootDerive x rg m => .bootDerive x rg m
  | .bootEnter ps ls => .bootEnter ps ls
  | .bootExit => .bootExit
  | .enter ps s => .enter ps s
  | .exit => .exit
  | .launch ps s vs => .launch ps s vs
  | .finish => .finish
  | .mutex op => .mutex op

/-- The request touches no atomic leaf: what it reads, writes or moves is ordinary; a creation moves leaves that move alone. The first write of an atomic leaf, by the one who has it alone, is allowed: it leaves nothing due (S2 C35). The atomic operations, the synchronizations and the requests that these tools do not use are left out. -/
def _root_.Ern.ControlFlow.Demand.Dry (F : List Nat) (st : Shared) (c : Nat) : Demand (Θo F) → Prop
  | .readV _ p | .follow _ p _ => ∀ l ∈ region st.S p, l ∉ F
  | .write _ p vs => (∀ l ∈ region st.S p, l ∉ F) ∨ 49 ∉ vs
  | .transfer _ x _ y => ∀ l ∈ region st.S x, l ∉ F ∧ ∀ l' ∈ corr st.S.P x y l, l' ∉ F
  | .install _ _ p => p ∉ F
  | .launch _ s vs => ((∀ v ∈ vs, ∀ l ∈ region st.S v.2.1, l ∉ F) ∧ ∀ l ∈ F, l < st.S.P.length) ∧ (∀ v ∈ boards st.S vs, v.1 ∉ F) ∧ (∀ v ∈ boards st.S vs, HXfer Θf (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2 → HXfer (Θo F) (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2) ∧
      (∀ V, carryContents c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs) V = loadV (boards st.S vs) V) ∧ Covered (Θo F) st.S (.launch [] s vs)
  | .pure _ _ | .derive _ _ _ | .split _ _ _ | .release _ | .depend _ _ _ | .bootDerive _ _ _ | .bootEnter _ _ | .bootExit | .exit | .finish | .join _ | .enter _ _ => True
  | _ => False

variable {d : Demand (Θo F)}

section
variable {k k' : K} {S : SC} {x y : Nat} (hp : ∀ l, k'.Pinned l → k.Pinned l) (hj : ∀ r r', k.DeclaredDisjoint r r' → k'.DeclaredDisjoint r r')

include hp in
theorem transferPre_same (h : TransferPreC k S c x y) : TransferPreC k' S c x y := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, fun l hl => ⟨fun h => (h₁₀ l hl).1 (hp l h), (h₁₀ l hl).2⟩, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩

include hp in
theorem exitPre_same (h : ExitPreC k S c) : ExitPreC k' S c :=
  ⟨h.hasCaller, h.anchors, h.origins, fun q hq hu hn l hl => ⟨(h.notPinned q hq hu hn l hl).1, fun h' => (h.notPinned q hq hu hn l hl).2 (hp l h')⟩, h.anchorOrderHeld⟩

include hp in
theorem termPre_same (h : TermPre k S c) : TermPre k' S c :=
  ⟨h.nonInitial, h.initialOnly, h.hasParent, h.anchors, h.origins, fun q hq hu hn l hl => ⟨(h.notPinned q hq hu hn l hl).1, fun h' => (h.notPinned q hq hu hn l hl).2 (hp l h')⟩, h.anchorOrderHeld⟩

include hj in
theorem splitPre_same {s : S3} {rs : List (List Nat)} (h : SplitPre k s x rs) : SplitPre k' s x rs :=
  ⟨h.active, h.exercisable, h.modifyOn, h.within, h.disjoint.imp fun h => h.imp id (hj _ _), h.notDistributed⟩

include hp in
theorem transfersPre_same {fin : S3} : ∀ {vs : List (Nat × Nat)} {t : SC}, ValTransfersPre k fin c t vs → ValTransfersPre k' fin c t vs
  | [], _, _ => trivial
  | _ :: _, _, ⟨h, h'⟩ => ⟨⟨h.srcUsable, h.dstUsable, h.srcRight, h.sameShape, h.srcInit, h.dstUninit, h.disjoint, h.noOutsideDerived, fun l hl => ⟨fun h' => (h.notPinned l hl).1 (hp l h'), (h.notPinned l hl).2⟩, h.depsValid, h.noSelfLock⟩, transfersPre_same h'⟩

include hp in
theorem launchPre_same {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)} (h : LaunchPre k S c ps ls vs) : LaunchPre k' S c ps ls vs := by
  cases vs with
  | nil => exact h
  | cons v vs =>
    have h : SpawnValPre k S c ps ls (v :: vs) := h
    exact ⟨h.creatorLive, h.params, h.localsOK, h.freshDst, transfersPre_same hp h.transfers, h.paramsApart, h.paramsAtYield, h.anchorOrder, h.dstUsableAfter, h.originHidden, h.anchorOrderHeld⟩

end

/-- The kernel asks for the same (B1.1.6): its contract names the atomic leaves for the atomic operations only. -/
theorem dry_kpre (hd : d.Dry F st c) : KPre c d.down (st.over V) ↔ KPre c d st := by
  cases d with
  | transfer a x b y => exact ⟨transferPre_same fun _ h => h, transferPre_same fun _ h => h⟩
  | bootExit | exit => exact ⟨exitPre_same fun _ h => h, exitPre_same fun _ h => h⟩
  | finish => exact ⟨termPre_same fun _ h => h, termPre_same fun _ h => h⟩
  | split => exact ⟨splitPre_same (k := Θf.ks.toK) (k' := (Θo F).ks.toK) fun _ _ h => h, splitPre_same (k := (Θo F).ks.toK) (k' := Θf.ks.toK) fun _ _ h => h⟩
  | launch ps s vs => exact ⟨launchPre_same (k := Θf.ks.toK) (k' := (Θo F).ks.toK) fun _ h => h, launchPre_same (k := (Θo F).ks.toK) (k' := Θf.ks.toK) fun _ h => h⟩
  | readV | follow | write | install | pure | derive | release | depend | bootDerive | bootEnter | join | enter => exact .rfl
  | _ => exact hd.elim

theorem assoc_key {l v : Nat} : ∀ {ls vs : List Nat}, assoc ls vs l = some v → l ∈ ls
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: ls, y :: vs, h => by
    unfold assoc at h
    split at h
    · rename_i e; exact e ▸ .head _
    · exact .tail _ (assoc_key h)

/-- Such a request transfers ordinary leaves only (B8.3): it observes no value. -/
theorem dry_relayed (hd : d.Dry F st c) : d.relayed st.S = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
  cases d with
  | transfer a x b y => exact relayed_unfollowed hl (ordinary_iff.2 (hd l (List.mem_filter.1 hl).1).1)
  | launch ps s vs => obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 hl; exact relayed_unfollowed hl (ordinary_iff.2 (hd.1.1 v hv l (List.mem_filter.1 h).1))
  | _ => cases hl

theorem down_relayed (S : SC) : d.down.relayed S = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => relayed_unfollowed hl (ordinaryF l)

theorem dry_shape (hd : d.Dry F st c) : Shape st.S d.down o ↔ Shape st.S d o := by
  cases d with
  | transfer a x b y => exact iff_of_eq (congrArg (Relays · o) ((down_relayed (d := (.transfer a x b y : Demand (Θo F))) st.S).trans (dry_relayed hd).symm))
  | launch ps s vs => exact iff_of_eq (congrArg (Relays · o) ((down_relayed (d := (.launch ps s vs : Demand (Θo F))) st.S).trans (dry_relayed hd).symm))
  | _ => cases o <;> exact .rfl

theorem dry_effS (hd : d.Dry F st c) : effS st.S c d.down o = effS st.S c d o ∧ result st.S d.down o = result st.S d o := by
  cases d <;> first | exact hd.elim | exact ⟨rfl, rfl⟩ | (cases o <;> exact ⟨rfl, rfl⟩)

theorem dry_effL (hd : d.Dry F st c) : effL st d = st.L := by cases d <;> first | rfl | exact hd.elim

theorem dry_fails (hd : d.Dry F st c) : ¬ Fails c d st ∧ ¬ Fails c d.down (st.over V) := by cases d <;> first | exact ⟨id, id⟩ | exact hd.elim

theorem dry_enabled (hd : d.Dry F st c) : Enabled d.down (st.over V) ↔ Enabled d st := by cases d <;> first | exact .rfl | exact hd.elim

/-- **The effects on the contents are the same on the ordinary leaves** (B1.4.5), and nothing becomes due on the atomic ones. -/
theorem dry_effV (hd : d.Dry F st c) (hV : ∀ l, l ∉ F → V l = st.V l) (l : Nat) : (l ∉ F → effV st.S c V d.down o l = effV st.S c st.V d o l) ∧ (l ∈ F → V l ≠ some 49 → effV st.S c V d.down o l ≠ some 49) := by
  have set : ∀ {ls vs : List Nat}, (∀ l ∈ ls, l ∉ F) ∨ 49 ∉ vs → (l ∉ F → setContents Θf V ls vs l = setContents (Θo F) st.V ls vs l) ∧ (l ∈ F → V l ≠ some 49 → setContents Θf V ls vs l ≠ some 49) := fun {ls vs} hls => by
    unfold setContents
    rw [ite_eq_left (ordinaryF l)]
    refine ⟨fun hl => ?_, fun hl hv => ?_⟩
    · rw [ite_eq_left (ordinary_iff.2 hl), hV l hl]
    · cases h : assoc ls vs l with
      | none => exact hv
      | some v =>
        rcases hls with hls | hls
        · exact absurd hl (hls l (assoc_key h))
        · exact fun e => hls (Option.some.inj e ▸ assoc_mem h)
  have drop : ∀ {S' : SC} {ls : List Nat}, (l ∉ F → dropContents st.S S' ls V l = dropContents st.S S' ls st.V l) ∧ (l ∈ F → V l ≠ some 49 → dropContents st.S S' ls V l ≠ some 49) := fun {S' ls} => by
    unfold dropContents
    split
    · exact ⟨fun _ => rfl, fun _ _ => nofun⟩
    · exact ⟨hV l, fun _ h => h⟩
  cases d with
  | write a p vs => exact set hd
  | install x a p => exact set (.inl fun l hl => by cases List.mem_singleton.1 hl; exact hd)
  | bootExit | exit | finish => exact drop
  | transfer a x b y =>
    show (l ∉ F → moveContents st.S x y V l = moveContents st.S x y st.V l) ∧ (l ∈ F → V l ≠ some 49 → moveContents st.S x y V l ≠ some 49)
    unfold moveContents
    cases h : sourceOf st.S x y l with
    | some l₀ =>
      obtain ⟨h₁, h₂⟩ := sourceOf_some h
      exact ⟨fun _ => hV l₀ (hd l₀ h₁).1, fun hl => absurd hl ((hd l₀ h₁).2 l h₂)⟩
    | none =>
      dsimp only
      split
      · exact ⟨fun _ => rfl, fun _ _ => nofun⟩
      · exact ⟨hV l, fun _ h => h⟩
  | launch ps s vs =>
    obtain ⟨⟨h₁, h₂⟩, h₃, -, h₄, -⟩ := hd
    show (l ∉ F → carryContents c _ (boards st.S vs) V l = carryContents c _ (boards st.S vs) st.V l) ∧ (l ∈ F → V l ≠ some 49 → carryContents c _ (boards st.S vs) V l ≠ some 49)
    rw [h₄, h₄]
    unfold loadV
    cases h : (boards st.S vs).find? fun v => decide (v.2 = l) with
    | some v =>
      have hm := List.mem_of_find?_eq_some h
      have he : v.2 = l := by simpa using List.find?_some h
      obtain ⟨u, -, rfl⟩ := List.mem_map.1 hm
      exact ⟨fun _ => hV _ (h₃ _ hm), fun hl => by have := h₂ l hl; have he : st.S.P.length + u.2.2 = l := he; omega⟩
    | none =>
      dsimp only
      split
      · exact ⟨fun _ => rfl, fun _ _ => nofun⟩
      · exact ⟨hV l, fun _ h => h⟩
  | readV | follow | pure | derive | split | release | depend | bootDerive | bootEnter | join | enter => exact ⟨hV l, fun _ h => h⟩
  | _ => exact hd.elim

/-- **A request that touches no atomic leaf is legal in the program if it is legal in the ordinary reading** (B1.1.6; B1.2): the state has no library entry, or the request is a step of its safe abstraction. -/
theorem dry_legal (hd : d.Dry F st c) (hV : Overlay F st V) (hs : StoredInv (Θo F) st) (he : Encap c d st) (h : Legal c d.down (st.over V)) : Legal c d st := by
  refine ⟨(dry_kpre hd).1 h.1, he, ?_⟩
  obtain ⟨-, -, h⟩ := h
  have ends : ∀ {d : Demand (Θo F)} {k : Boundary}, (∀ q, Ended st.S c d q → Ended st.S c d.down q) → EndsOK c d.down (st.over V) k → EndsOK c d st k := fun {d k} hq h q hq' he' => by
    have h : dueF ⟨c, st.over V⟩ (partAt (st.over V) q) k := h q hq' (hq q he')
    show dueF ⟨c, st⟩ (partAt st q) k
    have key : (∀ x ∈ ((region st.S q).map fun l => (l, V l)).map (·.2), x ≠ some 49) → ∀ x ∈ ((region st.S q).map fun l => (l, st.V l)).map (·.2), x ≠ some 49 := fun h x hx e => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      by_cases hF : l ∈ F
      · rw [show st.V l = none from atomic_silent hs hF] at e; cases e
      · exact h _ (List.mem_map.2 ⟨(l, V l), List.mem_map.2 ⟨l, hl, rfl⟩, rfl⟩) (by rw [hV.same l hF]; exact e)
    cases k <;> first | trivial | exact key h
  cases d with
  | pure | derive | split => exact h
  | readV a p | follow a p s =>
    obtain ⟨h₁, -, -, h₄⟩ := h
    exact ⟨h₁, protocol_free, fun l hl ha => absurd ha (ordinary_iff.2 (hd l hl)).1, fun l hl _ => by have := h₄ l hl (ordinaryF l); rwa [show (st.over V).V l = st.V l from hV.same l (hd l hl)] at this⟩
  | write a p vs =>
    obtain ⟨h₁, -, h₃, h₄, h₅⟩ := h
    exact ⟨h₁, protocol_free, h₃, h₄, fun l hl _ => h₅ l hl (ordinaryF l)⟩
  | install x a p => exact ⟨protocol_free, fun _ => h.2 (ordinaryF p)⟩
  | transfer a x b y =>
    refine ⟨fun l hl => ?_, protocol_free, protocol_free⟩
    cases hc : corr st.S.P x y l with
    | none => trivial
    | some l' => exact ⟨⟨fun hn => absurd (ordinary_iff.2 (hd l hl).1) hn, fun hn => absurd (ordinary_iff.2 ((hd l hl).2 l' hc)) hn⟩, rfl⟩
  | release a =>
    show dueF ⟨c, st⟩ (carrier st a) (.release a)
    unfold carrier; split <;> trivial
  | bootExit | exit | finish => exact ends (fun _ h => h) h
  | launch ps s vs => exact ⟨fun v hv => hd.2.2.1 v hv (h.1 v hv), fun v _ => protocol_free⟩
  | depend a q x => exact h
  | bootDerive | bootEnter | join | enter => trivial
  | _ => exact hd.elim

/-- **Its success is one of the ordinary reading**, on overlays (B1.4). -/
theorem dry_succ (hd : d.Dry F st c) (hV : Overlay F st V) (hw : ∀ a p vs, d = .write a p vs → Contract c d.down (st.over V)) (hs : Succ c d st o w st') : Succ c d.down (st.over V) o w (st'.over (effV st.S c V d.down o)) := by
  obtain ⟨hk, he, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hk' : KPre c d.down (st.over V) := (dry_kpre hd).2 hk
  refine ⟨(dry_shape hd).2 hs.1, ⟨encap_of_no_entry rfl hk', ?_⟩, ?_, rfl, ?_, by rw [hs.2.2.2.2.2]; exact (dry_effS hd).2.symm⟩
  · obtain ⟨-, -, h⟩ := hs.legal
    have ends : ∀ {d : Demand (Θo F)} {k : Boundary}, (∀ q, Ended st.S c d.down q → Ended st.S c d q) → EndsOK c d st k → EndsOK c d.down (st.over V) k := fun {d k} hq h q hq' he' => by
      have h : dueF ⟨c, st⟩ (partAt st q) k := h q hq' (hq q he')
      show dueF ⟨c, st.over V⟩ (partAt (st.over V) q) k
      have key : (∀ x ∈ ((region st.S q).map fun l => (l, st.V l)).map (·.2), x ≠ some 49) → ∀ x ∈ ((region st.S q).map fun l => (l, V l)).map (·.2), x ≠ some 49 := fun h x hx e => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
        by_cases hF : l ∈ F
        · exact hV.mild l hF e
        · exact h _ (List.mem_map.2 ⟨(l, st.V l), List.mem_map.2 ⟨l, hl, rfl⟩, rfl⟩) (by rw [← hV.same l hF]; exact e)
      cases k <;> first | trivial | exact key h
    have free : ∀ {st : Shared} {a : Nat} {ls : List Nat}, ProtocolOK (Θ := Θf) st c a ls := fun l _ h => absurd h (unsyncedF l)
    cases d with
    | pure | derive | split => exact h
    | readV a p | follow a p s =>
      obtain ⟨h₁, -, -, h₄⟩ := h
      exact ⟨h₁, free, fun l _ ha => absurd ha (ordinaryF l).1, fun l hl _ => by rw [show (st.over V).V l = st.V l from hV.same l (hd l hl)]; exact h₄ l hl (ordinary_iff.2 (hd l hl))⟩
    | write a p vs => exact (hw a p vs rfl).2
    | install x a p => exact ⟨free, fun _ => h.2 (ordinary_iff.2 hd)⟩
    | transfer a x b y =>
      refine ⟨fun l hl => ?_, free, free⟩
      show OptP (corr st.S.P x y l) _ _
      cases hc : corr st.S.P x y l with
      | none => trivial
      | some l' => exact ⟨⟨fun hn => absurd (ordinaryF l) hn, fun hn => absurd (ordinaryF l') hn⟩, rfl⟩
    | release a =>
      show dueF ⟨c, st.over V⟩ (carrier (st.over V) a) (.release a)
      unfold carrier; split <;> trivial
    | bootExit | exit | finish => exact ends (fun _ h => h) h
    | launch ps s vs =>
      refine ⟨fun v _ l _ => ?_, fun v _ => free⟩
      show OptP (corr (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2 l) _ _
      cases hc : corr (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2 l with
      | none => trivial
      | some l' => exact ⟨⟨fun hn => absurd (ordinaryF l) hn, fun hn => absurd (ordinaryF l') hn⟩, rfl⟩
    | depend a q x => exact h
    | bootDerive | bootEnter | join | enter => trivial
    | _ => exact hd.elim
  · have := (((kout_agrees (st := st.over V) ((dry_shape hd).2 hs.1) ((dry_enabled (V := V) hd).2 he)).1 hk' (dry_fails hd).2) (.ok st'.S)).2
    refine this ?_
    rw [hS]; exact congrArg _ (dry_effS hd).1.symm
  · show _ = effL (st.over V) d.down
    cases d <;> first | rfl | exact hd.elim

/-- Such a request passes the coverage check (B3.9.1): it gives no content to an `Atomic` leaf. -/
theorem dry_covered (hd : d.Dry F st c) (hl : Legal c d st) : Covered (Θo F) st.S d := by
  cases d with
  | install x a p => exact ordinary_iff.2 hd
  | transfer a x b y =>
    intro l hl'
    refine ordinary_iff.2 ?_
    rcases List.mem_append.1 hl' with h | h
    · exact (hd l h).1
    · have hp : TransferPreC (Θo F).ks.toK st.S c x y := hl.1
      obtain ⟨l₀, hm⟩ := Refinement.corr_leaf_back (s3 := st.S.flat) hp.sameShape h
      obtain ⟨h₁, h₂⟩ := Refinement.mem_transferPairs.1 hm
      exact (hd l₀ h₁).2 l h₂
  | launch ps s vs => exact hd.2.2.2.2
  | readV | follow | write | pure | derive | split | release | depend | bootDerive | bootEnter | bootExit | exit | finish | join | enter => trivial
  | _ => exact hd.elim

/-- **Each content of the state stays a valid one through each step** (B1.1.5; B3.9.1): what a write or a store of an authority puts there is valid, and a move keeps what it carries. -/
theorem valid_succ (hs : Succ c d st o w st') (h : ∀ l v, st.V l = some v → v < 100) : ∀ l v, st'.V l = some v → v < 100 := by
  have hc := hs.2.1
  rw [hs.2.2.2.1]
  have set : ∀ {V : Content} {ls vs : List Nat}, (∀ l v, V l = some v → v < 100) → (∀ l ∈ ls, ∀ v, assoc ls vs l = some v → v < 100) → ∀ l v, setContents (Θo F) V ls vs l = some v → v < 100 := fun {V ls vs} hV hv l v e => by
    unfold setContents at e
    split at e
    · cases ha : assoc ls vs l with
      | none => rw [ha] at e; exact hV l v e
      | some u => rw [ha] at e; cases e; exact hv l (assoc_key ha) _ ha
    · exact hV l v e
  have drop : ∀ {S' : SC} {ls : List Nat}, ∀ l v, dropContents st.S S' ls st.V l = some v → v < 100 := fun {S' ls} l v e => by
    unfold dropContents at e
    split at e
    · cases e
    · exact h l v e
  have move : ∀ {S : SC} {x y : Nat} {V : Content}, (∀ l v, V l = some v → v < 100) → ∀ l v, moveContents S x y V l = some v → v < 100 := fun {S x y V} hV l v e => by
    unfold moveContents at e
    split at e
    · exact hV _ v e
    · split at e
      · cases e
      · exact hV l v e
  cases d with
  | write a p vs => exact set h fun l hl v e => hc.2.2.2.2.1 l hl v e
  | store a p ord vs => exact set h fun l hl v e => hc.2.2.2.2.1 l hl v e
  | install x a p =>
    refine set h fun l hl v e => ?_
    have : v ∈ [50 + x % 50] := assoc_mem e
    rw [List.mem_singleton.1 this]; omega
  | transfer a x b y => exact move h
  | endV | free | bootExit | exit | finish => exact drop
  | launch ps s vs =>
    have : ∀ (vs : List (Nat × Nat)) (S : SC) (V : Content), (∀ l v, V l = some v → v < 100) → ∀ l v, carryContents c S vs V l = some v → v < 100 := fun vs => by
      induction vs with
      | nil => exact fun _ _ h => h
      | cons v vs ih => exact fun S V h => ih _ _ (move h)
    exact this _ _ _ h
  | _ => exact h

/-- The same, with the overlay of the next state. -/
theorem dry_step (hd : d.Dry F st c) (hV : Overlay F st V) (hw : ∀ a p vs, d = .write a p vs → Contract c d.down (st.over V)) (hk : KInvCA st.S) (hat : HeldAtLeaf st.S) (hs : Succ c d st o w st') : ∃ V', Overlay F st' V' ∧ Succ c d.down (st.over V) o w (st'.over V') ∧ st'.L = st.L := by
  have h := dry_succ hd hV hw hs
  refine ⟨_, ⟨fun l hl => ?_, fun l hl => ?_, (storedInv_preserved (st := st.over V) hk hat hV.stored h).1, fun l v => valid_succ (F := []) h hV.valid l v⟩, h, hs.2.2.2.2.1.trans (dry_effL hd)⟩
  · rw [hs.2.2.2.1]; exact (dry_effV hd hV.same l).1 hl
  · exact (dry_effV (o := o) hd hV.same l).2 hl (hV.mild l hl)

/-- The inherited invariants of the contents, valid contents, and no library entry. -/
structure Sane (Φ : List Nat) (s : Shared) : Prop where
  stored : StoredInv (Θo Φ) s
  held : HeldAtLeaf s.S
  lib : s.L = ⟨[], []⟩
  valid : ∀ l v, s.V l = some v → v < 100

theorem Sane.next (h : Sane F st) (hk : KInvCA st.S) (hs : Succ c d st o w st') (hL : st'.L = ⟨[], []⟩) : Sane F st' :=
  let ⟨h₁, h₂⟩ := storedInv_preserved hk h.held h.stored hs
  ⟨h₁, h₂, hL, valid_succ hs h.valid⟩

/-- An admissible observation is one of the ordinary reading (B1.4.6–8). -/
theorem dry_adm {m : Mach} (hd : d.Dry F st c) (hV : Overlay F st V) (h : Adm m d st o) : Adm m d.down (st.over V) o := by
  refine ⟨(dry_shape hd).2 h.1, ?_⟩
  obtain ⟨-, h⟩ := h
  cases d with
  | readV a p | follow a p s =>
    cases o with
    | content vs => exact fun l hl => ⟨fun _ => by rw [show (st.over V).V l = st.V l from hV.same l (hd l hl)]; exact (h l hl).1 (ordinary_iff.2 (hd l hl)), fun hn => absurd (ordinaryF l) hn⟩
    | _ => trivial
  | _ => first | exact hd.elim | (cases o <;> trivial)

end

/-! ## A pattern that the other contexts leave (B7.1; B7.2) -/

section
variable {p : Pat} {α π κ : Nat → Nat} {s s' : Shared} {a b c m : Nat} {o : Obs} {w : Edge × Option LVal} {L Y : List Nat} {E : Nat → Bool}

/-- No leaf is `Confined` for these contracts. -/
theorem confined_free {F : List Nat} (s : Shared) : ConfinedOnce (Θo F).ks s := fun l h => by
  have h : (if l ∈ F then some (Discipline.atomic 4 4) else none) = some .confined := h
  split at h <;> cases h

/-- The authorities that a place of the pattern holds in the state are the roles that it holds. -/
theorem Fit.held {p : Pat} {α π : Nat → Nat} {S : SC} {c k x : Nat} (h : Fit p α π S c) (hk : k < p.P.length) : HeldBy S x (π k) ↔ ∃ (i : Nat) (y : Authority), p.Inner i ∧ p.A[i]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ y.holder = .place k ∧ α i = x := by
  constructor
  · rintro ⟨z, hz, za, zo, zh⟩
    have hin : ∃ i, p.Inner i ∧ x = α i := Classical.byContradiction fun hn => (h.shut x z hz za fun i hi e => hn ⟨i, hi, e⟩).2.2 k hk zh
    obtain ⟨i, hi, rfl⟩ := hin
    obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
    obtain ⟨z', hz', hza, hr⟩ := h.row i y hi.1 hy
    cases hz.symm.trans hz'
    obtain ⟨-, h₂, h₃, h₄, -⟩ := hr (hza.symm.trans za)
    refine ⟨i, y, hi, hy, hza.symm.trans za, fun e => zo (by rw [h₂, e]; rfl), ?_, rfl⟩
    cases hh : y.holder with
    | frame n =>
      rcases h₃ n hh with rfl | ⟨-, f, e⟩
      · rw [hh, zh] at h₄; cases (show Holder.place (π k) = .frame _ from h₄)
      · rw [zh] at e; cases e
    | place t =>
      rw [hh, zh] at h₄
      exact congrArg _ (h.injP t (h.holders i t y hi.1 hy hh) k hk (Holder.place.inj h₄).symm)
  · rintro ⟨i, y, hi, hy, ya, yo, yh, rfl⟩
    obtain ⟨z, hz, hza, hr⟩ := h.row i y hi.1 hy
    obtain ⟨-, h₂, -, h₄, -⟩ := hr ya
    refine ⟨z, hz, hza.trans ya, fun e => yo ?_, ?_⟩
    · rw [h₂] at e; exact Option.map_eq_none_iff.1 e
    · rw [yh] at h₄; exact h₄

/-- A place of the current frame is usable in the state exactly if it is in the pattern. -/
theorem Fit.usable_home {p : Pat} {α π : Nat → Nat} {S : SC} {c k : Nat} (h : Fit p α π S c) (hl : (S.view c).top ∈ S.frames) (hp : p.s.pframe k = some 1) : S.flat.Usable (π k) ↔ p.s.Usable k := by
  refine ⟨fun hu => ?_, h.usable hl⟩
  generalize hq : π k = q at hu
  induction hu generalizing k with
  | @frame q n pl hP hd ho hn =>
    subst hq
    cases hk : p.P[k]? with
    | none => rcases pframe_iff.1 hp with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> · rw [show p.P[k]? = _ from h₁] at hk; cases hk
    | some r =>
      obtain ⟨z, hz, -, hi, hdd, -⟩ := h.spot k r hk
      cases (show S.P[π k]? = some pl from hP).symm.trans hz
      cases hr : r.owner with
      | place t => rw [hr, ho] at hi; cases (show Holder.frame _ = .place _ from hi)
      | frame m =>
        have : m = 1 := by
          have := pframe_iff.2 (.frame (s := p.s) hk hr); rw [hp] at this; exact (Option.some.inj this).symm
        subst this
        exact .frame hk (hdd.symm.trans hd) hr (.head _)
  | @place q o pl hP hd ho _ ih =>
    subst hq
    cases hk : p.P[k]? with
    | none => rcases pframe_iff.1 hp with ⟨h₁, -⟩ | ⟨h₁, -⟩ <;> · rw [show p.P[k]? = _ from h₁] at hk; cases hk
    | some r =>
      obtain ⟨z, hz, -, hi, hdd, -⟩ := h.spot k r hk
      cases (show S.P[π k]? = some pl from hP).symm.trans hz
      cases hr : r.owner with
      | frame m =>
        have : m = 1 := by
          have := pframe_iff.2 (.frame (s := p.s) hk hr); rw [hp] at this; exact (Option.some.inj this).symm
        subst this
        rw [hr, ho] at hi; cases (show Holder.place _ = .frame _ from hi)
      | place t =>
        rw [hr, ho] at hi
        refine .place hk (hdd.symm.trans hd) hr (ih ?_ (Holder.place.inj hi).symm)
        rcases pframe_iff.1 hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
        · cases hk.symm.trans h₁; rw [hr] at h₂; cases h₂
        · cases hk.symm.trans h₁; rw [hr] at h₂; cases h₂; exact pframe_iff.2 h₃

/-- **A settled pattern goes through each step of another context** that touches its own things only (B7.1; B7.2.2): the step can be one of the context that has yielded roles to this one, or of one that has received some. -/
theorem Among.step {F : List Nat} {V V' : Content} {d : Demand (Θo F)} (h : Among p α π κ (s.over V) c) (hV : Overlay F s V) (hV' : Overlay F s' V') (hsame : ∀ l ∈ F, SameHold s.S s'.S l → V' l = V l) (hst : StoredInv (Θo F) s ∧ StoredInv (Θo F) s') (hat : HeldAtLeaf s'.S) (hL₀ : s.L = ⟨[], []⟩)
    (hflag : ∀ k < p.P.length, p.s.pframe k ≠ some 1 → ∀ t ∈ footprint p.P k, π t ∈ F → p.s.I t = .init) (hp : p.settled m) (hs : Succ b d s o w s') (hbc : c ≠ b) (hac : c ≠ a) (hi' : IdsBound s'.S) (ha : Aside a L Y s s') (hL : ∀ k < p.P.length, π k ∈ L → p.s.pframe k = some 1 ∨ p.nest = true → p.s.I k = .init)
    (hY : ∀ (i : Nat) (y : Authority) (n : Nat), p.ext ≤ i → p.A[i]? = some y → y.active = true → y.holder = .frame (n + 2) → κ n = a → α i ∈ Y) (hE : ∀ n, E n = true ↔ κ n = a ∧ lifeOf s'.S a = some .done) :
    Among (p.quit E) α π κ (s'.over V') c ∧ (∀ k < p.P.length, isLeaf p.P k → ((p.s.pframe k = some 1 ∨ p.nest = true) ∧ π k ∈ L) ∨ V' (π k) = V (π k)) := by
  obtain ⟨hsolo, hlod, hfar, hin, hext⟩ := hp
  have hk : KInvCA s.S := h.here.kernel
  have hf : Fit p α π s.S c := h.here.fit
  have hw : WF3 s.S.flat := hk.1.1.2
  have hk' : KInvCA s'.S := Quiet.succ_kernel (show DDSound (Θo F).ks.toK from fun _ _ h => h.elim) hk hs
  have hw' : WF3 s'.S.flat := hk'.1.1.2
  have hnd := hk.1.1.1.nodup
  obtain ⟨hstk, htop⟩ := foreign_top hk hs hbc h.here.live
  obtain ⟨B, hB⟩ := running_stack hk h.here.live
  have htc : (s.S.view c).top ∈ s.S.stk c := by rw [hB]; exact .head _
  have hta : (s.S.view c).top ∉ s.S.stk a := fun h' => hac (ReparentAux.stk_unique hnd htc h')
  have home : ∀ {k}, k < p.P.length → p.s.pframe k = some 1 → ¬ Ours s.S a (.place (π k)) := fun hk₀ hp ⟨f, hf', e⟩ => by
    rw [hf.frame (pframe_iff.1 hp)] at e; cases e; exact hta hf'
  have homes : ∀ {k}, k < p.P.length → p.s.pframe k = some 1 ∨ p.nest = true → ¬ Ours s.S a (.place (π k)) := fun hk₀ hp ⟨f, hf', e⟩ => by
    obtain ⟨g, hg, e'⟩ := h.homes hk₀ hp
    cases e.symm.trans e'
    exact hac (ReparentAux.stk_unique hnd hg hf')
  -- an authority of the current frame, or of a place of it, is the same
  have mine : ∀ (i : Nat) (y : Authority), p.ext ≤ i → p.A[i]? = some y → y.active = true → (∀ n, y.holder ≠ .frame (n + 2)) → ∃ z, s.S.A[α i]? = some z ∧ s'.S.A[α i]? = some z ∧ z.active = true := fun i y hi hy ya hn => by
    obtain ⟨z, hz, hza, hr⟩ := hf.row i y hi hy
    obtain ⟨-, -, -, h₄, -⟩ := hr ya
    have hl := hlod i (lt_of_getElem? hy) hi y hy ya
    have za := hza.trans ya
    refine ⟨z, hz, ha.rows _ z hz za ?_, za⟩
    cases hh : y.holder with
    | place k =>
      rw [hh] at hl h₄
      rw [show z.holder = .place (π k) from h₄]; exact homes (hf.holders i k y hi hy hh) hl
    | frame n =>
      match n, hh with
      | 0, hh => rw [hh] at hl; exact hl.elim
      | 1, hh => rw [hh] at h₄; rw [show z.holder = .frame (s.S.view c).top from h₄]; exact hta
      | n + 2, hh => exact absurd hh (hn n)
  have own : ∀ {h : Holder}, p.lodges 0 h → ∀ n, h ≠ .frame (n + 2) := fun {h} hl n e => by subst e; exact absurd hl (Nat.not_lt_zero _)
  -- the external roles are active: each is the origin of an active one
  have ext' : ∀ o < p.ext, s'.S.flat.Active (α o) := fun o ho => by
    rcases hext o ho with hn | ⟨i, hi, hie, hnr, hyo⟩
    · obtain ⟨f, rest, e, -, h₂, -⟩ := h.nested hn
      obtain ⟨z, hz, ⟨za, zh, -⟩, -⟩ := h₂ o ho
      refine ⟨z, ha.rows _ z hz za ?_, za⟩
      rw [zh]
      exact fun h' => hac (ReparentAux.stk_unique hnd (show f ∈ s.S.stk c by rw [show s.S.stk c = _ from e]; exact .tail _ (.head _)) h')
    obtain ⟨y, hy, ya, hlo⟩ := hnr.row
    have yo : y.origin = some o := (Pat.org_row hy).symm.trans hyo
    obtain ⟨z, hz, hza, hr⟩ := hf.row i y hie hy
    obtain ⟨-, h₂, -⟩ := hr ya
    have hzo : z.origin = some (α o) := by rw [h₂, yo]; rfl
    obtain ⟨z₁, g₁, g₂, g₃⟩ := mine i y hie hy ya (own hlo)
    cases hz.symm.trans g₁
    exact (hk'.1.2.1.1.2.1 _ z _ g₂ hzo).elim fun v hv => ⟨v, hv.1, hv.2.2.2 g₃⟩
  have base : ∀ o < p.ext, ∀ i, p.Inner i → α i ∉ s'.S.flat.ancs (α o) := fun o ho i hi hm => by have := chain_lt hm; have := h.low o ho i hi; omega
  -- the places that are not of the current frame
  have farUsable : ∀ k < p.P.length, p.s.pframe k ≠ some 1 → s.S.flat.Usable (π k) := fun k hk₀ hne => by
    obtain ⟨z, f, hz, hzo⟩ := h.far k hk₀ hne
    obtain ⟨z', hz', -, hi, -, hx⟩ := hf.spot k _ (List.getElem?_eq_getElem hk₀)
    cases hz.symm.trans hz'
    cases ho : (p.P[k]).owner with
    | place t => rw [ho, hzo] at hi; cases (show Holder.frame _ = .place _ from hi)
    | frame n =>
      refine (hx ⟨n, ho, fun e => hne ?_⟩).1
      exact pframe_iff.2 (.frame (List.getElem?_eq_getElem hk₀) (by rw [ho, e]))
  -- those of the frame that the current one suspends are not of the context that acts
  have near : p.nest = true → ∀ k < p.P.length, p.s.pframe k ≠ some 1 → Kept₀ s s' a (π k) := fun hn k hk₀ hne => by
    have hno := homes hk₀ (.inr hn)
    obtain ⟨f, rest, e, h₁, -⟩ := h.nested hn
    obtain ⟨z, hz, hzo, -⟩ := h₁ k hk₀ hne
    have hz : s.S.P[π k]? = some z := hz
    have hz' := succ_framed hs hz hzo
    have hfm : f ∈ s.S.stk c := by rw [show s.S.stk c = _ from e]; exact .tail _ (.head _)
    obtain ⟨m₁, m₂, m₃⟩ := ha.cells _ (hf.lenP k hk₀) hno
    have hd : s.S.dead (π k) = false := by
      cases farUsable k hk₀ hne with
      | frame _ h₂ _ _ => exact h₂
      | place g₁ _ g₃ _ => cases (show s.S.P[π k]? = _ from g₁).symm.trans hz; rw [hzo] at g₃; cases g₃
    refine ⟨hz'.trans hz.symm, .frame hz' (m₁.trans hd) hzo (SC.mem_frames.2 ⟨c, by rw [hstk]; exact hfm⟩), (pframe_iff.2 (.frame hz' hzo)).trans (pframe_iff.2 (.frame hz hzo)).symm, m₁, m₂, fun hlf => ?_, fun ht => ht.elim (fun h => hno h.1) fun h => Nat.not_le.2 (hf.lenP k hk₀) h⟩
    obtain ⟨n₁, -, n₂⟩ := m₃ hlf
    by_cases hm : π k ∈ L
    · have := (hf.init k hk₀ ((hf.leaf hk₀).1 hlf)).trans (hL k hk₀ hm (.inr hn))
      rw [n₁ this, this]
    · exact (n₂ hm).1
  have far : ¬ p.nest = true → ∀ k < p.P.length, p.s.pframe k ≠ some 1 → Kept₁ s s' a (π k) := fun hnn k hk₀ hne => by
    obtain ⟨z, f, hz, hzo⟩ := h.far k hk₀ hne
    obtain ⟨hg, hd⟩ := (hfar k hk₀ hne).resolve_left hnn
    obtain ⟨z', hz', -, hi, -, hx⟩ := hf.spot k _ (List.getElem?_eq_getElem hk₀)
    cases hz.symm.trans hz'
    have hus : s.S.flat.Usable (π k) := by
      cases ho : (p.P[k]).owner with
      | place t => rw [ho, hzo] at hi; cases (show Holder.frame _ = .place _ from hi)
      | frame n =>
        refine (hx ⟨n, ho, fun e => hne ?_⟩).1
        exact pframe_iff.2 (.frame (List.getElem?_eq_getElem hk₀) (by rw [ho, e]))
    refine kept_place hk hk' hs hbc hac (confined_free s) hz hzo (fun l hl => ?_) (fun l hl => ?_) fun x hx' => ?_
    · obtain ⟨t, ht, rfl⟩ := (hf.region hk hk₀).1 hl
      refine ⟨by rw [hL₀]; exact (h.here.capable hin (region_lt ht) (hg t ht)).1, ?_⟩
      by_cases hF : π t ∈ F
      · refine .inr ⟨?_, atomic_silent hst.1 hF, atomic_silent hst.2 hF⟩
        have hlf := (mem_footprint.1 ht).2.1
        rw [hf.init t (region_lt ht) hlf]
        exact hflag k hk₀ hne t ht hF
      · exact .inl (ordinary_iff.2 hF)
    · obtain ⟨t, ht, rfl⟩ := (hf.region hk hk₀).1 hl
      obtain ⟨-, i, hi, hxi, he⟩ := h.here.capable hin (region_lt ht) (hg t ht)
      obtain ⟨y, hy, ya, yl, -⟩ := eff_present he
      have hy : p.A[i]? = some y := hy
      obtain ⟨z₁, g₁, g₂, g₃⟩ := mine i y hi.1 hy ya fun n hn => Pat.exercised_own hxi ⟨hsolo, by rw [hy]; exact ⟨ya, n + 2, by rw [hn]; rfl, by omega⟩⟩
      obtain ⟨z₂, q₁, -, hr⟩ := hf.row i y hi.1 hy
      cases g₁.symm.trans q₁
      obtain ⟨-, -, -, -, -, h₆⟩ := hr ya
      exact ⟨_, _, g₂, g₃, (h₆ _).2 ⟨t, yl, region_lt ht, rfl⟩⟩
    · obtain ⟨d₁, d₂⟩ := hf.deps k hk₀
      obtain ⟨j, hj, rfl⟩ := (d₁ x).1 hx'
      rcases hd j hj with h' | hnr
      · exact ext' j h'
      · obtain ⟨y, hy, ya, hlo⟩ := hnr.row
        by_cases hje : j < p.ext
        · exact ext' j hje
        · obtain ⟨z₁, -, g₂, g₃⟩ := mine j y (Nat.le_of_not_lt hje) hy ya (own hlo)
          exact ⟨_, g₂, g₃⟩
  have held : ∀ (i : Nat) (y : Authority), p.ext ≤ i → p.A[i]? = some y → y.active = true → match y.holder with
      | .frame 0 => False
      | .frame 1 => True
      | .frame (n + 2) => ∃ f ∈ s.S.stk (κ n), ∃ z, s.S.A[α i]? = some z ∧ z.holder = .frame f
      | .place k => p.s.pframe k = some 1 ∨ ¬ Ours s.S a (.place (π k)) := fun i y hi hy ya => by
    have hl := hlod i (lt_of_getElem? hy) hi y hy ya
    have hyd := h.yielded i y
    cases hh : y.holder with
    | place k => rw [hh] at hl; exact .inr (homes (hf.holders i k y hi hy hh) hl)
    | frame n =>
      match n, hh with
      | 0, hh => rw [hh] at hl; exact hl
      | 1, _ => trivial
      | n + 2, hh => exact hyd n hi hy ya hh
  have hfit := hf.aside hk hk' hs hbc hac h.here.live ha hsolo ext' base (fun k hk₀ hne => Classical.byCases (fun hn => near hn k hk₀ hne) fun hn => (far hn k hk₀ hne).toKept₀) (fun k hk₀ hm hp => hL k hk₀ hm (.inl hp)) held hY hE
  have hlen := (succ_extends hs).len
  have hpf : ∀ k, (p.quit E).s.pframe k = p.s.pframe k := fun k => S3.pframe_congr (s := p.s) (s' := (p.quit E).s) rfl k
  refine ⟨⟨⟨hfit, hk', rfl, by show (s'.S.view c).top ∈ s'.S.frames; rw [htop]; exact SC.mem_frames.2 ⟨c, by rw [hstk]; exact htc⟩, fun e => ?_, ⟨hV'.stored, hat⟩, ⟨fun x hx l hl => ?_, fun e => ?_⟩, fun r _ => hi'.deps r⟩, fun i y' n hi hy' ya' hh => ?_, fun k hk₀ hne => ?_, fun o ho i hi => ?_, ha.clean h.clean, fun hn => ?_⟩, fun k hk₀ hlf => ?_⟩
  rotate_right 2
  · obtain ⟨f, rest, e, h₁, h₂, hz₀⟩ := h.nested hn
    have hfm : f ∈ s.S.stk c := by rw [show s.S.stk c = _ from e]; exact .tail _ (.head _)
    have hfa : f ∉ s.S.stk a := fun h' => hac (ReparentAux.stk_unique hnd hfm h')
    have hft : ¬ Taken s a (.frame f) := fun e => e.elim hfa fun e => absurd (hk.1.1.1.bound _ (SC.mem_frames.2 ⟨_, hfm⟩)) (Nat.not_lt.2 e)
    have noto : ∀ o < p.ext, ¬ OursA s.S a (α o) := fun o ho ⟨z, hz, _, hzo⟩ => by
      obtain ⟨z', hz', ⟨-, zh, -⟩, -⟩ := h₂ o ho
      cases (show s.S.A[α o]? = some z' from hz').symm.trans hz
      rw [zh] at hzo; exact hfa hzo
    have inq : ∀ {i}, p.Inner i → (p.quit E).Inner i := fun hi => ⟨hi.1, by rw [Pat.quit_len]; exact hi.2⟩
    refine ⟨f, rest, by rw [show (s'.over V').S.stk c = _ from hstk]; exact e.trans (congrArg (· :: _) htop.symm), fun k hk₀ hne => ?_, fun o ho => ?_, ⟨fun x y hy ya hh => ?_, fun x y hy ya o ho hyo => ?_, fun r z hz hzo => ?_, fun r hr o ho hx => ?_⟩⟩
    rotate_left 2
    · rcases ha.made x y hy ya with hy₀ | ⟨-, ht⟩
      · exact hz₀.held x y hy₀ ya hh
      · rw [hh] at ht; exact absurd ht hft
    · rcases ha.made x y hy ya with hy₀ | ⟨h', -⟩
      · obtain ⟨i, hi, e⟩ := hz₀.born x y hy₀ ya o ho hyo; exact ⟨i, inq hi, e⟩
      · rcases h' _ hyo with h' | h' | ⟨y₀, hy₀, ya₀, hyo₀⟩
        · exact absurd h' (noto o ho)
        · exact absurd (hf.lenA o (hf.extern o ho).1) (Nat.not_lt.2 h')
        · obtain ⟨i, hi, e⟩ := hz₀.born x y₀ hy₀ ya₀ o ho hyo₀; exact ⟨i, inq hi, e⟩
    · rcases ha.sites r z hz with hz' | ⟨-, ht⟩
      · exact hz₀.owned r z hz' hzo
      · rw [hzo] at ht; exact absurd ht hft
    · rcases ha.anchors r hr _ hx with ⟨hr', hx'⟩ | h' | h'
      · exact hz₀.tied r hr' o ho hx'
      · exact absurd h' (noto o ho)
      · exact absurd (hf.lenA o (hf.extern o ho).1) (Nat.not_lt.2 h')
    · obtain ⟨z, hz, hzo, hzp⟩ := h₁ k hk₀ (by rw [← hpf k]; exact hne)
      exact ⟨z, succ_framed hs hz hzo, hzo, hzp⟩
    · obtain ⟨z, hz, ⟨za, zh, zo⟩, hzy⟩ := h₂ o ho
      refine ⟨z, ha.rows _ z hz za (by rw [zh]; exact hfa), ⟨za, zh, zo⟩, fun y' hy' => ?_⟩
      rw [Pat.quit_get] at hy'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
      obtain ⟨q₁, -, q₃, -, -⟩ := quit_same y E
      rw [q₁, q₃]; exact hzy y hy
  rotate_left
  · rw [show (p.quit E).solo = p.solo from rfl, hsolo] at e; cases e
  · have hx : x ∈ s'.S.pins := hx
    rw [ha.pins] at hx; exact Nat.lt_of_lt_of_le (h.here.pinned.1 x hx l hl) hlen
  · rw [show (p.quit E).solo = p.solo from rfl, hsolo] at e; cases e
  · rw [Pat.quit_get] at hy'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
    obtain ⟨-, -, -, q₄, q₅⟩ := quit_same y E
    rw [q₄] at hh
    have ya := q₅ ya'
    obtain ⟨f, hf₁, z, hz, hzf⟩ := h.yielded i y n hi hy ya hh
    have hEn : E n = false := by
      cases e : E n with
      | false => rfl
      | true => unfold Authority.quit at ya'; rw [hh] at ya'; simp [e] at ya'
    have za : z.active = true := by
      obtain ⟨z', h₁, h₂, -⟩ := hf.row i y hi hy
      cases hz.symm.trans h₁; exact h₂.trans ya
    have hz' : s'.S.A[α i]? = some z := by
      by_cases hκ : κ n = a
      · exact (ha.yields _ (hY i y n hi hy ya hh hκ)).1 (fun e => by rw [(hE n).2 ⟨hκ, e⟩] at hEn; cases hEn) z hz za
      · exact ha.rows _ z hz za (by rw [hzf]; exact fun h' => hκ (ReparentAux.stk_unique hnd hf₁ h'))
    refine ⟨f, ?_, z, hz', hzf⟩
    by_cases hκb : κ n = b
    · -- the holder is live, and only the stack of `b` changes
      have hlv := hw'.holders _ z hz' za
      rw [hzf] at hlv
      obtain ⟨g, hg⟩ := SC.mem_frames.1 (show f ∈ s'.S.frames from hlv)
      by_cases hgb : g = b
      · rw [hκb]; exact hgb ▸ hg
      · have hf₂ := stack_old hk hs hg (hk.1.1.1.bound _ (SC.mem_frames.2 ⟨_, hf₁⟩)) hgb
        exact absurd ((ReparentAux.stk_unique hnd hf₂ hf₁).trans hκb) hgb
    · show f ∈ s'.S.stk (κ n)
      rw [foreign_stack hk hs hκb (fun e => by have hf₁ : f ∈ s.S.stk (κ n) := hf₁; rw [e] at hf₁; cases hf₁)]; exact hf₁
  · obtain ⟨z, f, hz, hzo⟩ := h.far k hk₀ (by rw [← hpf k]; exact hne)
    exact ⟨z, f, succ_framed hs hz hzo, hzo⟩
  · exact h.low o ho i ⟨hi.1, by rw [← Pat.quit_len (E := E)]; exact hi.2⟩
  · have hleaf : ∀ {S : SC} {q : Pat}, q.P = p.P → Fit q α π S c → (isLeaf S.P (π k) ↔ isLeaf p.P k) := fun {S q} e hq => by have := hq.leaf (q := k) (by rw [e]; exact hk₀); rwa [e] at this
    have hleafs : isLeaf s.S.P (π k) ↔ isLeaf s'.S.P (π k) := (hleaf (q := p) rfl hf).trans (hleaf (q := p.quit E) rfl hfit).symm
    have hheld : ∀ x, HeldBy s.S x (π k) ↔ HeldBy s'.S x (π k) := fun x => by
      rw [hf.held hk₀, hfit.held (k := k) hk₀]
      constructor
      · rintro ⟨i, y, h₁, h₂, h₃, h₄, h₅, h₆⟩
        refine ⟨i, y, ⟨h₁.1, by rw [Pat.quit_len]; exact h₁.2⟩, ?_, h₃, h₄, h₅, h₆⟩
        rw [Pat.quit_get, h₂]; show some (y.quit E) = _; unfold Authority.quit; rw [h₅]
      · rintro ⟨i, y, h₁, h₂, h₃, h₄, h₅, h₆⟩
        rw [Pat.quit_get] at h₂
        obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 h₂
        obtain ⟨-, q₂, -, q₄, q₅⟩ := quit_same y₀ E
        exact ⟨i, y₀, ⟨h₁.1, by have := h₁.2; rwa [Pat.quit_len] at this⟩, hy₀, q₅ h₃, q₂ ▸ h₄, q₄ ▸ h₅, h₆⟩
    -- the same contents in the overlay
    have still : (s.S.flat.Usable (π k) ↔ s'.S.flat.Usable (π k)) → s'.S.I (π k) = s.S.I (π k) → s'.V (π k) = s.V (π k) → V' (π k) = V (π k) := fun hu hI hv => by
      by_cases hF : π k ∈ F
      · refine hsame _ hF ⟨?_, hheld⟩
        unfold ContentLeaf
        rw [hI, hu, hleafs]
      · rw [hV'.same _ hF, hV.same _ hF]; exact hv
    by_cases hp₁ : p.s.pframe k = some 1
    · obtain ⟨-, -, m₀⟩ := ha.cells _ (hf.lenP k hk₀) (home hk₀ hp₁)
      obtain ⟨-, -, m₅⟩ := m₀ ((hf.leaf hk₀).2 hlf)
      by_cases hm : π k ∈ L
      · exact .inl ⟨.inl hp₁, hm⟩
      · refine .inr (still ?_ (m₅ hm).1 (m₅ hm).2)
        exact ((hf.usable_home h.here.live hp₁).trans (S3.Usable.congr (s := (p.quit E).s) (s' := p.s) rfl rfl rfl)).trans (hfit.usable_home (by rw [htop]; exact SC.mem_frames.2 ⟨c, by rw [hstk]; exact htc⟩) ((hpf k).trans hp₁)).symm
    · by_cases hn : p.nest = true
      · have hkp := near hn k hk₀ hp₁
        obtain ⟨-, -, m₀⟩ := ha.cells _ (hf.lenP k hk₀) (homes hk₀ (.inr hn))
        obtain ⟨-, -, m₅⟩ := m₀ ((hf.leaf hk₀).2 hlf)
        by_cases hm : π k ∈ L
        · exact .inl ⟨.inr hn, hm⟩
        · exact .inr (still ⟨fun _ => hkp.usable, fun _ => farUsable k hk₀ hp₁⟩ (m₅ hm).1 (m₅ hm).2)
      · have hkp := far hn k hk₀ hp₁
        exact .inr (still ⟨fun _ => hkp.usable, fun _ => farUsable k hk₀ hp₁⟩ (hkp.init ((hf.leaf hk₀).2 hlf)) (hkp.cont ((hf.leaf hk₀).2 hlf)))

end

end Ern.Corpus.ControlFlow.Roles
