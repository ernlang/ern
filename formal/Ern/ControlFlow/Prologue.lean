import Ern.ControlFlow.Installation

/-!
# The prologue of a call (B4.4.1, B4.5.1–3)

The requests that an activation issues before its body: the O10 that initializes its provider, then, in the textual order of the site, the O4
of each direct move and the O10 of each copy (`Func.insts`).

* `Inst.Ready`: what each request needs, stated on its own source and its own local; `Inst.Done`: what it leaves;
* `ready_legal`: a ready request is legal, contract included, for the represented contents (B1.4.2–5, B3.9.1): it is `KPre` and the contract of the
  interface, from the representation facts that `Ready` states apart;
* `ready_step`, `done_step`: a step of any other frame, and the installation of another operand, keep both;
* `prologue_step`: from the state of the entry, each request of the prologue is legal at its turn, and the end of the prologue is reached with
  every operand installed;
* `enters_alike`, `installs_alike`: two functions of one signature have the same verdict at the entry, and the same operands installed, up to the
  renaming of their private locals.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The requests of a prologue -/

/-- One request of a prologue (B4.4.1): the O10 of `vs` on the local `q` through its root authority `a`; the O4 from `src`, through the yielded authority
`a`, to the local `q`, through its root authority `a'`; or nothing, for an operand passed by access. -/
inductive Inst where
  | fill (a q : Nat) (vs : List Nat)
  | move (a src a' q : Nat)
  | pass
deriving DecidableEq, Repr

def Inst.plan {X : Type} : Inst → Plan Θ X
  | .fill a q vs => .op (.write (.lit (.desig a q)) (.lit (.data vs))) none .skip .skip
  | .move a src a' q => .op (.transfer (.lit (.desig a src)) (.lit (.desig a' q))) none .skip .skip
  | .pass => .skip

/-- The requests in sequence. -/
def insts {X : Type} (l : List Inst) : Plan Θ X := l.foldr (fun i p => .seq i.plan p) .skip

def Inst.demand : Inst → Option (Demand Θ)
  | .fill a q vs => some (.write a q vs)
  | .move a src a' q => some (.transfer a src a' q)
  | .pass => none

/-- The authorities through which it acts, and the places on which it does. -/
def Inst.auths : Inst → List Nat
  | .fill a _ _ => [a]
  | .move a _ a' _ => [a, a']
  | .pass => []

def Inst.acts : Inst → List Nat
  | .fill _ q _ => [q]
  | .move _ src _ q => [src, q]
  | .pass => []

/-! ## What a request needs and what it leaves -/

/-- The source of a direct move (B4.5.2): an exclusive right of the frame `f` on it, taken by the protocol; its leaves `Init`, without a pin; and a value
that moves alone. -/
structure Source (k : K) (S : SC) (f a x : Nat) : Prop where
  held : ∃ ls, HeldAuth S a f .modify ls ∧ ∀ l, l ∈ ls ↔ l ∈ region S x
  childless : Childless S a
  usable : S.flat.Usable x
  init : ∀ l ∈ region S x, S.I l = .init
  pins : ∀ l ∈ region S x, ¬ k.Pinned l ∧ S.flat.pin l = false
  plain : Plain S x

theorem Source.sole {k : K} {S : SC} {f a x : Nat} (h : Source k S f a x) : ∀ l ∈ region S x, Sole S a f l := by
  obtain ⟨ls, ⟨y, hy, ya, -, yh, ym, yl⟩, hls⟩ := h.held
  exact fun l hl => ⟨⟨y, hy, ya, ym, yh, yl ▸ (hls l).2 hl⟩, h.childless⟩

/-- No leaf of the place has the `Synchronized` discipline (S2 C35): an ordinary access to one would rely on a named protocol (B1.4.6–8), which is
outside the represented installations. -/
def Unsynced (Θ : Contracts) (S : SC) (x : Nat) : Prop := ∀ l ∈ region S x, Θ.ks.SharedDiscipline l ≠ some .synchronized

/-- The request is ready (B4.5.2). The conditions on the state come first; the last ones are those of the representation (B1.4.2–5, B3.9.1) and of the
synchronization, which the kernel does not check: valid contents, and for an O4 leaves of the same class and type. `V₀` is the content before the
prologue. -/
def Inst.Ready (Θ : Contracts) (st : Shared) (f : Nat) (V₀ : Content) : Inst → Prop
  | .fill a q vs => Local st.S f a q ∧ Plain st.S q ∧
      (vs.length = (region st.S q).length ∧ (∀ l ∈ region st.S q, ∀ v, assoc (region st.S q) vs l = some v → Θ.Valid l v) ∧ Unsynced Θ st.S q)
  | .move a src a' q => Source Θ.ks.toK st.S f a src ∧ Local st.S f a' q ∧ Plain st.S q ∧ (∀ l ∈ region st.S q, st.S.I l ≠ .init) ∧
      SameShape st.S.P src q ∧ (∀ l ∈ region st.S src, Ordinary Θ l → st.V l = V₀ l) ∧
      (HXfer Θ st.S.P src q ∧ Unsynced Θ st.S src ∧ Unsynced Θ st.S q)
  | .pass => True

/-- The operand is installed (B4.5.2–3): its local is `Init`, with the content that was written, or that of the source before the prologue, leaf by leaf;
and it is still a plain root place of the frame, with its root authority. -/
def Inst.Done (Θ : Contracts) (st : Shared) (f : Nat) (V₀ : Content) : Inst → Prop
  | .fill a q vs => Local st.S f a q ∧ Plain st.S q ∧ (∀ l ∈ region st.S q, st.S.I l = .init) ∧
      ∀ l ∈ region st.S q, Ordinary Θ l → st.V l = assoc (region st.S q) vs l
  | .move _ src a' q => (src < st.S.P.length ∧ SameShape st.S.P src q) ∧ Local st.S f a' q ∧ Plain st.S q ∧ (∀ l ∈ region st.S q, st.S.I l = .init) ∧
      ∀ l₀ ∈ region st.S src, ∀ l, corr st.S.P src q l₀ = some l → Ordinary Θ l → st.V l = V₀ l₀
  | .pass => True

section
variable {st st' : Shared} {c f : Nat} {V₀ : Content}

/-- The place that a usable leaf belongs to is usable (S1 §49.2). -/
theorem usable_up {S : SC} (hw : WF3 S.flat) {l q : Nat} (h : partOf S.P l q) (hu : S.flat.Usable l) : S.flat.Usable q := by
  obtain ⟨pl, pq, h₁, h₂, h₃⟩ := hw.ownerOf h
  have hd : S.flat.dead l = S.flat.dead q := hw.deadOf h
  cases hu with
  | frame h₄ h₅ h₆ h₇ => rw [h₁] at h₄; cases h₄; exact .frame h₂ (hd ▸ h₅) (h₃ ▸ h₆) h₇
  | place h₄ h₅ h₆ h₇ => rw [h₁] at h₄; cases h₄; exact .place h₂ (hd ▸ h₅) (h₃ ▸ h₆) h₇

theorem hxfer_extends {P P' : List Place} (h : Extends P P') {src dst : Nat} (hs : src < P.length) (hd : dst < P.length) (hx : HXfer Θ P src dst) :
    HXfer Θ P' src dst := by
  intro l hl
  rw [h.region_eq hs] at hl
  have hll := (mem_footprint.1 hl).1
  rw [h.corr hd _ l (Nat.lt_succ_self l) hll]; exact hx l hl

/-- The place that corresponds to a leaf of the source is a leaf of the destination (S1 §63.2). -/
theorem corr_region {S : SC} (hk : KInvCA S) {src dst l₀ l : Nat} (hd : dst < S.P.length) (hsh : SameShape S.P src dst) (hl : l₀ ∈ region S src)
    (hc : corr S.P src dst l₀ = some l) : l ∈ region S dst := by
  have hp := corr_partOf (s := S.flat) hk.1.1.2 hd _ _ _ (Nat.lt_succ_self _) hc
  obtain ⟨h₁, h₂, h₃⟩ := mem_footprint.1 hl
  have := hsh.1 l₀ (List.mem_range.2 h₁) h₃
  rw [hc] at this
  have this : (kids S.P l).length = (kids S.P l₀).length := this
  rw [kids_nil_iff.2 h₂] at this
  exact mem_footprint.2 ⟨hp.1, kids_nil_iff.1 (List.eq_nil_of_length_eq_zero this), hp⟩

/-- **A ready request of the current frame is legal** (S1 §63, §67; B1.4.2–5, B3.9.1; B4.5.2), contract included. -/
theorem ready_legal (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (htop : (st.S.view c).top = f) (hf : f ∈ st.S.frames) {i : Inst}
    (h : i.Ready Θ st f V₀) {d : Demand Θ} (hd : i.demand = some d) : Legal c d st := by
  cases i with
  | pass => cases hd
  | fill a q vs =>
    cases hd
    obtain ⟨hl, hp, hlen, hval, hsy⟩ := h
    have hlive : st.S.Live c := Decidable.byContradiction fun hn => by
      rw [SC.view_top_dead hn] at htop; exact SC.noFrame_not_mem (htop ▸ hf)
    have hu := hl.usable hf
    have hw : WF3 st.S.flat := hk.1.1.2
    have hv : ∀ {q}, st.S.flat.Usable q → (st.S.view c).Usable q := fun h =>
      (usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F hlive).2 h
    obtain ⟨he, hm, -⟩ := hl.right hk htop
    have hpre : KPre c (.write a q vs : Demand Θ) st := by
      refine ⟨fun l hl' => ⟨q, List.mem_range.2 hl.lt, hv hu, hl'⟩, he, hm, fun l hl' b _ hb => (sole_guards hk (hl.sole hl')).2.2 b hb, fun l hl' p hp hlp x hx => ?_⟩
      exact hk.1.2.1.1.2.2.1 p (usable_up hw hlp (sole_guards hk (hl.sole hl')).1) x hx
    exact ⟨hpre, encap_of_no_entry hL hpre, hu, fun l hl' hs => absurd hs (hsy l hl'), hlen, hval, fun l hl' _ b _ hb => by
      obtain ⟨y, hy, ya, -, yh⟩ := hb
      exact absurd (mem_footprint.1 hl').2.2 (hp.holds b y hy ya l yh)⟩
  | move a src a' q =>
    cases hd
    obtain ⟨hs, hl, hp, hblank, hsh, -, hx, hs₁, hs₂⟩ := h
    have hpre : KPre c (.transfer a src a' q : Demand Θ) st :=
      move_legal hk htop hf hs.sole hs.usable hl hsh hs.init hblank hs.pins hs.plain
    exact ⟨hpre, encap_of_no_entry hL hpre, hx, fun l hl' h => absurd h (hs₁ l hl'), fun l hl' h => absurd h (hs₂ l hl')⟩

/-! ## What the other steps leave alone -/

/-- What a step must not do to the authorities and the places of a request: name the first ones, and act on a place that overlaps the second ones. -/
structure Spared (S : SC) (d : Demand Θ) (i : Inst) : Prop where
  auths : ∀ b ∈ i.auths, ¬ d.Names b ∧ ¬ d.Derives b
  acts : ∀ x ∈ i.acts, ∀ p ∈ d.targets, ¬ overlap S.P p x

private theorem leaf_facts (hk : KInvCA st.S) (hk' : KInvCA st'.S) {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st')
    {h x : Nat} (hap : ∀ p ∈ d.targets, ¬ overlap st.S.P p x) (hso : ∀ l ∈ region st.S x, Sole st'.S h f l) :
    ∀ l ∈ region st.S x, st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l) ∧ (st.S.flat.pin l = false → st'.S.flat.pin l = false) := fun l hl => by
  obtain ⟨h₁, h₂, -⟩ := mem_footprint.1 hl
  exact untouched_step hk hs h₁ h₂ (sole_guards hk' (hso l hl)).1 (targets_acts hap hl)

/-- The source of a direct move goes through a step that spares it, up to its own turn (B4.5.2). -/
theorem source_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') {k : K} {a x : Nat}
    (h : Source k st.S f a x) (hn : ¬ d.Names a ∧ ¬ d.Derives a) (hap : ∀ p ∈ d.targets, ¬ overlap st.S.P p x) (hf : f ∈ st'.S.frames) :
    Source k st'.S f a x ∧ ∀ l ∈ region st.S x, st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l) := by
  have hx := h.usable.lt
  have hreg : region st'.S x = region st.S x := (succ_extends hs).region_eq hx
  obtain ⟨ls, hh, hls⟩ := h.held
  have hheld := (keeps_auth hk hs hh h.childless hn.1 (fun p b hd _ _ hsub => by
    subst hd
    have hp : FreePre Θ.ks.toK (st.S.view c) p b := (kout_ok hs.1 hs.2.2.1).1
    obtain ⟨pl, hpl⟩ : ∃ pl, st.S.P[p]? = some pl := by
      have := hp.ownedRoot; unfold OwnedRoot at this
      cases hq : (st.S.view c).P[p]? with
      | none => rw [hq] at this; exact this.elim
      | some q => exact ⟨q, hq⟩
    obtain ⟨l, hl⟩ := footprint_ne (parents_before hk.1.1.2) _ p (Nat.le_refl _) (lt_of_getElem? hpl)
    exact hap p (.head _) ⟨l, hl, (hls l).1 (hsub l hl)⟩) hf).1
  have hc := childless_step hs h.childless hn.2 fun _ _ _ => hh.unguarded _ _
  have hso : ∀ l ∈ region st.S x, Sole st'.S a f l := fun l hl => by
    obtain ⟨y, hy, ya, -, yh, ym, yl⟩ := hheld
    exact ⟨⟨y, hy, ya, ym, yh, yl ▸ (hls l).2 hl⟩, hc⟩
  have hlf := leaf_facts hk hk' hs hap hso
  obtain ⟨l₀, hl₀⟩ := footprint_ne (parents_before hk.1.1.2) _ x (Nat.le_refl _) hx
  refine ⟨⟨⟨ls, hheld, fun l => by rw [hreg]; exact hls l⟩, hc, ?_, fun l hl => ?_, fun l hl => ?_, plain_step hk hs hx h.plain hap⟩, fun l hl => ⟨(hlf l hl).1, (hlf l hl).2.1⟩⟩
  · refine usable_up hk'.1.1.2 ?_ (sole_guards hk' (hso l₀ hl₀)).1
    have := (mem_footprint.1 (show l₀ ∈ region st'.S x by rw [hreg]; exact hl₀)); exact this.2.2
  · rw [hreg] at hl; rw [(hlf l hl).1]; exact h.init l hl
  · rw [hreg] at hl; exact ⟨(h.pins l hl).1, (hlf l hl).2.2 (h.pins l hl).2⟩

/-- A local goes through a step that spares it (B4.5.2–3). -/
theorem home_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') {a x : Nat}
    (h : Local st.S f a x) (hp : Plain st.S x) (hn : ¬ d.Derives a) (hap : ∀ p ∈ d.targets, ¬ overlap st.S.P p x) (hf : f ∈ st'.S.frames) :
    Local st'.S f a x ∧ Plain st'.S x ∧ ∀ l ∈ region st.S x, st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l) := by
  have hreg : region st'.S x = region st.S x := (succ_extends hs).region_eq h.lt
  have hl' := local_step hk hs h hn hf
  exact ⟨hl', plain_step hk hs h.lt hp hap, fun l hl =>
    have := leaf_facts hk hk' hs hap (fun l hl => hl'.sole (by rw [hreg]; exact hl)) l hl
    ⟨this.1, this.2.1⟩⟩

/-- **A ready request stays ready through a step that spares it** (B4.5.2): of another context, or the installation of another operand. -/
theorem ready_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') {i : Inst}
    (h : i.Ready Θ st f V₀) (hsp : Spared st.S d i) (hf : f ∈ st'.S.frames) : i.Ready Θ st' f V₀ := by
  have he := succ_extends hs
  cases i with
  | pass => trivial
  | fill a q vs =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
    have hreg : region st'.S q = region st.S q := he.region_eq h₁.lt
    obtain ⟨g₁, g₂, -⟩ := home_step hk hk' hs h₁ h₂ (hsp.auths a (.head _)).2 (hsp.acts q (.head _)) hf
    exact ⟨g₁, g₂, by rw [hreg]; exact h₃, by rw [hreg]; exact h₄, by unfold Unsynced; rw [hreg]; exact h₅⟩
  | move a src a' q =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
    have hreg : region st'.S q = region st.S q := he.region_eq h₂.lt
    have hreg' : region st'.S src = region st.S src := he.region_eq h₁.usable.lt
    obtain ⟨g₁, g₂, g₃⟩ := home_step hk hk' hs h₂ h₃ (hsp.auths a' (.tail _ (.head _))).2 (hsp.acts q (.tail _ (.head _))) hf
    obtain ⟨e₁, e₂⟩ := source_step hk hk' hs h₁ (hsp.auths a (.head _)) (hsp.acts src (.head _)) hf
    refine ⟨e₁, g₁, g₂, fun l hl => ?_, (he.sameShape h₁.usable.lt h₂.lt).2 h₅, fun l hl ho => ?_, hxfer_extends he h₁.usable.lt h₂.lt h₇,
      by unfold Unsynced; rw [hreg']; exact h₈, by unfold Unsynced; rw [hreg]; exact h₉⟩
    · rw [hreg] at hl; rw [(g₃ l hl).1]; exact h₄ l hl
    · rw [hreg'] at hl; rw [(e₂ l hl).2 ho]; exact h₆ l hl ho

/-- **An installed operand stays installed through a step that spares its local** (B4.5.2–3). -/
theorem done_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') {i : Inst}
    (h : i.Done Θ st f V₀) (hn : ∀ b ∈ i.auths, ¬ d.Derives b) (hap : ∀ x ∈ i.acts.getLast?, ∀ p ∈ d.targets, ¬ overlap st.S.P p x) (hf : f ∈ st'.S.frames) :
    i.Done Θ st' f V₀ := by
  have he := succ_extends hs
  cases i with
  | pass => trivial
  | fill a q vs =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have hreg : region st'.S q = region st.S q := he.region_eq h₁.lt
    obtain ⟨g₁, g₂, g₃⟩ := home_step hk hk' hs h₁ h₂ (hn a (.head _)) (hap q rfl) hf
    exact ⟨g₁, g₂, fun l hl => by rw [hreg] at hl; rw [(g₃ l hl).1]; exact h₃ l hl, fun l hl ho => by
      rw [hreg] at hl ⊢; rw [(g₃ l hl).2 ho]; exact h₄ l hl ho⟩
  | move a src a' q =>
    obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    have hreg : region st'.S q = region st.S q := he.region_eq h₁.lt
    have hreg' : region st'.S src = region st.S src := he.region_eq h₀.1
    obtain ⟨g₁, g₂, g₃⟩ := home_step hk hk' hs h₁ h₂ (hn a' (.tail _ (.head _))) (hap q rfl) hf
    refine ⟨⟨Nat.lt_of_lt_of_le h₀.1 he.len, (he.sameShape h₀.1 h₁.lt).2 h₀.2⟩, g₁, g₂, fun l hl => by rw [hreg] at hl; rw [(g₃ l hl).1]; exact h₃ l hl, fun l₀ hl₀ l hc ho => ?_⟩
    rw [hreg'] at hl₀
    rw [he.corr h₁.lt _ l₀ (Nat.lt_succ_self l₀) (mem_footprint.1 hl₀).1] at hc
    rw [(g₃ l (corr_region hk h₁.lt h₀.2 hl₀ hc)).2 ho]; exact h₄ l₀ hl₀ l hc ho

/-! ## The turn of a request -/

/-- **A ready request installs its operand** (B4.5.2–3; S1 §63, §67, `ok` effects; B1.4.5). -/
theorem ready_done (hk : KInvCA st.S) (hf : f ∈ st'.S.frames) {i : Inst} (h : i.Ready Θ st f V₀) {d : Demand Θ} (hd : i.demand = some d)
    {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') : i.Done Θ st' f V₀ := by
  have he := succ_extends hs
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hV := hs.2.2.2.1
  cases i with
  | pass => cases hd
  | fill a q vs =>
    cases hd
    obtain ⟨h₁, h₂, h₃, -, -⟩ := h
    have hreg : region st'.S q = region st.S q := he.region_eq h₁.lt
    refine ⟨local_step hk hs h₁ id hf, ⟨fun j y hy ya r hh hr => h₂.holds j y (by rw [hS] at hy; exact hy) ya r hh (by rw [hS] at hr; exact hr), fun r hu pl b hp ho hb => ?_, fun r hr => ?_⟩, fun l hl => ?_, fun l hl ho => ?_⟩
    · have hp : st.S.P[r]? = some pl := by rw [hS] at hp; exact hp
      exact h₂.owns r ((succ_usable hk hs (lt_of_getElem? hp)).1 hu).1 pl b hp ho (by rw [hS] at hb; exact hb)
    · rw [hS] at hr ⊢; exact h₂.deps r hr
    · rw [hreg] at hl; rw [hS]; exact ite_eq_left hl
    · rw [hreg] at hl ⊢; rw [hV]; show setContents Θ st.V (region st.S q) vs l = _
      unfold setContents; rw [ite_eq_left ho]
      obtain ⟨v, hv⟩ := assoc_some h₃ hl
      rw [hv]; rfl
  | move a src a' q =>
    cases hd
    obtain ⟨h₁, h₂, h₃, -, h₅, h₆, h₇, -, -⟩ := h
    have hw : WF3 st.S.flat := hk.1.1.2
    have hS' : st'.S = transferEffC st.S c src q := hS
    have hreg : region st'.S q = region st.S q := he.region_eq h₂.lt
    have hreg' : region st'.S src = region st.S src := he.region_eq h₁.usable.lt
    have hm := fun r => h₁.plain.moves_none (c := c) (dst := q) (q := r) hw h₁.usable
    have old : ∀ {r}, partOf st'.S.P r q → partOf st.S.P r q := fun {r} h => (he.partOf (he.old h₂.lt _ r (Nat.lt_succ_self r) h)).1 h
    refine ⟨⟨Nat.lt_of_lt_of_le h₁.usable.lt he.len, (he.sameShape h₁.usable.lt h₂.lt).2 h₅⟩, local_step hk hs h₂ id hf, ⟨fun j y hy ya r hh hr => ?_, fun r hu pl b hp ho hb => ?_, fun r hr => ?_⟩, fun l hl => ?_,
      fun l₀ hl₀ l hc ho => ?_⟩
    · have hy : (st.S.A.map fun y => if heldIn st.S.P src y.holder then { y with holder := mvTo st.S.P src q y.holder } else y)[j]? = some y := by
        rw [hS'] at hy; exact hy
      rw [List.getElem?_map] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      have za : z.active = true := by split at ya <;> exact ya
      have hn : ¬ heldIn st.S.P src z.holder := fun hh' => by
        cases hzh : z.holder with
        | frame g => rw [hzh] at hh'; exact hh'
        | place r₀ => rw [hzh] at hh'; exact h₁.plain.holds j z hz za r₀ hzh hh'
      simp only [hn, ite_false] at hh
      exact h₃.holds j z hz za r hh (old hr)
    · have hu' := (hm r).1.1 (by rw [hS'] at hu; exact hu)
      have hp' : st.S.P[r]? = some pl := ((hm r).2 hu').symm.trans (by rw [hS'] at hp; exact hp)
      exact h₃.owns r hu' pl b hp' ho (old hb)
    · rw [hS']; show (if partOf st.S.P r src then [] else st.S.D r ++ movedTo (st.S.view c) src q r) = []
      split
      · rfl
      · rw [h₃.deps r (old hr), List.nil_append]
        refine List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_
        obtain ⟨r₀, hr₀, hb⟩ := List.mem_flatMap.1 hb
        rw [show (st.S.view c).D r₀ = [] from h₁.plain.deps r₀ (of_decide_eq_true (List.mem_filter.1 hr₀).2).1] at hb; cases hb
    · rw [hreg] at hl; rw [hS']; exact ((transfer_facts hk hpre).2.2.2.2.1 l).trans (ite_eq_left hl)
    · rw [hreg'] at hl₀
      have hl₀' := mem_footprint.1 hl₀
      rw [he.corr h₂.lt _ l₀ (Nat.lt_succ_self l₀) hl₀'.1] at hc
      have ho₀ : Ordinary Θ l₀ := by
        have := h₇ l₀ hl₀; rw [hc] at this
        exact Decidable.not_not.1 fun hn => (this.1.1 hn) ho
      rw [(succ_transfer hk hs).1.1 l₀ hl₀ l hc]; exact h₆ l₀ hl₀ ho₀

end

/-! ## The whole prologue -/

/-- One leaf has one exclusive right (S1 §43, §50). -/
theorem sole_unique {S : SC} (hk : KInvCA S) {h h' f f' l : Nat} (hs : Sole S h f l) (hs' : Sole S h' f' l) : h = h' := by
  refine Decidable.byContradiction fun hne => ?_
  have h₁ := (sole_guards hk hs').2.1
  rw [(sole_guards hk hs).2.2 h' (Ne.symm hne)] at h₁; cases h₁

theorem Inst.Ready.sole {st : Shared} {f : Nat} {V₀ : Content} {i : Inst} (h : i.Ready Θ st f V₀) :
    ∀ x ∈ i.acts, ∃ b ∈ i.auths, ∀ l ∈ region st.S x, Sole st.S b f l := by
  cases i with
  | pass => exact nofun
  | fill a q vs => intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨a, .head _, fun l hl => h.1.sole hl⟩
  | move a src a' q =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, .head _, h.1.sole⟩
    · rw [List.mem_singleton.1 hx]; exact ⟨a', .tail _ (.head _), fun l hl => h.2.1.sole hl⟩

theorem Inst.Done.sole {st : Shared} {f : Nat} {V₀ : Content} {i : Inst} (h : i.Done Θ st f V₀) :
    ∀ x ∈ i.acts.getLast?, ∃ b ∈ i.auths, ∀ l ∈ region st.S x, Sole st.S b f l := by
  cases i with
  | pass => exact nofun
  | fill a q vs => intro x hx; cases hx; exact ⟨a, .head _, fun l hl => h.1.sole hl⟩
  | move a src a' q => intro x hx; cases hx; exact ⟨a', .tail _ (.head _), fun l hl => h.2.1.sole hl⟩

/-- Two places with distinct exclusive rights share no leaf. -/
theorem apart_of_sole {S : SC} (hk : KInvCA S) {b b' f f' p x : Nat} (hne : b ≠ b') (h : ∀ l ∈ region S p, Sole S b f l) (h' : ∀ l ∈ region S x, Sole S b' f' l) :
    ¬ overlap S.P p x := fun ⟨l, hl, hl'⟩ => hne (sole_unique hk (h l hl) (h' l hl'))

/-- Where the control is in the prologue, with the requests `l` left, above the continuations `k` (B4.5.2). -/
inductive InstAt (k : List (Kont Θ Empty)) : List Inst → Ctl Θ Empty → Prop where
  | first {C k' l q} : k = .seq C :: k' → q.cur = .run (.seq (insts l) C) → q.kont = k' → InstAt k l q
  | start {l q} : q.cur = .run (insts l) → q.kont = k → InstAt k l q
  | turn {i l q} : i.demand (Θ := Θ) ≠ none → q.cur = .run i.plan → q.kont = .seq (insts l) :: k → InstAt k (i :: l) q
  | passed {l q} : q.cur = .run .skip → q.kont = .seq (insts l) :: k → InstAt k l q

/-- The authorities that the other contexts do not name: those of the requests `l`, and the root authorities of the places `R`. -/
def withheld (l : List Inst) (R : List (Nat × Nat)) (b : Nat) : Prop := b ∈ l.flatMap Inst.auths ∨ b ∈ R.map (·.1)

/-- The configuration is inside a prologue, with the requests `done` done and the requests `l` left (B4.5.1–3), under the bindings `e` of the body, since the state `st₀` of the entry. Its
authorities, those of the new frame and those that it has received, have no name in the other contexts, nor have the places `R` of the frame, each with its
root authority. -/
structure PrologueInv (c f : Nat) (k : List (Kont Θ Empty)) (st₀ : Shared) (e : Env) (R : List (Nat × Nat)) (done l : List Inst) (σ : Config (Ctl Θ Empty)) : Prop where
  live : ControlLive σ
  kernel : KInvCA σ.st.S
  pos : ∃ q, σ.Q c = some q ∧ q.phase.User ∧ (q.env = e ∧ q.pay = none) ∧ InstAt k l q
  frame : ∃ B, σ.st.S.stk c = f :: B
  exist : ∀ b, withheld (done ++ l) R b → b < σ.st.S.A.length
  unstored : ∀ b, withheld (done ++ l) R b → ∀ q, ¬ HeldBy σ.st.S b q
  others : OthersIn (shown σ.st.S (withheld (done ++ l) R) fun x => x ∈ R.map (·.2)) c σ
  kept : ∀ t ∈ R, Local σ.st.S f t.1 t.2
  distinct : ((done ++ l).flatMap Inst.auths).Nodup
  grown : Extends st₀.S.P σ.st.S.P
  idle : ∀ t ∈ R, t.1 ∉ (done ++ l).flatMap Inst.auths → Plain σ.st.S t.2
  ready : ∀ i ∈ l, i.Ready Θ σ.st f st₀.V
  done : ∀ i ∈ done, i.Done Θ σ.st f st₀.V

section
variable {P : Program Θ Empty} {m : Mach} {c f : Nat} {k : List (Kont Θ Empty)} {st₀ : Shared} {e : Env} {R : List (Nat × Nat)}
  {done l : List Inst} {σ σ' : Config (Ctl Θ Empty)}

theorem PrologueInv.top (h : PrologueInv c f k st₀ e R done l σ) : (σ.st.S.view c).top = f ∧ f ∈ σ.st.S.frames := by
  obtain ⟨B, hB⟩ := h.frame
  exact ⟨SC.view_top hB, SC.mem_frames_of (c := c) (by rw [hB]; exact .head _)⟩

/-- The read of a pointer field reveals neither an authority of the prologue nor a place of the frame (B6.3.5): the first ones are held by a frame, and no derived authority covers the second ones. -/
theorem PrologueInv.masked (h : PrologueInv c f k st₀ e R done l σ) : Open σ.st.S (shown σ.st.S (withheld (done ++ l) R) fun x => x ∈ R.map (·.2)) :=
  open_shown h.kernel.1.1.2 (fun p q hq hp => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
      obtain ⟨pl, h₁, h₂, -⟩ := (h.kept t ht).place
      rwa [← EndFree.eq_of_partOf_root ⟨lt_of_getElem? h₁, by simp [parentOf, h₁, h₂]⟩ hp]) (fun x l hx hm => h.unstored x hm l hx) fun _ _ _ _ hy ya yo hp hl => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp; exact (h.kept t ht).clear h.kernel hy ya yo hl

/-- What the control asks during the prologue is the first remaining installation (B4.5.2), which has no declared failure and is legal if the administration is empty. -/
theorem prologue_asks (h : PrologueInv c f k st₀ e R done l σ) (hk : ∃ C k', k = .seq C :: k') {q : Ctl Θ Empty} (hq : σ.Q c = some q) {r : Req Θ Empty}
    (hr : request P q = some r) : ∃ i ∈ l, ∃ d, i.demand = some d ∧ r = .core d ∧ (σ.st.L = ⟨[], []⟩ → Legal c d σ.st) ∧ ¬ Fails c d σ.st := by
  obtain ⟨q₀, hq₀, hu, -, hpos⟩ := h.pos
  cases Option.some.inj (hq.symm.trans hq₀)
  obtain ⟨htop, hf⟩ := h.top
  obtain ⟨C, k', rfl⟩ := hk
  obtain ⟨ph, env, pay, cur, kk, n⟩ := q
  cases hpos with
  | first _ hcur hkt =>
    simp only at hcur hkt hu; subst hcur; subst hkt
    exfalso
    cases ph <;> first | exact hu.elim | cases hr
  | @start l _ hcur hkt =>
    simp only at hcur hkt hu; subst hcur; subst hkt
    exfalso
    cases l <;> cases ph <;> first | exact hu.elim | cases hr
  | passed hcur hkt =>
    simp only at hcur hkt hu; subst hcur; subst hkt
    exfalso
    cases ph <;> first | exact hu.elim | cases hr
  | @turn i l _ hd hcur hkt =>
    simp only at hcur hkt hu; subst hcur; subst hkt
    have hi := h.ready i (.head _)
    cases i with
    | pass => exact absurd rfl hd
    | fill a x vs =>
      have : r = .core (.write a x vs) := by cases ph <;> first | exact hu.elim | (cases hr; rfl)
      exact ⟨_, .head _, _, rfl, this, fun hL => ready_legal h.kernel hL htop hf hi rfl, id⟩
    | move a src a' x =>
      have : r = .core (.transfer a src a' x) := by cases ph <;> first | exact hu.elim | (cases hr; rfl)
      exact ⟨_, .head _, _, rfl, this, fun hL => ready_legal h.kernel hL htop hf hi rfl, id⟩

/-- **Each request of the prologue is legal at its turn** (B4.5.2; S1 §63, §67), contract included, and it has no declared failure. The administration is asked empty at this state (S2 C22): the other contexts can have changed it. -/
theorem prologue_legal (h : PrologueInv c f k st₀ e R done l σ) (hL : σ.st.L = ⟨[], []⟩) (hk : ∃ C k', k = .seq C :: k') {q : Ctl Θ Empty} (hq : σ.Q c = some q) {r : Req Θ Empty}
    (hr : request P q = some r) : ∃ i ∈ l, ∃ d, i.demand = some d ∧ r = .core d ∧ Legal c d σ.st ∧ ¬ Fails c d σ.st :=
  let ⟨i, hi, d, h₁, h₂, h₃, h₄⟩ := prologue_asks h hk hq hr
  ⟨i, hi, d, h₁, h₂, h₃ hL, h₄⟩

/-- **The prologue goes on, whatever the context that acts** (B4.5.2–3): each installation is done in the state that the previous ones have left, and what
the other contexts do does not reach its places. -/
theorem prologue_step (hP : P.Local) (hdd : DDSound Θ.ks.toK) {a : Act Θ Empty} (hi : PrologueInv c f k st₀ e R done l σ)
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    (∃ done' l', done' ++ l' = done ++ l ∧ PrologueInv c f k st₀ e R done' l' σ') ∨
      a.ctx = c ∧ l = [] ∧ ∃ q, σ.Q c = some q ∧ q.phase.User ∧ (q.env = e ∧ q.pay = none) ∧ q.cur = .run .skip ∧ q.kont = k := by
  have hc : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
  have hk' : KInvCA σ'.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons h (.nil _)) hi.kernel
  have hl' := controlLive_step (Ext.empty_lawful m) hi.live h
  have hoth := others_step hP h hi.exist (fun x hx => let ⟨t, ht, e⟩ := List.mem_map.1 hx; e ▸ (hi.kept t ht).lt) (fun _ => hi.masked) hi.others fun hl hac => by
    obtain ⟨q, hq, -, -, hpos⟩ := hi.pos
    obtain ⟨-, cl, x, hcur⟩ := launches_at h hl (hac ▸ hq)
    cases hpos with
    | first _ hc => rw [hcur] at hc; cases hc
    | start hc =>
      rw [hcur] at hc
      cases l with
      | nil => cases hc
      | cons => cases hc
    | @turn i _ _ _ hc => rw [hcur] at hc; cases i <;> cases hc
    | passed hc => rw [hcur] at hc; cases hc
  have hex : ∀ b, withheld (done ++ l) R b → b < σ'.st.S.A.length := fun b hb => Nat.lt_of_lt_of_le (hi.exist b hb) hc.auths
  obtain ⟨q, hq, hu, hbind, hpos⟩ := hi.pos
  obtain ⟨B, hB⟩ := hi.frame
  obtain ⟨htop, hf⟩ := hi.top
  have mem : ∀ {i b}, i ∈ done ++ l → b ∈ i.auths → withheld (done ++ l) R b := fun hi hb => .inl (List.mem_flatMap.2 ⟨_, hi, hb⟩)
  by_cases hac : a.ctx = c
  · subst hac
    obtain ⟨ph, env, pay, cur, kk, n⟩ := q
    -- a local step keeps the state
    have move : ∀ {q' : Ctl Θ Empty}, tauStep (⟨ph, env, pay, cur, kk, n⟩ : Ctl Θ Empty) = some q' → request P (⟨ph, env, pay, cur, kk, n⟩ : Ctl Θ Empty) = none →
        q'.phase = ph → q'.env = env ∧ q'.pay = pay → ∀ {done' l'}, done' ++ l' = done ++ l → InstAt k l' q' → (∀ i ∈ l', i ∈ l) → (∀ i ∈ done', i ∈ done ∨ i = .pass) →
        ∃ done' l', done' ++ l' = done ++ l ∧ PrologueInv a.ctx f k st₀ e R done' l' σ' := by
      intro q' ht hr hph hep done' l' he hp hsub hsub'
      obtain ⟨q'', ht', hq', hst⟩ := step_local h hq hu hr
      cases Option.some.inj (ht.symm.trans ht')
      refine ⟨done', l', he, hl', hk', ⟨q', hq', hph ▸ hu, ⟨hep.1.trans hbind.1, hep.2.trans hbind.2⟩, hp⟩,
        ⟨B, by rw [hst]; exact hB⟩, he ▸ hex, fun b hb => by rw [hst]; exact hi.unstored b (he ▸ hb), he ▸ hoth, by rw [hst]; exact hi.kept, he ▸ hi.distinct,
        by rw [hst]; exact hi.grown, by rw [he, hst]; exact hi.idle,
        fun i h => by rw [hst]; exact hi.ready i (hsub i h), fun i h => ?_⟩
      rcases hsub' i h with h | rfl
      · rw [hst]; exact hi.done i h
      · trivial
    cases hpos with
    | @first C k' l _ hk hcur hkt =>
      simp only at hcur hkt hu; subst hcur; subst hkt; subst hk
      refine .inl (move (q' := ⟨ph, env, pay, .run (insts l), .seq C :: kk, n⟩) ?_ ?_ rfl ⟨rfl, rfl⟩ rfl (.start rfl rfl) (fun _ h => h) fun _ h => .inl h)
      · cases ph <;> first | exact hu.elim | rfl
      · cases ph <;> first | exact hu.elim | rfl
    | @start l _ hcur hkt =>
      simp only at hcur hkt hu; subst hcur; subst hkt
      cases l with
      | nil => exact .inr ⟨rfl, rfl, _, hq, hu, hbind, rfl, rfl⟩
      | cons i l =>
        have ht : tauStep (⟨ph, env, pay, .run (insts (i :: l)), kk, n⟩ : Ctl Θ Empty) = some ⟨ph, env, pay, .run i.plan, .seq (insts l) :: kk, n⟩ := by
          cases ph <;> first | exact hu.elim | rfl
        have hr : request P (⟨ph, env, pay, .run (insts (i :: l)), kk, n⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
        by_cases hd : i.demand (Θ := Θ) = none
        · have : i = .pass := by cases i <;> first | rfl | cases hd
          subst this
          exact .inl (move ht hr rfl ⟨rfl, rfl⟩ (done' := done ++ [.pass]) (l' := l) (by simp) (.passed rfl rfl) (fun i h => .tail _ h) fun i h => by
            rcases List.mem_append.1 h with h | h
            · exact .inl h
            · exact .inr (List.mem_singleton.1 h))
        · exact .inl (move ht hr rfl ⟨rfl, rfl⟩ rfl (.turn hd rfl rfl) (fun _ h => h) fun _ h => .inl h)
    | @passed l _ hcur hkt =>
      simp only at hcur hkt hu; subst hcur; subst hkt
      refine .inl (move (q' := ⟨ph, env, pay, .run (insts l), k, n⟩) ?_ ?_ rfl ⟨rfl, rfl⟩ rfl (.start rfl rfl) (fun _ h => h) fun _ h => .inl h)
      · cases ph <;> first | exact hu.elim | rfl
      · cases ph <;> first | exact hu.elim | rfl
    | @turn i l _ hdm hcur hkt =>
      simp only at hcur hkt hu; subst hcur; subst hkt
      have hready := hi.ready i (.head _)
      have ht : tauStep (⟨ph, env, pay, .run i.plan, .seq (insts l) :: k, n⟩ : Ctl Θ Empty) = none := by
        cases i <;> first | exact absurd rfl hdm | (cases ph <;> first | exact hu.elim | rfl)
      obtain ⟨d, o, hr, hs, hq'⟩ := step_request h hq hu ht
      have hq' := hq' (by cases i <;> first | exact absurd rfl hdm | nofun)
      have hd : i.demand = some d := by
        cases i <;> first | exact absurd rfl hdm | (cases ph <;> first | exact hu.elim | (cases hr; rfl))
      have hq' : σ'.Q a.ctx = some ⟨ph, env, pay, .run .skip, .seq (insts l) :: k, n⟩ := by
        rw [hq']
        cases i <;> cases hd <;> cases ph <;> first | exact hu.elim | rfl
      have hstk : σ'.st.S.stk a.ctx = f :: B := by
        rw [← hB]
        have := succ_stk hi.kernel hs
        cases i <;> cases hd <;> exact this a.ctx
      have hf' : f ∈ σ'.st.S.frames := SC.mem_frames_of (c := a.ctx) (by rw [hstk]; exact .head _)
      have hnone : ∀ b, ¬ d.Names b ∧ ¬ d.Derives b := fun b => by cases i <;> cases hd <;> exact ⟨id, id⟩
      -- the places of the request, and those of another one, are apart
      have hdist := hi.distinct
      rw [List.flatMap_append, List.flatMap_cons] at hdist
      obtain ⟨-, d₂, d₃⟩ := List.nodup_append.1 hdist
      obtain ⟨-, -, d₄⟩ := List.nodup_append.1 d₂
      have htar : ∀ p ∈ d.targets, p ∈ i.acts := by cases i <;> cases hd <;> exact fun p h => h
      have hap : ∀ {x b}, (∀ b' ∈ i.auths, b' ≠ b) → (∀ l ∈ region σ.st.S x, Sole σ.st.S b f l) → ∀ p ∈ d.targets, ¬ overlap σ.st.S.P p x :=
        fun {x b} hne hx p hp => by
          obtain ⟨b', hb', hs'⟩ := hready.sole p (htar p hp)
          exact apart_of_sole hi.kernel (hne b' hb') hs' hx
      have happ : done ++ i :: l = done ++ [i] ++ l := by simp
      refine .inl ⟨done ++ [i], l, happ.symm, hl', hk', ⟨_, hq', hu, hbind, .passed rfl rfl⟩, ⟨B, hstk⟩, happ ▸ hex,
        fun b hb => unstored_step hs (hi.exist b (happ ▸ hb)) (hi.unstored b (happ ▸ hb)) fun _ _ e => (hnone b).1 (e ▸ rfl), happ ▸ hoth,
        fun t ht => local_step hi.kernel hs (hi.kept t ht) (hnone _).2 hf', happ ▸ hi.distinct, hi.grown.trans (succ_extends hs), fun t ht hn => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [← happ] at hn
        exact plain_step hi.kernel hs (hi.kept t ht).lt (hi.idle t ht hn) (hap (x := t.2) (b := t.1) (fun b' hb' e => hn (e ▸ List.mem_flatMap.2 ⟨i, List.mem_append_right _ (.head _), hb'⟩)) fun l hl => (hi.kept t ht).sole hl)
      · refine ready_step hi.kernel hk' hs (hi.ready j (.tail _ hj)) ⟨fun b _ => hnone b, fun x hx => ?_⟩ hf'
        obtain ⟨b, hb, hs'⟩ := (hi.ready j (.tail _ hj)).sole x hx
        exact hap (fun b' hb' => d₄ b' hb' b (List.mem_flatMap.2 ⟨j, hj, hb⟩)) hs'
      · rcases List.mem_append.1 hj with hj | hj
        · refine done_step hi.kernel hk' hs (hi.done j hj) (fun b _ => (hnone b).2) (fun x hx => ?_) hf'
          obtain ⟨b, hb, hs'⟩ := (hi.done j hj).sole x hx
          exact hap (fun b' hb' e => d₃ b (List.mem_flatMap.2 ⟨j, hj, hb⟩) b' (List.mem_append_left _ hb') e.symm) hs'
        · rw [List.mem_singleton.1 hj]; exact ready_done hi.kernel hf' hready hd hs
  · -- another context
    have hq' : σ'.Q c = some q := others_kept hi.live h (Ne.symm hac) hq
    have hstk : σ'.st.S.stk c = f :: B := by
      rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel h hq hu hq' hu with ⟨h, -⟩ | ⟨-, h⟩ | ⟨f, h, -⟩
      · exact h.trans hB
      · exact absurd (congrArg List.length h) (by simp)
      · exact absurd (congrArg List.length h) (by simp)
    have hf' : f ∈ σ'.st.S.frames := SC.mem_frames_of (c := c) (by rw [hstk]; exact .head _)
    obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
      cases h with
      | tau h | op h | failed h | complete h => exact ⟨_, h⟩
    rcases (step_effect h hq₀).2 with e | ⟨d, o, hr, hs⟩
    · exact .inl ⟨done, l, rfl, hl', hk', ⟨q, hq', hu, hbind, hpos⟩, ⟨B, hstk⟩, hex, by rw [e]; exact hi.unstored, hoth, by rw [e]; exact hi.kept, hi.distinct, by rw [e]; exact hi.grown, by rw [e]; exact hi.idle,
        by rw [e]; exact hi.ready, by rw [e]; exact hi.done⟩
    · have hd := OthersIn.asks hi.others hac hq₀ hr
      have hnt : (σ.st.S.view a.ctx).top ≠ f := fun e => by
        have hlive : σ.st.S.Live a.ctx := (hi.live _).1 (by rw [hq₀]; nofun)
        have := view_top_mem (hi.kernel.1.1.1.nonempty _ hlive)
        rw [e] at this
        exact hac (ReparentAux.stk_unique hi.kernel.1.1.1.nodup this (by rw [hB]; exact .head _))
      have hpre := (kout_ok hs.1 hs.2.2.1).1
      have hnames : ∀ b, withheld (done ++ l) R b → ¬ d.Names b ∧ ¬ d.Derives b := fun b hb => by
        rcases hd.symm with ⟨t, rfl⟩ | hd
        · exact ⟨id, id⟩
        exact hd.not_named fun h => h.2 hb
      refine .inl ⟨done, l, rfl, hl', hk', ⟨q, hq', hu, hbind, hpos⟩, ⟨B, hstk⟩, hex, fun b hb => unstored_step hs (hi.exist b hb) (hi.unstored b hb) fun _ _ e => (hnames b hb).1 (e ▸ rfl), hoth,
        fun t ht => local_step hi.kernel hs (hi.kept t ht) (hnames _ (.inr (List.mem_map_of_mem ht))).2 hf', hi.distinct,
        hi.grown.trans (succ_extends hs), fun t ht hn => plain_step hi.kernel hs (hi.kept t ht).lt (hi.idle t ht hn) (sole_apart hi.kernel (fun l hl => (hi.kept t ht).sole hl) hpre hnt),
        fun j hj => ?_, fun j hj => ?_⟩
      · refine ready_step hi.kernel hk' hs (hi.ready j hj) ⟨fun b hb => hnames b (mem (List.mem_append_right _ hj) hb), fun x hx => ?_⟩ hf'
        obtain ⟨b, -, hs'⟩ := (hi.ready j hj).sole x hx
        exact sole_apart hi.kernel hs' hpre hnt
      · refine done_step hi.kernel hk' hs (hi.done j hj) (fun b hb => (hnames b (mem (List.mem_append_left _ hj) hb)).2) (fun x hx => ?_) hf'
        obtain ⟨b, -, hs'⟩ := (hi.done j hj).sole x hx
        exact sole_apart hi.kernel hs' hpre hnt

end

/-! ## The entry of an activation (B4.5.1–3) -/

/-- The value at `src` has the ordered shape `s` (S1 §63.2; B4.5.2): it corresponds to this shape wherever a later state places it. -/
def Shaped (P : List Place) (src : Nat) (s : UnitShape) : Prop := ∀ P' b, Extends P P' → Grafted P' b s → SameShape P' src b

namespace Func
variable (F : Func Θ Empty)

/-- The installation of one written operand in the frame that starts at `a` and `p` (B4.4.1). -/
def inst (a p : Nat) (v : Nat × LVal) : Inst := match (F.sig.params[v.1]?).map Param.mode, v.2 with
  | some .move, .desig b src => .move b src (a + F.home v.1) (p + F.place (F.home v.1))
  | some .copy, .data vs => .fill (a + F.home v.1) (p + F.place (F.home v.1)) vs
  | _, _ => .pass

/-- The requests of a prologue (B4.5.1–3): the provider, then the written operands in the textual order. -/
def steps (a p : Nat) (t : Entering) : List Inst := .fill a p [F.schema.cell] :: t.args.map (F.inst a p)

end Func

/-- The prologue of a function issues these requests (B4.4.1, B4.5.1–3). -/
theorem prologue_eq {F : Func Θ Empty} {a p : Nat} {t : Entering} (hf : t.Fits F.sig) : F.prologue a p t = insts (F.steps a p t) := by
  have key : ∀ l : List (Nat × LVal), (∀ v ∈ l, OptP (F.sig.params[v.1]?) (fun q => if q.mode = .copy then v.2.data?.isSome else v.2.desig?.isSome) False) →
      l.foldr (fun v q => .seq (F.installs a p v) q) (.skip : Plan Θ Empty) = insts (l.map (F.inst a p)) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons v l ih =>
      intro h
      show Plan.seq _ _ = Plan.seq _ _
      rw [ih fun w hw => h w (.tail _ hw)]
      congr 1
      have hv := h v (.head _)
      unfold Func.installs Func.inst Func.designate
      cases hp : F.sig.params[v.1]? with
      | none => rfl
      | some q =>
        rw [hp] at hv
        obtain ⟨i, w⟩ := v
        cases hm : q.mode <;> cases w <;> simp_all [OptP, LVal.data?, LVal.desig?, Inst.plan]
  show Plan.seq _ _ = Plan.seq _ _
  rw [key _ hf.2.1]; rfl

/-- What the caller establishes on the operands before the O6 (B4.5.2), on the public signature: each direct source is usable, `Init`, without a pin, moves
alone, and has the ordered shape of its parameter. -/
def OperandsReady (Θ : Contracts) (S : SC) (g : Sig) (t : Entering) : Prop :=
  ∀ v ∈ t.args, ∀ q, g.params[v.1]? = some q → q.mode = .move → ∀ b src, v.2 = .desig b src →
    S.flat.Usable src ∧ (∀ l ∈ region S src, S.I l = .init) ∧ (∀ l ∈ region S src, ¬ Θ.ks.toK.Pinned l ∧ S.flat.pin l = false) ∧ Plain S src ∧ Shaped S.P src q.shape

/-- The representation contract of an installation (B1.4.2–5, B3.9.1; S2 C35), on the frame that is created: the content of the provider and those of
the copies are valid on their leaves, one for each leaf, and the leaves of a direct source and of its local have one class and one type; none
is `Synchronized`. The kernel checks none of this. -/
def Represented (st : Shared) (a p : Nat) (F : Func Θ Empty) (t : Entering) : Prop := ∀ i ∈ F.steps a p t, match i with
  | .fill _ q vs => vs.length = (region st.S q).length ∧ (∀ l ∈ region st.S q, ∀ v, assoc (region st.S q) vs l = some v → Θ.Valid l v) ∧ Unsynced Θ st.S q
  | .move _ src _ q => HXfer Θ st.S.P src q ∧ Unsynced Θ st.S src ∧ Unsynced Θ st.S q
  | .pass => True

/-- The locals of two parameters passed by value are two places of the frame (B4.5.1–2). -/
theorem home_lt_home {F : Func Θ Empty} {i j : Nat} {q : Param} (hi : F.sig.params[i]? = some q) (hq : q.mode.byValue) (hij : i < j) : F.home i < F.home j := by
  have hlt := List.getElem?_eq_some_iff.1 hi
  unfold Func.home
  have : F.sig.params.take j = F.sig.params.take i ++ (F.sig.params.take j).drop i := by
    have h := (List.take_append_drop i (F.sig.params.take j)).symm
    rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)] at h
  rw [this, List.filter_append, List.length_append]
  have : 0 < (((F.sig.params.take j).drop i).filter (·.mode.byValue)).length := by
    refine List.length_pos_iff.2 fun e => ?_
    have hm : q ∈ (F.sig.params.take j).drop i := by
      refine List.mem_iff_getElem?.2 ⟨0, ?_⟩
      rw [List.getElem?_drop, Nat.add_zero, List.getElem?_take_of_lt hij, hi]
    have := (List.filter_eq_nil_iff.1 e) q hm
    exact this hq
  omega

/-- The local of a parameter passed by value has the shape of this parameter (B4.5.1). -/
theorem parts_home {F : Func Θ Empty} {i : Nat} {q : Param} (hi : F.sig.params[i]? = some q) (hq : q.mode.byValue) : F.parts[F.home i]? = some q.shape := by
  have hsplit : F.sig.params = F.sig.params.take i ++ q :: F.sig.params.drop (i + 1) := by
    have hlt := List.getElem?_eq_some_iff.1 hi
    rw [← hlt.2, ← List.drop_eq_getElem_cons hlt.1, List.take_append_drop]
  have hh : F.homes = ((F.sig.params.take i).filter (·.mode.byValue)).map (·.shape) ++ q.shape :: ((F.sig.params.drop (i + 1)).filter (·.mode.byValue)).map (·.shape) := by
    unfold Func.homes
    conv => lhs; rw [hsplit]
    rw [List.filter_append, List.filter_cons_of_pos (p := fun x : Param => x.mode.byValue) hq, List.map_append, List.map_cons]
  unfold Func.parts Func.home
  rw [hh, show 1 + F.schema.slots + ((F.sig.params.take i).filter (·.mode.byValue)).length =
    (F.schema.slots + ((F.sig.params.take i).filter (·.mode.byValue)).length) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left, List.append_assoc,
    List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
  rfl

/-- A place of the new frame is a plain place after the O6 (S1 §72): nothing that existed can be held or owned there. -/
theorem frame_plain {F : Func Θ Empty} (hF : F.Formed) {S : SC} (hk : KInvCA S) {c : Nat} {ps : List Nat}
    {k : Nat} (hkl : k < F.parts.length) : Plain (enterEffC S c ps (F.frame.at S.P.length)) (S.P.length + F.place k) := by
  obtain ⟨s, hs⟩ : ∃ s, F.parts[k]? = some s := ⟨_, List.getElem?_eq_getElem hkl⟩
  have hg := Func.grafted (c := c) (ps := ps) hF (parents_before hk.1.1.2) hs
  have new : ∀ {r}, partOf (enterEffC S c ps (F.frame.at S.P.length)).P r (S.P.length + F.place k) → S.P.length ≤ r := fun hr => by
    have := ((hg.part (hF.2.2.2.1 s (List.mem_of_getElem? hs))).1 hr).1; omega
  refine ⟨fun j y hy ya q hh hq => ?_, fun q hu pl r hp ho hr => ?_, fun r hr => ite_eq_left (new hr)⟩
  · rcases enter_get (s := S.view c) hy with ⟨-, y₀, hy₀, rfl⟩ | ⟨-, i, -, rfl⟩
    · split at hh
      · cases hh
      · rename_i hn; simp only [hn, ite_false] at ya
        have := hk.1.1.2.holders j y₀ hy₀ ya; rw [hh] at this
        exact absurd this.lt (Nat.not_lt.2 (new hq))
    · cases hh
  · rcases enterP_get (s := S.view c) hp with ⟨-, hp₀⟩ | ⟨-, i, -, -, rfl⟩
    · exact absurd (hk.1.1.2.owners.2.1 q pl r hp₀ ho) (Nat.not_lt.2 (new hr))
    · cases ho

/-- The places of the frame that starts at `a` and `p`, each with its root authority (B4.5.1). -/
def Func.lodging (F : Func Θ Empty) (a p : Nat) : List (Nat × Nat) := (List.range F.parts.length).map fun k => (a + k, p + F.place k)

/-- **The entry of an elaborated site leaves its prologue ready** (B4.5.1–3): the installations of the callee are ready in the state of the O6, from
what the site yields, from the public facts on the operands and from the representation contract. No installation is assumed legal. -/
theorem prologue_enters {F : Func Θ Empty} (hF : F.Formed) {st st' : Shared} {c f N : Nat} {t : Entering} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S)
    (hs : Succ c (.enter (t.ceded F.sig) F.frame : Demand Θ) st o w st') (hf : t.Fits F.sig) (hnd : (t.ceded F.sig).Nodup)
    (hg : ∀ v ∈ t.args, ∀ p₀, F.sig.params[v.1]? = some p₀ → ∀ md, p₀.mode.yields = some md → ∃ a p, v.2 = .desig a p ∧ Given st.S f N md a p)
    (hop : OperandsReady Θ st.S F.sig t) (hrep : Represented st' st.S.A.length st.S.P.length F t) :
    (∀ i ∈ F.steps st.S.A.length st.S.P.length t, i.Ready Θ st' st.S.nF st.V) ∧
      ((F.steps st.S.A.length st.S.P.length t).flatMap Inst.auths).Nodup ∧
      ∀ b ∈ (F.steps st.S.A.length st.S.P.length t).flatMap Inst.auths, b < st'.S.A.length ∧ (b ∈ t.ceded F.sig ∨ st.S.A.length ≤ b) := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = enterEffC st.S c (t.ceded F.sig) (F.frame.at st.S.P.length) := hS
  have hpre : EnterPreC st.S c (t.ceded F.sig) (F.frame.at st.S.P.length) := hpre
  have hV : st'.V = st.V := hs.2.2.2.1
  have he := enterEffC_effect hpre
  rw [← hS] at he
  have hw : WF3 st.S.flat := hk.1.1.2
  have hext := succ_extends hs
  have hparts : 0 < F.parts.length := by rw [Func.parts_length]; omega
  have hA' : st'.S.A.length = st.S.A.length + F.parts.length := by rw [he.auths, Func.roots hF]
  -- a local of the frame
  have home : ∀ {k}, k < F.parts.length → Local st'.S st.S.nF (st.S.A.length + k) (st.S.P.length + F.place k) ∧ Plain st'.S (st.S.P.length + F.place k) ∧
      ∀ l ∈ region st'.S (st.S.P.length + F.place k), st'.S.I l = .uninit := fun {k} hkl => by
    have := frame_placed hF hk hpre hkl
    rw [← hS] at this
    exact ⟨this.1, by rw [hS]; exact frame_plain hF hk hkl, fun l hl => (this.2 l hl).2⟩
  have hlt : ∀ {i q}, F.sig.params[i]? = some q → q.mode.byValue → F.home i < F.parts.length := fun hi hq => by
    have := F.home_lt hi hq; have := F.parts_length; omega
  -- the authority of a direct source is yielded
  have hyield : ∀ v ∈ t.args, ∀ {b}, F.sig.yields v = some b → b ∈ t.ceded F.sig := fun v hv b hb => by
    simp only [Entering.ceded, List.append_assoc]
    exact List.mem_append_left _ (List.mem_filterMap.2 ⟨v, hv, hb⟩)
  have source : ∀ v ∈ t.args, ∀ q, F.sig.params[v.1]? = some q → q.mode = .move → ∀ b src, v.2 = .desig b src →
      b ∈ t.ceded F.sig ∧ b < st.S.A.length ∧ Source Θ.ks.toK st'.S st.S.nF b src ∧ Shaped st.S.P src q.shape ∧ src < st.S.P.length := by
    intro v hv q hq hm b src hd
    have hby : b ∈ t.ceded F.sig := hyield v hv (by unfold Sig.yields; rw [hq, Option.bind_some, hm, hd]; rfl)
    obtain ⟨b', p', hd', hgv⟩ := hg v hv q hq .modify (by rw [hm]; rfl)
    rw [hd] at hd'; cases hd'
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hop v hv q hq hm b src hd
    have hreg : region st'.S src = region st.S src := hext.region_eq h₁.lt
    obtain ⟨ls, ⟨y, hy, ya, yo, yh, ym, yl⟩, hls⟩ := hgv.held
    obtain ⟨y', hy', hy''⟩ := he.yielded b hby
    cases Option.some.inj (hy.symm.trans hy')
    have hold : ∀ {l}, l ∈ region st.S src → st'.S.I l = st.S.I l := fun hl => by
      rw [hS]; exact ite_eq_right (Nat.not_le.2 (mem_footprint.1 hl).1)
    refine ⟨hby, lt_of_getElem? hy, ⟨⟨ls, ⟨_, hy'', ya, yo, rfl, ym, yl⟩, fun l => by rw [hreg]; exact hls l⟩, childless_step hs hgv.childless id nofun,
      (succ_usable hk hs h₁.lt).2 ⟨h₁, id⟩, fun l hl => ?_, fun l hl => ?_, plain_step hk hs h₁.lt h₄ nofun⟩, h₅, h₁.lt⟩
    · rw [hreg] at hl; rw [hold hl]; exact h₂ l hl
    · rw [hreg] at hl
      refine ⟨(h₃ l hl).1, ?_⟩
      have := (h₃ l hl).2
      unfold S3.pin at this ⊢
      rw [show st'.S.flat.pins = st.S.flat.pins from he.pins]; exact this
  -- the shape of a yielded operand
  have cases_ : ∀ v ∈ t.args, (F.inst st.S.A.length st.S.P.length v = .pass) ∨
      (∃ q vs, F.sig.params[v.1]? = some q ∧ q.mode = .copy ∧ v.2 = .data vs ∧ F.inst st.S.A.length st.S.P.length v =
        .fill (st.S.A.length + F.home v.1) (st.S.P.length + F.place (F.home v.1)) vs) ∨
      ∃ q b src, F.sig.params[v.1]? = some q ∧ q.mode = .move ∧ v.2 = .desig b src ∧ F.inst st.S.A.length st.S.P.length v =
        .move b src (st.S.A.length + F.home v.1) (st.S.P.length + F.place (F.home v.1)) := by
    intro v _
    unfold Func.inst
    cases hp : F.sig.params[v.1]? with
    | none => exact .inl rfl
    | some q =>
      cases hm : q.mode <;> cases hd : v.2 <;> simp only [Option.map_some, hm] <;> first
        | exact .inl rfl
        | exact .inl trivial
        | exact .inr (.inl ⟨q, _, rfl, hm, rfl, rfl⟩)
        | exact .inr (.inr ⟨q, _, _, rfl, hm, rfl, rfl⟩)
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · have hr := hrep i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · obtain ⟨h₁, h₂, -⟩ := home hparts
      exact ⟨h₁, h₂, hr⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hi
      rcases cases_ v hv with h | ⟨q, vs, hq, hm, hd, h⟩ | ⟨q, b, src, hq, hm, hd, h⟩ <;> rw [h] at hr ⊢
      · trivial
      · obtain ⟨h₁, h₂, -⟩ := home (hlt hq (by rw [hm]; rfl))
        exact ⟨h₁, h₂, hr⟩
      · have hby : q.mode.byValue := by rw [hm]; rfl
        obtain ⟨h₁, h₂, h₃⟩ := home (hlt hq hby)
        obtain ⟨-, -, hsrc, hsh, hsl⟩ := source v hv q hq hm b src hd
        refine ⟨hsrc, h₁, h₂, fun l hl => by rw [h₃ l hl]; nofun, ?_, fun l _ _ => by rw [hV], hr⟩
        refine hsh _ _ hext ?_
        rw [hS]; exact Func.grafted hF (parents_before hw) (parts_home hq hby)
  · have hnd₁ : (t.args.map (·.1)).Nodup := (hf.1.nodup_iff).2 List.nodup_range
    have hnd₂ : (t.args.filterMap F.sig.yields).Nodup := by
      unfold Entering.ceded at hnd; rw [List.append_assoc] at hnd; exact (List.nodup_append.1 hnd).1
    have key : ∀ l : List (Nat × LVal), (∀ v ∈ l, v ∈ t.args) → (l.map (·.1)).Nodup → (l.filterMap F.sig.yields).Nodup →
        (l.flatMap fun v => (F.inst st.S.A.length st.S.P.length v).auths).Nodup ∧
          ∀ b ∈ l.flatMap (fun v => (F.inst st.S.A.length st.S.P.length v).auths),
            (b < st.S.A.length ∧ b ∈ l.filterMap F.sig.yields) ∨ ∃ v ∈ l, ∃ q, F.sig.params[v.1]? = some q ∧ q.mode.byValue ∧ b = st.S.A.length + F.home v.1 := by
      intro l
      induction l with
      | nil => exact fun _ _ _ => ⟨.nil, nofun⟩
      | cons v l ih =>
        intro hm hn hy
        obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 hn
        have hy' : (l.filterMap F.sig.yields).Nodup := hy.sublist ((List.sublist_cons_self v l).filterMap _)
        obtain ⟨i₁, i₂⟩ := ih (fun w hw => hm w (.tail _ hw)) n₂ hy'
        rw [List.flatMap_cons]
        have lift : ∀ b ∈ l.flatMap (fun v => (F.inst st.S.A.length st.S.P.length v).auths),
            (b < st.S.A.length ∧ b ∈ (v :: l).filterMap F.sig.yields) ∨ ∃ w ∈ v :: l, ∃ q, F.sig.params[w.1]? = some q ∧ q.mode.byValue ∧ b = st.S.A.length + F.home w.1 := by
          intro b hb
          rcases i₂ b hb with ⟨h₁, h₂⟩ | ⟨w, hw, h⟩
          · exact .inl ⟨h₁, ((List.sublist_cons_self v l).filterMap _).subset h₂⟩
          · exact .inr ⟨w, .tail _ hw, h⟩
        -- the local of `v` is not one of the others
        have fresh : ∀ {q}, F.sig.params[v.1]? = some q → q.mode.byValue → st.S.A.length + F.home v.1 ∉ l.flatMap fun v => (F.inst st.S.A.length st.S.P.length v).auths := by
          intro q hq hby hmem
          rcases i₂ _ hmem with ⟨h₁, -⟩ | ⟨w, hw, q', hq', hby', e⟩
          · omega
          · have hne : v.1 ≠ w.1 := fun e => n₁ (List.mem_map.2 ⟨w, hw, e.symm⟩)
            rcases Nat.lt_or_gt_of_ne hne with h | h
            · have := home_lt_home hq hby h; omega
            · have := home_lt_home hq' hby' h; omega
        rcases cases_ v (hm v (.head _)) with h | ⟨q, vs, hq, hmo, hd, h⟩ | ⟨q, b, src, hq, hmo, hd, h⟩ <;> rw [h]
        · exact ⟨i₁, lift⟩
        · have hby : q.mode.byValue := by rw [hmo]; rfl
          exact ⟨List.nodup_cons.2 ⟨fresh hq hby, i₁⟩, List.forall_mem_cons.2 ⟨.inr ⟨v, .head _, q, hq, hby, rfl⟩, lift⟩⟩
        · have hby : q.mode.byValue := by rw [hmo]; rfl
          have hyv : F.sig.yields v = some b := by unfold Sig.yields; rw [hq, Option.bind_some, hmo, hd]; rfl
          have hbl := (source v (hm v (.head _)) q hq hmo b src hd).2.1
          rw [List.filterMap_cons, hyv] at hy
          have hb : b ∉ l.flatMap fun v => (F.inst st.S.A.length st.S.P.length v).auths := fun hmem => by
            rcases i₂ _ hmem with ⟨-, h₂⟩ | ⟨w, -, q', -, -, e⟩
            · exact (List.nodup_cons.1 hy).1 h₂
            · omega
          refine ⟨List.nodup_cons.2 ⟨fun hmem => ?_, List.nodup_cons.2 ⟨fresh hq hby, i₁⟩⟩, List.forall_mem_cons.2 ⟨.inl ⟨hbl, ?_⟩, List.forall_mem_cons.2
            ⟨.inr ⟨v, .head _, q, hq, hby, rfl⟩, lift⟩⟩⟩
          · rcases List.mem_cons.1 hmem with e | hmem
            · omega
            · exact hb hmem
          · rw [List.filterMap_cons, hyv]; exact .head _
    obtain ⟨k₁, k₂⟩ := key t.args (fun _ h => h) hnd₁ hnd₂
    unfold Func.steps
    rw [List.flatMap_cons, List.flatMap_map]
    refine List.nodup_cons.2 ⟨fun hmem => ?_, k₁⟩
    rcases k₂ _ hmem with ⟨h, -⟩ | ⟨v, -, q, -, -, e⟩
    · exact Nat.lt_irrefl _ h
    · unfold Func.home at e; omega
  · intro b hb
    obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [List.mem_singleton.1 hb]; exact ⟨by omega, .inr (Nat.le_refl _)⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hi
      rcases cases_ v hv with h | ⟨q, vs, hq, hm, hd, h⟩ | ⟨q, b', src, hq, hm, hd, h⟩ <;> rw [h] at hb
      · cases hb
      · have := hlt hq (by rw [hm]; rfl)
        rw [List.mem_singleton.1 hb]; exact ⟨by omega, .inr (Nat.le_add_right ..)⟩
      · have := hlt hq (by rw [hm]; rfl)
        obtain ⟨h₁, h₂, -⟩ := source v hv q hq hm b' src hd
        rcases List.mem_cons.1 hb with rfl | hb
        · exact ⟨by omega, .inl h₁⟩
        · rw [List.mem_singleton.1 hb]; exact ⟨by omega, .inr (Nat.le_add_right ..)⟩

/-! ## The installation on the executions (B4.5.1–3) -/

section
variable {P : Program Θ Empty} {m : Mach} {c : Nat} {σ σ' : Config (Ctl Θ Empty)}

/-- At its call, a site has done all its stages (B4.4.2). -/
theorem site_at_call {g : Sig} {s : Site Θ Empty} {K : List (Kont Θ Empty)} {f : Nat} {B : List Nat} {N M : Nat} {done l : List (SiteStage Θ Empty)}
    {au : List (Nat × Nat)} {v : Env} {q : Ctl Θ Empty} (hi : SiteInv g s c K f B N M done l au v σ) (hq : σ.Q c = some q)
    (hcur : q.cur = .run (.call (s.call g))) (hk : q.kont.length = K.length) : done = s.stages g ∧ l = [] := by
  obtain ⟨q₀, hq₀, -, -, hpos⟩ := hi.pos
  cases Option.some.inj (hq.symm.trans hq₀)
  have hl : l = [] := by
    cases hpos with
    | start h => cases l with
      | nil => rfl
      | cons t l => rw [hcur] at h; cases h
    | inside h =>
      obtain ⟨M', K', h₁, h₂, -⟩ := h
      have := congrArg List.length h₂
      rw [h₁, List.length_append] at hk
      simp only [List.length_map, List.length_cons] at this; omega
    | asking h => rw [hcur] at h; cases h
    | passed h => rw [hcur] at h; cases h
  exact ⟨by rw [hi.stages, hl, List.append_nil], hl⟩

/-- The first configuration of a site at its call has the complete inventory (B4.4.1–2), from the start of the site on. -/
theorem site_called (hP : P.Local) (hdd : DDSound Θ.ks.toK) {g : Sig} {s : Site Θ Empty} {K : List (Kont Θ Empty)} {f : Nat} {B : List Nat} {N M : Nat}
    (hs : s.Formed g) (hn : s.Names (upTo N M)) {σ₀ : Config (Ctl Θ Empty)} {v₀ : Env} (hi : SiteInv g s c K f B N M [] (s.stages g) [] v₀ σ₀)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ))
    (hbefore : ∀ x ∈ h, ∀ q, x.1.Q c = some q → q.cur ≠ .run (.call (s.call g)) ∧ ∀ w, q.cur ≠ .leave w) {q : Ctl Θ Empty} (hq : σ.Q c = some q)
    (hcur : q.cur = .run (.call (s.call g))) (hk : q.kont.length = K.length) : ∃ au v, SiteInv g s c K f B N M (s.stages g) [] au v σ := by
  rcases site_run hP hdd hs hn hr rfl hi with ⟨-, h⟩ | ⟨h₁, h₂, σ₁, he, -, hr₂, -, h⟩
  · obtain ⟨done, l, au, v, h⟩ := h _ (.inl rfl)
    obtain ⟨rfl, rfl⟩ := site_at_call h hq hcur hk
    exact ⟨au, v, h⟩
  · cases hr₂ with
    | nil =>
      rcases h with ⟨au, v, q', h, -⟩ | ⟨q', w, hq', hc', -⟩
      · exact ⟨au, v, h⟩
      · cases Option.some.inj (hq.symm.trans hq'); rw [hcur] at hc'; cases hc'
    | cons hst hr₂ =>
      have hb := hbefore _ (by rw [he]; exact List.mem_append_right _ (.head _))
      rcases h with ⟨_, _, q', -, hq', hc', -⟩ | ⟨q', w, hq', hc', -⟩
      · exact absurd hc' (hb q' hq').1
      · exact absurd hc' ((hb q' hq').2 w)

/-- The value of a leaf has the shape of a leaf, a part of a structure included (S1 §63.2). -/
theorem shaped_leaf {P : List Place} {src : Nat} (hl : isLeaf P src) (hlt : src < P.length) : Shaped P src [(none, 0)] := by
  intro P' b he hg
  have h₁ : kids P' src = [] := by rw [he.kids hlt]; exact (kids_nil_iff ..).2 hl
  have h₂ : kids P' b = [] := by have := hg.kids (j := 0) Nat.one_pos; rw [Nat.add_zero] at this; rw [this]; rfl
  have hlt' : src < P'.length := Nat.lt_of_lt_of_le hlt he.len
  have hb : b < P'.length := by have := hg.fits; simp only [List.length_singleton] at this; omega
  have hc : corr P' src b src = some b := corr_src ..
  have only : ∀ {x r}, kids P' x = [] → partOf P' r x → r = x := fun hx hr => partOf_leaf ((kids_nil_iff ..).1 hx) hr
  refine ⟨fun r _ hr => ?_, fun z _ hz => ⟨src, List.mem_range.2 hlt', ⟨hlt', .inl rfl⟩, ?_⟩⟩
  · rw [only h₁ hr, hc]; show (kids P' b).length = _; rw [h₁, h₂]
  · rw [only h₂ hz]; exact hc

/-- What follows the prologue of the activation that the call of `q` opens (B4.5.1): the body, in the block of its returns, then the end of the
invocation and the caller. -/
def afterPrologue (F : Func Θ Empty) (a p : Nat) (I : Invocation) (k : List (Kont Θ Empty)) : List (Kont Θ Empty) :=
  .seq (.block F.schema.ret none (F.body.rebase a p)) :: .frame I :: k

/-- **The O6 of an elaborated site opens a prologue that is ready** (B4.5.1–3): `PrologueInv` holds in the state that the actual entry has left. -/
theorem site_installs {g : Sig} {s : Site Θ Empty} {K : List (Kont Θ Empty)} {f : Nat} {B : List Nat} {N M : Nat} {au : List (Nat × Nat)} {v : Env}
    {q : Ctl Θ Empty} {F : Func Θ Empty} {t : Entering} {a : Act Θ Empty} (hdd : DDSound Θ.ks.toK) (hs : s.Formed g)
    (hi : SiteInv g s c K f B N M (s.stages g) [] au v σ) (hq : σ.Q c = some q) (hcur : q.cur = .run (.call (s.call g)))
    (hent : P.entering q.env (s.call g) = some (F, t)) (hsig : F.sig = g) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hac : a.ctx = c)
    (hop : OperandsReady Θ σ.st.S F.sig t) (hrep : Represented σ'.st σ.st.S.A.length σ.st.S.P.length F t) :
    ∃ I : Invocation, I.frame = σ.st.S.nF ∧ PrologueInv c σ.st.S.nF (afterPrologue F σ.st.S.A.length σ.st.S.P.length I q.kont) σ'.st (F.env σ.st.S.A.length σ.st.S.P.length t)
      (F.lodging σ.st.S.A.length σ.st.S.P.length) [] (F.steps σ.st.S.A.length σ.st.S.P.length t) σ' := by
  subst hac; subst hsig
  obtain ⟨hres, hbd, hfit⟩ := entering_some.1 hent
  have hF := (resolve_some (select_some.1 hres).2.1).2.2.1
  obtain ⟨g₁, g₂, g₃, g₄, -, g₆⟩ := site_given hs hi hq hcur hbd hfit
  obtain ⟨q₀, hq₀, hu, hstk, -⟩ := hi.pos
  cases Option.some.inj (hq.symm.trans hq₀)
  have ht : tauStep q = none := by
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hcur; subst hcur; cases ph <;> rfl
  obtain ⟨d, o, hr, hsucc, hgo⟩ := step_request h hq hu ht
  have hq' := hgo (by rw [hcur]; nofun)
  have hreq : d = .enter (t.ceded F.sig) F.frame := by
    rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨cl', t', h, hent', hd⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩
    any_goals (rw [hcur] at h; cases h)
    rw [hent] at hent'; cases hent'; cases hd; rfl
  subst hreq
  obtain ⟨p₁, p₂, p₃⟩ := prologue_enters hF hi.kernel hsucc hfit g₄ g₁ hop hrep
  have hpre : EnterPreC σ.st.S a.ctx (t.ceded F.sig) (F.frame.at σ.st.S.P.length) := (kout_ok hsucc.1 hsucc.2.2.1).1
  have hS : σ'.st.S = enterEffC σ.st.S a.ctx (t.ceded F.sig) (F.frame.at σ.st.S.P.length) := (kout_ok hsucc.1 hsucc.2.2.1).2.2.2
  have kept : ∀ t ∈ F.lodging σ.st.S.A.length σ.st.S.P.length, Local σ'.st.S σ.st.S.nF t.1 t.2 := fun t ht => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    rw [hS]; exact (frame_placed hF hi.kernel hpre (List.mem_range.1 hk)).1
  have idle : ∀ t ∈ F.lodging σ.st.S.A.length σ.st.S.P.length, Plain σ'.st.S t.2 := fun t ht => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ht
    rw [hS]; exact frame_plain hF hi.kernel (List.mem_range.1 hk)
  have fresh : ∀ b, withheld ([] ++ F.steps σ.st.S.A.length σ.st.S.P.length t) (F.lodging σ.st.S.A.length σ.st.S.P.length) b →
      b < σ'.st.S.A.length ∧ (b ∈ t.ceded F.sig ∨ σ.st.S.A.length ≤ b) := fun b hb => by
    rcases hb with hb | hb
    · exact p₃ b hb
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
      refine ⟨lt_of_getElem? (kept t ht).root.choose_spec.1, .inr ?_⟩
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht; exact Nat.le_add_right ..
  refine ⟨⟨σ.st.S.nF, (s.call F.sig).site, F.name, t.ceded F.sig, q.env, q.pay, F.delivery σ.st.S.A.length σ.st.S.P.length t, false⟩, rfl,
    controlLive_step (Ext.empty_lawful m) hi.live h, run_kInvCA (Ext.empty_lawful m) hdd (.cons h (.nil _)) hi.kernel,
    ⟨_, hq', ?_, ?_, .first rfl ?_ ?_⟩, ⟨σ.st.S.stk a.ctx, ?_⟩, fun b hb => (fresh b hb).1, ?_, ?_, kept, p₂, Extends.refl _, fun t ht _ => idle t ht, by rw [show σ'.st.V = σ.st.V from hsucc.2.2.2.1]; exact p₁, nofun⟩
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hcur hu hent; subst hcur
    cases ph <;> first | exact hu.elim | (simp only [resumeDone, hent, result]; exact hu)
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hcur hu hent; subst hcur
    cases ph <;> first | exact hu.elim | (simp only [resumeDone, hent, result]; exact ⟨rfl, rfl⟩)
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hcur hu hent; subst hcur
    rw [← prologue_eq hfit]
    cases ph <;> first | exact hu.elim | (simp only [resumeDone, hent, result]; rfl)
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hcur hu hent; subst hcur
    cases ph <;> first | exact hu.elim | (simp only [resumeDone, hent, result]; rfl)
  · rw [hS, PreservationAux.enter_stk hpre.callerLive]; simp
  · rintro b hb p' ⟨y, hy, -, -, yh⟩
    have he := enterEffC_effect hpre
    rw [← hS] at he
    rcases (fresh b hb).2 with h' | h'
    · obtain ⟨z, -, hz⟩ := he.yielded b h'
      cases Option.some.inj (hz.symm.trans hy); cases yh
    · rw [(he.roots b y h' hy).2.2.1] at yh; cases yh
  · intro d hd q' hq''
    rw [others_same h (fun hl => by obtain ⟨-, _, _, e⟩ := launches_at h hl hq; rw [hcur] at e; cases e) d hd] at hq''
    have hc : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
    have hle : (shownBut σ.st.S au).Le (shown σ'.st.S (withheld ([] ++ F.steps σ.st.S.A.length σ.st.S.P.length t) (F.lodging σ.st.S.A.length σ.st.S.P.length))
        fun x => x ∈ (F.lodging σ.st.S.A.length σ.st.S.P.length).map (·.2)) := by
      refine ⟨fun b hb => ⟨Nat.lt_of_lt_of_le hb.1 hc.auths, fun hm => ?_⟩, fun p hp => ⟨Nat.lt_of_lt_of_le hp.1 hc.places, fun hm => ?_⟩⟩
      · rcases (fresh b hm).2 with h' | h'
        · exact hb.2 (g₆ b h')
        · exact absurd hb.1 (Nat.not_lt.2 h')
      · obtain ⟨_, ht, rfl⟩ := List.mem_map.1 hm
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 ht
        exact absurd hp.1 (Nat.not_lt.2 (Nat.le_add_right ..))
    exact (hi.others d hd q' hq'').imp_right fun h hu => (h hu).mono hle

/-- **The whole prologue, on every prefix** (B4.5.1–3; B4-O04, B4-O08): from the entry on, whatever the contexts that act, each configuration is one of the prologue,
where each request is legal at its turn (`prologue_legal`), up to the first one where all the operands are installed. -/
theorem prologue_run (hP : P.Local) (hdd : DDSound Θ.ks.toK) {f : Nat} {k : List (Kont Θ Empty)} {st₀ : Shared} {e : Env} {R : List (Nat × Nat)}
    {s₀ s : RunState (Ctl Θ Empty)}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s₀ h s) : ∀ {σ : Config (Ctl Θ Empty)} {done l}, s₀ = .running σ →
    PrologueInv c f k st₀ e R done l σ →
    ((∀ x ∈ h, ∃ done' l', done' ++ l' = done ++ l ∧ PrologueInv c f k st₀ e R done' l' x.1) ∧
        ∀ σ', s = .running σ' ∨ s = .stopped σ' → ∃ done' l', done' ++ l' = done ++ l ∧ PrologueInv c f k st₀ e R done' l' σ') ∨
      ∃ h₁ h₂ σ₁, h = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ s ∧
        (∀ x ∈ h₁, ∃ done' l', done' ++ l' = done ++ l ∧ PrologueInv c f k st₀ e R done' l' x.1) ∧
        PrologueInv c f k st₀ e R (done ++ l) [] σ₁ ∧ ∃ q, σ₁.Q c = some q ∧ q.phase.User ∧ (q.env = e ∧ q.pay = none) ∧ q.cur = .run .skip ∧ q.kont = k := by
  induction hr with
  | nil =>
    intro σ done l e hi
    subst e
    exact .inl ⟨nofun, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨_, _, rfl, hi⟩⟩
  | @cons σ₀ a s₁ s₂ h hst hr ih =>
    intro σ done l e hi
    cases e
    cases s₁ with
    | stopped σ₁ =>
      cases hst <;> cases hr
      all_goals exact .inl ⟨by simpa using ⟨_, _, rfl, hi⟩, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨_, _, rfl, hi⟩⟩
    | running σ₁ =>
      rcases prologue_step hP hdd hi hst with ⟨done', l', he, hi'⟩ | ⟨-, rfl, hend⟩
      · rcases ih rfl hi' with ⟨h₁, h₂⟩ | ⟨h₁, h₂, σ₂, rfl, hr₁, hr₂, h₃, h₄⟩
        · rw [he] at h₁ h₂; exact .inl ⟨List.forall_mem_cons.2 ⟨⟨_, _, rfl, hi⟩, h₁⟩, h₂⟩
        · rw [he] at h₃ h₄; exact .inr ⟨(σ₀, a) :: h₁, h₂, σ₂, rfl, .cons hst hr₁, hr₂, List.forall_mem_cons.2 ⟨⟨_, _, rfl, hi⟩, h₃⟩, h₄⟩
      · exact .inr ⟨[], _, σ₀, rfl, .nil _, .cons hst hr, nofun, by rw [List.append_nil]; exact hi, hend⟩

/-- **Each installation is legal at its turn, on every execution** (B4.5.2; B4-O04): from a configuration of a prologue, each request that its context issues is
legal and has no declared failure, up to the configuration where the operands are installed, if the execution reaches it. Its legality is stated where no mutex is administered, which a history without
operation of a mutex keeps (`admin_run`). -/
theorem prologue_requests (hP : P.Local) (hdd : DDSound Θ.ks.toK) {f : Nat} {C : Plan Θ Empty} {k : List (Kont Θ Empty)} {st₀ : Shared} {e : Env} {R : List (Nat × Nat)}
    {l : List Inst} (hi : PrologueInv c f (.seq C :: k) st₀ e R [] l σ) {s : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running σ) h s) : ∃ h₁ h₂, h = h₁ ++ h₂ ∧
      (∀ x ∈ h₁, x.1.st.L = ⟨[], []⟩ → ∀ q r, x.1.Q c = some q → request P q = some r → ∃ d, r = .core d ∧ Legal c d x.1.st ∧ ¬ Fails c d x.1.st) ∧
      (h₂ ≠ [] → ∃ σ₁, Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ s ∧
        PrologueInv c f (.seq C :: k) st₀ e R l [] σ₁) := by
  have legal : ∀ {done l' σ₁}, PrologueInv c f (.seq C :: k) st₀ e R done l' σ₁ → σ₁.st.L = ⟨[], []⟩ → ∀ q r, σ₁.Q c = some q → request P q = some r →
      ∃ d, r = .core d ∧ Legal c d σ₁.st ∧ ¬ Fails c d σ₁.st := fun hi hL q r hq hr =>
    let ⟨_, _, d, _, h₁, h₂, h₃⟩ := prologue_legal hi hL ⟨_, _, rfl⟩ hq hr
    ⟨d, h₁, h₂, h₃⟩
  rcases prologue_run hP hdd hr rfl hi with ⟨h₁, -⟩ | ⟨h₁, h₂, σ₁, rfl, hr₁, hr₂, h₃, h₄, -⟩
  · exact ⟨h, [], (List.append_nil _).symm, fun x hx => let ⟨_, _, _, h⟩ := h₁ x hx; legal h, fun h => absurd rfl h⟩
  · exact ⟨h₁, h₂, rfl, fun x hx => let ⟨_, _, _, h⟩ := h₃ x hx; legal h, fun _ => ⟨σ₁, hr₁, hr₂, h₄⟩⟩

/-! ## Two implementations of one signature (B4.3; B4-O03) -/

/-- The value of the element `n` of a region without repetition. -/
theorem assoc_at : ∀ {ls vs : List Nat} {n l : Nat}, ls.Nodup → ls[n]? = some l → assoc ls vs l = vs[n]?
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _ => rfl
  | x :: ls, v :: vs, 0, l, _, h => by cases h; simp [assoc]
  | x :: ls, v :: vs, n + 1, l, hn, h => by
    have hl : l ∈ ls := List.mem_of_getElem? (by simpa using h)
    have hx : l ≠ x := fun e => (List.nodup_cons.1 hn).1 (e ▸ hl)
    simp only [assoc, hx, ite_false, List.getElem?_cons_succ]
    exact assoc_at (List.nodup_cons.1 hn).2 (by simpa using h)

/-- **The verdict of the entry is the same for two implementations** (B4.3; B4-O03): from one state and with one yielded set, the kernel accepts the O6 with the private frame of `F` exactly when it accepts
the O6 with that of `F'`. -/
theorem enters_alike {F F' : Func Θ Empty} (hF : F.Formed) (hF' : F'.Formed) {st : Shared} {c : Nat} {ps : List Nat} (hk : KInvCA st.S) :
    KPre c (.enter ps F.frame : Demand Θ) st ↔ KPre c (.enter ps F'.frame : Demand Θ) st :=
  (enter_checks hk (hF.frame_shape _)).trans (enter_checks hk (hF'.frame_shape _)).symm

/-- **The installation is the same for two implementations** (B4.3; B4.5.2; B4-O03): after two complete prologues of functions of one signature, for the same operands and from entries with the same contents,
each operand passed by value is in a local of each frame, with its root authority; the two locals are `Init`, and their ordinary leaves have the same contents, position by position. The renaming takes the
local of the one, `p + F.place (F.home i)`, to that of the other: neither the private slots, nor the other locals, nor their number appear. An operand passed by access is the yielded authority itself, which
has no private name (`enter_projects`). The hypotheses are those that `prologue_run` concludes for each function. -/
theorem installs_alike {F F' : Func Θ Empty} {f a p : Nat} {k k' : List (Kont Θ Empty)} {st₀ st₀' : Shared} {e e' : Env} {R R' : List (Nat × Nat)} {t : Entering} {σ' : Config (Ctl Θ Empty)}
    (hsig : F.sig = F'.sig) (hV : st₀.V = st₀'.V) (h : PrologueInv c f k st₀ e R (F.steps a p t) [] σ) (h' : PrologueInv c f k' st₀' e' R' (F'.steps a p t) [] σ')
    {v : Nat × LVal} (hv : v ∈ t.args) {q : Param} (hq : F.sig.params[v.1]? = some q) :
    let x := p + F.place (F.home v.1); let x' := p + F'.place (F'.home v.1)
    let both := (Local σ.st.S f (a + F.home v.1) x ∧ Local σ'.st.S f (a + F'.home v.1) x') ∧ (∀ l ∈ region σ.st.S x, σ.st.S.I l = .init) ∧ ∀ l ∈ region σ'.st.S x', σ'.st.S.I l = .init
    (∀ b src, q.mode = .move → v.2 = .desig b src → both ∧ ∀ l₀ ∈ region σ.st.S src, l₀ ∈ region σ'.st.S src → ∀ l l', corr σ.st.S.P src x l₀ = some l →
        corr σ'.st.S.P src x' l₀ = some l' → Ordinary Θ l → Ordinary Θ l' → σ.st.V l = σ'.st.V l') ∧
      ∀ vs, q.mode = .copy → v.2 = .data vs → both ∧ ∀ (n l l' : Nat), (region σ.st.S x)[n]? = some l → (region σ'.st.S x')[n]? = some l' → Ordinary Θ l → Ordinary Θ l' →
        σ.st.V l = σ'.st.V l' := by
  have g := h.done (F.inst a p v) (.tail _ (List.mem_map_of_mem hv))
  have g' := h'.done (F'.inst a p v) (.tail _ (List.mem_map_of_mem hv))
  have hq' : F'.sig.params[v.1]? = some q := hsig ▸ hq
  unfold Func.inst at g g'
  rw [hq] at g; rw [hq'] at g'
  obtain ⟨i, w⟩ := v
  refine ⟨fun b src hm hw => ?_, fun vs hm hw => ?_⟩
  · simp only at hw; subst hw
    simp only [Option.map_some, hm] at g g'
    obtain ⟨-, g₁, -, g₂, g₃⟩ := g
    obtain ⟨-, g₁', -, g₂', g₃'⟩ := g'
    exact ⟨⟨⟨g₁, g₁'⟩, g₂, g₂'⟩, fun l₀ hl hl' l l' hc hc' ho ho' => (g₃ l₀ hl l hc ho).trans (by rw [hV]; exact (g₃' l₀ hl' l' hc' ho').symm)⟩
  · simp only at hw; subst hw
    simp only [Option.map_some, hm] at g g'
    obtain ⟨g₁, -, g₂, g₃⟩ := g
    obtain ⟨g₁', -, g₂', g₃'⟩ := g'
    refine ⟨⟨⟨g₁, g₁'⟩, g₂, g₂'⟩, fun n l l' hn hn' ho ho' => ?_⟩
    have nd : ∀ (S : SC) (x : Nat), (region S x).Nodup := fun S x => List.Pairwise.filter _ List.nodup_range
    rw [g₃ l (List.mem_of_getElem? hn) ho, g₃' l' (List.mem_of_getElem? hn') ho', assoc_at (nd _ _) hn, assoc_at (nd _ _) hn']

end

end Ern.ControlFlow
