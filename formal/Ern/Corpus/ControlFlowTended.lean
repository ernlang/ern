import Ern.Corpus.ControlFlowThreaded

/-!
# Control flow corpus: the requests of an activation that has neighbours (test module)

* `Own`: what a request on the data is for the history of its context: it touches its own things only (`Aside`), it is disciplined, and the places of its frame are those of the data;
* `Loom.act`: a request on the data, in each case of the created contexts that have ended; `Loom.act_sound`: it is a request of the plan that is executed, legal, covered, and it leads to the points of the next data.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

/-- One operation of an activation, between its actual states (B7.1; B7.2). -/
structure Own {Φ : List Nat} (G : Loom Φ) (U : Ground Φ) (C : Crew (Θo Φ) Empty) (r : Sense) (l : Past (Θo Φ) Empty) (d : Demand (Θo Φ)) (o : Obs) (s s' : Shared) : Prop where
  step : ∃ w, Succ U.ctx d s o w s'
  kernel : KInvCA s.S
  aside : Aside U.ctx (G.L.map r.q) (G.Y.map r.a) s s'
  orderly : C.Orderly U.ctx l d s
  life : lifeOf s'.S U.ctx = some .live
  home : ∀ q < U.old, ¬ Ours s.S U.ctx (.place q)
  lone : ∀ l ∈ U.frame, s.S.stk U.ctx = l.1 :: l.2
  clean : Clean s.S
  grown : U.old ≤ s.S.P.length
  known : ∀ r < s.S.P.length, ∀ x ∈ s.S.D r, x < s.S.A.length
  /-- A created context creates none here. -/
  still : G.sent = true → s'.S.C.length = s.S.C.length ∧ d.fresh s.S = none

/-- A request whose effect on the pattern does not depend on which created contexts have ended. -/
def _root_.Ern.ControlFlow.Demand.steady : Demand Θf → Bool
  | .pure _ _ | .readV _ _ | .write _ _ _ | .derive _ _ _ => true
  | _ => false

theorem steady_quit {K : Known} {p : Pat} {E : Nat → Bool} {V V₀ : List (Option Nat)} {d : Demand Θf} {M M₀ : Move} (hd : d.steady = true) (h : next K (p.quit E) V d = some M) (h₀ : next K p V₀ d = some M₀) : M.p = M₀.p.quit E := by
  cases d with
  | pure f vs =>
    obtain ⟨v, -, e⟩ := Option.bind_eq_some_iff.1 (show (pureOn K f vs).bind _ = _ from h)
    obtain ⟨v₀, -, e₀⟩ := Option.bind_eq_some_iff.1 (show (pureOn K f vs).bind _ = _ from h₀)
    split at e <;> cases e
    split at e₀ <;> cases e₀
    rfl
  | readV i q =>
    simp only [next] at h h₀
    split at h <;> split at h₀ <;> first | (cases h; done) | (cases h₀; done) | skip
    obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨v₀, -, rfl⟩ := Option.map_eq_some_iff.1 h₀
    rfl
  | write i q vs =>
    match vs with
    | [] | _ :: _ :: _ => cases h
    | [v] =>
      simp only [next] at h h₀
      split at h <;> split at h₀ <;> first | (cases h; done) | (cases h₀; done) | skip
      cases h; cases h₀; rfl
  | derive i q m =>
    simp only [next] at h h₀
    split at h <;> split at h₀ <;> first | (cases h; done) | (cases h₀; done) | skip
    cases h; cases h₀
    show (p.quit E).derive i q m = (p.derive i q m).quit E
    unfold Pat.derive Pat.quit
    simp only [List.map_append, List.map_cons, List.map_nil]
  | _ => cases hd

/-- The request `d` leads from the data `R` to the data `R'`, with the local result `v`, if the created contexts `E` have ended. -/
def Loom.moves {Φ : List Nat} (G : Loom Φ) (R R' : Pass) (d : Demand Θf) (v : Option LVal) (E : Nat → Bool) : Prop := match next G.K (R.p.quit E) (R.fills E) d with
  | some M => (d.steady = true ∨ M.p = R'.p.quit E) ∧ M.V = R'.fills E ∧ M.v = v ∧ (R.p.quit E).touches M.p M.V M.ch G.L G.Y
  | none => False

instance decTendedMoves {Φ : List Nat} (G : Loom Φ) (R R' : Pass) (d : Demand Θf) (v : Option LVal) (E : Nat → Bool) : Decidable (G.moves R R' d v E) := by unfold Loom.moves; split <;> infer_instance

/-- The request touches no place of `l`, on the roles of the pattern `p`, but for a first write that leaves nothing due. -/
def _root_.Ern.ControlFlow.Demand.apart {Φ : List Nat} (p : Pat) (l : List Nat) : Demand (Θo Φ) → Prop
  | .readV _ q | .follow _ q _ => q < p.P.length ∧ ∀ t ∈ footprint p.P q, t ∉ l
  | .write _ q vs => q < p.P.length ∧ ((∀ t ∈ footprint p.P q, t ∉ l) ∨ 49 ∉ vs)
  | .transfer _ x _ y => (x < p.P.length ∧ y < p.P.length) ∧ (∀ t ∈ footprint p.P x, t ∉ l) ∧ ∀ t ∈ footprint p.P y, t ∉ l
  | .install _ _ q => q ∉ l
  | .pure _ _ | .derive _ _ _ | .release _ => True
  | _ => False

instance decTendedApart {Φ : List Nat} (p : Pat) (l : List Nat) (d : Demand (Θo Φ)) : Decidable (d.apart p l) := by unfold Demand.apart; split <;> infer_instance

/-- **A request of the plan on the data.** It touches no `Atomic` place. -/
def Loom.act {Φ : List Nat} (G : Loom Φ) (R : Pass) (h : Head (Θo Φ) Empty) (x : Option Nat) : Option Pass :=
  if headAll (inside G.n) h = true ∧ plainHead h = true then
    match h.request (look R.env) with
    | some (.core d) => (next G.K R.p (R.fills fun _ => false) d.down).bind fun M =>
        if d.apart R.p G.flags ∧ (∀ E ∈ R.endings, G.moves R ⟨M.p, M.V, bindOn R.env x M.v, R.kids⟩ d.down M.v E) ∧ (∀ v ∈ M.v, inside M.p.A.length v = true) ∧ G.settled ⟨M.p, M.V, bindOn R.env x M.v, R.kids⟩ then some ⟨M.p, M.V, bindOn R.env x M.v, R.kids⟩ else none
    | _ => none
  else none

/-- What the terms give to an activation, for its interpretation of the roles. -/
structure Tends {Φ : List Nat} (W : Weave (Θo Φ)) (G : Loom Φ) (U : Ground Φ) (r : Sense) : Prop where
  ctx : W.ctx = U.ctx
  known : Knows G.K r.q r.v
  still : G.K.out = []
  low : ∀ i ∈ G.Y, i < G.n
  flags : ∀ k, r.q k ∈ Φ ↔ k ∈ G.flags
  rely : ∀ s s', W.rely U.ctx s s' → s' = s ∨ ((IdsBound s'.S ∧ s'.L = ⟨[], []⟩) ∧ (∃ (b : Nat) (d : Demand (Θo Φ)) (o : Obs) (w : Edge × Option LVal), b ≠ U.ctx ∧ Succ b d s o w s') ∧
    if G.sent then ∃ a L Y, a ≠ U.ctx ∧ Aside a L Y s s' else ∃ a u K, a ≠ 0 ∧ s.S.Live a ∧ U.cast a = some u ∧ U.tasks u.fn = some K ∧ K.gives (K.Lam u) u.creator u.args u.before s s')
  apart : G.sent = false → U.ctx = 0
  fresh : ∀ k, G.first ≤ k → U.old ≤ r.q k
  single : U.old ≠ 0 → ∃ f, U.frame = some (f, [])
  tasks : U.tasks = W.tasks ∧ U.cast = W.cast ∧ ∀ f K, G.errands f = some K → W.tasks f = some (K.task Φ)
  assoc : ∀ f t s, W.assoc f U.ctx t s
  plain : G.sent = false → G.L = [] ∧ G.Y = []
  dest : W.dest = G.dest.map r.a ∧ ∀ x ∈ G.dest, x < G.n
  owed : ∀ {l : Past (Θo Φ) Empty} {d : Demand (Θo Φ)} {o : Obs} {s s' : Shared}, W.owed l → Own G U ⟨W.tasks, W.cast⟩ r l d o s s' → W.owed (l ++ [Rec.of U.ctx d o s s'])

section
variable {Φ : List Nat} {W : Weave (Θo Φ)} {G : Loom Φ} {U : Ground Φ} {r : Sense} {m : Mach}

theorem quit_sizes {p : Pat} {E : Nat → Bool} : (p.quit E).P = p.P ∧ (p.quit E).ext = p.ext ∧ (p.quit E).A.length = p.A.length := ⟨rfl, rfl, Pat.quit_len⟩

/-- **The fact that the data are**, for a context that has neighbours: each point that they stand for, whichever created contexts have ended, on an overlay of its state. -/
def Loom.fact (G : Loom Φ) (U : Ground Φ) (r : Sense) (hT : Tends W G U r) (R : Pass) : Sure W where
  holds _ pt := G.settled R ∧ ∃ E α V, Sane Φ pt.st ∧ Overlay Φ pt.st V ∧ Stands G U r R E α ⟨pt.env, pt.pay, pt.st.over V⟩
  steady := fun _ pt s' ⟨hset, E, α, V, hsa, hV, h⟩ hr => by
    rw [hT.ctx] at hr
    rcases hT.rely _ _ hr with rfl | ⟨⟨hi', hL⟩, ⟨b, d, o, w, hb, hs⟩, hg⟩
    · exact ⟨hset, E, α, V, hsa, hV, h⟩
    · have hsa' : Sane Φ s' := hsa.next (st := pt.st) h.among.here.kernel hs hL
      have hst' := hsa'.stored
      have hat' := hsa'.held
      obtain ⟨V', hV', hsame⟩ := overlay_next (F := Φ) V hV.valid hsa'.valid hst'
      have ho : Overlaid Φ pt.st s' V V' := ⟨hV, hV', hsame pt.st hV, ⟨hsa.stored, hst'⟩, hat', hsa.lib⟩
      cases hG : G.sent with
      | true => rw [hG] at hg; exact ⟨hset, E, α, V', hsa', hV', h.created hT.flags hG hset ho hs hb hi' hg⟩
      | false =>
        rw [hG] at hg
        obtain ⟨E', h'⟩ := h.creator hT.flags hG hset ho hs (by rw [← hT.apart hG]; exact hb) hi' hg
        exact ⟨hset, E', α, V', hsa', hV', h'⟩

/-- What touches its own things only in the ordinary reading does so in the program (B7.1). -/
theorem Aside.raw {a : Nat} {L Y : List Nat} {s s' : Shared} {V V' : Content} (h : Aside a L Y (s.over V) (s'.over V')) (hV : Overlay Φ s V) (hV' : Overlay Φ s' V') (hs : StoredInv (Θo Φ) s ∧ StoredInv (Θo Φ) s') (hL : s'.L = s.L) : Aside a L Y s s' := by
  refine ⟨h.rows, h.made, h.sites, fun q hq hno => ?_, h.anchors, h.pins, hL, h.lents, h.lives, h.clean, h.yields⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.cells q hq hno
  refine ⟨h₁, h₂, fun hl => ?_⟩
  obtain ⟨g₁, g₂, g₃⟩ := h₃ hl
  by_cases hF : q ∈ Φ
  · rw [atomic_silent hs.1 hF, atomic_silent hs.2 hF]; exact ⟨g₁, fun _ => nofun, fun hn => ⟨(g₃ hn).1, rfl⟩⟩
  · rw [← hV.same q hF, ← hV'.same q hF]; exact ⟨g₁, g₂, g₃⟩

/-- A request that touches no declared place touches no `Atomic` leaf in the state. -/
theorem apart_dry {p : Pat} {α π ν : Nat → Nat} (hν : Reads ν) {st : Shared} {V : Content} {c : Nat} {l : List Nat} (h : Here p α π (st.over V) c) (hq : ∀ k, π k ∈ Φ ↔ k ∈ l) {d : Demand (Θo Φ)} (hd : d.apart p l) (hsh : ∀ i x j y, d = .transfer i x j y → SameShape st.S.P (π x) (π y)) : (d.on ⟨α, π, ν⟩).Dry Φ st c := by
  have reg : ∀ {q}, q < p.P.length → (∀ t ∈ footprint p.P q, t ∉ l) → ∀ x ∈ region st.S (π q), x ∉ Φ := fun hq' h' x hx hF => by
    obtain ⟨t, ht, rfl⟩ := (h.fit.region h.kernel hq').1 hx
    exact h' t ht ((hq t).1 hF)
  cases d with
  | readV | follow => exact reg hd.1 hd.2
  | write i q vs =>
    refine hd.2.imp (reg hd.1) fun h hm => ?_
    obtain ⟨v, hv, e⟩ := List.mem_map.1 hm
    exact h (hν.due.1 e ▸ hv)
  | transfer i x j y =>
    refine fun q hq' => ⟨reg hd.1.1 hd.2.1 q hq', fun q' hq'' => ?_⟩
    exact reg hd.1.2 hd.2.2 q' (corr_region (S := st.S) h.kernel (h.fit.lenP y hd.1.2) (hsh i x j y rfl) hq' hq'')
  | install x a q => exact fun hF => hd ((hq q).1 hF)
  | pure | derive | release => trivial
  | _ => exact hd.elim

theorem down_on {d : Demand (Θo Φ)} {r : Sense} : (d.on r).down = d.down.on r := by cases d <;> rfl

theorem down_fresh {d : Demand (Θo Φ)} {S : SC} : d.fresh S = d.down.fresh S := by cases d <;> rfl

theorem mem_endings_length {R : Pass} {α : Nat → Nat} {E : Nat → Bool} {pt : Point} (h : Stands G U r R E α pt) : E ∈ R.endings := h.ending

/-- The next bindings are those of the state after the request. -/
theorem env_next {α α' : Nat → Nat} {env : Env} {e : Names} {n n' : Nat} {x : Option Nat} {v : Option LVal} (h : ∀ y, env y = (look e y).map (LVal.on ⟨α, r.q, r.v⟩)) (hin : ∀ t ∈ e, inside n t.2 = true) (hα : ∀ i < n, α' i = α i) (hn : n ≤ n') (hv : ∀ u ∈ v, inside n' u = true) :
    (∀ y, ControlFlow.bind env x (v.map (LVal.on ⟨α', r.q, r.v⟩)) y = (look (bindOn e x v) y).map (LVal.on ⟨α', r.q, r.v⟩)) ∧ ∀ t ∈ bindOn e x v, inside n' t.2 = true := by
  have old : ∀ y, env y = (look e y).map (LVal.on ⟨α', r.q, r.v⟩) := fun y => by
    rw [h y]
    cases hl : look e y with
    | none => rfl
    | some u => exact congrArg some (on_agree (r := ⟨α, r.q, r.v⟩) hα (look_inside hin hl)).symm
  refine ⟨fun y => ?_, fun t ht => ?_⟩
  · rw [look_bind]
    cases x with
    | none => exact old y
    | some x =>
      cases v with
      | none => exact old y
      | some v =>
        show (if y = x then some (LVal.on ⟨α', r.q, r.v⟩ v) else env y) = (if y = x then some v else look e y).map _
        split
        · rfl
        · exact old y
  · cases x with
    | none => exact inside_mono hn (hin t ht)
    | some x =>
      cases v with
      | none => exact inside_mono hn (hin t ht)
      | some v =>
        rcases List.mem_cons.1 ht with rfl | ht
        · exact hv v rfl
        · exact inside_mono hn (hin t ht)

/-- A request on roles creates no context. -/
theorem next_fresh {K : Known} {p : Pat} {V : List (Option Nat)} {d : Demand Θf} {M : Move} {r : Sense} {S : SC} (hn : next K p V d = some M) : (d.on r).fresh S = none := by
  cases d <;> first | rfl | cases hn

/-- The frame that the current one suspends is an ancestor of it (S2 C3). -/
theorem suspended_above {S : SC} (hk : KInvCA S) {c f g : Nat} {rest : List Nat} (hstk : S.stk c = f :: g :: rest) : S.ancestorC g f := by
  have hF := hk.1.1.1
  have hf : f ∈ S.stk c := by rw [hstk]; exact .head _
  have hp : S.parC f = some g := by
    rw [ReparentAux.parC_of_mem hF.nodup hf, hstk]
    show parIn _ f (f :: g :: rest) = some g
    unfold parIn; simp
  refine ⟨SC.mem_frames.2 ⟨c, hf⟩, .inr ?_⟩
  rw [chain_cons hp (hF.parent f (SC.mem_frames.2 ⟨c, hf⟩) g hp).2]; exact .head _

/-- **What rests on a root of the suspended frame can go to each place of the pattern** (S1 §44, §63.6–7, §65): each one is of this frame or of the current one. -/
theorem Among.anchored {p : Pat} {α π κ : Nat → Nat} {s : Shared} {c : Nat} (h : Among p α π κ s c) {b k : Nat} (hb : b < p.P.length) (hk : k < p.A.length) (hr : p.based k) (ha : s.S.flat.Active (α k)) : EffAnchorOKC s.S (α k) (s.S.flat.pframe (π b)) := by
  obtain ⟨hn, hx, t, ht, hte⟩ := hr
  have hkk := h.here.kernel
  have hw : WF3 s.S.flat := hkk.1.1.2
  have hf := h.here.fit
  obtain ⟨g, rest, hstk, hfar, hroots, -⟩ := h.nested hn
  obtain ⟨z, hz, ⟨za, zh, zo⟩, -⟩ := hroots t hte
  have hta : α t ∈ α k :: s.S.flat.ancs (α k) := by
    rcases List.mem_cons.1 ht with rfl | ht
    · exact .head _
    · refine .tail _ ?_
      have hke : p.ext ≤ k := Nat.le_of_not_lt fun e => by rw [show p.s.ancs k = [] from chain_none (hx k e)] at ht; cases ht
      obtain ⟨y, hy⟩ : ∃ y, p.A[k]? = some y := ⟨_, List.getElem?_eq_getElem hk⟩
      obtain ⟨z', h₁, h₂, -⟩ := hf.row k y hke hy
      obtain ⟨v, hv, va⟩ := ha
      cases (show s.S.A[α k]? = some v from hv).symm.trans h₁
      exact (hf.anc_image (fun b y t hy ho => ⟨hw.origins b y t hy ho, fun ya => (hkk.1.2.1.1.2.1 b y t hy ho).elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya⟩⟩) hx _ k (Nat.lt_succ_self _) hke ⟨y, hy, h₂.symm.trans va⟩ t ht).1
  have ho : s.S.flat.org (α t) = none := by unfold S3.org; rw [show s.S.flat.A[α t]? = some z from hz]; exact zo
  have hh₀ : s.S.flat.org (s.S.flat.effAnchor (α k)) = none := Frames.effAnchor_root hw (α k)
  have e : s.S.flat.effAnchor (α k) = α t := by
    rcases chain_linear _ (α k) (Nat.lt_succ_self _) _ (List.mem_cons.2 (Frames.effAnchor_mem s.S.flat (α k))) (α t) hta with e | hm' | hm'
    · exact e
    · rw [show Access.chain s.S.flat.org (α t) = [] from chain_none ho] at hm'; cases hm'
    · rw [show Access.chain s.S.flat.org (s.S.flat.effAnchor (α k)) = [] from chain_none hh₀] at hm'; cases hm'
  have hgl : g ∈ s.S.frames := SC.mem_frames.2 ⟨c, by rw [hstk]; exact .tail _ (.head _)⟩
  unfold EffAnchorOKC
  rw [e, hz]; simp only [OptP]; rw [zh]
  by_cases hp : p.s.pframe b = some 1
  · rw [hf.frame (pframe_iff.1 hp)]; exact suspended_above hkk hstk
  · obtain ⟨v, hv, hvo, -⟩ := hfar b hb hp
    rw [show s.S.flat.pframe (π b) = some g from pframe_iff.2 (.frame hv hvo)]; exact ancestorC_refl hgl

/-- **No derivative of another context follows a value that owns no storage and holds no root** (B7.33, R1-M). -/
theorem Here.unlent {p : Pat} {α π : Nat → Nat} {st : Shared} {c c' : Nat} (h : Here p α π st c) {i a j b : Nat} (hp : p.shifts i a j b) (hbare : p.bare a) : Unlent st.S c' (π a) := fun x _ hw ht => by
  obtain ⟨⟨ha, -⟩, -, -, -, -, -, -, hal, -⟩ := hp
  have hk := h.kernel
  have hf := h.fit
  have none' : ∀ q, st.S.flat.Usable q → ¬ OwnedIn st.S.P (π a) q := fun q hq ho => by
    obtain ⟨k, -, -, ho'⟩ := hf.ownedIn hk ha hq ho
    have : ∀ {u}, OwnedIn p.P a u → False := fun hu => by
      induction hu with
      | direct m₁ m₂ m₃ => exact hbare _ (lt_of_getElem? m₁) _ m₁ (by rw [m₂]; exact m₃)
      | step _ _ _ ih => exact ih
    exact this ho'
  unfold Withheld at hw
  cases hy : st.S.A[x]? with
  | none => rw [hy] at hw; exact hw
  | some y =>
    rw [hy] at hw
    obtain ⟨ya, -, -⟩ := hw
    rcases ht with ⟨l, hl, ho⟩ | ⟨w, -, hw'⟩
    · have hl : l ∈ y.footprint := by simpa only [S3.afp, show st.S.flat.A[x]? = some y from hy] using hl
      exact none' l (covered_usable hk hy ya hl).2.2 ho
    · cases hz : st.S.A[w]? with
      | none => rw [hz] at hw'; exact hw'
      | some z =>
        rw [hz] at hw'
        obtain ⟨za, zo, q, -, zh, hq⟩ := hw'
        have hu : st.S.flat.Usable q := by have := hk.1.1.2.holders w z hz za; rw [zh] at this; exact this
        obtain ⟨k, rfl, hka⟩ := (hf.part hk ha).1 (hq.resolve_right (none' q hu))
        rcases inside_or p α w with ⟨t, ht, rfl⟩ | hout
        · obtain ⟨v, hv⟩ : ∃ v, p.A[t]? = some v := ⟨_, List.getElem?_eq_getElem ht.2⟩
          obtain ⟨z', hz', hza, hr⟩ := hf.row t v ht.1 hv
          cases hz.symm.trans hz'
          have va := hza.symm.trans za
          obtain ⟨-, h₂, h₃, h₄, -⟩ := hr va
          refine (hal.at ht.2 ht.1 hv va ((image_place h₄ hf hka.1 (fun r e => hf.holders t r v ht.1 hv e) h₃).1 zh)).1 (.inl hka) ?_
          rw [h₂] at zo; exact Option.map_eq_none_iff.1 zo
        · exact (hf.shut w z hz za hout).2.2 k hka.1 zh

/-- A request on roles is disciplined (B7.2; B7.33): it attaches no anchor, it creates no context, and its transfers stay in its frame, or carry nothing that another context has. -/
theorem next_orderly {C : Crew (Θo Φ) Empty} {K : Known} {p : Pat} {α π ν : Nat → Nat} {V : List (Option Nat)} {st : Shared} {V₁ : Content} {c : Nat} {l : Past (Θo Φ) Empty} (h : Here p α π (st.over V₁) c) (hs : p.solo = false) (hK : K.out = []) {d : Demand (Θo Φ)} {M : Move} (hn : next K p V d.down = some M) : C.Orderly c l (d.on ⟨α, π, ν⟩) st := by
  cases d with
  | transfer i a j b =>
    have hn : next K p V (.transfer i a j b) = some M := hn
    simp only [next] at hn
    split at hn
    · rename_i hp
      obtain ⟨hp, ho, hbare, -⟩ := hp
      rcases ho with ho | ⟨-, -⟩
      rotate_left
      · exact .inr (h.unlent hp hbare)
      obtain ⟨hpb, hpa⟩ := ho.resolve_right (by rw [hK]; exact fun h => nomatch h.1)
      have hpa := hpa.resolve_left (by rw [hs]; nofun)
      refine .inl ?_
      show OptP (st.S.flat.pframe (π a)) (fun f => OptP (st.S.flat.pframe (π b)) (fun g => st.S.ancestorC g f) False) False
      rw [show st.S.flat.pframe (π a) = some (st.S.view c).top from h.fit.frame (pframe_iff.1 hpa), show st.S.flat.pframe (π b) = some (st.S.view c).top from h.fit.frame (pframe_iff.1 hpb)]
      exact ancestorC_refl h.live
    · cases hn
  | _ => first | trivial | cases hn

/-- The created contexts of the data, whichever ones have ended, are settled for the steps of the activation. -/
theorem Loom.settled.cases {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {pt : Point} (hset : G.settled R) (hT : G.sent = false → U.ctx = 0) (h : Stands G U r R E α pt) : ∃ m, (R.p.quit E).settled m ∧ ∀ n < m, kidOf n ≠ U.ctx := by
  unfold Loom.settled at hset
  cases hG : G.sent with
  | true =>
    rw [ite_eq_left hG] at hset
    obtain ⟨-, -, hs, hun, -⟩ := hset
    exact ⟨0, by rw [hun.quit]; exact hs, nofun⟩
  | false =>
    rw [ite_eq_right (by rw [hG]; nofun)] at hset
    exact ⟨_, hset.2.1 E (h.ending), fun n _ => by rw [hT hG]; exact Nat.succ_ne_zero n⟩

/-- No place that was there before a created context is of its frame. -/
theorem Stands.home {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {pt : Point} (h : Stands G U r R E α pt) (hset : G.settled R) (hT : Tends W G U r) : ∀ q < U.old, ¬ Ours pt.st.S U.ctx (.place q) := fun q hq ⟨f, hf, e⟩ => by
  obtain ⟨f₀, hf₀⟩ := hT.single (by omega)
  have hl : _ = [f₀] := h.lone _ hf₀
  rw [hl] at hf
  cases List.mem_singleton.1 hf
  obtain ⟨k, hk, rfl, hp⟩ := h.among.here.fit.framed (r := q) (by rw [SC.view_top hl]; exact pframe_iff.1 e)
  have := hT.fresh k (hset.1.1 k hk ((S3.pframe_congr (s := R.p.s) (s' := (R.p.quit E).s) rfl k).symm.trans (pframe_iff.2 hp)))
  omega

/-- What a request `d` on the state leads to, for the next data `R'` with the local result `v`: its result, the next roles and contents, and what it leaves as it was. -/
def Loom.Leads (R R' : Pass) (E : Nat → Bool) (α : Nat → Nat) (r : Sense) (c : Nat) (d : Demand Θf) (v : Option LVal) (ch : List Nat) (s : Shared) : Prop := ∀ m o w s', Adm m d s o → Succ c d s o w s' →
  ∃ α' : Nat → Nat, (∀ i < R.p.A.length, α' i = α i) ∧ R.p.A.length ≤ R'.p.A.length ∧ w = (.normal, v.map (LVal.on ⟨α', r.q, r.v⟩)) ∧ Here (R'.p.quit E) α' r.q s' c ∧ Contents (R'.p.quit E) r.q r.v (R'.fills E) s' ∧ (∀ k < R.p.P.length, k ∉ ch → s'.V (r.q k) = s.V (r.q k)) ∧
    Beside (R.p.quit E) α r.q (R'.p.quit E) α' d s s' ∧ ∀ i j, R.p.A.length ≤ i → i < j → j < R'.p.A.length → α' i < α' j

/-- **A legal request that leads to the next data is one of the plan that is executed**, on the state with its `Atomic` places. -/
theorem Loom.leads_sound {hT : Tends W G U r} {R R' : Pass} {x : Option Nat} {v : Option LVal} {d : Demand (Θo Φ)} {ch : List Nat} {E : Nat → Bool} {α : Nat → Nat} {V : Content} {l : Past (Θo Φ) Empty} {pt : Point} (ho : W.owed l) (hset : G.settled R) (hsa : Sane Φ pt.st) (hV : Overlay Φ pt.st V)
    (hst : Stands G U r R E α ⟨pt.env, pt.pay, pt.st.over V⟩) (hdry : d.Dry Φ pt.st U.ctx) (hl : Legal U.ctx d.down (pt.st.over V)) (hfr : d.down.fresh pt.st.S = none) (hor : ∀ C : Crew (Θo Φ) Empty, C.Orderly U.ctx l d pt.st) (hR : R'.kids = R.kids ∧ R'.env = bindOn R.env x v) (hset' : G.settled R')
    (hvin : ∀ u ∈ v, inside R'.p.A.length u = true) (htc : (R.p.quit E).touches (R'.p.quit E) (R'.fills E) ch G.L G.Y) (hld : Loom.Leads R R' E α r U.ctx d.down v ch (pt.st.over V)) :
    Legal U.ctx d pt.st ∧ Covered (Θo Φ) pt.st.S d ∧ ∀ o w st', Adm m d pt.st o → Succ U.ctx d pt.st o w st' → w.1 = .normal ∧ W.owed (l ++ [Rec.of U.ctx d o pt.st st']) ∧ (G.fact U r hT R').holds (l ++ [Rec.of U.ctx d o pt.st st']) ⟨ControlFlow.bind pt.env x w.2, pt.pay, st'⟩ := by
  obtain ⟨hR₁, hR₂⟩ := hR
  have hHere := hst.among.here
  have hk : KInvCA pt.st.S := hHere.kernel
  obtain ⟨m₀, hsm, hκ⟩ := hset.cases hT.apart hst
  have hleg : Legal U.ctx d pt.st := dry_legal hdry hV hsa.stored (encap_of_no_entry hsa.lib ((dry_kpre hdry).1 hl.1)) hl
  refine ⟨hleg, dry_covered hdry hleg, fun o w st' hadm hs₀ => ?_⟩
  obtain ⟨V', hV', hs, hL'⟩ := dry_step hdry hV (fun _ _ _ _ => hl.2) hk hsa.held hs₀
  have hsa' : Sane Φ st' := hsa.next hk hs₀ (hL'.trans hsa.lib)
  obtain ⟨α', k₁, hsz, k₃, k₄, k₅, k₆, hbs, hup⟩ := hld m o w (st'.over V') (dry_adm hdry hV hadm) hs
  have hL := hT.known.reads
  have k₁q : ∀ i < (R.p.quit E).A.length, α' i = α i := fun i hi => k₁ i (by rwa [Pat.quit_len] at hi)
  have hAs₀ := hst.among.touches hsm hκ hs hbs.stays k₄ k₁q hbs.fresh hbs.above hbs.spares k₅ hL hbs.clean k₆ htc
  have hAm := hst.among.next hκ hsm hs k₄ k₁q hbs.above hAs₀ htc hbs.stays.2.2.2 hbs.spares hbs.fresh hbs.stays.2.2.1
  have hAs := hAs₀.raw hV hV' ⟨hsa.stored, hsa'.stored⟩ hL'
  have hC : st'.S.C = pt.st.S.C := hbs.stays.2.2.2
  have hlf : ∀ b, lifeOf st'.S b = lifeOf pt.st.S b := fun b => by unfold lifeOf; rw [hC]
  have hsk : st'.S.stk U.ctx = pt.st.S.stk U.ctx := by unfold SC.stk; rw [hC]
  have hY : G.Y.map α = G.Y.map r.a := List.map_congr_left fun i hi => hst.lits.1 i (hT.low i hi)
  obtain ⟨n₁, n₂⟩ := env_next (x := x) (v := v) hst.env hst.inside k₁ hsz hvin
  rw [hY] at hAs
  refine ⟨by rw [k₃], hT.owed ho ⟨⟨w, hs₀⟩, hHere.kernel, hAs, hor _, by rw [hlf]; exact live_iff_life.1 (live_top hHere.live), hst.home hset hT, hst.lone, hst.among.clean, hst.grown.1, hHere.known, fun _ => ⟨by rw [hC], by rw [down_fresh]; exact hfr⟩⟩, hset', E, α', V', hsa', hV', ?_⟩
  rw [k₃]
  refine ⟨hst.pay, ⟨fun i hi => (k₁ i (Nat.lt_of_lt_of_le hi hst.lits.2)).trans (hst.lits.1 i hi), Nat.le_trans hst.lits.2 hsz⟩, hAm, k₅, by rw [hR₂]; exact n₁, by rw [hR₂]; exact n₂, by rw [hR₁]; exact hst.few, fun j kd hj => ?_, fun hG => ?_, fun f hf => by rw [← hst.lone f hf]; exact hsk, fun hG i j hij hj => ?_, Ground.Rooted.next (s := pt.st) (s' := st') hst.grown hs₀⟩
  · rw [hR₁] at hj
    obtain ⟨u, hu⟩ := hst.kids j kd hj
    have hrec : ∀ i ∈ kd.received, i < R.p.A.length := by
      cases hG : G.sent with
      | true =>
        unfold Loom.settled at hset
        rw [ite_eq_left hG] at hset
        rw [hset.2.1] at hj; cases hj
      | false =>
        unfold Loom.settled at hset
        rw [ite_eq_right (by rw [hG]; nofun)] at hset
        exact (hset.2.2.1 j (lt_of_getElem? hj) kd hj).1
    exact ⟨u, hu.cast, hu.ctx, hu.task, ⟨hu.linked.places, hu.linked.codes, hu.linked.auths.trans (List.map_congr_left fun i hi => (k₁ i (hrec i hi)).symm)⟩, by show lifeOf st'.S _ ≠ none; rw [hlf]; exact hu.known, by show _ ↔ lifeOf st'.S _ = _; rw [hlf]; exact hu.ended, hu.met⟩
  · obtain ⟨c₁, c₂⟩ := hst.count hG
    exact ⟨by show st'.S.C.length = _; rw [hC, hR₁]; exact c₁, c₂⟩
  · rcases Nat.lt_or_ge j R.p.A.length with h' | h'
    · rw [k₁ i (Nat.lt_trans hij h'), k₁ j h']; exact hst.mono hG i j hij h'
    · rcases Nat.lt_or_ge i R.p.A.length with hi | hi
      · rw [k₁ i hi]
        exact Nat.lt_of_lt_of_le (hHere.fit.lenA i (by rw [Pat.quit_len]; exact hi)) (hbs.above j (by rw [Pat.quit_len]; exact hj) (by rw [Pat.quit_len]; exact h'))
      · exact hup i j hi hij hj

/-- **A request of the plan on the data is a request of the plan that is executed**, legal and covered, and leads to the points of the next data. -/
theorem Loom.act_sound {hT : Tends W G U r} {R R' : Pass} {h : Head (Θo Φ) Empty} {x : Option Nat} (ha : G.act R h x = some R') : Asks W m (G.fact U r hT R) (onHead (LVal.on r) h) x (G.fact U r hT R') := by
  unfold Loom.act at ha
  split at ha
  · rename_i hc
    obtain ⟨hlit, hpl⟩ := hc
    split at ha
    · rename_i d hd
      obtain ⟨M₀, hM₀, ha⟩ := Option.bind_eq_some_iff.1 ha
      split at ha
      · rename_i hcond
        obtain ⟨hap, hall, hvin, hset'⟩ := hcond
        cases ha
        rintro l pt ho ⟨hset, E, α, V, hsa, hV, hst⟩
        rw [hT.ctx]
        have hmv := hall E (hst.ending)
        unfold Loom.moves at hmv
        split at hmv
        · rename_i M hM
          obtain ⟨e₁, e₂, e₃, htc⟩ := hmv
          have e₁ : M.p = M₀.p.quit E := e₁.elim (fun hd => steady_quit hd hM hM₀) id
          have hHere := hst.among.here
          have he : onHead (LVal.on r) h = onHead (LVal.on ⟨α, r.q, r.v⟩) h := head_agree (P := inside G.n) (fun v hv => (on_agree hst.lits.1 hv).symm) hlit
          have hreq := request_on (r := ⟨α, r.q, r.v⟩) (env := pt.env) hst.env hpl hd
          have hk : KInvCA pt.st.S := hHere.kernel
          have hdry : (d.on ⟨α, r.q, r.v⟩).Dry Φ pt.st U.ctx := apart_dry hT.known.reads hHere hT.flags hap fun i x j y e => by
            subst e
            have hM' : next G.K (R.p.quit E) (R.fills E) (.transfer i x j y) = some M := hM
            simp only [next] at hM'
            split at hM'
            · rename_i hp; exact hHere.fit.sameShape hk hp.1.1.1 hp.1.1.2.1 hp.1.2.2.1
            · cases hM'
          obtain ⟨m₀, hsm, -⟩ := hset.cases hT.apart hst
          obtain ⟨g₁, -, g₃⟩ := next_sound hHere hst.contents hT.known hM (fun b hb => by rw [hT.still] at hb; cases hb) fun _ b hb k hk hr ha => hst.among.anchored hb hk hr ha
          rw [e₁, e₂] at htc
          have hgrow := (next_sizes hM).2
          rw [e₁, Pat.quit_len, Pat.quit_len] at hgrow
          have hgrow : M₀.p.A.length ≤ R.p.A.length + 1 := by rw [hgrow]; split <;> omega
          obtain ⟨h₁, h₂, h₃⟩ := Loom.leads_sound (m := m) (hT := hT) (R' := ⟨M₀.p, M₀.V, bindOn R.env x M₀.v, R.kids⟩) (x := x) (v := M₀.v) (ch := M.ch) ho hset hsa hV hst hdry (by rw [down_on]; exact g₁) (by rw [down_on]; exact next_fresh hM) (fun C => next_orderly hHere hsm.1 hT.still hM) ⟨rfl, rfl⟩ hset' hvin htc fun m' o w s' hadm hs => by
            rw [down_on] at hadm hs
            obtain ⟨α', k₁, k₂, k₃, k₄, k₅, k₆, -, k₈⟩ := g₃ m' o w s' hadm hs
            have hbs := next_beside hHere hM k₈ hs
            rw [← down_on] at hbs
            rw [e₁] at k₂ k₄ k₅ hbs; rw [e₂] at k₅; rw [e₃] at k₃
            exact ⟨α', fun i hi => k₁ i (by rw [Pat.quit_len]; exact hi), by rwa [Pat.quit_len, Pat.quit_len] at k₂, k₃, k₄, k₅, k₆, hbs, fun i j h₁ h₂ h₃ => by have h₃ : j < M₀.p.A.length := h₃; omega⟩
          exact ⟨d.on ⟨α, r.q, r.v⟩, by rw [he]; exact hreq, h₁, h₂, h₃⟩
        · exact hmv.elim
      · cases ha
    · cases ha
  · cases ha

/-! ### The reserved authorities (B4.6.2; B5.9.1) -/

/-- The providers of the access that an operand names, for a reservation or a right that the frame does not hold itself (B3.2.2). -/
def wayOf (via : List (Nat × List Nat)) : Opd → List Opd
  | .var x => ((via.lookup x).getD []).map .var
  | _ => []

theorem wayOf_on {r : Sense} {via : List (Nat × List Nat)} (o : Opd) : (wayOf via o).map (onOpd (LVal.on r)) = wayOf via o := by
  cases o with
  | var x => exact (List.map_map ..).trans (List.map_congr_left fun _ _ => rfl)
  | _ => rfl

/-- The declared routes of a head: for each need, the providers that `via` gives, and none for an authority that the frame holds itself. -/
def routesFor (via : List (Nat × List Nat)) : Head (Θo Φ) Empty → Routes
  | .value _ _ | .pure _ _ | .join _ | .ext _ _ => []
  | .transfer s d => [wayOf via s, wayOf via d]
  | .readV d | .follow d _ | .write d _ | .derive d _ | .release d | .install _ d | .fin (.release d) => [wayOf via d]
  | _ => [[]]

/-- The head respects the reserved roles, by these routes, whichever created contexts have ended. -/
def Loom.heeds (G : Loom Φ) (R : Pass) (h : Head (Θo Φ) Empty) : Prop := ∀ x ∈ G.dest, headAll (inside G.n) h = true ∧ match h with
  | .join _ => True
  | h => ∀ E ∈ R.endings, (R.p.quit E).spares R.env h (routesFor G.via h) x

instance decTendedHeeds (G : Loom Φ) (R : Pass) (h : Head (Θo Φ) Empty) : Decidable (G.heeds R h) := by
  unfold Loom.heeds
  refine @List.decidableBAll _ _ (fun x => @instDecidableAnd _ _ _ ?_) _
  split <;> infer_instance

/-- **A head that respects the reserved roles on the data respects their authorities in the state** (B4.6.2), with the same routes at each point. -/
theorem Loom.heeds.sound {hT : Tends W G U r} {R : Pass} {h : Head (Θo Φ) Empty} (hh : G.heeds R h) {l : Past (Θo Φ) Empty} {pt : Point} (hp : (G.fact U r hT R).holds l pt) : ∀ x ∈ W.dest, Disciplined x (pt.st.S.view W.ctx) pt.env (.head (onHead (LVal.on r) h)) (routesFor G.via h) := by
  intro x hx
  rw [hT.dest.1] at hx
  obtain ⟨x, hxd, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hlit, hh⟩ := hh x hxd
  obtain ⟨-, E, α, V, -, -, hst⟩ := hp
  rw [hT.ctx]
  split at hh
  · -- an awaiting exercises nothing
    refine ⟨[], rfl, fun d hd => ⟨nofun, nofun, fun hc => ?_⟩⟩
    obtain ⟨d', -, e⟩ := Option.map_eq_some_iff.1 hd
    cases e
    rcases hc with hc | hc <;> exact hc
  · have := hst.among.here.fit.disciplined hst.among.here.kernel hst.env (hh E (hst.ending))
    rw [show onHead (LVal.on r) h = onHead (LVal.on ⟨α, r.q, r.v⟩) h from head_agree (P := inside G.n) (fun v hv => (on_agree hst.lits.1 hv).symm) hlit, ← hst.lits.1 x (hT.dest.2 x hxd)]
    have hr : routesOn ⟨α, r.q, r.v⟩ (routesFor G.via h) = routesFor G.via h := by
      cases h with
      | fin e => cases e <;> first | rfl | exact congrArg (· :: []) (wayOf_on _)
      | transfer s d => exact (congrArg (· :: _) (wayOf_on s)).trans (congrArg (fun b => [wayOf G.via s, b]) (wayOf_on d))
      | _ => first | rfl | exact congrArg (· :: []) (wayOf_on _)
    rwa [hr] at this

end

end Ern.Corpus.ControlFlow.Roles
