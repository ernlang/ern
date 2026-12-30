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
structure Own (G : Loom) (U : Ground) (C : Crew Θf Empty) (r : Sense) (l : Past Θf Empty) (d : Demand Θf) (o : Obs) (s s' : Shared) : Prop where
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

/-- The request `d` leads from the data `R` to the data `R'`, with the local result `v`, if the created contexts `E` have ended. -/
def Loom.moves (G : Loom) (R R' : Pass) (d : Demand Θf) (v : Option LVal) (E : Nat → Bool) : Prop := match next G.K (R.p.quit E) (R.fills E) d with
  | some M => M.p = R'.p.quit E ∧ M.V = R'.fills E ∧ M.v = v ∧ (R.p.quit E).touches M.p M.V M.ch G.L G.Y
  | none => False

instance decTendedMoves (G : Loom) (R R' : Pass) (d : Demand Θf) (v : Option LVal) (E : Nat → Bool) : Decidable (G.moves R R' d v E) := by unfold Loom.moves; split <;> infer_instance

/-- **A request of the plan on the data.** -/
def Loom.act (G : Loom) (R : Pass) (h : Head Θf Empty) (x : Option Nat) : Option Pass :=
  if headAll (inside G.n) h = true ∧ plainHead h = true then
    match h.request (look R.env) with
    | some (.core d) => (next G.K R.p (R.fills fun _ => false) d).bind fun M =>
        if (∀ E ∈ endings R.kids.length, G.moves R ⟨M.p, M.V, bindOn R.env x M.v, R.kids⟩ d M.v E) ∧ (∀ v ∈ M.v, inside M.p.A.length v = true) ∧ G.settled ⟨M.p, M.V, bindOn R.env x M.v, R.kids⟩ then some ⟨M.p, M.V, bindOn R.env x M.v, R.kids⟩ else none
    | _ => none
  else none

/-- What the terms give to an activation, for its interpretation of the roles. -/
structure Tends (W : Weave Θf) (G : Loom) (U : Ground) (r : Sense) : Prop where
  ctx : W.ctx = U.ctx
  known : Knows G.K r.q r.v
  still : G.K.out = []
  low : ∀ i ∈ G.Y, i < G.n
  rely : ∀ s s', W.rely U.ctx s s' → s' = s ∨ (IdsBound s'.S ∧ (∃ (b : Nat) (d : Demand Θf) (o : Obs) (w : Edge × Option LVal), b ≠ U.ctx ∧ Succ b d s o w s') ∧
    if G.sent then ∃ a L Y, a ≠ U.ctx ∧ Aside a L Y s s' else ∃ a u K, a ≠ 0 ∧ s.S.Live a ∧ U.cast a = some u ∧ U.tasks u.fn = some K ∧ K.gives (K.Lam u) u.creator u.args u.before s s')
  apart : G.sent = false → U.ctx = 0
  fresh : ∀ k, G.first ≤ k → U.old ≤ r.q k
  single : U.old ≠ 0 → ∃ f, U.frame = some (f, [])
  tasks : U.tasks = W.tasks ∧ U.cast = W.cast ∧ ∀ f K, G.errands f = some K → W.tasks f = some K.task
  assoc : ∀ f t s, W.assoc f U.ctx t s
  plain : G.sent = false → G.L = [] ∧ G.Y = []
  dest : W.dest = G.dest.map r.a ∧ ∀ x ∈ G.dest, x < G.n
  owed : ∀ {l : Past Θf Empty} {d : Demand Θf} {o : Obs} {s s' : Shared}, W.owed l → Own G U ⟨W.tasks, W.cast⟩ r l d o s s' → W.owed (l ++ [Rec.of U.ctx d o s s'])

section
variable {W : Weave Θf} {G : Loom} {U : Ground} {r : Sense} {m : Mach}

theorem quit_sizes {p : Pat} {E : Nat → Bool} : (p.quit E).P = p.P ∧ (p.quit E).ext = p.ext ∧ (p.quit E).A.length = p.A.length := ⟨rfl, rfl, Pat.quit_len⟩

/-- **The fact that the data are**, for a context that has neighbours: each point that they stand for, whichever created contexts have ended. -/
def Loom.fact (G : Loom) (U : Ground) (r : Sense) (hT : Tends W G U r) (R : Pass) : Sure W where
  holds _ pt := G.settled R ∧ ∃ E α, Stands G U r R E α pt
  steady := fun _ pt s' ⟨hset, E, α, h⟩ hr => by
    rw [hT.ctx] at hr
    rcases hT.rely _ _ hr with rfl | ⟨hi', ⟨b, d, o, w, hb, hs⟩, hg⟩
    · exact ⟨hset, E, α, h⟩
    · cases hG : G.sent with
      | true => rw [hG] at hg; exact ⟨hset, E, α, h.created hG hset hs hb hi' hg⟩
      | false =>
        rw [hG] at hg
        obtain ⟨E', h'⟩ := h.creator hG hset hs (by rw [← hT.apart hG]; exact hb) hi' hg
        exact ⟨hset, E', α, h'⟩

theorem mem_endings_length {R : Pass} {α : Nat → Nat} {E : Nat → Bool} {pt : Point} (h : Stands G U r R E α pt) : E ∈ endings R.kids.length := mem_endings h.few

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

/-- A request on roles is disciplined (B7.2; B7.33): it attaches no anchor, it creates no context, and its transfers stay in its frame. -/
theorem next_orderly {C : Crew Θf Empty} {K : Known} {p : Pat} {α π ν : Nat → Nat} {V : List (Option Nat)} {st : Shared} {c : Nat} {l : Past Θf Empty} (h : Here p α π st c) (hs : p.solo = false) (hK : K.out = []) {d : Demand Θf} {M : Move} (hn : next K p V d = some M) : C.Orderly c l (d.on ⟨α, π, ν⟩) st := by
  cases d with
  | transfer i a j b =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      obtain ⟨hp, ho, -, -⟩ := hp
      obtain ⟨-, -, -, -, -, -, -, -, hpa, -⟩ := id hp
      have hpa := hpa.resolve_left (by rw [hs]; nofun)
      have hpb := ho.resolve_right (by rw [hK]; exact fun h => nomatch h.1)
      refine .inl ?_
      show OptP (st.S.flat.pframe (π a)) (fun f => OptP (st.S.flat.pframe (π b)) (fun g => st.S.ancestorC g f) False) False
      rw [h.fit.frame (pframe_iff.1 hpa), h.fit.frame (pframe_iff.1 hpb)]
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
    exact ⟨_, hset.2.1 E (mem_endings h.few), fun n _ => by rw [hT hG]; exact Nat.succ_ne_zero n⟩

/-- No place that was there before a created context is of its frame. -/
theorem Stands.home {R : Pass} {E : Nat → Bool} {α : Nat → Nat} {pt : Point} (h : Stands G U r R E α pt) (hset : G.settled R) (hT : Tends W G U r) : ∀ q < U.old, ¬ Ours pt.st.S U.ctx (.place q) := fun q hq ⟨f, hf, e⟩ => by
  obtain ⟨f₀, hf₀⟩ := hT.single (by omega)
  have hl : _ = [f₀] := h.lone _ hf₀
  rw [hl] at hf
  cases List.mem_singleton.1 hf
  obtain ⟨k, hk, rfl, hp⟩ := h.among.here.fit.framed (r := q) (by rw [SC.view_top hl]; exact pframe_iff.1 e)
  have := hT.fresh k (hset.1 k hk ((S3.pframe_congr (s := R.p.s) (s' := (R.p.quit E).s) rfl k).symm.trans (pframe_iff.2 hp)))
  omega

/-- **A request of the plan on the data is a request of the plan that is executed**, legal and covered, and leads to the points of the next data. -/
theorem Loom.act_sound {hT : Tends W G U r} {R R' : Pass} {h : Head Θf Empty} {x : Option Nat} (ha : G.act R h x = some R') : Asks W m (G.fact U r hT R) (onHead (LVal.on r) h) x (G.fact U r hT R') := by
  unfold Loom.act at ha
  split at ha
  · rename_i hc
    obtain ⟨hlit, hpl⟩ := hc
    split at ha
    · rename_i d hd
      obtain ⟨M₀, hM₀, ha⟩ := Option.bind_eq_some_iff.1 ha
      split at ha
      · rename_i hcond
        obtain ⟨hall, hvin, hset'⟩ := hcond
        cases ha
        rintro l pt ho ⟨hset, E, α, hst⟩
        rw [hT.ctx]
        have hmv := hall E (mem_endings hst.few)
        unfold Loom.moves at hmv
        split at hmv
        · rename_i M hM
          obtain ⟨e₁, e₂, e₃, htc⟩ := hmv
          have hHere := hst.among.here
          have he : onHead (LVal.on r) h = onHead (LVal.on ⟨α, r.q, r.v⟩) h := head_agree (P := inside G.n) (fun v hv => (on_agree hst.lits.1 hv).symm) hlit
          have hreq := request_on hst.env hpl hd
          obtain ⟨m₀, hsm, hκ⟩ := hset.cases hT.apart hst
          obtain ⟨g₁, g₂, g₃⟩ := next_sound hHere hst.contents hT.known hM fun b hb => by rw [hT.still] at hb; cases hb
          refine ⟨d.on ⟨α, r.q, r.v⟩, by rw [he]; exact hreq, g₁, g₂, fun o w st' hadm hs => ?_⟩
          obtain ⟨α', k₁, k₂, k₃, k₄, k₅, k₆, -, k₈⟩ := g₃ m o w st' hadm hs
          have hbs := next_beside hHere hM k₈ hs
          have hL := hT.known.reads
          have hAs := hst.among.touches hsm hκ hs hbs.stays k₄ k₁ hbs.fresh hbs.above hbs.spares k₅ hL hbs.clean k₆ htc
          have hAm := hst.among.next hκ hsm hs k₄ k₁ hbs.above hAs htc
          have hC : st'.S.C = pt.st.S.C := hbs.stays.2.2.2
          have hlf : ∀ b, lifeOf st'.S b = lifeOf pt.st.S b := fun b => by unfold lifeOf; rw [hC]
          have hsk : st'.S.stk U.ctx = pt.st.S.stk U.ctx := by unfold SC.stk; rw [hC]
          have hY : G.Y.map α = G.Y.map r.a := List.map_congr_left fun i hi => hst.lits.1 i (hT.low i hi)
          have hsz : R.p.A.length ≤ M₀.p.A.length := by rw [← Pat.quit_len (p := R.p) (E := E), ← Pat.quit_len (p := M₀.p) (E := E), ← e₁]; exact k₂
          have k₁' : ∀ i < R.p.A.length, α' i = α i := fun i hi => k₁ i (by rw [Pat.quit_len]; exact hi)
          obtain ⟨n₁, n₂⟩ := env_next (x := x) (v := M₀.v) hst.env hst.inside k₁' hsz hvin
          rw [hY] at hAs
          refine ⟨by rw [k₃], hT.owed ho ⟨⟨w, hs⟩, hHere.kernel, hAs, next_orderly hHere hsm.1 hT.still hM, by rw [hlf]; exact live_iff_life.1 (live_top hHere.live), hst.home hset hT, hst.lone, hst.among.clean, hst.grown.1, hHere.known, fun _ => ⟨by rw [hC], next_fresh hM⟩⟩, hset', E, α', ?_⟩
          rw [k₃, e₃]
          refine ⟨hst.pay, ⟨fun i hi => (k₁' i (Nat.lt_of_lt_of_le hi hst.lits.2)).trans (hst.lits.1 i hi), Nat.le_trans hst.lits.2 hsz⟩, by rw [← e₁]; exact hAm, ?_, n₁, n₂, hst.few, fun j kd hj => ?_, fun hG => ?_, fun f hf => by rw [← hst.lone f hf]; exact hsk, fun hG i j hij hj => ?_, hst.grown.next hs⟩
          · have := k₅
            rw [e₁, e₂] at this; exact this
          · obtain ⟨u, hu⟩ := hst.kids j kd hj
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
            exact ⟨u, hu.cast, hu.ctx, hu.task, ⟨hu.linked.places, hu.linked.codes, hu.linked.auths.trans (List.map_congr_left fun i hi => (k₁' i (hrec i hi)).symm)⟩, by rw [hlf]; exact hu.known, by rw [hlf]; exact hu.ended, hu.met⟩
          · obtain ⟨c₁, c₂⟩ := hst.count hG
            exact ⟨by rw [hC]; exact c₁, c₂⟩
          · have hj' : j < M.p.A.length := by rw [e₁, Pat.quit_len]; exact hj
            rcases Nat.lt_or_ge j R.p.A.length with h' | h'
            · rw [k₁' i (Nat.lt_trans hij h'), k₁' j h']; exact hst.mono hG i j hij h'
            · have hgrow : M.p.A.length ≤ R.p.A.length + 1 := by
                have := (next_sizes hM).2
                rw [Pat.quit_len] at this; rw [this]; split <;> omega
              have hi : i < R.p.A.length := by omega
              rw [k₁' i hi]
              exact Nat.lt_of_lt_of_le (hHere.fit.lenA i (by rw [Pat.quit_len]; exact hi)) (hbs.above j hj' (by rw [Pat.quit_len]; exact h'))
        · exact hmv.elim
      · cases ha
    · cases ha
  · cases ha

/-! ### The reserved authorities (B4.6.2; B5.9.1) -/

/-- The declared routes of a head, whose authorities the frame holds itself: one for each need. -/
def routesFor : Head Θf Empty → Routes
  | .value _ _ | .pure _ _ | .join _ | .ext _ _ => []
  | .transfer _ _ => [[], []]
  | _ => [[]]

/-- The head respects the reserved roles, by these routes, whichever created contexts have ended. -/
def Loom.heeds (G : Loom) (R : Pass) (h : Head Θf Empty) : Prop := ∀ x ∈ G.dest, headAll (inside G.n) h = true ∧ match h with
  | .join _ => True
  | h => ∀ E ∈ endings R.kids.length, (R.p.quit E).spares R.env h (routesFor h) x

instance decTendedHeeds (G : Loom) (R : Pass) (h : Head Θf Empty) : Decidable (G.heeds R h) := by
  unfold Loom.heeds
  refine @List.decidableBAll _ _ (fun x => @instDecidableAnd _ _ _ ?_) _
  split <;> infer_instance

/-- **A head that respects the reserved roles on the data respects their authorities in the state** (B4.6.2), with the same routes at each point. -/
theorem Loom.heeds.sound {hT : Tends W G U r} {R : Pass} {h : Head Θf Empty} (hh : G.heeds R h) {l : Past Θf Empty} {pt : Point} (hp : (G.fact U r hT R).holds l pt) : ∀ x ∈ W.dest, Disciplined x (pt.st.S.view W.ctx) pt.env (.head (onHead (LVal.on r) h)) (routesFor h) := by
  intro x hx
  rw [hT.dest.1] at hx
  obtain ⟨x, hxd, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hlit, hh⟩ := hh x hxd
  obtain ⟨-, E, α, hst⟩ := hp
  rw [hT.ctx]
  split at hh
  · -- an awaiting exercises nothing
    refine ⟨[], rfl, fun d hd => ⟨nofun, nofun, fun hc => ?_⟩⟩
    obtain ⟨d', -, e⟩ := Option.map_eq_some_iff.1 hd
    cases e
    rcases hc with hc | hc <;> exact hc
  · have := hst.among.here.fit.disciplined hst.among.here.kernel hst.env (hh E (mem_endings hst.few))
    rw [show onHead (LVal.on r) h = onHead (LVal.on ⟨α, r.q, r.v⟩) h from head_agree (P := inside G.n) (fun v hv => (on_agree hst.lits.1 hv).symm) hlit, ← hst.lits.1 x (hT.dest.2 x hxd)]
    have hr : routesOn ⟨α, r.q, r.v⟩ (routesFor h) = routesFor h := by cases h <;> rfl
    rwa [hr] at this

end

end Ern.Corpus.ControlFlow.Roles
