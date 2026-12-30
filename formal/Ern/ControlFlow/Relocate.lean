import Ern.ControlFlow.Withdrawal

/-!
# The constructs of a body, in the frame of its activation (B4.5.1)

A callee evaluates its body with its literals placed in its own frame (`Plan.rebase`). The formation of the constructs that the body contains is kept: the names, the ways and the stages are the same.

* `Site.rebase`, `Guarded.rebase`: the same construct, placed; `Site.plan_rebase`, `Site.sealed_rebase`, `Guarded.plan_rebase`: its elaboration is the placed elaboration;
* `Site.Formed.rebase`, `Guarded.Formed.rebase`: its formation is kept, with its withdrawals.

So the results on an occurrence of a site hold for the sites of a function at any depth of its calls.
-/

namespace Ern.ControlFlow

variable {Θ : Contracts} {X : Type} {a p : Nat}

/-! ## Names and ways -/

private theorem filterMap_eq {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by rw [List.filterMap_cons, List.filterMap_cons, h x (.head _), filterMap_eq (l := l) fun y hy => h y (.tail _ hy)]

theorem Opd.avoids_rebase {x : Nat} : ∀ {o : Opd}, (o.rebase a p).Avoids x ↔ o.Avoids x
  | .lit _ | .var _ | .nth _ _ => Iff.rfl

theorem Opd.name_rebase : ∀ {o : Opd}, (o.rebase a p).name? = o.name?
  | .lit _ | .var _ | .nth _ _ => rfl

theorem EndOp.avoids_rebase {x : Nat} : ∀ {e : EndOp}, (e.rebase a p).Avoids x ↔ e.Avoids x
  | .release _ | .endV _ => Opd.avoids_rebase

theorem ScopeDecl.avoids_rebase {x : Nat} {d : ScopeDecl} : (d.rebase a p).Avoids x ↔ d.Avoids x := by
  unfold ScopeDecl.Avoids ScopeDecl.rebase
  refine and_congr ⟨fun h u hu => ?_, fun h u hu => ?_⟩ ⟨fun h e he => ?_, fun h e he => ?_⟩
  · have := h _ (Option.mem_map_of_mem _ hu); exact ⟨Opd.avoids_rebase.1 this.1, Opd.avoids_rebase.1 this.2⟩
  · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hu)
    exact ⟨Opd.avoids_rebase.2 (h u' hu').1, Opd.avoids_rebase.2 (h u' hu').2⟩
  · exact EndOp.avoids_rebase.1 (h _ (List.mem_map_of_mem he))
  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he; exact EndOp.avoids_rebase.2 (h e' he')

theorem ScopeDecl.spares_rebase {x : Nat} {d : ScopeDecl} : (d.rebase a p).Spares x ↔ d.Spares x := by
  unfold ScopeDecl.Spares ScopeDecl.rebase
  refine and_congr Iff.rfl ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · have := h _ (Option.mem_map_of_mem _ hu); exact this
  · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 hu); exact h u' hu'

theorem Callee.opd_rebase {f : Callee} : (f.rebase a p).opd? = f.opd?.map (·.rebase a p) := by cases f <;> rfl

theorem Plan.avoids_rebase {x : Nat} : ∀ {q : Plan Θ X}, (q.rebase a p).Avoids x ↔ q.Avoids x
  | .skip | .trap => Iff.rfl
  | .op h _ q r => by
    refine and_congr ⟨fun H o ho => ?_, fun H o ho => ?_⟩ (and_congr avoids_rebase avoids_rebase)
    · exact Opd.avoids_rebase.1 (H _ (by rw [Head.opds_rebase]; exact List.mem_map_of_mem ho))
    · rw [Head.opds_rebase] at ho; obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho; exact Opd.avoids_rebase.2 (H o' ho')
  | .seq _ _ | .edge _ _ _ => and_congr avoids_rebase avoids_rebase
  | .cond _ _ _ => and_congr Opd.avoids_rebase (and_congr avoids_rebase avoids_rebase)
  | .loop q | .block _ _ q => avoids_rebase (q := q)
  | .exit _ o => by
    refine ⟨fun H e he => ?_, fun H e he => ?_⟩
    · exact Opd.avoids_rebase.1 (H _ (Option.mem_map_of_mem _ he))
    · obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 he); exact Opd.avoids_rebase.2 (H e' he')
  | .scope _ _ => and_congr ScopeDecl.avoids_rebase avoids_rebase
  | .intro _ _ => Opd.avoids_rebase
  | .register d q => by
    refine and_congr ⟨fun H e he => ?_, fun H e he => ?_⟩ (and_congr ScopeDecl.avoids_rebase avoids_rebase)
    · exact Opd.avoids_rebase.1 (H _ (List.mem_map_of_mem he))
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 he; exact Opd.avoids_rebase.2 (H e' he')
  | .call c | .launch c _ => by
    have : (c.rebase a p).opds = c.opds.map (·.rebase a p) := by
      simp only [Call.opds, Call.rebase, List.map_append, List.map_map, Callee.opd_rebase]
      congr 1
      · cases c.fn.opd? <;> rfl
      · congr 1; congr 1; cases c.dest <;> rfl
    refine ⟨fun H o ho => Opd.avoids_rebase.1 (H _ (by rw [this]; exact List.mem_map_of_mem ho)), fun H o ho => ?_⟩
    rw [this] at ho; obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho; exact Opd.avoids_rebase.2 (H o' ho')

theorem Plan.spares_rebase {x : Nat} : ∀ {q : Plan Θ X}, (q.rebase a p).Spares x ↔ q.Spares x
  | .skip | .trap | .exit _ _ | .call _ | .launch _ _ | .intro _ _ => Iff.rfl
  | .op _ _ _ _ | .block _ _ _ => by first | exact and_congr Iff.rfl (and_congr spares_rebase spares_rebase) | exact and_congr Iff.rfl spares_rebase
  | .seq _ _ | .cond _ _ _ | .edge _ _ _ => and_congr spares_rebase spares_rebase
  | .loop q => spares_rebase (q := q)
  | .scope _ _ => and_congr ScopeDecl.spares_rebase spares_rebase
  | .register d q => by
    refine and_congr (and_congr ?_ ScopeDecl.spares_rebase) spares_rebase
    show x ∉ (d.prep.map fun e => (e.1, e.2.rebase a p)).map (·.1) ↔ _
    rw [List.map_map]; exact Iff.rfl

theorem Plan.ways_rebase : ∀ {q : Plan Θ X}, (q.rebase a p).ways = q.ways
  | .skip | .trap | .exit _ _ | .call _ | .launch _ _ | .intro _ _ | .register _ _ => rfl
  | .op _ _ _ _ | .seq _ _ | .cond _ _ _ | .edge _ _ _ => by simp only [Plan.rebase, Plan.ways, ways_rebase]
  | .loop q | .scope _ q => ways_rebase (q := q)
  | .block _ _ _ => by simp only [Plan.rebase, Plan.ways, ways_rebase]

/-! ## Protocols -/

def Written.rebase (a p : Nat) (w : Written Θ X) : Written Θ X := { w with eval := w.eval.rebase a p, opd := w.opd.rebase a p }

def SiteStage.rebase (a p : Nat) : SiteStage Θ X → SiteStage Θ X
  | .eval w => .eval (w.rebase a p)
  | .ask h x => .ask (h.rebase a p) x
  | .boundary => .boundary

theorem staging_rebase {l : List (SiteStage Θ X)} {C : Plan Θ X} : (staging l C).rebase a p = staging (l.map (·.rebase a p)) (C.rebase a p) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    show Plan.seq _ _ = Plan.seq _ _
    rw [show (l.foldr (fun t p => Plan.seq t.plan p) C).rebase a p = _ from ih]
    cases t <;> rfl

theorem SiteStage.reserves_rebase : ∀ {t : SiteStage Θ X}, (t.rebase a p).reserves = t.reserves
  | .eval _ | .boundary => rfl
  | .ask h x => by
    cases h with
    | derive o m => cases m <;> rfl
    | _ => rfl

theorem SiteStage.makes_rebase : ∀ {t : SiteStage Θ X}, (t.rebase a p).makes = t.makes
  | .eval _ | .boundary | .ask _ _ => rfl

theorem departures_rebase : ∀ {l : List (SiteStage Θ X)} {due : List Nat}, departures due (l.map (·.rebase a p)) = departures due l
  | [], _ => rfl
  | .eval w :: l, due => by
    show (w.eval.rebase a p).ways.map _ ++ departures due (l.map _) = _
    rw [Plan.ways_rebase, departures_rebase]; rfl
  | .ask h x :: l, due => by
    show departures (((SiteStage.ask h x).rebase a p).reserves.toList ++ due) (l.map _) = _
    rw [SiteStage.reserves_rebase, departures_rebase]; rfl
  | .boundary :: l, due => departures_rebase (l := l) (due := due)

theorem protocolRegion_rebase {n : Nat} {l : List (SiteStage Θ X)} : (protocolRegion n l).rebase a p = protocolRegion n (l.map (·.rebase a p)) := by
  unfold protocolRegion ScopeDecl.rebase withdrawals
  rw [departures_rebase]
  congr 1
  generalize perWay (departures [] l) = ds
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [List.flatMap_cons, List.map_append, ih, List.map_map]; rfl

/-- The protocol, placed in the frame. -/
def Guarded.rebase (a p : Nat) (G : Guarded Θ X) : Guarded Θ X := ⟨G.id, G.stages.map (·.rebase a p), G.rest.rebase a p, G.names⟩

theorem Guarded.plan_rebase {G : Guarded Θ X} : G.plan.rebase a p = (G.rebase a p).plan := by
  show Plan.scope _ _ = Plan.scope _ _
  unfold Guarded.region
  rw [protocolRegion_rebase, staging_rebase]; rfl

/-- **A protocol stays formed in the frame of its activation** (B4.5.1; B4.4.3; B5.5.2). -/
theorem Guarded.Formed.rebase {G : Guarded Θ X} (h : G.Formed) : (G.rebase a p).Formed := by
  refine ⟨fun t ht => ?_, fun w hw x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    rcases h.shape t' ht' with ⟨w, rfl⟩ | ⟨o, x, e, hx, hav⟩
    · exact .inl ⟨_, rfl⟩
    · refine .inr ⟨o.rebase a p, x, ?_, hx, fun z hz => Opd.avoids_rebase.2 (hav z hz)⟩
      rcases e with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  · obtain ⟨t', ht', e⟩ := List.mem_map.1 hw
    cases t' with
    | eval w' =>
      cases e
      have := h.evals w' ht' x hx
      exact ⟨Plan.avoids_rebase.2 this.1, Plan.spares_rebase.2 this.2⟩
    | ask | boundary => cases e
  · have : (G.stages.map (·.rebase a p)).filterMap SiteStage.makes = G.stages.filterMap SiteStage.makes := by
      rw [List.filterMap_map]; exact filterMap_eq fun t _ => SiteStage.makes_rebase
    show ((G.stages.map _).filterMap SiteStage.makes).Nodup
    rw [this]; exact h.once
  · show Separate (G.stages.map _)
    unfold Separate; rw [departures_rebase]; exact h.separate
  · obtain ⟨q, hq⟩ := h.boundary
    exact ⟨q.rebase a p, by show G.rest.rebase a p = _; rw [hq]; rfl⟩

/-! ## Sites -/

def Taken.rebase (a p : Nat) (t : Taken) : Taken := { t with opd := t.opd.rebase a p }

theorem Callee.name_rebase {f : Callee} : (f.rebase a p).opd?.bind Opd.name? = f.opd?.bind Opd.name? := by
  rw [Callee.opd_rebase]
  cases f.opd? with
  | none => rfl
  | some o => exact Opd.name_rebase

theorem Callee.signed_rebase {S : Nat → Option Sig} {f : Callee} {g : Sig} : (f.rebase a p).Signed S g ↔ f.Signed S g := by cases f <;> exact Iff.rfl

/-- The site, placed in the frame. -/
def Site.rebase (a p : Nat) (s : Site Θ X) : Site Θ X :=
  { s with fn := s.fn.rebase a p, args := s.args.map (·.rebase a p), admission := s.admission.map (·.rebase a p), implicit := s.implicit.map (·.rebase a p), dest := s.dest.map (·.rebase a p) }

section
variable {g : Sig} {s : Site Θ X}

theorem Site.evals_rebase : (s.rebase a p).evals = s.evals.map (·.rebase a p) := by
  unfold Site.evals Site.admitted Site.rebase
  rw [List.map_append]
  congr 1
  cases s.admission <;> rfl

theorem Site.early_rebase : (s.rebase a p).early g = (s.early g).map (·.rebase a p) := by
  have h₁ : ∀ l : List (Written Θ X), ((l.map (·.rebase a p)).flatMap fun w => SiteStage.eval w :: (Site.reserve g w).toList.map fun h => .ask h (some w.held)) =
      (l.flatMap fun w => SiteStage.eval w :: (Site.reserve g w).toList.map fun h => .ask h (some w.held)).map (·.rebase a p) := by
    intro l
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
      congr 1
      show SiteStage.eval (w.rebase a p) :: _ = SiteStage.eval (w.rebase a p) :: _
      congr 1
      have : Site.reserve g (w.rebase a p) = (Site.reserve g w).map (·.rebase a p) := by
        unfold Site.reserve
        rw [show Site.modeOf g (w.rebase a p) = Site.modeOf g w from rfl]
        split <;> rfl
      rw [this]
      cases Site.reserve g w <;> rfl
  unfold Site.early
  rw [List.map_append]
  congr 1
  · exact h₁ s.args
  · unfold Site.admitted Site.rebase; cases s.admission <;> rfl

theorem Site.internal_rebase : (s.rebase a p).internal = s.internal := by
  unfold Site.internal Site.rebase
  congr 1
  · rw [List.flatMap_map]; rfl
  · congr 1
    · rw [List.map_map]; rfl
    · cases s.dest <;> rfl

theorem line_rebase {l : List (Head Θ X × Option Nat)} {C : Plan Θ X} : (Site.line l C).rebase a p = Site.line (l.map fun h => (h.1.rebase a p, h.2)) (C.rebase a p) := by
  induction l with
  | nil => rfl
  | cons h l ih => show Plan.seq _ _ = Plan.seq _ _; rw [show (Site.line l C).rebase a p = _ from ih]; rfl

theorem Site.replaced_rebase : (s.rebase a p).replaced g = (s.replaced g).map (·.rebase a p) := by
  unfold Site.replaced Site.rebase
  rw [List.filter_map]; rfl

theorem Site.call_rebase : (s.call g).rebase a p = (s.rebase a p).call g := by
  unfold Site.call Call.rebase Site.rebase
  simp only [List.map_map]
  congr 1
  · refine List.map_congr_left fun w _ => ?_
    show (w.param, (Site.yielded g w).rebase a p) = (w.param, Site.yielded g (w.rebase a p))
    congr 1
    unfold Site.yielded
    rw [show Site.modeOf g (w.rebase a p) = Site.modeOf g w from rfl]
    split <;> rfl
  · cases s.dest <;> rfl

theorem Site.beyond_rebase : (s.beyond g).rebase a p = (s.rebase a p).beyond g := by
  show Plan.seq _ _ = Plan.seq _ _
  rw [show (Site.line (s.protocol g) (.call (s.call g))).rebase a p = _ from line_rebase]
  congr 2
  · unfold Site.protocol
    rw [Site.replaced_rebase]
    simp only [List.map_append, List.map_map]
    congr 1
    congr 1
    congr 1
    · unfold Site.rebase
      rw [List.zip_map_left, List.map_map]; rfl
    · unfold Site.rebase; cases s.dest <;> rfl
  · show Plan.call _ = Plan.call _
    rw [Site.call_rebase]

/-- The elaboration of a site, placed in the frame, is that of the placed site (B4.5.1). -/
theorem Site.plan_rebase : (s.plan g).rebase a p = (s.rebase a p).plan g := by
  rw [Site.plan_early, Site.plan_early, staging_rebase, Site.beyond_rebase, Site.early_rebase]

theorem Site.sealed_rebase : (s.sealed g).rebase a p = (s.rebase a p).sealed g := by
  show Plan.scope _ _ = Plan.scope _ _
  rw [protocolRegion_rebase, ← Site.early_rebase, ← Site.plan_rebase]; rfl

/-- **A site stays formed in the frame of its activation** (B4.4.1; B4.5.1), with its withdrawals. -/
theorem Site.Formed.rebase (h : s.Formed g) : (s.rebase a p).Formed g := by
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆, h₇, h₈⟩ := h
  have hnames : ∀ (l : List (Written Θ X)), (l.map (·.rebase a p)).filterMap (·.opd.name?) = l.filterMap (·.opd.name?) := fun l => by
    rw [List.filterMap_map]; exact filterMap_eq fun w _ => Opd.name_rebase
  have himp : (s.rebase a p).implicit.filterMap (·.opd.name?) = s.implicit.filterMap (·.opd.name?) := by
    show (s.implicit.map _).filterMap _ = _
    rw [List.filterMap_map]; exact filterMap_eq fun w _ => Opd.name_rebase
  have hdst : (s.rebase a p).dest.toList.filterMap (·.opd.name?) = s.dest.toList.filterMap (·.opd.name?) := by
    show (s.dest.map _).toList.filterMap _ = _
    cases s.dest with
    | none => rfl
    | some t => simp only [Option.map_some, Option.toList_some, List.filterMap_cons, List.filterMap_nil]; rw [show (t.rebase a p).opd.name? = t.opd.name? from Opd.name_rebase]
  refine ⟨⟨?_, ?_, ?_⟩, by rw [Site.internal_rebase]; exact h₄, ?_, ?_, ?_, ?_⟩
  · show ((s.args.map _).map _).Perm _; rw [List.map_map]; exact h₁
  · show (s.implicit.map _).length = _; rw [List.length_map]; exact h₂
  · show (s.dest.map _).isSome = _; rw [Option.isSome_map]; exact h₃
  · rw [Site.internal_rebase]
    unfold Site.fixed at h₅ ⊢
    rw [show (s.rebase a p).fn = s.fn.rebase a p from rfl, Callee.name_rebase, himp, hdst, show (s.rebase a p).args = s.args.map (·.rebase a p) from rfl, hnames]; exact h₅
  · rw [Site.internal_rebase, Site.evals_rebase]
    intro w hw x hx
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    exact ⟨Plan.avoids_rebase.2 (h₆ w' hw' x hx).1, Plan.spares_rebase.2 (h₆ w' hw' x hx).2⟩
  · rw [Site.evals_rebase, show (s.rebase a p).fn = s.fn.rebase a p from rfl, Callee.name_rebase, himp, hdst]
    intro w hw x hx
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw
    exact Plan.spares_rebase.2 (h₇ w' hw' x hx)
  · rw [Site.evals_rebase, List.pairwise_map]
    refine h₈.imp fun h x hx => ?_
    rw [show ((_ : Written Θ X).rebase a p).opd.name? = _ from Opd.name_rebase] at hx
    exact Plan.spares_rebase.2 (h x hx)

theorem Site.separate_rebase (h : Separate (s.early g)) : Separate ((s.rebase a p).early g) := by
  rw [Site.early_rebase]; unfold Separate; rw [departures_rebase]; exact h

theorem Site.unbroken_rebase (h : s.Unbroken g) : (s.rebase a p).Unbroken g := by
  unfold Site.Unbroken; rw [Site.early_rebase, departures_rebase]; exact h

/-! ## Launches (B7.3) -/

/-- The launch, placed in the frame. -/
def Launch.rebase (a p : Nat) (L : Launch Θ X) : Launch Θ X := { L with site := L.site.rebase a p }

theorem operands_rebase {C : Plan Θ X} : ∀ {l : List (Written Θ X)}, (Site.operands g l C).rebase a p = Site.operands g (l.map (·.rebase a p)) (C.rebase a p)
  | [] => rfl
  | w :: l => by
    show Plan.seq _ _ = Plan.seq _ _
    congr 1
    rw [line_rebase, operands_rebase]
    congr 1
    show List.map _ (List.map _ (Site.reserve g w).toList) = List.map _ (Site.reserve g (w.rebase a p)).toList
    unfold Site.reserve
    rw [show Site.modeOf g (w.rebase a p) = Site.modeOf g w from rfl]
    split <;> rfl

/-- The elaboration of a launch, placed in the frame, is that of the placed launch (B7.3; B4.5.1). -/
theorem Launch.plan_rebase {L : Launch Θ X} : (L.plan g).rebase a p = (L.rebase a p).plan g := by
  have h₁ : ∀ w : Written Θ X, (L.yielded g w).rebase a p = (L.rebase a p).yielded g (w.rebase a p) := fun w => by
    unfold Launch.yielded
    rw [show Site.modeOf g (w.rebase a p) = Site.modeOf g w from rfl]
    split <;> first | rfl | (show (if w.param ∈ L.kept then _ else _ : Opd).rebase a p = if w.param ∈ L.kept then _ else _; split <;> rfl) | (show (if w.param ∈ L.direct then _ else _ : Opd).rebase a p = if w.param ∈ L.direct then _ else _; split <;> rfl)
  have hcall : (L.call g).rebase a p = (L.rebase a p).call g := by
    unfold Launch.call Call.rebase Launch.rebase Site.rebase
    simp only [List.map_map]
    congr 1
    exact List.map_congr_left fun w _ => Prod.ext rfl (h₁ w)
  have hprot : (L.protocol g).map (fun h => (h.1.rebase a p, h.2)) = (L.rebase a p).protocol g := by
    unfold Launch.protocol
    rw [show (L.rebase a p).site = L.site.rebase a p from rfl, Site.replaced_rebase, show (L.site.rebase a p).args = L.site.args.map (·.rebase a p) from rfl, List.filter_map]
    simp only [List.map_append, List.map_map]
    congr 1
    congr 1
    unfold Site.rebase
    rw [List.zip_map_left, List.map_map]; rfl
  have hwit : (L.witnesses g).map (fun h => (h.1.rebase a p, h.2)) = (L.rebase a p).witnesses g := by
    unfold Launch.witnesses
    rw [show (L.rebase a p).site = L.site.rebase a p from rfl, show (L.site.rebase a p).args = L.site.args.map (·.rebase a p) from rfl, List.filter_map]
    simp only [List.map_map]; rfl
  have hbey : (L.beyond g).rebase a p = (L.rebase a p).beyond g := by
    show Plan.seq _ _ = Plan.seq _ _
    rw [show (Site.line (L.protocol g) _).rebase a p = _ from line_rebase, hprot]
    congr 2
    show Plan.seq (Plan.launch _ _) ((Site.line (L.witnesses g) .skip).rebase a p) = Plan.seq _ _
    rw [line_rebase, hwit, hcall]; rfl
  unfold Launch.plan
  rw [operands_rebase, ← hbey]
  congr 1
  show (L.site.admitting (L.beyond g)).rebase a p = (L.site.rebase a p).admitting _
  unfold Site.admitting Site.rebase
  cases L.site.admission <;> rfl

theorem Launch.sealed_rebase {L : Launch Θ X} : (L.sealed g).rebase a p = (L.rebase a p).sealed g := by
  show Plan.scope _ _ = Plan.scope _ _
  rw [protocolRegion_rebase, ← Site.early_rebase, ← Launch.plan_rebase]; rfl

theorem Launch.Formed.rebase {L : Launch Θ X} (h : L.Formed g) : (L.rebase a p).Formed g := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₈, h₇⟩ := h
  refine ⟨h₁.rebase, by show (L.site.dest.map _) = none; rw [h₂]; rfl, h₃, h₄, h₅, fun i hi => ?_, fun i hi => ?_, by show L.task ∉ (L.site.rebase a p).internal; rw [Site.internal_rebase]; exact h₇⟩
  · obtain ⟨w, hw, h⟩ := h₆ i hi
    exact ⟨w.rebase a p, List.mem_map.2 ⟨w, hw, rfl⟩, h⟩
  · obtain ⟨w, hw, h⟩ := h₈ i hi
    exact ⟨w.rebase a p, List.mem_map.2 ⟨w, hw, rfl⟩, h⟩

/-! ## Literals -/

def Feeding.rebase (a p : Nat) : Feeding → Feeding
  | .move o h t => .move (o.rebase a p) h t
  | .share o h => .share (o.rebase a p) h
  | .lend o h t => .lend (o.rebase a p) h t
  | .copy o x => .copy (o.rebase a p) x
  | .nested o => .nested (o.rebase a p)

def Field.rebase (a p : Nat) (f : Field Θ X) : Field Θ X := { f with eval := f.eval.rebase a p, takes := f.takes.rebase a p, into := f.into.rebase a p }

/-- The literal, placed in the frame. -/
def Literal.rebase (a p : Nat) (L : Literal Θ X) : Literal Θ X := { L with fields := L.fields.map (·.rebase a p) }

section
variable {L : Literal Θ X}

private theorem flatMap_same {α β : Type} {f g : α → List β} {l : List α} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def, List.flatMap_def, List.map_congr_left h]

theorem Feeding.names_rebase : ∀ {t : Feeding}, (t.rebase a p).names = t.names
  | .move _ _ _ | .share _ _ | .lend _ _ _ | .copy _ _ | .nested _ => rfl

theorem Feeding.source_rebase : ∀ {t : Feeding}, (t.rebase a p).source = t.source.rebase a p
  | .move _ _ _ | .share _ _ | .lend _ _ _ | .copy _ _ | .nested _ => rfl

theorem Literal.names_rebase : (L.rebase a p).names = L.names := by
  unfold Literal.names Literal.rebase
  rw [List.flatMap_map]
  exact flatMap_same fun f _ => Feeding.names_rebase

theorem Literal.early_rebase : (L.rebase a p).early = L.early.map (·.rebase a p) := by
  unfold Literal.early Literal.rebase
  rw [List.flatMap_map, List.map_flatMap]
  refine flatMap_same fun f _ => ?_
  obtain ⟨ev, t, k, d⟩ := f
  cases t <;> rfl

theorem Literal.engagement_rebase : (L.rebase a p).engagement = L.engagement.map fun e => (e.1.rebase a p, e.2) := by
  unfold Literal.engagement Literal.rebase
  simp only [List.flatMap_map, List.map_append, List.map_flatMap]
  congr 1
  · refine flatMap_same fun f _ => ?_
    obtain ⟨ev, t, k, d⟩ := f; cases t <;> rfl
  · congr 1
    all_goals
      refine flatMap_same fun f _ => ?_
      obtain ⟨ev, t, k, d⟩ := f; cases t <;> rfl

theorem Literal.followed_rebase {C : Plan Θ X} : (L.followed C).rebase a p = (L.rebase a p).followed (C.rebase a p) := by
  show Plan.scope _ _ = Plan.scope _ _
  rw [protocolRegion_rebase, ← Literal.early_rebase, staging_rebase, ← Literal.early_rebase]
  congr 2
  show Plan.seq _ _ = Plan.seq _ _
  congr 1
  rw [Literal.engagement_rebase]; exact line_rebase

/-- **A literal stays formed in the frame of its activation** (B5.4.1; B4.5.1). -/
theorem Literal.Formed.rebase (h : L.Formed) : (L.rebase a p).Formed := by
  have mem : ∀ {f : Field Θ X}, f ∈ (L.rebase a p).fields → ∃ f' ∈ L.fields, f = f'.rebase a p := fun hf => by
    obtain ⟨f', h₁, h₂⟩ := List.mem_map.1 hf; exact ⟨f', h₁, h₂.symm⟩
  refine ⟨by rw [Literal.names_rebase]; exact h.names, fun f hf x hx => ?_, fun f hf x hx => ?_, ?_, fun f hf f' hf' x hx => ?_, ?_, h.shape, fun f hf => ?_, ?_⟩
  · obtain ⟨f, hf₁, rfl⟩ := mem hf
    rw [Literal.names_rebase] at hx
    have := h.fixed f hf₁ x hx
    exact ⟨by show (f.takes.rebase a p).source.Avoids x; rw [Feeding.source_rebase]; exact Opd.avoids_rebase.2 this.1, Opd.avoids_rebase.2 this.2⟩
  · obtain ⟨f, hf₁, rfl⟩ := mem hf
    rw [Literal.names_rebase] at hx
    exact ⟨Plan.avoids_rebase.2 (h.evals f hf₁ x hx).1, Plan.spares_rebase.2 (h.evals f hf₁ x hx).2⟩
  · show (L.fields.map _).Pairwise _
    rw [List.pairwise_map]
    refine h.sources.imp fun {f f'} h x hx => ?_
    rw [show (f.rebase a p).takes.source.name? = f.takes.source.name? by show (f.takes.rebase a p).source.name? = _; rw [Feeding.source_rebase]; exact Opd.name_rebase] at hx
    exact Plan.spares_rebase.2 (h x hx)
  · obtain ⟨f, hf₁, rfl⟩ := mem hf
    obtain ⟨f', hf₂, rfl⟩ := mem hf'
    rw [show (f.rebase a p).into.name? = f.into.name? from Opd.name_rebase] at hx
    exact Plan.spares_rebase.2 (h.dests f hf₁ f' hf₂ x hx)
  · rw [Literal.early_rebase]; unfold Separate; rw [departures_rebase]; exact h.separate
  · obtain ⟨f, hf₁, rfl⟩ := mem hf
    refine ⟨(h.parts f hf₁).1, fun e => (h.parts f hf₁).2 ?_⟩
    obtain ⟨ev, t, k, d⟩ := f
    cases t <;> exact e
  · show ((L.fields.map _).flatMap _).Nodup
    rw [List.flatMap_map]; exact h.once

end

/-- **The sites of a body stay formed in the frame of its activation** (B4.4.1–2; B4.5.1): every call that an activation reaches at any depth ends the elaboration of a formed site. -/
theorem Sited.rebase {S : Nat → Option Sig} {q : Plan Θ X} (h : Sited S q) : Sited S (q.rebase a p) := by
  have evals : ∀ {s : Site Θ X}, (∀ w ∈ s.evals, Sited S (w.eval.rebase a p)) → ∀ w ∈ (s.rebase a p).evals, Sited S w.eval := fun h w hw => by
    rw [Site.evals_rebase] at hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hw; exact h w' hw'
  induction h with
  | site h₁ h₂ h₃ _ ih => rw [Site.plan_rebase]; exact .site (Callee.signed_rebase.2 h₁) h₂.rebase (Site.unbroken_rebase h₃) (evals ih)
  | sealed h₁ h₂ h₃ _ ih => rw [Site.sealed_rebase]; exact .sealed (Callee.signed_rebase.2 h₁) h₂.rebase (Site.separate_rebase h₃) (evals ih)
  | launch h₁ h₂ h₃ _ ih => rw [Launch.plan_rebase]; exact .launch (Callee.signed_rebase.2 h₁) h₂.rebase (Site.unbroken_rebase h₃) (evals ih)
  | launched h₁ h₂ h₃ _ ih => rw [Launch.sealed_rebase]; exact .launched (Callee.signed_rebase.2 h₁) h₂.rebase (Site.separate_rebase h₃) (evals ih)
  | literal h₁ _ _ ih₁ ih₂ =>
    rw [Literal.followed_rebase]
    refine .literal h₁.rebase (fun f hf => ?_) ih₂
    obtain ⟨f', hf', rfl⟩ := List.mem_map.1 hf; exact ih₁ f' hf'
  | skip => exact .skip
  | trap => exact .trap
  | exit => exact .exit
  | intro => exact .intro
  | op _ _ i₁ i₂ => exact .op i₁ i₂
  | seq _ _ i₁ i₂ => exact .seq i₁ i₂
  | cond _ _ i₁ i₂ => exact .cond i₁ i₂
  | edge _ _ i₁ i₂ => exact .edge i₁ i₂
  | loop _ i => exact .loop i
  | block _ i => exact .block i
  | scope _ i => exact .scope i
  | register _ i => exact .register i

end

end Ern.ControlFlow
