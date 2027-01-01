import Ern.ControlFlow.AlphaPlan
import Ern.ControlFlow.Accept

/-!
# The judgment commutes with a renaming of the source (B3.6, B3.7; P26)

* `Query.ren`, `Eff.Follows`: the queries and the effects of the renamed source;
* `demands_ren`, `oblsAt_ren`: its obligations are those of the source, on the renamed names;
* `flows_ren`: so are its facts at each node;
* `judged_ren`: so is its judgment.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable (f : Alpha)

/-! ## The renamed facts and queries -/

/-- The renamed fact (B3.6.1; P26): its key, if it is on a name. -/
def Atom.ren : Atom → Atom
  | .bound k => .bound (k.ren f)
  | .right k j a => .right (k.ren f) j a
  | .place k j p => .place (k.ren f) j p
  | .fits k ts => .fits (k.ren f) ts
  | .owing k t => .owing (k.ren f) t
  | .oblig k i => .oblig (k.ren f) i
  | a => a

/-- The renamed query: the same formula on the renamed facts. -/
def Query.ren (φ : Query) : Query := φ.subst fun a => .fact (a.ren f)

/-- The renamed data of the judgment (B3.6.1; P26): those that name the source are its declared providers and its facts at the entry. -/
def Rules.ren (G : Rules) : Rules := { G with route := fun i => (G.route i).map (·.ren f), entry := G.entry.map (·.ren f) }

def Obl.ren (c : Obl) : Obl := (c.1, c.2.ren f)

/-- An effect of the renamed source is the renamed effect of the source: on the facts that the source can name. -/
structure Eff.Follows (E' E : Eff) : Prop where
  keep : ∀ a : Atom, E'.keep (a.ren f) = (E.keep a).ren f
  gain : E'.gain = E.gain.map fun g => (g.1.ren f, g.2.ren f)

end

section
variable {f : Alpha}

theorem Atom.ren_inj {a b : Atom} (h : a.ren f = b.ren f) : a = b := by
  cases a <;> cases b <;> simp only [Atom.ren, reduceCtorEq, Atom.bound.injEq, Atom.right.injEq, Atom.place.injEq, Atom.fits.injEq,
    Atom.owing.injEq, Atom.oblig.injEq] at h ⊢ <;> first | exact h | exact NKey.ren_inj h | exact ⟨NKey.ren_inj h.1, h.2⟩

namespace Query
variable {φ ψ : Query} {A : Type}

@[simp] theorem ren_tt : Query.tt.ren f = .tt := rfl
@[simp] theorem ren_ff : Query.ff.ren f = .ff := rfl
@[simp] theorem ren_any : Query.any.ren f = .any := rfl
@[simp] theorem ren_fact {a : Atom} : (Query.fact a).ren f = .fact (a.ren f) := rfl
@[simp] theorem ren_not : (Query.not φ).ren f = .not (φ.ren f) := rfl
@[simp] theorem ren_and : (Query.and φ ψ).ren f = .and (φ.ren f) (ψ.ren f) := rfl
@[simp] theorem ren_or : (Query.or φ ψ).ren f = .or (φ.ren f) (ψ.ren f) := rfl
@[simp] theorem ren_imp : (Query.imp φ ψ).ren f = .imp (φ.ren f) (ψ.ren f) := rfl
@[simp] theorem ren_when {p : Prop} [Decidable p] : (Query.when p).ren f = .when p := by unfold Query.when; split <;> rfl
@[simp] theorem ren_ite {p : Prop} [Decidable p] : (if p then φ else ψ).ren f = if p then φ.ren f else ψ.ren f := by split <;> rfl
@[simp] theorem ren_all {g : A → Query} : ∀ {l : List A}, (Query.all l g).ren f = Query.all l fun a => (g a).ren f
  | [] => rfl
  | _ :: l => by simp only [Query.all, ren_and, ren_all (l := l)]
@[simp] theorem ren_ex {g : A → Query} : ∀ {l : List A}, (Query.ex l g).ren f = Query.ex l fun a => (g a).ren f
  | [] => rfl
  | _ :: l => by simp only [Query.ex, ren_or, ren_ex (l := l)]

theorem subst_congr {σ τ : Atom → Query} (h : ∀ a, σ a = τ a) (φ : Query) : φ.subst σ = φ.subst τ := by rw [funext h]

theorem subst_subst {σ τ : Atom → Query} : ∀ φ : Query, (φ.subst σ).subst τ = φ.subst fun a => (σ a).subst τ
  | .tt | .ff | .any | .fact _ => rfl
  | .not φ => congrArg Query.not (subst_subst φ)
  | .con φ ψ => by simp only [Query.subst, subst_subst φ]; exact congrArg _ (funext fun u => subst_subst (ψ u))
  | .dis φ ψ => by simp only [Query.subst, subst_subst φ]; exact congrArg _ (funext fun u => subst_subst (ψ u))

theorem all_map {B : Type} {l : List B} {h : B → A} {g : A → Query} : Query.all (l.map h) g = Query.all l fun b => g (h b) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, Query.all, ih]

theorem ex_map {B : Type} {l : List B} {h : B → A} {g : A → Query} : Query.ex (l.map h) g = Query.ex l fun b => g (h b) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, Query.ex, ih]

end Query

/-! ## The queries on the roles -/

variable {Γ : Decls} {P : Skel} {G : Rules}

@[simp] theorem madeAt_ren : madeAt (Γ.ren f) (P.ren f) = madeAt Γ P := by
  funext i
  unfold madeAt
  rw [Skel.sub_ren, Skel.declAt_ren]
  have hd : (((P.declAt i).map (·.ren f)).bind (·.unit)).elim 0 (fun u => (Decls.rootsOf u.shape).length) =
      ((P.declAt i).bind (·.unit)).elim 0 fun u => (Decls.rootsOf u.shape).length := by
    cases P.declAt i with
    | none => rfl
    | some d => obtain ⟨_, _, u, _, _⟩ := d; cases u <;> rfl
  cases P.sub i with
  | none => exact hd
  | some p =>
    cases p with
    | op h x p q => cases h <;> first | exact hd | rfl | exact List.length_map _
    | block ℓ x p => exact List.length_map _
    | loop p => exact List.length_map _
    | _ => exact hd

@[simp] theorem rightsOf_ren : rightsOf (Γ.ren f) (P.ren f) (G.ren f) = rightsOf Γ P G := by
  funext s; cases s <;> simp only [rightsOf, madeAt_ren] <;> rfl
@[simp] theorem spotsOf_ren : spotsOf (Γ.ren f) (P.ren f) = spotsOf Γ P := by funext s; simp only [spotsOf, Decls.shape_ren]
@[simp] theorem sites_ren : sites (P.ren f) = sites P := by simp only [sites, Skel.size_ren]
@[simp] theorem auths_ren : auths (Γ.ren f) (P.ren f) (G.ren f) = auths Γ P G := by simp only [auths, sites_ren, rightsOf_ren]
@[simp] theorem store_ren : store (Γ.ren f) (P.ren f) = store Γ P := by simp only [store, sites_ren, spotsOf_ren]
@[simp] theorem unitSites_ren : unitSites (P.ren f) = unitSites P := by
  simp only [unitSites, Skel.size_ren, Skel.declAt_ren]
  refine List.filter_congr fun i _ => ?_
  cases P.declAt i with
  | none => rfl
  | some d => obtain ⟨_, _, u, _, _⟩ := d; cases u <;> rfl
@[simp] theorem pinners_ren : pinners (P.ren f) = pinners P := by
  simp only [pinners, Skel.size_ren, Skel.sub_ren]
  refine List.filter_congr fun i _ => ?_
  cases P.sub i with
  | none => rfl
  | some p => cases p <;> try rfl
              rename_i h _ _ _; cases h <;> rfl
@[simp] theorem kindOf_ren : kindOf (Γ.ren f) (P.ren f) = kindOf Γ P := by funext p; simp only [kindOf, Decls.shape_ren]
@[simp] theorem typesOf_ren : typesOf (Γ.ren f) (P.ren f) (G.ren f) = typesOf Γ P G := by
  funext p; simp only [typesOf, Decls.leaves_ren, kindOf_ren]; rfl
@[simp] theorem shapes_ren : shapes (Γ.ren f) (P.ren f) (G.ren f) = shapes Γ P G := by
  unfold shapes
  simp only [store_ren, typesOf_ren, kindOf_ren, Skel.size_ren, Skel.sub_ren]
  refine congrArg (fun g : Nat → List (List Nat) => ((store Γ P).map (typesOf Γ P G) ++ (store Γ P).map (fun l => [G.ty (kindOf Γ P l)]) ++
    (List.range P.size).flatMap g).foldl (fun l t => if t ∈ l then l else l ++ [t]) []) (funext fun i => ?_)
  cases P.sub i with
  | none => rfl
  | some p => cases p <;> rfl
@[simp] theorem width_ren : width (Γ.ren f) (P.ren f) = width Γ P := by simp only [width, Skel.size_ren, madeAt_ren]
@[simp] theorem singles_ren : singles (Γ.ren f) (P.ren f) (G.ren f) = singles Γ P G := by simp only [singles, shapes_ren]

@[simp] theorem anc_ren : ∀ {n : Nat} {c p : Ref}, (anc (Γ.ren f) (P.ren f) (G.ren f) n c p) = (anc Γ P G n c p).ren f
  | 0, _, _ => rfl
  | n + 1, c, p => by simp only [anc, auths_ren, Query.ren_ex, Query.ren_and, Query.ren_fact, Query.ren_ite, Query.ren_tt, anc_ren (n := n)]; rfl
@[simp] theorem desc_ren {c p : Ref} : desc (Γ.ren f) (P.ren f) (G.ren f) c p = (desc Γ P G c p).ren f := by simp only [desc, auths_ren, anc_ren]
@[simp] theorem chain_ren {a j : Ref} : chain (Γ.ren f) (P.ren f) (G.ren f) a j = (chain Γ P G a j).ren f := by
  simp only [chain, desc_ren, Query.ren_ite, Query.ren_tt]
@[simp] theorem derived_ren {a : Ref} : derived (Γ.ren f) (P.ren f) (G.ren f) a = (derived Γ P G a).ren f := by
  simp only [derived, auths_ren, Query.ren_ex]; rfl
@[simp] theorem allows_ren {m : Mode} {a l : Ref} : allows (Γ.ren f) (P.ren f) (G.ren f) m a l = (allows Γ P G m a l).ren f := by
  cases m <;> simp only [allows, auths_ren, desc_ren, Query.ren_and, Query.ren_all, Query.ren_not, Query.ren_fact, Query.ren_tt] <;> rfl

theorem exer_ren {R' R : Ref → Ref → Query} (hR : ∀ a b, R' a b = (R a b).ren f) {m : Mode} : ∀ {n : Nat} {a : Ref},
    exer (Γ.ren f) (P.ren f) (G.ren f) R' m n a = (exer Γ P G R m n a).ren f
  | 0, _ => rfl
  | n + 1, a => by
    cases m <;> simp only [exer, store_ren, auths_ren, Decls.leaves_ren, hR, allows_ren, exer_ren hR (n := n), Query.ren_and, Query.ren_or,
      Query.ren_ex, Query.ren_all, Query.ren_fact, Query.ren_tt] <;> rfl
theorem exercise_ren {R' R : Ref → Ref → Query} (hR : ∀ a b, R' a b = (R a b).ren f) {m : Mode} {a : Ref} :
    exercise (Γ.ren f) (P.ren f) (G.ren f) R' m a = (exercise Γ P G R m a).ren f := by simp only [exercise, auths_ren, exer_ren hR]
theorem grounds_ren {R' R : Ref → Ref → Query} (hR : ∀ a b, R' a b = (R a b).ren f) {m : Mode} {a p : Ref} :
    grounds (Γ.ren f) (P.ren f) (G.ren f) R' m a p = (grounds Γ P G R m a p).ren f := by
  simp only [grounds, exercise_ren hR, Decls.leaves_ren, allows_ren, Query.ren_and, Query.ren_all]

@[simp] theorem dies_ren {sel : Ref → Bool} : ∀ {n i : Nat}, dies (Γ.ren f) (P.ren f) sel n i = (dies Γ P sel n i).ren f
  | 0, _ => rfl
  | n + 1, i => by
    simp only [dies, store_ren, Query.ren_ex, Query.ren_and, Query.ren_fact, Query.ren_ite, Query.ren_tt]
    refine congrArg _ (funext fun h => congrArg (Query.and _) ?_)
    split
    · rfl
    · cases h.site with
      | zero => rfl
      | succ j => exact dies_ren
@[simp] theorem gone_ren {sel : Ref → Bool} {h : Ref} : gone (Γ.ren f) (P.ren f) sel h = (gone Γ P sel h).ren f := by
  unfold gone
  rw [Query.ren_ite]
  split
  · rfl
  · cases h.site with
    | zero => rfl
    | succ j => simp only [Skel.size_ren, dies_ren]
@[simp] theorem home_ren {p : Ref} : home (Γ.ren f) (P.ren f) (G.ren f) p = (home Γ P G p).ren f := gone_ren
@[simp] theorem homeR_ren {a : Ref} : homeR (Γ.ren f) (P.ren f) (G.ren f) a = (homeR Γ P G a).ren f := by
  simp only [homeR, store_ren, home_ren, Query.ren_or, Query.ren_ex, Query.ren_and, Query.ren_fact]; rfl
@[simp] theorem anchorOK_ren {x q : Ref} : anchorOK (Γ.ren f) (P.ren f) (G.ren f) x q = (anchorOK Γ P G x q).ren f := by
  simp only [anchorOK, auths_ren, chain_ren, derived_ren, homeR_ren, home_ren, Query.ren_and, Query.ren_all, Query.ren_imp, Query.ren_not, Query.ren_fact]; rfl
@[simp] theorem valids_ren {l : Ref} : valids (Γ.ren f) (P.ren f) (G.ren f) l = (valids Γ P G l).ren f := by
  simp only [valids, Decls.above_ren, auths_ren, Query.ren_all, Query.ren_imp, Query.ren_fact]; rfl
@[simp] theorem partsOf_ren : partsOf (Γ.ren f) (P.ren f) = partsOf Γ P := by funext p q; simp only [partsOf, Decls.part_ren]
@[simp] theorem lost_ren {cover : Bool} {sel : Ref → Bool} {a : Ref} : lost (Γ.ren f) (P.ren f) cover sel a = (lost Γ P cover sel a).ren f := by
  simp only [lost, store_ren, gone_ren, Query.ren_or, Query.ren_ex, Query.ren_and, Query.ren_fact, Query.ren_ite, Query.ren_ff]; rfl
@[simp] theorem dead_ren {cover : Bool} {sel : Ref → Bool} {q : Ref} : dead (Γ.ren f) (P.ren f) cover sel q = (dead Γ P cover sel q).ren f := by
  simp only [dead, gone_ren, Query.ren_ite, Query.ren_ff]
theorem hit_ren {cover : Bool} {sel : Ref → Bool} {a : Atom} : hit (Γ.ren f) (P.ren f) cover sel (a.ren f) = (hit Γ P cover sel a).ren f := by
  cases a <;> simp only [Atom.ren, hit, lost_ren, dead_ren, gone_ren, Query.ren_ite, Query.ren_ff]

/-! ## The effects -/

theorem NKey.ren_eq {k k' : NKey} : (k.ren f = k'.ren f) = (k = k') := propext ⟨NKey.ren_inj, fun h => by rw [h]⟩

theorem Atom.key_ren {a : Atom} : (a.ren f).key = a.key.map (·.ren f) := by cases a <;> rfl
@[simp] theorem Atom.auts_ren {a : Atom} : (a.ren f).auts = a.auts := by cases a <;> rfl

namespace Eff
variable {E₁ E₂ E₁' E₂' : Eff}

theorem Follows.nil : Follows f {} {} := ⟨fun _ => rfl, rfl⟩

theorem Follows.also (h₁ : Follows f E₁' E₁) (h₂ : Follows f E₂' E₂) : Follows f (E₁'.also E₂') (E₁.also E₂) :=
  ⟨fun a => by simp only [Eff.also, h₁.keep, h₂.keep, Query.ren_and], by simp only [Eff.also, h₁.gain, h₂.gain, List.map_append]⟩

/-- The truth of a fact after the renamed effect. -/
theorem Follows.post (h : Follows f E₁' E₁) (a : Atom) : E₁'.post (a.ren f) = (E₁.post a).ren f := by
  unfold Eff.post
  rw [h.keep, h.gain, List.filter_map, Query.ex_map]
  simp only [Query.ren_or, Query.ren_and, Query.ren_ex, Query.ren_fact]
  refine congrArg (fun l => Query.or _ (Query.ex l _)) (List.filter_congr fun g _ => ?_)
  simp only [Function.comp, decide_eq_decide]
  exact ⟨Atom.ren_inj, fun h => by rw [h]⟩

theorem Follows.subst (h : Follows f E₁' E₁) (φ : Query) : (φ.ren f).subst E₁'.post = (φ.subst E₁.post).ren f := by
  unfold Query.ren
  rw [Query.subst_subst, Query.subst_subst]
  exact Query.subst_congr (fun a => h.post a) φ

theorem Follows.next (h₁ : Follows f E₁' E₁) (h₂ : Follows f E₂' E₂) : Follows f (E₁'.next E₂') (E₁.next E₂) where
  keep a := by simp only [Eff.next, h₁.keep, h₂.keep, h₁.subst, Query.ren_and]
  gain := by
    simp only [Eff.next, h₁.gain, h₂.gain, List.map_append, List.map_map]
    refine congr (congrArg _ (List.map_congr_left fun g _ => ?_)) (List.map_congr_left fun g _ => ?_)
    · simp only [Function.comp, h₁.subst]
    · simp only [Function.comp, h₂.keep, h₁.subst, Query.ren_and]

end Eff

theorem compOf_ren {o : Opd} : compOf (o.ren f) = (compOf o).map fun c => (c.1.ren f, c.2) := by
  cases o with
  | lit v => cases v <;> rfl
  | var x => rfl
  | nth x i => rfl
@[simp] theorem onRight_ren {o : Opd} {a : Ref} : onRight (o.ren f) a = (onRight o a).ren f := by
  simp only [onRight, compOf_ren]; cases compOf o <;> rfl
@[simp] theorem onPlace_ren {o : Opd} {a : Ref} : onPlace (o.ren f) a = (onPlace o a).ren f := by
  simp only [onPlace, compOf_ren]; cases compOf o <;> rfl
@[simp] theorem onOblig_ren {o : Opd} {j : Nat} : onOblig (o.ren f) j = (onOblig o j).ren f := by cases o <;> rfl
@[simp] theorem validAll_ren : validAll (G.ren f) = validAll G := by
  funext ts
  induction ts with
  | nil => funext vs; cases vs <;> rfl
  | cons t ts ih => funext vs; cases vs <;> simp only [validAll, ih]; rfl
@[simp] theorem fitsAt_ren {o : Opd} {ts : List Nat} : fitsAt (G.ren f) (o.ren f) ts = (fitsAt G o ts).ren f := by
  cases o with
  | lit v => cases v <;> simp only [Opd.ren, fitsAt, validAll_ren, Query.ren_when, Query.ren_ff]
  | _ => rfl
@[simp] theorem boundAt_ren {o : Opd} : boundAt (Γ.ren f) (P.ren f) (G.ren f) (o.ren f) = (boundAt Γ P G o).ren f := by
  cases o <;> simp only [Opd.ren, boundAt, auths_ren, Query.ren_ex, Query.ren_fact, Query.ren_tt] <;> rfl
@[simp] theorem covers_ren {o : Opd} {l : Ref} : covers (Γ.ren f) (P.ren f) (o.ren f) l = (covers Γ P o l).ren f := by
  simp only [covers, Decls.above_ren, onPlace_ren, Query.ren_ex]
@[simp] theorem unsure_ren {t : Nat} : unsure (G.ren f) t = (unsure G t).ren f := by simp only [unsure, Query.ren_ite]; rfl
@[simp] theorem owingAt_ren {o : Opd} {t : Nat} : owingAt (G.ren f) (o.ren f) t = (owingAt G o t).ren f := by
  cases o with
  | lit v =>
    cases v with
    | data vs => rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> simp only [Opd.ren, owingAt, Query.ren_when, Query.ren_ff] <;> rfl
    | _ => rfl
  | _ => rfl

/-- The renamed gains. -/
def gains (f : Alpha) (l : List (Atom × Query)) : List (Atom × Query) := l.map fun g => (g.1.ren f, g.2.ren f)

theorem fromOpd_ren {k : NKey} {o : Opd} : fromOpd (Γ.ren f) (P.ren f) (G.ren f) (k.ren f) (o.ren f) = gains f (fromOpd Γ P G k o) := by
  cases o <;> simp only [fromOpd, Opd.ren, gains, auths_ren, store_ren, shapes_ren, singles_ren, width_ren, pinners_ren, List.map_append, List.map_cons, List.map_map,
    List.map_flatMap, List.map_nil, Function.comp_def, Atom.ren, Query.ren_fact, ← boundAt_ren, ← onRight_ren, ← onPlace_ren, ← fitsAt_ren, ← owingAt_ren] <;> rfl

theorem fromKey_ren {k k' : NKey} : fromKey (Γ.ren f) (P.ren f) (G.ren f) (k.ren f) (k'.ren f) = gains f (fromKey Γ P G k k') := by
  simp only [fromKey, gains, auths_ren, store_ren, shapes_ren, singles_ren, width_ren, pinners_ren, List.map_append, List.map_cons, List.map_map,
    List.map_flatMap, Function.comp_def, Atom.ren, Query.ren_fact]

theorem Atom.key_any {a : Atom} {q' q : NKey → Bool} (h : ∀ k, q' (NKey.ren f k) = q k) : (a.ren f).key.any q' = a.key.any q := by
  rw [Atom.key_ren]; cases a.key with
  | none => rfl
  | some k => exact h k

theorem forget_ren {q' q : NKey → Bool} (h : ∀ k, q' (NKey.ren f k) = q k) : Eff.Follows f (forget q') (forget q) :=
  ⟨fun a => by simp only [forget, Atom.key_any h, Query.ren_when], rfl⟩

theorem lasts_ren {A B : Type} {g : A → B} : ∀ {l : List (NKey × A)}, lasts (l.map fun p => (p.1.ren f, g p.2)) = (lasts l).map fun p => (p.1.ren f, g p.2)
  | [] => rfl
  | p :: l => by
    simp only [List.map_cons, lasts, List.any_map, Function.comp_def, NKey.ren_eq]
    split
    · exact lasts_ren
    · rw [List.map_cons, lasts_ren]

def Origin.ren (f : Alpha) : Origin → Origin
  | .none => .none
  | .opd o => .opd (o.ren f)
  | .key k => .key (k.ren f)

theorem rebinds_ren {l' l : List (NKey × Origin)} (h : l' = l.map fun p => (p.1.ren f, p.2.ren f)) :
    Eff.Follows f (rebinds (Γ.ren f) (P.ren f) (G.ren f) l') (rebinds Γ P G l) := by
  subst h
  constructor
  · intro a
    simp only [rebinds]
    rw [Atom.key_any (q := fun k => decide (k ∈ l.map (·.1))), Query.ren_when]
    intro k
    simp only [List.map_map, List.mem_map, Function.comp_def, NKey.ren_eq]
  · simp only [rebinds]
    rw [lasts_ren (f := f) (g := Origin.ren f), List.flatMap_map]
    show _ = List.map _ (List.flatMap _ _)
    rw [List.map_flatMap]
    refine congrArg (fun g => List.flatMap g _) (funext fun p => ?_)
    obtain ⟨k, o⟩ := p
    cases o with
    | none => rfl
    | opd o => exact fromOpd_ren
    | key k => exact fromKey_ren

theorem giving_ren {x : Option Nat} {g' g : NKey → List (Atom × Query)} {E' E : Eff} (hg : ∀ k, g' (NKey.ren f k) = gains f (g k)) (h : E'.Follows f E) :
    Eff.Follows f (giving (x.map f.name) g' E') (giving x g E) := by
  cases x with
  | none => exact h
  | some x =>
    refine (forget_ren fun k => ?_).also ⟨h.keep, ?_⟩
    · simp only [decide_eq_decide]
      rw [show nVar (f.name x) = NKey.ren f (nVar x) from rfl, NKey.ren_eq]
    · show g' (NKey.ren f (nVar x)) ++ _ = _
      rw [hg, h.gain]; exact List.map_append.symm

theorem ofTypes_ren {ts : List Nat} {k : NKey} : ofTypes (Γ.ren f) (P.ren f) (G.ren f) ts (k.ren f) = gains f (ofTypes Γ P G ts k) := by
  simp only [ofTypes, gains, singles_ren, List.map_cons, List.map_map, Function.comp_def, Atom.ren, Query.ren_tt, unsure_ren]

theorem ofLit_ren {v : LVal} {k : NKey} : ofLit (Γ.ren f) (P.ren f) (G.ren f) v (k.ren f) = gains f (ofLit Γ P G v k) := by
  simp only [ofLit, gains, singles_ren, shapes_ren, List.map_cons, List.map_append, List.map_map, Function.comp_def, Atom.ren, Query.ren_tt, ← fitsAt_ren, ← owingAt_ren]
  rfl

theorem ofPlace_ren {d : Opd} {k : NKey} : ofPlace (Γ.ren f) (P.ren f) (G.ren f) (d.ren f) (k.ren f) = gains f (ofPlace Γ P G d k) := by
  simp only [ofPlace, gains, singles_ren, shapes_ren, store_ren, typesOf_ren, kindOf_ren, Decls.leaves_ren, List.map_cons, List.map_append, List.map_map, Function.comp_def,
    Atom.ren, Query.ren_tt, Query.ren_ex, Query.ren_and, Query.ren_when, onPlace_ren]
  refine congrArg (fun l => (_ :: _ : List (Atom × Query)) ++ l) (List.map_congr_left fun t _ => ?_)
  refine congrArg (Prod.mk _) (congrArg _ (funext fun p => congrArg _ ?_))
  split <;> first | rfl | (simp only [Query.ren_ite, unsure_ren]; rfl)

theorem dueOf_ren {e : Option Opd} {l : Ref} : dueOf (Γ.ren f) (P.ren f) (G.ren f) (e.map (·.ren f)) l = (dueOf Γ P G e l).ren f := by
  simp only [dueOf, kindOf_ren]
  rcases e with _ | (v | x | ⟨x, i⟩)
  · exact unsure_ren
  · cases v with
    | data vs => rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> first | exact unsure_ren | exact Query.ren_when.symm
    | _ => exact unsure_ren
  · simp only [Option.map_some, Opd.ren, unsure_ren]; rfl
  · exact unsure_ren

theorem written_ren {o : Opd} {e : Option Opd} {m : Option Bool} :
    Eff.Follows f (written (Γ.ren f) (P.ren f) (G.ren f) (o.ren f) (e.map (·.ren f)) m) (written Γ P G o e m) := by
  constructor
  · intro a
    cases a <;> simp only [written, Atom.ren, covers_ren, Query.ren_ite, Query.ren_tt, Query.ren_not]
  · simp only [written, store_ren, Decls.kids_ren, covers_ren, dueOf_ren, List.map_flatMap, List.map_cons, List.map_nil, Atom.ren, Query.ren_and, Query.ren_fact]

theorem ending_ren {A : Type} {l : List A} {c' c : A → Query} (hc : ∀ a, c' a = (c a).ren f) {cover : Bool} {sel : A → Ref → Bool} :
    Eff.Follows f (ending (Γ.ren f) (P.ren f) l c' cover sel) (ending Γ P l c cover sel) := by
  constructor
  · intro a; simp only [ending, hit_ren, hc, Query.ren_not, Query.ren_ex, Query.ren_and]
  · simp only [ending, store_ren, Decls.kids_ren, hc]
    split
    · rfl
    · simp only [List.map_map, Function.comp_def, Atom.ren, Query.ren_and, Query.ren_ex, Query.ren_when, Query.ren_fact]

theorem newRight_ren {n : Ref} {m : Mode} {org' org foot' foot : Ref → Query} (ho : ∀ a, org' a = (org a).ren f) (hf : ∀ a, foot' a = (foot a).ren f) :
    newRight (Γ.ren f) (P.ren f) (G.ren f) n m org' foot' = gains f (newRight Γ P G n m org foot) := by
  cases m <;> simp only [newRight, gains, auths_ren, store_ren, Decls.kids_ren, ho, hf, List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def, Atom.ren,
    Query.ren_tt] <;> rfl

theorem renewed_ren {s : Nat} {a : Atom} : renewed s (a.ren f) = renewed s a := by cases a <;> rfl
theorem repinned_ren {i : Nat} {a : Atom} : repinned i (a.ren f) = repinned i a := by cases a <;> rfl

theorem fresh_follows {s : Nat} : Eff.Follows f (Eff.mk (fun a => Query.when (renewed s a = false)) []) (Eff.mk (fun a => Query.when (renewed s a = false)) []) :=
  ⟨fun a => by simp only [renewed_ren, Query.ren_when], rfl⟩

@[simp] theorem goes_ren : goes (Γ.ren f) (P.ren f) = goes Γ P := by funext p q h h'; simp only [goes, Decls.part_ren, Decls.corr_ren]
@[simp] theorem pairs_ren : pairs (Γ.ren f) (P.ren f) = pairs Γ P := by simp only [pairs, store_ren]

theorem transferring_ren {o d : Opd} : Eff.Follows f (transferring (Γ.ren f) (P.ren f) (G.ren f) (o.ren f) (d.ren f)) (transferring Γ P G o d) := by
  constructor
  · intro a
    cases a <;> simp only [transferring, Atom.ren, Decls.above_ren, store_ren, onPlace_ren, covers_ren, Query.ren_not, Query.ren_ex, Query.ren_and, Query.ren_or, Query.ren_ite,
      Query.ren_fact, Query.ren_tt]
  · simp only [transferring, auths_ren, store_ren, unitSites_ren, pairs_ren, goes_ren, Decls.above_ren, Decls.kids_ren, onPlace_ren, onRight_ren, covers_ren, List.map_append,
      List.map_flatMap, List.map_map, List.map_cons, List.map_nil, Function.comp_def, Atom.ren, Query.ren_and, Query.ren_ex, Query.ren_ite, Query.ren_ff, Query.ren_fact]

variable {Θ : Contracts} {X : Type}

theorem headEff_ren {i : Nat} {h : Head Θ X} {x : Option Nat} :
    Eff.Follows f (headEff (Γ.ren f) (P.ren f) (G.ren f) i (h.ren f) (x.map f.name)) (headEff Γ P G i h x) := by
  have rel : ∀ {d : Opd}, Eff.Follows f (headEff (Θ := Θ) (X := X) (Γ.ren f) (P.ren f) (G.ren f) i (.release (d.ren f)) none) (headEff (Θ := Θ) (X := X) Γ P G i (.release d) none) :=
    ⟨fun a => by cases a <;> simp only [headEff, Atom.ren, onRight_ren, Query.ren_not, Query.ren_and, Query.ren_fact, Query.ren_tt], rfl⟩
  have en : ∀ {d : Opd}, Eff.Follows f (ending (Γ.ren f) (P.ren f) (store (Γ.ren f) (P.ren f)) (onPlace (d.ren f)) false (partsOf (Γ.ren f) (P.ren f)))
      (ending Γ P (store Γ P) (onPlace d) false (partsOf Γ P)) := by
    intro d; rw [store_ren, partsOf_ren]; exact ending_ren fun a => onPlace_ren
  cases h with
  | value τ v => exact giving_ren (fun k => ofLit_ren) .nil
  | pure g os => exact giving_ren (fun k => ofTypes_ren) .nil
  | readV d | observe d o => exact giving_ren (fun k => ofPlace_ren) .nil
  | write d e | store d o e => exact written_ren (e := some e)
  | rmw d o g os => exact giving_ren (fun k => ofTypes_ren) (written_ren (e := none))
  | cas d s c q e n => exact giving_ren (fun k => ofPlace_ren) (written_ren (e := some n))
  | endV d => exact en
  | release d => exact rel
  | fin e => cases e with
    | endV d => exact en
    | release d => exact rel
  | derive d m =>
    refine fresh_follows.also (giving_ren (fun k => ?_) ⟨fun _ => rfl, ?_⟩)
    · simp only [gains, store_ren, onPlace_ren, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, Atom.ren, Query.ren_tt]
    · exact newRight_ren (fun a => onRight_ren) fun a => covers_ren
  | split d rs =>
    refine fresh_follows.also (giving_ren (fun k => ?_) ⟨fun _ => rfl, ?_⟩)
    · simp only [gains, List.zipIdx_map, List.flatMap_map, store_ren, onPlace_ren, List.map_cons, List.map_flatMap, List.map_map, Function.comp_def, Prod.map, id, Atom.ren, Query.ren_tt]
      refine congrArg (_ :: ·) (congrArg (fun g => List.flatMap g _) (funext fun r => ?_))
      obtain ⟨os, j⟩ := r
      rcases os with _ | ⟨o, _ | ⟨o', os⟩⟩
      · rfl
      · show (_ :: List.map (fun p => (_, onPlace (o.ren f) p)) _ : List (Atom × Query)) = _
        simp only [onPlace_ren]
      · rfl
    · simp only [List.zipIdx_map, List.flatMap_map, List.map_flatMap, Prod.map, id]
      refine congrArg (fun g => List.flatMap g _) (funext fun r => ?_)
      refine (newRight_ren (fun a => onRight_ren) fun l => ?_)
      simp only [Query.ex_map, covers_ren, Query.ren_ex]
  | transfer o d => exact transferring_ren
  | depend d y =>
    refine ⟨fun _ => rfl, ?_⟩
    simp only [headEff, Head.ren, store_ren, auths_ren, onPlace_ren, onRight_ren, List.map_flatMap, List.map_map, Function.comp_def, Atom.ren, Query.ren_and]
  | install y d =>
    constructor
    · intro a
      cases a <;> simp only [headEff, Head.ren, Atom.ren, onRight_ren, onPlace_ren, Query.ren_not, Query.ren_ite, Query.ren_tt] <;> rfl
    · have hq : (G.ren f).quiet = G.quiet := rfl
      have ht : (G.ren f).ty = G.ty := rfl
      have hd : ∀ l, dueOf (Γ.ren f) (P.ren f) (G.ren f) none l = (dueOf Γ P G none l).ren f := fun l => dueOf_ren (e := none)
      simp only [headEff, Head.ren, store_ren, auths_ren, kindOf_ren, hq, ht, hd, onPlace_ren, onRight_ren, List.map_append, List.map_flatMap, List.map_map, List.map_cons,
        List.map_nil, Function.comp_def, Atom.ren, Query.ren_and, Query.ren_ite, Query.ren_ff, Query.ren_fact]
  | pin d =>
    refine Eff.Follows.also ⟨fun a => by simp only [repinned_ren, Query.ren_when], rfl⟩ (giving_ren (fun k => ?_) ⟨fun _ => rfl, ?_⟩)
    · simp only [gains, singles_ren, unsure_ren, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, Atom.ren, Query.ren_tt]
    · simp only [store_ren, onPlace_ren, List.map_map, Function.comp_def, Atom.ren]
  | unpin d t =>
    refine ⟨fun a => ?_, rfl⟩
    cases a <;> simp only [headEff, Head.ren, Atom.ren, onOblig_ren, Query.ren_not, Query.ren_tt]
  | join t | follow d s | mutex o | ext y os => exact .nil

theorem creating_ren {i : Nat} {u : UnitDecl} : Eff.Follows f (creating (Γ.ren f) (P.ren f) (G.ren f) i (u.ren f)) (creating Γ P G i u) := by
  unfold creating
  refine fresh_follows.also (Eff.Follows.also (rebinds_ren ?_) ⟨fun _ => rfl, ?_⟩)
  · simp only [UnitDecl.ren, List.map_map]; rfl
  · have hl : lasts (u.ren f).parts = (lasts u.parts).map fun p => (f.name p.1, p.2) := by
      show lasts (u.parts.map _) = _
      generalize u.parts = l
      induction l with
      | nil => rfl
      | cons p l ih =>
        have e : ∀ x y, (f.name x = f.name y) = (x = y) := fun x y => propext ⟨f.name_inj, fun h => by rw [h]⟩
        simp only [List.map_cons, lasts, List.any_map, Function.comp_def, e, ih]
        split <;> rfl
    have hs : (u.ren f).shape = u.shape := rfl
    have ho : (u.ren f).owner = u.owner.ren f := rfl
    simp only [hl, hs, ho, spotsOf_ren, store_ren, auths_ren, Decls.kids_ren, Decls.leaves_ren, onPlace_ren, onRight_ren, List.map_append, List.map_flatMap, List.flatMap_map,
      List.map_map, List.map_cons, List.map_nil, Function.comp_def, Atom.ren, Query.ren_tt, Query.ren_when]
    rfl

theorem binding_ren {n : Node} : Eff.Follows f (binding (Γ.ren f) (P.ren f) (G.ren f) (n.ren f)) (binding Γ P G n) := by
  obtain ⟨cur, kont⟩ := n
  cases cur with
  | leave w =>
    cases kont with
    | nil => exact .nil
    | cons A k =>
      cases A with
      | block i =>
        unfold binding
        simp only [Node.ren, SCur.ren, List.map_cons, SKont.ren, Skel.sub_ren]
        cases P.sub i with
        | none => exact .nil
        | some p =>
          cases p with
          | block ℓ x p =>
            cases x with
            | none =>
              simp only [Option.map_some, Skel.ren, Option.map_none]
              split
              · exact rebinds_ren rfl
              · exact .nil
            | some x =>
              simp only [Option.map_some, Skel.ren]
              split
              · exact rebinds_ren rfl
              · exact .nil
          | _ => exact .nil
      | _ => exact .nil
  | run i =>
    unfold binding
    simp only [Node.ren, SCur.ren, Skel.sub_ren]
    cases P.sub i with
    | none => exact .nil
    | some p =>
      cases p with
      | exit w o => cases o <;> exact rebinds_ren rfl
      | intro x o => exact rebinds_ren rfl
      | register a p => exact rebinds_ren (by simp only [ActDecl.ren, List.map_map]; rfl)
      | _ => exact .nil
  | close w A t =>
    cases t with
    | nil =>
      unfold binding
      simp only [Node.ren, SCur.ren, List.map_nil, Frm.ren, Skel.declAt_ren]
      split
      · exact .nil
      · refine forget_ren fun k => ?_
        obtain ⟨a, b, c⟩ := k
        have hb : ∀ {x}, f.name x ∈ (A.ren f).binds ↔ x ∈ A.binds := fun {x} => by
          show f.name x ∈ sortNames (A.binds.map f.name) ↔ _
          rw [mem_sortNames, List.mem_map]
          exact ⟨fun ⟨y, hy, e⟩ => f.name_inj e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
        have hd : ∀ {x}, f.name x ∈ (((P.ren f).declAt (A.ren f).pos).elim [] (·.names)) ↔ x ∈ ((P.declAt A.pos).elim [] (·.names)) := fun {x} => by
          rw [show (A.ren f).pos = A.pos from rfl, Skel.declAt_ren]
          cases P.declAt A.pos with
          | none => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
          | some d => exact List.mem_map.trans ⟨fun ⟨y, hy, e⟩ => f.name_inj e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
        simp only [Skel.declAt_ren] at hd
        by_cases h₀ : a = 0
        · subst h₀
          simp only [decide_eq_decide]
          exact or_congr (and_congr (by simp [NKey.ren]) (or_congr hb hd)) (by simp [NKey.ren])
        · by_cases h₁ : a = 1
          · subst h₁; simp [NKey.ren]
          · simp [NKey.ren, h₀, h₁]
    | cons τ t =>
      cases τ with
      | fin e => exact .nil
      | act r =>
        unfold binding
        simp only [Node.ren, SCur.ren, List.map_cons, STodo.ren, Skel.sub_ren]
        cases P.sub r with
        | none => exact .nil
        | some p =>
          cases p with
          | register a p => exact rebinds_ren (by simp only [ActDecl.ren, List.map_map, List.map_append]; rfl)
          | _ => exact .nil
  | done =>
    cases kont with
    | nil => exact .nil
    | cons A k =>
      cases A with
      | closing w A t v => exact rebinds_ren rfl
      | _ => exact .nil
  | _ => exact .nil

theorem named_ren {xs : List Nat} {r : Ref} : named (xs.map f.name) r = (named xs r).ren f := by
  simp only [named, Query.ex_map, Query.ren_ex, Query.ren_fact]; rfl

theorem becomes_ren {j : Nat} {xs : List Nat} {r c : Ref} : becomes j (xs.map f.name) r c = (becomes j xs r c).ren f := by
  unfold becomes
  rw [List.getElem?_map, ← List.map_take, named_ren, named_ren]
  split
  · cases xs[c.ix]? <;> rfl
  · split <;> rfl

theorem bindable_ren : bindable (P.ren f) (G.ren f) = (bindable P G).map (·.ren f) := by
  unfold bindable
  rw [List.map_append, Skel.size_ren, List.map_flatMap]
  refine congr (congrArg _ ?_) (congrArg (fun g => List.flatMap g _) (funext fun i => ?_))
  · show (G.entry.map _).filterMap _ = _
    rw [List.filterMap_map, List.map_filterMap]
    exact congrArg (fun g => List.filterMap g _) (funext fun a => Atom.key_ren)
  · rw [Skel.sub_ren]
    cases P.sub i with
    | none => rfl
    | some p =>
      cases p with
      | op h x p q => cases x <;> rfl
      | block ℓ x p => cases x <;> rfl
      | register a p => simp only [Option.map_some, Skel.ren, ActDecl.ren, List.flatMap_map, List.map_cons, List.map_flatMap]; rfl
      | scope d p =>
        obtain ⟨_, _, u, _, _⟩ := d
        cases u with
        | none => rfl
        | some u => simp only [Option.map_some, Skel.ren, ScopeDecl.ren, Option.elim, UnitDecl.ren, List.map_cons, List.map_map]; rfl
      | _ => rfl

theorem merging_ren {j : Nat} {xs : List Nat} : Eff.Follows f (merging (Γ.ren f) (P.ren f) (G.ren f) j (xs.map f.name)) (merging Γ P G j xs) := by
  constructor
  · intro a
    simp only [merging, Atom.auts_ren, named_ren, Query.ren_all, Query.ren_ite, Query.ren_not, Query.ren_ff]
  · have hp : NKey.ren f nPay = nPay := rfl
    simp only [merging, auths_ren, rightsOf_ren, store_ren, width_ren, bindable_ren, becomes_ren, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, List.flatMap_map,
      List.map_map, Function.comp_def, List.flatMap_cons, Atom.ren, hp, Query.ren_ex, Query.ren_and, Query.ren_fact]
    refine congrArg _ (congrArg (fun g => List.flatMap g _) (funext fun c => congrArg (fun g => List.flatMap g _) (funext fun c' => ?_)))
    split
    · simp only [List.map_cons, List.map_nil, Atom.ren, Query.ren_ex, Query.ren_and, Query.ren_fact]
    · rfl

theorem arriving_ren {n : Node} : Eff.Follows f (arriving (Γ.ren f) (P.ren f) (G.ren f) (n.ren f)) (arriving Γ P G n) := by
  unfold arriving
  rw [Decls.join_ren]
  cases Decls.join P n with
  | none => exact binding_ren
  | some j =>
    simp only [show (Γ.ren f).common j = (Γ.common j).map f.name from rfl, List.map_eq_nil_iff]
    split
    · exact binding_ren
    · exact binding_ren.next merging_ren

theorem edgeEff_ren {hd' hd : Nat → Option (Head Θ X)} (hh : ∀ i, hd' i = (hd i).map (·.ren f)) {n : Node} {e : Issue} :
    Eff.Follows f (edgeEff (Γ.ren f) (P.ren f) (G.ren f) hd' (n.ren f) e) (edgeEff Γ P G hd n e) := by
  have ha := arriving_ren (f := f) (Γ := Γ) (P := P) (G := G) (n := n)
  obtain ⟨cur, kont⟩ := n
  cases cur with
  | run i =>
    unfold edgeEff
    simp only [Node.ren, SCur.ren, Skel.sub_ren, hh]
    simp only [Node.ren, SCur.ren] at ha
    cases P.sub i with
    | none => exact ha
    | some p =>
      cases p with
      | op s x p q =>
        cases hd i with
        | none => exact ha
        | some h =>
          simp only [Option.map_some, Skel.ren]
          split
          · cases h <;> first | exact .nil | exact giving_ren (fun k => ofPlace_ren) .nil
          · exact headEff_ren
      | _ => cases hd i <;> exact ha
  | opening i =>
    unfold edgeEff
    simp only [Node.ren, SCur.ren, Skel.declAt_ren]
    cases P.declAt i with
    | none => exact .nil
    | some d => obtain ⟨_, _, u, _, _⟩ := d; cases u with
      | none => exact .nil
      | some u => exact creating_ren
  | close w A t =>
    cases t with
    | nil =>
      have hb := binding_ren (f := f) (Γ := Γ) (P := P) (G := G) (n := ⟨.close w A [], kont⟩)
      unfold edgeEff
      simp only [Node.ren, SCur.ren, List.map_nil] at hb ⊢
      rw [show (A.ren f).made = A.made from rfl]
      split
      · exact ending_ren (c := fun _ => Query.tt) fun _ => rfl
      · exact hb
    | cons τ t => cases τ with
      | fin e => exact headEff_ren (h := .fin e) (x := none)
      | act r => exact ha
  | _ => exact ha

/-! ## The obligations -/

/-- The renamed obligations. -/
def dues (f : Alpha) (l : List Obl) : List Obl := l.map (Obl.ren f)

theorem dues_append {l l' : List Obl} : dues f (l ++ l') = dues f l ++ dues f l' := List.map_append
theorem dues_cons {c : Clause} {φ : Query} {l : List Obl} : dues f ((c, φ) :: l) = (c, φ.ren f) :: dues f l := rfl
theorem dues_nil : dues f [] = [] := rfl

theorem routed_ren {i : Nat} (a b : Ref) : routed (G.ren f) i a b = (routed G i a b).ren f := by
  simp only [routed, Rules.ren, Query.ex_map, onRight_ren, Query.ren_ex]
theorem recorded_ren (a b : Ref) : recorded a b = (recorded a b).ren f := rfl

theorem ty_ren : (G.ren f).ty = G.ty := rfl
theorem atomic_ren : (G.ren f).atomic = G.atomic := rfl
theorem fixed_ren : (G.ren f).fixed = G.fixed := rfl
theorem shared_ren : (G.ren f).shared = G.shared := rfl
theorem sized_ren : (G.ren f).sized = G.sized := rfl

theorem dues_flatMap {A : Type} {g : A → List Obl} {l : List A} : dues f (l.flatMap g) = l.flatMap fun a => dues f (g a) := List.map_flatMap

/-- The renaming goes to the facts, through the queries and the lists of obligations. -/
local macro "push" : tactic => `(tactic| simp only [forRight, forPlace, leafAll, dues_append, dues_cons, dues_nil, dues_flatMap, auths_ren, store_ren, Decls.leaves_ren,
  Decls.kids_ren, Decls.above_ren, Decls.parts_ren, Decls.corr_ren, partsOf_ren, kindOf_ren, typesOf_ren, pinners_ren, unitSites_ren, rightsOf_ren, spotsOf_ren, ty_ren,
  atomic_ren, fixed_ren, shared_ren, sized_ren, onRight_ren, onPlace_ren, onOblig_ren, fitsAt_ren, boundAt_ren, covers_ren, allows_ren, valids_ren, desc_ren, chain_ren,
  derived_ren, gone_ren, dead_ren, lost_ren, home_ren, homeR_ren, anchorOK_ren, Query.all_map, Query.ex_map, Query.ren_all, Query.ren_ex, Query.ren_imp, Query.ren_and,
  Query.ren_or, Query.ren_not, Query.ren_fact, Query.ren_ite, Query.ren_tt, Query.ren_ff, Query.ren_when, Atom.ren])

theorem resolved_ren {o : Opd} : resolved (Γ.ren f) (P.ren f) (G.ren f) (o.ren f) = dues f (resolved Γ P G o) := by
  have h₁ : onRight (o.ren f) = fun a => (onRight o a).ren f := funext fun _ => onRight_ren
  have h₂ : onPlace (o.ren f) = fun a => (onPlace o a).ren f := funext fun _ => onPlace_ren
  simp only [resolved, h₁, h₂]; push

section
variable {R' R : Ref → Ref → Query} (hR : ∀ a b, R' a b = (R a b).ren f)
include hR

theorem reaching_ren {o : Opd} : reaching (Γ.ren f) (P.ren f) (G.ren f) R' (o.ren f) = dues f (reaching Γ P G R o) := by
  simp only [reaching, resolved_ren, exercise_ren hR]; push

theorem modifying_ren {o : Opd} : modifying (Γ.ren f) (P.ren f) (G.ren f) R' (o.ren f) = dues f (modifying Γ P G R o) := by
  simp only [modifying, resolved_ren, exercise_ren hR]; push

theorem ordinary_ren {o : Opd} : ordinary (Γ.ren f) (P.ren f) (G.ren f) R' (o.ren f) = (ordinary Γ P G R o).ren f := by
  simp only [ordinary, Obl.ren, exercise_ren hR]; push

end

theorem filled_ren {o : Opd} : filled (Γ.ren f) (P.ren f) (o.ren f) = (filled Γ P o).ren f := by simp only [filled, Obl.ren]; push

theorem atomicLeaf_ren {o : Opd} : atomicLeaf (Γ.ren f) (P.ren f) (G.ren f) (o.ren f) = (atomicLeaf Γ P G o).ren f := by
  simp only [atomicLeaf, Obl.ren]; push
  refine congrArg (Prod.mk _) (congrArg _ (funext fun p => congrArg _ ?_))
  split
  · exact Query.ren_when.symm
  · rfl

theorem overwriting_ren {i : Nat} {o : Opd} : overwriting (Γ.ren f) (P.ren f) (G.ren f) i (o.ren f) = (overwriting Γ P G i o).ren f := by
  simp only [overwriting, Obl.ren, show (G.ren f).settles = G.settles from rfl]; push

theorem unheld_ren {o : Opd} : unheld (Γ.ren f) (P.ren f) (G.ren f) (o.ren f) = (unheld Γ P G o).ren f := by simp only [unheld, Obl.ren]; push

theorem typed_ren {o e : Opd} : typed (Γ.ren f) (P.ren f) (G.ren f) (o.ren f) (e.ren f) = (typed Γ P G o e).ren f := by simp only [typed, Obl.ren]; push

theorem alone_ren {o : Opd} : alone (Γ.ren f) (P.ren f) (G.ren f) (o.ren f) = (alone Γ P G o).ren f := by simp only [alone, Obl.ren]; push

theorem scalars_ren {os : List Opd} {ts : List Nat} : scalars (G.ren f) (os.map (·.ren f)) ts = (scalars G os ts).ren f := by
  have h : (os.map (·.ren f)).zip ts = (os.zip ts).map fun t => (t.1.ren f, t.2) := by
    induction os generalizing ts with
    | nil => rfl
    | cons o os ih => cases ts with
      | nil => rfl
      | cons t ts => simp only [List.map_cons, List.zip_cons_cons, ih]
  simp only [scalars, Obl.ren, h, List.length_map]; push

theorem endable_ren {cover : Bool} {sel : Ref → Bool} {g : Ref} :
    endable (Γ.ren f) (P.ren f) (G.ren f) cover sel g = dues f (endable Γ P G cover sel g) := by simp only [endable]; push

theorem discharged_ren {sel : Ref → Bool} : discharged (Γ.ren f) (P.ren f) sel = (discharged Γ P sel).ren f := by simp only [discharged, Obl.ren]; push

theorem endObls_ren {R' R : Ref → Ref → Query} (hR : ∀ a b, R' a b = (R a b).ren f) {own : Bool} {e : EndOp} :
    endObls (Γ.ren f) (P.ren f) (G.ren f) R' own (e.ren f) = dues f (endObls Γ P G R own e) := by
  have hf : ∀ (q : Clause → Bool) (l : List Obl), (dues f l).filter (fun c => q c.1) = dues f (l.filter fun c => q c.1) := fun q l => by
    unfold dues; rw [List.filter_map]; rfl
  have hm : ∀ {φ' φ : Query} (l : List Obl), φ' = φ.ren f → (dues f l).map (fun c => (c.1, Query.imp φ' c.2)) = dues f (l.map fun c => (c.1, Query.imp φ c.2)) := fun l h => by
    subst h; unfold dues; rw [List.map_map, List.map_map]; rfl
  cases e with
  | endV o =>
    simp only [EndOp.ren, endObls, dues_append, modifying_ren hR, partsOf_ren, store_ren, auths_ren, discharged_ren, endable_ren]
    refine congr (congrArg _ (congr (congrArg _ (congr (congrArg _ (congrArg _ ?_)) ?_)) ?_)) ?_
    · rw [← hf fun c => decide (c ≠ .descendant), dues_flatMap]
      exact congrArg (fun g => List.filter _ (List.flatMap g _)) (funext fun p => hm _ onPlace_ren)
    · simp only [dues_flatMap]
      refine congrArg (fun g => List.flatMap g _) (funext fun p => congrArg (fun g => List.flatMap g _) (funext fun g => ?_))
      rw [hf fun c => decide (c = .descendant)]
      exact hm _ (by rw [onPlace_ren, onRight_ren]; rfl)
    · simp only [Obl.ren]; push
    · cases own
      · rfl
      · simp only [ite_true]; push
  | release o =>
    simp only [EndOp.ren, endObls, grounds_ren hR, hR, show onRight (o.ren f) = fun a => (onRight o a).ren f from funext fun _ => onRight_ren]; push

theorem ren_after {E' E : Eff} (h : E'.Follows f E) {φ : Query} : (after E φ).ren f = after E' (φ.ren f) := (h.subst φ).symm

theorem vacant_ren {s : Nat} : vacant (Γ.ren f) (P.ren f) (G.ren f) s = (vacant Γ P G s).ren f := by simp only [vacant, Obl.ren]; push

/-- **The obligations of an operation of the renamed source are the renamed obligations of the operation** (B3.6.3; P26). -/
theorem demands_ren {i : Nat} {h : Head Θ X} : demands (Γ.ren f) (P.ren f) (G.ren f) i (h.ren f) = dues f (demands Γ P G i h) := by
  have hR : ∀ a b, routed (G.ren f) i a b = (routed G i a b).ren f := routed_ren
  have hd : (G.ren f).domain = G.domain := rfl
  have ha : (G.ren f).args = G.args := rfl
  have hc : ∀ (c : Clause) (p : Prop) [Decidable p], ((c, .when p) : Obl) = Obl.ren f (c, .when p) := fun c p _ => congrArg (Prod.mk c) Query.ren_when.symm
  have one : ∀ {c : Obl} {l : List Obl}, dues f (c :: l) = c.ren f :: dues f l := rfl
  cases h with
  | value τ v => exact congrArg (· :: []) (hc _ _)
  | pure g os => simp only [demands, Head.ren, one, dues_nil, scalars_ren, hd, ha]; rw [← hc]
  | readV d => simp only [demands, Head.ren, dues_append, one, dues_nil, reaching_ren hR, filled_ren, ordinary_ren hR]
  | write d e =>
    simp only [demands, Head.ren, dues_append, one, dues_nil, modifying_ren hR, alone_ren, typed_ren, unheld_ren, overwriting_ren]
    simp only [Obl.ren]; push
  | endV d => exact endObls_ren hR (e := .endV d)
  | release d => exact endObls_ren hR (own := true) (e := .release d)
  | fin e => exact endObls_ren recorded_ren
  | observe d o => simp only [demands, Head.ren, dues_append, one, dues_nil, reaching_ren hR, filled_ren, atomicLeaf_ren]; rw [← hc]
  | store d o e => simp only [demands, Head.ren, dues_append, one, dues_nil, reaching_ren hR, atomicLeaf_ren, typed_ren, overwriting_ren]; rw [← hc]
  | rmw d o g os => simp only [demands, Head.ren, dues_append, one, dues_nil, reaching_ren hR, filled_ren, atomicLeaf_ren, scalars_ren, overwriting_ren, hd, ha]; rw [← hc]
  | cas d s c q e n =>
    have hs : scalars (G.ren f) [e.ren f] ((G.ren f).args i) = (scalars G [e] (G.args i)).ren f := scalars_ren (os := [e])
    simp only [demands, Head.ren, dues_append, one, dues_nil, reaching_ren hR, filled_ren, atomicLeaf_ren, typed_ren, hs, overwriting_ren, hd]; rw [← hc]
  | derive d m =>
    simp only [demands, Head.ren, dues_append, one, dues_nil, resolved_ren, exercise_ren hR, vacant_ren]
    simp only [Obl.ren]; push
  | split d rs =>
    simp only [demands, Head.ren, dues_append, one, dues_nil, resolved_ren, exercise_ren hR, vacant_ren, ← List.map_flatten, List.flatMap_map, List.zipIdx_map, List.filter_map,
      Query.all_map, Function.comp_def, Prod.map, id]
    simp only [Obl.ren, show ∀ o : Opd, onPlace (o.ren f) = fun a => (onPlace o a).ren f from fun o => funext fun _ => onPlace_ren]; push
  | transfer o d =>
    simp only [demands, Head.ren, dues_append, one, dues_nil, modifying_ren hR]
    simp only [Obl.ren]; push
    simp only [ren_after transferring_ren]; push
  | depend d y =>
    simp only [demands, Head.ren, dues_append, one, dues_nil, modifying_ren hR, show (G.ren f).real = G.real from rfl]
    simp only [Obl.ren, show onRight (y.ren f) = fun a => (onRight y a).ren f from funext fun _ => onRight_ren]; push
  | install y d =>
    have he : Eff.Follows f (headEff (Θ := Θ) (X := X) (Γ.ren f) (P.ren f) (G.ren f) i (.install (y.ren f) (d.ren f)) none)
        (headEff (Θ := Θ) (X := X) Γ P G i (.install y d) none) := headEff_ren (h := .install y d) (x := none)
    simp only [demands, Head.ren, dues_append, one, dues_nil, modifying_ren hR, overwriting_ren, grounds_ren hR, show (G.ren f).stores = G.stores from rfl]
    simp only [Obl.ren, show onRight (y.ren f) = fun a => (onRight y a).ren f from funext fun _ => onRight_ren]; push
    simp only [ren_after he]; push
  | pin d => simp only [demands, Head.ren, dues_append, one, dues_nil, modifying_ren hR, vacant_ren]
  | unpin d t =>
    simp only [demands, Head.ren, dues_append, one, dues_nil, modifying_ren hR, show (G.ren f).ended = G.ended from rfl]
    simp only [Obl.ren, show onOblig (t.ren f) = fun a => (onOblig t a).ren f from funext fun _ => onOblig_ren]; push
  | join t | follow d s | mutex o | ext y os => rfl

theorem dueAt_ren : ∀ {k : List SKont}, dueAt (Γ.ren f) (P.ren f) (k.map (·.ren f)) = dueAt Γ P k
  | [] => rfl
  | A :: k => by
    have ih := dueAt_ren (k := k)
    have hs := fun i => congrFun (Decls.shape_ren (f := f) (Γ := Γ) (P := P)) i
    cases A with
    | scope A | closing _ A _ _ =>
      show (if A.made then ((Γ.ren f).shape (P.ren f) (A.pos + 1)).length else 0) + dueAt (Γ.ren f) (P.ren f) (k.map (·.ren f)) = _
      rw [hs, ih]; rfl
    | _ => exact ih

theorem creation_ren {i : Nat} {u : UnitDecl} {k : List SKont} :
    creation (Γ.ren f) (P.ren f) (G.ren f) i (u.ren f) (k.map (·.ren f)) = dues f (creation Γ P G i u k) := by
  have one : ∀ {c : Obl} {l : List Obl}, dues f (c :: l) = c.ren f :: dues f l := rfl
  simp only [creation, UnitDecl.ren, dues_append, one, dues_nil, modifying_ren routed_ren, vacant_ren, dueAt_ren, show (G.ren f).cap = G.cap from rfl]
  simp only [Obl.ren]; push
  rfl

theorem freeing_ren {i : Nat} : freeing (Γ.ren f) (P.ren f) (G.ren f) i = dues f (freeing Γ P G i) := by
  have one : ∀ {c : Obl} {l : List Obl}, dues f (c :: l) = c.ren f :: dues f l := rfl
  simp only [freeing, dues_append, one, dues_nil, Decls.shape_ren, grounds_ren recorded_ren, discharged_ren, endable_ren, show (G.ren f).freeable = G.freeable from rfl]
  simp only [Obl.ren]; push

theorem exiting_ren : exiting (Γ.ren f) (P.ren f) (G.ren f) = dues f (exiting Γ P G) := by simp only [exiting]; push

theorem shaped_ren {tests' tests : Nat → Option Opd} (ht : ∀ i, tests' i = (tests i).map (·.ren f)) {n : Node} :
    shaped (Γ.ren f) (P.ren f) (G.ren f) tests' (n.ren f) = dues f (shaped Γ P G tests n) := by
  have hs := Skel.succ_ren (f := f) (P := P) (n := n)
  obtain ⟨cur, kont⟩ := n
  cases cur with
  | done => cases kont <;> rfl
  | leave w =>
    cases kont with
    | nil => rfl
    | cons A k =>
      cases A with
      | block i =>
        unfold shaped
        simp only [Node.ren, SCur.ren, List.map_cons, SKont.ren, Skel.sub_ren]
        cases P.sub i with
        | none => rfl
        | some p =>
          cases p with
          | block ℓ x p => cases x with
            | none => rfl
            | some x => simp only [Option.map_some, Skel.ren, dues_cons, dues_nil, Query.ren_ite]; rfl
          | _ => rfl
      | _ => rfl
  | run i =>
    unfold shaped
    simp only [Node.ren, SCur.ren, Skel.sub_ren] at hs ⊢
    cases P.sub i with
    | none => rfl
    | some p =>
      cases p with
      | exit w o => cases o with
        | none => rfl
        | some o => simp only [Option.map_some, Skel.ren, boundAt_ren]; rfl
      | intro x o =>
        simp only [Option.map_some, Skel.ren, boundAt_ren, hs, ne_eq, List.map_eq_nil_iff, dues_cons, dues_nil, Query.ren_and, Query.ren_when]
      | register a p =>
        have hl : (P.ren f).onLex (Skel.enlist i) (kont.map (·.ren f)) = none ↔ P.onLex (Skel.enlist i) kont = none := by
          rw [Skel.onLex_ren (f := f) (g := Skel.enlist i) fun A => by unfold Skel.enlist; show (if i ∈ A.acts then _ else _) = _; split <;> rfl]
          cases P.onLex (Skel.enlist i) kont <;> simp
        simp only [Option.map_some, Skel.ren, ActDecl.ren, Query.all_map, boundAt_ren, ne_eq, hl, dues_cons, dues_nil, Query.ren_and, Query.ren_when, Query.ren_all]
      | cond p q =>
        simp only [Option.map_some, Skel.ren, ht]
        cases tests i with
        | none => rfl
        | some o => simp only [Option.map_some, Option.elim, fitsAt_ren]; rfl
      | _ => rfl
  | close w A t =>
    cases t with
    | nil => rfl
    | cons τ t => cases τ with
      | fin e => rfl
      | act r =>
        unfold shaped
        simp only [Node.ren, SCur.ren, List.map_cons, STodo.ren, Skel.sub_ren]
        cases P.sub r with
        | none => rfl
        | some p => cases p with
          | register a p => simp only [Option.map_some, Skel.ren, ActDecl.ren, Query.all_map, dues_cons, dues_nil, Query.ren_all]; rfl
          | _ => rfl
  | _ => rfl

theorem frames_ren {n : Node} : (n.ren f).frames = n.frames.map (·.ren f) := by
  obtain ⟨cur, kont⟩ := n
  unfold Node.frames
  rw [List.map_append]
  refine congr (congrArg _ ?_) ?_
  · cases cur <;> rfl
  · show (kont.map _).filterMap _ = _
    rw [List.filterMap_map, List.map_filterMap]
    exact congrArg (fun g => List.filterMap g _) (funext fun A => by cases A <;> rfl)

theorem single_ren {n : Node} : (n.ren f).Single ↔ n.Single := by
  unfold Node.Single
  rw [frames_ren, List.map_map, List.flatMap_map]; exact Iff.rfl

theorem rejoined_ren {n : Node} : rejoined (Γ.ren f) (P.ren f) (G.ren f) (n.ren f) = dues f (rejoined Γ P G n) := by
  unfold rejoined
  rw [Decls.join_ren]
  cases Decls.join P n with
  | none => rfl
  | some j =>
    simp only [show (Γ.ren f).common j = (Γ.common j).map f.name from rfl, List.map_eq_nil_iff]
    split
    · rfl
    · simp only [dues_cons, dues_nil, ren_after binding_ren, named_ren]; push

theorem oblsAt_ren {hd' hd : Nat → Option (Head Θ X)} (hh : ∀ i, hd' i = (hd i).map (·.ren f)) {tests' tests : Nat → Option Opd}
    (ht : ∀ i, tests' i = (tests i).map (·.ren f)) {n : Node} :
    oblsAt (Γ.ren f) (P.ren f) (G.ren f) hd' tests' (n.ren f) = dues f (oblsAt Γ P G hd tests n) := by
  unfold oblsAt
  rw [dues_append, dues_append, dues_cons, Query.ren_when, shaped_ren ht, rejoined_ren]
  have h₁ : Query.when (n.ren f).Single = Query.when n.Single := by unfold Query.when; simp only [single_ren]
  rw [h₁]
  refine congrArg _ ?_
  obtain ⟨cur, kont⟩ := n
  cases cur with
  | run i =>
    simp only [Node.ren, SCur.ren, hh]
    cases hd i with
    | none => rfl
    | some h => exact demands_ren
  | opening i =>
    simp only [Node.ren, SCur.ren, Skel.declAt_ren]
    cases P.declAt i with
    | none => rfl
    | some d => obtain ⟨_, _, u, _, _⟩ := d; cases u with
      | none => rfl
      | some u => exact creation_ren
  | close w A t =>
    cases t with
    | nil =>
      simp only [Node.ren, SCur.ren, List.map_nil, show (A.ren f).made = A.made from rfl, show (A.ren f).pos = A.pos from rfl]
      split
      · exact freeing_ren
      · rfl
    | cons τ t => cases τ with
      | fin e => exact endObls_ren recorded_ren
      | act r => rfl
  | done =>
    simp only [Node.ren, SCur.ren, List.map_eq_nil_iff]
    split
    · exact exiting_ren
    · rfl
  | _ => rfl

/-! ## The plan of the judgment -/

theorem Plan.sub_ren : ∀ {p : Plan Θ X} {i : Nat}, (p.ren f).sub i = (p.sub i).map (·.ren f)
  | p, 0 => by cases p <;> rfl
  | .op _ _ p q, i + 1 | .seq p q, i + 1 | .cond _ p q, i + 1 | .edge _ p q, i + 1 => by
    simp only [Plan.ren, Plan.sub, Plan.skel_ren, Skel.size_ren]
    split
    · exact Plan.sub_ren
    · exact Plan.sub_ren
  | .loop p, i + 1 | .block _ _ p, i + 1 | .scope _ p, i + 1 | .register _ p, i + 1 => Plan.sub_ren (p := p)
  | .skip, _ + 1 | .exit _ _, _ + 1 | .trap, _ + 1 | .intro _ _, _ + 1 | .call _, _ + 1 | .launch _ _, _ + 1 => rfl

theorem Plan.headAt_ren {p : Plan Θ X} (i : Nat) : (p.ren f).headAt i = (p.headAt i).map (·.ren f) := by
  unfold Plan.headAt; rw [Plan.sub_ren]
  cases p.sub i with
  | none => rfl
  | some q => cases q <;> rfl

theorem Plan.testAt_ren {p : Plan Θ X} (i : Nat) : (p.ren f).testAt i = (p.testAt i).map (·.ren f) := by
  unfold Plan.testAt; rw [Plan.sub_ren]
  cases p.sub i with
  | none => rfl
  | some q => cases q <;> rfl

theorem Plan.isFin_ren {p : Plan Θ X} : (p.ren f).isFin = p.isFin := by
  cases p with
  | op h x p q => cases h <;> try rfl
                  cases x <;> try rfl
                  cases p <;> try rfl
                  cases q <;> rfl
  | _ => rfl

theorem Plan.isFins_ren : ∀ {p : Plan Θ X}, (p.ren f).isFins = p.isFins
  | .seq p q => by simp only [Plan.ren, Plan.isFins, Plan.isFin_ren, Plan.isFins_ren (p := q)]
  | .op h x p q => Plan.isFin_ren (p := .op h x p q)
  | .skip | .cond _ _ _ | .loop _ | .block _ _ _ | .exit _ _ | .trap | .scope _ _ | .intro _ _ | .register _ _ | .edge _ _ _ | .call _ | .launch _ _ => rfl

/-- The form of the ends after a CAS is kept by the inverse renaming. -/
theorem Plan.form_ren {p : Plan Θ X} (hp : ∀ h y p₁ e q r, p = .seq (.op h y (.seq p₁ e) q) r → False) :
    ∀ h y p₁ e q r, p.ren f = .seq (.op h y (.seq p₁ e) q) r → False := by
  intro h y p₁ e q r he
  cases p with
  | seq a b => cases a with
    | op h' y' c d => cases c with
      | seq p₂ e₂ => exact hp _ _ _ _ _ _ rfl
      | _ => simp only [Plan.ren, Plan.seq.injEq, Plan.op.injEq, reduceCtorEq, false_and, and_false] at he
    | _ => simp only [Plan.ren, Plan.seq.injEq, reduceCtorEq, false_and] at he
  | _ => simp only [Plan.ren, reduceCtorEq] at he

theorem Plan.erase_ren {p : Plan Θ X} : (p.ren f).erase = p.erase.ren f := by
  have hc : ∀ h : Head Θ X, (h.ren f).skel.isCas = h.skel.isCas := fun h => by cases h <;> rfl
  fun_induction Plan.erase p with
  | case1 h x p q ihp ihq => simp only [Plan.ren, Plan.erase, ihp, ihq]
  | case2 p q h ih => simp only [Plan.ren, Plan.erase, Plan.isFins_ren, h, ite_true, ih]
  | case3 p q h h' ih => simp only [Plan.ren, Plan.erase, Plan.isFins_ren, h, h', ite_true, ih]; rfl
  | case4 p q h h' ihp ihq => simp only [Plan.ren, Plan.erase, Plan.isFins_ren, h, h', ihp, ihq]; rfl
  | case5 t p q ihp ihq => simp only [Plan.ren, Plan.erase, ihp, ihq]
  | case6 p ih => simp only [Plan.ren, Plan.erase, ih]
  | case7 ℓ x h y p e q r h' ihp ihq => simp only [Plan.ren, Plan.erase, hc, Plan.isFins_ren, h', ite_true, ihp, ihq]
  | case8 ℓ x h y p e q r h' ih =>
    simp only [Plan.ren] at ih ⊢
    rw [Plan.erase.eq_5, hc, Plan.isFins_ren, ite_eq_right h', ih]
  | case9 ℓ x p h ih => simp only [Plan.ren]; rw [Plan.erase.eq_6 _ _ _ (Plan.form_ren h), ih]
  | case10 d p h ih => simp only [Plan.ren, Plan.erase, ScopeDecl.ren, h, List.map_nil, ite_true, ih]
  | case11 d p h ih => simp only [Plan.ren, Plan.erase, ScopeDecl.ren, List.map_eq_nil_iff, h, ih]; rfl
  | case12 a p ih => simp only [Plan.ren, Plan.erase, ih]
  | case13 w p q ih => simp only [Plan.ren, Plan.erase, ih]
  | case14 p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ =>
    cases p with
    | op => exact (h₁ _ _ _ _ rfl).elim
    | seq => exact (h₂ _ _ rfl).elim
    | cond => exact (h₃ _ _ _ rfl).elim
    | loop => exact (h₄ _ rfl).elim
    | block => exact (h₆ _ _ _ rfl).elim
    | scope => exact (h₇ _ _ rfl).elim
    | register => exact (h₈ _ _ rfl).elim
    | edge => exact (h₉ _ _ _ rfl).elim
    | _ => rfl

theorem trace_ren {p : Plan Θ X} {b : Nat} : (p.ren f).trace b = p.trace b := by
  have hc : ∀ h : Head Θ X, (h.ren f).skel.isCas = h.skel.isCas := fun h => by cases h <;> rfl
  have hs : ∀ p : Plan Θ X, (p.ren f).skel.size = p.skel.size := fun p => by rw [Plan.skel_ren, Skel.size_ren]
  fun_induction Plan.trace b p with
  | case1 b h x p q ihq ihp => simp only [Plan.ren, Plan.trace, Plan.erase_ren, hs, ihp, ihq]
  | case2 b p q h ih => simp only [Plan.ren, Plan.trace, Plan.isFins_ren, h, ite_true, hs, ih]
  | case3 b p q h h' ih => simp only [Plan.ren, Plan.trace, Plan.isFins_ren, h, h', ite_true, hs, ih]; rfl
  | case4 b p q h h' ihq ihp => simp only [Plan.ren, Plan.trace, Plan.isFins_ren, h, h', Plan.erase_ren, hs, ihp, ihq]; rfl
  | case5 b t p q ihq ihp => simp only [Plan.ren, Plan.trace, Plan.erase_ren, hs, ihp, ihq]
  | case6 b p ih => simp only [Plan.ren, Plan.trace, ih]
  | case7 b ℓ x h y p e q r h' ihq ihp => simp only [Plan.ren, Plan.trace, hc, Plan.isFins_ren, h', ite_true, Plan.erase_ren, hs, ihp, ihq]
  | case8 b ℓ x h y p e q r h' ih =>
    simp only [Plan.ren] at ih ⊢
    rw [Plan.trace.eq_5, hc, Plan.isFins_ren, ite_eq_right h', ih]
  | case9 b ℓ x p h ih => simp only [Plan.ren]; rw [Plan.trace.eq_6 _ _ _ _ (Plan.form_ren h), ih]
  | case10 b d p h ih => simp only [Plan.ren, Plan.trace, ScopeDecl.ren, h, List.map_nil, ite_true, ih]
  | case11 b d p h ih => simp only [Plan.ren, Plan.trace, ScopeDecl.ren, List.map_eq_nil_iff, h, ih]; rfl
  | case12 b a p ih => simp only [Plan.ren, Plan.trace, ih]
  | case13 b w p q ihq ihp => simp only [Plan.ren, Plan.trace, ihp, ihq]
  | _ => rfl

theorem Rules.on_ren {d : Plan Θ X} : (G.ren f).on (Γ.ren f) (d.ren f) = (G.on Γ d).ren f := by
  unfold Rules.on Rules.ren
  simp only [trace_ren, Rules.mk.injEq, true_and, and_true]
  funext i
  show ((d.trace 0)[i]?.join).elim [] (fun i => (Γ.route i).map (·.ren f)) = _
  cases (d.trace 0)[i]?.join <;> rfl

/-! ## The facts and the verdict -/

section
variable {p : Plan Θ X}

theorem flow_reached {n' : Node} : ((p.ren f).flow (Γ.ren f) (G.ren f)).Reached n' ↔ ∃ n, (p.flow Γ G).Reached n ∧ n.ren f = n' := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨_, .start, by show p.skel.first.ren f = (p.ren f).skel.first; rw [Plan.skel_ren, Skel.first_ren]⟩
    | step _ hm ih =>
      obtain ⟨n, hn, rfl⟩ := ih
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hm
      have h₁ : e' ∈ (p.ren f).skel.succ (n.ren f) := he'
      rw [Plan.skel_ren, Skel.succ_ren] at h₁
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 h₁
      exact ⟨e.2, hn.step (List.mem_map.2 ⟨e, he, rfl⟩), rfl⟩
  · rintro ⟨n, h, rfl⟩
    induction h with
    | start =>
      have : p.skel.first.ren f = (p.ren f).skel.first := by rw [Plan.skel_ren, Skel.first_ren]
      show FSys.Reached _ (p.skel.first.ren f)
      rw [this]; exact .start
    | step _ hm ih =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      refine ih.step (List.mem_map.2 ⟨(e.1, e.2.ren f), ?_, rfl⟩)
      show _ ∈ (p.ren f).skel.succ (_ : Node)
      rw [Plan.skel_ren, Skel.succ_ren]; exact List.mem_map_of_mem he

theorem node_inj {n m : Node} (hn : (p.flow Γ G).Reached n) (hm : (p.flow Γ G).Reached m) (h : n.ren f = m.ren f) : n = m := by
  obtain ⟨W, B, F, hU, -, -, -⟩ := p.skel.uses_bounded
  have key : ∀ {v}, (p.flow Γ G).Reached v → p.skel.NodeOK W B v := fun {v} h => by
    induction h with
    | start => exact Skel.first_ok
    | step _ hm ih => obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact Skel.succ_ok hU ih e he
  exact Node.ren_inj (key hn) (key hm) h

theorem may_ren {S : AState} {φ : Query} {b : Bool} : (φ.ren f).may S b ↔ φ.may (fun a b => S (a.ren f) b) b := Query.may_subst

theorem flow_eff (n : Node) (e : Issue) : (((p.ren f).flow (Γ.ren f) (G.ren f)).eff (n.ren f) e).Follows f ((p.flow Γ G).eff n e) := by
  show Eff.Follows f (edgeEff (Γ.ren f) (p.ren f).skel (G.ren f) _ _ _) _
  rw [Plan.skel_ren]; exact edgeEff_ren Plan.headAt_ren

/-- **The facts of the renamed source at a node are those of the source at this node** (B3.6.3–5; P26). -/
theorem flows_ren {n : Node} (hn : (p.flow Γ G).Reached n) {a : Atom} {b : Bool} :
    ((p.ren f).flow (Γ.ren f) (G.ren f)).Flows (n.ren f) (a.ren f) b ↔ (p.flow Γ G).Flows n a b := by
  let Y := p.flow Γ G
  let Y' := (p.ren f).flow (Γ.ren f) (G.ren f)
  have hs : ∀ m : Node, Y'.succ (m.ren f) = (Y.succ m).map fun e => (e.1, e.2.ren f) := fun m => by
    show (p.ren f).skel.succ _ = _; rw [Plan.skel_ren, Skel.succ_ren]; rfl
  have he : ∀ a : Atom, a.ren f ∈ Y'.entry ↔ a ∈ Y.entry := fun a =>
    List.mem_map.trans ⟨fun ⟨c, hc, e⟩ => Atom.ren_inj e ▸ hc, fun h => ⟨a, h, rfl⟩⟩
  constructor
  · intro h
    refine FSys.flows_least (Y := Y') (T := fun v' a' b => ∀ (m : Node) (c : Atom), Y.Reached m → m.ren f = v' → c.ren f = a' → Y.Flows m c b) ?_
      (n.ren f) _ _ h n a hn rfl rfl
    constructor
    · intro a' b hb m c hm e₁ e₂
      subst e₂
      have : m = Y.first := node_inj hm .start (e₁.trans (by show (p.ren f).skel.first = p.skel.first.ren f; rw [Plan.skel_ren, Skel.first_ren]))
      subst this
      refine Y.flows_closed.entry _ _ ?_
      show b = _
      rw [show b = decide (c.ren f ∈ Y'.entry) from hb]; exact decide_eq_decide.2 (he c)
    · intro v' hv' x' hx' a' b hb m c hm e₁ e₂
      subst e₂
      obtain ⟨u, hu, rfl⟩ := flow_reached.1 hv'
      rw [hs u] at hx'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
      have : m = x.2 := node_inj hm (hu.step (List.mem_map.2 ⟨x, hx, rfl⟩)) e₁
      subst this
      refine Y.flows_closed.edge u hu x hx _ _ ?_
      have hb : ((Y'.eff (u.ren f) x.1).post (c.ren f)).may _ b := hb
      rw [(flow_eff u x.1).post, may_ren] at hb
      exact Query.may_mono (fun c b h => h u c hu rfl rfl) hb
  · intro h
    refine FSys.flows_least (Y := Y) (T := fun m c b => Y.Reached m → Y'.Flows (m.ren f) (c.ren f) b) ?_ n _ _ h hn
    constructor
    · intro c b hb _
      have : Y.first.ren f = Y'.first := by show p.skel.first.ren f = (p.ren f).skel.first; rw [Plan.skel_ren, Skel.first_ren]
      show Y'.Flows (Y.first.ren f) _ _
      rw [this]
      refine Y'.flows_closed.entry _ _ ?_
      show b = _
      rw [show b = decide (c ∈ Y.entry) from hb]; exact decide_eq_decide.2 (he c).symm
    · intro u hu x hx c b hb _
      refine Y'.flows_closed.edge (u.ren f) (flow_reached.2 ⟨u, hu, rfl⟩) (x.1, x.2.ren f) (by rw [hs]; exact List.mem_map_of_mem hx) _ _ ?_
      show ((Y'.eff (u.ren f) x.1).post (c.ren f)).may _ b
      rw [(flow_eff u x.1).post, may_ren]
      exact Query.may_mono (fun c b h => h hu) hb

theorem obls_ren {n : Node} : (p.ren f).obls (Γ.ren f) (G.ren f) (n.ren f) = dues f (p.obls Γ G n) := by
  show oblsAt _ (p.ren f).skel _ _ _ _ = _
  rw [Plan.skel_ren]; exact oblsAt_ren Plan.headAt_ren Plan.testAt_ren

theorem must_ren {n : Node} (hn : (p.flow Γ G).Reached n) {φ : Query} :
    (φ.ren f).Must (((p.ren f).flow (Γ.ren f) (G.ren f)).Flows (n.ren f)) ↔ φ.Must ((p.flow Γ G).Flows n) := by
  refine not_congr (may_ren.trans ?_)
  exact ⟨Query.may_mono fun a b h => (flows_ren hn).1 h, Query.may_mono fun a b h => (flows_ren hn).2 h⟩

/-- The static judgment of a plan commutes with a renaming (B3.6.6; P26). -/
theorem static_ren : Static (Γ.ren f) (G.ren f) (p.ren f) ↔ Static Γ G p := by
  constructor
  · intro h n hn c hc
    exact (must_ren hn).1 (h _ (flow_reached.2 ⟨n, hn, rfl⟩) (c.ren f) (by rw [obls_ren]; exact List.mem_map_of_mem hc))
  · intro h n' hn' c' hc'
    obtain ⟨n, hn, rfl⟩ := flow_reached.1 hn'
    rw [obls_ren] at hc'
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
    exact (must_ren hn).2 (h n hn c hc)

/-- **The judgment of the renamed source is that of the source** (B3.6, B3.7; P26). -/
theorem judged_ren : Judged (Γ.ren f) (G.ren f) (p.ren f) ↔ Judged Γ G p := by
  constructor
  · rintro ⟨d', hd', h⟩
    obtain ⟨d, hd, rfl⟩ := designated_ren_iff.1 hd'
    rw [Rules.on_ren] at h
    exact ⟨d, hd, static_ren.1 h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d.ren f, designated_ren hd, by rw [Rules.on_ren]; exact static_ren.2 h⟩

end

end

end Ern.ControlFlow
