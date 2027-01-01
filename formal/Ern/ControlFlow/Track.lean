import Ern.ControlFlow.Advance

/-!
# The control of an execution and the facts of its node (B3.6.1, B3.6.4)

* `Joined`: what the control holds of an activation, the captured values of its registrations, its unit and a payload kept aside, is
  what the names designate;
* `Track`: a control and a state are at a node with the truths `t`;
* `Track.tau`: a local step keeps it along its edge, with the truths after the announced effect of this edge;
* `Track.request` (`Ern.ControlFlow.Operate`): so does a successful operation, along the edge of its actual issue.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {X : Type}

/-! ## The activations of a node and those of a control -/

/-- An activation of a node with that of a control that is there: the payload that a closing keeps aside (B2.8.1), and the
registrations whose captured values the plan may still read. -/
structure Pair (Θ : Contracts) (X : Type) where
  frm : Frm
  act : Activation Θ X
  kept : Option (Option LVal) := none
  caps : List (Nat × Action Θ X) := frm.acts.zip act.acts

/-- The actions that a closing still has to run, with their sites. -/
def todos : List STodo → List (Todo Θ X) → List (Nat × Action Θ X)
  | .act r :: t, .act a :: t' => (r, a) :: todos t t'
  | _ :: t, _ :: t' => todos t t'
  | _, _ => []

/-- The activations of the continuations. -/
def pairK : List SKont → List (Kont Θ X) → List (Pair Θ X)
  | .scope F :: k, .scope A :: K => { frm := F, act := A } :: pairK k K
  | .closing _ F _ t :: k, .closing _ v A _ t' :: K => { frm := F, act := A, kept := some v, caps := todos t t' } :: pairK k K
  | _ :: k, _ :: K => pairK k K
  | _, _ => []

/-- That of the active evaluation. -/
def pairC : SCur → Cur Θ X → List (Pair Θ X)
  | .opening i, .opening A _ => [{ frm := ⟨i, [], [], false⟩, act := A }]
  | .close _ F t, .close _ A t' => [{ frm := F, act := A, caps := todos t t' }]
  | _, _ => []

/-- The activations of a node with those of a control that is there. -/
def paired (n : Node) (q : Ctl Θ X) : List (Pair Θ X) := pairC n.cur q.cur ++ pairK n.kont q.kont

@[simp] theorem pairC_run {s : SCur} {p : Plan Θ X} : pairC s (.run p) = [] := by cases s <;> rfl
@[simp] theorem pairC_leave {s : SCur} {w : Way} : pairC s (.leave w : Cur Θ X) = [] := by cases s <;> rfl

theorem bind_at {env : Env} {x y : Nat} {v : LVal} : bind env (some x) (some v) y = if y = x then some v else env y := rfl

/-- What the names designate for an activation: the values that its registrations captured, the first place and the root authority of
its unit, and the payload kept aside. -/
structure Joined (ρ : Naming) (val : NKey → Option LVal) (m : Pair Θ X) : Prop where
  unit : ∀ u, m.act.unit = some u → ρ.base (m.frm.pos + 1) = some u.root ∧ ∀ k, ρ.aut ⟨m.frm.pos + 1, 0, false⟩ = some k → k = u.auth
  caps : ∀ c ∈ m.caps, c.1 ∈ m.frm.acts ∧ c.2.vals.map (·.1) = c.2.decl.prep.map (·.1) ∧
    ∀ x v, pick (lasts c.2.vals) x = some v → val (nCap c.1 x) = some v
  kept : ∀ v, m.kept = some v → val (nKept m.frm.pos) = v

variable {D : Plan Θ X}

theorem frames_paired {n : Node} {q : Ctl Θ X} (h : At D n q) : (paired n q).map (·.frm) = n.frames := by
  have hk : ∀ {k : List SKont} {K : List (Kont Θ X)}, KontAt D k K → (pairK k K).map (·.frm) = k.filterMap fun
      | .scope A | .closing _ A _ _ => some A
      | _ => none := fun h => by
    induction h with
    | nil => rfl
    | seq _ _ ih | loop _ _ ih | block _ _ ih => exact ih
    | scope _ _ ih | closing _ _ _ _ ih => simp only [pairK, List.map_cons, ih]; rfl
  unfold paired Node.frames
  rw [List.map_append, hk h.kont]
  refine congrArg (· ++ _) ?_
  have := h.cur
  cases hc : n.cur <;> cases hq : q.cur <;> rw [hc, hq] at this <;>
    first | rfl | (cases this; done) | (cases this with | run hr => rcases hr with ⟨h, -⟩ | ⟨_, _, h, -⟩ <;> cases h)

/-- An update of the lexical activation, on both sides. -/
theorem pairK_onLex {f : Frm → Option Frm} {g : Activation Θ X → Activation Θ X} :
    ∀ {k k' : List SKont} {K K' : List (Kont Θ X)}, KontAt D k K → D.skel.onLex f k = some k' → onLexical g K = some K' →
      ∃ L₁ F A L₂ F', pairK k K = L₁ ++ { frm := F, act := A } :: L₂ ∧ f F = some F' ∧ FrmAt D F A ∧ pairK k' K' = L₁ ++ { frm := F', act := g A } :: L₂ := by
  intro k k' K K' h
  induction h generalizing k' K' with
  | nil => intro h; cases h
  | seq _ _ ih | loop _ _ ih | block _ _ ih =>
    intro h₁ h₂
    obtain ⟨k₁, g₁, rfl⟩ := Option.map_eq_some_iff.1 h₁
    obtain ⟨K₁, g₂, rfl⟩ := Option.map_eq_some_iff.1 h₂
    have := ih g₁ g₂; exact this
  | @scope F A k K hF hK ih =>
    intro h₁ h₂
    unfold Skel.onLex at h₁
    rw [hF.decl] at h₁
    unfold onLexical at h₂
    simp only at h₁
    split at h₂ <;> rename_i hr
    · rw [ite_eq_left hr] at h₁
      obtain ⟨k₁, g₁, rfl⟩ := Option.map_eq_some_iff.1 h₁
      obtain ⟨K₁, g₂, rfl⟩ := Option.map_eq_some_iff.1 h₂
      obtain ⟨L₁, F₁, A₁, L₂, F', e₁, e₂, e₃, e₄⟩ := ih g₁ g₂
      exact ⟨{ frm := F, act := A } :: L₁, F₁, A₁, L₂, F', by simp only [pairK, e₁, List.cons_append], e₂, e₃, by simp only [pairK, e₄, List.cons_append]⟩
    · rw [ite_eq_right hr] at h₁
      obtain ⟨F', g₁, rfl⟩ := Option.map_eq_some_iff.1 h₁
      cases h₂
      exact ⟨[], F, A, pairK k K, F', rfl, g₁, hF, rfl⟩
  | closing => intro h; cases h

/-- What a closing has to run is among the registrations of its activation (B2.8.1). -/
theorem todos_agenda {F : Frm} {A : Activation Θ X} (h : FrmAt D F A) (w : Option Way) :
    ∀ c ∈ todos (D.skel.agenda F w) (A.agenda w), c ∈ F.acts.zip A.acts := by
  have fins : ∀ {l : List EndOp} {t : List STodo} {t' : List (Todo Θ X)}, todos (l.map .fin ++ t) (l.map .fin ++ t') = todos t t' := fun {l t t'} => by
    induction l with
    | nil => rfl
    | cons e l ih => simp only [List.map_cons, List.cons_append, todos]; exact ih
  have fins' : ∀ {l : List EndOp}, todos (l.map .fin) (l.map .fin : List (Todo Θ X)) = [] := fun {l} => by
    have := fins (l := l) (t := []) (t' := []); simpa [todos] using this
  unfold Skel.agenda Activation.agenda ScopeDecl.toClose
  rw [h.decl]
  simp only [List.append_assoc]
  rw [fins]
  have hlast : ∀ {t : List STodo} {t' : List (Todo Θ X)}, t = (A.decl.endsAt w .last).map .fin ++ (if F.made then (A.decl.endsAt w .free).map .fin else []) →
      t' = (A.decl.endsAt w .last).map .fin ++ (if A.unit.isSome then (A.decl.endsAt w .free).map .fin else []) → todos t t' = [] := by
    rintro _ _ rfl rfl
    rw [fins, h.made]; split
    · exact fins'
    · rfl
  have key : ∀ {l : List Nat} {l' : List (Action Θ X)}, Along (fun r a => D.sub r = some (.register a.decl a.body)) l l' →
      ∀ {t : List STodo} {t' : List (Todo Θ X)}, todos t t' = [] → ∀ c ∈ todos (l.flatMap (fun r => match D.skel.sub r with
        | some (.register a _) => (if a.selected (reasonOf w) then [.act r] else []) ++ (A.decl.endsAt w (.after a.site)).map .fin
        | _ => []) ++ t) (l'.flatMap (fun a => (if a.decl.selected (reasonOf w) then [.act a] else []) ++ (A.decl.endsAt w (.after a.decl.site)).map .fin) ++ t'),
        c ∈ l.zip l' := by
    intro l l' h
    induction h with
    | nil => intro t t' ht c hc; rw [show todos ([].flatMap _ ++ t) ([].flatMap _ ++ t') = todos t t' from rfl, ht] at hc; cases hc
    | @cons r a l l' hr _ ih =>
      intro t t' ht c hc
      rw [List.flatMap_cons, List.flatMap_cons, D.sub_skel, hr] at hc
      simp only [Option.map_some, Plan.skel, List.append_assoc] at hc
      by_cases hs : a.decl.selected (reasonOf w) = true
      · simp only [hs, ite_true, List.cons_append, List.nil_append, todos, List.mem_cons, fins] at hc
        rcases hc with rfl | hc
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih ht c hc)
      · rw [ite_eq_right hs, ite_eq_right hs, List.nil_append, List.nil_append, fins] at hc
        exact List.mem_cons_of_mem _ (ih ht c hc)
  exact key h.acts (hlast rfl rfl)

end

/-! ## A control at a node with its facts -/

/-- The operands of an operation. -/
def Head.reads {Θ : Contracts} {X : Type} : Head Θ X → List Opd
  | .value _ _ => []
  | .pure _ os | .ext _ os => os
  | .readV d | .follow d _ | .endV d | .observe d _ | .join d | .derive d _ | .release d | .pin d | .fin (.release d) | .fin (.endV d) => [d]
  | .write d e | .store d _ e | .transfer d e | .depend d e | .install d e | .unpin d e => [d, e]
  | .rmw d _ _ os => d :: os
  | .cas d _ _ _ e n => [d, e, n]
  | .split d rs => d :: rs.flatten
  | .mutex o => o.opds

/-- The names that an activation reads for its unit and its ends. -/
def ScopeDecl.reads (d : ScopeDecl) : List Opd :=
  (d.unit.elim [] fun u => [u.prov, u.owner]) ++ d.ends.map fun e => match e.2 with | .release o | .endV o => o

/-- The operands that a plan reads at the position `i`. -/
def Plan.readsAt {Θ : Contracts} {X : Type} (D : Plan Θ X) (i : Nat) : List Opd := match D.sub i with
  | some (.op h _ _ _) => h.reads
  | some (.cond t _ _) => [t]
  | some (.exit _ (some o)) | some (.intro _ o) => [o]
  | some (.register a _) => a.prep.map (·.2) ++ a.region.reads
  | some (.scope d _) => d.reads
  | _ => []

/-- The name that an operand reads. -/
def Opd.name : Opd → Option Nat
  | .var x | .nth x _ => some x
  | .lit _ => none

/-- The names that a plan reads (B3.6.1), at any of its positions. -/
def Plan.names {Θ : Contracts} {X : Type} (D : Plan Θ X) : List Nat :=
  (List.range D.skel.size).flatMap fun i => (D.readsAt i).filterMap Opd.name

/-- The keys of the values that a plan reads: its names, and the internal ones. -/
def Plan.Read {Θ : Contracts} {X : Type} (D : Plan Θ X) (k : NKey) : Prop := ∀ x, k = nVar x → x ∈ D.names

theorem Plan.read_opd {Θ : Contracts} {X : Type} {D p : Plan Θ X} {i : Nat} (h : D.sub i = some p) {o : Opd} (ho : o ∈ D.readsAt i) :
    o.In D.Read := by
  cases o with
  | var x =>
    rintro y e
    have : x = y := by simpa [nVar] using e
    subst this
    refine List.mem_flatMap.2 ⟨i, List.mem_range.2 ?_, List.mem_filterMap.2 ⟨_, ho, rfl⟩⟩
    have := Plan.sub_size h; have := p.skel.size_pos; omega
  | _ => trivial

section
variable {Θ : Contracts} (Γ : Decls) (G : Rules) (D : Plan Θ Empty)

/-- The control `q` in the state `st` is at the node `n`, with the names `ρ`, the values `val` and the truths `t`. -/
structure Track (ρ : Naming) (val : NKey → Option LVal) (n : Node) (q : Ctl Θ Empty) (st : Shared) (t : Atom → Bool) : Prop where
  rep : Rep Γ D.skel Θ G D.Read ρ val st t
  env : Gives q.env val
  pay : val nPay = q.pay
  at_ : At D n q
  joined : ∀ m ∈ paired n q, Joined ρ val m
  ended : ∀ k o, G.ended k = true → ρ.pin k = some o → Θ.ks.toK.ExternalDone o
  caller : t .caller = true → 2 ≤ (st.S.stk 0).length

end

section
variable {Θ : Contracts} {Γ : Decls} {G : Rules} {D : Plan Θ Empty} {ρ : Naming} {val : NKey → Option LVal} {n : Node} {q q' : Ctl Θ Empty}
  {st : Shared} {t : Atom → Bool}

/-- Bindings on a represented point (B1.1.4). -/
theorem Rep.rebinds {K : Skel} {N : NKey → Prop} (h : Rep Γ K Θ G N ρ val st t) (hl : ∀ a p, val (nLit a p) = some (.desig a p))
    {l : List (NKey × Origin)} (hN : ∀ p ∈ l, p.2.In N) : Rep Γ K Θ G N ρ (rebound val l) st ((rebinds Γ K G l).tick t) ∧
      (rebinds Γ K G l).tick t .caller = t .caller := by
  obtain ⟨h₁, h₂⟩ := h.keys.rebinds hl hN
  exact ⟨{ h with
    keys := h₁
    roles := fun f hf => by rw [h₂ f (by cases f <;> first | rfl | exact hf.elim)]; exact h.roles f hf
    due := fun l i v h₃ h₄ h₅ => by rw [h₂ _ rfl]; exact h.due l i v h₃ h₄ h₅ }, h₂ _ rfl⟩

/-- A join is a block or a loop: the position of no unit (B3.2.1). -/
theorem join_at {j : Nat} (h : At D n q) (hj : Decls.join D.skel n = some j) :
    j < D.skel.size ∧ madeAt Γ D.skel j = (Γ.common j).length ∧ j ∉ unitSites D.skel := by
  have key : ((∃ ℓ x p, D.skel.sub j = some (.block ℓ x p)) ∨ ∃ p, D.skel.sub j = some (.loop p)) → j < D.skel.size ∧
      madeAt Γ D.skel j = (Γ.common j).length ∧ j ∉ unitSites D.skel := by
    rintro (⟨ℓ, x, p, hs⟩ | ⟨p, hs⟩)
    all_goals
      refine ⟨by have := Skel.sub_le hs; simp only [Skel.size] at this; omega, by unfold madeAt; rw [hs], fun hu => ?_⟩
      obtain ⟨d, u, h₁, -⟩ := mem_unitSites.1 hu
      unfold Skel.declAt at h₁; rw [hs] at h₁; cases h₁
  refine key ?_
  obtain ⟨s, ks⟩ := n
  obtain ⟨hc, hk⟩ := h
  simp only at hc hk
  unfold Decls.join at hj
  simp only at hj
  split at hj
  · split at hj
    · rename_i hs
      split at hj
      · cases hj; exact .inl ⟨_, _, _, hs⟩
      · cases hj
    · cases hj
  · rename_i i k
    cases hj
    generalize q.kont = K at hk
    cases hk with | block hi _ => exact .inl ⟨_, _, _, by rw [D.sub_skel, hi]; rfl⟩
  · rename_i i k
    cases hj
    generalize q.kont = K at hk
    cases hk with | loop hi _ => exact .inr ⟨_, by rw [D.sub_skel, hi]; rfl⟩
  · split at hj
    · rename_i hs; cases hj; exact .inr ⟨_, hs⟩
    · cases hj
  · cases hj

/-- **The arrival of an edge** (B3.2.1, B3.5.6): after its bindings, the names of the common positions of a join. -/
theorem Rep.arrive {val' : NKey → Option LVal} (hat : At D n q) (h : Rep Γ D.skel Θ G D.Read ρ val' st ((binding Γ D.skel G n).tick t))
    (ho : ∀ c ∈ rejoined Γ D.skel G n, c.2.True t) : ∃ ρ', Rep Γ D.skel Θ G D.Read ρ' val' st ((arriving Γ D.skel G n).tick t) ∧
      KeepsUnits D.skel ρ ρ' ∧ ρ'.pin = ρ.pin ∧ (arriving Γ D.skel G n).tick t .caller = (binding Γ D.skel G n).tick t .caller := by
  have same : ∀ {E : Eff}, E = binding Γ D.skel G n → ∃ ρ', Rep Γ D.skel Θ G D.Read ρ' val' st (E.tick t) ∧ KeepsUnits D.skel ρ ρ' ∧ ρ'.pin = ρ.pin ∧
      E.tick t .caller = (binding Γ D.skel G n).tick t .caller := fun e => ⟨ρ, e ▸ h, .refl ρ, rfl, by rw [e]⟩
  unfold arriving
  cases hj : Decls.join D.skel n with
  | none => exact same rfl
  | some j =>
    simp only
    split
    · exact same rfl
    · rename_i hc
      obtain ⟨hlt, hm, hnu⟩ := join_at (Γ := Γ) hat hj
      unfold rejoined at ho
      rw [hj] at ho
      simp only [hc, ite_false, List.mem_singleton, forall_eq] at ho
      have ho := Query.true_subst.1 ho
      rw [Eff.tick_next]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := follows_merging h hlt hm fun c hc' hact => by
        have := Query.true_all.1 ho c hc'
        rw [Query.true_imp, Query.true_fact] at this; exact this hact
      refine ⟨_, ⟨h₁.names, h₁.roles, h₂, h.solo, h.inv, h.lib, h.valid, fun l i v g₁ g₂ g₃ => by rw [h₃]; exact h.due l i v g₁ g₂ g₃⟩,
        fun u hu => ⟨rfl, fun k hk => ?_⟩, rfl, h₄⟩
      obtain ⟨-, r, g₁, g₂⟩ := (merged_aut h).1 hk
      rcases becomes_inv g₁ with ⟨e, -⟩ | ⟨-, e, -⟩
      · exact absurd ((Nat.succ.inj e) ▸ hu) hnu
      · rw [e]; exact g₂

/-! ## The local steps -/

theorem Joined.congr {val' : NKey → Option LVal} {m : Pair Θ Empty} (h : Joined ρ val m)
    (hc : ∀ r ∈ m.frm.acts, ∀ x, val' (nCap r x) = val (nCap r x)) (hk : val' (nKept m.frm.pos) = val (nKept m.frm.pos)) : Joined ρ val' m :=
  ⟨h.unit, fun c hc' => ⟨(h.caps c hc').1, (h.caps c hc').2.1, fun x v e => by rw [hc c.1 (h.caps c hc').1]; exact (h.caps c hc').2.2 x v e⟩, fun v hv => by rw [hk]; exact h.kept v hv⟩

theorem Joined.keeps {K : Skel} {s : S3} {ρ' : Naming} (hn : Names Γ K Θ G ρ s) (hku : KeepsUnits K ρ ρ') {m : Pair Θ Empty}
    (h : Joined ρ val m) : Joined ρ' val m := by
  refine ⟨fun u hu => ?_, h.caps, h.kept⟩
  obtain ⟨h₁, h₂⟩ := h.unit u hu
  have hs := shape_unit (hn.unit _ _ h₁).1
  exact ⟨(hku _ hs).1.trans h₁, fun k hk => h₂ k ((hku _ hs).2 k hk)⟩

theorem rebound_other {l : List (NKey × Origin)} {k : NKey} (h : k ∉ l.map (·.1)) : rebound val l k = val k := by
  unfold rebound; rw [pick_lasts_none h]

/-- The edge of a local step: its bindings, then its arrival. -/
theorem Track.arrive (hT : Track Γ G D ρ val n q st t) {e : Issue × Node} (he : edgeEff Γ D.skel G D.headAt n e.1 = arriving Γ D.skel G n)
    {val₁ : NKey → Option LVal} (h₁ : Rep Γ D.skel Θ G D.Read ρ val₁ st ((binding Γ D.skel G n).tick t))
    (hc : (binding Γ D.skel G n).tick t .caller = t .caller) (ho : ∀ c ∈ rejoined Γ D.skel G n, c.2.True t) (hat : At D e.2 q')
    (henv : Gives q'.env val₁) (hpay : val₁ nPay = q'.pay) (hj : ∀ m ∈ paired e.2 q', Joined ρ val₁ m) :
    ∃ ρ', Track Γ G D ρ' val₁ e.2 q' st ((edgeEff Γ D.skel G D.headAt n e.1).tick t) := by
  obtain ⟨ρ', h₂, h₃, h₄, h₅⟩ := h₁.arrive hT.at_ ho
  rw [he]
  exact ⟨ρ', h₂, henv, hpay, hat, fun m hm => (hj m hm).keeps h₁.names h₃, fun k o hk hp => hT.ended k o hk (h₄ ▸ hp), fun h => hT.caller (hc ▸ h₅ ▸ h)⟩

theorem mem_rejoined {c : Obl} (h : c ∈ rejoined Γ D.skel G n) : c ∈ D.obls Γ G n := by
  simp only [Plan.obls, oblsAt, List.cons_append, List.mem_cons, List.mem_append]
  exact .inr (.inl (.inr h))

theorem mem_shaped {c : Obl} (h : c ∈ shaped Γ D.skel G D.testAt n) : c ∈ D.obls Γ G n := by
  simp only [Plan.obls, oblsAt, List.cons_append, List.mem_cons, List.mem_append]
  exact .inr (.inl (.inl h))

theorem single_of (h : ∀ c ∈ D.obls Γ G n, c.2.True t) : n.Single :=
  Query.true_when.1 (h (.fresh, .when n.Single) (by unfold Plan.obls oblsAt; exact List.mem_cons_self))

theorem capture_vals {env : Env} : ∀ {l : List (Nat × Opd)} {vs : List (Nat × LVal)}, capture env l = some vs →
    Along (fun p v => v.1 = p.1 ∧ p.2.eval env = some v.2) l vs
  | [], _, h => by cases h; exact .nil
  | (x, o) :: l, vs, h => by
    simp only [capture, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, h₁, ws, h₂, rfl⟩ := h
    exact .cons ⟨rfl, h₁⟩ (capture_vals h₂)

theorem pick_cons {κ A : Type} [DecidableEq κ] {k : κ} {p : κ × A} {l : List (κ × A)} :
    pick (p :: l) k = if p.1 = k then some p.2 else pick l k := by
  unfold pick; rw [List.find?_cons]; by_cases h : p.1 = k <;> simp [h]

theorem pick_lasts_append {κ A : Type} [DecidableEq κ] {k : κ} {l₂ : List (κ × A)} : ∀ {l₁ : List (κ × A)},
    pick (lasts (l₁ ++ l₂)) k = match pick (lasts l₂) k with | some a => some a | none => pick (lasts l₁) k
  | [] => by show pick (lasts l₂) k = _; cases pick (lasts l₂) k <;> rfl
  | p :: l₁ => by
    have ih := pick_lasts_append (k := k) (l₂ := l₂) (l₁ := l₁)
    rw [List.cons_append, lasts_cons, lasts_cons, List.any_append]
    by_cases h₁ : (l₁.any fun q => decide (q.1 = p.1)) = true
    · rw [ite_eq_left (by rw [h₁, Bool.true_or]), ite_eq_left h₁]; exact ih
    · rw [ite_eq_right h₁]
      by_cases h₂ : (l₂.any fun q => decide (q.1 = p.1)) = true
      · rw [ite_eq_left (by rw [h₂, Bool.or_true]), ih, pick_cons]
        by_cases hk : p.1 = k
        · obtain ⟨q, hq, e⟩ := List.any_eq_true.1 h₂
          obtain ⟨r, hr, e'⟩ := lasts_key (List.mem_map.2 ⟨q, hq, of_decide_eq_true e⟩)
          have := pick_lasts hr; rw [e', hk] at this; rw [this]
        · rw [ite_eq_right hk]
      · rw [ite_eq_right (by simp only [Bool.or_eq_true, not_or]; exact ⟨h₁, h₂⟩), pick_cons, pick_cons]
        by_cases hk : p.1 = k
        · have hn : pick (lasts l₂) k = none := pick_lasts_none fun hm => h₂ (by
            obtain ⟨q, hq, e⟩ := List.mem_map.1 hm; exact List.any_eq_true.2 ⟨q, hq, decide_eq_true (e.trans hk.symm)⟩)
          rw [hn, ite_eq_left hk, ite_eq_left hk]
        · rw [ite_eq_right hk, ite_eq_right hk]; exact ih

/-- Bindings whose value is a function of their key. -/
theorem pick_lasts_fun {κ κ' A B : Type} [DecidableEq κ] [DecidableEq κ'] {h : κ → κ'} (hi : ∀ a b, h a = h b → a = b) {g : κ → B} {l : List (κ × A)} {y : κ} :
    (y ∈ l.map (·.1) → pick (lasts (l.map fun p => (h p.1, g p.1))) (h y) = some (g y)) ∧
      (y ∉ l.map (·.1) → pick (lasts (l.map fun p => (h p.1, g p.1))) (h y) = none) := by
  constructor
  · intro hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    obtain ⟨q, hq, e⟩ := lasts_key (List.mem_map.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, rfl⟩ : h p.1 ∈ (l.map fun p => (h p.1, g p.1)).map (·.1))
    have := pick_lasts hq
    rw [e] at this
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 (lasts_sub hq)
    rw [this, hi _ _ e]
  · intro hy
    refine pick_lasts_none fun hm => hy ?_
    obtain ⟨_, h₁, e⟩ := List.mem_map.1 hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h₁
    exact List.mem_map.2 ⟨p, hp, hi _ _ e⟩

/-- The value captured for a name is that of the last operand prepared for it (B2.7.1). -/
theorem captured_last {env : Env} {ps : List (Nat × Opd)} {vs : List (Nat × LVal)} (h : Along (fun p v => v.1 = p.1 ∧ p.2.eval env = some v.2) ps vs)
    {x : Nat} {v : LVal} (hv : pick (lasts vs) x = some v) : ∃ o, pick (lasts ps) x = some o ∧ o.eval env = some v := by
  have hany : ∀ {ps : List (Nat × Opd)} {vs : List (Nat × LVal)}, Along (fun p v => v.1 = p.1 ∧ p.2.eval env = some v.2) ps vs → ∀ y,
      (ps.any fun q => decide (q.1 = y)) = vs.any fun q => decide (q.1 = y) := fun h y => by
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.any_cons, ih, h.1]
  induction h with
  | nil => cases hv
  | @cons p w ps vs h hr ih =>
    rw [lasts_cons, hany hr, ← h.1]
    rw [lasts_cons] at hv
    split at hv
    · rename_i hc; rw [ite_eq_left hc]; exact ih hv
    · rename_i hc
      rw [ite_eq_right hc]
      by_cases hx : w.1 = x
      · refine ⟨p.2, by simp [pick, ← h.1, hx], ?_⟩
        simp only [pick, List.find?_cons, hx, decide_true, Option.map_some] at hv
        exact h.2.trans hv
      · have hx' : p.1 ≠ x := h.1 ▸ hx
        simp only [pick, List.find?_cons, hx, decide_false] at hv
        simp only [pick, List.find?_cons, hx', decide_false]; exact ih hv

theorem Along.names {env : Env} {ps : List (Nat × Opd)} {vs : List (Nat × LVal)} (h : Along (fun p v => v.1 = p.1 ∧ p.2.eval env = some v.2) ps vs) :
    vs.map (·.1) = ps.map (·.1) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, ih, h.1]

/-- **A local step keeps the representation** along its edge (B3.6.4): the truths after it are those that the announced effect of the
edge gives. -/
theorem Track.tau (hT : Track Γ G D ρ val n q st t) (ho : ∀ c ∈ D.obls Γ G n, c.2.True t) (hs : SitesC q.kont q.cur)
    (hsucc : ∀ e ∈ D.skel.succ n, e.2.Single) (ht : tauStep q = some q') :
    ∃ e ∈ D.skel.succ n, ∃ ρ' val', Track Γ G D ρ' val' e.2 q' st ((edgeEff Γ D.skel G D.headAt n e.1).tick t) := by
  obtain ⟨e, he, hat, -⟩ := hT.at_.tau ht hs
  have hsg := hsucc e he
  have hsn := single_of ho
  refine ⟨e, he, ?_⟩
  have hrj : ∀ c ∈ rejoined Γ D.skel G n, c.2.True t := fun c hc => ho c (mem_rejoined hc)
  -- a step that binds nothing
  have plain : edgeEff Γ D.skel G D.headAt n e.1 = arriving Γ D.skel G n → binding Γ D.skel G n = {} → q'.env = q.env → q'.pay = q.pay →
      (∀ m ∈ paired e.2 q', Joined ρ val m) → ∃ ρ' val', Track Γ G D ρ' val' e.2 q' st ((edgeEff Γ D.skel G D.headAt n e.1).tick t) := by
    intro h₁ h₂ h₃ h₄ h₅
    obtain ⟨ρ', h⟩ := hT.arrive h₁ (val₁ := val) (by rw [h₂, Eff.tick_none]; exact hT.rep) (by rw [h₂, Eff.tick_none]) hrj hat (h₃ ▸ hT.env) (h₄ ▸ hT.pay) h₅
    exact ⟨ρ', val, h⟩
  -- a step that binds `l`
  have through : ∀ (l : List (NKey × Origin)), edgeEff Γ D.skel G D.headAt n e.1 = arriving Γ D.skel G n → binding Γ D.skel G n = Ern.ControlFlow.rebinds Γ D.skel G l →
      (∀ p ∈ l, p.2.In D.Read) → (∀ x, rebound val l (nVar x) = q'.env x) → (∀ a p, nLit a p ∉ l.map (·.1)) → rebound val l nPay = q'.pay →
      (∀ m ∈ paired e.2 q', Joined ρ (rebound val l) m) → ∃ ρ' val', Track Γ G D ρ' val' e.2 q' st ((edgeEff Γ D.skel G D.headAt n e.1).tick t) := by
    intro l h₁ h₂ h₃ h₄ h₅ h₆ h₇
    obtain ⟨g₁, g₂⟩ := hT.rep.rebinds hT.env.2 h₃
    obtain ⟨ρ', h⟩ := hT.arrive h₁ (by rw [h₂]; exact g₁) (by rw [h₂]; exact g₂) hrj hat
      ⟨h₄, fun a p => by rw [rebound_other (h₅ a p)]; exact hT.env.2 a p⟩ h₆ h₇
    exact ⟨ρ', _, h⟩
  -- the start of a closing
  have closes : ∀ {F : Frm} {A : Activation Θ Empty} {w : Option Way} {k : List SKont} {K : List (Kont Θ Empty)}, FrmAt D F A →
      (∀ m ∈ ({ frm := F, act := A } : Pair Θ Empty) :: pairK k K, Joined ρ val m) →
      ∀ m ∈ ({ frm := F, act := A, caps := todos (D.skel.agenda F w) (A.agenda w) } : Pair Θ Empty) :: pairK k K, Joined ρ val m := by
    intro F A w k K hF h m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · have := h _ List.mem_cons_self
      exact ⟨this.unit, fun c hc => this.caps c (todos_agenda hF w c hc), nofun⟩
    · exact h m (List.mem_cons_of_mem _ hm)
  have hm := tau_move ht
  obtain ⟨s, ks⟩ := n
  obtain ⟨hc, hk⟩ := hT.at_
  simp only at hc hk
  generalize tauEvent q = ev at hm
  cases hm with
  | op | created | fin | epilogue | status | quit | complete | free | call | deliver | back | launch | ended =>
    obtain ⟨hu, ⟨d, p, hc, -⟩ | ⟨_, _, _, _, h', -⟩⟩ := tauStep_iff.1 ht
    · first | (cases hc; done) | exact hu.elim
    · first | (cases h'; done) | exact hu.elim | simp [tauCur, *] at h'
  | next =>
    cases hk with | @seq i p q _ _ hi hk =>
    cases hc with | run hc =>
    cases hc.done
    simp only [Skel.succ, List.mem_singleton] at he; subst he
    exact plain rfl rfl rfl rfl fun m hm => hT.joined m (by simpa [paired, pairK] using hm)
  | again =>
    cases hk with | @loop i p _ _ hi hk =>
    cases hc with | run hc =>
    cases hc.done
    simp only [Skel.succ, List.mem_singleton] at he; subst he
    exact plain rfl rfl rfl rfl fun m hm => hT.joined m (by simpa [paired, pairK] using hm)
  | blockEnd =>
    cases hk with | @block i ℓ x p _ _ hi hk =>
    cases hc with | run hc =>
    cases hc.done
    simp only [Skel.succ, List.mem_singleton] at he; subst he
    exact plain rfl rfl rfl rfl fun m hm => hT.joined m (by simpa [paired, pairK] using hm)
  | seq =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    obtain ⟨a, b, rfl, rfl, rfl⟩ := Plan.placed_inv hr hp
    simp only [Skel.succ, hi', Plan.skel, List.mem_singleton] at he; subst he
    exact plain (by simp only [edgeEff, hi', Plan.skel]) (by simp only [binding, hi', Plan.skel]) rfl rfl fun m hm => hT.joined m (by simpa [paired, pairK] using hm)
  | edge =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    obtain ⟨hv, rfl⟩ := Plan.placed_inv hr hp
    simp only [Skel.succ, hi', Plan.skel, List.mem_singleton] at he; subst he
    exact plain (by simp only [edgeEff, hi', Plan.skel]) (by simp only [binding, hi', Plan.skel]) rfl rfl fun m hm => hT.joined m (by simpa [paired, pairK] using hm)
  | loop =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    obtain ⟨a, rfl, rfl⟩ := Plan.placed_inv hr hp
    simp only [Skel.succ, hi', Plan.skel, List.mem_singleton] at he; subst he
    exact plain (by simp only [edgeEff, hi', Plan.skel]) (by simp only [binding, hi', Plan.skel]) rfl rfl fun m hm => hT.joined m (by simpa [paired, pairK] using hm)
  | block =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    obtain ⟨a, rfl, rfl⟩ := Plan.placed_inv hr hp
    simp only [Skel.succ, hi', Plan.skel, List.mem_singleton] at he; subst he
    exact plain (by simp only [edgeEff, hi', Plan.skel]) (by simp only [binding, hi', Plan.skel]) rfl rfl fun m hm => hT.joined m (by simpa [paired, pairK] using hm)
  | cond =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    obtain ⟨a, b, rfl, rfl, rfl⟩ := Plan.placed_inv hr hp
    refine plain (by simp only [edgeEff, hi', Plan.skel]) (by simp only [binding, hi', Plan.skel]) rfl rfl fun m hm => ?_
    simp only [Skel.succ, hi', Plan.skel, List.mem_cons, List.not_mem_nil, or_false] at he
    refine hT.joined m ?_
    rcases he with rfl | rfl <;> simpa [paired, pairK] using hm
  | passSeq =>
    cases hk with | seq hi hk =>
    cases hc
    simp only [Skel.succ, List.mem_singleton] at he; subst he
    exact plain rfl rfl rfl rfl fun m hm => hT.joined m (by simpa [paired, pairK] using hm)
  | passLoop =>
    cases hk with | loop hi hk =>
    cases hc
    simp only [Skel.succ, List.mem_singleton] at he; subst he
    exact plain rfl rfl rfl rfl fun m hm => hT.joined m (by simpa [paired, pairK] using hm)
  | passBlock _ hℓ =>
    cases hk with | block hi hk =>
    cases hc
    simp only [Skel.succ, D.sub_skel, hi, Option.map_some, Plan.skel, List.mem_singleton] at he; subst he
    refine plain rfl ?_ rfl rfl fun m hm => hT.joined m (by simpa [paired, pairK] using hm)
    simp only [binding, D.sub_skel, hi, Option.map_some, Plan.skel]
    split <;> first | rfl | (rename_i h; cases h; exact ite_eq_right hℓ)
  | bodyEnd =>
    cases hk with | scope hF hk =>
    cases hc with | run hc =>
    cases hc.done
    simp only [Skel.succ, List.mem_singleton] at he; subst he
    exact plain rfl rfl rfl rfl (closes hF hT.joined)
  | bodyLeft =>
    cases hk with | scope hF hk =>
    cases hc
    simp only [Skel.succ, List.mem_singleton] at he; subst he
    exact plain rfl rfl rfl rfl (closes hF hT.joined)
  | @enter ph env pay d pl k nx =>
    -- a new activation holds nothing
    have new : ∀ {i : Nat} {m : Pair Θ Empty}, m = { frm := ⟨i, [], [], false⟩, act := ⟨nx, d, none, [], []⟩ } → Joined ρ val m := by
      rintro i m rfl; exact ⟨nofun, nofun, nofun⟩
    have opens : ∀ {i : Nat}, e = (.tau, ⟨.opening i, ks⟩) → edgeEff Γ D.skel G D.headAt ⟨s, ks⟩ e.1 = arriving Γ D.skel G ⟨s, ks⟩ → binding Γ D.skel G ⟨s, ks⟩ = {} →
        ∃ ρ' val', Track Γ G D ρ' val' e.2 ⟨ph, env, pay, .opening ⟨nx, d, none, [], []⟩ pl, k, nx + 1⟩ st
          ((edgeEff Γ D.skel G D.headAt ⟨s, ks⟩ e.1).tick t) := by
      intro i h₀ h₁ h₂
      obtain ⟨ρ', h⟩ := hT.arrive h₁ (val₁ := val) (by rw [h₂, Eff.tick_none]; exact hT.rep) (by rw [h₂, Eff.tick_none]) hrj hat hT.env hT.pay
        fun m hm => by
          subst h₀
          rcases List.mem_append.1 hm with hm | hm
          · simp only [pairC, List.mem_singleton] at hm; exact new hm
          · exact hT.joined m (List.mem_append_right _ hm)
      exact ⟨ρ', val, h⟩
    cases hc with
    | run hc =>
      obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
      obtain ⟨a, rfl, rfl⟩ := Plan.placed_inv hr hp
      simp only [Skel.succ, hi', Plan.skel, List.mem_singleton] at he
      exact opens he (by simp only [edgeEff, hi', Plan.skel]) (by simp only [binding, hi', Plan.skel])
    | @launch r a b w hr hw =>
      simp only [Skel.succ, List.mem_singleton] at he
      exact opens he rfl rfl
  | @opened _ _ _ A _ _ _ _ hu =>
    cases hc with | @opening i _ p hF hi =>
    simp only [Skel.succ, hF.decl, hu, Option.isNone_none, ite_true, List.mem_singleton] at he; subst he
    have heff : edgeEff Γ D.skel G D.headAt ⟨.opening i, ks⟩ .tau = {} := by
      simp only [edgeEff, hF.decl, Option.bind_some, hu]
    rw [heff, Eff.tick_none]
    refine ⟨ρ, val, hT.rep, hT.env, hT.pay, hat, fun m hm => ?_, hT.ended, hT.caller⟩
    simp only [paired, pairC_run, List.nil_append, pairK, List.mem_cons] at hm
    rcases hm with rfl | hm
    · refine ⟨fun u h => ?_, fun c h => absurd (show c ∈ List.zip [] A.acts from h) (by simp), nofun⟩
      have h₁ := hF.made; rw [show A.unit = some u from h] at h₁; cases h₁
    · exact hT.joined m (List.mem_append_right _ hm)
  | @exit ph env pay w o v k nx _ ho₁ ho₂ =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    cases Plan.placed_inv hr hp
    simp only [Skel.succ, hi', Plan.skel, List.mem_singleton] at he; subst he
    -- the payload of a transfer
    have pays : ∀ {og : Origin}, og.In D.Read → og.value val = v → binding Γ D.skel G ⟨.run i, ks⟩ = rebinds Γ D.skel G [(nPay, og)] →
        ∃ ρ' val', Track Γ G D ρ' val' (⟨.leave w, ks⟩ : Node) ⟨ph, env, v, .leave w, k, nx⟩ st ((edgeEff Γ D.skel G D.headAt ⟨.run i, ks⟩ .tau).tick t) := by
      intro og h₁ h₂ h₃
      obtain ⟨g₁, g₂⟩ := hT.rep.rebinds hT.env.2 (l := [(nPay, og)]) (by simpa using h₁)
      have hv : ∀ k, k ≠ nPay → rebound val [(nPay, og)] k = val k := fun k hk => rebound_other (by simpa using hk)
      obtain ⟨ρ', h⟩ := hT.arrive (e := (.tau, ⟨.leave w, ks⟩)) (by simp only [edgeEff, hi', Plan.skel]) (by rw [h₃]; exact g₁) (by rw [h₃]; exact g₂) hrj hat
        ⟨fun x => by rw [hv _ (by simp [nVar, nPay])]; exact hT.env.1 x, fun a p => by rw [hv _ (by simp [nLit, nPay])]; exact hT.env.2 a p⟩
        (by rw [← h₂]; simp [rebound, lasts, pick]) fun m hm => (hT.joined m (by simpa [paired] using hm)).congr
          (fun r _ x => hv _ (by simp [nCap, nPay])) (hv _ (by simp [nKept, nPay]))
      exact ⟨ρ', _, h⟩
    cases o with
    | none => exact pays (og := .none) trivial (ho₂ rfl).symm (by simp only [binding, hi', Plan.skel])
    | some o =>
      exact pays (og := .opd o) (Plan.read_opd hi (by simp [Plan.readsAt, hi])) ((hT.env.eval o).trans (ho₁ o rfl).1) (by simp only [binding, hi', Plan.skel])
  | @land ph env pay w ℓ x k nx _ hℓ =>
    cases hk with | @block i _ _ p ks _ hi hk =>
    cases hc
    have hi' : D.skel.sub i = some (.block ℓ x p.skel) := by rw [D.sub_skel, hi]; rfl
    simp only [Skel.succ, hi', List.mem_singleton] at he; subst he
    have hbs : ∀ {l : List (NKey × Origin)}, (∀ p ∈ l, p.1 = nPay ∨ ∃ y, p.1 = nVar y) → ∀ m ∈ pairK ks k, Joined ρ (rebound val l) m := by
      intro l hl m hm
      refine (hT.joined m (by simpa [paired, pairK] using hm)).congr (fun r _ y => rebound_other fun h => ?_) (rebound_other fun h => ?_)
      all_goals
        obtain ⟨p, hp, e⟩ := List.mem_map.1 h
        rcases hl p hp with h | ⟨y, h⟩ <;> rw [h] at e <;> simp [nPay, nVar, nCap, nKept] at e
    cases x with
    | none =>
      refine through [(nPay, .none)] rfl (by simp only [binding, hi', hℓ, ite_true]) (by simp [Origin.In]) (fun y => ?_) (by simp [nLit, nPay]) (by simp [rebound, lasts, pick, Origin.value])
        fun m hm => hbs (by simp) m (by simpa [paired] using hm)
      rw [rebound_other (by simp [nVar, nPay])]; exact hT.env.1 y
    | some x =>
      have hsh : t (.bound nPay) = true := by
        have := ho (.form, _) (mem_shaped (by simp only [shaped, hi', hℓ, ite_true]; exact List.mem_singleton_self _))
        exact Query.true_fact.1 this
      obtain ⟨v, hv⟩ := hT.rep.keys.bound _ hsh
      have hp : pay = some v := hT.pay.symm.trans hv
      refine through [(nVar x, .key nPay), (nPay, .none)] rfl (by simp only [binding, hi', hℓ, ite_true])
        (by simp [Origin.In, Plan.Read, nVar, nPay]) (fun y => ?_) (by simp [nLit, nPay, nVar]) (by simp [rebound, lasts, pick, Origin.value, nVar, nPay])
        fun m hm => hbs (fun p hp => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact .inr ⟨x, rfl⟩
          · exact .inl rfl) m (by simpa [paired] using hm)
      show rebound val _ (nVar y) = bind env (some x) pay y
      rw [hp, bind_at]
      by_cases hy : y = x
      · subst hy; simp [rebound, lasts, pick, Origin.value, nVar, nPay]; exact hv
      · rw [rebound_other (by simp [nVar, nPay, hy]), ite_eq_right hy]; exact hT.env.1 y
  | @intro ph env pay x o v k k' nx _ hv hl =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    cases Plan.placed_inv hr hp
    simp only [Skel.succ, hi', Plan.skel] at he
    split at he
    · rename_i k₁ hk₁
      cases List.mem_singleton.1 he
      obtain ⟨L₁, F, A, L₂, F', e₁, e₂, -, e₄⟩ := pairK_onLex hk hk₁ hl
      cases e₂
      have hkeep : ∀ {k}, k ≠ nVar x → rebound val [(nVar x, .opd o)] k = val k := fun h => rebound_other (by simpa using h)
      refine through [(nVar x, .opd o)] (by simp only [edgeEff, hi', Plan.skel]) (by simp only [binding, hi', Plan.skel])
        (by simpa [Origin.In] using Plan.read_opd hi (by simp [Plan.readsAt, hi])) (fun y => ?_) (by simp [nLit, nVar]) ((hkeep (by simp [nVar, nPay])).trans hT.pay) fun m hm => ?_
      · show _ = bind env (some x) (some v) y
        rw [bind_at]
        by_cases hy : y = x
        · subst hy; simp [rebound, lasts, pick, Origin.value]; exact (hT.env.eval o).trans hv
        · rw [hkeep (by simp [nVar, hy]), ite_eq_right hy]; exact hT.env.1 y
      · have hm : m ∈ pairK k₁ k' := by simpa [paired] using hm
        have old : ∀ m ∈ pairK ks k, Joined ρ (rebound val [(nVar x, .opd o)]) m := fun m hm =>
          (hT.joined m (by simpa [paired] using hm)).congr (fun r _ y => hkeep (by simp [nCap, nVar])) (hkeep (by simp [nKept, nVar]))
        rw [e₁] at old
        rw [e₄] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact old m (List.mem_append_left _ hm)
        · rcases List.mem_cons.1 hm with rfl | hm
          · have := old _ (List.mem_append_right _ List.mem_cons_self); exact ⟨this.unit, this.caps, nofun⟩
          · exact old m (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    · cases he
  | @register ph env pay a pl vs A₀ k k' nx _ hcap _ hl =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    cases Plan.placed_inv hr hp
    simp only [Skel.succ, hi', Plan.skel] at he
    split at he
    · rename_i k₁ hk₁
      cases List.mem_singleton.1 he
      obtain ⟨L₁, F, A, L₂, F', e₁, e₂, -, e₄⟩ := pairK_onLex hk hk₁ hl
      have hF' : i ∉ F.acts ∧ F' = { F with acts := i :: F.acts } := by
        unfold Skel.enlist at e₂; split at e₂
        · cases e₂
        · rename_i h; cases e₂; exact ⟨h, rfl⟩
      obtain ⟨hnF, rfl⟩ := hF'
      let l : List (NKey × Origin) := a.prep.map fun p => (nCap i p.1, .opd p.2)
      have hkeep : ∀ {k}, (∀ x, k ≠ nCap i x) → rebound val l k = val k := fun {k} h => rebound_other fun hm => by
        obtain ⟨_, hp, rfl⟩ := List.mem_map.1 hm
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hp; exact h _ rfl
      -- the site is that of no other registration
      have hfr : ((L₁ ++ ({ frm := { F with acts := i :: F.acts }, act := Activation.enroll ⟨a, vs, pl⟩ A } : Pair Θ Empty) :: L₂).map (·.frm)).flatMap (·.acts) |>.Nodup := by
        have := hsg.2
        rw [← frames_paired hat] at this
        simpa only [paired, pairC_run, List.nil_append, e₄] using this
      have hother : ∀ m ∈ L₁ ++ L₂, i ∉ m.frm.acts := by
        intro m hm hin
        rw [List.map_append, List.flatMap_append, List.map_cons, List.flatMap_cons] at hfr
        have hin' : ∀ {L : List (Pair Θ Empty)}, m ∈ L → i ∈ (L.map (·.frm)).flatMap (·.acts) := fun h =>
          List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨m, h, rfl⟩, hin⟩
        obtain ⟨-, h₂, h₃⟩ := List.nodup_append.1 hfr
        rcases List.mem_append.1 hm with hm | hm
        · exact h₃ i (hin' hm) i (List.mem_append_left _ List.mem_cons_self) rfl
        · exact (List.nodup_append.1 h₂).2.2 i List.mem_cons_self i (hin' hm) rfl
      have old : ∀ m ∈ pairK ks k, (i ∉ m.frm.acts) → Joined ρ (rebound val l) m := fun m hm hn =>
        (hT.joined m (by simpa [paired] using hm)).congr (fun r hr y => hkeep fun x e => hn (by simp only [nCap, Prod.mk.injEq, true_and] at e; exact e.1 ▸ hr))
          (hkeep (by simp [nKept, nCap]))
      refine through l (by simp only [edgeEff, hi', Plan.skel]) (by simp only [binding, hi', Plan.skel]; rfl) (fun p hp => ?_) (fun y => ?_) (fun a' p' h => ?_)
        ((hkeep (by simp [nCap, nPay])).trans hT.pay) fun m hm => ?_
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
        exact Plan.read_opd hi (by simp only [Plan.readsAt, hi]; exact List.mem_append_left _ (List.mem_map.2 ⟨p', hp', rfl⟩))
      · rw [hkeep (by simp [nVar, nCap])]; exact hT.env.1 y
      · obtain ⟨_, hp, e⟩ := List.mem_map.1 h
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hp; simp [nCap, nLit] at e
      · have hm : m ∈ pairK k₁ k' := by simpa [paired] using hm
        rw [e₄] at hm
        rw [e₁] at old
        rcases List.mem_append.1 hm with hm | hm
        · exact old m (List.mem_append_left _ hm) (hother m (List.mem_append_left _ hm))
        rcases List.mem_cons.1 hm with rfl | hm
        · have h₁ := old _ (List.mem_append_right _ List.mem_cons_self) hnF
          refine ⟨h₁.unit, fun c hc => ?_, nofun⟩
          rcases List.mem_cons.1 hc with rfl | hc
          · have hvs := capture_vals hcap
            refine ⟨List.mem_cons_self, hvs.names, fun x v e => ?_⟩
            obtain ⟨o, h₂, h₃⟩ := captured_last hvs e
            show rebound val l (nCap i x) = some v
            unfold rebound
            rw [lasts_maps (h := nCap i) (f := Origin.opd) (by simp [nCap]), pick_maps (h := nCap i) (f := Origin.opd) (by simp [nCap]), h₂]
            exact (hT.env.eval o).trans h₃
          · have := h₁.caps c hc; exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
        · exact old m (List.mem_append_right _ (List.mem_cons_of_mem _ hm)) (hother m (List.mem_append_right _ hm))
    · cases he
  | @start ph env pay w A a t' k nx =>
    cases hc with | @close _ F _ t₀ _ hF ht' =>
    cases ht' with | @cons _ _ t₀ _ ha ht' =>
    cases ha with | @act r _ hr =>
    simp only [Skel.succ, List.mem_singleton] at he; subst he
    let l : List (NKey × Origin) := a.decl.prep.map (fun p => (nVar p.1, .key (nCap r p.1))) ++ [(nKept F.pos, .key nPay), (nPay, .none)]
    have hold : ∀ m ∈ ({ frm := F, act := A, caps := (r, a) :: todos t₀ t' } : Pair Θ Empty) :: pairK ks k, Joined ρ val m := hT.joined
    have hhead := hold _ List.mem_cons_self
    obtain ⟨-, hnames, hvals⟩ := hhead.caps _ List.mem_cons_self
    have hother : ∀ {k}, (∀ x, k ≠ nVar x) → k ≠ nKept F.pos → k ≠ nPay → rebound val l k = val k := fun {k} h₁ h₂ h₃ => rebound_other fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp; exact h₁ _ rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact h₂ rfl
        · exact h₃ rfl
    have hkp : rebound val l (nKept F.pos) = val nPay := by
      unfold rebound; rw [pick_lasts_append]; simp [lasts, pick, nKept, nPay, Origin.value]
    have hpos : ∀ m ∈ pairK ks k, m.frm.pos ≠ F.pos := by
      have := hsn.1
      rw [← frames_paired hT.at_] at this
      simp only [paired, pairC, List.cons_append, List.nil_append, List.map_cons, List.map_map, List.nodup_cons] at this
      exact fun m hm e => this.1 (List.mem_map.2 ⟨m, hm, e⟩)
    refine through l rfl (by simp only [binding, D.sub_skel, hr, Option.map_some, Plan.skel]; rfl) (fun p hp => ?_) (fun y => ?_) (fun a' p' h => ?_) ?_ fun m hm => ?_
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp; intro x e; simp [nCap, nVar] at e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · intro x e; simp [nPay, nVar] at e
        · trivial
    · show rebound val l (nVar y) = install env a.vals y
      rw [install_last]
      unfold rebound
      rw [pick_lasts_append, show pick (lasts [(nKept F.pos, Origin.key nPay), (nPay, Origin.none)]) (nVar y) = none by simp [lasts, pick, nKept, nPay, nVar]]
      obtain ⟨h₁, h₂⟩ := pick_lasts_fun (h := nVar) (by simp [nVar]) (g := fun x => Origin.key (nCap r x)) (l := a.decl.prep) (y := y)
      by_cases hy : y ∈ a.decl.prep.map (·.1)
      · simp only [h₁ hy, Origin.value]
        obtain ⟨p, hp, e⟩ := lasts_key (hnames ▸ hy)
        have := pick_lasts hp; rw [e] at this
        rw [this, hvals _ _ this]
      · simp only [h₂ hy, pick_lasts_none (hnames ▸ hy)]; exact hT.env.1 y
    · obtain ⟨p, hp, e⟩ := List.mem_map.1 h
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp; simp [nLit, nVar] at e
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [nLit, nPay, nKept] at e
    · unfold rebound; rw [pick_lasts_append]; simp [lasts, pick, nKept, nPay, Origin.value]
    · have hm : m ∈ ({ frm := F, act := A, kept := some pay, caps := todos t₀ t' } : Pair Θ Empty) :: pairK ks k := by simpa [paired, pairK] using hm
      rcases List.mem_cons.1 hm with rfl | hm
      · refine ⟨hhead.unit, fun c hc => ?_, fun v hv => ?_⟩
        · obtain ⟨g₁, g₂, g₃⟩ := hhead.caps c (List.mem_cons_of_mem _ hc)
          exact ⟨g₁, g₂, fun x v e => by rw [hother (by simp [nCap, nVar]) (by simp [nCap, nKept]) (by simp [nCap, nPay])]; exact g₃ x v e⟩
        · cases hv; exact hkp.trans hT.pay
      · exact (hold m (List.mem_cons_of_mem _ hm)).congr (fun r' _ x => hother (by simp [nCap, nVar]) (by simp [nCap, nKept]) (by simp [nCap, nPay]))
          (hother (by simp [nKept, nVar]) (by simp only [nKept, ne_eq, Prod.mk.injEq, true_and, and_true]; exact hpos m hm) (by simp [nKept, nPay]))
  | @finish ph env pay w v A a t' k nx =>
    cases hk with | @closing _ _ F _ r _ t₀ _ ks _ hF hr ht' hk =>
    cases hc with | run hc =>
    cases hc.done
    simp only [Skel.succ, List.mem_singleton] at he; subst he
    have hold : ∀ m ∈ ({ frm := F, act := A, kept := some v, caps := todos t₀ t' } : Pair Θ Empty) :: pairK ks k, Joined ρ val m := fun m hm =>
      hT.joined m (by simpa [paired, pairK] using hm)
    have hhead := hold _ List.mem_cons_self
    let l : List (NKey × Origin) := [(nPay, .key (nKept F.pos)), (nKept F.pos, .none)]
    have hother : ∀ {k}, k ≠ nKept F.pos → k ≠ nPay → rebound val l k = val k := fun h₁ h₂ => rebound_other (by simp [l, h₁, h₂])
    have hpos : ∀ m ∈ pairK ks k, m.frm.pos ≠ F.pos := by
      have := hsn.1
      rw [← frames_paired hT.at_] at this
      simp only [paired, pairC_run, pairK, List.nil_append, List.map_cons, List.map_map, List.nodup_cons] at this
      exact fun m hm e => this.1 (List.mem_map.2 ⟨m, hm, e⟩)
    refine through l rfl rfl (by simp [l, Origin.In, Plan.Read, nKept, nVar]) (fun y => (hother (by simp [nVar, nKept]) (by simp [nVar, nPay])).trans (hT.env.1 y))
      (by simp [l, nLit, nPay, nKept]) ?_ fun m hm => ?_
    · have : rebound val l nPay = val (nKept F.pos) := by simp [l, rebound, lasts, pick, nPay, nKept, Origin.value]
      exact this.trans (hhead.kept v rfl)
    · have hm : m ∈ ({ frm := F, act := A, caps := todos t₀ t' } : Pair Θ Empty) :: pairK ks k := by simpa [paired, pairC] using hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨hhead.unit, fun c hc => let ⟨g₁, g₂, g₃⟩ := hhead.caps c hc; ⟨g₁, g₂, fun x v e => (hother (by simp [nCap, nKept]) (by simp [nCap, nPay])).trans (g₃ x v e)⟩, nofun⟩
      · exact (hold m (List.mem_cons_of_mem _ hm)).congr (fun r' _ x => hother (by simp [nCap, nKept]) (by simp [nCap, nPay]))
          (hother (by simp only [nKept, ne_eq, Prod.mk.injEq, true_and, and_true]; exact hpos m hm) (by simp [nKept, nPay]))
  | @retire ph env pay w A k nx _ hu =>
    cases hc with | @close _ F _ t₀ _ hF ht' =>
    cases ht'
    have hmd : F.made = false := by rw [hF.made, hu]; rfl
    simp only [Skel.succ, hmd, Bool.false_eq_true, ite_false, List.mem_singleton] at he; subst he
    let sel : NKey → Bool := fun k => decide ((k.1 = 0 ∧ (k.2.1 ∈ F.binds ∨ k.2.1 ∈ ((D.skel.declAt F.pos).elim [] (·.names)))) ∨ (k.1 = 1 ∧ k.2.1 ∈ F.acts))
    have heff : edgeEff Γ D.skel G D.headAt ⟨.close w F [], ks⟩ .tau = forget sel := by
      simp only [edgeEff, binding, hmd]; rfl
    have hold : ∀ m ∈ ({ frm := F, act := A, caps := [] } : Pair Θ Empty) :: pairK ks k, Joined ρ val m := hT.joined
    have htk : ∀ f, (forget sel).tick t f = true ↔ t f = true ∧ (f.key.any sel) = false := fun f => by
      rw [Eff.tick_gains]; simp only [forget, gains_nil, or_false, Query.true_when]
    have hnone : ∀ f, f.key = none → (forget sel).tick t f = t f := fun f hf => Bool.eq_iff_iff.2 (by rw [htk, hf]; simp)
    let val' : NKey → Option LVal := fun k => if sel k then none else val k
    have hval : ∀ {k}, sel k = false → val' k = val k := fun h => by simp [val', h]
    have hacts : ∀ m ∈ pairK ks k, ∀ r ∈ m.frm.acts, r ∉ F.acts := by
      have := hsn.2
      rw [← frames_paired hT.at_] at this
      simp only [paired, pairC, List.cons_append, List.nil_append, List.map_cons, List.flatMap_cons] at this
      exact fun m hm r hr hr' => (List.nodup_append.1 this).2.2 r hr' r (List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨m, hm, rfl⟩, hr⟩) rfl
    rw [heff]
    refine ⟨ρ, val', ⟨{ hT.rep with
      keys := ⟨fun f hf => ?_, fun k τ v hk hτ hv ho => ?_⟩
      roles := fun f hf => by rw [hnone f (by cases f <;> first | rfl | exact hf.elim)]; exact hT.rep.roles f hf
      due := fun l i v h₁ h₂ h₃ => by rw [hnone _ rfl]; exact hT.rep.due l i v h₁ h₂ h₃ }, ⟨fun y => ?_, fun a p => (hval (by simp [sel, nLit])).trans (hT.env.2 a p)⟩,
      (hval (by simp [sel, nPay])).trans hT.pay, hat, fun m hm => ?_, hT.ended, fun h => hT.caller (by rwa [hnone _ rfl] at h)⟩⟩
    · obtain ⟨h₁, h₂⟩ := (htk f).1 hf
      exact (hT.rep.keys.says f h₁).congr fun k e => hval (by rw [e] at h₂; simpa using h₂)
    · have hs : sel k = false := by
        cases h : sel k with
        | false => rfl
        | true => simp [val', h] at hv
      rw [hval hs] at hv
      exact (htk _).2 ⟨hT.rep.keys.owing k τ v hk hτ hv ho, by simpa [Atom.key] using hs⟩
    · show val' (nVar y) = unbind env (A.binds ++ A.decl.names) y
      have : sel (nVar y) = decide (y ∈ A.binds ++ A.decl.names) := by
        simp only [sel, nVar, hF.decl, Option.elim_some, true_and, List.mem_append, ← hF.binds]
        exact decide_eq_decide.2 (or_iff_left (by simp))
      unfold unbind
      split
      · rename_i h; simp only [val', this, decide_eq_true h, ite_true]
      · rename_i h; exact (hval (by rw [this]; exact decide_eq_false h)).trans (hT.env.1 y)
    · have hm : m ∈ pairK ks k := by
        cases w <;> simpa [paired, afterClose] using hm
      exact (hold m (List.mem_cons_of_mem _ hm)).congr (fun r hr x => hval (by simp only [sel, nCap]; exact decide_eq_false (by simpa using hacts m hm r hr)))
        (hval (by simp [sel, nKept]))

end
end Ern.ControlFlow
