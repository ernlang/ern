import Ern.Corpus.ControlFlowVisited

/-!
# Control flow corpus: the calls of an entry that has tasks (test module)

* `Pat.thins`, `Pass.Narrows`, `Stands.narrowed`: the data without the roles of authorities that have ended, such as those of a reservation (B4.4.2);
* `Poised.stands`: the data after a call, for the code that follows it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

/-! ## The data without the authorities that have ended -/

/-- The pattern `q` is `p` with the roles `ia` only, in their order: the same places, the same records, and the same dependences. -/
def Pat.thins (p q : Pat) (ia : List Nat) : Prop := (p.ext = 0 ∧ q.ext = 0 ∧ q.nest = false ∧ q.solo = p.solo ∧ q.P = p.P ∧ q.dead = p.dead ∧ q.I = p.I) ∧
  (∀ j < q.A.length, ia.getD j 0 < p.A.length ∧ (∀ j' < j, ia.getD j' 0 < ia.getD j 0) ∧ ∀ y ∈ q.A[j]?, p.A[ia.getD j 0]? = some { y with origin := y.origin.map (ia.getD · 0) } ∧ ∀ o ∈ y.origin, o < j) ∧
  (∀ k < p.P.length, (∀ x ∈ p.s.D k, ∃ j ∈ q.s.D k, ia.getD j 0 = x) ∧ ∀ j ∈ q.s.D k, j < q.A.length ∧ ia.getD j 0 ∈ p.s.D k) ∧ ∀ i < p.A.length, (∃ j < q.A.length, ia.getD j 0 = i) ∨ ∀ y ∈ p.A[i]?, y.active = false

instance Pat.decThins (p q : Pat) (ia : List Nat) : Decidable (p.thins q ia) := by unfold Pat.thins; infer_instance

section
variable {p q : Pat} {α π κ : Nat → Nat} {s : Shared} {c : Nat} {ia : List Nat}

theorem Fit.narrowed (h : Fit p α π s.S c) (hq : p.thins q ia) : Fit q (fun j => α (ia.getD j 0)) π s.S c := by
  obtain ⟨⟨e₀, e₁, -, e₂, e₃, e₄, e₅⟩, hA, hD, hout⟩ := hq
  have rec_ : ∀ {j y}, q.A[j]? = some y → p.A[ia.getD j 0]? = some { y with origin := y.origin.map (ia.getD · 0) } ∧ ∀ o ∈ y.origin, o < j := fun hy => (hA _ (lt_of_getElem? hy)).2.2 _ hy
  have lent : ∀ {j}, j < q.A.length → p.Lent (ia.getD j 0) → q.Lent j := fun {j} hj ⟨h₁, h₂⟩ => by
    refine ⟨e₂.trans h₁, ?_⟩
    have hy : q.A[j]? = some q.A[j] := List.getElem?_eq_getElem hj
    rw [(rec_ hy).1] at h₂; rw [hy]; exact h₂
  have inner : ∀ {j}, j < q.A.length → p.Inner (ia.getD j 0) := fun hj => ⟨by omega, (hA _ hj).1⟩
  refine ⟨⟨fun i o ho => ?_, by rw [e₃]; exact h.down.2⟩, fun i hi => h.lenA _ (hA i hi).1, fun i hi j hj e => ?_, by rw [e₃]; exact h.lenP, by rw [e₃]; exact h.injP, fun i hi => absurd hi (by omega), fun _ o ho => absurd ho (by omega), fun i y _ hy => ?_, fun k r hk => ?_, by rw [e₃]; exact h.owners, fun i k y _ hy hh => ?_, by rw [e₃]; exact h.kids, by rw [e₃]; exact h.order,
    fun k hk hl => ?_, fun k hk => ?_, by rw [e₃]; exact h.pins, fun b y hb ya hne => ?_, fun r z hr hne => ?_⟩
  · have ho : (q.A[i]?).bind (·.origin) = some o := ho
    obtain ⟨y, hy, hyo⟩ := Option.bind_eq_some_iff.1 ho
    exact (rec_ hy).2 o hyo
  · have := h.injA _ (hA i hi).1 _ (hA j hj).1 e
    rcases Nat.lt_trichotomy i j with h' | h' | h'
    · have := (hA j hj).2.1 i h'; omega
    · exact h'
    · have := (hA i hi).2.1 j h'; omega
  · obtain ⟨h₁, h₂⟩ := rec_ hy
    obtain ⟨z, hz, hza, hr⟩ := h.row _ _ (by omega) h₁
    refine ⟨z, hz, hza, fun ya => ?_⟩
    obtain ⟨r₁, r₂, r₃, r₄, -, r₆⟩ := hr ya
    refine ⟨r₁, by rw [r₂]; show (y.origin.map _).map _ = _; rw [Option.map_map]; rfl, by rw [e₂]; exact r₃, r₄, fun o ho => Nat.lt_trans (h₂ o ho) (lt_of_getElem? hy), by rw [e₃]; exact r₆⟩
  · rw [e₃] at hk
    obtain ⟨z, h₁, h₂, h₃, h₄, h₅⟩ := h.spot k r hk
    refine ⟨z, h₁, by rw [e₂, e₃]; exact h₂, h₃, ?_, by rw [e₃]; exact h₅⟩
    rw [h₄]; show p.dead.getD k false = q.dead.getD k false; rw [e₄]
  · rw [e₃]; exact h.holders _ k _ (by omega) (rec_ hy).1 hh
  · rw [e₃] at hk hl
    rw [h.init k hk hl]; show p.I.getD k _ = q.I.getD k _; rw [e₅]
  · rw [e₃] at hk
    obtain ⟨h₁, h₂⟩ := h.deps k hk
    obtain ⟨g₁, g₂⟩ := hD k hk
    refine ⟨fun x => (h₁ x).trans ⟨fun ⟨k', hk', e⟩ => ?_, fun ⟨j, hj, e⟩ => ⟨_, (g₂ j hj).2, e⟩⟩, fun j hj => (g₂ j hj).1⟩
    obtain ⟨j, hj, rfl⟩ := g₁ k' hk'
    exact ⟨j, hj, e⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.shut b y hb ya fun i hi e => by
      rcases hout i hi.2 with ⟨j, hj, rfl⟩ | hd
      · exact hne j ⟨by omega, hj⟩ e
      · obtain ⟨z, hz, hza, -⟩ := h.row i _ hi.1 (List.getElem?_eq_getElem hi.2)
        rw [← e, hb] at hz; cases hz
        rw [ya, hd _ (List.getElem?_eq_getElem hi.2)] at hza; cases hza
    exact ⟨fun o ho i hi e => lent hi.2 (h₁ o ho _ (inner hi.2) e), h₂, by rw [e₃]; exact h₃⟩
  · rw [e₃] at hne
    obtain ⟨h₁, h₂, h₃⟩ := h.apart r z hr hne
    exact ⟨h₁, by rw [e₃]; exact h₂, fun x hx i hi e => lent hi.2 (h₃ x hx _ (inner hi.2) e)⟩

theorem Among.narrowed (h : Among p α π κ s c) (hq : p.thins q ia) : Among q (fun j => α (ia.getD j 0)) π κ s c := by
  have hfit := h.here.fit.narrowed hq
  obtain ⟨⟨e₀, e₁, e₆, e₂, e₃, e₄, e₅⟩, hA, hD, -⟩ := hq
  refine ⟨⟨hfit, h.here.kernel, h.here.lib, h.here.live, by rw [e₂]; exact h.here.alone, h.here.stored, ⟨h.here.pinned.1, by rw [e₂]; exact h.here.pinned.2⟩, h.here.known⟩, fun i y n _ hy ya hh => ?_, fun k hk hne => ?_, fun o ho => absurd ho (by omega), h.clean, fun e => absurd e (by rw [e₆]; nofun)⟩
  · exact h.yielded _ _ n (by omega) ((hA i (lt_of_getElem? hy)).2.2 y hy).1 ya hh
  · rw [e₃] at hk
    refine h.far k hk fun e => hne ?_
    rw [← e]; exact S3.pframe_congr (s := p.s) (s' := q.s) e₃ k

end

/-- The data `out` are `R` with the roles `ia` only. -/
def Pass.Narrows (R out : Pass) (ia : List Nat) : Prop := (∀ E ∈ R.endings, (R.p.quit E).thins (out.p.quit E) ia ∧ ∀ k < out.p.P.length, out.content E k = R.content E k) ∧
  out.kids.length = R.kids.length ∧ ∀ j < R.kids.length, ∀ kd ∈ R.kids[j]?, ∀ kd' ∈ out.kids[j]?, kd.Rejoins kd' ia out.p.A.length out.p.P.length

instance Pass.decNarrows (R out : Pass) (ia : List Nat) : Decidable (R.Narrows out ia) := by unfold Pass.Narrows; infer_instance

section
variable {G : Loom []} {U U₀ : Ground []} {r r₁ : Sense} {R out : Pass} {ia : List Nat} {E : Nat → Bool} {α : Nat → Nat} {env : Env} {pay : Option LVal} {st : Shared}

/-- The state contains the narrowed data. -/
theorem Stands.narrowed (h : Stands G U₀ r R E α ⟨env, pay, st⟩) (hG : G.sent = false) (hU : U₀.tasks = U.tasks ∧ U₀.cast = U.cast ∧ U₀.bare = true) (hf : ∃ f, st.S.stk 0 = [f, 0]) (hsa : Sane [] st) (hr : Reads r.v) (hl : R.Narrows out ia) : Poised U ⟨fun j => α (ia.getD j 0), r.q, r.v⟩ out E st := by
  obtain ⟨hall, hkl, hkids⟩ := hl
  obtain ⟨hk, hcon⟩ := hall E h.ending
  have hct : U₀.ctx = 0 := (h.count hG).2
  have hAm : Among (R.p.quit E) α r.q kidOf st 0 := hct ▸ h.among
  have hP : out.p.P = R.p.P := hk.1.2.2.2.2.1
  refine ⟨hsa, hAm.narrowed hk, fun k hk₀ hlf => ?_, hr, fun j hj => h.few j (hkl ▸ hj), fun j kd' hj => ?_, by rw [hkl]; exact (h.count hG).1, fun i j hij hj => ?_, hf, h.grown.2.2.2 hU.2.2⟩
  · rw [Pass.fills_at hk₀, hcon k hk₀]
    have := h.contents k (hP ▸ hk₀) (hP ▸ hlf)
    rw [Pass.fills_at (hP ▸ hk₀)] at this
    exact this
  · have hjl : j < R.kids.length := hkl ▸ lt_of_getElem? hj
    obtain ⟨kd, hkd⟩ : ∃ kd, R.kids[j]? = some kd := ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨u, hu⟩ := h.kids j kd hkd
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hkids j hjl kd hkd kd' hj
    refine ⟨u, hU.2.1 ▸ hu.cast, hu.ctx, ?_, ⟨?_, ?_, ?_⟩, hu.known, hu.ended, ?_⟩
    · rw [← hU.1, e₁]; exact hu.task
    · rw [e₁]; exact hu.linked.places
    · rw [e₁]; exact hu.linked.codes
    · have : kd.K = kd'.K := by rw [e₁]
      rw [← this, hu.linked.auths, ← e₂, List.map_map]; rfl
    · rw [e₁]; exact hu.met
  · obtain ⟨-, h₂, -⟩ := hk.2.1 j (by rw [Pat.quit_len]; exact hj)
    exact h.mono hG _ _ (h₂ i hij) (by have := (hk.2.1 j (by rw [Pat.quit_len]; exact hj)).1; rwa [Pat.quit_len] at this)

/-- The data after a call are those of the code that follows it, with the names that it still uses. -/
theorem Poised.stands (h : Poised U r₁ out E st) {names : Names} (hU : (U₀.ctx = 0 ∧ U₀.old = 0 ∧ U₀.based = []) ∧ U₀.tasks = U.tasks ∧ U₀.cast = U.cast) (hf : ∀ l ∈ U₀.frame, st.S.stk 0 = l.1 :: l.2) (hr : r₁.q = r.q ∧ r₁.v = r.v ∧ (∀ i < G.n, r₁.a i = r.a i) ∧ G.n ≤ out.p.A.length)
    (henv : ∀ x, env x = (look names x).map (LVal.on ⟨r₁.a, r.q, r.v⟩)) (hin : ∀ t ∈ names, inside out.p.A.length t.2 = true) : Stands G U₀ r { out with env := names } E r₁.a ⟨env, none, st⟩ := by
  obtain ⟨⟨u₁, u₂, u₃⟩, u₄, u₅⟩ := hU
  obtain ⟨hq, hv, ha, hn⟩ := hr
  refine ⟨rfl, ⟨ha, hn⟩, by rw [u₁, ← hq]; exact h.among, by rw [← hq, ← hv]; exact h.contents, henv, hin, h.few, fun j kd hj => ?_, fun _ => ⟨h.count, u₁⟩, by rw [u₁]; exact hf, fun _ => h.mono, by rw [Ground.Rooted, u₂, u₃]; exact ⟨Nat.zero_le _, nofun, nofun, fun _ => h.based.2⟩⟩
  obtain ⟨u, hu⟩ := h.kids j kd hj
  exact ⟨u, u₅ ▸ hu.cast, hu.ctx, u₄ ▸ hu.task, ⟨by rw [← hq]; exact hu.linked.places, by rw [← hv]; exact hu.linked.codes, hu.linked.auths⟩, hu.known, hu.ended, hu.met⟩

end

/-! ## A call against the contract of its function -/

/-- What the site needs on the data `R` (B4.3; B4.4.2, phase 6; S1 §72): they are the case `n` of the contract, with the roles `ia`, and the operands are those of this case, which the public condition of the O6 admits. `q` is what the callee sees. -/
def Visit.meets (K : Visit) (cl : Call) (R : Pass) (n : Nat) (ia : List Nat) (q : Pat) (x : Pass × Entering) : Prop := K.ins[n]? = some x ∧ R.Narrows x.1 ia ∧ cl.bound (look R.env) = some (x.2.on ⟨(ia.getD · 0), id, id⟩) ∧ x.2.Fits K.sig ∧
  (∀ E ∈ x.1.endings, (∀ b ∈ x.2.bindings K.sig, (x.1.p.quit E).binds b) ∧ (x.1.p.quit E).cedes (q.quit E) (x.2.ceded K.sig) (List.range q.A.length) (List.range q.P.length) ∧ ∀ a ∈ x.2.ceded K.sig, a < q.A.length ∧ (q.quit E).hides a) ∧
  (∀ a ∈ x.2.ceded K.sig, ∃ b ∈ x.2.bindings K.sig, b.auth = a) ∧ (∀ d ∈ x.2.dest, ∃ b ∈ x.2.bindings K.sig, b.auth = d.1 ∧ b.place = d.2 ∧ b.mode = .modify) ∧ ∀ k < q.P.length, parentOf q.P k = none → ∃ z ∈ x.1.p.P[k]?, z.parent = none ∧ z.owner = .frame 1

instance Visit.decMeets (K : Visit) (cl : Call) (R : Pass) (n : Nat) (ia : List Nat) (q : Pat) (x : Pass × Entering) : Decidable (K.meets cl R n ia q x) := by
  unfold Visit.meets
  have : Decidable (x.2.Fits K.sig) := inferInstance
  infer_instance

/-- What the code that follows the call needs (B4.6.1, step 5): the names that it still uses are those of the first roles, which each outcome keeps. -/
def Visit.resumes (K : Visit) (G : Loom []) (R : Pass) (n : Nat) (ia : List Nat) (names : Names) : Prop := (∀ out ∈ K.outs n, G.settled { out with env := names } ∧ G.n ≤ out.p.A.length ∧ ∀ e ∈ names, inside out.p.A.length e.2 = true) ∧ (∀ e ∈ names, look R.env e.1 = some e.2 ∧ inside K.keep e.2 = true) ∧
  (∀ k < K.keep, ia.getD k 0 = k) ∧ G.n ≤ K.keep

instance Visit.decResumes (K : Visit) (G : Loom []) (R : Pass) (n : Nat) (ia : List Nat) (names : Names) : Decidable (K.resumes G R n ia names) := by unfold Visit.resumes; infer_instance

theorem entering_on {r r' : Sense} {t : Entering} : (t.on r).on r' = t.on ⟨r'.a ∘ r.a, r'.q ∘ r.q, r'.v ∘ r.v⟩ := by
  have hv : ∀ v : LVal, (v.on r).on r' = v.on ⟨r'.a ∘ r.a, r'.q ∘ r.q, r'.v ∘ r.v⟩ := fun v => by
    cases v with
    | data l => show LVal.data ((l.map _).map _) = .data (l.map _); rw [List.map_map]
    | desig a q => rfl
    | desigs l => show LVal.desigs ((l.map _).map _) = .desigs (l.map _); rw [List.map_map]; rfl
  unfold Entering.on
  simp only [List.map_map, Option.map_map, Entering.mk.injEq]
  exact ⟨List.map_congr_left fun x _ => Prod.ext rfl (hv x.2), rfl, rfl⟩

theorem look_mem {e : Names} {x : Nat} {v : LVal} (h : look e x = some v) : (x, v) ∈ e := by
  unfold look at h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some ht
  rw [← of_decide_eq_true this]; exact List.mem_of_find?_eq_some ht

section
variable {P : Nat → Option (Pact (Θo []) Empty)} {ts : Roll} {m : Mach} {ρ : Roster} {ds : List Nat} {G : Loom []} {U₀ : Ground []} {r : Sense} {hT : Tends (callWeave P ts m ρ ds) G U₀ r}

/-- **A call of the entry satisfies its premise against the contract `K`** (`CallOK`; B4.3; B4.6.1), whichever tasks have ended, for each of the data `Cs`: each outcome of the contract gives one of the data `Cs'`. The destination, if there is one, is the last access that the caller has derived. -/
theorem Visit.calling {K : Visit} {cl : Call} {f : Nat} {P₀ : Guise (callWeave P ts m ρ ds)} {Cs Cs' : List Branch} (hG : G.sent = false) (hU : (U₀.ctx = 0 ∧ U₀.old = 0 ∧ U₀.based = []) ∧ (U₀.tasks = (concert (Φ := []) ts).tasks ∧ U₀.cast = ρ ∧ U₀.bare = true) ∧ ∃ f, U₀.frame = some (f, [0]))
    (hcl : cl.fn = .code f ∧ ∀ φ, onCall φ cl = cl) (hK : P f = some (K.pact (concert (Φ := []) ts).tasks ρ)) (hv : Reads r.v)
    (hP : ∀ as l pt, (callWeave P ts m ρ ds).owed l → P₀.holds as l pt → (G.facts U₀ r hT Cs).holds as l pt ∧ ∀ t, cl.bound pt.env = some t → ∀ d ∈ t.dest, d.1 + 1 = pt.st.S.A.length)
    (H : ∀ c ∈ Cs, ∃ n ia q x names, K.meets cl c.R n ia q x ∧ K.resumes G c.R n ia names ∧ ∀ out ∈ K.outs n, { c with R := { out with env := names }, fog := [] } ∈ Cs') :
    Calling (callWeave P ts m ρ ds) P₀ cl (K.pact (concert (Φ := []) ts).tasks ρ) (G.facts U₀ r hT Cs') := by
  intro as l pt ho hp
  obtain ⟨⟨c, hc, rfl, env₀, hveil, hset, E, α, V, hsa, hV, hst⟩, hlast⟩ := hP as l pt ho hp
  obtain ⟨n, ia, q, x, names, ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩, ⟨r₁, r₂, r₃, r₄⟩, hout⟩ := H c hc
  obtain ⟨⟨u₁, u₂, u₃⟩, ⟨u₄, u₅, u₆⟩, f₀, u₇⟩ := hU
  cases overlay_same hV
  rw [over_same hsa] at hst
  obtain ⟨env, pay, st⟩ := pt
  obtain rfl : pay = none := hst.pay
  have hstk : st.S.stk 0 = [f₀, 0] := by have := hst.lone _ u₇; rw [u₁] at this; exact this
  let r' : Sense := ⟨fun j => α (ia.getD j 0), r.q, r.v⟩
  have hp' : Poised (staff (concert (Φ := []) ts).tasks ρ) r' x.1 E st := hst.narrowed hG ⟨u₄, u₅, u₆⟩ ⟨f₀, hstk⟩ hsa hv m₂
  obtain ⟨k₁, k₂, k₃⟩ := m₅ E hp'.ending
  -- the operands
  have hb₀ : cl.bound env₀ = some (x.2.on r') := by
    have := bound_on (r := ⟨α, r.q, r.v⟩) (e := c.R.env) (env := env₀) hst.env cl
    rw [hcl.2, m₃] at this
    rw [this]; exact congrArg some entering_on
  have hb : cl.bound env = some (x.2.on r') := bound_below hveil.1 hb₀
  have hroot : ∀ k < q.P.length, parentOf q.P k = none → parentOf st.S.P (r.q ((List.range q.P.length).getD k 0)) = none := fun k hk hn => by
    obtain ⟨z, h₁, h₂, h₃⟩ := m₈ k hk hn
    obtain ⟨z', g₁, g₂, -⟩ := hp'.among.here.fit.spot k z h₁
    rw [List.getD_eq_getElem?_getD, List.getElem?_range hk]
    show (st.S.P[r.q k]?).bind (·.parent) = none
    rw [show st.S.P[r.q k]? = some z' from g₁]
    rcases g₂ with e | ⟨-, ⟨-, n, e, hne⟩, -⟩
    · show z'.parent = none; rw [e, h₂]; rfl
    · rw [h₃] at e; cases e; exact absurd rfl hne
  refine ⟨x.2.on r', hb, ⟨f, by rw [hcl.1]; rfl, hK, trivial⟩, hp'.among.here.admits m₄ k₁ m₆ m₇ (fun d hd => ?_) k₂ (fun a ha => ⟨a, by rw [List.getD_eq_getElem?_getD, List.getElem?_range (k₃ a ha).1]; rfl, (k₃ a ha).2⟩) (fun _ => hroot), (n, r'), ⟨rfl, x, m₁, rfl, E, hp'⟩, fun h s _ hd => ⟨fun y hy => ?_, Crew.governed_append ho.2 hd.2⟩, fun _ h => h, fun i h st' _ hpost hset' hpa => ?_⟩
  · have := hlast _ hb (r'.a d.1, r'.q d.2) (by rw [show (x.2.on r').dest = x.2.dest.map _ from rfl, show x.2.dest = some d from hd]; rfl)
    exact this
  · rcases List.mem_append.1 hy with hy | hy
    · exact ho.1 y hy
    · exact hd.1 y hy
  · obtain ⟨⟨-, hdu₁, hdu₂⟩, hback, out, hm, a, ha, E', hq⟩ := hpost
    have hd := (r₁ out hm)
    refine ⟨⟨fun y hy => ?_, Crew.governed_append ho.2 hdu₂⟩, _, hout out hm, rfl, fun y => (look names y).map (LVal.on ⟨a, r.q, r.v⟩), ⟨fun y v hy => ?_, nofun⟩, hd.1, E', a, st'.V, hq.sane, overlay_nil hq.sane, ?_⟩
    · exact (List.mem_append.1 hy).elim (ho.1 y) (hdu₁ y)
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨g₁, g₂⟩ := r₂ _ (look_mem hu)
      refine hveil.1 y _ ?_
      rw [show env₀ y = _ from hst.env y, g₁]
      have hk : ∀ i < K.keep, a i = α i := fun i hi => (ha i hi).trans (congrArg α (r₃ i hi))
      exact congrArg some (on_agree (r := ⟨a, r.q, r.v⟩) (fun i hi => (hk i hi).symm) g₂)
    · rw [over_same hq.sane]
      refine hq.stands (r := r) (G := G) (names := names) ⟨⟨u₁, u₂, u₃⟩, u₄, u₅⟩ (fun l hl => ?_) ⟨rfl, rfl, fun i hi => ?_, hd.2.1⟩ (fun y => rfl) hd.2.2
      · rw [u₇] at hl; cases hl; exact hback.trans hstk
      · refine (ha i (Nat.lt_of_lt_of_le hi r₄)).trans ?_
        show α (ia.getD i 0) = _
        rw [r₃ i (Nat.lt_of_lt_of_le hi r₄)]; exact hst.lits.1 i hi

end

end Ern.Corpus.ControlFlow.Roles
