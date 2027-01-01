import Ern.Corpus.ControlFlowTerms

/-!
# Control flow corpus: the execution of a plan on roles (test module)

`exec` follows a plan on the pattern of its frame: each request by `next`, each call by the public contract of its function, in the case that the site gives. `exec_sound`: the judgment derives the plan along this path (`Tri`), in every state that contains the pattern.

* `Stage`: what is fixed for an activation: the interpretation of the roles that its code names, its result authority, the declared routes, the contracts and the cases of its sites;
* `Run`: what changes: the pattern, the contents, the bindings, and the course of the duties of a receiver;
* `At`: the states and the points that a `Run` stands for;
* `Stage.opens`, `Stage.shuts`: the O14 and the O13 of the unit of a scope, whose identities are known as long as the activation has made no call before the O14.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Straight

/-- The use of a contract at a site: the case, the roles of the caller for those of the case, and the codes of the caller for those of the case. -/
structure Hint where
  site : Nat
  case : Nat
  ia : List Nat
  iq : List Nat
  codes : List (Nat × Nat) := []

/-- The invocation of the activation: its case, the identities of the caller, the state before its O6, and the places of the receiver whose duty it owes. -/
structure Base where
  C : Case
  r : Sense
  st : Shared

structure Stage where
  K : Known
  /-- The roles below `n` can be literals of the code. -/
  n : Nat
  dest : Option Nat := none
  via : List (Nat × List Opd) := []
  terms : Nat → Option Terms := fun _ => none
  /-- The private association of a function with the operands, as the data show it (B6.12.4). -/
  ties : Nat → Entering → Pat → List (Option Nat) → Bool := fun _ _ _ _ => true
  hints : List Hint := []
  /-- The places of the invocation, the first ones, and those whose contents can change. -/
  m : Nat := 0
  eff : List Nat := []

/-- The data of an activation at a point. -/
structure Run where
  p : Pat
  V : List (Option Nat)
  env : Names
  last : Option Nat := none
  duties : List (Nat × Option Nat) := []
  /-- No call has been made: the roles follow one another, as the identities do. -/
  solid : Bool := false
  /-- The root authorities of the units, which are created in such a state. -/
  units : List Nat := []

/-- The value is one of the pattern with `n` authorities. -/
def inside (n : Nat) : LVal → Bool
  | .data _ => true
  | .desig a _ => decide (a < n)
  | .desigs l => l.all fun t => decide (t.1 < n)

/-- What the activation owes of its invocation at each point. -/
structure Serving (B : Base) (R : Run) (c : Nat) (α π : Nat → Nat) (h : Past Θf Empty) (st : Shared) : Prop where
  within : Within B.C.q B.r.a B.r.q c B.st R.p α π st
  kept : ∀ k < B.C.q.P.length, k ∉ B.C.eff → st.V (B.r.q k) = B.st.V (B.r.q k)
  prefixes : Unchanged B.C B.r B.st h
  course : ∀ d ∈ R.duties, Course (B.r.q d.1) h (d.2.map π)

/-- The identities of the roles that are known in advance (S1 §71): those of all the roles as long as no call has been made, and those of the units. -/
def Firm (r : Sense) (R : Run) (α : Nat → Nat) (st : Shared) : Prop :=
  (R.solid = true → (∀ i < R.p.A.length, α i = r.a i) ∧ (∀ j, r.a (R.p.A.length + j) = st.S.A.length + j) ∧ ∀ j, r.q (R.p.P.length + j) = st.S.P.length + j) ∧ ∀ i ∈ R.units, i < R.p.A.length ∧ α i = r.a i

/-- **What a `Run` stands for**, for the interpretation `r` of the roles that the code names. -/
def At (r : Sense) (c : Nat) (n : Nat) (B : Option Base) (R : Run) (h : Past Θf Empty) (pt : Point) : Prop :=
  pt.pay = none ∧ ∃ α : Nat → Nat, (∀ i < n, α i = r.a i) ∧ n ≤ R.p.A.length ∧ Here R.p α r.q pt.st c ∧ Contents R.p r.q r.v R.V pt.st ∧ (∀ x, pt.env x = (look R.env x).map (LVal.on ⟨α, r.q, r.v⟩)) ∧ (∀ t ∈ R.env, inside R.p.A.length t.2 = true) ∧
    (∀ i ∈ R.last, i < R.p.A.length ∧ α i + 1 = pt.st.S.A.length) ∧ (∀ b ∈ B, Serving b R c α r.q h pt.st) ∧ Firm r R α pt.st

theorem Firm.act {r : Sense} {R R' : Run} {α α' : Nat → Nat} {st st' : Shared} {g : Bool} (h : Firm r R α st) (hα : ∀ i < R.p.A.length, α' i = α i) (hg : if g then α' R.p.A.length + 1 = st'.S.A.length else st'.S.A.length = st.S.A.length)
    (z₁ : R'.p.P.length = R.p.P.length) (z₂ : R'.p.A.length = R.p.A.length + if g then 1 else 0) (z₃ : st'.S.P.length = st.S.P.length) (z₄ : st'.S.A.length = st.S.A.length + if g then 1 else 0) (e₁ : R'.solid = R.solid := by rfl) (e₂ : R'.units = R.units := by rfl) : Firm r R' α' st' := by
  refine ⟨fun hs => ?_, fun i hi => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.1 (e₁ ▸ hs)
    refine ⟨fun i hi => ?_, fun j => ?_, fun j => by rw [z₁, z₃]; exact h₃ j⟩
    · rcases Nat.lt_or_ge i R.p.A.length with h' | h'
      · exact (hα i h').trans (h₁ i h')
      · cases g with
        | false => simp at z₂; omega
        | true =>
          simp at z₂ z₄ hg
          obtain rfl : i = R.p.A.length := by omega
          have := h₂ 0
          rw [Nat.add_zero] at this; omega
    · rw [z₂, z₄, Nat.add_assoc, h₂]; omega
  · rw [e₂] at hi
    obtain ⟨g₁, g₂⟩ := h.2 i hi
    exact ⟨by rw [z₂]; exact Nat.lt_of_lt_of_le g₁ (Nat.le_add_right ..), (hα i g₁).trans g₂⟩

section
variable {r : Sense} {α π ν : Nat → Nat} {n : Nat}

theorem on_agree (h : ∀ i < n, α i = r.a i) {v : LVal} (hv : inside n v = true) : LVal.on ⟨α, r.q, r.v⟩ v = LVal.on r v := by
  cases v with
  | data => rfl
  | desig a q => show LVal.desig _ _ = .desig _ _; rw [show (⟨α, r.q, r.v⟩ : Sense).a a = r.a a from h a (of_decide_eq_true hv)]
  | desigs l =>
    show LVal.desigs _ = .desigs _
    exact congrArg _ (List.map_congr_left fun t ht => Prod.ext (h t.1 (of_decide_eq_true (List.all_eq_true.1 hv t ht))) rfl)

theorem inside_mono {m : Nat} (h : n ≤ m) {v : LVal} (hv : inside n v = true) : inside m v = true := by
  cases v with
  | data => rfl
  | desig a q => exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hv) h)
  | desigs l => exact List.all_eq_true.2 fun t ht => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true (List.all_eq_true.1 hv t ht)) h)

end

/-! ## A request -/

/-- The routes that the activation declares for its requests (B3.2.2): the chain that `via` gives for the name of an operand, and none for the others. -/
def Stage.routes (G : Stage) (h : Head Θf Empty) : Routes :=
  let one : Opd → List Opd := fun o => match o with
    | .var x => (G.via.lookup x).getD []
    | _ => []
  match h with
  | .readV d | .follow d _ | .write d _ | .derive d _ | .release d | .install _ d | .fin (.release d) => [one d]
  | .transfer s d => [one s, one d]
  | _ => []

/-- The new binding of a local result. -/
def bindOn (e : Names) (x : Option Nat) (v : Option LVal) : Names := match x, v with
  | some x, some v => (x, v) :: e
  | _, _ => e

theorem look_bind {e : Names} {x : Option Nat} {v : Option LVal} (y : Nat) : look (bindOn e x v) y = bind (look e) x v y := by
  cases x with
  | none => rfl
  | some x =>
    cases v with
    | none => rfl
    | some v =>
      unfold look bindOn
      by_cases h : x = y
      · subst h; simp [ControlFlow.bind]
      · rw [List.find?_cons_of_neg (by simpa using h)]; exact (ite_eq_right (Ne.symm h)).symm

/-- What has become of the place `k`, which owes its end, after the request (B5.6.4): a write of 0 discharges it, a transfer carries it. -/
def carry (p : Pat) (d : Demand Θf) (k : Nat) : Option (Option Nat) := match d with
  | .write _ q [v] => if k = q then (if v = 0 ∧ footprint p.P q = [q] then some none else none) else if overlap p.P q k then none else some (some k)
  | .transfer _ a _ b => if partOf p.P k a then (corr p.P a b k).map some else some (some k)
  | .derive _ _ _ | .release _ | .readV _ _ | .follow _ _ _ | .install _ _ _ | .pure _ _ => some (some k)
  | _ => none

/-- The place owes its end in the pattern. -/
def Run.owes (R : Run) (k : Nat) : Prop := k < R.p.P.length ∧ R.p.s.Usable k ∧ footprint R.p.P k = [k] ∧ R.V.getD k none = some 49

instance (R : Run) (k : Nat) : Decidable (R.owes k) := by unfold Run.owes; infer_instance

/-- The images of the elements of a list, if each one has one. -/
def eachOne {A B : Type} (f : A → Option B) : List A → Option (List B)
  | [] => some []
  | a :: l => (f a).bind fun b => (eachOne f l).map (b :: ·)

theorem eachOne_some {A B : Type} {f : A → Option B} : ∀ {l : List A} {l' : List B}, eachOne f l = some l' → (∀ b ∈ l', ∃ a ∈ l, f a = some b) ∧ ∀ a ∈ l, ∃ b ∈ l', f a = some b
  | [], _, h => by cases h; exact ⟨nofun, nofun⟩
  | a :: l, _, h => by
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h₁, h₂⟩ := eachOne_some hl
    exact ⟨fun x hx => (List.mem_cons.1 hx).elim (fun e => ⟨a, .head _, e ▸ hb⟩) fun hx => let ⟨y, hy, e⟩ := h₁ x hx; ⟨y, .tail _ hy, e⟩,
      fun x hx => (List.mem_cons.1 hx).elim (fun e => ⟨b, .head _, e ▸ hb⟩) fun hx => let ⟨y, hy, e⟩ := h₂ x hx; ⟨y, .tail _ hy, e⟩⟩

/-- The duties after the request, if each one is carried or discharged. -/
def carryAll (R : Run) (p' : Pat) (V' : List (Option Nat)) (d : Demand Θf) : Option (List (Nat × Option Nat)) := eachOne (fun x => match x.2 with
  | none => some (x.1, none)
  | some k => (if k < R.p.P.length then carry R.p d k else none).bind fun o => match o with
    | none => if (k < p'.P.length ∧ footprint p'.P k = [k]) ∧ V'.getD k none ≠ some 49 then some (x.1, none) else none
    | some k' => if Run.owes ⟨p', V', [], none, [], false, []⟩ k' then some (x.1, some k') else none) R.duties

/-- **A request of the plan on roles.** -/
def Stage.act (G : Stage) (R : Run) (h : Head Θf Empty) (x : Option Nat) : Option Run :=
  if headAll (inside G.n) h = true ∧ plainHead h = true ∧ (∀ d ∈ G.dest, R.p.spares R.env h (G.routes h) d) ∧ ((G.routes h).all (·.all (Opd.All (inside G.n)))) = true then
    match h.request (look R.env) with
    | some (.core d) => (next G.K R.p R.V d).bind fun M => (carryAll R M.p M.V d).bind fun du =>
        if (∀ k ∈ M.ch, k < G.m → k ∈ G.eff) ∧ (∀ v ∈ M.v, inside M.p.A.length v = true) then some ⟨M.p, M.V, bindOn R.env x M.v, if d.grows then some R.p.A.length else R.last, du, R.solid, R.units⟩ else none
    | _ => none
  else none

/-- What the activation owes at each point (B4.3; B4.6.2). -/
structure Owes (W : Owing Θf) (G : Stage) (r : Sense) (B : Option Base) (c : Nat) : Prop where
  dest : W.dest = G.dest.map r.a
  low : ∀ d ∈ G.dest, d < G.n
  owed : ∀ h, W.owed h ↔ ∀ b ∈ B, Unchanged b.C b.r b.st h
  base : ∀ b ∈ B, G.m = b.C.q.P.length ∧ G.eff = b.C.eff
  known : Knows G.K r.q r.v
  out : ∀ b ∈ G.K.out, ∀ (R : Run) (l : Past Θf Empty) (α : Nat → Nat) (st : Shared), Here R.p α r.q st c → (∀ x ∈ B, Serving x R c α r.q l st) → ∀ k < R.p.A.length, R.p.rooted k → st.S.flat.Active (α k) → EffAnchorOKC st.S (α k) (st.S.flat.pframe (r.q b))
  pacts : ∀ f T, G.terms f = some T → W.pacts f = some T.pact
  assoc : ∀ (f : Nat) (t : Entering) (p : Pat) (V : List (Option Nat)) (α : Nat → Nat) (st : Shared), G.ties f t p V = true → Here p α r.q st c → Contents p r.q r.v V st → W.assoc f c (t.on ⟨α, r.q, r.v⟩) st
  /-- The patterns say nothing of the frame that the current one suspends. -/
  sub : G.K.sub = false

section
variable {W : Owing Θf} {G : Stage} {r : Sense} {B : Option Base} {c : Nat} {mc : Mach}

theorem look_inside {e : Names} {n x : Nat} {v : LVal} (h : ∀ t ∈ e, inside n t.2 = true) (hl : look e x = some v) : inside n v = true := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hl
  exact h t (List.mem_of_find?_eq_some ht)

theorem Run.owes.owing {R : Run} {k : Nat} {α : Nat → Nat} {st : Shared} (hk : R.owes k) (h : Here R.p α r.q st c) (hV : Contents R.p r.q r.v R.V st) (hv : Reads r.v) : Owing Θf st (r.q k) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hk
  refine owing_iff.2 ⟨h.fit.usable h.live h₂, r.q k, by rw [fit_cell h.fit h₁ h₃]; exact .head _, ?_⟩
  have := hV k h₁ (leaf_of h₃)
  rw [h₄] at this; rw [show st.V (r.q k) = some (r.v 49) from this, hv.lit (by decide)]

theorem not_owing {p : Pat} {V : List (Option Nat)} {k : Nat} {α : Nat → Nat} {st : Shared} (hk : k < p.P.length) (hl : footprint p.P k = [k]) (h : Here p α r.q st c) (hV : Contents p r.q r.v V st) (hv : Reads r.v) (hd : V.getD k none ≠ some 49) : ¬ Owing Θf st (r.q k) := fun ho => by
  obtain ⟨-, l, hm, e⟩ := owing_iff.1 ho
  rw [fit_cell h.fit hk hl] at hm
  cases List.mem_singleton.1 hm
  exact hd ((hV.due hv hk (leaf_of hl)).1 e)

/-- A duty is carried by the request, or discharged by it, as the pattern says (B5.6.4). -/
theorem carried {p : Pat} {α : Nat → Nat} {st st' : Shared} {o : Obs} {d : Demand Θf} {k : Nat} {q : Option Nat} (h : Here p α r.q st c) (hk₀ : k < p.P.length) (hc : carry p d k = some q)
    (hq : ∀ k' ∈ q, Owing Θf st' (r.q k')) (hn : q = none → ¬ Owing Θf st' (r.q k)) (hv : Reads r.v) (hw : ∀ i t v, d = .write i t [v] → t < p.P.length ∧ footprint p.P t = [t]) (ht : ∀ i a j b, d = .transfer i a j b → a < p.P.length ∧ b < p.P.length) {l : Past Θf Empty} {k₀ : Nat} (hl : Course (Θ := Θf) (X := Empty) k₀ l (some (r.q k))) :
    Course k₀ (l ++ [Rec.of c (d.on ⟨α, r.q, r.v⟩) o st st']) (q.map r.q) := by
  have stay : ∀ {q : Option Nat}, some (some k) = some q → (∀ k' ∈ q, Owing Θf st' (r.q k')) → (Owing Θf st' (r.q k) → Rec.Bears (Rec.of (X := Empty) c (d.on ⟨α, r.q, r.v⟩) o st st') (r.q k) (r.q k)) → Course k₀ (l ++ [Rec.of c (d.on ⟨α, r.q, r.v⟩) o st st']) (q.map r.q) := fun e hq hb => by
    cases e; exact .borne hl (hb (hq k rfl))
  cases d with
  | write i t vs =>
    match vs with
    | [] | _ :: _ :: _ => cases hc
    | [v] =>
      obtain ⟨ht₀, hft⟩ := hw i t v rfl
      simp only [carry] at hc
      split at hc
      · rename_i e
        subst e
        split at hc
        · rename_i hz
          cases hc
          have hn' : ¬ Owing Θf st' (r.q k) := hn rfl
          have hz' : ¬ (Rec.of (X := Empty) c ((Demand.write i k [v] : Demand Θf).on ⟨α, r.q, r.v⟩) o st st').Moves (r.q k) := id
          refine .discharged hl ⟨hz', ?_, hn'⟩
          have hr := fit_cell h.fit ht₀ hft
          show zeroed ⟨[.kernel c (.write (α i) (region st.S (r.q k)))], (region st.S (r.q k)).zip [r.v v]⟩ st st' (r.q k)
          rw [hr, hz.1, hv.lit (by decide)]
          exact ⟨hr.symm, by simp, rfl⟩
        · cases hc
      · rename_i hne
        split at hc
        · cases hc
        · rename_i hov
          refine stay hc hq fun ho => ⟨ho, rfl, fun ⟨x, h₁, h₂⟩ => hov ?_⟩
          obtain ⟨t₁, g₁, rfl⟩ := (h.fit.region h.kernel ht₀).1 h₁
          obtain ⟨t₂, g₂, e⟩ := (h.fit.region h.kernel hk₀).1 h₂
          exact ⟨t₁, g₁, h.fit.injP t₂ (region_lt g₂) t₁ (region_lt g₁) e ▸ g₂⟩
  | transfer i a j b =>
    obtain ⟨ha, hb⟩ := ht i a j b rfl
    simp only [carry] at hc
    split at hc
    · rename_i hp
      obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 hc
      refine .borne hl ⟨hq k' rfl, .inl ⟨(h.fit.part h.kernel ha).2 ⟨k, rfl, hp⟩, ?_⟩⟩
      show corr st.S.P (r.q a) (r.q b) (r.q k) = _
      rw [(h.fit.corr h.kernel ha hb _ k (Nat.lt_succ_self _) hk₀).1, hk']; rfl
    · rename_i hp
      refine stay hc hq fun ho => ⟨ho, .inr ⟨fun hp' => ?_, rfl⟩⟩
      obtain ⟨t, e, ht'⟩ := (h.fit.part h.kernel ha).1 hp'
      exact hp (h.fit.injP k hk₀ t ht'.1 e ▸ ht')
  | derive | release | readV | follow | install | pure => exact stay hc hq fun ho => ⟨ho, rfl⟩
  | _ => cases hc

/-- **A request of the plan on roles is a request of the plan that is executed**, legal and disciplined, and leads to the points of the next data. -/
theorem act_sound (hW : Owes W G r B c) {R R' : Run} {h : Head Θf Empty} {x : Option Nat} (ha : G.act R h x = some R') : Asks W mc c (At r c G.n B R) (onHead (LVal.on r) h) x (At r c G.n B R') := by
  unfold Stage.act at ha
  split at ha
  · rename_i hc
    obtain ⟨hlit, hpl, hdisc, hrl⟩ := hc
    split at ha
    · rename_i d hd
      obtain ⟨M, hM, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨du, hdu, ha⟩ := Option.bind_eq_some_iff.1 ha
      split at ha
      · rename_i hch
        cases ha
        refine ⟨fun l pt hat => ?_, routesOn r (G.routes h), fun l pt hat => ?_⟩
        · obtain ⟨hpay, α, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hat
          have he : onHead (LVal.on r) h = onHead (LVal.on ⟨α, r.q, r.v⟩) h := (head_agree (P := inside G.n) (fun v hv => (on_agree h₁ hv).symm) hlit)
          have hreq := request_on h₅ hpl hd
          obtain ⟨g₁, g₂, g₃⟩ := next_sound h₃ h₄ hW.known hM (fun b hb => hW.out b hb R l α pt.st h₃ h₈) (fun e => by rw [hW.sub] at e; cases e)
          refine ⟨d.on ⟨α, r.q, r.v⟩, by rw [he]; exact hreq, g₁, g₂, fun o w st' ho hs => ?_⟩
          obtain ⟨α', k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := g₃ mc o w st' ho hs
          have hin : ∀ {v : LVal}, inside R.p.A.length v = true → LVal.on ⟨α, r.q, r.v⟩ v = LVal.on ⟨α', r.q, r.v⟩ v := fun hv => (on_agree (r := ⟨α, r.q, r.v⟩) k₁ hv).symm
          have hat : ∀ b ∈ B, Serving b ⟨M.p, M.V, bindOn R.env x M.v, if d.grows then some R.p.A.length else R.last, du, R.solid, R.units⟩ c α' r.q (l ++ [Rec.of c (d.on ⟨α, r.q, r.v⟩) o pt.st st']) st' := fun b hb => by
            obtain ⟨s₁, s₂, s₃, s₄⟩ := h₈ b hb
            obtain ⟨b₁, b₂⟩ := hW.base b hb
            have w' := k₇ s₁
            have hkept : ∀ k < b.C.q.P.length, k ∉ b.C.eff → st'.V (b.r.q k) = b.st.V (b.r.q k) := fun k hk hn => by
              rw [← s₂ k hk hn, ← s₁.old.2 k hk]
              exact k₆ k (Nat.lt_of_lt_of_le hk s₁.sizes.2.2) fun hm => hn (b₂ ▸ hch.1 k hm (by rw [b₁]; exact hk))
            refine ⟨w', hkept, fun y hy t ht hn => ?_, fun e he => ?_⟩
            · rcases List.mem_append.1 hy with hy | hy
              · exact s₃ y hy t ht hn
              · cases List.mem_singleton.1 hy
                show st'.V t = b.st.V t
                by_cases hin : ∃ k < b.C.q.P.length, t = b.r.q k
                · obtain ⟨k, hk, rfl⟩ := hin
                  exact hkept k hk fun hm => hn k hm rfl
                · exact (w'.spares.cells t ht fun k hk e => hin ⟨k, hk, e⟩).2.2.2
            · obtain ⟨e₀, he₀, hf⟩ := (eachOne_some hdu).1 e he
              have hcr := s₄ e₀ he₀
              obtain ⟨k₀, cur⟩ := e₀
              cases cur with
              | none => cases hf; exact .after hcr
              | some k =>
                obtain ⟨nxt, hnx, hf⟩ := Option.bind_eq_some_iff.1 hf
                have hk₀ : k < R.p.P.length := by split at hnx <;> first | assumption | cases hnx
                rw [ite_eq_left hk₀] at hnx
                have hw₀ : ∀ i t v, d = .write i t [v] → t < R.p.P.length ∧ footprint R.p.P t = [t] := fun i t v e => by
                  subst e
                  simp only [next] at hM
                  split at hM
                  · rename_i hp; exact ⟨hp.1.2.1, hp.1.2.2.2.1⟩
                  · cases hM
                have ht₀ : ∀ i a j b, d = .transfer i a j b → a < R.p.P.length ∧ b < R.p.P.length := fun i a j b e => by
                  subst e
                  simp only [next] at hM
                  split at hM
                  · rename_i hp; exact ⟨hp.1.1.1, hp.1.1.2.1⟩
                  · cases hM
                cases nxt with
                | none =>
                  dsimp only at hf
                  split at hf
                  · rename_i hq
                    cases hf
                    exact carried h₃ hk₀ hnx nofun (fun _ => not_owing hq.1.1 hq.1.2 k₄ k₅ hW.known.reads hq.2) hW.known.reads hw₀ ht₀ hcr
                  · cases hf
                | some k' =>
                  dsimp only at hf
                  split at hf
                  · rename_i hq
                    cases hf
                    exact carried h₃ hk₀ hnx (fun k'' e => by cases e; exact hq.owing (R := ⟨M.p, M.V, [], none, [], false, []⟩) k₄ k₅ hW.known.reads) nofun hW.known.reads hw₀ ht₀ hcr
                  · cases hf
          refine ⟨by rw [k₃], (hW.owed _).2 fun b hb => (hat b hb).prefixes, hpay, α', fun i hi => (k₁ i (Nat.lt_of_lt_of_le hi h₂)).trans (h₁ i hi), Nat.le_trans h₂ k₂, k₄, k₅, fun y => ?_, fun t ht => ?_, fun i hi => ?_, hat, ?_⟩
          rotate_left 3
          · obtain ⟨z₁, z₂⟩ := next_sizes hM
            obtain ⟨z₃, z₄⟩ := succ_sizes hM hs
            exact h₉.act k₁ k₈ z₁ z₂ z₃ z₄
          · show ControlFlow.bind pt.env x w.2 y = _
            rw [look_bind, k₃]
            cases x with
            | none =>
              show pt.env y = (look R.env y).map _
              rw [h₅ y]
              cases hl : look R.env y with
              | none => rfl
              | some v => exact congrArg some (hin (look_inside h₆ hl))
            | some x =>
              cases hv : M.v with
              | none =>
                show pt.env y = (look R.env y).map _
                rw [h₅ y]
                cases hl : look R.env y with
                | none => rfl
                | some v => exact congrArg some (hin (look_inside h₆ hl))
              | some v =>
                show (if y = x then some (LVal.on ⟨α', r.q, r.v⟩ v) else pt.env y) = (if y = x then some v else look R.env y).map _
                split
                · rfl
                · rw [h₅ y]
                  cases hl : look R.env y with
                  | none => rfl
                  | some v => exact congrArg some (hin (look_inside h₆ hl))
          · have old : ∀ t ∈ R.env, inside M.p.A.length t.2 = true := fun t ht => inside_mono k₂ (h₆ t ht)
            cases x with
            | none => exact old t ht
            | some x =>
              cases hv : M.v with
              | none => rw [hv] at ht; exact old t ht
              | some v =>
                rw [hv] at ht
                rcases List.mem_cons.1 ht with rfl | ht
                · exact hch.2 v hv
                · exact old t ht
          · by_cases hg : d.grows = true
            · rw [ite_eq_left hg] at hi k₈
              cases hi
              refine ⟨?_, k₈⟩
              cases d with
              | derive i q m =>
                simp only [next] at hM
                split at hM
                · cases hM; simp [Pat.derive]
                · cases hM
              | _ => cases hg
            · rw [ite_eq_right hg] at hi k₈
              obtain ⟨hi₁, hi₂⟩ := h₇ i hi
              exact ⟨Nat.lt_of_lt_of_le hi₁ k₂, by rw [k₁ i hi₁, hi₂, k₈]⟩
        · obtain ⟨-, α, h₁, h₂, h₃, -, h₅, -⟩ := hat
          intro e he
          rw [hW.dest] at he
          obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 he
          have := h₃.fit.disciplined h₃.kernel h₅ (hdisc d' hd')
          rw [h₁ d' (hW.low d' hd')] at this
          have e₁ : onHead (LVal.on r) h = onHead (LVal.on ⟨α, r.q, r.v⟩) h := (head_agree (P := inside G.n) (fun v hv => (on_agree h₁ hv).symm) hlit)
          have e₂ : routesOn r (G.routes h) = routesOn ⟨α, r.q, r.v⟩ (G.routes h) := List.map_congr_left fun R hR => (opds_agree (P := inside G.n) (fun v hv => (on_agree h₁ hv).symm) (List.all_eq_true.1 hrl R hR))
          rw [e₁, e₂]; exact this
      · cases ha
    · cases ha
  · cases ha

/-! ## A call -/

/-- The code of the caller for a code of the case. -/
def Hint.code (H : Hint) (v : Nat) : Nat := if v < 50 then v else (H.codes.lookup v).getD 0

/-- The roles of the case, as roles of the caller. -/
def Hint.sense (H : Hint) : Sense := ⟨(H.ia.getD · 0), (H.iq.getD · 0), H.code⟩

/-- The sum of two codes of the caller. -/
def Known.adds (K : Known) (x y z : Nat) : Prop := (x < 50 ∧ y < 50 ∧ z < 49 ∧ z = x + y) ∨ (x, y, z) ∈ K.sums

instance (K : Known) (x y z : Nat) : Decidable (K.adds x y z) := by unfold Known.adds; infer_instance

/-- The contents of the caller are those that the case asks for. -/
def Hint.fills (H : Hint) (C : Case) (V : List (Option Nat)) : Prop := ∀ k < C.q.P.length, match C.V.getD k none with
  | some v => V.getD (H.iq.getD k 0) none = some (H.code v)
  | none => V.getD (H.iq.getD k 0) none ≠ some 49

instance (H : Hint) (C : Case) (V : List (Option Nat)) : Decidable (H.fills C V) := by
  unfold Hint.fills
  refine @Nat.decidableBallLT _ _ fun k _ => ?_
  split <;> infer_instance

/-- The operands `t` of the site are those of the case, and are bound as the signature asks (B4.4.1; B4.7.1). -/
def Hint.binds (H : Hint) (T : Terms) (C : Case) (t : Entering) (R : Run) : Prop := (C.t.on H.sense = t ∧ t.Fits T.sig) ∧ (∀ b ∈ t.bindings T.sig, R.p.binds b) ∧ (∀ a ∈ t.ceded T.sig, ∃ b ∈ t.bindings T.sig, b.auth = a) ∧
  ∀ d ∈ t.dest, (∃ b ∈ t.bindings T.sig, b.auth = d.1 ∧ b.place = d.2 ∧ b.mode = .modify) ∧ R.last = some d.1

instance (H : Hint) (T : Terms) (C : Case) (t : Entering) (R : Run) : Decidable (H.binds T C t R) := by unfold Hint.binds; infer_instance

/-- The pattern of the case is the part of that of the caller that the site yields. -/
def Hint.gives (H : Hint) (T : Terms) (C : Case) (t : Entering) (R : Run) : Prop := R.p.cedes C.q (t.ceded T.sig) H.ia H.iq ∧ (∀ a ∈ t.ceded T.sig, ∃ j < C.q.A.length, H.ia.getD j 0 = a ∧ C.q.hides j) ∧ C.q.returns C.q' ∧ (R.p.resume C.q C.q' H.ia H.iq).descends

instance (H : Hint) (T : Terms) (C : Case) (t : Entering) (R : Run) : Decidable (H.gives T C t R) := by unfold Hint.gives; infer_instance

/-- What the case asks of the contents and of the places, and what the caller has declared of its own effects. -/
def Hint.meets (H : Hint) (G : Stage) (C : Case) (R : Run) : Prop := (H.fills C R.V ∧ (∀ x ∈ C.sums, G.K.adds (H.code x.1) (H.code x.2.1) (H.code x.2.2)) ∧ ∀ e ∈ H.codes, e.2 ≠ 49) ∧
  (∀ x ∈ C.near, G.K.next (H.iq.getD x.1 0) x.2 = true ∧ H.iq.getD (x.1 + x.2) 0 = H.iq.getD x.1 0 + x.2) ∧ (∀ k ∈ C.eff, k < C.q.P.length ∧ (H.iq.getD k 0 < G.m → H.iq.getD k 0 ∈ G.eff)) ∧ ∀ k ∈ C.homes, R.p.s.pframe (H.iq.getD k 0) = some 1

instance (H : Hint) (G : Stage) (C : Case) (R : Run) : Decidable (H.meets G C R) := by unfold Hint.meets; infer_instance

/-- The function that the site names or selects, with its signature (B6.12.1). -/
def names (T : Terms) (f : Nat) : Callee → Prop
  | .code _ => True
  | .held _ s => s = T.sig ∧ f < 50

instance (T : Terms) (f : Nat) (fn : Callee) : Decidable (names T f fn) := by cases fn <;> unfold names <;> infer_instance

/-- The data after the call: the contents that the case does not change are as before, known or not. -/
def Run.after (R : Run) (H : Hint) (C : Case) : Run where
  p := R.p.resume C.q C.q' H.ia H.iq
  V := (List.range R.p.P.length).map fun r => match rank (H.iq.getD · 0) 0 C.q.P.length r with
    | some k => if k ∈ C.eff then (C.V'.getD k none).map H.code else R.V.getD r none
    | none => R.V.getD r none
  env := R.env
  units := R.units

/-- **A call of the plan on roles**, by the public contract of its function only. -/
def Stage.call (G : Stage) (R : Run) (cl : Call) : Option Run :=
  if callAll (inside G.n) cl = true ∧ R.duties = [] then
    (G.hints.find? fun H => decide (H.site = cl.site)).bind fun H => (cl.bound (look R.env)).bind fun t => (cl.fn.target (look R.env)).bind fun f => (G.terms f).bind fun T => (T.cases[H.case]?).bind fun C =>
      if (names T f cl.fn ∧ G.ties f t R.p R.V = true ∧ ∀ d ∈ G.dest, d ∉ t.ceded T.sig) ∧ H.binds T C t R ∧ H.gives T C t R ∧ H.meets G C R then some (R.after H C) else none
  else none

/-- What the activation has not changed is as before its O6. -/
theorem Serving.still {b : Base} {R : Run} {α π : Nat → Nat} {h : Past Θf Empty} {st : Shared} (hs : Serving b R c α π h st) {t : Nat} (ht : t < b.st.S.P.length) (hn : ∀ k ∈ b.C.eff, t ≠ b.r.q k) : st.V t = b.st.V t := by
  by_cases hin : ∃ k < b.C.q.P.length, t = b.r.q k
  · obtain ⟨k, hk, rfl⟩ := hin
    exact hs.kept k hk fun hm => hn k hm rfl
  · exact (hs.within.spares.cells t ht fun k hk e => hin ⟨k, hk, e⟩).2.2.2

theorem Hint.code_small {H : Hint} (hr : Reads r.v) (h : ∀ e ∈ H.codes, e.2 ≠ 49) : Reads fun v => r.v (H.code v) := fun v => by
  have mem : ∀ {l : List (Nat × Nat)} {x : Nat}, l.lookup v = some x → (v, x) ∈ l := fun {l x} => by
    induction l with
    | nil => exact nofun
    | cons a l ih =>
      intro hl
      rw [List.lookup_cons] at hl
      split at hl
      · rename_i e; cases hl; obtain ⟨a₁, a₂⟩ := a; have : v = a₁ := by simpa using e
        rw [this]; exact .head _
      · exact .tail _ (ih hl)
  by_cases hv : v < 50
  · rw [ite_eq_left hv]; show r.v (H.code v) = v; rw [show H.code v = v from ite_eq_left hv]; exact hr.lit hv
  · rw [ite_eq_right hv]; show r.v (H.code v) < 49; rw [show H.code v = (H.codes.lookup v).getD 0 from ite_eq_right hv]
    have key : (H.codes.lookup v).getD 0 ≠ 49 := by
      cases hl : H.codes.lookup v with
      | none => decide
      | some x => exact h _ (mem hl)
    have := hr ((H.codes.lookup v).getD 0)
    split at this <;> omega

/-- **A call of the plan on roles is a call of the plan that is executed** (B4.3): its operands satisfy the public condition and the precondition of its function, and each state that the contract admits after it is one of the next data. -/
theorem call_sound (hW : Owes W G r B c) {R R' : Run} {cl : Call} (ha : G.call R cl = some R') : Calling W c (At r c G.n B R) (onCall (LVal.on r) cl) (At r c G.n B R') := by
  unfold Stage.call at ha
  split at ha
  · rename_i hlit
    obtain ⟨hlit, hdu⟩ := hlit
    obtain ⟨H, -, ha⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨t, ht, ha⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨f, hf, ha⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨T, hT, ha⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨C, hC, ha⟩ := Option.bind_eq_some_iff.1 ha
    split at ha
    · rename_i hc
      cases ha
      obtain ⟨⟨hnm, htie, hspare⟩, ⟨⟨harg, hfit⟩, hb, hceded, hdest⟩, ⟨hced, hhide, hret, hdesc⟩, ⟨⟨hfill, hsum, hcode⟩, hnear, heff, hhome⟩⟩ := hc
      have hK := hW.pacts f T hT
      refine ⟨T.pact, ?_, fun s => ⟨[], fun l pt hat => ?_⟩, fun l pt hat => ?_⟩
      · cases hfn : cl.fn with
        | code g => rw [hfn] at hf; cases hf; show Presented _ (onCallee _ cl.fn) _; rw [hfn]; exact hK
        | held d s => rw [hfn] at hnm; show Presented _ (onCallee _ cl.fn) _; rw [hfn]; exact hnm.1.symm
      · obtain ⟨-, α, h₁, h₂, h₃, -, h₅, -⟩ := hat
        intro e he
        rw [hW.dest] at he
        obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 he
        refine ⟨[], rfl, fun d hd => ⟨nofun, nofun, ?_⟩⟩
        rw [show onCall (LVal.on r) cl = onCall (LVal.on ⟨α, r.q, r.v⟩) cl from call_agree (P := inside G.n) (fun v hv => (on_agree h₁ hv).symm) hlit] at hd
        have hd : ((onCall (LVal.on ⟨α, r.q, r.v⟩) cl).bound pt.env).bind (fun t => if t.Fits T.sig then some (Req.core (.enter (t.ceded T.sig) s) : Req Θf Empty) else none) = some (.core d) := hd
        rw [bound_on h₅, ht] at hd
        simp only [Option.map_some, Option.bind_some] at hd
        split at hd <;> cases hd
        rintro (hm | hm)
        · have hm : r.a d' ∈ (t.on ⟨α, r.q, r.v⟩).ceded T.sig := hm
          rw [Entering.ceded_on] at hm
          obtain ⟨a, ha, e⟩ := List.mem_map.1 hm
          have hal : a < R.p.A.length := by
            obtain ⟨b, hb', rfl⟩ := hceded a ha; exact (hb b hb').1.1.2
          have e : α a = α d' := by rw [h₁ d' (hW.low d' hd')]; exact e
          exact hspare d' hd' (h₃.fit.injA a hal d' (Nat.lt_of_lt_of_le (hW.low d' hd') h₂) e ▸ ha)
        · exact hm
      · obtain ⟨hpay, α, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hat
        have hv := hW.known.reads
        have hcl : onCall (LVal.on r) cl = onCall (LVal.on ⟨α, r.q, r.v⟩) cl := call_agree (P := inside G.n) (fun v hv => (on_agree h₁ hv).symm) hlit
        let r' : Sense := ⟨fun j => α (H.ia.getD j 0), fun k => r.q (H.iq.getD k 0), fun v => r.v (H.code v)⟩
        have hon : t.on ⟨α, r.q, r.v⟩ = C.t.on r' := by
          have one : ∀ v : LVal, (v.on H.sense).on ⟨α, r.q, r.v⟩ = v.on r' := fun v => by cases v <;> simp [LVal.on, Hint.sense, r', Function.comp_def]
          rw [← harg]
          unfold Entering.on
          simp only [List.map_map, Option.map_map, Function.comp_def, one]
          rfl
        have hseen := h₃.cede hced
        have hPe : (entry pt.st.S c ((t.ceded T.sig).map α)).P = pt.st.S.P := List.append_nil _
        have hleaf : ∀ {k}, k < C.q.P.length → isLeaf C.q.P k → isLeaf R.p.P (H.iq.getD k 0) := fun {k} hk hl => by
          have := (hseen.leaf hk).2 hl
          rw [hPe] at this
          exact (h₃.fit.leaf (hced.2.2.1.1 k hk).1).1 this
        have hiq : ∀ {k}, k < C.q.P.length → H.iq.getD k 0 < R.p.P.length := fun hk => (hced.2.2.1.1 _ hk).1
        have hlt : ∀ {k}, k < C.q.P.length → r.q (H.iq.getD k 0) < pt.st.S.P.length := fun hk => h₃.fit.lenP _ (hiq hk)
        have hoff : Offered C r' T.sig c (t.on ⟨α, r.q, r.v⟩) pt.st := by
          refine ⟨hon, by rw [Entering.ceded_on]; exact hseen, h₃.calm (hced.1.1 hret.1.1), h₃.live, fun a ha y hy => ?_, fun k hk hl => ?_, Hint.code_small hv hcode, fun x hx => ?_, fun x hx => ?_, fun k hk => h₃.fit.frame (pframe_iff.1 (hhome k hk))⟩
          · rw [Entering.ceded_on] at ha
            obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha
            obtain ⟨b, hb', rfl⟩ := hceded a₀ ha₀
            obtain ⟨⟨h₁, -⟩, -, g⟩ := hb b hb'
            obtain ⟨z, hz⟩ : ∃ z, R.p.A[b.auth]? = some z := ⟨_, List.getElem?_eq_getElem h₁.2⟩
            rw [hz] at g
            obtain ⟨y', hy', -, hr⟩ := h₃.fit.row _ z h₁.1 hz
            cases hy'.symm.trans hy
            obtain ⟨-, -, -, h, -⟩ := hr g.1
            rw [g.2.2.1] at h; exact h
          · have h₀ := h₄ _ (hiq hk) (hleaf hk hl)
            have hf₀ := hfill k hk
            cases hcv : C.V.getD k none with
            | none =>
              rw [hcv] at hf₀
              show pt.st.V (r.q (H.iq.getD k 0)) ≠ some 49
              exact fun e => hf₀ ((h₄.due hv (hiq hk) (hleaf hk hl)).1 e)
            | some v =>
              rw [hcv] at hf₀
              have hf₀ : R.V.getD (H.iq.getD k 0) none = some (H.code v) := hf₀
              rw [hf₀] at h₀; exact h₀
          · show r.v (H.code x.2.2) = r.v (H.code x.1) + r.v (H.code x.2.1) ∧ r.v (H.code x.2.2) < 49
            rcases hsum x hx with ⟨g₁, g₂, g₃, g₄⟩ | hm
            · rw [hv.lit g₁, hv.lit g₂, hv.lit (Nat.lt_succ_of_lt g₃)]; exact ⟨g₄, g₃⟩
            · exact hW.known.sums _ hm
          · obtain ⟨g₁, g₂⟩ := hnear x hx
            show r.q (H.iq.getD (x.1 + x.2) 0) = r.q (H.iq.getD x.1 0) + x.2
            rw [g₂]; exact hW.known.near _ _ g₁
        -- what the callee does along its prefixes
        have hpre : ∀ (b : Base), b ∈ B → ∀ h : Past Θf Empty, Unchanged C r' pt.st h → Unchanged b.C b.r b.st (l ++ h) := fun b hb h hu x hx t' ht' hn => by
          have hs := h₈ b hb
          obtain ⟨b₁, b₂⟩ := hW.base b hb
          rcases List.mem_append.1 hx with hx | hx
          · exact hs.prefixes x hx t' ht' hn
          · refine (hu x hx t' (Nat.lt_of_lt_of_le ht' hs.within.grown.1.len) fun k hk e => ?_).trans (hs.still ht' hn)
            obtain ⟨g₁, g₂⟩ := heff k hk
            have e : t' = r.q (H.iq.getD k 0) := e
            by_cases hm : H.iq.getD k 0 < G.m
            · exact hn _ (b₂ ▸ g₂ hm) (by rw [e]; exact hs.within.old.2 _ (b₁ ▸ hm))
            · have := hs.within.new.2 _ (hiq g₁) (by rw [← b₁]; exact Nat.le_of_not_lt hm)
              omega
        refine ⟨t.on ⟨α, r.q, r.v⟩, by rw [hcl, bound_on h₅, ht]; rfl, ⟨f, ?_, hK, hW.assoc f t R.p R.V α pt.st htie h₃ h₄⟩, h₃.admits hfit hb hceded (fun d hd => (hdest d hd).1) (fun d hd => (h₇ d.1 (hdest d hd).2).2) hced (fun a ha => let ⟨j, _, h⟩ := hhide a ha; ⟨j, h⟩) (fun e => by rw [hret.1.1] at e; cases e),
          (H.case, r'), ⟨C, hC, hoff⟩, fun h hd => (hW.owed _).2 fun b hb => hpre b hb h (hd C hC), fun _ => id, fun i h st' _ hpost _ _ => ?_⟩
        · cases hfn : cl.fn with
          | code g => rw [hfn] at hf; show (onCallee _ cl.fn).target _ = _; rw [hfn]; exact hf
          | held d s =>
            rw [hfn] at hf hnm
            show (onCallee _ cl.fn).target _ = _
            rw [hfn]
            have hd : (onOpd (LVal.on r) d) = onOpd (LVal.on ⟨α, r.q, r.v⟩) d := opd_agree (P := inside G.n) (fun v hv => (on_agree h₁ hv).symm) (by
              have := hlit; unfold callAll at this; rw [hfn] at this; simp only [Bool.and_eq_true] at this; exact this.1.1.1)
            show ((onOpd (LVal.on r) d).eval pt.env).bind LVal.one? = some f
            have hf : ((d.eval (look R.env)).bind LVal.one?) = some f := hf
            rw [hd, eval_on h₅]
            cases he : d.eval (look R.env) with
            | none => rw [he] at hf; cases hf
            | some v =>
              rw [he] at hf
              match v, hf with
              | .data [n], hf => cases hf; exact congrArg some (hv.lit hnm.2)
        · obtain ⟨C', hC', -, -, hret'⟩ := hpost
          cases (show T.cases[H.case]? = some C' from hC').symm.trans hC
          obtain ⟨⟨α', hL⟩, -, hcont, -, hkept, hpref⟩ := hret'
          have hnew := h₃.resume hced hret hdesc hL
          have hlen : (R.p.resume C.q C.q' H.ia H.iq).A.length = R.p.A.length + (C.q'.A.length - C.q.A.length) := by simp [Pat.resume]
          have hlenA : R.p.A.length ≤ (R.p.resume C.q C.q' H.ia H.iq).A.length := by rw [hlen]; exact Nat.le_add_right ..
          have hinj := h₃.fit.injP
          have hq' : C.q'.P = C.q.P := hret.2.1.1
          -- the rest of the pattern of the caller
          have away : ∀ {x}, x < R.p.P.length → (∀ k < C.q.P.length, H.iq.getD k 0 ≠ x) → st'.V (r.q x) = pt.st.V (r.q x) := fun {x} hx hn =>
            (hL.spares.cells _ (h₃.fit.lenP x hx) fun k hk e => hn k hk (hinj _ (hiq hk) x hx e.symm)).2.2.2
          have hin : ∀ {v : LVal}, inside R.p.A.length v = true → LVal.on ⟨α, r.q, r.v⟩ v = LVal.on ⟨joint α α' R.p.A.length C.q.A.length, r.q, r.v⟩ v := fun hv => (on_agree (r := ⟨α, r.q, r.v⟩) (fun i hi => joint_old hi) hv).symm
          have hsp : Spares R.p α r.q pt.st st' := by
            refine ⟨fun b y hy ho => hL.spares.rows b y hy fun j hj e => ho (H.ia.getD j 0) ⟨(hced.2.2.2.1.2.1 j hj.2 hj.1).1, (hced.2.1 j hj.2).1⟩ e, hL.spares.spots, fun x hx hn => hL.spares.cells x hx fun k hk => hn _ (hiq hk), hL.spares.pins⟩
          have hat : ∀ b ∈ B, Serving b (R.after H C) c (joint α α' R.p.A.length C.q.A.length) r.q (l ++ h) st' := fun b hb => by
            have hs := h₈ b hb
            obtain ⟨b₁, b₂⟩ := hW.base b hb
            refine ⟨?_, fun k hk hn => ?_, hpre b hb h hpref, ?_⟩
            · refine hs.within.step hsp ⟨rfl, hlenA, rfl⟩ ⟨fun i hi => joint_old hi, fun i hi hge => ?_⟩ (fun b' hb' hab => ?_) (fun x z hx hz => ?_) hL.grown hL.stacks
              · have hi : i < (R.p.resume C.q C.q' H.ia H.iq).A.length := hi
                rw [hlen] at hi
                obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
                have e : R.p.A.length + j = R.p.A.length + ((C.q.A.length + j) - C.q.A.length) := by omega
                rw [e, joint_new (Nat.le_add_right ..)]
                exact hL.new _ (by omega) (Nat.le_add_right ..)
              · obtain ⟨j, hj, rfl⟩ := hL.only b' hb' hab
                have hjl : C.q.A.length ≤ j := Nat.le_of_not_lt fun hlt => by
                  rw [hL.same j hlt] at hb'
                  have := h₃.fit.lenA _ (hced.2.1 j hlt).1
                  have hb' : pt.st.S.A.length ≤ α (H.ia.getD j 0) := hb'
                  omega
                have hx : R.p.ext ≤ R.p.A.length := Nat.le_of_not_lt fun e => Nat.lt_irrefl _ (h₃.fit.extern _ e).1
                refine ⟨R.p.A.length + (j - C.q.A.length), ⟨Nat.le_trans hx (Nat.le_add_right ..), ?_⟩, (joint_new hjl).symm⟩
                show _ < (R.p.resume C.q C.q' H.ia H.iq).A.length
                rw [hlen]; have := hj.2; omega
              · obtain ⟨e₁, e₃⟩ := hL.lodged x z hx hz
                exact ⟨e₁.mono (Nat.le_of_lt hs.within.grown.2.2) hs.within.grown.1.len, e₃⟩
            · rw [← hs.kept k hk hn, ← hs.within.old.2 k hk]
              have hkR : k < R.p.P.length := Nat.lt_of_lt_of_le hk hs.within.sizes.2.2
              by_cases hin' : ∃ j < C.q.P.length, H.iq.getD j 0 = k
              · obtain ⟨j, hj, rfl⟩ := hin'
                exact hkept j hj fun hm => hn (b₂ ▸ (heff j hm).2 (by rw [b₁]; exact hk))
              · exact away hkR fun j hj e => hin' ⟨j, hj, e⟩
            · show ∀ d ∈ [], _
              nofun
          refine ⟨(hW.owed _).2 fun b hb => (hat b hb).prefixes, hpay, _, fun i hi => (joint_old (Nat.lt_of_lt_of_le hi h₂)).trans (h₁ i hi), Nat.le_trans h₂ hlenA, hnew, fun x hx hl => ?_, fun y => ?_, fun e he => inside_mono hlenA (h₆ e he), nofun, hat, nofun, fun i hi => have ⟨g₁, g₂⟩ := h₉.2 i hi; ⟨Nat.lt_of_lt_of_le g₁ hlenA, (joint_old g₁).trans g₂⟩⟩
          · have hx : x < R.p.P.length := hx
            have hl : isLeaf R.p.P x := hl
            have hVx : (R.after H C).V.getD x none = _ := getD_range hx
            rw [hVx]
            cases hrk : rank (H.iq.getD · 0) 0 C.q.P.length x with
            | none =>
              dsimp only
              rw [away hx fun k hk => rank_none hrk k hk (Nat.zero_le _)]; exact h₄ x hx hl
            | some k =>
              obtain ⟨g₁, -, rfl⟩ := rank_some hrk
              dsimp only
              by_cases hke : k ∈ C.eff
              case neg => rw [ite_eq_right hke, show st'.V (r.q (H.iq.getD k 0)) = pt.st.V (r.q (H.iq.getD k 0)) from hkept k g₁ hke]; exact h₄ _ hx hl
              rw [ite_eq_left hke]
              have hlk : isLeaf C.q'.P k := by
                rw [hq']
                have := (h₃.fit.leaf hx).2 hl
                rw [← hPe] at this
                exact (hseen.leaf g₁).1 this
              have := hcont k (by rw [hq']; exact g₁) hlk
              cases hcv : C.V'.getD k none with
              | none => rw [hcv] at this; exact this
              | some v => rw [hcv] at this; exact this
          · show pt.env y = (look R.env y).map _
            rw [h₅ y]
            cases hl : look R.env y with
            | none => rfl
            | some v => exact congrArg some (hin (look_inside h₆ hl))
    · cases ha
  · cases ha

/-! ## The unit of a scope (B2.1.4–5) -/

/-- The witnesses `us` spare the role `d`, and agree with the pattern (B4.6.2). -/
def Pat.witnesses (p : Pat) (us : List Use) (d : Nat) : Prop := d < p.A.length ∧ ∀ u ∈ us, u.Agrees p.s ∧ u.inside p ∧ d ∉ u.need.auth :: u.route

instance (p : Pat) (us : List Use) (d : Nat) : Decidable (p.witnesses us d) := by unfold Pat.witnesses; infer_instance

theorem Fit.witnesses {p : Pat} {α π ν : Nat → Nat} {S : SC} (h : Fit p α π S c) (hk : KInvCA S) {us : List Use} {d : Nat} (hd : p.witnesses us d) : ∀ u ∈ us.map (Use.on ⟨α, π, ν⟩), u.Agrees (S.view c) ∧ α d ∉ u.need.auth :: u.route := fun u' hu' => by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
  obtain ⟨h₁, h₂, h₃⟩ := hd.2 u hu
  refine ⟨h.agrees hk h₁ h₂, fun hm => ?_⟩
  have e : (Use.on ⟨α, π, ν⟩ u).need.auth :: (Use.on ⟨α, π, ν⟩ u).route = (u.need.auth :: u.route).map α := by obtain ⟨n, R⟩ := u; cases n <;> rfl
  rw [e] at hm
  obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
  exact h₃ (h.injA x (h₂.1 x hx).2 d hd.1 e ▸ hx)

/-- The witnesses of the provider and of the owner of a unit, held by the frame. -/
def provided (t o : Nat × Nat) : List Use := [⟨.access t.1 [t.2] .modify, []⟩, ⟨.access o.1 [o.2] .modify, []⟩]

/-- **The O14 of a unit on roles** (B2.1.4; B2.2.1): its owner is a place that the activation has created, and no call has been made. -/
def Stage.opens (G : Stage) (R : Run) (u : UnitDecl) : Option (Run × Nat) :=
  if (Opd.All (inside G.n) u.prov = true ∧ Opd.All (inside G.n) u.owner = true) ∧ R.solid = true ∧ R.duties = [] then
    ((u.prov.eval (look R.env)).bind LVal.desig?).bind fun t => ((u.owner.eval (look R.env)).bind LVal.desig?).bind fun o =>
      if (R.p.allots t.2 o.2 u.shape ∧ R.V.length = R.p.P.length) ∧ G.m ≤ o.2 ∧ (∀ d ∈ G.dest, R.p.witnesses (provided t o) d) ∧ ∀ x ∈ u.parts, x.2 < u.shape.length then
        some ({ p := R.p.extend (.place o.2) u.shape
                V := R.V ++ List.replicate u.shape.length none
                env := (u.parts.map fun x => (x.1, .desig R.p.A.length (R.p.P.length + x.2))).reverse ++ R.env
                solid := true
                units := R.p.A.length :: R.units }, o.2)
      else none
  else none

/-- **The O13 of the unit** whose root is the role `k` and whose root authority is the role `i`, which the place designated by `o` holds (B2.1.5): it owes no end. -/
def Stage.shuts (G : Stage) (R : Run) (o : Opd) (k i : Nat) : Option Run :=
  if Opd.All (inside G.n) o = true then ((o.eval (look R.env)).bind LVal.desig?).bind fun t => if (R.p.releasesUnit k i ∧ R.duties = []) ∧ i ∈ R.units ∧ (∀ x < R.p.P.length, R.p.unit k x → G.m ≤ x ∧ (isLeaf R.p.P x → R.V.getD x none ≠ some 49)) ∧ ∀ d ∈ G.dest, R.p.witnesses [⟨.access i [k] .modify, [t.1]⟩] d then
    some { R with p := R.p.free k i, V := (List.range R.p.P.length).map fun x => if R.p.unit k x then none else R.V.getD x none, last := none }
  else none else none

theorem look_append {e : Names} : ∀ (l : List (Nat × LVal)) (y : Nat), look (l.reverse ++ e) y = install (look e) l y
  | [], _ => rfl
  | x :: l, y => by
    have : look (x :: e) = bind (look e) (some x.1) (some x.2) := funext fun y => look_bind (e := e) (x := some x.1) (v := some x.2) y
    rw [List.reverse_cons, List.append_assoc]
    exact (look_append (e := x :: e) l y).trans (by rw [this]; rfl)

/-- The bindings of values that stand for roles. -/
theorem install_on {φ : LVal → LVal} : ∀ {l : List (Nat × LVal)} {env env' : Env}, (∀ y, env y = (env' y).map φ) → ∀ y, install env (l.map fun x => (x.1, φ x.2)) y = (install env' l y).map φ
  | [], _, _, h, y => h y
  | x :: l, env, env', h, y => install_on (l := l) (env := bind env (some x.1) (some (φ x.2))) (env' := bind env' (some x.1) (some x.2)) (fun y => by
      show (if y = x.1 then some (φ x.2) else env y) = (if y = x.1 then some x.2 else env' y).map φ
      split
      · rfl
      · exact h y) y

/-- The unit that `opens` creates, for the interpretation `r`. -/
def unitOf (r : Sense) (R : Run) (o : Nat) : UnitRef := ⟨r.q R.p.P.length, r.a R.p.A.length, r.q o⟩

theorem opens_sound (hW : Owes W G r B c) {R R' : Run} {u : UnitDecl} {d : ScopeDecl} {o : Nat} (hu : d.unit = some u) (ha : G.opens R u = some (R', o)) :
    Opening W mc c (At r c G.n B R) (onScope (LVal.on r) d) { u with prov := onOpd (LVal.on r) u.prov, owner := onOpd (LVal.on r) u.owner } (unitOf r R o) (At r c G.n B R') := by
  unfold Stage.opens at ha
  split at ha
  · rename_i hc
    obtain ⟨⟨hl₁, hl₂⟩, hso, hdu⟩ := hc
    obtain ⟨t, ht, ha⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨o', ho, ha⟩ := Option.bind_eq_some_iff.1 ha
    split at ha
    · rename_i hc
      cases ha
      obtain ⟨⟨hal, hVl⟩, hm, hdis, hparts⟩ := hc
      have ev : ∀ {v : Opd} {x : Nat × Nat} {α : Nat → Nat} {env : Env}, (∀ i < G.n, α i = r.a i) → (∀ x, env x = (look R.env x).map (LVal.on ⟨α, r.q, r.v⟩)) → Opd.All (inside G.n) v = true → (v.eval (look R.env)).bind LVal.desig? = some x →
          ((onOpd (LVal.on r) v).eval env).bind LVal.desig? = some (α x.1, r.q x.2) := fun {v x α env} h₁ h₅ hl hx => by
        rw [opd_agree (φ := LVal.on r) (ψ := LVal.on ⟨α, r.q, r.v⟩) (P := inside G.n) (fun v hv => (on_agree h₁ hv).symm) hl, desig_on h₅, hx]; rfl
      refine ⟨⟨[[], []], fun l pt hat => ?_⟩, fun l pt hat => ?_⟩
      · obtain ⟨-, α, h₁, h₂, h₃, -, h₅, -⟩ := hat
        intro e he
        rw [hW.dest] at he
        obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 he
        have hw := h₃.fit.witnesses (ν := r.v) h₃.kernel (hdis d' hd')
        rw [h₁ d' (hW.low d' hd')] at hw
        refine ⟨(provided t o').map (Use.on ⟨α, r.q, r.v⟩), ?_, fun q hq => ⟨fun u hu => (hw u hu).1, fun u hu => (hw u hu).2, ?_⟩⟩
        · show ((((onOpd (LVal.on r) u.prov).eval pt.env).bind LVal.desig?).bind fun t => (((onOpd (LVal.on r) u.owner).eval pt.env).bind LVal.desig?).map _).bind _ = _
          rw [ev h₁ h₅ hl₁ ht, ev h₁ h₅ hl₂ ho]; rfl
        · have hq : ((((onOpd (LVal.on r) u.prov).eval pt.env).bind LVal.desig?).bind fun t => (((onOpd (LVal.on r) u.owner).eval pt.env).bind LVal.desig?).map fun o => (Demand.alloc t.2 o.2 u.shape : Demand Θf)).map Req.core = some (.core q) := hq
          rw [ev h₁ h₅ hl₁ ht, ev h₁ h₅ hl₂ ho] at hq
          cases hq; exact fun h => h.elim id id
      · obtain ⟨hpay, α, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hat
        obtain ⟨g₁, g₂, g₃⟩ := h₃.alloc hal
        refine ⟨.alloc (r.q t.2) (r.q o'.2) u.shape, ?_, g₁, g₂, fun ob w st' hob hs => ?_⟩
        · show (((onOpd (LVal.on r) u.prov).eval pt.env).bind LVal.desig?).bind (fun t => (((onOpd (LVal.on r) u.owner).eval pt.env).bind LVal.desig?).map _) = _
          rw [ev h₁ h₅ hl₁ ht, ev h₁ h₅ hl₂ ho]; rfl
        · obtain ⟨rfl, k₁, k₂⟩ := g₃ ob w st' hs
          obtain ⟨f₁, f₂, f₃⟩ := h₉.1 hso
          have hq : onto r.q R.p.P.length pt.st.S.P.length = r.q := funext fun k => by
            rcases Nat.lt_or_ge k R.p.P.length with h' | h'
            · exact onto_old h'
            · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'; rw [onto_new, f₃]
          rw [hq] at k₁
          have hx : R.p.ext ≤ R.p.A.length := Nat.le_of_not_lt fun e => Nat.lt_irrefl _ (h₃.fit.extern _ e).1
          have hA₀ : r.a R.p.A.length = pt.st.S.A.length := f₂ 0
          have hP₀ : r.q R.p.P.length = pt.st.S.P.length := f₃ 0
          have lA : (R.p.extend (.place o'.2) u.shape).A.length = R.p.A.length + 1 := by simp [Pat.extend, hal.2.2.2.2.2.1]
          have lP : (R.p.extend (.place o'.2) u.shape).P.length = R.p.P.length + u.shape.length := grafts_len
          obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
          have hS : st'.S = pt.st.S.set (allocEff (pt.st.S.view c) (r.q o'.2) (u.shape.at pt.st.S.P.length)) := hS
          have sP : st'.S.P.length = pt.st.S.P.length + u.shape.length := by
            rw [hS]; exact (congrArg List.length (shapeP_grafts _ _ _)).trans grafts_len
          have sA : st'.S.A.length = pt.st.S.A.length + 1 := by
            rw [hS]; show (pt.st.S.A ++ (rootIdx (u.shape.at pt.st.S.P.length).toShape).map _).length = _
            rw [rootIdx_tops, List.length_append, List.length_map, hal.2.2.2.2.2.1]
          have hαA : onto α R.p.A.length pt.st.S.A.length R.p.A.length = r.a R.p.A.length := by rw [hA₀]; exact onto_new (i := 0)
          have hat : ∀ b ∈ B, Serving b ⟨R.p.extend (.place o'.2) u.shape, R.V ++ List.replicate u.shape.length none, (u.parts.map fun x => (x.1, LVal.desig R.p.A.length (R.p.P.length + x.2))).reverse ++ R.env, none, [], true, R.p.A.length :: R.units⟩ c
              (onto α R.p.A.length pt.st.S.A.length) r.q (l ++ [Rec.of c (.alloc (r.q t.2) (r.q o'.2) u.shape) ob pt.st st']) st' := fun b hb => by
            obtain ⟨s₁, s₂, s₃, -⟩ := h₈ b hb
            obtain ⟨b₁, -⟩ := hW.base b hb
            have w' := s₁.grow hs hx hal.1.2.1 (b₁ ▸ hm)
            rw [hq] at w'
            refine ⟨w', fun k hk hn => by rw [k₂]; exact s₂ k hk hn, fun y hy t' ht' hn => ?_, nofun⟩
            rcases List.mem_append.1 hy with hy | hy
            · exact s₃ y hy t' ht' hn
            · cases List.mem_singleton.1 hy
              show st'.V t' = b.st.V t'
              rw [k₂]; exact (h₈ b hb).still ht' hn
          refine ⟨u.designate pt.env pt.st.S.A.length pt.st.S.P.length, ?_, (hW.owed _).2 fun b hb => (hat b hb).prefixes, hpay, _, fun i hi => (onto_old (Nat.lt_of_lt_of_le hi h₂)).trans (h₁ i hi), by rw [lA]; omega, k₁, fun k hk hl => ?_, fun y => ?_, fun e he => ?_, nofun, hat, fun _ => ⟨fun i hi => ?_, fun j => ?_, fun j => ?_⟩, fun i hi => ?_⟩
          · unfold Activation.created
            show ((d.unit.map _).bind _) = _
            rw [hu]
            show ((((onOpd (LVal.on r) u.owner).eval pt.env).bind LVal.desig?).bind _) = _
            rw [ev h₁ h₅ hl₂ ho]
            unfold unitOf
            rw [hP₀, hA₀]; rfl
          · rw [k₂]
            have hk : k < (R.p.extend (.place o'.2) u.shape).P.length := hk
            rcases Nat.lt_or_ge k R.p.P.length with h' | h'
            · have hV : (R.V ++ List.replicate u.shape.length (none : Option Nat)).getD k none = R.V.getD k none := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
              dsimp only
              rw [hV]
              exact h₄ k h' fun x hx e => hl x (by rw [lP]; omega) ((grafts_parent_old hx).trans e)
            · have hV : (R.V ++ List.replicate u.shape.length (none : Option Nat)).getD k none = none := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_replicate]; split <;> rfl
              dsimp only
              rw [hV]
              have hun : st'.S.I (r.q k) = .uninit := (k₁.fit.init k hk hl).trans (by
                show (R.p.I ++ List.replicate u.shape.length InitSt.uninit).getD k .uninit = _
                rw [getD_grown hal.2.2.2.2.2.2.1.1, ite_eq_right (Nat.not_lt.2 h')])
              intro e
              have := (k₁.stored.1.vInvO (r.q k)).1 (by rw [k₂, e]; nofun)
              have := hun.symm.trans this.2.2.1; cases this
          · have hold : ∀ y, pt.env y = (look R.env y).map (LVal.on ⟨onto α R.p.A.length pt.st.S.A.length, r.q, r.v⟩) := fun y => by
              rw [h₅ y]
              cases hl : look R.env y with
              | none => rfl
              | some v => exact congrArg some (on_agree (r := ⟨α, r.q, r.v⟩) (fun i hi => onto_old hi) (look_inside h₆ hl)).symm
            have := install_on (l := u.parts.map fun x => (x.1, LVal.desig R.p.A.length (R.p.P.length + x.2))) hold y
            rw [List.map_map] at this
            show install pt.env (u.parts.map _) y = (look (_ ++ R.env) y).map _
            rw [look_append, ← this]
            refine congrArg (fun l => install pt.env l y) (List.map_congr_left fun x _ => ?_)
            show (x.1, LVal.desig _ _) = (x.1, LVal.desig _ _)
            rw [show (⟨onto α R.p.A.length pt.st.S.A.length, r.q, r.v⟩ : Sense).a R.p.A.length = pt.st.S.A.length from hαA.trans hA₀, show (⟨onto α R.p.A.length pt.st.S.A.length, r.q, r.v⟩ : Sense).q (R.p.P.length + x.2) = pt.st.S.P.length + x.2 from f₃ x.2]
          · rcases List.mem_append.1 he with he | he
            · obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
              exact decide_eq_true (by show _ < (R.p.extend _ _).A.length; rw [lA]; omega)
            · exact inside_mono (by show _ ≤ (R.p.extend _ _).A.length; rw [lA]; omega) (h₆ e he)
          · have hi : i < (R.p.extend (.place o'.2) u.shape).A.length := hi
            rcases Nat.lt_or_ge i R.p.A.length with h' | h'
            · exact (onto_old h').trans (f₁ i h')
            · obtain rfl : i = R.p.A.length := by omega
              exact hαA
          · show r.a ((R.p.extend (.place o'.2) u.shape).A.length + j) = _
            rw [lA, sA, Nat.add_assoc, f₂, Nat.add_assoc]
          · show r.q ((R.p.extend (.place o'.2) u.shape).P.length + j) = _
            rw [lP, sP, Nat.add_assoc, f₃, Nat.add_assoc]
          · show i < (R.p.extend (.place o'.2) u.shape).A.length ∧ _
            rcases List.mem_cons.1 hi with rfl | hi
            · exact ⟨by rw [lA]; omega, hαA⟩
            · obtain ⟨g₁, g₂⟩ := h₉.2 i hi
              exact ⟨by rw [lA]; omega, (onto_old g₁).trans g₂⟩
    · cases ha
  · cases ha

theorem shuts_sound (hW : Owes W G r B c) {R R' : Run} {u : Opd} {k i o : Nat} (ha : G.shuts R u k i = some R') : Freeing W c ⟨r.q k, r.a i, o⟩ (At r c G.n B R) (At r c G.n B R') := by
  unfold Stage.shuts at ha
  split at ha
  case isFalse => cases ha
  rename_i hl
  obtain ⟨t, ht, ha⟩ := Option.bind_eq_some_iff.1 ha
  split at ha
  · rename_i hc
    cases ha
    obtain ⟨⟨hrel, hdu⟩, hi, hown, hdis⟩ := hc
    refine ⟨⟨[[onOpd (LVal.on r) u]], fun l pt hat => ?_⟩, fun l pt hat => ?_⟩
    · obtain ⟨-, α, h₁, h₂, h₃, -, h₅, -, -, -, h₉⟩ := hat
      intro e he
      rw [hW.dest] at he
      obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 he
      have hw := h₃.fit.witnesses (ν := r.v) h₃.kernel (hdis d' hd')
      rw [h₁ d' (hW.low d' hd')] at hw
      have hr : routeOf pt.env [onOpd (LVal.on r) u] = some [α t.1] := by
        rw [opd_agree (φ := LVal.on r) (ψ := LVal.on ⟨α, r.q, r.v⟩) (P := inside G.n) (fun v hv => (on_agree h₁ hv).symm) hl]
        unfold routeOf desigsOf
        rw [desig_on h₅, ht]; rfl
      refine ⟨[⟨.access (r.a i) [r.q k] .modify, [α t.1]⟩], (by show (routeOf pt.env [onOpd (LVal.on r) u]).bind _ = _; rw [hr]; rfl), fun q hq => ⟨fun u hu => ?_, fun u hu => ?_, by cases hq; exact fun h => h.elim id id⟩⟩
      all_goals
        cases List.mem_singleton.1 hu
        have := hw (Use.on ⟨α, r.q, r.v⟩ ⟨.access i [k] .modify, [t.1]⟩) (.head _)
        rw [show Use.on ⟨α, r.q, r.v⟩ ⟨.access i [k] .modify, [t.1]⟩ = ⟨.access (r.a i) [r.q k] .modify, [α t.1]⟩ from by
          show (⟨.access (α i) [r.q k] .modify, [α t.1]⟩ : Use) = _
          rw [(h₉.2 i hi).2]] at this
      · exact this.1
      · exact this.2
    · obtain ⟨hpay, α, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := hat
      have hαi := (h₉.2 i hi).2
      obtain ⟨g₁, g₂⟩ := h₃.free hrel fun x hx hu hl e => (hown x hx hu).2 hl ((h₄.due hW.known.reads hx hl).1 e)
      rw [hαi] at g₁ g₂
      refine ⟨g₁, fun ob w st' hs => ?_⟩
      obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := g₂ ob w st' hs
      have lA : (R.p.free k i).A.length = R.p.A.length := by unfold Pat.free; split <;> simp
      have lP : (R.p.free k i).P = R.p.P := by unfold Pat.free; split <;> rfl
      have hat : ∀ b ∈ B, Serving b { R with p := R.p.free k i, V := (List.range R.p.P.length).map fun x => if R.p.unit k x then none else R.V.getD x none, last := none } c α r.q
          (l ++ [Rec.of c (.free (r.q k) (r.a i)) ob pt.st st']) st' := fun b hb => by
        obtain ⟨s₁, s₂, s₃, -⟩ := h₈ b hb
        obtain ⟨b₁, -⟩ := hW.base b hb
        have w' := s₁.shrink (hαi ▸ hs) k₃ k₄
        have kept : ∀ x < b.C.q.P.length, st'.V (b.r.q x) = pt.st.V (b.r.q x) := fun x hx => by
          rw [← s₁.old.2 x hx]
          exact k₂ x (Nat.lt_of_lt_of_le hx s₁.sizes.2.2) fun hu => by have := (hown x (Nat.lt_of_lt_of_le hx s₁.sizes.2.2) hu).1; omega
        refine ⟨w', fun x hx hn => (kept x hx).trans (s₂ x hx hn), fun y hy t' ht' hn => ?_, fun d hd => by rw [show ({ R with p := R.p.free k i, V := _, last := none } : Run).duties = R.duties from rfl, hdu] at hd; cases hd⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact s₃ y hy t' ht' hn
        · cases List.mem_singleton.1 hy
          show st'.V t' = b.st.V t'
          rw [← (h₈ b hb).still ht' hn]
          by_cases hin : ∃ x < b.C.q.P.length, t' = b.r.q x
          · obtain ⟨x, hx, rfl⟩ := hin; exact kept x hx
          · exact (w'.spares.cells t' ht' fun x hx e => hin ⟨x, hx, e⟩).2.2.2.trans (s₁.spares.cells t' ht' fun x hx e => hin ⟨x, hx, e⟩).2.2.2.symm
      refine ⟨(hW.owed _).2 fun b hb => (hat b hb).prefixes, hpay, α, h₁, by show _ ≤ (R.p.free k i).A.length; rw [lA]; exact h₂, k₁, fun x hx hl => ?_, h₅, fun e he => by show inside (R.p.free k i).A.length _ = true; rw [lA]; exact h₆ e he, nofun, hat, fun hso => ?_, fun j hj => ?_⟩
      · have hx : x < (R.p.free k i).P.length := hx
        have hl : isLeaf (R.p.free k i).P x := hl
        rw [lP] at hx hl
        dsimp only
        rw [getD_range hx]
        by_cases hu : R.p.unit k x
        · rw [ite_eq_left hu]
          rcases k₅ (r.q x) with e | e
          · rw [e]; nofun
          · rw [e]; exact fun e => (hown x hx hu).2 hl ((h₄.due hW.known.reads hx hl).1 e)
        · rw [ite_eq_right hu, k₂ x hx hu]; exact h₄ x hx hl
      · obtain ⟨f₁, f₂, f₃⟩ := h₉.1 hso
        refine ⟨fun j hj => f₁ j (by rwa [show ({ R with p := R.p.free k i, V := _, last := none } : Run).p.A.length = R.p.A.length from lA] at hj), fun j => ?_, fun j => ?_⟩
        · show r.a ((R.p.free k i).A.length + j) = _; rw [lA, k₄.2]; exact f₂ j
        · show r.q ((R.p.free k i).P.length + j) = _; rw [lP, k₄.1]; exact f₃ j
      · obtain ⟨g₁, g₂⟩ := h₉.2 j hj
        exact ⟨by show _ < (R.p.free k i).A.length; rw [lA]; exact g₁, g₂⟩
  · cases ha

/-! ## A plan -/

/-- The ends of rights of a closing, one after the other. -/
def Stage.fins (G : Stage) : List EndOp → Run → Option Run
  | [], R => some R
  | e :: es, R => (G.act R (.fin e) none).bind (G.fins es)

/-- The bindings without the names `xs`. -/
def without (e : Names) (xs : List Nat) : Names := e.filter fun t => decide (t.1 ∉ xs)

/-- **The path of a plan on roles**: the way by which it leaves, and the data there; at most `n` nested constructs. -/
def Stage.exec (G : Stage) : Nat → Plan Θf Empty → Run → Option (Option Way × Run)
  | 0, _, _ => none
  | n + 1, p, R => match p with
    | .skip => some (none, R)
    | .op h x .skip .skip => (G.act R h x).map (none, ·)
    | .seq p q => (G.exec n p R).bind fun x => match x.1 with
        | none => G.exec n q x.2
        | some w => some (some w, x.2)
    | .cond t p q => if Opd.All (inside G.n) t = true then match (t.eval (look R.env)).bind LVal.one? with
        | some v => if v < 50 then G.exec n (if v ≠ 0 then p else q) R else none
        | none => none
      else none
    | .block ℓ none p => (G.exec n p R).map fun x => match x.1 with
        | none => x
        | some w => if w.target = ℓ then (none, x.2) else x
    | .exit w none => some (some w, R)
    | .edge _ _ q => G.exec n q R
    | .scope d p => match d.unit with
      | none => (G.exec n p R).bind fun x => (G.fins (closing d none x.1) x.2).map fun R' => (x.1, { R' with env := without R'.env d.names })
      | some u => (G.opens R u).bind fun y => (G.exec n p y.1).bind fun x => (G.fins (closing d (some ⟨0, 0, 0⟩) x.1) x.2).bind fun R' => (G.shuts R' u.owner R.p.P.length R.p.A.length).map fun R' => (x.1, { R' with env := without R'.env d.names })
    | .call cl => (G.call R cl).map (none, ·)
    | _ => none

theorem ends_on {φ : LVal → LVal} {d : ScopeDecl} {w : Option Way} {k : Pos} : (onScope φ d).endsAt w k = (d.endsAt w k).map (onEnd φ) := by
  unfold ScopeDecl.endsAt onScope
  simp only [List.filter_map, List.map_map]
  rfl

theorem closing_on {φ : LVal → LVal} {d : ScopeDecl} {u u' : Option UnitRef} (hu : u.isSome = u'.isSome) {w : Option Way} : Straight.closing (onScope φ d) u w = (Straight.closing d u' w).map (onEnd φ) := by
  unfold Straight.closing
  rw [ends_on, ends_on, ends_on, hu]
  split <;> simp

theorem fins_sound (hW : Owes W G r B c) : ∀ {es : List EndOp} {R R' : Run}, G.fins es R = some R' → Ending W mc c (es.map (onEnd (LVal.on r))) (At r c G.n B R) (At r c G.n B R')
  | [], R, R', h => by cases h; exact fun _ _ h => h
  | e :: es, R, R', h => by
    obtain ⟨R₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hs, hd⟩ := act_sound (c := c) (mc := mc) hW h₁
    refine ⟨_, ⟨fun l pt hp => ?_, hd⟩, fins_sound hW h₂⟩
    obtain ⟨d, g₁, g₂, -, g₃⟩ := hs l pt hp
    obtain ⟨d', hd', e'⟩ := Option.map_eq_some_iff.1 (show ((onEnd (LVal.on r) e).request pt.env).map Req.core = some (.core d) from g₁)
    cases e'
    exact ⟨d, hd', g₂, fun o w st' ho hs => let ⟨_, k₂, k₃⟩ := g₃ o w st' ho hs; ⟨k₂, k₃⟩⟩

theorem At.pay {R : Run} {n : Nat} {l : Past Θf Empty} {pt : Point} (h : At r c n B R l pt) : pt.pay = none := h.1

/-- The names of a scope are gone after it (B2.8.1, step 5). -/
theorem At.without {R : Run} {n : Nat} {l : Past Θf Empty} {pt : Point} {env : Env} {xs : List Nat} (h : At r c n B R l ⟨env, pt.pay, pt.st⟩) (e : pt.env = unbind env xs) : At r c n B { R with env := Roles.without R.env xs } l pt := by
  obtain ⟨hpay, α, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉⟩ := h
  refine ⟨hpay, α, k₁, k₂, k₃, k₄, fun x => ?_, fun t ht => k₆ t (List.mem_filter.1 ht).1, k₇, fun b hb => let hs := k₈ b hb; ⟨hs.within, hs.kept, hs.prefixes, hs.course⟩, k₉⟩
  rw [e]
  show (if x ∈ xs then none else env x) = (look (Roles.without R.env xs) x).map _
  have hf : look (Roles.without R.env xs) x = if x ∈ xs then none else look R.env x := by
    unfold look Roles.without
    rw [List.find?_filter]
    by_cases hx : x ∈ xs
    · rw [ite_eq_left hx, List.find?_eq_none.2 fun t _ => by simp; intro h₁ e; exact h₁ (e ▸ hx)]; rfl
    · rw [ite_eq_right hx]
      congr 2
      funext t
      by_cases e : t.1 = x
      · simp [e, hx]
      · simp [e]
  rw [hf]
  split
  · rfl
  · exact k₅ x

/-- **The path of a plan on roles is the path of the plan that is executed**: the judgment derives it, in every state that contains the pattern. -/
theorem exec_sound (hW : Owes W G r B c) : ∀ (n : Nat) {p : Plan Θf Empty} {R R' : Run} {w : Option Way} {b : Bool} {ds : List Opened}, G.exec n p R = some (w, R') →
    Tri W mc c b ds (At r c G.n B R) (onPlan (LVal.on r) p) w (At r c G.n B R')
  | 0, _, _, _, _, _, _, h => by cases h
  | n + 1, p, R, R', w, b, ds, h => by
    cases p with
    | skip => cases h; exact .skip
    | op hd x p q =>
      cases p <;> first | (cases h; done) | skip
      cases q <;> first | (cases h; done) | skip
      obtain ⟨R₁, h₁, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact .op (act_sound hW h₁)
    | seq p q =>
      obtain ⟨⟨w₁, R₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
      cases w₁ with
      | none => exact .seq (exec_sound hW n h₁) (exec_sound hW n h₂)
      | some w₁ => cases h₂; exact .seq_out (exec_sound hW n h₁)
    | cond t p q =>
      simp only [Stage.exec] at h
      split at h
      · rename_i hlit
        split at h
        · rename_i v hv
          split at h
          · rename_i hv₀
            refine .cond (i := decide (v ≠ 0)) (fun l pt hat => ?_) ?_
            · obtain ⟨-, α, h₁, -, -, -, h₅, -⟩ := hat
              rw [opd_agree (φ := LVal.on r) (ψ := LVal.on ⟨α, r.q, r.v⟩) (P := inside G.n) (fun v hv => (on_agree h₁ hv).symm) hlit]
              unfold testOf
              rw [eval_on h₅]
              cases he : t.eval (look R.env) with
              | none => rw [he] at hv; cases hv
              | some x =>
                rw [he] at hv
                match x, hv with
                | .data [_], hv =>
                  cases hv
                  show some (decide (r.v v ≠ 0)) = _
                  rw [hW.known.reads.lit hv₀]
            · by_cases h0 : v ≠ 0
              · rw [ite_eq_left (by simpa using h0)]; rw [ite_eq_left h0] at h; exact exec_sound hW n h
              · rw [ite_eq_right (by simpa using h0)]; rw [ite_eq_right h0] at h; exact exec_sound hW n h
          · cases h
        · cases h
      · cases h
    | block ℓ x p =>
      cases x with
      | some => cases h
      | none =>
        obtain ⟨⟨w₁, R₁⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
        cases w₁ with
        | none => cases h₂; exact .block (exec_sound hW n h₁)
        | some w₁ =>
          dsimp only at h₂
          split at h₂
          · rename_i e; cases h₂; exact .block_hit e (fun _ _ h => h.pay) (exec_sound hW n h₁)
          · rename_i e; cases h₂; exact .block_miss e (exec_sound hW n h₁)
    | exit w o =>
      cases o with
      | some => cases h
      | none => cases h; exact .exit fun _ _ h => h.pay
    | edge v p q => exact .edge (exec_sound hW n h)
    | scope d p =>
      simp only [Stage.exec] at h
      split at h
      · rename_i hu
        obtain ⟨⟨w₁, R₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨R₂, h₃, e⟩ := Option.map_eq_some_iff.1 h₂
        cases e
        refine (Tri.scope (by show d.unit.map _ = none; rw [hu]; rfl) (exec_sound hW n h₁) (Q := At r c G.n B R₂) ?_).mono (fun _ _ h => h) fun l pt ⟨env, hat, e⟩ => hat.without e
        rw [closing_on (u' := none) rfl]; exact fins_sound hW h₃
      · rename_i u hu
        obtain ⟨⟨R₀, o⟩, h₀, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨w₁, R₁⟩, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨R₂, h₃, h₄⟩ := Option.bind_eq_some_iff.1 h₂
        obtain ⟨R₃, h₅, e⟩ := Option.map_eq_some_iff.1 h₄
        cases e
        refine (Tri.unit (by show d.unit.map _ = _; rw [hu]; rfl) (opens_sound hW hu h₀) (exec_sound hW n h₁) (Q := At r c G.n B R₂) ?_ (shuts_sound hW h₅)).mono (fun _ _ h => h) fun l pt ⟨env, hat, e⟩ => hat.without e
        rw [closing_on (u := some (unitOf r R o)) (u' := some ⟨0, 0, 0⟩) rfl]; exact fins_sound hW h₃
    | call cl =>
      obtain ⟨R₁, h₁, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact .call (call_sound hW h₁)
    | loop | trap | intro | register | launch => cases h

end

end Ern.Corpus.ControlFlow.Roles
