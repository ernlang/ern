import Ern.Corpus.ControlFlowEngaged

/-!
# Control flow corpus: the execution of a plan on the data of a context that has neighbours (test module)

`exec` follows a plan on a list of data, one for each case that the path has not decided; each request by `act`, each launch by the public contract of its function, each awaiting by the end that this contract declares. `exec_sound`: the judgment derives the plan with these facts at its exits (`Weft`), under all the interference that the
terms allow.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

/-- The data at the exit `w`. -/
def leaving (O : List (Option Way × Pass)) (w : Option Way) : List Pass := (O.filter fun x => decide (x.1 = w)).map (·.2)

theorem mem_leaving {O : List (Option Way × Pass)} {w : Option Way} {R : Pass} : R ∈ leaving O w ↔ (w, R) ∈ O := by
  unfold leaving
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨⟨w', R'⟩, ⟨h, e⟩, e'⟩ => by cases e; cases e'; exact h, fun h => ⟨_, ⟨h, rfl⟩, rfl⟩⟩

/-- The value of a test, if the data know it. -/
def Pass.test (R : Pass) (t : Opd) : Option Bool := ((t.eval (look R.env)).bind LVal.one?).bind fun v => if v < 50 then some (decide (v ≠ 0)) else none

/-- An operation of the plan on the data: an awaiting, or a request. -/
def Loom.ask₀ (G : Loom) (R : Pass) : Head Θf Empty → Option Nat → Option Pass
  | .join o, none => G.await R o
  | h, x => G.act R h x

/-- An operation that respects the reserved roles (B4.6.2). -/
def Loom.ask (G : Loom) (R : Pass) (h : Head Θf Empty) (x : Option Nat) : Option Pass := if G.heeds R h then G.ask₀ R h x else none

/-- **The execution of the plan on the data `Rs`**: the exits that it can take, each with its data. -/
def Loom.exec (G : Loom) : Nat → Plan Θf Empty → List Pass → Option (List (Option Way × Pass))
  | 0, _, _ => none
  | n + 1, p, Rs => match p with
    | .skip => some (Rs.map (none, ·))
    | .op h x .skip .skip => (eachOne (G.ask · h x) Rs).map (·.map (none, ·))
    | .seq p q => (G.exec n p Rs).bind fun O => (G.exec n q (leaving O none)).map (O.filter (·.1.isSome) ++ ·)
    | .cond t p q => if Opd.All (inside G.n) t = true then (eachOne (·.test t) Rs).bind fun _ =>
        (G.exec n p (Rs.filter fun R => R.test t = some true)).bind fun O => (G.exec n q (Rs.filter fun R => R.test t = some false)).map (O ++ ·) else none
    | .block ℓ none p => (G.exec n p Rs).map (·.map fun x => (if (x.1.map Way.target) = some ℓ then none else x.1, x.2))
    | .exit w none => some (Rs.map (some w, ·))
    | .edge _ _ q => G.exec n q Rs
    | .launch cl x => match cl.fn with
      | .code f => if (G.errands f).isSome = true ∧ (G.dest = [] ∨ Rs.length ≤ 1) then (G.hints.find? fun H => decide (H.site = cl.site)).bind fun H => (eachOne (G.send · cl x H) Rs).map (·.map (none, ·)) else none
      | _ => none
    | _ => none

section
variable {W : Weave Θf} {G : Loom} {U : Ground} {r : Sense} {m : Mach} {b : Bool}

/-- One of the data `Rs`. -/
def Loom.facts (G : Loom) (U : Ground) (r : Sense) (hT : Tends W G U r) (Rs : List Pass) : Sure W where
  holds l pt := ∃ R ∈ Rs, (G.fact U r hT R).holds l pt
  steady l pt s' := fun ⟨R, hR, h⟩ hr => ⟨R, hR, (G.fact U r hT R).steady l pt s' h hr⟩

variable {hT : Tends W G U r}

theorem Loom.facts_mono {Rs Rs' : List Pass} (h : ∀ R ∈ Rs, R ∈ Rs') {l : Past Θf Empty} {pt : Point} : (G.facts U r hT Rs).holds l pt → (G.facts U r hT Rs').holds l pt := fun ⟨R, hR, hp⟩ => ⟨R, h R hR, hp⟩

theorem Loom.fact.pay {R : Pass} {l : Past Θf Empty} {pt : Point} (h : (G.fact U r hT R).holds l pt) : pt.pay = none := let ⟨_, _, _, h⟩ := h; h.pay

/-- A request that is one of each of the data is one of the list. -/
theorem asks_any {Rs Rs' : List Pass} {h : Head Θf Empty} {x : Option Nat} (H : ∀ R ∈ Rs, ∃ R' ∈ Rs', Asks W m (G.fact U r hT R) h x (G.fact U r hT R')) : Asks W m (G.facts U r hT Rs) h x (G.facts U r hT Rs') := by
  rintro l pt ho ⟨R, hR, hp⟩
  obtain ⟨R', hR', H⟩ := H R hR
  obtain ⟨d, h₁, h₂, h₃, h₄⟩ := H l pt ho hp
  exact ⟨d, h₁, h₂, h₃, fun o w st' ha hs => let ⟨k₁, k₂, k₃⟩ := h₄ o w st' ha hs; ⟨k₁, k₂, R', hR', k₃⟩⟩

theorem sending_any {Rs Rs' : List Pass} {cl : Call} {x : Option Nat} {f : Nat} {K : Task Θf Empty} (hf : cl.fn = .code f) (hK : W.tasks f = some K) (H : ∀ R ∈ Rs, ∃ R' ∈ Rs', Sending W m (G.fact U r hT R) cl x (G.fact U r hT R')) :
    Sending W m (G.facts U r hT Rs) cl x (G.facts U r hT Rs') := by
  refine ⟨f, K, hf, hK, fun l pt ho ⟨R, hR, hp⟩ => ?_⟩
  obtain ⟨R', hR', f', K', hf', hK', H⟩ := H R hR
  cases hf.symm.trans hf'
  cases hK.symm.trans hK'
  obtain ⟨t, h₁, h₂, h₃, h₄, h₅⟩ := H l pt ho hp
  refine ⟨t, h₁, h₂, h₃, h₄, fun F g₁ g₂ => ?_⟩
  obtain ⟨k₁, k₂⟩ := h₅ F g₁ g₂
  exact ⟨k₁, fun o w st' ha hs hc => let ⟨a₁, a₂⟩ := k₂ o w st' ha hs hc; ⟨a₁, R', hR', a₂⟩⟩

theorem Loom.ask_sound {R R' : Pass} {h : Head Θf Empty} {x : Option Nat} (ha : G.ask R h x = some R') : Asks W m (G.fact U r hT R) (onHead (LVal.on r) h) x (G.fact U r hT R') := by
  unfold Loom.ask at ha
  split at ha
  · unfold Loom.ask₀ at ha
    split at ha
    · exact Loom.await_sound ha
    · exact Loom.act_sound ha
  · cases ha

/-- What such an operation asks respects the reserved authorities at each point of the data (B4.6.2). -/
theorem Loom.ask_minds {Rs : List Pass} {h : Head Θf Empty} {x : Option Nat} (H : ∀ R ∈ Rs, ∃ R', G.ask R h x = some R') : Minds W (G.facts U r hT Rs) (.head (onHead (LVal.on r) h)) := ⟨routesFor h, fun l pt ⟨R, hR, hp⟩ => by
  obtain ⟨R', ha⟩ := H R hR
  unfold Loom.ask at ha
  split at ha
  · rename_i hh; exact hh.sound hp
  · cases ha⟩

/-- **The execution on the data is that of the plan that is executed**: the judgment derives it, with the facts of its exits. -/
theorem Loom.exec_sound : ∀ (n : Nat) {p : Plan Θf Empty} {Rs : List Pass} {O : List (Option Way × Pass)} {ds : List Straight.Opened}, G.exec n p Rs = some O →
    Weft W m b ds (G.facts U r hT Rs) (onPlan (LVal.on r) p) fun w => G.facts U r hT (leaving O w)
  | 0, _, _, _, _, h => by cases h
  | n + 1, p, Rs, O, ds, h => by
    have normal : ∀ {l : List Pass} {R : Pass} {w : Option Way}, R ∈ l → R ∈ leaving (l.map (w, ·)) w := fun hR => mem_leaving.2 (List.mem_map_of_mem hR)
    cases p with
    | skip => cases h; exact .skip fun l pt => G.facts_mono fun R hR => normal hR
    | op hd x p q =>
      cases p <;> first | (cases h; done) | skip
      cases q <;> first | (cases h; done) | skip
      obtain ⟨Rs', h₁, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      refine .op (asks_any fun R hR => ?_) (Loom.ask_minds fun R hR => let ⟨R', _, e⟩ := (eachOne_some h₁).2 R hR; ⟨R', e⟩)
      obtain ⟨R', hR', e⟩ := (eachOne_some h₁).2 R hR
      exact ⟨R', normal hR', Loom.ask_sound e⟩
    | seq p q =>
      obtain ⟨O₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨O₂, h₃, e⟩ := Option.map_eq_some_iff.1 h₂
      cases e
      refine .seq (Loom.exec_sound n h₁) ((Loom.exec_sound n h₃).mono (fun _ _ _ h => h) fun w l pt _ => G.facts_mono fun R hR => mem_leaving.2 (List.mem_append_right _ (mem_leaving.1 hR))) fun w l pt _ => G.facts_mono fun R hR => ?_
      exact mem_leaving.2 (List.mem_append_left _ (List.mem_filter.2 ⟨mem_leaving.1 hR, rfl⟩))
    | cond t p q =>
      simp only [Loom.exec] at h
      split at h
      · rename_i hlit
        obtain ⟨vs, h₀, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨O₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨O₂, h₃, e⟩ := Option.map_eq_some_iff.1 h₂
        cases e
        refine .cond (S := fun i => G.facts U r hT (Rs.filter fun R => R.test t = some i)) (fun l pt _ ⟨R, hR, hp⟩ => ?_)
          ((Loom.exec_sound n h₁).mono (fun _ _ _ h => h) fun w l pt _ => G.facts_mono fun R hR => mem_leaving.2 (List.mem_append_left _ (mem_leaving.1 hR)))
          ((Loom.exec_sound n h₃).mono (fun _ _ _ h => h) fun w l pt _ => G.facts_mono fun R hR => mem_leaving.2 (List.mem_append_right _ (mem_leaving.1 hR)))
        obtain ⟨i, -, hi⟩ := (eachOne_some h₀).2 R hR
        refine ⟨i, ?_, R, List.mem_filter.2 ⟨hR, decide_eq_true hi⟩, hp⟩
        obtain ⟨-, E, α, hst⟩ := hp
        rw [opd_agree (φ := LVal.on r) (ψ := LVal.on ⟨α, r.q, r.v⟩) (P := inside G.n) (fun v hv => (on_agree hst.lits.1 hv).symm) hlit]
        unfold testOf
        rw [eval_on hst.env]
        unfold Pass.test at hi
        obtain ⟨v, hv, hi⟩ := Option.bind_eq_some_iff.1 hi
        obtain ⟨u, hu, hone⟩ := Option.bind_eq_some_iff.1 hv
        rw [hu]
        split at hi
        · rename_i hv₀
          cases hi
          match u, hone with
          | .data [_], hone =>
            cases hone
            show some (decide (r.v v ≠ 0)) = _
            rw [hT.known.reads.lit hv₀]
        · cases hi
      · cases h
    | block ℓ x p =>
      cases x with
      | some => cases h
      | none =>
        obtain ⟨O₁, h₁, e⟩ := Option.map_eq_some_iff.1 h
        cases e
        refine .block (Loom.exec_sound n h₁) (fun w l pt ⟨R, _, hp⟩ => Loom.fact.pay hp) (fun l pt _ => G.facts_mono fun R hR => mem_leaving.2 (List.mem_map.2 ⟨_, mem_leaving.1 hR, rfl⟩)) fun w l pt _ hp => ?_
        split
        · rename_i e
          refine G.facts_mono (fun R hR => mem_leaving.2 (List.mem_map.2 ⟨_, mem_leaving.1 hR, ?_⟩)) hp
          exact Prod.ext (ite_eq_left (congrArg some e)) rfl
        · rename_i e
          refine G.facts_mono (fun R hR => mem_leaving.2 (List.mem_map.2 ⟨_, mem_leaving.1 hR, ?_⟩)) hp
          exact Prod.ext (ite_eq_right fun e' => e (Option.some.inj e')) rfl
    | exit w o =>
      cases o with
      | some => cases h
      | none => cases h; exact .exit fun l pt _ ⟨R, hR, hp⟩ => ⟨Loom.fact.pay hp, R, normal hR, hp⟩
    | edge v p q => exact .edge (Loom.exec_sound n h)
    | launch cl x =>
      simp only [Loom.exec] at h
      split at h
      · rename_i f hf
        split at h
        · rename_i hK
          obtain ⟨hK, hone⟩ := hK
          obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 hK
          obtain ⟨H, -, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨Rs', h₁, e⟩ := Option.map_eq_some_iff.1 h
          cases e
          refine .launch (sending_any (f := f) (K := K.task) (by show onCallee _ cl.fn = _; rw [hf]; rfl) (hT.tasks.2.2 f K hK) fun R hR => ?_) fun f' K' hf' hK' F hF => ?_
          · obtain ⟨R', hR', e⟩ := (eachOne_some h₁).2 R hR
            exact ⟨R', normal hR', Loom.send_sound e⟩
          · have : f' = f := by
              have hf' : onCallee (LVal.on r) cl.fn = .code f' := hf'
              rw [hf] at hf'; exact (Callee.code.inj hf').symm
            subst this
            cases hK'.symm.trans (hT.tasks.2.2 f' K hK)
            have hF : F.sig = K.sig := hF
            rcases hone with hd | hone
            · exact ⟨[], fun _ _ _ d hd' => by rw [hT.dest.1, hd] at hd'; cases hd'⟩
            · match Rs, hone with
              | [], _ => exact ⟨[], fun _ _ ⟨_, hR, _⟩ => by cases hR⟩
              | [R], _ =>
                obtain ⟨R', -, e⟩ := (eachOne_some h₁).2 R (.head _)
                obtain ⟨n, hn⟩ := Loom.send_heeds (hT := hT) e hf hK hF
                exact ⟨List.replicate n [], fun l pt ⟨R₁, hR₁, hp⟩ => by cases List.mem_singleton.1 hR₁; exact hn l pt hp⟩
        · cases h
      · cases h
    | _ => cases h

/-- The plan is one of this tool (`Frag`), and the functions that it launches have a contract. -/
def Loom.simple (G : Loom) : (Option Way → Bool) → Plan Θf Empty → Bool
  | A, .skip => A none
  | A, .op _ _ .skip .skip => A none
  | A, .seq p q => G.simple (fun | none => true | some w => A (some w)) p && G.simple A q
  | A, .cond _ p q => G.simple A p && G.simple A q
  | A, .block ℓ _ p => A none && G.simple (fun | none => true | some w => decide (w.target = ℓ) || A (some w)) p
  | A, .exit w none => A (some w)
  | A, .edge _ _ q => G.simple A q
  | A, .launch cl _ => A none && match cl.fn with
    | .code f => (G.errands f).isSome
    | .held _ _ => false
  | _, _ => false

theorem Loom.simple_frag (hN : ∀ f K, G.errands f = some K → W.tasks f = some K.task) {φ : LVal → LVal} : ∀ (p : Plan Θf Empty) (A : Option Way → Bool), G.simple A p = true → Frag W A (onPlan φ p)
  | .skip, _, h => h
  | .op hd x p q, A, h => by
    cases p <;> first | (cases h; done) | skip
    cases q <;> first | (cases h; done) | skip
    exact ⟨h, rfl, rfl, fun z _ _ => z.elim⟩
  | .seq p q, A, h | .cond _ p q, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    exact ⟨simple_frag hN p _ h.1, simple_frag hN q _ h.2⟩
  | .block ℓ x p, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    exact ⟨h.1, simple_frag hN p _ h.2⟩
  | .exit w o, A, h => by
    cases o with
    | some => cases h
    | none => exact ⟨rfl, h⟩
  | .edge _ _ q, A, h => simple_frag hN q A h
  | .launch cl _, A, h => by
    simp only [Loom.simple, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    split at h₂
    · rename_i f hf
      obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 h₂
      exact ⟨h₁, f, K.task, by show onCallee _ cl.fn = _; rw [hf]; rfl, hN f K hK⟩
    · cases h₂
  | .loop _, _, h | .trap, _, h | .intro _ _, _, h | .register _ _, _, h | .scope _ _, _, h | .call _, _, h => by cases h

end

end Ern.Corpus.ControlFlow.Roles
