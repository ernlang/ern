import Ern.Corpus.ControlFlowTended

/-!
# Control flow corpus: the O2 on roles (test module)

An O2 distributes an authority between disjoint places (S1 §61; B7.35, step 2). Each region is here one place: a right on a region without place is out of this tool.

* `Pat.splits`, `Pat.cleave`: the condition and the effect on the pattern; `Here.cleave`: the state after the O2 contains the pattern after it. The state after a longer list of regions is the one after a shorter list, with one more authority.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

section
variable {p : Pat} {α π ν : Nat → Nat} {st st' : Shared} {c i q : Nat} {qs : List Nat} {o : Obs} {w : Edge × Option LVal}

/-- The `k` new authorities of the state, from `a`, have the roles from `n`. -/
def spread (α : Nat → Nat) (n a k : Nat) : Nat → Nat := fun j => if n ≤ j ∧ j < n + k then a + (j - n) else α j

theorem spread_zero {n a : Nat} : spread α n a 0 = α := funext fun j => ite_eq_right (by omega)

theorem spread_old {n a k j : Nat} (h : j < n) : spread α n a k j = α j := ite_eq_right (by omega)

theorem spread_new {n a k j : Nat} (h₁ : n ≤ j) (h₂ : j < n + k) : spread α n a k j = a + (j - n) := ite_eq_left ⟨h₁, h₂⟩

theorem spread_succ {n a k : Nat} : grow (spread α n a k) (n + k) (a + k) = spread α n a (k + 1) := funext fun j => by
  unfold grow spread
  by_cases h : j = n + k
  · subst h; rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩]; omega
  · rw [ite_eq_right h]
    by_cases h' : n ≤ j ∧ j < n + k
    · rw [ite_eq_left h', ite_eq_left ⟨h'.1, by omega⟩]
    · rw [ite_eq_right h', ite_eq_right (by omega)]

/-- The pattern after the O2 of the role `i` on the places `qs`. -/
def Pat.cleave (p : Pat) (i : Nat) (qs : List Nat) : Pat := { p with A := p.A ++ qs.map fun q => ⟨.modify, some i, footprint p.P q, .frame 1, true⟩ }

/-- The role `i`, designated on `q`, can be distributed between the places `qs` (S1 §61). -/
def Pat.splits (p : Pat) (i q : Nat) (qs : List Nat) : Prop := (p.Inner i ∧ p.s.ExercisableAt i .modify) ∧ (q < p.P.length ∧ p.s.Usable q) ∧ (∀ t ∈ qs, (t < p.P.length ∧ p.s.Usable t) ∧ ∀ l ∈ footprint p.P t, effective p.s i l = some .modify) ∧
  qs.Pairwise (fun t t' => ∀ l ∈ footprint p.P t, l ∉ footprint p.P t') ∧ ∀ b < p.A.length, p.s.ExercisableAt b .modify → p.ext ≤ b

instance (p : Pat) (i q : Nat) (qs : List Nat) : Decidable (p.splits i q qs) := by unfold Pat.splits; infer_instance

/-- The regions of single places. -/
theorem singles {S : SC} {l : List Nat} : splitRegions S (l.map fun t => [t]) = l.map (region S) := by
  unfold splitRegions
  rw [List.map_map]
  exact List.map_congr_left fun t _ => by simp

/-- No exclusive right is distributed where the authority has the effective mode `Modify` (S1 §61.3). -/
theorem undistributed {s : S3} {a l m : Nat} (h : effective s a l = some .modify) : ¬ DistribExcl s a m l := fun hm => by
  obtain ⟨x, -, -, -, he⟩ := effective_some h
  unfold DistribExcl at hm
  cases hy : s.A[m]? with
  | none => rw [hy] at hm; exact hm
  | some y =>
    rw [hy] at hm
    obtain ⟨ya, hma, hly, hmo⟩ := hm
    have : Mode.modify ∈ descModes s a l := mem_descModes.2 ⟨m, y, hy, ya, hly, hma, hmo⟩
    unfold effOf at he
    split at he
    · rename_i e; rw [e] at this; cases this
    · simp at he

/-- **An O2 on roles is legal** (S1 §61; B1.4.3). -/
theorem Here.split_legal (h : Here p α π st c) (hp : p.splits i q qs) : Legal c (.split (α i) (π q) (qs.map fun t => [π t]) : Demand Θf) st := by
  obtain ⟨⟨hi, he⟩, ⟨hq, hu⟩, hqs, hd, hin⟩ := hp
  have hf := h.fit
  have hx := hf.exercised h.kernel he hi.1 (in_ext hin)
  have eff : ∀ t ∈ qs, ∀ l ∈ region st.S (π t), effective st.S.flat (α i) l = some .modify := fun t ht l hl => by
    obtain ⟨k, hk, rfl⟩ := (hf.region h.kernel (hqs t ht).1.1).1 hl
    rw [hf.eff_own h.kernel he hi (region_lt hk)]; exact (hqs t ht).2 k hk
  have reg : ∀ {r : List Nat}, r ∈ splitRegions st.S (qs.map fun t => [π t]) → ∃ t ∈ qs, r = region st.S (π t) := fun {r} hr => by
    rw [show (qs.map fun t => [π t]) = (qs.map π).map fun t => [t] by rw [List.map_map]; rfl, singles, List.map_map] at hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr; exact ⟨t, ht, rfl⟩
  have hpre : KPre c (.split (α i) (π q) (qs.map fun t => [π t]) : Demand Θf) st := by
    refine ⟨?_, hx, fun r hr l hl => ?_, fun r hr l hl => ?_, ?_, fun r hr l hl m _ => ?_⟩
    · cases hx with | base h₁ h₂ => exact ⟨_, h₁, h₂⟩ | held h₁ h₂ => exact ⟨_, h₁, h₂⟩
    · obtain ⟨t, ht, rfl⟩ := reg hr; exact eff t ht l hl
    · obtain ⟨t, ht, rfl⟩ := reg hr
      have hm := eff t ht l hl
      obtain ⟨x, hx, -, hxl, -⟩ := effective_some hm
      exact ⟨by unfold S3.afp; rw [show (st.S.view c).A[α i]? = some x from hx]; exact hxl, by rw [show effective (st.S.view c) (α i) l = some .modify from hm]; nofun⟩
    · rw [show (qs.map fun t => [π t]) = (qs.map π).map fun t => [t] by rw [List.map_map]; rfl, singles, List.map_map, List.pairwise_map]
      refine hd.imp_of_mem fun {t t'} ht ht' hne => .inl fun l hl hl' => ?_
      obtain ⟨k, hk, e⟩ := (hf.region h.kernel (hqs t ht).1.1).1 hl
      obtain ⟨k', hk', e'⟩ := (hf.region h.kernel (hqs t' ht').1.1).1 hl'
      cases hf.injP k (region_lt hk) k' (region_lt hk') (e.trans e'.symm)
      exact hne k hk hk'
    · obtain ⟨t, ht, rfl⟩ := reg hr; exact undistributed (eff t ht l hl)
  refine ⟨hpre, encap_of_no_entry h.lib hpre, hf.usable h.live hu, fun r hr x hx => ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  cases List.mem_singleton.1 hx
  exact hf.usable h.live (hqs t ht).1.2

/-- The state after the O2 on the places `ts`. -/
def cloven (st : Shared) (c a : Nat) (ts : List Nat) : Shared := ⟨st.S.set (splitEff (st.S.view c) a (ts.map (region st.S))), st.V, st.L⟩

theorem split_succ {a q : Nat} {ts : List Nat} (h : Legal c (.split a q (ts.map fun t => [t]) : Demand Θf) st) : ∃ w, Succ c (.split a q (ts.map fun t => [t]) : Demand Θf) st .none w (cloven st c a ts) :=
  ⟨_, rfl, h.2, ((kout_agrees (r := (.split a q (ts.map fun t => [t]) : Demand Θf)) (o := .none) rfl trivial).1 h.1 id _).2 (by show Outcome3.ok _ = _; unfold cloven; rw [← singles]; rfl), rfl, rfl, rfl⟩

theorem Pat.splits.less (hp : p.splits i q qs) (n : Nat) : p.splits i q (qs.take n) :=
  ⟨hp.1, hp.2.1, fun t ht => hp.2.2.1 t (List.mem_of_mem_take ht), hp.2.2.2.1.sublist (List.take_sublist ..), hp.2.2.2.2⟩

/-- **An O2 on roles** (S1 §61): it is legal, its result designates the new roles, each one on its place, and the state after it contains the pattern after it. -/
theorem Here.cleave (h : Here p α π st c) (hp : p.splits i q qs) : Legal c (.split (α i) (π q) (qs.map fun t => [π t]) : Demand Θf) st ∧ ∀ o w st', Succ c (.split (α i) (π q) (qs.map fun t => [π t]) : Demand Θf) st o w st' →
    w = (.normal, some (.desigs (qs.zipIdx.map fun t => (spread α p.A.length st.S.A.length qs.length (p.A.length + t.2), π t.1)))) ∧ Here (p.cleave i qs) (spread α p.A.length st.S.A.length qs.length) π st' c ∧ st'.V = st.V ∧ st' = cloven st c (α i) (qs.map π) := by
  have hof : ∀ l : List Nat, (l.map fun t => [π t]) = (l.map π).map fun t => [t] := fun l => by rw [List.map_map]; rfl
  -- the states of the shorter lists
  have chain : ∀ n ≤ qs.length, Here (p.cleave i (qs.take n)) (spread α p.A.length st.S.A.length n) π (cloven st c (α i) ((qs.take n).map π)) c := fun n => by
    induction n with
    | zero =>
      intro _
      rw [spread_zero]
      have : p.cleave i (qs.take 0) = p := by unfold Pat.cleave; simp
      rw [this]
      have : cloven st c (α i) ((qs.take 0).map π) = st := by unfold cloven splitEff; simp; rfl
      rw [this]; exact h
    | succ n ih =>
      intro hn
      have hh := ih (by omega)
      have hget : qs[n]? = some qs[n] := List.getElem?_eq_getElem (by omega)
      have htk : qs.take (n + 1) = qs.take n ++ [qs[n]] := by rw [List.take_add_one, hget]; rfl
      have hl := h.split_legal (hp.less (n + 1))
      rw [hof] at hl
      obtain ⟨w₁, hs₁⟩ := split_succ hl
      have hk := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) h.kernel hs₁
      have hst := storedInv_preserved h.kernel h.stored.2 h.stored.1 hs₁
      have hlen : (p.cleave i (qs.take n)).A.length = p.A.length + n := by unfold Pat.cleave; simp; omega
      have hlenA : (cloven st c (α i) ((qs.take n).map π)).S.A.length = st.S.A.length + n := by show (st.S.A ++ _).length = _; simp; omega
      have hi := hp.1.1
      have := hh.enlarge (st' := cloven st c (α i) ((qs.take (n + 1)).map π)) (i := i) (q := qs[n]) (m := .modify) ⟨hi.1, by rw [hlen]; have := hi.2; omega⟩ (hp.2.2.1 _ (List.getElem_mem _)).1.1 ?_ rfl hk hst
      · rw [hlen, hlenA, spread_succ] at this
        have e : (p.cleave i (qs.take n)).derive i qs[n] .modify = p.cleave i (qs.take (n + 1)) := by
          unfold Pat.derive Pat.cleave; rw [htk, List.map_append, ← List.append_assoc]; rfl
        rwa [e] at this
      · rw [spread_old hi.2, htk]
        have ht : ((cloven st c (α i) ((qs.take n).map π)).S.view c).top = (st.S.view c).top := view_top_kept (live_top h.live)
        unfold deriveEff S3.addAuth
        rw [ht]
        show st.S.set (splitEff (st.S.view c) (α i) _) = _
        unfold splitEff
        rw [List.map_append, List.map_append, List.map_append, ← List.append_assoc]
        rfl
  refine ⟨h.split_legal hp, fun o w st' hs => ?_⟩
  have hw := hs.2.2.2.2.2
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have e : st' = cloven st c (α i) (qs.map π) := by
    obtain ⟨S₁, V₁, L₁⟩ := st'
    have hS : S₁ = st.S.set (splitEff (st.S.view c) (α i) (splitRegions st.S (qs.map fun t => [π t]))) := hS
    rw [hof, singles] at hS
    cases hS
    cases (show V₁ = _ from hs.2.2.2.1); cases (show L₁ = _ from hs.2.2.2.2.1); rfl
  have hc := chain qs.length (Nat.le_refl _)
  rw [List.take_length, ← e] at hc
  refine ⟨hw.trans ?_, hc, hs.2.2.2.1, e⟩
  show (Edge.normal, some (LVal.desigs (splitDesigs _ _ _))) = _
  unfold splitDesigs
  rw [List.zipIdx_map, List.map_map]
  refine congrArg (fun l => (Edge.normal, some (LVal.desigs l))) (List.map_congr_left fun t ht => ?_)
  have hlt : t.2 < qs.length := by
    obtain ⟨a, b⟩ := t
    have := List.mem_zipIdx ht; omega
  show (st.S.A.length + t.2, π t.1) = _
  rw [spread_new (by omega) (by omega)]
  congr 1; omega

/-! ## The operation of a plan -/

theorem places_on {r : Sense} {e : Names} {env : Env} (he : ∀ x, env x = (look e x).map (LVal.on r)) : ∀ os : List Opd, placesOf env (os.map (onOpd (LVal.on r))) = (placesOf (look e) os).map (·.map r.q)
  | [] => rfl
  | o :: os => by
    show (((onOpd _ o).eval env).bind LVal.desig?).bind _ = (((o.eval (look e)).bind LVal.desig?).bind _).map _
    rw [desig_on he, places_on he os]
    cases (o.eval (look e)).bind LVal.desig? with
    | none => rfl
    | some t => cases placesOf (look e) os <;> rfl

theorem regions_on {r : Sense} {e : Names} {env : Env} (he : ∀ x, env x = (look e x).map (LVal.on r)) : ∀ rs : List (List Opd), regionsOf env (rs.map fun l => l.map (onOpd (LVal.on r))) = (regionsOf (look e) rs).map (·.map (·.map r.q))
  | [] => rfl
  | l :: rs => by
    show (placesOf env _).bind _ = ((placesOf (look e) l).bind _).map _
    rw [places_on he, regions_on he rs]
    cases placesOf (look e) l with
    | none => rfl
    | some t => cases regionsOf (look e) rs <;> rfl

/-- The data after the O2 of `i` on `qs`, whose result has the name `x`. -/
def Pass.cleft (R : Pass) (i : Nat) (qs : List Nat) (x : Option Nat) : Pass := ⟨R.p.cleave i qs, R.V, bindOn R.env x (some (.desigs (qs.zipIdx.map fun u => (R.p.A.length + u.2, u.1)))), R.kids⟩

variable {Φ : List Nat} {W : Weave (Θo Φ)} {G : Loom Φ} {U : Ground Φ} {r : Sense} {R R' : Pass} {m : Mach}

/-- **An O2 of the plan on the data.** -/
def Loom.cleave (G : Loom Φ) (R : Pass) (h : Head (Θo Φ) Empty) (x : Option Nat) : Option Pass := if headAll (inside G.n) h = true then
    match h with
    | .split d rs => ((d.eval (look R.env)).bind LVal.desig?).bind fun t => (regionsOf (look R.env) rs).bind fun ps =>
        if ps = ps.flatten.map (fun q => [q]) ∧ (∀ E ∈ endings R.kids.length, (R.p.quit E).splits t.1 t.2 ps.flatten ∧ (R.p.quit E).touches ((R.p.cleave t.1 ps.flatten).quit E) (R.fills E) [] G.L G.Y) ∧ G.settled (R.cleft t.1 ps.flatten x) then some (R.cleft t.1 ps.flatten x) else none
    | _ => none
  else none

theorem quit_cleave {E : Nat → Bool} {qs : List Nat} : (p.cleave i qs).quit E = (p.quit E).cleave i qs := by
  unfold Pat.quit Pat.cleave
  simp only [List.map_append, List.map_map]
  rfl

/-- **An O2 of the plan on the data is one of the plan that is executed** (S1 §61; B7.35, step 2). -/
theorem Loom.cleave_sound {hT : Tends W G U r} {h : Head (Θo Φ) Empty} {x : Option Nat} (ha : G.cleave R h x = some R') : Asks W m (G.fact U r hT R) (onHead (LVal.on r) h) x (G.fact U r hT R') := by
  unfold Loom.cleave at ha
  split at ha
  · rename_i hlit
    split at ha
    · rename_i d rs
      obtain ⟨t, ht, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨ps, hps, ha⟩ := Option.bind_eq_some_iff.1 ha
      split at ha
      · rename_i hc
        obtain ⟨hone, hall, hset'⟩ := hc
        cases ha
        rintro l pt ho ⟨hset, E, α, V, hsa, hV, hst⟩
        rw [hT.ctx]
        generalize hqs : ps.flatten = qs at *
        have hH := hst.among.here
        obtain ⟨hsp, htc⟩ := hall E (mem_endings hst.few)
        have he : onHead (LVal.on r) (.split d rs : Head (Θo Φ) Empty) = onHead (LVal.on ⟨α, r.q, r.v⟩) (.split d rs) := head_agree (P := inside G.n) (fun v hv => (on_agree hst.lits.1 hv).symm) hlit
        obtain ⟨g₁, g₂⟩ := hH.cleave hsp
        have hlen : (R.p.quit E).A.length = R.p.A.length := Pat.quit_len
        rw [hlen] at g₂
        have hsz : (R.p.cleave t.1 qs).A.length = R.p.A.length + qs.length := by unfold Pat.cleave; simp
        have hreq : (onHead (LVal.on r) (.split d rs) : Head (Θo Φ) Empty).request pt.env = some (.core (.split (α t.1) (r.q t.2) (qs.map fun t => [r.q t]))) := by
          rw [he]
          show (((onOpd _ d).eval pt.env).bind LVal.desig?).bind _ = _
          rw [desig_on hst.env, ht]
          show (regionsOf pt.env _).map _ = _
          rw [regions_on hst.env, hps, hone]
          simp only [Option.map_some, List.map_map]
          rfl
        have hin : inside (R.p.cleave t.1 qs).A.length (.desigs (qs.zipIdx.map fun u => (R.p.A.length + u.2, u.1))) = true := by
          show List.all _ _ = true
          rw [List.all_eq_true]
          intro u hu
          obtain ⟨⟨a, b⟩, hv, rfl⟩ := List.mem_map.1 hu
          have := List.mem_zipIdx hv
          exact decide_eq_true (by rw [hsz]; show R.p.A.length + b < _; omega)
        obtain ⟨h₁, h₂, h₃⟩ := Loom.leads_sound (m := m) (hT := hT) (R' := R.cleft t.1 qs x) (x := x) (v := some (.desigs (qs.zipIdx.map fun u => (R.p.A.length + u.2, u.1)))) (d := .split (α t.1) (r.q t.2) (qs.map fun t => [r.q t])) (ch := []) ho hset hsa hV hst trivial g₁ rfl
          (fun C => trivial) ⟨rfl, rfl⟩ hset' (fun u hu => by cases hu; exact hin) htc fun m' o w s' _ hs => by
            obtain ⟨k₁, k₂, k₃, k₄⟩ := g₂ o w s' hs
            have hA : s'.S.A = pt.st.S.A ++ ((qs.map r.q).map (region pt.st.S)).map fun l => ⟨.modify, some (α t.1), l, .frame (pt.st.S.view U.ctx).top, true⟩ := by rw [k₄]; rfl
            have hlA : s'.S.A.length = pt.st.S.A.length + qs.length := by rw [hA]; simp
            have hC : s'.S = pt.st.S.set (splitEff (pt.st.S.view U.ctx) (α t.1) ((qs.map r.q).map (region pt.st.S))) := by rw [k₄]; rfl
            refine ⟨spread α R.p.A.length pt.st.S.A.length qs.length, fun i hi => spread_old hi, by show _ ≤ (R.p.cleave t.1 qs).A.length; omega, ?_, by show Here ((R.p.cleave t.1 qs).quit E) _ _ _ _; rw [quit_cleave]; exact k₂, ?_, fun k _ _ => by rw [k₃], ?_, fun i j h₁ h₂ h₃ => ?_⟩
            · rw [k₁]
              show _ = (Edge.normal, some (LVal.desigs _))
              rw [List.map_map]; rfl
            · exact hst.contents.same k₃ rfl
            · have hj : ∀ j, j < ((R.p.cleave t.1 qs).quit E).A.length ↔ j < R.p.A.length + qs.length := fun j => by rw [Pat.quit_len, hsz]
              refine ⟨⟨id, nofun, by rw [hC]; rfl, by rw [hC]; rfl⟩, fun b hb ⟨y, hy, _⟩ => ?_, fun j h₁ h₂ => ?_, ⟨fun b y hy _ => ⟨y, ?_, rfl, fun _ => rfl⟩, fun q _ => by rw [hC]; rfl, fun q _ _ => ⟨by rw [hC]; rfl, by rw [hC]; rfl, by rw [hC]; rfl, by rw [k₃]⟩, by rw [hC]; rfl⟩, fun hcl => clean_same (fun q hq => ?_) (by rw [hC]; rfl) (fun q y hy => by rw [hC] at hy; exact hy) hcl⟩
              · have hb' : b < pt.st.S.A.length + qs.length := by rw [← hlA]; exact lt_of_getElem? (show s'.S.A[b]? = some y from hy)
                have hb : pt.st.S.A.length ≤ b := hb
                refine ⟨R.p.A.length + (b - pt.st.S.A.length), ⟨Nat.le_trans hsp.1.1.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le hsp.1.1.2 (by rw [hlen]; omega))), (hj _).2 (by omega)⟩, by rw [hlen]; omega, ?_⟩
                rw [spread_new (by omega) (by omega)]; omega
              · rw [hlen] at h₂
                rw [spread_new h₂ ((hj j).1 h₁)]; exact Nat.le_add_right ..
              · rw [hA, List.getElem?_append_left (lt_of_getElem? (show pt.st.S.A[b]? = some y from hy))]; exact hy
              · exact (S3.Usable.congr (s := pt.st.S.flat) (s' := s'.S.flat) (by rw [hC]; rfl) (by rw [hC]; rfl) (by rw [hC]; rfl)).2 hq
            · have h₃ : j < (R.p.cleave t.1 qs).A.length := h₃
              rw [spread_new h₁ (by omega), spread_new (by omega) (by omega)]; omega
        exact ⟨_, hreq, h₁, h₂, h₃⟩
      · cases ha
    · cases ha
  · cases ha

end

end Ern.Corpus.ControlFlow.Roles
