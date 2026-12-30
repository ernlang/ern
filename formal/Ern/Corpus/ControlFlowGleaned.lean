import Ern.Corpus.ControlFlowEngaged
import Ern.Corpus.ControlFlowVeiled

/-!
# Control flow corpus: the operations whose result the data do not know (test module)

A load of an `Atomic` place gives any valid value (S2 C37; B1.4.6–8): the data only know that it is one datum. A store on such a place, once it is initialized, changes nothing that they follow (S2 C39). And the read
of an ordinary leaf whose content the data do not have gives one datum too (S1 §66).

* `Loom.gleans`: such an operation on the data; `Loom.gleans_sound`: it is legal, covered and disciplined, and the state after it is the state before.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Woven

section
variable {Φ : List Nat} {p : Pat} {α π : Nat → Nat} {st st' : Shared} {c : Nat} {V : Content} {i q : Nat} {o : Obs} {w : Edge × Option LVal}

/-- What a readable leaf of the pattern is in the state (S1 §66). -/
theorem Here.glimpse (h : Here p α π (st.over V) c) (hV : Overlay Φ st V) (hp : p.reads i q) : (Read3Pre (st.S.view c) (α i) [π q] ∧ region st.S (π q) = [π q]) ∧ st.S.flat.Usable (π q) ∧ ∃ v, V (π q) = some v ∧ v < 100 := by
  have hf := h.fit
  have hc : region st.S (π q) = [π q] := fit_cell hf hp.2.1 hp.2.2.2.1
  have hlf := leaf_of hp.2.2.2.1
  have hu : st.S.flat.Usable (π q) := hf.usable h.live hp.2.2.1
  have hcl : ContentLeaf Θf st.S (π q) := ⟨(hf.leaf hp.2.1).2 hlf, hu, (hf.init q hp.2.1 hlf).trans hp.2.2.2.2.2.2.1, ordinaryF _⟩
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((hV.stored.vInvO (π q)).2 hcl)
  have hv' := hV.valid _ v hv
  have hl := (Here.legal_read h hp hv hv').1
  have hl : Read3Pre (st.S.view c) (α i) (region st.S (π q)) := hl
  rw [hc] at hl
  exact ⟨⟨hl, hc⟩, hu, v, hv, hv'⟩

theorem atomic_disc {l : Nat} (hl : l ∈ Φ) : (Θo Φ).ks.SharedDiscipline l = some (.atomic 4 4) := ite_eq_left hl

/-- A write of what is initialized changes nothing in the state of the authorities (S2 C39). -/
theorem rewrite_same {S : SC} {ls : List Nat} (h : ∀ l ∈ ls, (S.view c).I l = .init) : writeSharedCEff S c ls = S := by
  unfold writeSharedCEff write3Eff
  rw [show (fun p => if p ∈ ls then InitSt.init else (S.view c).I p) = (S.view c).I from funext fun p => by
    split
    · rename_i hp; exact (h p hp).symm
    · rfl]
  rfl

/-- The leaf `q` is readable through `i`, by an activation that has the declared contents `L` to itself. -/
def Pat.glimpses (p : Pat) (L : List Nat) (i q : Nat) : Prop := p.reads i q ∧ (∀ b < p.A.length, p.s.ExercisableAt b .modify → p.ext ≤ b) ∧ ∀ k ∈ L, k < p.P.length ∧ HasRight p.s .modify k

instance decGlimpses (p : Pat) (L : List Nat) (i q : Nat) : Decidable (p.glimpses L i q) := by unfold Pat.glimpses; infer_instance

/-- What such an operation asks: its access, its place, and what the program is to give. -/
def Loom.glance (G : Loom Φ) (R : Pass) (x : Option Nat) : Head (Θo Φ) Empty → Option (Nat × Nat)
  | .observe d ord => ((d.eval (look R.env)).bind LVal.desig?).bind fun t => if LoadOrderOK ord ∧ t.2 ∈ G.flags then some t else none
  | .store d (some ord) e => ((d.eval (look R.env)).bind LVal.desig?).bind fun t => ((e.eval (look R.env)).bind LVal.data?).bind fun
      | [v] => if StoreOrderOK ord ∧ t.2 ∈ G.flags ∧ v < 49 ∧ x = none then some t else none
      | _ => none
  | .readV d => ((d.eval (look R.env)).bind LVal.desig?).bind fun t => if t.2 ∉ G.flags then some t else none
  | _ => none

/-- **Such an operation on the data**: a load of an `Atomic` place, a store of a literal on one that is initialized, or the read of an ordinary leaf; the result has the name `x`. -/
def Loom.gleans (G : Loom Φ) (R : Pass) (h : Head (Θo Φ) Empty) (x : Option Nat) : Prop := headAll (inside G.n) h = true ∧
  OptP (G.glance R x h) (fun t => ∀ E ∈ endings R.kids.length, (R.p.quit E).glimpses G.L t.1 t.2) False

instance decGleans (G : Loom Φ) (R : Pass) (h : Head (Θo Φ) Empty) (x : Option Nat) : Decidable (G.gleans R h x) := by unfold Loom.gleans; infer_instance

/-- A step that changes nothing, of a context that lives and has its declared contents to itself. -/
theorem Aside.idle {s : Shared} {a : Nat} {L Y : List Nat} (hl : lifeOf s.S a ≠ some .done) (h : ∀ l ∈ L, HasRight (s.S.view a) .modify l) : Aside a L Y s s :=
  { Aside.still (a := a) (s := s) rfl rfl rfl with
    cells := fun _ _ _ => ⟨rfl, fun _ => .rfl, fun _ => ⟨id, id, fun _ => ⟨rfl, rfl⟩⟩⟩
    lents := h
    yields := fun _ _ => ⟨fun _ _ h _ => h, fun e => absurd e hl⟩ }

variable {W : Weave (Θo Φ)} {G : Loom Φ} {U : Ground Φ} {r : Sense} {m : Mach}

/-- **It is legal, covered and disciplined, it changes nothing, and it gives one datum** (S1 §66; S2 C37, C39; B1.4.6–8). -/
theorem Loom.gleans_sound {hT : Tends W G U r} {R : Pass} {h : Head (Θo Φ) Empty} {x : Option Nat} (hg : G.gleans R h x) {l : Past (Θo Φ) Empty} {pt : Point} (ho : W.owed l) (hp : (G.fact U r hT R).holds l pt) :
    ∃ d, (onHead (LVal.on r) h).request pt.env = some (.core d) ∧ Legal W.ctx d pt.st ∧ Covered (Θo Φ) pt.st.S d ∧
      ∀ o w st', Adm m d pt.st o → Succ W.ctx d pt.st o w st' → w.1 = .normal ∧ W.owed (l ++ [Rec.of W.ctx d o pt.st st']) ∧ st' = pt.st ∧ (x = none ∨ ∃ n, w.2 = some (.data [n])) := by
  obtain ⟨hlit, hg⟩ := hg
  cases ht : G.glance R x h with
  | none => rw [ht] at hg; exact hg.elim
  | some t =>
  rw [ht] at hg
  obtain ⟨hset, E, α, V, hsa, hV, hst⟩ := hp
  rw [hT.ctx]
  have hE := mem_endings hst.few
  have hH := hst.among.here
  have hν := hT.known.reads
  have hk : KInvCA pt.st.S := hH.kernel
  have he : onHead (LVal.on r) h = onHead (LVal.on ⟨α, r.q, r.v⟩) h := head_agree (P := inside G.n) (fun v hv => (on_agree hst.lits.1 hv).symm) hlit
  have hlv : pt.st.S.Live U.ctx := live_top hH.live
  obtain ⟨hrd, hext, hown⟩ := hg E hE
  -- what is common: a step that changes nothing
  have calm : ∀ {d : Demand (Θo Φ)} {o w st'}, Succ U.ctx d pt.st o w st' → st' = pt.st → d.fresh pt.st.S = none → d.Free → W.owed (l ++ [Rec.of U.ctx d o pt.st st']) := fun {d o w st'} hs e hf hor => by
    subst e
    refine hT.owed ho ⟨⟨w, hs⟩, hk, ?_, Crew.orderly_free hor, live_iff_life.1 hlv, hst.home hset hT, hst.lone, hst.among.clean, hst.grown.1, hH.known, fun _ => ⟨rfl, hf⟩⟩
    refine Aside.idle (by rw [live_iff_life.1 hlv]; nofun) fun l hl => ?_
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hl
    obtain ⟨g₁, g₂⟩ := hown k hk'
    exact hH.fit.right hk (in_ext hext) g₁ g₂
  obtain ⟨⟨hrp, hreg⟩, hu, v₀, hv₀, hv₁⟩ := hH.glimpse hV hrd
  have hcell : ∀ {l}, l ∈ region pt.st.S (r.q t.2) → l = r.q t.2 := fun h => by rw [hreg] at h; exact List.mem_singleton.1 h
  have nosync : ∀ {l}, (Θo Φ).ks.SharedDiscipline l ≠ some .synchronized := fun {l} h => by
    have h : (if l ∈ Φ then some (Discipline.atomic 4 4) else none) = some .synchronized := h
    split at h <;> cases h
  have hsame : ∀ {st' : Shared}, st'.S = pt.st.S → st'.V = pt.st.V → st'.L = pt.st.L → st' = pt.st := fun {st'} h₁ h₂ h₃ => by
    obtain ⟨S₁, V₁, L₁⟩ := st'
    cases (show S₁ = _ from h₁); cases (show V₁ = _ from h₂); cases (show L₁ = _ from h₃); rfl
  rw [he]
  unfold Loom.glance at ht
  split at ht
  · -- a load
    rename_i d ord
    obtain ⟨t', hd, ht⟩ := Option.bind_eq_some_iff.1 ht
    split at ht
    · rename_i hc
      cases ht
      have hF : r.q t.2 ∈ Φ := (hT.flags t.2).2 hc.2
      have hpre : KPre U.ctx (.observe (α t.1) (r.q t.2) ord : Demand (Θo Φ)) pt.st := by
        show OptP (ControlFlow.unitOf (region pt.st.S (r.q t.2))) (fun l => ReadSharedPre (Θo Φ).ks pt.st.S U.ctx (α t.1) l ord) False
        rw [hreg]
        exact ⟨hrp, hF, ⟨4, 4, atomic_disc hF⟩, fun ⟨al, e⟩ => (by rw [atomic_disc hF] at e; cases e), hc.1⟩
      refine ⟨.observe (α t.1) (r.q t.2) ord, ?_, ⟨hpre, encap_of_no_entry hsa.lib hpre, hu⟩, trivial, fun o w st' ha hs => ?_⟩
      · show (((onOpd _ d).eval pt.env).bind LVal.desig?).map _ = _
        rw [desig_on hst.env, hd]; rfl
      · have e := hsame (kout_ok hs.1 hs.2.2.1).2.2.2 hs.2.2.2.1 hs.2.2.2.2.1
        have hw : w = result pt.st.S (.observe (α t.1) (r.q t.2) ord : Demand (Θo Φ)) o := hs.2.2.2.2.2
        have hsh : Shape pt.st.S (.observe (α t.1) (r.q t.2) ord : Demand (Θo Φ)) o := ha.1
        cases o with
        | val v => exact ⟨by rw [hw]; rfl, calm hs e rfl trivial, e, .inr ⟨v, by rw [hw]; rfl⟩⟩
        | _ => exact hsh.elim
    · cases ht
  · -- a store of a literal
    rename_i d ord e
    obtain ⟨t', hd, ht⟩ := Option.bind_eq_some_iff.1 ht
    obtain ⟨vs, he, ht⟩ := Option.bind_eq_some_iff.1 ht
    split at ht
    · rename_i v
      split at ht
      · rename_i hc
        cases ht
        obtain ⟨hc₁, hc₂, hc₃, rfl⟩ := hc
        have hF : r.q t.2 ∈ Φ := (hT.flags t.2).2 hc₂
        have hzero : ¬ ZeroAtomic (Θo Φ).ks (r.q t.2) := fun ⟨al, e⟩ => by rw [atomic_disc hF] at e; cases e
        have hpre : KPre U.ctx (.store (α t.1) (r.q t.2) (some ord) [v] : Demand (Θo Φ)) pt.st := by
          refine ⟨⟨fun l hl => ?_, fun l hl => ?_, hrp.exercisable, fun l hl => ?_, fun l hl => ?_⟩, ⟨fun l hl => ?_, fun l hl => ?_, ?_, fun _ => hc₁, fun h => ?_, fun h => ?_⟩, fun h => absurd rfl h⟩
          · exact hrp.usable l (by rw [← hreg]; exact hl)
          · rw [hcell hl]; exact hF
          · exact hrp.effectivePresent l (by rw [← hreg]; exact hl)
          · exact hrp.anchorsValid l (by rw [← hreg]; exact hl)
          · rw [hcell hl, atomic_disc hF]; nofun
          · rw [hcell hl]; exact hzero
          · rw [hreg]; exact List.length_filter_le ..
          · exact absurd (show Option.map Discipline.cls ((Θo Φ).ks.SharedDiscipline (r.q t.2)) = some 0 by rw [atomic_disc hF]; rfl) (h _ (by rw [hreg]; exact .head _))
          · exact absurd ⟨h.1, fun l hl l' hl' => by rw [hcell hl, hcell hl']⟩ h.2
        refine ⟨.store (α t.1) (r.q t.2) (some ord) [v], ?_, ⟨hpre, encap_of_no_entry hsa.lib hpre, hu, fun l _ h => absurd h nosync, by rw [hreg]; rfl, fun l hl v' h' => ?_, fun l hl ho' => ?_⟩, trivial, fun o w st' _ hs => ?_⟩
        · show (((onOpd _ d).eval pt.env).bind LVal.desig?).bind _ = _
          rw [desig_on hst.env, hd]
          show (((onOpd _ e).eval pt.env).bind LVal.data?).map _ = _
          rw [data_on hst.env, he]
          show some (Req.core (Demand.store _ _ _ [r.v v])) = _
          rw [hν.lit (by omega)]
        · rw [hreg] at h'
          cases List.mem_singleton.1 (assoc_mem h'); omega
        · exact absurd (hcell hl ▸ hF) (ordinary_iff.1 ho')
        · have hS : st'.S = writeSharedCEff pt.st.S U.ctx (region pt.st.S (r.q t.2)) := (kout_ok hs.1 hs.2.2.1).2.2.2
          have hVe : st'.V = setContents (Θo Φ) pt.st.V (region pt.st.S (r.q t.2)) [v] := hs.2.2.2.1
          have e := hsame (hS.trans (rewrite_same fun l hl => hrp.init l (by rw [← hreg]; exact hl))) (hVe.trans (funext fun l => by
            unfold setContents
            split
            · rename_i ho'
              rw [hreg]
              cases h : assoc [r.q t.2] [v] l with
              | none => rfl
              | some _ => exact absurd (List.mem_singleton.1 (assoc_key h) ▸ hF) (ordinary_iff.1 ho')
            · rfl)) hs.2.2.2.2.1
          exact ⟨by rw [show w = (.normal, none) from hs.2.2.2.2.2], calm hs e rfl trivial, e, .inl rfl⟩
      · cases ht
    · cases ht
  · -- the read of an ordinary leaf
    rename_i d
    obtain ⟨t', hd, ht⟩ := Option.bind_eq_some_iff.1 ht
    split at ht
    · rename_i hc
      cases ht
      have hF : r.q t.2 ∉ Φ := fun h => hc ((hT.flags t.2).1 h)
      have hpre : KPre U.ctx (.readV (α t.1) (r.q t.2) : Demand (Θo Φ)) pt.st := by
        show Read3Pre _ _ (region pt.st.S (r.q t.2)); rw [hreg]; exact hrp
      refine ⟨.readV (α t.1) (r.q t.2), ?_, ⟨hpre, encap_of_no_entry hsa.lib hpre, hu, fun l _ h => absurd h nosync, fun l hl h => ?_, fun l hl _ => ?_⟩, trivial, fun o w st' ha hs => ?_⟩
      · show (((onOpd _ d).eval pt.env).bind LVal.desig?).map _ = _
        rw [desig_on hst.env, hd]; rfl
      · have h : Option.map Discipline.cls ((Θo Φ).ks.SharedDiscipline l) = some 0 := h
        rw [hcell hl, show (Θo Φ).ks.SharedDiscipline (r.q t.2) = none from ite_eq_right hF] at h; cases h
      · rw [hcell hl, ← hV.same _ hF, hv₀]; exact hv₁
      · have e := hsame (kout_ok hs.1 hs.2.2.1).2.2.2 hs.2.2.2.1 hs.2.2.2.2.1
        have hw : w = result pt.st.S (.readV (α t.1) (r.q t.2) : Demand (Θo Φ)) o := hs.2.2.2.2.2
        have hsh : Shape pt.st.S (.readV (α t.1) (r.q t.2) : Demand (Θo Φ)) o := ha.1
        cases o with
        | content vs =>
          have hlen : vs.length = (region pt.st.S (r.q t.2)).length := hsh
          rw [hreg] at hlen
          obtain ⟨n, rfl⟩ := List.length_eq_one_iff.1 hlen
          exact ⟨by rw [hw]; rfl, calm hs e rfl trivial, e, .inr ⟨n, by rw [hw]; rfl⟩⟩
        | _ => exact hsh.elim
    · cases ht
  · cases ht

end

end Ern.Corpus.ControlFlow.Roles
