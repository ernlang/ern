import Ern.ControlFlow.Assured

/-!
# Justified executions make typed observations (B1.4.6–8; B1.8; B8.4, point 2; P21; P35; P36, `SourceOK`, `ValueCover`)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.4.6–8, B1.8, B8.4 and Appendix A, P21, P35 and P36. The machine is the raw one, and nothing is said of its legality: a success has its own contract, which gives a valid value to each of its writes.

* `causal_induction`: a graph without cycle in `(po ∪ sw ∪ rf)⁺`, with a finite causal past, has the induction on this past (S2 C34);
* `Rawly`: what a configuration of the raw machine keeps of the text of the program: the leaves of the classes `Atomic` and `Synchronized` exist, and no transfer moves one;
* `write_valid`: the value that an event writes on such a leaf is valid, if the value that the same event reads is;
* `read_valid`: the value of each observation of such a leaf is valid: that of an atomic unit by its `rf` source, that of another leaf by its eligible source, and that of the start by the contract of the declarations (B1.6);
* `valued`: **`Aim.Valued`**: a justified execution makes typed observations only.

Neither the simulation, nor a legality, nor the uniqueness of a source is used.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {ρ : Realization Θ}

/-- **Induction on the causal past** (P35; S2 C34, C34.6): the relation has no cycle and each event has finitely many predecessors. -/
theorem causal_induction {E C U V S : Type} {G : Graph E C U V S} (hac : G.NoThinAirERN) (hfin : G.FiniteCausalPast) {φ : E → Prop} (h : ∀ r, (∀ w, Relation.TransGen G.PoSwRf w r → φ w) → φ r) (r : E) : φ r := by
  have key : ∀ (n : Nat) (r : E) (l : List E), l.length ≤ n → (∀ d, Relation.TransGen G.PoSwRf d r → d ∈ l) → φ r := by
    intro n
    induction n with
    | zero => intro r l hl hp; exact h r fun w hw => by have := hp w hw; rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)] at this; cases this
    | succ n ih =>
      intro r l hl hp
      refine h r fun w hw => ?_
      have hwl := hp w hw
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hwl
      refine ih w (a ++ b) (by simp at hl ⊢; omega) fun d hd => ?_
      have := hp d (hd.trans hw)
      simp only [List.mem_append, List.mem_cons] at this ⊢
      rcases this with h | rfl | h
      · exact .inl h
      · exact absurd hd (hac d)
      · exact .inr h
  obtain ⟨l, hl⟩ := hfin r
  exact key l.length r l (Nat.le_refl _) hl

/-! ## The configurations of the raw machine (B1.8) -/

section
variable {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)}

/-- **What the text of the program gives at a request of the raw machine** (B1.5; B1.6; B3.9.1): the leaves of the classes `Atomic` and `Synchronized` exist, and no transfer moves one. -/
theorem raw_fixed (hP : InitContract P) (hB : Fragment B P) (ht : PreExec₀ P (Ext.empty Θ) t) (h : Records P t cfg acts more) {i : Nat} {x : Happening Θ} (hx : annals cfg acts more i = some x) (hd : x.source.2.1.Unbooted) (hn : ∀ a rg m, x.source.2.1 ≠ .bootDerive a rg m) (ho : ¬ x.Opens) : Fixed Θ (cfg i).st x.source.2.1 := by
  obtain ⟨hp, h₀⟩ := h.proceeds hP ht
  -- the machine reaches the configuration
  have harr : ∀ i, ∃ hh, Run (Step P (Ext.empty Θ) .raw) (.running P.init) hh (.running (cfg i)) := fun i => by
    induction i with
    | zero => rw [h₀]; exact ⟨[], .nil _⟩
    | succ i ih =>
      obtain ⟨hh, hr⟩ := ih
      cases ha : going acts i with
      | none => rw [hp.rest i ha]; exact ⟨hh, hr⟩
      | some a => exact ⟨_, hr.append (.cons (hp.step i a ha) (.nil _))⟩
  have hlive : ∀ i, ControlLive (cfg i) := fun i => by
    induction i with
    | zero => exact hp.live
    | succ i ih =>
      cases ha : going acts i with
      | none => rw [hp.rest i ha]; exact ih
      | some a => exact controlLive_step (Ext.empty_lawful .raw) ih (hp.step i a ha)
  obtain ⟨hh, hr⟩ := harr i
  have hw : Worded B P (cfg i) := discreet_run hB.discreet hr
  -- the producer has a control
  obtain ⟨q, hq, hrq⟩ : ∃ q, (cfg i).Q x.source.1 = some q ∧ request P q = some (.core x.source.2.1) := by
    replace hx : (more i).or (historyOf cfg (going acts) i) = some x := hx
    cases hm : more i with
    | some y =>
      rw [hm] at hx; cases hx
      cases x with
      | initial => exact absurd trivial ho
      | tried c d v st => exact (h.added.tried i c d v st hm).2
      | begun c d o st st' n => exact (h.added.begun i c d o st st' n hm).2.1
      | done c d o st st' => exact absurd hm (h.added.only i c d o st st')
    | none =>
      rw [hm] at hx
      obtain ⟨a, ha, hx⟩ := Option.bind_eq_some_iff.1 (show historyOf cfg (going acts) i = some x from hx)
      have hs := hp.step i a ha
      cases a with
      | op c r o lbls new =>
        cases r with
        | ext x => exact x.elim
        | core d =>
          cases hx
          rcases step_shapes hs with ⟨_, _, _, _, ⟨e, -⟩ | ⟨e, -⟩, -⟩ | ⟨c', q, d', o', w, e, hq, hr, -⟩ <;> cases e
          exact ⟨q, hq, hr⟩
      | _ => cases hx
  have hbg : ∀ q, (cfg i).Q 0 = some q → q.phase.Begun := fun q₀ hq₀ n hpn => by
    have hC := (hw.entry q₀ hq₀).2.1 ⟨n, hpn⟩
    have hc : x.source.1 = 0 := by
      have := Nat.lt_of_not_le fun h' => not_live_of_ge h' ((hlive i x.source.1).1 (by rw [hq]; nofun)); omega
    rw [hc] at hq
    obtain rfl : q₀ = q := Option.some.inj (hq₀.symm.trans hq)
    obtain ⟨ph, env, pay, cur, kk, nx⟩ := q₀
    simp only at hpn; subst hpn
    simp only [request] at hrq
    generalize x.source.2.1 = d at hrq hd hn
    split at hrq <;> cases hrq
    · exact hn _ _ _ rfl
    · exact hd
  have hs := (scope_run hr hbg).2
  have ha := hw.asks hB.discreet hq hrq
  exact ⟨fun ⟨a, s, a', t', e⟩ => hB.carried (by rw [e] at ha; exact ha), fun l hl => Nat.lt_of_lt_of_le (hB.observed l hl) hs⟩

end

/-! ## The value of a write (B1.4.2–8; B3.9.1; S2 C48) -/

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

/-- The value that an event writes. -/
def Trait.puts : Trait → Option (Nat × Nat)
  | .write l v | .store l _ v | .update l _ _ v => some (l, v)
  | _ => none

/-- The value that an event reads. -/
def Trait.takes : Trait → Option (Nat × Nat)
  | .read l v | .load l _ v | .update l _ v _ => some (l, v)
  | _ => none

/-- **A success writes a valid value on each leaf of the class `Atomic` or `Synchronized` that it writes** (B1.4.2–8; B3.9.1; S2 C48), if the value that the same event has read is valid. The contract of the operation gives it, on the raw machine too. -/
theorem write_valid (hρ : ρ.Lawful) (hR : Represents Θ) (hdd : DDSound Θ.ks.toK) (hk : KInvCA st.S) (hs : Succ c d st o w st') (hf : (d.Launches ∨ ∃ a s a' t, d = .transfer a s a' t) → Fixed Θ st d) {m : Trait} (hm : m ∈ (ρ.beat c st st' d o).all) {l v : Nat} (hp : m.puts = some (l, v)) (hl : ¬ Ordinary Θ l) (ha : AtomicLeaf Θ.ks l ∨ m = .write l v)
    (hr : ∀ v₀, m.takes = some (l, v₀) → Θ.Valid l v₀) : Θ.Valid l v := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hc := hs.2.1.2
  have none_ : ∀ {ls : List Trait}, (∀ x ∈ ls, x.puts = none) → m ∈ ls → Θ.Valid l v := fun h hm => by rw [h m hm] at hp; cases hp
  have written : ∀ {p : Nat} {vs : List Nat}, WriteOK (Θ := Θ) st.S (region st.S p) vs → l ∈ region st.S p → v = (assoc (region st.S p) vs l).getD 0 → Θ.Valid l v := fun {p vs} h hlp e => by
    obtain ⟨u, hu⟩ := assoc_some h.1 hlp
    rw [e, hu]; exact h.2.1 l hlp u hu
  have life : ∀ {x : Trait}, x ∈ opens st st' ∨ x ∈ shuts st st' → x.puts = none := fun h => by rcases h with h | h <;> · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; rfl
  cases d with
  | write a p vs =>
    have hm := (Beat.of_mem (Beat.mem_on.1 hm)).resolve_right fun e => by rw [e] at hp; cases hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
    cases hp; exact written hc.2.2 hy rfl
  | store a p ord vs =>
    have hm := (Beat.of_mem hm).resolve_right fun e => by rw [e] at hp; cases hp
    have hy : ∃ y ∈ region st.S p, m = stores Θ ord y ((assoc (region st.S p) vs y).getD 0) := by
      rcases List.mem_append.1 hm with hx | hx <;> · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨y, (List.mem_filter.1 hy).1, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hy
    unfold stores at hp; split at hp <;> cases hp <;> exact written hc.2.2 hy rfl
  | rmw a p ord f args =>
    cases o with
    | val v₁ =>
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        cases List.mem_singleton.1 hm; cases hp
        exact hc.2.2 l (by rw [unitOf_eq hu]; exact .head _) v₁ (hr v₁ rfl)
      · cases List.mem_singleton.1 hm; cases hp
    | _ => exact none_ (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm
  | cas a p sc fl q e n =>
    cases o with
    | cas v₁ b =>
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        cases List.mem_singleton.1 hm
        cases b <;> cases hp
        exact hc.2.2 l (by rw [unitOf_eq hu]; exact .head _)
      · cases List.mem_singleton.1 hm; cases hp
    | _ => exact none_ (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm
  | install x a p =>
    rcases Realization.install_mem.1 hm with rfl | rfl <;> cases hp
    exact hR.stored x l hl
  | transfer a src a' dst =>
    -- no transfer of the fragment reaches such a leaf
    exfalso
    have hf := hf (.inr ⟨a, src, a', dst, rfl⟩)
    have hm := (Beat.of_mem ((Realization.transfer_mem hm).resolve_right fun e => by rw [e] at hp; cases hp)).resolve_right fun e => by rw [e] at hp; cases hp
    have hxf : HXfer Θ st.S.P src dst := hc.1
    have hso := sources_ordinary hk.1.1.2 (transferPre_conveys hpre) hxf fun l l' _ h₁ h₂ h₃ => hf.carried ⟨a, src, a', dst, rfl⟩ l l' h₁ h₂ h₃
    rcases copies_leaf hm (l := l) (by cases m <;> cases hp <;> rfl) with h | ⟨l₀, h, hcr⟩
    · exact hl (hso l h)
    · have := hxf l₀ h
      rw [hcr] at this
      exact this.1.2 hl (hso l₀ h)
  | launch ps s vs =>
    exfalso
    have hf := hf (.inl trivial)
    have hk' : KInvCA st'.S := lrun_kInvCA hdd (succ_trace hs).restricted.run hk
    rcases List.mem_append.1 ((Realization.launch_mem hm).resolve_right fun e => by rw [e] at hp; cases hp) with h | h
    · rcases List.mem_append.1 h with h | h
      · rw [life (.inl h)] at hp; cases hp
      · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
        obtain ⟨l₀, hl₀, h⟩ := List.mem_flatMap.1 h
        split at h
        · rename_i l' hcr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> cases hp
          have hd := launch_dst hk hs hx
          have h₁ := (SyncInitAux.corr_leaf' (t := st'.S.flat) hk'.1.1.2 hd (launch_shape hs hx) hl₀ hcr).1
          have h₂ := Frames.partOf_le (mem_footprint.1 h₁).2.2
          have := hf.observed l hl
          omega
        · cases h
    · cases List.mem_singleton.1 h; cases hp
  | mutex op =>
    cases op with
    | create m' =>
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        have hm : m = .write u ρ.free := by
          rcases List.mem_cons.1 hm with rfl | hm
          · rfl
          · cases List.mem_singleton.1 hm; cases hp
        subst hm; cases hp
        replace hc : OptP (controllerAt Θ.L st.S m'.2) (fun l => AtomicLeaf Θ.ks l ∧ ¬ ZeroAtomic Θ.ks l) False := hc
        rw [hu] at hc
        exact (hρ.typed _ _ _ hu hc.1).1
      · cases List.mem_singleton.1 hm; cases hp
    | acquire m' s | unlock m' g | recover m' =>
      unfold Realization.beat at hm; dsimp only at hm
      split at hm <;> simp [Beat.all] at hm
      · rename_i u hu
        first
          | (subst hm; cases hp; exact (hρ.typed _ _ _ hu (ha.resolve_right nofun)).1)
          | (rcases hm with rfl | rfl <;> cases hp <;> first | exact (hρ.typed _ _ _ hu (ha.resolve_right nofun)).1 | exact (hρ.typed _ _ _ hu (ha.resolve_right nofun)).2)
      · subst hm; cases hp
  | readV | follow =>
    cases o with
    | content vs =>
      refine none_ (fun x hx => ?_) ((Beat.of_mem (Beat.mem_on.1 hm)).resolve_right fun e => by rw [e] at hp; cases hp)
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rfl
    | _ => exact none_ (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm
  | observe =>
    cases o with
    | val v₁ => unfold Realization.beat at hm; dsimp only at hm; split at hm <;> cases List.mem_singleton.1 hm <;> cases hp
    | _ => exact none_ (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm
  | endV | free | exit | bootExit => exact none_ (fun x hx => by rcases List.mem_append.1 hx with h | h <;> first | exact life (.inr h) | (cases List.mem_singleton.1 h; rfl)) (show m ∈ shuts st st' ++ [.loss] from hm)
  | alloc | enter | bootEnter => exact none_ (fun x hx => by rcases List.mem_append.1 hx with h | h <;> first | exact life (.inl h) | (cases List.mem_singleton.1 h; rfl)) (show m ∈ opens st st' ++ [.loss] from hm)
  | finish =>
    exact none_ (fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · exact life (.inr h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl) (show m ∈ shuts st st' ++ [.loss, .role (.complete c)] from hm)
  | join e => exact none_ (fun x hx => by cases List.mem_singleton.1 hx; rfl) (show m ∈ [Trait.role (.join e)] from hm)
  | derive | bootDerive | release | split => exact none_ (ls := [.loss]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm
  | _ => exact none_ (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm

end

/-! ## The value of an observation (P35; P36, `SourceOK`; S2 C31, C34.1, C52) -/

/-- What the justification says, on the data of a triple (P35): an earlier write of the value, or the declaration of the start. -/
theorem Justified.sources {Ev : Type} {t : Trace Θ Empty} {G : Graph Ev Nat Nat Nat Nat} {d : Produced ρ Ev} (h : Justified ρ t G d) : ∀ (r : Ev) (l v : Nat), traitAt ρ d.hist (cast d.same r) = some (.read l v) → ¬ Ordinary Θ l → ¬ OneUnit Θ l → (∃ w, traitAt ρ d.hist (cast d.same w) = some (.write l v) ∧ G.HB w r) ∨ ∃ ws st, d.hist 0 = some (.initial ws st) ∧ (l, v) ∈ ws := by
  cases h with
  | mk h => exact fun r l v h₁ h₂ h₃ => (h r l v h₁ h₂ h₃).imp (fun ⟨w, hw⟩ => ⟨w, hw.writes, hw.before⟩) Original.declared

section
variable {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop}

/-- **The value of each observation of a leaf of the class `Atomic` or `Synchronized` is valid** (B8.4, point 2; P36, `SourceOK`; S2 C31, C34.1, C52), by induction on the causal past: the source writes this very value, and what it has read itself comes before it. -/
theorem read_valid (hP : InitContract P) (hB : Fragment B P) (hR : Represents Θ) (hρ : ρ.Lawful) (ht : PreExec₀ P (Ext.empty Θ) t) (h : Records P t cfg acts more) (hc : (ρ.graph (annals cfg acts more) rf mo).EventConsistent) (hfin : (ρ.graph (annals cfg acts more) rf mo).FiniteCausalPast)
    (hj : ∀ r l v, traitAt ρ (annals cfg acts more) r = some (.read l v) → ¬ Ordinary Θ l → ¬ OneUnit Θ l → (∃ w, traitAt ρ (annals cfg acts more) w = some (.write l v) ∧ (ρ.graph (annals cfg acts more) rf mo).HB w r) ∨ ∃ ws st, annals cfg acts more 0 = some (.initial ws st) ∧ (l, v) ∈ ws) (r : (ρ.chronicle (annals cfg acts more)).Ev) :
    ∀ t' l v, traitAt ρ (annals cfg acts more) r = some t' → t'.takes = some (l, v) → ¬ Ordinary Θ l → (AtomicLeaf Θ.ks l ∨ t' = .read l v) → Θ.Valid l v := by
  have hU := h.unfolding hP ht
  refine causal_induction hc.2.2.2.2.2.1 hfin (φ := fun r => ∀ t' l v, traitAt ρ (annals cfg acts more) r = some t' → t'.takes = some (l, v) → ¬ Ordinary Θ l → (AtomicLeaf Θ.ks l ∨ t' = .read l v) → Θ.Valid l v) (fun r ih t' l v htr htk hl hat => ?_) r
  -- the declared contents are valid
  have declared : ∀ {i ws st l v}, annals cfg acts more i = some (.initial ws st) → (l, v) ∈ ws → Θ.Valid l v := fun {i ws st l v} hx hm => by
    cases (h.at_start hP ht hx trivial).2.1
    exact hP.typed l v (Program.mem_founds.1 hm).2
  -- the value that a source writes is valid
  have source : ∀ {w tw}, Relation.TransGen (ρ.graph (annals cfg acts more) rf mo).PoSwRf w r → traitAt ρ (annals cfg acts more) w = some tw → tw.puts = some (l, v) → (AtomicLeaf Θ.ks l ∨ tw = .write l v) → Θ.Valid l v := fun {w tw} hw htw hp ha => by
    obtain ⟨-, ⟨c, d, v', -, hm⟩ | ⟨c, d, o, st', w', hop, hs, hm⟩ | ⟨n, rfl⟩ | ⟨ws, l', v', hx, hm, -, rfl⟩⟩ := trait_cases hU htw
    · obtain ⟨u, o, rfl, -⟩ := ρ.loads _ d v' tw hm; cases hp
    · obtain ⟨z, hz, hzs, hzo⟩ : ∃ z, annals cfg acts more w.1 = some z ∧ z.source.2.1 = d ∧ ¬ z.Opens := by
        rcases hop with ⟨h', -⟩ | ⟨n, h', -⟩ <;> exact ⟨_, h', rfl, id⟩
      refine write_valid hρ hR hU.disjoint (hU.kernels w.1) hs (fun hd => ?_) (List.mem_of_getElem? hm) hp hl ha fun v₀ h₀ => ?_
      · subst hzs
        refine raw_fixed hP hB ht h hz ?_ ?_ hzo
        · rcases hd with hd | ⟨a, s, a', t', e⟩
          · generalize z.source.2.1 = d at hd; cases d <;> first | exact hd.elim | trivial
          · rw [e]; trivial
        · rintro a rg m e
          rw [e] at hd; rcases hd with hd | ⟨_, _, _, _, e⟩
          · exact hd
          · cases e
      · refine ih w hw tw l v₀ htw h₀ hl (ha.imp_right fun e => ?_)
        rw [e] at h₀; cases h₀
    · cases hp
    · cases hp; exact declared hx hm
  have hacc := trait_acc (rf := rf) (mo := mo) htr
  by_cases hro : (ρ.graph (annals cfg acts more) rf mo).ReadOn r l
  · -- an atomic unit: the source is that of `rf`
    replace hro : (ρ.graph (annals cfg acts more) rf mo).ReadOn r l ∧ (ρ.graph (annals cfg acts more) rf mo).valR r = some v := by
      refine ⟨hro, ?_⟩
      have hu := hro.1
      unfold Graph.unitOf at hu; unfold Graph.valR
      rw [hacc] at hu ⊢
      cases t' <;> cases htk
      · by_cases ho : OneUnit Θ l <;> simp [Realization.mark, ho, accOf] at hu ⊢
      · rfl
      · rfl
    obtain ⟨⟨w, hw⟩, -⟩ := hc.1.2.1 r l hro.1
    obtain ⟨u, hwm, hru⟩ := hc.1.1 w r hw
    cases Chronicle.unit_unique hro.1.1 hru.1
    obtain ⟨v', hv₁, hv₂⟩ := hc.1.2.2 w r hw
    cases hro.2.symm.trans hv₂
    obtain ⟨tw, htw, hlw⟩ := unit_leaf hwm.1
    unfold Graph.valW at hv₁
    have huw := hwm.1
    unfold Graph.unitOf at huw
    rw [trait_acc htw] at hv₁ huw
    have hp : tw.puts = some (l, v) := by
      cases tw <;> cases hlw
      case read => by_cases ho : OneUnit Θ l <;> simp [Realization.mark, ho, accOf] at hv₁
      case write => by_cases ho : OneUnit Θ l <;> simp [Realization.mark, ho, accOf] at hv₁; subst hv₁; rfl
      case load => cases hv₁
      case store => cases hv₁; rfl
      case update => cases hv₁; rfl
    refine source (.single (.inr (.inr hw))) htw hp ?_
    by_cases ha : AtomicLeaf Θ.ks l
    · exact .inl ha
    · -- the read is not an ordinary one, which would be on a unit
      exfalso
      have hrd := hat.resolve_left ha
      have hu := hro.1.1
      unfold Graph.unitOf at hu
      rw [hacc, hrd] at hu
      simp [Realization.mark, show ¬ OneUnit Θ l from fun h => ha h.1, accOf] at hu
  · -- an ordinary read of a leaf that is no unit: the source is an eligible one, or the start
    obtain ⟨rfl, ho⟩ : t' = .read l v ∧ ¬ OneUnit Θ l := by
      unfold Graph.ReadOn Graph.unitOf Graph.Reads Graph.kind? at hro
      rw [hacc] at hro
      cases t' <;> cases htk
      · refine ⟨rfl, fun ho => hro ?_⟩
        simp [Realization.mark, ho, accOf, UKind.kind, Kind.Reads]
      · exact absurd ⟨rfl, _, rfl, trivial⟩ hro
      · exact absurd ⟨rfl, _, rfl, trivial⟩ hro
    rcases hj r l v htr hl ho with ⟨w, htw, hhb⟩ | ⟨ws, st, hx, hm⟩
    · exact source (hb_past hhb) htw rfl (.inr rfl)
    · exact declared hx hm

end

/-- An event of a trait of a successful operation. -/
theorem event_of {H : Nat → Option (Happening Θ)} {i c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hx : H i = some (.done c d o st st')) {m : Trait} (hm : m ∈ (ρ.beat c st st' d o).all) : ∃ e : (ρ.chronicle H).Ev, e.1 = i ∧ traitAt ρ H e = some m := by
  have hm' : (c, m) ∈ ρ.events (.done c d o st st') := List.mem_append_left _ (List.mem_map_of_mem hm)
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hm'
  exact ⟨produced hx k hk, rfl, (traitAt_some (e := produced hx k hk) hx hk).trans (congrArg (fun z => some z.2) e)⟩

/-- **`Aim.Valued`** (B8.4, point 2; P36, `SourceOK`, `ValueCover`), under the acceptance, of which the contract of the entry alone is used, the fragment, and the contracts of the types and of the realization. -/
theorem valued (hA : Accepted Γ P) (hB : Fragment B P) (hE : Aim.Established ρ) : Aim.Valued P ρ := by
  rintro ⟨t, Ev, G, dt⟩ ⟨he, hj⟩
  refine ⟨he, ?_⟩
  obtain ⟨hpre, hcorr, hcons, hpast⟩ := he
  replace hcorr : Mirrors P ρ t G dt := hcorr
  replace hj : Justified ρ t G dt := hj
  replace hpre : PreExec₀ P (Ext.empty Θ) t := hpre
  cases hcorr with
  | @mk _ cfg acts more h rf mo hmo =>
    have hP := hA.contract
    have hU := h.unfolding hP hpre
    have hread := read_valid (rf := rf) (mo := mo) hP hB hE.represents hE.lawful hpre h hcons hpast hj.sources
    show TypedObs (Ext.empty Θ) t
    intro σ c r o lbls new hhas
    cases r with
    | ext x => exact x.elim
    | core d =>
      obtain ⟨k, hk⟩ : ∃ k, t.at? k = some (σ, .op c (.core d) o lbls new) := by
        cases t with
        | fin l s => exact List.getElem?_of_mem hhas
        | inf σ a => obtain ⟨n, hn⟩ := hhas; exact ⟨n, congrArg some hn.symm⟩
      obtain ⟨i, rfl, hx, -⟩ := h.produces (ρ := ρ) hk
      obtain ⟨-, -, -, w, hs⟩ := hU.done _ _ _ _ _ _ hx
      -- the observation is one of the raw machine
      have hraw : Adm .raw d (cfg i).st o := by
        rcases hpre.at_rank hk with ⟨-, σ', hst, -⟩ | ⟨h', -⟩
        · rcases step_shapes hst with ⟨_, _, _, _, ⟨e, -⟩ | ⟨e, -⟩, -⟩ | ⟨c', q, d', o', w', e, -, -, hadm, -⟩ <;> cases e
          exact hadm
        · cases h'
      have val : ∀ {m l v}, m ∈ (ρ.beat c (cfg i).st (cfg (i + 1)).st d o).all → m.takes = some (l, v) → ¬ Ordinary Θ l → (AtomicLeaf Θ.ks l ∨ m = .read l v) → Θ.Valid l v := fun {m l v} hm h₁ h₂ h₃ => by
        obtain ⟨e, -, he⟩ := event_of (ρ := ρ) hx hm
        exact hread e m l v he h₁ h₂ h₃
      obtain ⟨hpre', -, -, -⟩ := kout_ok hs.1 hs.2.2.1
      show Adm .typed d (cfg i).st o
      refine ⟨hraw.1, ?_⟩
      have hr := hraw.2
      cases d with
      | readV a p =>
        cases o with
        | content vs =>
          refine fun l hl => ⟨(hr l hl).1, fun hno v hv => ?_⟩
          have hm : Trait.read l ((assoc (region (cfg i).st.S p) vs l).getD 0) ∈ (ρ.beat c (cfg i).st (cfg (i + 1)).st (.readV a p) (.content vs)).all := Beat.mem_on.2 (Beat.mem_of (List.mem_map_of_mem (f := fun l => Trait.read l ((assoc (region (cfg i).st.S p) vs l).getD 0)) hl))
          rw [hv] at hm
          exact val hm rfl hno (.inr rfl)
        | _ => exact hraw.1.elim
      | follow a p s =>
        cases o with
        | content vs =>
          refine fun l hl => ⟨(hr l hl).1, fun hno v hv => ?_⟩
          have hm : Trait.read l ((assoc (region (cfg i).st.S p) vs l).getD 0) ∈ (ρ.beat c (cfg i).st (cfg (i + 1)).st (.follow a p s) (.content vs)).all := Beat.mem_on.2 (Beat.mem_of (List.mem_map_of_mem (f := fun l => Trait.read l ((assoc (region (cfg i).st.S p) vs l).getD 0)) hl))
          rw [hv] at hm
          exact val hm rfl hno (.inr rfl)
        | _ => exact hraw.1.elim
      | observe a p ord =>
        cases o with
        | val v =>
          have h₀ : OptP (unitOf (region (cfg i).st.S p)) (fun l => ReadSharedPre Θ.ks (cfg i).st.S c a l ord) False := hpre'
          cases hu : unitOf (region (cfg i).st.S p) with
          | none => rw [hu] at h₀; exact h₀.elim
          | some u =>
            rw [hu] at h₀
            obtain ⟨sz, al, hd⟩ := h₀.atomic
            have ha : AtomicLeaf Θ.ks u := by unfold AtomicLeaf; rw [hd]; rfl
            intro l hl
            rw [unitOf_eq hu] at hl; cases List.mem_singleton.1 hl
            exact val (m := .load u ord v) (by unfold Realization.beat; dsimp only; rw [hu]; exact .head _) rfl (fun h => h.1 ha) (.inl ha)
        | _ => exact hraw.1.elim
      | rmw a p ord f args =>
        cases o with
        | val v =>
          obtain ⟨u, sz, al, hreg, hd, -⟩ := ((show ∀ v, WriteSharedCPre Θ.ks (cfg i).st.S c a (region (cfg i).st.S p) (some ord) (.rmw v) from hpre') 0).discipline
          have ha : AtomicLeaf Θ.ks u := by unfold AtomicLeaf; rw [hd]; rfl
          intro l hl
          rw [hreg] at hl; cases List.mem_singleton.1 hl
          exact val (m := .update u ord v (Θ.modFn f args v)) (by unfold Realization.beat; dsimp only; rw [hreg]; exact .head _) rfl (fun h => h.1 ha) (.inl ha)
        | _ => exact hraw.1.elim
      | cas a p sc fl q x n =>
        cases o with
        | cas v b =>
          have h₀ : OptP (unitOf (region (cfg i).st.S p)) (fun l => ReadSharedPre Θ.ks (cfg i).st.S c a l fl) False := (hpre' : CasOrdersOK sc fl ∧ _).2
          cases hu : unitOf (region (cfg i).st.S p) with
          | none => rw [hu] at h₀; exact h₀.elim
          | some u =>
            rw [hu] at h₀
            obtain ⟨sz, al, hd⟩ := h₀.atomic
            have ha : AtomicLeaf Θ.ks u := by unfold AtomicLeaf; rw [hd]; rfl
            have hv : Θ.Valid u v := by
              cases b
              · exact val (m := .load u fl v) (by unfold Realization.beat; dsimp only; rw [hu]; exact .head _) rfl (fun h => h.1 ha) (.inl ha)
              · exact val (m := .update u sc v n) (by unfold Realization.beat; dsimp only; rw [hu]; exact .head _) rfl (fun h => h.1 ha) (.inl ha)
            have hcmp := hE.represents.compared u q x v hs.2.1.2.2.1 hv
            refine ⟨fun l hl => ?_, fun hb => hcmp.1 (hr.2.1 hb), fun hq hm => hr.2.2 hq (hcmp.2 hm)⟩
            rw [unitOf_eq hu] at hl; cases List.mem_singleton.1 hl; exact hv
        | _ => exact hraw.1.elim
      | _ => exact trivial

end Ern.ControlFlow
