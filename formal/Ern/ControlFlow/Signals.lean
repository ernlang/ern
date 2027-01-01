import Ern.ControlFlow.Lifetime

/-!
# Cooperative cancellation and interruptible waiting (B7.15–18; S2 C37, C38)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.15–18. The signal of the fragment is an O11 `store release` on an initialized `Atomic` leaf, the token of an activation; the target reads it by the shared observation C37, `acquire`, at the points of its plan.

* `signal_effect`: what the store changes: no right, no frame, no registry, no entry of the ordinary contents; with `waits_kept`, no control of another context either, so neither its reason, nor its cursor, nor its pins;
* `observed_any`: the value read is not determined by the state: each value of the domain is possible, the older ones included. An observation follows neither from the store nor from a delay;
* `Poll`: the alternation of an observation of the token and of a total attempt; `poll_path`: each turn ends with one decision at most, which leaves the loop; if the token is seen first, no attempt of this turn exists.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

section
variable {st st' : Shared} {a b p : Nat} {ord : Option MemOrder} {vs : List Nat} {o : Obs} {w : Edge × Option LVal}

/-- **What a signal changes** (B7.16–18; S2 C38; B1.1.5): the leaves of its token stay initialized, and nothing else: rights, holders, frames, places, dependences, pins and registries are the same. An `Atomic` leaf has no entry in the ordinary contents, so none is made up for it. -/
theorem signal_effect (hs : Succ a (.store b p ord vs : Demand Θ) st o w st') (hat : ∀ l ∈ region st.S p, AtomicLeaf Θ.ks l) :
    (st'.S.A = st.S.A ∧ st'.S.P = st.S.P ∧ st'.S.C = st.S.C ∧ st'.S.D = st.S.D ∧ st'.S.dead = st.S.dead ∧ st'.S.pins = st.S.pins ∧ st'.S.nF = st.S.nF) ∧ (∀ l, st'.S.I l = if l ∈ region st.S p then .init else st.S.I l) ∧ st'.V = st.V ∧ st'.L = st.L ∧ w = (.normal, none) := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  refine ⟨by rw [hS]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun l => by rw [hS]; rfl, ?_, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  rw [hs.2.2.2.1]
  funext l
  show setContents Θ st.V (region st.S p) vs l = _
  unfold setContents
  split
  · rename_i ho
    have hn : l ∉ region st.S p := fun hl => ho.1 (hat l hl)
    have : ∀ {ls vs : List Nat}, l ∉ ls → assoc ls vs l = none := by
      intro ls
      induction ls with
      | nil => intro vs _; cases vs <;> rfl
      | cons x ls ih =>
        intro vs hx
        cases vs with
        | nil => rfl
        | cons v vs =>
          have hne : l ≠ x := fun e => hx (by rw [e]; exact .head _)
          simp [assoc, hne, ih fun h => hx (.tail _ h)]
    rw [this hn]; rfl
  · rfl

/-- **The value read on a token is not a fact of the state** (B7.16–18; S2 C37; B1.8): whatever has been stored, a legal observation can return each value of the domain of the machine, an older one included. It changes nothing. The order that a publication gives belongs to the graph of the execution. -/
theorem observed_any {m : Mach} {c : Nat} {ord : MemOrder} {v : Nat} (hl : Legal c (.observe b p ord : Demand Θ) st) (hv : ∀ l ∈ region st.S p, LeafDom Θ m l v) :
    Adm m (.observe b p ord : Demand Θ) st (.val v) ∧ ∃ w, Succ c (.observe b p ord : Demand Θ) st (.val v) w st ∧ w = (.normal, some (.data [v])) := by
  refine ⟨⟨trivial, hv⟩, _, ⟨trivial, hl.2, ((kout_agrees_basic (r := (.observe b p ord : Demand Θ)) (st := st) (o := .val v) (c := c) trivial trivial trivial).1 hl.1 _).2 rfl, rfl, rfl, rfl⟩, rfl⟩

end

/-! ## Interruptible waiting (B7.15) -/

/-- **The protocol of an interruptible wait** (B7.15): the token, a flag that a total attempt reads, the names that receive the values read, what follows an observed cancellation, what follows an observed completion, which first records what it has obtained, and the point that both leave for. The flag is that of a completion published before a C7: it lets the loop end, and proves neither the C7 nor its approach. -/
structure Poll (Θ : Contracts) (X : Type) where
  token : Opd
  flag : Opd
  seen : Nat
  got : Nat
  cancelled : Plan Θ X
  reached : Plan Θ X
  after : Way

namespace Poll
variable (W : Poll Θ X)

/-- One turn: the token first, then the attempt, in the declared order. -/
def turn : Plan Θ X := .seq (.op (.observe W.token .acquire) (some W.seen) .skip .skip) (.cond (.var W.seen) (.seq W.cancelled (.exit W.after none))
  (.seq (.op (.observe W.flag .acquire) (some W.got) .skip .skip) (.cond (.var W.got) (.seq W.reached (.exit W.after none)) .skip)))

def plan : Plan Θ X := .block W.after.target none (.loop W.turn)

/-- The two requests of a turn without decision. -/
def round (z : Option Nat) : List (Item Θ X) := [.head z (.observe W.token .acquire), .head z (.observe W.flag .acquire)]

/-- How a wait ends, after some turns without decision, with the requests `js` (B7.15): it is cut; the token has been seen, and no attempt of this turn exists; or the attempt has succeeded, after an observation of the token that has decided nothing. -/
inductive Ends (z : Option Nat) : List (Item Θ X) → Leave → Prop where
  | cut {js : List (Item Θ X)} : js <+: W.round z → Ends z js .cut
  | cancelled {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} : Path z W.cancelled is R e → Ends z (.head z (.observe W.token .acquire) :: is) e
  | reached {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} : Path z W.reached is R e → Ends z (W.round z ++ is) e

end Poll

/-- A path of one turn: without decision, or an end. -/
private theorem turn_path {W : Poll Θ X} {z : Option Nat} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (h : Path z W.turn is R e) :
    (e = .normal ∧ is = W.round z) ∨ (e ≠ .normal ∧ ∃ e', W.Ends z is e' ∧ (e = .cut ∨ e = e' ∨ e = .transfer W.after)) := by
  -- what follows an end, up to the transfer
  have leaves : ∀ {p : Plan Θ X} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, Path z (.seq p (.exit W.after none)) is R e → ∃ is' R' e', is = is' ∧ Path z p is' R' e' ∧ e ≠ .normal ∧ (e = .cut ∨ e = e' ∨ e = .transfer W.after) := by
    intro p is R e h
    cases h with
    | cut => exact ⟨_, _, .cut, rfl, .cut _ _, nofun, .inl rfl⟩
    | seqLeft hn h => exact ⟨_, _, _, rfl, h, hn, .inr (.inl rfl)⟩
    | seqRight h h' => cases h' with
      | cut => exact ⟨_, _, _, List.append_nil _, h, nofun, .inl rfl⟩
      | exit => exact ⟨_, _, _, List.append_nil _, h, nofun, .inr (.inr rfl)⟩
  cases h with
  | cut => exact .inr ⟨nofun, .cut, .cut (List.nil_prefix), .inl rfl⟩
  | seqLeft hn h =>
    cases h with
    | cut => exact .inr ⟨nofun, .cut, .cut (List.nil_prefix), .inl rfl⟩
    | op => exact absurd rfl hn
    | opAlt h | opFail h => cases h with
      | cut => exact .inr ⟨nofun, .cut, .cut ⟨_, rfl⟩, .inl rfl⟩
      | skip => exact absurd rfl hn
  | seqRight h h' =>
    have h₁ : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)} {o : Opd} {x : Option Nat}, Path z (.op (.observe o .acquire) x .skip .skip) is R .normal → is = [.head z (.observe o .acquire)] := fun h => by
      cases h with
      | op => rfl
      | opAlt h | opFail h => cases h; rfl
    rw [h₁ h]
    cases h' with
    | cut => exact .inr ⟨nofun, .cut, .cut ⟨_, rfl⟩, .inl rfl⟩
    | condTrue h =>
      obtain ⟨is', R', e', rfl, hp, hn, he⟩ := leaves h
      exact .inr ⟨hn, e', .cancelled hp, he⟩
    | condFalse h => cases h with
      | cut => exact .inr ⟨nofun, .cut, .cut ⟨_, rfl⟩, .inl rfl⟩
      | seqLeft hn h => cases h with
        | cut => exact .inr ⟨nofun, .cut, .cut ⟨_, rfl⟩, .inl rfl⟩
        | op => exact absurd rfl hn
        | opAlt h | opFail h => cases h with
          | cut => exact .inr ⟨nofun, .cut, .cut ⟨[], rfl⟩, .inl rfl⟩
          | skip => exact absurd rfl hn
      | seqRight h h' =>
        rw [h₁ h]
        cases h' with
        | cut => exact .inr ⟨nofun, .cut, .cut ⟨[], rfl⟩, .inl rfl⟩
        | condTrue h =>
          obtain ⟨is', R', e', rfl, hp, hn, he⟩ := leaves h
          exact .inr ⟨hn, e', .reached hp, he⟩
        | condFalse h => cases h with
          | cut => exact .inr ⟨nofun, .cut, .cut ⟨[], rfl⟩, .inl rfl⟩
          | skip => exact .inl ⟨rfl, rfl⟩

private theorem poll_loop {W : Poll Θ X} {z : Option Nat} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (h : Path z (.loop W.turn) is R e) :
    ∃ k js e', is = (List.replicate k (W.round z)).flatten ++ js ∧ W.Ends z js e' ∧ e ≠ .normal ∧ (e = .cut ∨ e = e' ∨ e = .transfer W.after) := by
  refine loop_path (M := fun is _ e => ∃ k js e', is = (List.replicate k (W.round z)).flatten ++ js ∧ W.Ends z js e' ∧ e ≠ .normal ∧ (e = .cut ∨ e = e' ∨ e = .transfer W.after)) ⟨0, [], .cut, rfl, .cut List.nil_prefix, nofun, .inl rfl⟩ (fun hn h => ?_) (fun h h' => ?_) h
  · rcases turn_path h with ⟨e, -⟩ | ⟨-, e', h₁, h₂⟩
    · exact absurd e hn
    · exact ⟨0, _, e', rfl, h₁, hn, h₂⟩
  · obtain ⟨k, js, e', rfl, h₁, hn, h₂⟩ := h'
    rcases turn_path h with ⟨-, rfl⟩ | ⟨hn', -⟩
    · exact ⟨k + 1, js, e', by rw [List.replicate_succ, List.flatten_cons, List.append_assoc], h₁, hn, h₂⟩
    · exact absurd rfl hn'

/-- **Each turn of an interruptible wait has one decision at most, and the turn stops there** (B7.15), on each prefix of each path: some turns without decision, then one end. Only the end that has seen the attempt succeed has what follows a success, and only the one that has seen the token has what follows a cancellation. -/
theorem poll_path {W : Poll Θ X} {z : Option Nat} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (h : Path z W.plan is R e) : ∃ k js e', is = (List.replicate k (W.round z)).flatten ++ js ∧ W.Ends z js e' ∧ (e = .cut ∨ e = e' ∨ e = .normal) := by
  cases h with
  | cut => exact ⟨0, [], .cut, rfl, .cut List.nil_prefix, .inl rfl⟩
  | block h hw =>
    obtain ⟨k, js, e', h₁, h₂, -, h₃⟩ := poll_loop h
    refine ⟨k, js, e', h₁, h₂, h₃.imp id (Or.imp id fun h => absurd rfl (hw _ h))⟩
  | blockTarget h _ =>
    obtain ⟨k, js, e', h₁, h₂, -, -⟩ := poll_loop h
    exact ⟨k, js, e', h₁, h₂, .inr (.inr rfl)⟩

end Ern.ControlFlow
