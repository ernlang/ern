import Ern.Corpus.ControlFlowMixed

/-!
# Control flow corpus: the program of the mixed site (test module)

* `together`: an entry that writes 8 in a local, then calls `mixes`: it moves this local, copies the result of a nested call of `gives`, which it evaluates at the position of the second
  operand, and yields a `Modify` access to the global leaf; the result goes to another local, which it reads. It stops by `trap` if the result is below 5;
* `together_accepted`: this program is accepted, on both machines.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Items

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet Facts

/-! ## The program -/

/-- The nested call: its result goes to the temporary named 2. -/
def inner : Site Θc Empty where
  fn := 2
  dest := some ⟨.var 2, 47⟩

/-- The site: 1 names the moved local, 50 the copied content, 0 the global leaf, and 3 the destination. -/
def outer : Site Θc Empty where
  fn := 1
  args := [{ param := 0, opd := .var 1, held := 40, taken := 41 },
    { param := 1, eval := .seq (inner.plan produces) (op1 (.readV (.var 2)) (some 50)), opd := .var 50, held := 42, taken := 43 },
    { param := 2, opd := .var 0, held := 44, taken := 45 }]
  dest := some ⟨.var 3, 46⟩

def mixesAll : Plan Θc Empty :=
  .seq (op1 (.write (.var 1) (num 8))) (.seq (outer.plan blends) (.seq (op1 (.readV (.var 3)) (some 60)) (.seq (op1 (.pure (.below 5) [.var 60]) (some 61)) (.cond (.var 61) .trap .skip))))

def deskEnv : Env := fun x => if x = 0 then some (.desig 1 0) else if x = 1 then some (.desig 2 1) else if x = 2 then some (.desig 3 2) else if x = 3 then some (.desig 4 3) else none

def together : Program Θc Empty := based 1 2 deskEnv mixesAll [mixes, gives]

theorem outer_formed : outer.Formed blends := by decide

/-! ## The state of the entry -/

/-- What the entry has: its three places and the global leaf, with what it has lent on each one and what each one contains. -/
structure Desk (lX lT lD lY : List Nat) (uX uT uD uY : Option Nat) (pt : Point) : Prop where
  names : ∀ x < 4, pt.env x = deskEnv x
  since : Since Θc (b₁ 1) 0 [1] (· = 0) pt.st
  iX : Item pt.st 1 ⟨2, 1, .modify, lX, uX⟩
  iT : Item pt.st 1 ⟨3, 2, .modify, lT, uT⟩
  iD : Item pt.st 1 ⟨4, 3, .modify, lD, uD⟩
  iY : Item pt.st 1 ⟨1, 0, .modify, lY, uY⟩

/-- A derived authority of the entry, not lent, with its record. -/
structure Loan (st : Shared) (a p o : Nat) (m : Mode) (u : Option Nat) : Prop where
  item : Item st 1 ⟨a, p, m, [], u⟩
  record : st.S.A[a]? = some ⟨m, some o, [p], .frame 1, true⟩

section
variable {st st' : Shared} {d : Demand Θc} {o : Obs} {w : Edge × Option LVal} {m : Mach} {lX lT lD lY : List Nat} {uX uT uD uY : Option Nat} {pt : Point}

theorem record_keep (hs' : Calm st) (hs : Succ 0 d st o w st') (hd : Local? d) {a : Nat} {y : Authority} (hy : st.S.A[a]? = some y) (hn : d ≠ .release a) : st'.S.A[a]? = some y := by
  by_cases h₁ : ∃ a p m, d = .derive a p m
  · obtain ⟨a', p, m, rfl⟩ := h₁
    obtain ⟨-, -, -, rfl⟩ := succ_effect hs
    show (st.S.A ++ _)[a]? = _
    rw [List.getElem?_append_left (lt_of_getElem? hy)]; exact hy
  · by_cases h₂ : ∃ a, d = .release a
    · obtain ⟨a', rfl⟩ := h₂
      obtain ⟨-, -, -, rfl⟩ := succ_effect hs
      show (releaseEff (st.S.view 0) a').A[a]? = _
      unfold releaseEff
      split
      · show (st.S.A.set a' _)[a]? = _
        rw [List.getElem?_set_ne fun e => hn (by rw [e])]; exact hy
      · exact hy
    · rw [(local_effect hs'.quiet hs hd).2.2.2.2 (fun a p m e => h₁ ⟨a, p, m, e⟩) fun a e => h₂ ⟨a, e⟩]; exact hy

theorem Loan.keep {a p o' : Nat} {m : Mode} {u : Option Nat} (h : Loan st a p o' m u) (hs' : Calm st) (hk' : KInvCA st'.S) (hs : Succ 0 d st o w st') (hd : Local? d)
    (hn : ∀ p m, d ≠ .derive a p m) (hr : d ≠ .release a) (ha : ¬ ActsOn st.S d p) : Loan st' a p o' m u :=
  ⟨h.item.keep hs' hk' hs hd hn hr ha, record_keep hs' hs hd h.record hr⟩

theorem Loan.settled {a p o' : Nat} {m : Mode} {u : Option Nat} {ps : List Nat} {T : Nat → Prop} (h : Loan st a p o' m u) (hk : KInvCA st.S) (hs : Settled Θc st 0 ps T st') (ha : a ∉ ps) (hT : ¬ T p) :
    Loan st' a p o' m u := by
  have := h.item.settled hk hs ha (.inl ⟨hT, rfl⟩)
  exact ⟨by simpa using this, (hs.old a (lt_of_getElem? h.record) ha).trans h.record⟩

theorem Desk.mem (h : Desk lX lT lD lY uX uT uD uY pt) : (pt.st.S.view 0).top = 1 ∧ 1 ∈ pt.st.S.frames := ⟨h.since.top, h.since.frames.2 (.inl rfl)⟩

theorem Desk.long (h : Desk lX lT lD lY uX uT uD uY pt) : 4 < pt.st.S.A.length := by obtain ⟨y, hy, -⟩ := h.iD.lent.get; exact lt_of_getElem? hy

/-- An operation of the entry: each item is kept, or is given again. -/
theorem Desk.act (h : Desk lX lT lD lY uX uT uD uY pt) (hs : Succ 0 d pt.st o w st') (hl : Local? d) (hact : ¬ ActsOn pt.st.S d 0) (hder : ∀ a p m, d = .derive a p m → a = 1 ∨ 2 ≤ a)
    (hrel : ∀ a, d = .release a → 4 < a) {kX kT kD kY : List Nat} {vX vT vD vY : Option Nat} {env : Env} {pay : Option LVal} (hn : ∀ x < 4, env x = pt.env x)
    (hX : ((∀ p m, d ≠ .derive 2 p m) ∧ ¬ ActsOn pt.st.S d 1 ∧ kX = lX ∧ vX = uX) ∨ (KInvCA st'.S → Item st' 1 ⟨2, 1, .modify, kX, vX⟩))
    (hT : ((∀ p m, d ≠ .derive 3 p m) ∧ ¬ ActsOn pt.st.S d 2 ∧ kT = lT ∧ vT = uT) ∨ (KInvCA st'.S → Item st' 1 ⟨3, 2, .modify, kT, vT⟩))
    (hD : ((∀ p m, d ≠ .derive 4 p m) ∧ ¬ ActsOn pt.st.S d 3 ∧ kD = lD ∧ vD = uD) ∨ (KInvCA st'.S → Item st' 1 ⟨4, 3, .modify, kD, vD⟩))
    (hY : ((∀ p m, d ≠ .derive 1 p m) ∧ kY = lY ∧ vY = uY) ∨ (KInvCA st'.S → Item st' 1 ⟨1, 0, .modify, kY, vY⟩)) :
    Desk kX kT kD kY vX vT vD vY ⟨env, pay, st'⟩ := by
  have hsi := since_step (wΘ_dd _) (b₁_calm (v := 1) (by decide)).quiet h.since hs hl (fun l hl' ha => by
      have hl' : l < 1 := hl'
      obtain rfl : l = 0 := by omega
      exact absurd ha hact) (fun a p m e => (hder a p m e).imp (fun h => (by rw [h]; exact .head _)) id) fun a e => by have := hrel a e; show 2 ≤ a; omega
  have hk' := hsi.calm.kernel
  have nr : ∀ {a}, a ≤ 4 → d ≠ .release a := fun ha e => by have := hrel _ e; omega
  have pick : ∀ {a p : Nat} {l l' : List Nat} {u u' : Option Nat}, a ≤ 4 → Item pt.st 1 ⟨a, p, .modify, l, u⟩ →
      ((∀ p m, d ≠ .derive a p m) ∧ ¬ ActsOn pt.st.S d p ∧ l' = l ∧ u' = u) ∨ (KInvCA st'.S → Item st' 1 ⟨a, p, .modify, l', u'⟩) → Item st' 1 ⟨a, p, .modify, l', u'⟩ :=
    fun ha hi hc => hc.elim (fun ⟨h₁, h₂, e₁, e₂⟩ => e₁ ▸ e₂ ▸ hi.keep h.since.calm hk' hs hl h₁ (nr ha) h₂) fun h => h hk'
  exact ⟨fun x hx => (hn x hx).trans (h.names x hx), hsi, pick (by decide) h.iX hX, pick (by decide) h.iT hT, pick (by decide) h.iD hD,
    pick (by decide) h.iY (hY.imp (fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, hact, h₂, h₃⟩) id)⟩

/-- A nested call of the entry: each item is given again, without the derivatives that it has yielded. -/
theorem Desk.back (h : Desk lX lT lD lY uX uT uD uY pt) {ps : List Nat} {T : Nat → Prop} (hs : Settled Θc pt.st 0 ps T st') (hp : ∀ a ∈ ps, 4 < a) {vX vT vD vY : Option Nat}
    (hX : (¬ T 1 ∧ vX = uX) ∨ Leaf st' 1 vX) (hT : (¬ T 2 ∧ vT = uT) ∨ Leaf st' 2 vT) (hD : (¬ T 3 ∧ vD = uD) ∨ Leaf st' 3 vD) (hY : (¬ T 0 ∧ vY = uY) ∨ Leaf st' 0 vY) :
    Desk (lX.filter (· ∉ ps)) (lT.filter (· ∉ ps)) (lD.filter (· ∉ ps)) (lY.filter (· ∉ ps)) vX vT vD vY ⟨pt.env, pt.pay, st'⟩ := by
  have hk := h.since.calm.kernel
  have nm : ∀ {a}, a ≤ 4 → a ∉ ps := fun ha hm => by have := hp _ hm; omega
  refine ⟨h.names, since_call (b₁_calm (v := 1) (by decide)).quiet h.since hs (fun j hj => by have := hp j hj; show 2 ≤ j; omega) fun l hl _ => ?_,
    h.iX.settled hk hs (nm (show 2 ≤ 4 by decide)) hX, h.iT.settled hk hs (nm (show 3 ≤ 4 by decide)) hT, h.iD.settled hk hs (nm (show 4 ≤ 4 by decide)) hD,
    h.iY.settled hk hs (nm (show 1 ≤ 4 by decide)) hY⟩
  have hl : l < 1 := hl
  omega

theorem low {env : Env} {n : Nat} (hn : 4 ≤ n) (v : Option LVal) : ∀ x < 4, bind env (some n) v x = env x := fun x hx => by
  have h : x ≠ n := by omega
  cases v <;> simp [ControlFlow.bind, h]

/-- One of the four items of the entry, by its rank: the moved local, the temporary, the destination, or the global leaf. -/
structure Pick (a p : Nat) (x : Nat) : Prop where
  name : deskEnv x = some (.desig a p) ∧ x < 4
  auth : a = 1 ∨ 2 ≤ a

/-- What a derivation of the entry gives: a new loan on the leaf of the item, whose record has the item as its origin; the other loans are kept, and the entry has one more authority. -/
theorem derives {pacts : Nat → Option (Pact Θc Empty)} {A B : Point → Prop} {a p x n : Nat} {m' : Mode} (hp : Pick a p x)
    (H : ∀ pt, A pt → ∃ lX lT lD lY uX uT uD uY u, Desk lX lT lD lY uX uT uD uY pt ∧ Item pt.st 1 ⟨a, p, .modify, [], u⟩ ∧
      ∀ w o st', Succ 0 (.derive a p m' : Demand Θc) pt.st o w st' → KInvCA st'.S → Loan st' pt.st.S.A.length p a m' u → Item st' 1 ⟨a, p, .modify, [pt.st.S.A.length], u⟩ →
        (m' = .modify → Destined st'.S pt.st.S.A.length 1 p) → B ⟨bind pt.env (some n) (some (.desig pt.st.S.A.length p)), pt.pay, st'⟩) :
    Derives (tops pacts) (Ext.empty Θc) m 0 A (.run (op1 (.derive (.var x) m') (some n))) (one B) [] := by
  refine t_op fun pt hA => ?_
  obtain ⟨lX, lT, lD, lY, uX, uT, uD, uY, u, hd, hi, hB⟩ := H pt hA
  obtain ⟨htop, hf⟩ := hd.mem
  have he : pt.env x = some (.desig a p) := (hd.names x hp.name.2).trans hp.name.1
  have hreq : (Head.derive (.var x) m' : Head Θc Empty).request pt.env = some (.core (.derive a p m')) := by simp [Head.request, Opd.eval, he, LVal.desig?]
  refine ⟨_, hreq, hi.derive rfl hd.since.calm htop hf (.inr rfl), fun o w st' _ hs => ?_⟩
  have hk' := succ_kernel (wΘ_dd _) hd.since.calm.kernel hs
  obtain ⟨rfl, g₁, g₂, g₃⟩ := hi.derived hd.since.calm hk' htop hs
  refine ⟨rfl, hB _ o st' hs hk' ⟨g₂, g₃⟩ g₁ fun e => ?_⟩
  subst e
  have := (destined_fresh hd.since.calm.kernel hk' hs hi.cell.lt).1
  rw [htop] at this; exact this

/-- What an O3 of the entry gives: the loan is back. -/
theorem gives_back {pacts : Nat → Option (Pact Θc Empty)} {A B : Point → Prop} {n : Nat} (H : ∀ pt, A pt → ∃ lX lT lD lY uX uT uD uY h p a m' u, Desk lX lT lD lY uX uT uD uY pt ∧ pt.env n = some (.desig h p) ∧ Loan pt.st h p a m' u ∧
      ∀ o w st', Succ 0 (.release h : Demand Θc) pt.st o w st' → B ⟨pt.env, pt.pay, st'⟩) : Derives (tops pacts) (Ext.empty Θc) m 0 A (.run (op1 (.release (.var n)))) (one B) [] := by
  refine t_op fun pt hA => ?_
  obtain ⟨lX, lT, lD, lY, uX, uT, uD, uY, h, p, a, m', u, hd, hn, hl, hB⟩ := H pt hA
  obtain ⟨htop, hf⟩ := hd.mem
  have hreq : (Head.release (.var n) : Head Θc Empty).request pt.env = some (.core (.release h)) := by simp [Head.request, Opd.eval, hn, LVal.desig?]
  refine ⟨_, hreq, hl.item.release rfl hd.since.calm htop (by show OptP (pt.st.S.A[h]?) _ False; rw [hl.record]; nofun), fun o w st' _ hs => ?_⟩
  have hw := (succ_effect hs).2.2.1
  exact ⟨by rw [hw]; rfl, hB o w st' hs⟩

/-! ## The points of the entry -/

def D₀ (pt : Point) : Prop := Desk [] [] [] [] none none none (some 1) pt
def D₁ (pt : Point) : Prop := Desk [] [] [] [] (some 8) none none (some 1) pt
def D₂ (pt : Point) : Prop := ∃ h, pt.env 40 = some (.desig h 1) ∧ 4 < h ∧ Desk [h] [] [] [] (some 8) none none (some 1) pt ∧ Loan pt.st h 1 2 .observe (some 8)
def D₃ (pt : Point) : Prop := ∃ h r, pt.env 40 = some (.desig h 1) ∧ pt.env 47 = some (.desig r 2) ∧ 4 < h ∧ h < r ∧ Desk [h] [r] [] [] (some 8) none none (some 1) pt ∧
  Loan pt.st h 1 2 .observe (some 8) ∧ Loan pt.st r 2 3 .modify none ∧ Destined pt.st.S r 1 2
def D₄ (pt : Point) : Prop := ∃ h, pt.env 40 = some (.desig h 1) ∧ 4 < h ∧ Desk [h] [] [] [] (some 8) (some 5) none (some 1) pt ∧ Loan pt.st h 1 2 .observe (some 8)
def D₅ (pt : Point) : Prop := pt.env 50 = some (.data [5]) ∧ D₄ pt
def D₆ (pt : Point) : Prop := pt.env 50 = some (.data [5]) ∧ ∃ h h', pt.env 40 = some (.desig h 1) ∧ pt.env 44 = some (.desig h' 0) ∧ 4 < h ∧ h < h' ∧
  Desk [h] [] [] [h'] (some 8) (some 5) none (some 1) pt ∧ Loan pt.st h 1 2 .observe (some 8) ∧ Loan pt.st h' 0 1 .observe (some 1)
def D₇ (pt : Point) : Prop := pt.env 50 = some (.data [5]) ∧ ∃ h', pt.env 44 = some (.desig h' 0) ∧ 4 < h' ∧ Desk [] [] [] [h'] (some 8) (some 5) none (some 1) pt ∧ Loan pt.st h' 0 1 .observe (some 1)
def D₈ (pt : Point) : Prop := pt.env 50 = some (.data [5]) ∧ Desk [] [] [] [] (some 8) (some 5) none (some 1) pt
def D₉ (pt : Point) : Prop := pt.env 50 = some (.data [5]) ∧ ∃ t, pt.env 41 = some (.desig t 1) ∧ 4 < t ∧ Desk [t] [] [] [] (some 8) (some 5) none (some 1) pt ∧ Loan pt.st t 1 2 .modify (some 8)
def D₁₀ (pt : Point) : Prop := pt.env 50 = some (.data [5]) ∧ ∃ t t', pt.env 41 = some (.desig t 1) ∧ pt.env 45 = some (.desig t' 0) ∧ 4 < t ∧ t < t' ∧
  Desk [t] [] [] [t'] (some 8) (some 5) none (some 1) pt ∧ Loan pt.st t 1 2 .modify (some 8) ∧ Loan pt.st t' 0 1 .modify (some 1)
def D₁₁ (pt : Point) : Prop := pt.env 50 = some (.data [5]) ∧ ∃ t t' r, pt.env 41 = some (.desig t 1) ∧ pt.env 45 = some (.desig t' 0) ∧ pt.env 46 = some (.desig r 3) ∧ 4 < t ∧ t < t' ∧ t' < r ∧
  Desk [t] [] [r] [t'] (some 8) (some 5) none (some 1) pt ∧ Loan pt.st t 1 2 .modify (some 8) ∧ Loan pt.st t' 0 1 .modify (some 1) ∧ Loan pt.st r 3 4 .modify none ∧ Destined pt.st.S r 1 3
def D₁₂ (pt : Point) : Prop := Desk [] [] [] [] none (some 5) (some 5) (some 8) pt
def D₁₃ (pt : Point) : Prop := pt.env 60 = some (.data [5]) ∧ Since Θc (b₁ 1) 0 [1] (· = 0) pt.st
def D₁₄ (pt : Point) : Prop := pt.env 61 = some (.data [0]) ∧ Since Θc (b₁ 1) 0 [1] (· = 0) pt.st
def D₁₅ (pt : Point) : Prop := Since Θc (b₁ 1) 0 [1] (· = 0) pt.st

/-- The four places are the operands of the derivations. -/
theorem pickX : Pick 2 1 1 := ⟨⟨rfl, by decide⟩, .inr (by decide)⟩
theorem pickT : Pick 3 2 2 := ⟨⟨rfl, by decide⟩, .inr (by decide)⟩
theorem pickD : Pick 4 3 3 := ⟨⟨rfl, by decide⟩, .inr (by decide)⟩
theorem pickY : Pick 1 0 0 := ⟨⟨rfl, by decide⟩, .inl rfl⟩

/-- A derivation from the item `a` acts on no leaf, and leaves the other items alone. -/
theorem not_derive {a b p : Nat} {m' : Mode} (h : a ≠ b) : ∀ (q : Nat) (m : Mode), (.derive a p m' : Demand Θc) ≠ .derive b q m := fun _ _ e => h (by cases e; rfl)

theorem o1 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₀ (.run (op1 (.write (.var 1) (num 8)))) (one D₁) [] := by
  refine t_op fun pt hd => ?_
  obtain ⟨htop, hf⟩ := hd.mem
  have he : pt.env 1 = some (.desig 2 1) := (hd.names 1 (by decide)).trans rfl
  have hreq : (Head.write (.var 1) (num 8) : Head Θc Empty).request pt.env = some (.core (.write 2 1 [8])) := by simp [Head.request, Opd.eval, he, LVal.desig?, LVal.data?]
  refine ⟨_, hreq, hd.iX.write rfl rfl hd.since.calm htop hf (by decide), fun o w st' _ hs => ?_⟩
  obtain ⟨rfl, hi⟩ := hd.iX.written hd.since.calm hs
  have ac : ∀ l, ActsOn pt.st.S (.write 2 1 [8] : Demand Θc) l → l = 1 := fun l ha => hd.iX.cell.mem.1 ha
  exact ⟨rfl, hd.act hs trivial (fun ha => by have := ac _ ha; omega) nofun nofun (fun _ _ => rfl) (.inr fun _ => hi) (.inl ⟨nofun, fun ha => (by have := ac _ ha; omega), rfl, rfl⟩)
    (.inl ⟨nofun, fun ha => (by have := ac _ ha; omega), rfl, rfl⟩) (.inl ⟨nofun, rfl, rfl⟩)⟩

theorem o2 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₁ (.run (op1 (.derive (.var 1) .observe) (some 40))) (one D₂) [] :=
  derives pickX fun pt hd => ⟨_, _, _, _, _, _, _, _, _, hd, hd.iX, fun w o st' hs hk hl hi _ => ⟨_, rfl, hd.long,
    hd.act hs trivial id (fun _ _ _ e => by cases e; exact .inr (by decide)) nofun (low (by decide) _) (.inr fun _ => hi) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩)
      (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inl ⟨not_derive (by decide), rfl, rfl⟩), hl⟩⟩

theorem o3 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₂ (.run (op1 (.derive (.var 2) .modify) (some 47))) (one D₃) [] :=
  derives pickT fun pt ⟨h, h40, hh, hd, hl⟩ => ⟨_, _, _, _, _, _, _, _, _, hd, hd.iT, fun w o st' hs hk hl' hi hD => ⟨h, _, h40, rfl, hh, lt_of_getElem? hl.record,
    hd.act hs trivial id (fun _ _ _ e => by cases e; exact .inr (by decide)) nofun (low (by decide) _) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inr fun _ => hi)
      (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inl ⟨not_derive (by decide), rfl, rfl⟩), hl.keep hd.since.calm hk hs trivial (not_derive (by omega)) nofun id, hl', hD rfl⟩⟩

/-- A binding of the callee holds on a loan of its mode. -/
theorem Loan.holds {a p o' : Nat} {m : Mode} {u : Option Nat} (h : Loan st a p o' m u) (ht : (st.S.view 0).top = 1) : ReborrowBinding.Holds st.S 0 ⟨a, p, m, some leaf1⟩ := by
  refine ⟨⟨[p], ⟨_, h.record, rfl, nofun, congrArg _ ht.symm, rfl, rfl⟩, fun l => by rw [h.item.cell.mem]; simp⟩, h.item.cell.lt, fun s hs => ?_⟩
  cases hs; exact shaped_leaf h.item.cell.leaf h.item.cell.lt

theorem Loan.origin {a p o' : Nat} {u : Option Nat} {m : Mode} (h : Loan st a p o' m u) {ps : List Nat} (ho : o' ∉ ps) :
    ∃ y o, st.S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame 1 ∧ y.origin = some o ∧ (y.mode = .modify → o ∉ ps) := ⟨_, o', h.record, rfl, rfl, rfl, fun _ => ho⟩

theorem Loan.idle {a p o' : Nat} {u : Option Nat} {m : Mode} (h : Loan st a p o' m u) : ∀ (j : Nat) (z : Authority), st.S.A[j]? = some z → z.active = true → z.origin ≠ some a :=
  (h.item.grip rfl).idle

/-- The nested call of `gives`, at the position of the second operand. -/
theorem o4 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₃ (.run (.call (inner.call produces))) (one D₄) [] := by
  refine t_call (K := fiving) rfl fun pt ⟨h, r, h40, h47, hh, hr, hd, hl, hl', hD⟩ => ?_
  obtain ⟨htop, hf⟩ := hd.mem
  have hs := hd.since.calm
  have hstk : pt.st.S.stk 0 ≠ [] := by rw [hd.since.stack]; nofun
  refine ⟨⟨[], [], some (r, 2)⟩, (), by show Call.bound pt.env (inner.call produces) = _; simp [Call.bound, Site.call, inner, capture, desigsOf, Opd.eval, h47, LVal.desig?],
    ⟨⟨.refl _, nofun, rfl, rfl⟩, fun k hk => ?_, fun d hd => by cases hd; rw [htop]; exact hD, ?_, fun s hp => encap_of_no_entry hs.lib hp⟩,
    ⟨r, 2, rfl, hs, fun p hp => by rw [List.mem_singleton.1 hp]; exact hl'.idle, hl'.item.cell, hl'.item.leaf⟩, fun _ h => h, fun i h' st' _ hp _ _ => ?_⟩
  · rw [List.mem_singleton.1 (show k ∈ [(⟨r, 2, .modify, some leaf1⟩ : ReborrowBinding)] from hk)]; exact hl'.holds htop
  · refine enter_check (ps := [r]) hs hstk htop fun a ha => ?_
    rw [List.mem_singleton.1 ha]; exact hl'.origin (by simp; omega)
  · obtain ⟨-, g₂, g₃⟩ := hp
    have hT : ∀ l, Touched ⟨[], [], some (r, 2)⟩ l ↔ l = 2 := fun l => touched₅
    have g₂ : Settled Θc pt.st 0 [r] (Touched ⟨[], [], some (r, 2)⟩) st' := g₂
    have := hd.back (vT := some 5) (vX := some 8) (vD := none) (vY := some 1) g₂ (fun a ha => by rw [List.mem_singleton.1 ha]; omega) (.inl ⟨fun ht => (by have := (hT 1).1 ht; omega), rfl⟩) (.inr (g₃ (r, 2) rfl))
      (.inl ⟨fun ht => (by have := (hT 3).1 ht; omega), rfl⟩) (.inl ⟨fun ht => (by have := (hT 0).1 ht; omega), rfl⟩)
    refine ⟨h, h40, hh, ?_, hl.settled hs.kernel g₂ (by simp; omega) fun ht => (by have := (hT 1).1 ht; omega)⟩
    simpa [show h ≠ r by omega] using this

/-- The copy of the result, at its position: a content, and no reservation. -/
theorem o5 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₄ (.run (op1 (.readV (.var 2)) (some 50))) (one D₅) [] := by
  refine t_op fun pt ⟨h, h40, hh, hd, hl⟩ => ?_
  obtain ⟨htop, hf⟩ := hd.mem
  have he : pt.env 2 = some (.desig 3 2) := (hd.names 2 (by decide)).trans rfl
  have hreq : (Head.readV (.var 2) : Head Θc Empty).request pt.env = some (.core (.readV 3 2)) := by simp [Head.request, Opd.eval, he, LVal.desig?]
  refine ⟨_, hreq, hd.iT.read rfl hd.since.calm htop hf rfl (by decide), fun o w st' ho hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := hd.iT.seen rfl ho hs
  exact ⟨rfl, rfl, h, h40, hh, ⟨fun x hx => (low (n := 50) (by decide) (some (.data [5])) x hx).trans (hd.names x hx), hd.since, hd.iX, hd.iT, hd.iD, hd.iY⟩, hl⟩

theorem o6 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₅ (.run (op1 (.derive (.var 0) .observe) (some 44))) (one D₆) [] :=
  derives pickY fun pt ⟨h50, h, h40, hh, hd, hl⟩ => ⟨_, _, _, _, _, _, _, _, _, hd, hd.iY, fun w o st' hs hk hl' hi _ => ⟨h50, h, _, h40, rfl, hh, lt_of_getElem? hl.record,
    hd.act hs trivial id (fun _ _ _ e => by cases e; exact .inl rfl) nofun (low (by decide) _) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩)
      (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inr fun _ => hi), hl.keep hd.since.calm hk hs trivial (not_derive (by omega)) nofun id, hl'⟩⟩

theorem o7 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₆ (.run (op1 (.release (.var 40)))) (one D₇) [] :=
  gives_back fun pt ⟨h50, h, h', h40, h44, hh, hh', hd, hl, hl'⟩ => ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, h40, hl, fun o w st' hs => by
    have hk := succ_kernel (wΘ_dd _) hd.since.calm.kernel hs
    refine ⟨h50, h', h44, by omega, hd.act hs trivial id nofun (fun a e => by cases e; exact hh) (fun _ _ => rfl) (.inr fun hk => ?_) (.inl ⟨nofun, id, rfl, rfl⟩) (.inl ⟨nofun, id, rfl, rfl⟩)
      (.inl ⟨nofun, rfl, rfl⟩), hl'.keep hd.since.calm hk hs trivial nofun (fun e => by cases e; omega) id⟩
    have := (hd.iX.back hd.since.calm hk (by show h ≠ 2; omega) hs).2
    simpa using this⟩

theorem o8 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₇ (.run (op1 (.release (.var 44)))) (one D₈) [] :=
  gives_back fun pt ⟨h50, h', h44, hh, hd, hl⟩ => ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, h44, hl, fun o w st' hs =>
    ⟨h50, hd.act hs trivial id nofun (fun a e => by cases e; exact hh) (fun _ _ => rfl) (.inl ⟨nofun, id, rfl, rfl⟩) (.inl ⟨nofun, id, rfl, rfl⟩) (.inl ⟨nofun, id, rfl, rfl⟩)
      (.inr fun hk => by
        have := (hd.iY.back hd.since.calm hk (by show h' ≠ 1; omega) hs).2
        simpa using this)⟩⟩

theorem o9 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₈ (.run (op1 (.derive (.var 1) .modify) (some 41))) (one D₉) [] :=
  derives pickX fun pt ⟨h50, hd⟩ => ⟨_, _, _, _, _, _, _, _, _, hd, hd.iX, fun w o st' hs hk hl hi _ => ⟨h50, _, rfl, hd.long,
    hd.act hs trivial id (fun _ _ _ e => by cases e; exact .inr (by decide)) nofun (low (by decide) _) (.inr fun _ => hi) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩)
      (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inl ⟨not_derive (by decide), rfl, rfl⟩), hl⟩⟩

theorem o10 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₉ (.run (op1 (.derive (.var 0) .modify) (some 45))) (one D₁₀) [] :=
  derives pickY fun pt ⟨h50, t, h41, ht, hd, hl⟩ => ⟨_, _, _, _, _, _, _, _, _, hd, hd.iY, fun w o st' hs hk hl' hi _ => ⟨h50, t, _, h41, rfl, ht, lt_of_getElem? hl.record,
    hd.act hs trivial id (fun _ _ _ e => by cases e; exact .inl rfl) nofun (low (by decide) _) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩)
      (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inr fun _ => hi), hl.keep hd.since.calm hk hs trivial (not_derive (by omega)) nofun id, hl'⟩⟩

theorem o11 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₁₀ (.run (op1 (.derive (.var 3) .modify) (some 46))) (one D₁₁) [] :=
  derives pickD fun pt ⟨h50, t, t', h41, h45, ht, ht', hd, hl, hl'⟩ => ⟨_, _, _, _, _, _, _, _, _, hd, hd.iD, fun w o st' hs hk hl'' hi hD =>
    ⟨h50, t, t', _, h41, h45, rfl, ht, ht', lt_of_getElem? hl'.record,
      hd.act hs trivial id (fun _ _ _ e => by cases e; exact .inr (by decide)) nofun (low (by decide) _) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩) (.inl ⟨not_derive (by decide), id, rfl, rfl⟩)
        (.inr fun _ => hi) (.inl ⟨not_derive (by decide), rfl, rfl⟩), hl.keep hd.since.calm hk hs trivial (not_derive (by omega)) nofun id,
      hl'.keep hd.since.calm hk hs trivial (not_derive (by omega)) nofun id, hl'', hD rfl⟩⟩

/-- The call of `mixes`, with an operand of each mode. -/
theorem o12 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₁₁ (.run (.call (outer.call blends))) (one D₁₂) [] := by
  refine t_call (K := mixing) rfl fun pt ⟨h50, t, t', r, h41, h45, h46, ht, ht', hr, hd, hl, hl', hl'', hD⟩ => ?_
  obtain ⟨htop, hf⟩ := hd.mem
  have hs := hd.since.calm
  have hstk : pt.st.S.stk 0 ≠ [] := by rw [hd.since.stack]; nofun
  refine ⟨⟨[(0, .desig t 1), (1, .data [5]), (2, .desig t' 0)], [], some (r, 3)⟩, (8, 5),
    by show Call.bound pt.env (outer.call blends) = _; simp [Call.bound, Site.call, outer, Site.yielded, Site.modeOf, blends, capture, desigsOf, Opd.eval, h41, h45, h46, h50, LVal.desig?],
    ⟨⟨.refl _, fun v hv => ?_, rfl, rfl⟩, fun k hk => ?_, fun d hd => by cases hd; rw [htop]; exact hD, ?_, fun s hp => encap_of_no_entry hs.lib hp⟩,
    ⟨t, 1, t', 0, r, 3, some 1, rfl, hs, fun p hp => ?_, ⟨hl.item.cell, hl'.item.cell, hl''.item.cell⟩, by decide, ⟨hl.item.leaf, hl'.item.leaf, hl''.item.leaf⟩, by decide⟩, fun _ h => h, fun i h' st' _ hp _ _ => ?_⟩
  · simp at hv; rcases hv with rfl | rfl | rfl <;> exact rfl
  · have hk : k ∈ [(⟨t, 1, .modify, some leaf1⟩ : ReborrowBinding), ⟨t', 0, .modify, some leaf1⟩, ⟨r, 3, .modify, some leaf1⟩] := hk
    simp at hk
    rcases hk with rfl | rfl | rfl
    · exact hl.holds htop
    · exact hl'.holds htop
    · exact hl''.holds htop
  · refine enter_check (ps := [t, t', r]) hs hstk htop fun a ha => ?_
    simp at ha
    rcases ha with rfl | rfl | rfl
    · exact hl.origin (by simp; omega)
    · exact hl'.origin (by simp; omega)
    · exact hl''.origin (by simp; omega)
  · simp at hp
    rcases hp with rfl | rfl | rfl
    · exact hl.idle
    · exact hl'.idle
    · exact hl''.idle
  · obtain ⟨-, g₂, g₃, g₄, g₅⟩ := hp
    have hT : ¬ Touched ⟨[(0, .desig t 1), (1, .data [5]), (2, .desig t' 0)], [], some (r, 3)⟩ 2 := fun h => by have := touchedₘ.1 h; omega
    have g₂ : Settled Θc pt.st 0 [t, t', r] (Touched ⟨[(0, .desig t 1), (1, .data [5]), (2, .desig t' 0)], [], some (r, 3)⟩) st' := g₂
    have := hd.back (vX := none) (vT := some 5) (vD := some 5) (vY := some 8) g₂ (fun a ha => by simp at ha; omega) (.inr (g₃ t 1 (.head _))) (.inl ⟨hT, rfl⟩) (.inr (g₅ (r, 3) rfl))
      (.inr (g₄ t' 0 (.tail _ (.tail _ (.head _)))))
    unfold D₁₂
    simpa using this

/-- The entry reads the result: the copied content, which is that of the nested call. -/
theorem o13 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₁₂ (.run (op1 (.readV (.var 3)) (some 60))) (one D₁₃) [] := by
  refine t_op fun pt hd => ?_
  obtain ⟨htop, hf⟩ := hd.mem
  have he : pt.env 3 = some (.desig 4 3) := (hd.names 3 (by decide)).trans rfl
  have hreq : (Head.readV (.var 3) : Head Θc Empty).request pt.env = some (.core (.readV 4 3)) := by simp [Head.request, Opd.eval, he, LVal.desig?]
  refine ⟨_, hreq, hd.iD.read rfl hd.since.calm htop hf rfl (by decide), fun o w st' ho hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := hd.iD.seen rfl ho hs
  exact ⟨rfl, rfl, hd.since⟩

theorem o14 : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₁₃ (.run (op1 (.pure (.below 5) [.var 60]) (some 61))) (one D₁₄) [] := by
  refine t_op fun pt ⟨h60, hsi⟩ => ?_
  have hreq : (Head.pure (.below 5) [.var 60] : Head Θc Empty).request pt.env = some (.core (.pure (.below 5) [.data [5]])) := by simp [Head.request, evalAll, Opd.eval, h60]
  refine ⟨_, hreq, legal_of_check hsi.calm.lib ⟨by decide, by decide, projects_data⟩, fun o w st' _ hs => ?_⟩
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  exact ⟨rfl, rfl, hsi⟩

/-- The derivation of the entry, in the order of the elaboration of the site. -/
theorem mixesAll_derived : Derives (tops pacts₃) (Ext.empty Θc) m 0 D₀ (.run mixesAll) (one D₁₅) [] :=
  d_seq o1 (d_seq (d_seq d_skip (d_seq o2 (d_seq (d_seq (d_seq d_skip (d_seq o3 o4)) o5) (d_seq d_skip (d_seq o6 (d_seq d_skip (d_seq o7 (d_seq o8 (d_seq o9 (d_seq o10 (d_seq o11 o12))))))))))) (d_seq o13 (d_seq o14
    (d_cond (A₁ := fun _ => False) (A₂ := D₁₅) (fun pt hp => ⟨false, by simp [testOf, Opd.eval, hp.1, LVal.one?], hp.2⟩)
      (.conseq (fun _ _ h => h) (.trap (Out := one D₁₅) (kept _) fun _ _ h => h.2.elim) (.refl _) fun _ h => h) d_skip))))

end

/-! ## The acceptance -/

/-- The nested site is formed for its function, and so is the mixed one. -/
theorem outer_sited {S : Nat → Option Sig} (h₁ : S 1 = some blends) (h₂ : S 2 = some produces) : Sited S mixesAll := by
  refine .seq (.op .skip .skip) (.seq (.site (s := outer) (g := blends) h₁ outer_formed (by decide) fun w hw => ?_) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.cond .trap .skip))))
  have hw : w ∈ outer.args := hw
  unfold outer at hw
  rcases List.mem_cons.1 hw with rfl | hw
  · exact .skip
  · rcases List.mem_cons.1 hw with rfl | hw
    · exact .seq (.site (s := inner) (g := produces) h₂ (by decide) (by decide) nofun) (.op .skip .skip)
    · rw [List.mem_singleton.1 hw]; exact .skip

/-- **A site that combines a `move`, a `copy`, a `Modify` and a nested call in an operand is accepted** (B4.3, B4.4; B4-O04, O13), on both machines: each function is judged against its contract, and the
entry against the two contracts. -/
theorem together_accepted (m : Mach) : SafeAccepted (tops pacts₃) (Ext.empty Θc) m together := by
  obtain ⟨r₁, r₂⟩ := based_resolve (v := 1) (n := 2) (env := deskEnv) (p := mixesAll) (F := mixes) (G := gives) rfl rfl (by decide) (by decide)
  have s₁ : together.sigs 1 = some blends := by show Option.map _ (together.resolve 1) = _; rw [show together.resolve 1 = _ from r₁]; rfl
  have s₂ : together.sigs 2 = some produces := by show Option.map _ (together.resolve 2) = _; rw [show together.resolve 2 = _ from r₂]; rfl
  obtain ⟨g₁, g₂, g₃, g₄⟩ := based_items (v := 1) (n := 2) (T := (· = 0)) (by decide) (by decide) rfl rfl (by decide)
  refine based_accepted (A := D₀) (C := D₁₅) (by decide) ⟨outer_sited s₁ s₂, fun F hF => ?_⟩ (fun f K hK => ?_) g₁
    ⟨fun _ _ => rfl, g₂, (g₃ 0 (by decide)).1, (g₃ 1 (by decide)).1, (g₃ 2 (by decide)).1, g₄⟩ mixesAll_derived fun pt hp => ⟨_, hp⟩
  · rcases List.mem_cons.1 hF with rfl | hF
    · exact .seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.op .skip .skip)))
    · rw [List.mem_singleton.1 hF]; exact .op .skip .skip
  · unfold pacts₃ at hK
    split at hK
    · cases hK; subst f; exact ⟨mixes, r₁, mixes_verified m⟩
    · split at hK
      · cases hK; subst f; exact ⟨gives, r₂, gives_verified m⟩
      · cases hK

end Ern.Corpus.ControlFlow.Items
