import Ern.Corpus.ControlFlowTries
import Ern.Corpus.ControlFlowAssign

/-!
# Control flow corpus: the file of B5.6.3 (test module)

`let file = try create(io); { errdefer file.discard(); try file.store(8); } try file.close(); return ::Ok(1);`

An open file has a due duty: its place contains 99, and the termination contract refuses its end (`owed`, B2.3.2). The device `io` is a shared cell: each of `create`, `store` and `close` asks it for one exchange, which can fail whatever the device contains. `discard`
and `close` take the file by `end self` (B5.6.4), and discharge its duty by the operation that the protocol of the file declares, the O10 of 0: `close` does it before its exchange, so that its error leaves no file.

* `file_accepted`: the program is accepted, on both machines, against contracts with the bound of each outcome and the discharge of the receiver;
* `program_grounded`: the literals of its functions are those of their frames, with the inner block or without it.

Its executions are in `Ern/Corpus/ControlFlowFilePaths.lean`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.File

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- The leaf 3 is the shared cell of the device, and a value owes its end as long as it contains 99. -/
abbrev Θf : Contracts := capΘ [3] (fun _ _ _ => True) owed

/-! ## The functions -/

/-- `create(io)`: an open file, or the error 5. -/
def create : Func Θf Empty where
  name := 41
  sig := { params := [⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { params := [10], result := 11, ret := 90 }
  decode := some decoding
  body := .seq (exchange 10 (datum 0) ((builds (slotAt 1 1) .failure 5 1).plan (slotAt 1 1) twoWay)) ((builds (slotAt 1 1) .success 99 0).plan (slotAt 1 1) twoWay)

/-- `store(file, io, data)`: stores the data in the device, or gives the error 6; the file stays open. -/
def store : Func Θf Empty where
  name := 42
  sig := { params := [⟨.modify, leaf⟩, ⟨.observe, leaf⟩, ⟨.copy, leaf⟩], result := some pair, channel := some twoWay }
  schema := { params := [10, 12, 13], result := 11, ret := 90 }
  decode := some decoding
  body := .seq (once (.readV (.var 10)) (some 30)) (.seq (once (.readV (.var 13)) (some 31)) (.seq (exchange 12 (.var 31) ((builds (slotAt 2 2) .failure 6 1).plan (slotAt 2 2) twoWay)) ((builds (slotAt 2 2) .success 1 0).plan (slotAt 2 2) twoWay)))

/-- `discard(end self)`: discharges the duty of the file, without error. -/
def discard : Func Θf Empty where
  name := 43
  sig := { params := [⟨.move, leaf⟩], endSelf := true }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum 0))

/-- `close(end self, io)`: discharges the duty of the file, then flushes the device, or gives the error 8. -/
def close : Func Θf Empty where
  name := 44
  sig := { params := [⟨.move, leaf⟩, ⟨.observe, leaf⟩], result := some pair, channel := some twoWay, endSelf := true }
  schema := { params := [10, 12], result := 11, ret := 90 }
  decode := some decoding
  body := .seq (once (.write (.var 10) (datum 0))) (.seq (exchange 12 (datum 0) ((builds (slotAt 2 2) .failure 8 1).plan (slotAt 2 2) twoWay)) ((builds (slotAt 2 2) .success 1 0).plan (slotAt 2 2) twoWay))

def creating (d : Option Taken) : Site Θf Empty := { fn := 41, site := 2, args := [{ param := 0, opd := .var 10, held := 50, taken := 51 }], dest := d }
def storing (d : Option Taken) : Site Θf Empty :=
  { fn := 42, site := 3, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 }, { param := 1, opd := .var 10, held := 54, taken := 55 }, { param := 2, opd := datum 8, held := 56, taken := 57 }], dest := d }
def finishing (d : Option Taken) : Site Θf Empty := { fn := 44, site := 4, args := [{ param := 0, opd := .var 40, held := 58, taken := 59 }, { param := 1, opd := .var 10, held := 60, taken := 61 }], dest := d }
def discarding : Site Θf Empty := { fn := 43, site := 5, args := [{ param := 0, opd := .var 40, held := 62, taken := 63 }] }

/-- `errdefer file.discard()`, then `try file.store(8)`. -/
def guarded : Plan Θf Empty := .seq (.register { site := 1, errOnly := true, region := { id := 11 } } (discarding.plan discard.sig)) (tries (slotAt 2 2) (fallibleCall 5 80 storing store.sig) [] 2)

/-- The body of B5.6.3, with its inner block or without it. -/
def body (inner : Bool) : Plan Θf Empty := .scope { id := 1 } (.seq (tries (slotAt 2 2) (fallibleCall 4 70 creating create.sig) [(.transfer (.var 72) (.var 40), none)] 1)
  (.seq (if inner then .scope { id := 2 } guarded else guarded) (.seq (tries (slotAt 2 2) (fallibleCall 6 100 finishing close.sig) [] 3) ((builds (slotAt 2 2) .success 1 0).plan (slotAt 2 2) twoWay))))

def uses (inner : Bool) : Func Θf Empty where
  name := 40
  sig := { params := [⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { slots := 1, params := [10], result := 11, locals := [(40, leaf)], ret := 90 }
  decode := some decoding
  body := body inner

def entering : Site Θf Empty := { fn := 40, args := [{ param := 0, opd := .var 3, held := 22, taken := 23 }], dest := some ⟨.var 0, 20⟩ }

/-- The entry owns the device, calls `uses`, and reads the discriminant that it receives. -/
def program (inner : Bool) : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (some 0, 0), (some 0, 0), (none, 0)]
  entryEnv := fun n => ([(0, 0), (0, 1), (0, 2), (1, 3)][n]?).map fun t => .desig t.1 t.2
  entry := .seq (once (.write (.var 3) (datum 0))) (.seq (entering.plan (uses inner).sig) (once (.readV (.var 1)) (some 21)))
  funs := [create, store, discard, close, uses inner]

/-! ## The formation -/

theorem create_channeled : create.Channeled twoWay pair := ⟨rfl, rfl, twoWay_formed, by decide, .seq (exchange_rends data_out (builds_rends _ _ _) trivial) (builds_rends _ _ _)⟩

theorem store_channeled : store.Channeled twoWay pair := ⟨rfl, rfl, twoWay_formed, by decide, .seq (aside_rends (by decide) trivial) (.seq (aside_rends (by decide) trivial) (.seq (exchange_rends var_out (builds_rends _ _ _) trivial) (builds_rends _ _ _)))⟩

theorem close_channeled : close.Channeled twoWay pair := ⟨rfl, rfl, twoWay_formed, by decide, .seq (aside_rends (by decide) trivial) (.seq (exchange_rends data_out (builds_rends _ _ _) trivial) (builds_rends _ _ _))⟩

theorem uses_channeled (inner : Bool) : (uses inner).Channeled twoWay pair := by
  have hg : Rends (slotAt 2 2) twoWay pair (outcome True (outcome True fun _ => False)) (if inner then .scope { id := 2 } guarded else guarded) := by
    have : ∀ {A : Option Way → Prop}, A none → Rends (slotAt 2 2) twoWay pair A guarded := fun hA => .seq (.register trivial) (tries_rends (aside_rends (by decide) trivial) (by decide) hA)
    cases inner
    · exact this trivial
    · exact .scope (this trivial)
  have hb : Rends (slotAt 2 2) twoWay pair (fun _ => False) (body inner) := .scope (.seq (tries_rends (aside_rends (by decide) trivial) (by decide) trivial) (.seq (hg.mono fun | none, _ => trivial | some _, h => h)
    (.seq (tries_rends (aside_rends (by decide) trivial) (by decide) trivial) (builds_rends _ _ _))))
  exact ⟨rfl, rfl, twoWay_formed, by cases inner <;> decide, hb⟩

theorem program_formed (inner : Bool) : ∀ F ∈ (program inner).funs, F.Formed := by cases inner <;> decide +kernel

theorem program_resolves (inner : Bool) : ∀ F ∈ (program inner).funs, (program inner).resolve F.name = some F := fun F hF => by
  have hf := program_formed inner F hF
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl <;> exact resolves rfl hf

/-- **Every call comes from a formed site** (B4.4.1–3; B5.5.3): no transfer abandons a reservation here. -/
theorem program_sited (inner : Bool) : (program inner).Sited := by
  have hs : ∀ F ∈ (program inner).funs, (program inner).sigs F.name = some F.sig := fun F hF => congrArg (Option.map Func.sig) (program_resolves inner F hF)
  have h₁ := hs create (.head _)
  have h₂ := hs store (.tail _ (.head _))
  have h₃ := hs discard (.tail _ (.tail _ (.head _)))
  have h₄ := hs close (.tail _ (.tail _ (.tail _ (.head _))))
  have h₅ := hs (uses inner) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have hg : Sited (program inner).sigs guarded := .seq (.register (.site h₃ (by decide) (by decide) (silent_sited rfl))) (tries_sited (.site h₂ (by decide) (by decide) (silent_sited rfl)))
  have hb : Sited (program inner).sigs (if inner then .scope { id := 2 } guarded else guarded) := by
    cases inner
    · exact hg
    · exact .scope hg
  have hu : Sited (program inner).sigs (uses inner).body := .scope (.seq (tries_sited (.site h₁ (by decide) (by decide) (silent_sited rfl))) (.seq hb
    (.seq (tries_sited (.site h₄ (by decide) (by decide) (silent_sited rfl))) builds_sited)))
  refine ⟨.seq (.op .skip .skip) (.seq (.site h₅ (show Site.Formed (uses true).sig entering by decide) (show Site.Unbroken (uses true).sig entering by decide) (silent_sited rfl)) (.op .skip .skip)), fun g hg' => ?_⟩
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hg'
  rcases hg' with rfl | rfl | rfl | rfl | rfl
  · exact .seq (.op builds_sited .skip) builds_sited
  · exact .seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op builds_sited .skip) builds_sited))
  · exact .op .skip .skip
  · exact .seq (.op .skip .skip) (.seq (.op builds_sited .skip) builds_sited)
  · exact hu

theorem program_init (inner : Bool) : InitContract (program inner) := init_of rfl fun _ => rfl

/-- The premises on the declarations (B4.5.1): each literal designates an identity that exists. -/
theorem program_grounded (inner : Bool) : (program inner).Grounded := by
  have hle : (upTo 2 4).Le (program inner).scope := ⟨fun a ha => ha, fun p hp => hp⟩
  refine ⟨?_, ?_, fun y v hv => ?_⟩
  · intro g hg
    simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | (cases inner <;> decide)
  · exact Plan.Inside.mono hle (show (program true).entry.Inside (upTo 2 4) .none by decide)
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 (show (([(0, 0), (0, 1), (0, 2), (1, 3)] : List (Nat × Nat))[y]?).map (fun t => LVal.desig t.1 t.2) = some v from hv)
    have hm := List.mem_of_getElem? ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    refine LVal.Inside.mono hle ?_
    rcases hm with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-! ## The contracts -/

/-- A value has a due duty: it is usable, and `owed` refuses its end. -/
def dueAt (st : Shared) (r : Nat) : Bool := decide (st.S.flat.Usable r) && !decide (owed ⟨0, st⟩ (partAt st r) .exit)

theorem dueAt_iff (st : Shared) (r : Nat) : Owing Θf st r ↔ dueAt st r = true := by
  simp only [dueAt, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  refine and_congr_right fun _ => ⟨fun ⟨c, k, h⟩ hn => h ?_, fun h => ⟨0, .exit, h⟩⟩
  cases k <;> first | exact hn | exact trivial

/-- The protocol of the file: the O10 of 0 on the place that contains it discharges its duty. -/
def emptied (x : Rec Θf Empty) (q : Nat) : Bool := match x.act with
  | .op _ (.core (.write _ p v)) _ _ _ => decide (p = q ∧ v = [0] ∧ footprint x.pre.S.P q ≠ [])
  | _ => false

/-- What is declared: each terminator empties the file, and none of their outcomes leaves a dependence to the caller. -/
def stated : Stated Θf where
  due := dueAt
  endings f := if f = 43 ∨ f = 44 then some ⟨emptied, fun _ _ _ _ _ _ => false⟩ else none

theorem emptied_ends (f : Nat) : ∀ e ∈ stated.endings f, ∀ (x : Rec Θf Empty) q q', e.dis x.bare q = true → ¬ Owing Θf x.post q → ¬ x.Bears q q' := by
  intro e he x q q' hd _ hb
  have he : (if f = 43 ∨ f = 44 then some (⟨emptied, fun _ _ _ _ _ _ => false⟩ : Closing Θf) else none) = some e := he
  split at he
  · cases he
    obtain ⟨a, st, st'⟩ := x
    cases a with
    | op c d o ls n =>
      cases d with
      | ext y => exact y.elim
      | core d =>
        cases d with
        | write a p v =>
          obtain ⟨rfl, -, hf⟩ := of_decide_eq_true (show decide (p = q ∧ v = [0] ∧ footprint st.S.P q ≠ []) = true from hd)
          obtain ⟨-, -, hn⟩ := hb
          obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hf
          exact hn ⟨l, hl, hl⟩
        | _ => cases hd
    | _ => cases hd
  · cases he

/-- The declarations of the program: the routes, and the endings. -/
def declared : Declared Θf := (slotted fun _ => partsAt 70 ++ partsAt 80 ++ partsAt 100).with stated

/-- The evaluation of the program, with at most three nested calls. -/
def evaluated : Verdicts := trial (program true) declared (program true).funs 40 stated.more (fun _ => false) 3

theorem trial_uncreated : evaluated.along [false] = true := by decide +kernel
theorem trial_unstored : evaluated.along [true, false] = true := by decide +kernel
theorem trial_unclosed : evaluated.along [true, true, false] = true := by decide +kernel
theorem trial_closed : evaluated.along [true, true, true] = true := by decide +kernel

theorem file_trial : evaluated.all = true :=
  Verdicts.all_of (Verdicts.along_both (t := evaluated) [] (Verdicts.along_both (t := evaluated) [true] (Verdicts.along_both (t := evaluated) [true, true] trial_closed trial_unclosed) trial_unstored) trial_uncreated)

/-- **The file of B5.6.3 is accepted** (B1.7; B4.3; B5.6.3–4), on both machines: whatever each exchange answers, each request is legal; `discard` and `close` relinquish the file at each of their outcomes, and no duty is due at the end of the program. -/
theorem file_accepted (m : Mach) : SafeAccepted (dom (pactsOf (program true) m declared) (watchEntry (program true) declared)) (Ext.empty Θf) m (program true) :=
  accepted_of_trial file_trial (program_init true) (program_sited true) (program_resolves true) (fun _ h => h) ⟨by decide +kernel, by decide +kernel⟩
    ⟨fun F hF => by
      simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl 
      · exact fun h hh => by cases hh; exact ⟨_, create_channeled⟩
      · exact fun h hh => by cases hh; exact ⟨_, store_channeled⟩
      · exact fun h hh => (nomatch hh)
      · exact fun h hh => by cases hh; exact ⟨_, close_channeled⟩
      · exact fun h hh => by cases hh; exact ⟨_, uses_channeled true⟩, nofun⟩
    (Declared.with_uniform slotted_uniform) (fun F t st i h st' hm => Stated.extra dueAt_iff emptied_ends F t st i h st' hm) nofun

end Ern.Corpus.ControlFlow.File
