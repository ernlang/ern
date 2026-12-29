import Ern.Corpus.ControlFlowTries

/-!
# Control flow corpus: a borrowed result (test module)

`match lend(&x, io) { ::Ok(r) => { read r; end r }, ::Err(_) => {} }; end the borrow; x = 9` (B4.7.2; B5.1.3; B5.5.5): the success depends on what the caller has lent, and the error depends on nothing.

* `lend` ties its value to the authority that it receives (O5), and moves it to its result. Its bound declares, for the success only, an anchor among the ancestors of this authority; for the error it declares nothing;
* `borrowed_accepted`: the program is accepted, on both machines, against contracts with these bounds; after the O7, the dependence of the value is on the borrow 30 of the caller, which ends after the value;
* `Order`: the same client with the end of the borrow before that of the value.

Its executions are in `Ern/Corpus/ControlFlowBorrowedPaths.lean`. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Borrowed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- The leaf 3 is the shared cell of the device; no value has a duty. -/
abbrev Θb : Contracts := wΘ [3]

/-- `lend(&a, io)`: a value that contains what `a` contains and depends on this borrow, or the error 5, which depends on nothing. -/
def lend : Func Θb Empty where
  name := 41
  sig := { params := [⟨.observe, leaf⟩, ⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { params := [10, 12], result := 11, locals := [(41, leaf)], ret := 90 }
  decode := some decoding
  body := .seq (once (.readV (.var 10)) (some 30)) (.seq (exchange 12 (datum 0) ((builds (slotAt 1 1) .failure 5 1).plan (slotAt 1 1) twoWay))
    (.seq (once (.write (.var 41) (.var 30))) (.seq (once (.depend (.var 41) (.var 10))) ((moves (slotAt 1 1) .success 41 0).plan (slotAt 1 1) twoWay))))

/-- Where the client ends its borrow of `x`: after the match, or in the arm of the success, before the value that depends on it. -/
inductive Order where
  | after
  | before
deriving DecidableEq

def lending (d : Option Taken) : Site Θb Empty := { fn := 41, site := 2, args := [{ param := 0, opd := .var 30, held := 50, taken := 51 }, { param := 1, opd := .var 3, held := 52, taken := 53 }], dest := d }

/-- The arm of the success: it reads the value, then ends it; or ends the borrow first. -/
def reading : Order → Plan Θb Empty
  | .after => .seq (once (.readV (.var 72)) (some 31)) (once (.endV (.var 72)))
  | .before => .seq (once (.readV (.var 72)) (some 31)) (once (.release (.var 30)))

/-- The client, which is the entry: it writes `x`, borrows it, calls `lend`, discriminates the result, ends its borrow, and writes `x` again. -/
def client (o : Order) : Plan Θb Empty := .seq (once (.write (.var 3) (datum 0))) (.seq (once (.write (.var 2) (datum 4))) (.seq (once (.derive (.var 2) .observe) (some 30))
  (.seq (matching (slotAt 0 0) (fallibleCall 4 70 lending lend.sig) .skip (reading o)) (.seq (once (.release (.var 30))) (once (.write (.var 2) (datum 9)))))))

/-- The places of the entry: the provider of the storage, the slot that owns it, `x`, and the device. -/
def program (o : Order) : Program Θb Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (none, 0), (none, 0)]
  entryEnv := fun n => if n < 4 then some (.desig n n) else none
  entry := .seq (once (.write (.var 0) (datum 0))) (client o)
  funs := [lend]

/-! ## The formation -/

theorem lend_channeled : lend.Channeled twoWay pair := ⟨rfl, rfl, twoWay_formed, by decide, .seq (aside_rends (by decide) trivial) (.seq (exchange_rends data_out (builds_rends _ _ _) trivial)
  (.seq (aside_rends (by decide) trivial) (.seq (aside_rends (by decide) trivial) (moves_rends _ _ _))))⟩

theorem program_resolves (o : Order) : ∀ F ∈ (program o).funs, (program o).resolve F.name = some F := fun F hF => by
  have hf : lend.Formed := by decide +kernel
  rw [List.mem_singleton.1 hF]; exact resolves rfl hf

theorem program_sited (o : Order) : (program o).Sited := by
  have h₁ : (program o).sigs 41 = some lend.sig := congrArg (Option.map Func.sig) (program_resolves o lend (.head _))
  refine ⟨.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (matches_sited (.site h₁ (by decide) (by decide) (silent_sited rfl)) .skip ?_) (.seq (.op .skip .skip) (.op .skip .skip)))))), fun g hg => ?_⟩
  · cases o <;> exact .seq (.op .skip .skip) (.op .skip .skip)
  · rw [List.mem_singleton.1 hg]
    exact .seq (.op .skip .skip) (.seq (.op builds_sited .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) moves_sited)))

theorem borrowed_grounded (o : Order) : (program o).Grounded := by
  have hle : (upTo 4 4).Le (program o).scope := ⟨fun a ha => ha, fun p hp => hp⟩
  refine ⟨fun g hg => by rw [List.mem_singleton.1 hg]; decide, Plan.Inside.mono hle (show (program o).entry.Inside (upTo 4 4) .none by cases o <;> decide), fun y v hv => ?_⟩
  have hv : (if y < 4 then some (LVal.desig y y) else none) = some v := hv
  split at hv
  · rename_i hy; cases hv; exact LVal.Inside.mono hle ⟨hy, hy⟩
  · cases hv

/-! ## The contracts, and the acceptance -/

/-- The bound of `lend`: on a success, the destination can depend on an ancestor of the authority of the first operand; on an error, on nothing. -/
def lent (i : Reply) (t : Entering) (st : Shared) : Limit := fun s x => decide (i = .success) && match s, x, t.dest, t.args with
  | .place D, .anchor a, some d, (_, .desig b _) :: _ => decide (D = d.2) && (st.S.flat.ancs b).contains a
  | _, _, _, _ => false

/-- No value has a duty. -/
def stated : Stated Θb where
  due _ _ := false
  bounds f := if f = 41 then some fun i _ t st => lent i t st else none

theorem undue (st : Shared) (r : Nat) : Owing Θb st r ↔ stated.due st r = true := by
  refine ⟨fun ⟨_, c, k, h⟩ => absurd ?_ h, nofun⟩
  show endByPlace (fun _ => True) ⟨c, st⟩ (partAt st r) k
  unfold endByPlace; split <;> trivial

def declared : Declared Θb := (slotted (fun _ => []) (partsAt 70)).with stated

def evaluated : Verdicts := trial (program .after) declared (program .after).funs 40 stated.more (fun _ => false) 3

theorem trial_failed : evaluated.along [false] = true := by decide +kernel
theorem trial_passed : evaluated.along [true] = true := by decide +kernel

/-- **The program is accepted** (B1.7; B4.3; B4.7.2), on both machines: `lend` implements its contract, whose bound covers the actual dependences of its destination at each outcome, and the client reads the value, ends it, ends its borrow, then writes the source. -/
theorem borrowed_accepted (m : Mach) : SafeAccepted (dom (pactsOf (program .after) m declared) (watchEntry (program .after) declared)) (Ext.empty Θb) m (program .after) :=
  accepted_of_trial (Verdicts.all_of (Verdicts.along_both (t := evaluated) [] trial_passed trial_failed)) (init_of rfl fun _ => rfl) (program_sited .after) (program_resolves .after) (fun _ h => h) ⟨by decide +kernel, by decide +kernel⟩
    ⟨fun F hF => by rw [List.mem_singleton.1 hF]; exact fun h hh => by cases hh; exact ⟨_, lend_channeled⟩, nofun⟩
    (Declared.with_uniform slotted_uniform) (fun F t st i h st' hm => Stated.extra undue (fun _ _ he => (nomatch he)) F t st i h st' hm) nofun

end Ern.Corpus.ControlFlow.Borrowed
