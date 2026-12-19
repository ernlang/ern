import Ern.ControlFlow.B7.WitControls

/-!
# B7 — The data of a site against the state: structure, entry summary, promised ends (B7.2.2, B7.2.3, B7.3)

R2 reads a structure declared with the site (`Env`), not the state. `EnvAt` checks, on the state
reached just before the plan, that every declared place is an existing place whose leaves are its
footprint (S1 §40) and whose sub-places are its owned closure (S1 §40; B7.33), that every declared
authority is an active authority of the state with the declared footprint and holder (S1 §42), and
that every active authority held by a place is declared. Only references to identities that exist
before the site (`Ref.pre`) are accepted: a created identity enters the structure only through a
reference that the plan resolves.

The entry summary (`needs`) and the promised ends (`ends`) of a site are read through the table of
its executed plan: `r1a1Site` evaluates R1-A.1 (B7.2.2) on the state just after the launch item,
`r1a2Site` the clause at cession of R1-A.2 (B7.2.3): no usable place keeps a parameter with a
promised end as anchor, except its holding place (S1 §62.3, §62.4).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7.WitEnv

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.B7
open Ern.ControlFlow.B7.Wit Ern.ControlFlow.B7.WitRights Ern.ControlFlow.B7.WitFrames
  Ern.ControlFlow.B7.WitLaunch
open Ern.ControlFlow.B4 (KMode)

/-- Two lists of references with the same elements. -/
def sameSet (a b : List Ref) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

/-- The declared holder of an authority of the state: its place, or `none` for a frame (S1 §42). -/
def holderRef : Holder → Option Ref
  | .place q => some (P q)
  | .frame _ => none

/-- A declared place matches the state (S1 §40; B7.33): an existing place, its leaves its
footprint, its sub-places its owned closure. -/
def placeAt (s : S3) (p : SPlace) : Bool :=
  match p.id with
  | .pre .place n => decide (n < s.P.length) && sameSet p.leaves ((footprint s.P n).map P) &&
      sameSet p.sub (((List.range s.P.length).filter (owned s.P n)).map P)
  | _ => false

/-- A declared authority matches the state (S1 §42): an active authority with the declared
footprint and holder. -/
def authAt (s : S3) (a : SAuth) : Bool :=
  match a.id with
  | .pre .auth n => match s.A[n]? with
    | some y => y.active && sameSet a.fp (y.footprint.map P) && a.holder == holderRef y.holder
    | none => false
  | _ => false

/-- **The declared structure matches the state at the site** (B7.3 « R2 »; S1 §40, §42): every
declared place and authority matches, and every active authority held by a place is declared. -/
def EnvAt (s : S3) (e : Env) : Bool :=
  e.places.all (placeAt s) && e.auths.all (authAt s) &&
    (List.range s.A.length).all fun n => match s.A[n]? with
      | some y => match y.holder with
        | .place _ => !y.active || e.auths.any (·.id == Au n)
        | .frame _ => true
      | none => true

/-- **The declared structures of the witness sites** (B7.3 « R2 »): each matches the state reached
by its prefix; the structure of the mailbox matches the state of its second site and not that of
its first, where the authority 7 is not yet created; a structure that omits the stored authority,
or places it in a frame, does not match. -/
theorem witness_structures_match_their_states :
    EnvAt (finS ownerP).flat envXH = true ∧ EnvAt (finS storedP).flat envS = true ∧
    EnvAt (finS rbP).flat envR = true ∧ EnvAt (finS kdP).flat envK = true ∧
    EnvAt (finS lpP).flat envL = true ∧ EnvAt (finS wP).flat envW = true ∧
    EnvAt (finS lentP).flat envLt = true ∧ EnvAt (finS handleP).flat envH = true ∧
    EnvAt (finS slotP).flat envSl = true ∧ EnvAt (finS owned1).flat envO = true ∧
    EnvAt (finS (ownerP ++ [R 0 (.derive 3 [3] .modify)])).flat envC = true ∧
    EnvAt (finS (mailP ++ [pl (elabSite mailSite1)])).flat envM = true ∧
    EnvAt (finS mailP).flat envM = false ∧
    EnvAt (finS storedP).flat { envS with auths := envS.auths.take 4 } = false ∧
    EnvAt (finS storedP).flat
      { envS with auths := envS.auths.take 4 ++ [⟨Au 5, [P 4], none⟩] } = false := by
  and_intros <;> decide +kernel

/-! ## Entry summary and promised ends read from the site -/

/-- The run of a script from `f0` under the encapsulation check. -/
def res (sc : List Seg) : Res7 := runS kFrames mutexLayout true f0 sc

/-- The table of the last executed plan of a script (B7.3: one entry per item). -/
def lastTbl (sc : List Seg) : Option Tbl := (res sc).tbls.getLast?

/-- The state just after the only launch item of the plan `p` run as the last segment of `sc`
(B7.4). -/
def launchState (sc : List Seg) (p : Plan) : Option SC :=
  match launchIdx p with
  | [i] => ((res sc).recs.find? fun x => x.seg == sc.length - 1 && x.item == some i).map (·.post)
  | _ => none

/-- The entry summary of a site resolved through the table of its plan (B7.2.2, B7.3). -/
def needsRes (t : Tbl) (s : Site) : Option (List (Nat × Mode)) :=
  s.needs.mapM fun x => (x.1.res t).map fun l => (l, B5.toMode x.2)

/-- The parameters of a site with a promised end, resolved through the table (B7.2.3, B7.3): the
yielded parameter of each occurrence listed in `ends`. -/
def endsRes (t : Tbl) (s : Site) : Option (List Nat) :=
  s.ends.mapM fun i => (s.ops[i]?).bind fun o => (s.param i o).bind (·.res t)

/-- No blocking dependency anchors the authority `a` (B7.2.3; S1 §62.3, §62.4): no usable place
keeps it as anchor, except its holding place. -/
def NoBlockingAnchor (s : S3) (a : Nat) : Prop :=
  ∀ q ∈ List.range s.P.length, s.Usable q → a ∈ s.D q → (s.A[a]?).map (·.holder) = some (.place q)

instance (s : S3) (a : Nat) : Decidable (NoBlockingAnchor s a) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- **R1-A.1 read from the site** (B7.2.2): the entry summary of the site, resolved through the
table of its plan, is allowed to the new context `c` in the state just after the launch. -/
def r1a1Site (sc : List Seg) (s : Site) (c : Nat) : Option Bool :=
  (lastTbl sc).bind fun t => (needsRes t s).bind fun ns =>
    (launchState sc (elabSite s)).map fun s' => decide (R1A1At s' [] c ns)

/-- **The clause at cession of R1-A.2 read from the site** (B7.2.3): no parameter with a promised
end is kept as anchor by a usable place other than its holding place, in the state just after the
launch. -/
def r1a2Site (sc : List Seg) (s : Site) : Option Bool :=
  (lastTbl sc).bind fun t => (endsRes t s).bind fun as =>
    (launchState sc (elabSite s)).map fun s' => as.all fun a => decide (NoBlockingAnchor s'.flat a)

/-- The C4 site `sL` (a `Modify` access on `X` through its root authority) with an entry summary
and promised ends. -/
def sNE (needs : List (Ref × KMode)) (ends : List Nat) : Site := { sL with needs := needs, ends := ends }

/-- The run of `sNE`, optionally with a dependency of the second local on the parameter inserted
just before the launch. -/
def neRun (needs : List (Ref × KMode)) (ends : List Nat) (dep : Bool) : List Seg :=
  lpP ++ [pl (elabSite (sNE needs ends)) (if dep then [(5, [(0, .k (.depend 2 4))])] else [])]

/-- **Entry summary and promised ends read from the site** (B7.2.2, B7.2.3; S1 §62, §64): the site
carries `Modify` over `X` in its summary and the O3 of its parameter as a promised end; its plan
launches at item 5 and yields the parameter 4. R1-A.1 passes, and refuses the summary that asks for
the other local; the clause at cession passes without the dependency and refuses with it; with no
promised end it passes in both cases. The run agrees: without the dependency the new context ends
its parameter by O3; with it, that O3 is refused while the termination of the new context (C7) is
accepted. -/
theorem entry_summary_and_promised_ends_read_from_the_site :
    launchIdx (elabSite (sNE [(P 1, .modify)] [0])) = [5] ∧
    (lastTbl (neRun [(P 1, .modify)] [0] false)).bind (fun t => endsRes t (sNE [(P 1, .modify)] [0]))
      = some [4] ∧
    r1a1Site (neRun [(P 1, .modify)] [0] false) (sNE [(P 1, .modify)] [0]) 1 = some true ∧
    r1a1Site (neRun [(P 2, .observe)] [0] false) (sNE [(P 2, .observe)] [0]) 1 = some false ∧
    r1a2Site (neRun [(P 1, .modify)] [0] false) (sNE [(P 1, .modify)] [0]) = some true ∧
    r1a2Site (neRun [(P 1, .modify)] [0] true) (sNE [(P 1, .modify)] [0]) = some false ∧
    r1a2Site (neRun [(P 1, .modify)] [] true) (sNE [(P 1, .modify)] []) = some true ∧
    obs (neRun [(P 1, .modify)] [0] false ++ [R 1 (.write 4 [1]), R 1 (.release 4)]) = (9, .done) ∧
    obs (neRun [(P 1, .modify)] [0] true ++ [R 1 (.release 4)]) = (8, .refused) ∧
    obs (neRun [(P 1, .modify)] [0] true ++ [R 1 (.write 4 [1]), .req 1 .term]) = (10, .done) := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B7.WitEnv
