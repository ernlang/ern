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

/-- The structure of the mailbox without the authority 7, which the plan of its first site creates. -/
def envM1 : Env := { envM with auths := envM.auths.filter (·.id != Au 7) }

/-- The structure of `storedP` without the authority 5, once released. -/
def envSr : Env := { envS with auths := envS.auths.take 4 }

/-- **The structures without the created or released authority emit the same plans** (B7.3, B7.4):
the authority 7 is held by a frame and the authority 5 by a place that neither moves nor has a
reached leaf, so neither fires in R2. -/
theorem sibling_structures_emit_the_same_plans :
    elabSite { mailSite1 with env := envM1 } = elabSite mailSite1 ∧
    elabSite { mailSite2 with env := envM1 } = elabSite mailSite2 ∧
    elabSite { sS with env := envSr } = elabSite sS ∧
    elabSite { sSc4 with env := envSr } = elabSite sSc4 ∧
    elabSite (site [op .moveValue 1 1 0] [0] envSr) = elabSite (site [op .moveValue 1 1 0] [0] envS) := by
  and_intros <;> decide +kernel

/-- **The declared structures of the witness sites against the states where their plans run**
(B7.3 « R2 »): each pre-state of an emitted plan of the witnesses, with the structure its site
declares. Twelve match. Three do not: the first site of the mailbox declares the authority 7 that
its own plan creates; after the release of the authority 5 (resp. 7), the structure still declares
it. The structures without that authority match. A structure that omits the stored authority, or
places it in a frame, does not match. -/
theorem witness_structures_against_their_states :
    EnvAt (finS ownerP).flat envXH = true ∧ EnvAt (finS storedP).flat envS = true ∧
    EnvAt (finS rbP).flat envR = true ∧ EnvAt (finS kdP).flat envK = true ∧
    EnvAt (finS lpP).flat envL = true ∧ EnvAt (finS wP).flat envW = true ∧
    EnvAt (finS lentP).flat envLt = true ∧ EnvAt (finS handleP).flat envH = true ∧
    EnvAt (finS slotP).flat envSl = true ∧ EnvAt (finS owned1).flat envO = true ∧
    EnvAt (finS (owned1 ++ [R 1 (.write 5 [3])])).flat envO = true ∧
    EnvAt (finS (ownerP ++ [R 0 (.derive 3 [3] .modify)])).flat envXH = true ∧
    EnvAt (finS (ownerP ++ [R 0 (.derive 3 [3] .modify)])).flat envC = true ∧
    EnvAt (finS (ownerP ++ [R 0 (.derive 3 [3] .modify)])).flat sLo.env = true ∧
    EnvAt (finS (ownerP ++ [R 0 (.derive 3 [3] .observe)])).flat envXH = true ∧
    EnvAt (finS (mailP ++ [pl (elabSite mailSite1)])).flat envM = true ∧
    EnvAt (finS mailP).flat envM = false ∧ EnvAt (finS mailP).flat envM1 = true ∧
    EnvAt (finS (storedP ++ [R 0 (.release 5)])).flat envS = false ∧
    EnvAt (finS (storedP ++ [R 0 (.release 5)])).flat envSr = true ∧
    EnvAt (finS (mailP ++ [pl (elabSite mailSite1), R 1 (.release 7)])).flat envM = false ∧
    EnvAt (finS (mailP ++ [pl (elabSite mailSite1), R 1 (.release 7)])).flat envM1 = true ∧
    EnvAt (finS storedP).flat envSr = false ∧
    EnvAt (finS storedP).flat { envSr with auths := envSr.auths ++ [⟨Au 5, [P 4], none⟩] } = false := by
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

/-- The run of a site: its prefix, then its emitted plan with the declared insertions. -/
def siteRun (pre : List Seg) (ins : List (Nat × List (Nat × Req Nat))) (s : Site) : List Seg :=
  pre ++ [pl (elabSite s) ins]

/-- The entry summary of a site resolved through the table of its plan (B7.2.2, B7.3). -/
def needsRes (t : Tbl) (s : Site) : Option (List (Nat × Mode)) :=
  s.needs.mapM fun x => (x.1.res t).map fun l => (l, B5.toMode x.2)

/-- The parameters of a site with a promised end, resolved through the table (B7.2.3, B7.3): the
yielded parameter of each occurrence listed in `ends`. -/
def endsRes (t : Tbl) (s : Site) : Option (List Nat) :=
  s.ends.mapM fun i => (s.ops[i]?).bind fun o => (s.param i o).bind (·.res t)

/-- No direct blocking dependency anchors the authority `a` (B7.2.3; S1 §62.3, §62.4): no usable
place keeps it as anchor, except its holding place. Dependencies reaching `a` through other
authorities or through later re-anchoring are not covered. -/
def NoBlockingAnchor (s : S3) (a : Nat) : Prop :=
  ∀ q ∈ List.range s.P.length, s.Usable q → a ∈ s.D q → (s.A[a]?).map (·.holder) = some (.place q)

instance (s : S3) (a : Nat) : Decidable (NoBlockingAnchor s a) :=
  inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- **R1-A.1 read from the site** (B7.2.2): the entry summary of the site, resolved through the
table of its plan run after `pre`, is allowed to the new context `c` in the state just after the
launch. -/
def r1a1Site (pre : List Seg) (ins : List (Nat × List (Nat × Req Nat))) (s : Site) (c : Nat) :
    Option Bool :=
  let sc := siteRun pre ins s
  (lastTbl sc).bind fun t => (needsRes t s).bind fun ns =>
    (launchState sc (elabSite s)).map fun s' => decide (R1A1At s' [] c ns)

/-- **The direct clause at cession of R1-A.2 read from the site** (B7.2.3): no parameter with a
promised end is kept as direct anchor by a usable place other than its holding place, in the state
just after the launch of the plan run after `pre`. -/
def r1a2Site (pre : List Seg) (ins : List (Nat × List (Nat × Req Nat))) (s : Site) : Option Bool :=
  let sc := siteRun pre ins s
  (lastTbl sc).bind fun t => (endsRes t s).bind fun as =>
    (launchState sc (elabSite s)).map fun s' => as.all fun a => decide (NoBlockingAnchor s'.flat a)

/-- The C4 site `sL` (a `Modify` access on `X` through its root authority) with an entry summary
and promised ends. -/
def sNE (needs : List (Ref × KMode)) (ends : List Nat) : Site := { sL with needs := needs, ends := ends }

/-- A dependency of the second local on the parameter, inserted just before the launch. -/
def depIns : List (Nat × List (Nat × Req Nat)) := [(5, [(0, .k (.depend 2 4))])]

/-- **Entry summary and promised ends read from the site** (B7.2.2, B7.2.3; S1 §62, §64): the site
carries `Modify` over `X` in its summary and the O3 of its parameter as a promised end; its plan
launches at item 5 and yields the parameter 4. R1-A.1 passes, and refuses the summary that asks for
the other local; the clause at cession passes without the dependency and refuses with it; with no
promised end it passes in both cases. The run agrees: without the dependency the new context ends
its parameter by O3; with it, that O3 is refused while the termination of the new context (C7) is
accepted. -/
theorem entry_summary_and_promised_ends_read_from_the_site :
    launchIdx (elabSite (sNE [(P 1, .modify)] [0])) = [5] ∧
    (lastTbl (siteRun lpP [] (sNE [(P 1, .modify)] [0]))).bind
      (fun t => endsRes t (sNE [(P 1, .modify)] [0])) = some [4] ∧
    r1a1Site lpP [] (sNE [(P 1, .modify)] [0]) 1 = some true ∧
    r1a1Site lpP [] (sNE [(P 2, .observe)] [0]) 1 = some false ∧
    r1a2Site lpP [] (sNE [(P 1, .modify)] [0]) = some true ∧
    r1a2Site lpP depIns (sNE [(P 1, .modify)] [0]) = some false ∧
    r1a2Site lpP depIns (sNE [(P 1, .modify)] []) = some true ∧
    obs (siteRun lpP [] (sNE [(P 1, .modify)] [0]) ++ [R 1 (.write 4 [1]), R 1 (.release 4)]) =
      (9, .done) ∧
    obs (siteRun lpP depIns (sNE [(P 1, .modify)] [0]) ++ [R 1 (.release 4)]) = (8, .refused) ∧
    obs (siteRun lpP depIns (sNE [(P 1, .modify)] [0]) ++ [R 1 (.write 4 [1]), .req 1 .term]) =
      (10, .done) := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B7.WitEnv
