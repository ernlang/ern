# ERN — Spec 1 : stabilité sous observation (§21), ajout à la référence

Branche `reference/memory-model-v0.1-stability`, créée depuis `main` à
`436141f84bf418cf7c130e614abd7ac333d8e680`. Commit `65955df5a1a2518046112ac3bba432f5c3025f59`.
Source sémantique unique : `specs/ERN_Memory_Model_Specification_v0.1.md`.

## 1. Passages de la spec lus

Lus en entier : §21, §24, §40–§73 (dont §43, §50, §51, §54, §57, §60–§73) et §82.
Relu pour E3 : §68 (préconditions 1–3 et paragraphe final).

## 2. Énoncés Lean (verbatim)

### Définition de travail

```lean
/-- An observation of state `s` (§21, §42): an active authority of `s` whose own mode is
`Observe`. -/
def Observation (s : S3) (o : Nat) : Prop :=
  ∃ y, s.A[o]? = some y ∧ y.active = true ∧ y.mode = .observe
```

Notations :
- l'empreinte de `o` est `s.afp o`, une définition existante (`S3.afp`, `Basic.lean`) ;
- « `l` ordinaire » est l'hypothèse `¬ k.SharedMutable l`.

### S1

```lean
theorem observation_excludes_modify {s : S3} (h1 : I1 s) (h2 : I2 s) {o l : Nat}
    (ho : Observation s o) (hl : l ∈ s.afp o) (a : Nat) : effective s a l ≠ some .modify
```

Corollaire atteignable :

```lean
theorem observation_excludes_modify_reachable {k : K} {statics : Statics} {s : S3}
    (hdd : DDSound k) (hst : StaticsOK statics) (hr : Reachable k statics s) {o l : Nat}
    (ho : Observation s o) (hl : l ∈ s.afp o) (a : Nat) : effective s a l ≠ some .modify
```

### S2

```lean
theorem observation_init_stable {k : K} {s s' : S3} (hk : KInv s) (h : KStep k s s') {o l : Nat}
    (ho : Observation s o) (hl : l ∈ s.afp o) (hord : ¬ k.SharedMutable l) : s'.I l = s.I l
```

Corollaire atteignable :

```lean
theorem observation_init_stable_reachable {k : K} {statics : Statics} {s s' : S3}
    (hdd : DDSound k) (hst : StaticsOK statics) (hr : Reachable k statics s) (h : KStep k s s')
    {o l : Nat} (ho : Observation s o) (hl : l ∈ s.afp o) (hord : ¬ k.SharedMutable l) :
    s'.I l = s.I l
```

### S3

```lean
theorem observation_bytes_stable {Ty : Type} {k : K} {π : Params Ty} {op : KOp} {s3 s3' : S3}
    {s2 : Machine.State} (hR : Repr π.L π.rtok s3 s2) (hk : KInv s3) (h : OpStep k op s3 s3')
    {o l : Nat} (ho : Observation s3 o) (ho' : Observation s3' o) (hl : l ∈ s3.afp o)
    (hord : ¬ k.SharedMutable l) :
    LiveAlloc (run s2 (opsOf π op s3 s2)) (π.L l).alloc ∧
      ∀ n, n < (π.L l).len →
        ((run s2 (opsOf π op s3 s2)).allocs (π.L l).alloc).map (·.bytes ((π.L l).off + n)) =
          (s2.allocs (π.L l).alloc).map (·.bytes ((π.L l).off + n))
```

### S4

```lean
theorem observation_bytes_stable_path {Ty : Type} {k : K} {C : Nat → Nat → Prop}
    {ObR : Machine.ReadOblSpec Ty} {ObW : Machine.WriteOblSpec Ty} {π : Params Ty}
    (hπ : ParamsOK C π) {s3 s3' : S3} {t : List (KOp × S3)} (hp : KPath k s3 t s3') {o l : Nat}
    (hord : ¬ k.SharedMutable l) :
    ∀ {s2 : Machine.State}, Repr π.L π.rtok s3 s2 → KObl k C ObR ObW π t s2 →
      (∀ q ∈ t, KInv q.2) → (∀ q ∈ t, Observation q.2 o) → Observation s3' o →
      l ∈ s3.afp o → ∀ n, n < (π.L l).len →
        ((run s2 (ktrace π t s2)).allocs (π.L l).alloc).map (·.bytes ((π.L l).off + n)) =
          (s2.allocs (π.L l).alloc).map (·.bytes ((π.L l).off + n))
```

### Témoins (`formal/Ern/Corpus/Stability.lean`)

Contexte commun :

```lean
abbrev Kord : K := KD.toK {}
abbrev Ksh : K := KD.toK { shared := [1] }
def pre : List KOp :=
  [.enter [] [(none, 0), (some 0, 0), (some 0, 0)], .write 0 [1, 2] wv, .derive 0 [1] .observe]
def w2 : Nat → Nat → UInt8 × Option Nat := fun l i => ((10 * l + i + 100).toUInt8, none)
def πV : Params Unit := piOf (kernelRun (S3.init []) pre).P []
def stOf (d : KD) : S3 × Machine.State :=
  (srun d.toK (· = ·) obR obW πV (sinit [] πV) pre).getD (sinit [] πV)
abbrev op1 : KOp := .write 0 [2] w2
abbrev rel1 : S3 := releaseEff (stOf {}).1 1
abbrev op3 : KOp := .writeShared 0 [1] w2
```

Le run `pre` :
- crée la frame 1 avec la structure 0, dont les parties 1 et 2 sont des feuilles d'une même
  allocation ;
- écrit les deux feuilles par l'autorité racine 0 ;
- dérive l'autorité 1, `Observe` sur la feuille 1.

`sim_pre`, `pre_ord` et `pre_sh` établissent `Repr` et `Reachable` de l'état atteint :
- par `simulation` et `srun_sound`, les mêmes théorèmes que `sim_of` dans
  `Refinement.Runs` ;
- ici sous un contrat `KD` quelconque, alors que `sim_of` est figé sur `Examples.K0`.

**V1**, instance de S3 :

```lean
theorem V1 :
    OpStep Kord op1 (stOf {}).1 (write3Eff (stOf {}).1 [2]) ∧
      Observation (stOf {}).1 1 ∧ Observation (write3Eff (stOf {}).1 [2]) 1 ∧
      1 ∈ (stOf {}).1.afp 1 ∧ ¬ Kord.SharedMutable 1 ∧ (πV.L 2).alloc = (πV.L 1).alloc ∧
      (LiveAlloc (run (stOf {}).2 (opsOf πV op1 (stOf {}).1 (stOf {}).2)) (πV.L 1).alloc ∧
        ∀ n, n < (πV.L 1).len →
          ((run (stOf {}).2 (opsOf πV op1 (stOf {}).1 (stOf {}).2)).allocs
              (πV.L 1).alloc).map (·.bytes ((πV.L 1).off + n)) =
            ((stOf {}).2.allocs (πV.L 1).alloc).map (·.bytes ((πV.L 1).off + n))) ∧
      ((run (stOf {}).2 (opsOf πV op1 (stOf {}).1 (stOf {}).2)).allocs
          (πV.L 2).alloc).map (·.bytes (πV.L 2).off) ≠
        ((stOf {}).2.allocs (πV.L 2).alloc).map (·.bytes (πV.L 2).off)
```

- La conjonction centrale est obtenue en appliquant `observation_bytes_stable`.
- `Repr` vient de `sim_pre`.
- `KInv` vient de `reachable_kinv` sous `KD.ddSound`.
- Le dernier conjoint montre que l'écriture modifie bien la feuille voisine.

**V2**, avec son jumeau :

```lean
theorem V2 :
    Reachable Kord [] (stOf {}).1 ∧ Write3Step 0 [1] (stOf {}).1 .reject ∧
      ReleaseStep 1 (stOf {}).1 (.ok rel1) ∧ Write3Step 0 [1] rel1 (.ok (write3Eff rel1 [1]))
```

Aucun cas existant ne couvre V2 exactement. Voisins examinés dans `Ern/Corpus/MM3H.lean` :
- H03 rejette une écriture à cause d'un descendant `Modify` stocké, pas d'une observation ;
- H06 libère puis écrit, sans le rejet préalable ;
- H25 et H27a rejettent pour une raison de détenteur : la racine est tenue par une autre frame,
  et aucune observation n'est en jeu ;
- H51 rejette l'écriture de `v` couvert par une vue `Observe`, mais cette vue est stockée dans un
  élément et ne peut pas être libérée (`ReleaseStep 5 … .reject`). Son jumeau retire la vue
  (pas de `derive` ni de `store`) au lieu de la libérer puis d'écrire.

V2 est donc un cas nouveau, dans l'état même de V1.

**V3**, nécessité de l'hypothèse « ordinaire » :

```lean
theorem V3 :
    Repr πV.L πV.rtok (stOf { shared := [1] }).1 (stOf { shared := [1] }).2 ∧
      KInv (stOf { shared := [1] }).1 ∧
      OpStep Ksh op3 (stOf { shared := [1] }).1 (write3Eff (stOf { shared := [1] }).1 [1]) ∧
      Observation (stOf { shared := [1] }).1 1 ∧
      Observation (write3Eff (stOf { shared := [1] }).1 [1]) 1 ∧
      1 ∈ (stOf { shared := [1] }).1.afp 1 ∧ Ksh.SharedMutable 1 ∧
      ∃ n, n < (πV.L 1).len ∧
        ((run (stOf { shared := [1] }).2
            (opsOf πV op3 (stOf { shared := [1] }).1 (stOf { shared := [1] }).2)).allocs
              (πV.L 1).alloc).map (·.bytes ((πV.L 1).off + n)) ≠
          ((stOf { shared := [1] }).2.allocs (πV.L 1).alloc).map (·.bytes ((πV.L 1).off + n))
```

## 3. Hypothèses par énoncé et clause qui les justifie

| Énoncé | Hypothèse | Statut | Clause |
|---|---|---|---|
| S1 | `I1 s` | conjoint de `KInv` | §50 |
| S1 | `I2 s` | conjoint de `KInv` | §51 |
| S1 | `Observation s o`, `l ∈ s.afp o` | hypothèses d'observation du brief | §21, §42 |
| S1 reach. | `DDSound k`, `StaticsOK statics`, `Reachable k statics s` | admises | §80, §47, §57 (`reachable_kinv`) |
| S2 | `KInv s` | admise | §57 |
| S2 | `KStep k s s'` | pas noyau `ok` | §57, §58 |
| S2 | `Observation s o`, `l ∈ s.afp o` | brief | §21, §42 |
| S2 | `¬ k.SharedMutable l` | « ordinaire » du brief | §21, §24, §68.1 |
| S2 reach. | `DDSound`, `StaticsOK`, `Reachable` | admises | §80, §47, §57 |
| S3 | `Repr π.L π.rtok s3 s2` | admise | §82.1–§82.5 |
| S3 | `KInv s3` | admise | §57 |
| S3 | `OpStep k op s3 s3'` | pas noyau `ok` réalisé par `opsOf` | §58, §82 préambule |
| S3 | `Observation s3 o`, `Observation s3' o`, `l ∈ s3.afp o` | brief | §21, §42 |
| S3 | `¬ k.SharedMutable l` | brief | §21, §68.1 |
| S4 | `ParamsOK C π`, `KObl k C ObR ObW π t s2` | admises | §82, §20.3 |
| S4 | `KPath k s3 t s3'` | trace noyau | §57, §58 |
| S4 | `Repr π.L π.rtok s3 s2` | admise | §82 |
| S4 | `∀ q ∈ t, KInv q.2` | conjoints de `KInv` à chaque état de départ d'un pas | §57 |
| S4 | `∀ q ∈ t, Observation q.2 o`, `Observation s3' o` | « observation dans chaque état de la trace », brief | §21 |
| S4 | `l ∈ s3.afp o`, `¬ k.SharedMutable l` | brief | §21, §42, §68.1 |

Aucune autre hypothèse n'apparaît. Les choix de forme suivants rendent les théorèmes plus forts
que les énoncés du brief, jamais plus faibles :

- **S1 sans `WF3`.** La preuve n'utilise que `I1` et `I2`. L'énoncé prouvé est plus fort que
  celui du brief, qui demandait `WF3 ∧ I1 ∧ I2`.
- **S2 sans « `o` observation dans `s'` ».** La preuve n'en a pas besoin. L'énoncé prouvé est plus
  fort. Remarque non formalisée (aucun théorème ne l'énonce) : par `kstep_akeep`, un pas ne change
  ni le mode ni l'empreinte d'une autorité existante, donc cette hypothèse se réduit à « `o` actif
  dans `s'` ».
- **S3 utilise `Observation s3' o` uniquement pour la vivacité au cas `exitFrame`.**
  - Une racine `r` détruite par la sortie partagerait l'allocation de `l` ; `l` serait alors une
    feuille de `r` (`Repr.leaf_of_alloc`).
  - Or `o`, actif dans `s3'`, couvre `l`, ce qui contredit `NoDangling s3'`.
  - `NoDangling s3'` vient de `exit_preserves`, qui ne demande que `KInv s3`.
  - Les octets ne dépendent que de l'observation avant le pas.
- **S3 ne demande ni `StepObl` ni `ParamsOK`**, comme `pinned_address_stable`.
  - La conclusion porte sur `run s2 (opsOf …)`, l'état obtenu par les effets des opérations brutes.
  - Que ces opérations forment une exécution de pas bruts `ok` relève de `r6`, sous `ParamsOK` et
    `StepObl`. S4 les prend pour propager `Repr`.
- **Octet abstrait.** Il s'agit de `Machine.Alloc.bytes`, avec `uninit`, valeur et provenance, et
  non de `bytesOf`, qui écrase `uninit`.
- **Sources des faits sur la feuille, tous dérivés des hypothèses admises :**
  - `l < P.length` et `isLeaf` viennent de `WF3.footprints` ;
  - l'utilisabilité de `l` vient de `NoDangling` en `q := l` ;
  - la vivacité avant le pas vient de `Repr.leaf_live`.

Structure de preuve :
- **S1.**
  - Si `a = o`, les modes diffèrent.
  - Si `a` est ancêtre de `o`, `descModes` est non vide.
  - Si `o` est ancêtre de `a`, `mode_le_ancs` (nouveau, par récurrence sur la chaîne via `I2`)
    donne `Modify ≤ Observe`, ce qui est faux.
  - Sinon, `I1` force `Observe`.
- **S2 et S3.** Un droit `HasRight s .modify q` sur une place contenant `l` donnerait un `Modify`
  effectif sur `l`, ce qui contredit S1 (`hasRight_modify_leaf`, `observation_no_modify_right`).
  Cela couvre `transfer` (src et dst), `store`, `endUse` et `free`.
  - `write` : l'effet `Modify` contredit S1.
  - `writeShared` : la feuille écrite est `SharedMutable`, donc ce n'est pas `l`.
  - `enterFrame` et `alloc` ne touchent que des indices `≥ P.length`.
  - Les autres opérations laissent `I` inchangé.
- **Octets (S3).** Le prédicat `Avoids` et le lemme `run_bytes` traitent les opérations brutes.
  - Chaque écriture de `writeOps` ou `copyOps` vise une feuille `l' ≠ l`.
  - Soit son allocation diffère, soit sa plage est disjointe de celle de `l`
    (`LayoutWF.disjoint`).
  - Les créations et désallocations ne modifient aucun octet existant.
- **S4.** Récurrence sur `KPath` :
  - `r6` propage `Repr` d'un pas au suivant ;
  - S3 s'applique à chaque pas ;
  - `kstep_akeep` conserve l'empreinte de `o`.

## 4. Fichiers

Ajoutés :
- `formal/Ern/MemoryModel/Stability.lean` (484 lignes) contient :
  - les définitions `Observation` et son instance `Decidable`, et `Avoids` ;
  - S1–S4 et les deux corollaires ;
  - les lemmes auxiliaires `afp_of`, `afp_kstep`, `mode_le_ancs`, `hasRight_modify_leaf`,
    `observation_no_modify_right`, `op_observation_init_stable`, `opEff_bytes`, `run_bytes`,
    `avoids_leafAcc`, `writeOps_avoids`, `copyOps_avoids`, `allocOps_avoids` et `kpath_first`.
- `formal/Ern/Corpus/Stability.lean` (143 lignes) est un module de test qu'aucun module modèle
  n'importe. Il contient `Kord`, `Ksh`, `pre`, `w2`, `πV`, `stOf`, `sim_pre`, `pre_ord`, `pre_sh`,
  `V1`, `V2` et `V3`.

Diff exact des deux fichiers existants touchés :

```diff
diff --git a/formal/Ern.lean b/formal/Ern.lean
index 446581b..829c1ae 100644
--- a/formal/Ern.lean
+++ b/formal/Ern.lean
@@ -84,6 +84,7 @@ import Ern.Corpus.MM23H
 import Ern.Corpus.MM2H
 import Ern.Corpus.MM3H
 import Ern.Corpus.Runner
+import Ern.Corpus.Stability
 import Ern.Lib.DataStack
 import Ern.Lib.HandlePool
 import Ern.MemoryModel.Access.Basic
@@ -115,3 +116,4 @@ import Ern.MemoryModel.Arena
 import Ern.MemoryModel.Machine
 import Ern.MemoryModel.Refinement
 import Ern.MemoryModel.RefinementArena
+import Ern.MemoryModel.Stability
diff --git a/formal/Ern/MemoryModel/Access/Ops.lean b/formal/Ern/MemoryModel/Access/Ops.lean
index b808732..3de8069 100644
--- a/formal/Ern/MemoryModel/Access/Ops.lean
+++ b/formal/Ern/MemoryModel/Access/Ops.lean
@@ -652,7 +652,8 @@ def write3Eff (s : S3) (ls : List Nat) : S3 :=
 def Write3Step (a : Nat) (ls : List Nat) (s : S3) : Outcome3 S3 → Prop :=
   Guarded (Write3Pre s a ls) (write3Eff s ls)
 
-/-- Preconditions of `writeShared` of the leaves `ls` through `access` (§68). -/
+/-- Preconditions of `writeShared` of the leaves `ls` through `access` (§68). The shared-mutation
+discipline of §68.3 is not represented. -/
 structure WriteSharedPre (k : K) (s : S3) (a : Nat) (ls : List Nat) : Prop where
   /-- §68.1: every leaf of the region is usable (belongs to a usable place). -/
   usable : ∀ l ∈ ls, LeafOfUsable s l
```

Aucune autre définition, aucun autre énoncé ni aucune autre preuve existante n'a changé.
`specs/`, `AGENTS.md`, `CLAUDE.md` et `formal/DESIGN.md` sont intacts.

## 5. Limites

### Constats bloquants

Aucun. S1–S4, les deux corollaires et V1–V3 sont prouvés sans hypothèse hors liste. Je n'ai
trouvé dans §21 aucune ambiguïté ni contradiction avec §24, §43, §50, §51, §54, §57, §60–§73
ou §82.

### Limites non bloquantes

1. **Modification externe.**
   - `K` n'a aucun prédicat pour une région susceptible de modification externe (§21, §24).
   - La docstring de S3 dit qu'elle est hors du noyau séquentiel et que le théorème n'en dit rien.
   - Aucun prédicat n'a été introduit.
2. **Fragment séquentiel seulement.** §68, dernier paragraphe, et §24 renvoient les courses de
   données et la synchronisation de `writeShared` au modèle de concurrence. Rien ici ne porte sur
   la concurrence.
3. **S4 prend `KInv` à chaque état de départ, pas seulement au début.**
   - Propager `KInv` le long de la trace exige l'invariant auxiliaire `HeldAnchored` :
     `op_preserves` l'utilise au cas `transfer`, et il n'est pas dans la liste admise.
   - La forme retenue est celle de `r6_path`, qui prend `WF3 ∧ NoDangling` à chaque état.
   - Proposition, non faite car hors brief : un corollaire `observation_bytes_stable_path_reachable`
     sous `DDSound` et `StaticsOK`, via `KPath.reach` et `reachable_kinv`. Il éliminerait cette
     hypothèse, comme `r6_path_reachable` le fait pour `r6_path`.
4. **S4 conclut sur les octets seulement, comme le demande le brief.** La vivacité en fin de trace
   n'est pas énoncée. Remarque non formalisée : elle devrait découler pas à pas du point 1 de S3,
   que la récurrence de S4 n'enchaîne pas.
5. **Lecture de « observation ».** La définition de travail du brief exige le mode propre
   `Observe`.
   - Une autorité de mode propre `Modify` dont le mode effectif est `Observe` sur `l`, à cause
     d'un descendant `Observe` (§43, cas 4), n'est pas une observation au sens de
     `Observation`.
   - Ce cas est toutefois couvert : ce descendant est lui-même une observation couvrant `l`.
6. **Témoins.**
   - Les paramètres de test sont ceux de `Refinement.Runs` : `piOf`, des feuilles de 8 octets et
     `topPlacement`.
   - `sim_pre` reproduit la preuve de `sim_of` pour un contrat `KD` arbitraire, sans modifier
     `sim_of`.
   - Les faits concrets (préconditions, `Observation`, octets) sont établis par `decide` dans le
     noyau, jamais par `#eval`.
7. **Lemmes généraux dans le module.** `Avoids`, `run_bytes` et `mode_le_ancs` sont des lemmes
   génériques placés dans `Stability.lean` plutôt que dans `Refinement.lean` ou `Lemmas.lean`, ce
   qui respecte « rien d'existant ne change ». Suggestion : les déplacer lors d'un futur
   refactoring autorisé.

## 6. Sorties

`lake build` dans `formal/` : complet après la modification de `Ops.lean`, 120 jobs, aucun
avertissement (`grep -ci warning` du journal donne `0`).

```
✔ [118/120] Built Ern.Corpus.ConcurrencyExec (91s)
✔ [119/120] Built Ern (546ms)
Build completed successfully (120 jobs).
lake build  482.42s user 45.64s system 262% cpu 3:21.19 total
```

Les modifications suivantes ne touchent que les deux nouveaux modules :
- `Decidable.byContradiction` au lieu de `Classical.byContradiction` ;
- retouches de docstrings et de mise en forme.

Build incrémental à la tête finale, aucun avertissement (`grep -ci warning` donne `0`) :

```
✔ [118/120] Built Ern.Corpus.Stability (535ms)
✔ [119/120] Built Ern (552ms)
Build completed successfully (120 jobs).
```

Grep AGENTS, depuis la racine du dépôt et depuis `formal/` : sortie vide, code `1`.

```
grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .
```

`noncomputable` dans les deux nouveaux fichiers : sortie vide.

`#print axioms` de chaque nouveau théorème. Toutes les listes sont incluses dans
{`propext`, `Classical.choice`, `Quot.sound`} ; aucune ne contient `Classical.choice`.

```
'Ern.MemoryModel.Stability.afp_of' depends on axioms: [propext]
'Ern.MemoryModel.Stability.afp_kstep' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.mode_le_ancs' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.observation_excludes_modify' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.observation_excludes_modify_reachable' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.hasRight_modify_leaf' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.observation_no_modify_right' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.op_observation_init_stable' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.observation_init_stable' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.observation_init_stable_reachable' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.opEff_bytes' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.run_bytes' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.avoids_leafAcc' depends on axioms: [propext]
'Ern.MemoryModel.Stability.writeOps_avoids' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.copyOps_avoids' depends on axioms: [propext]
'Ern.MemoryModel.Stability.allocOps_avoids' depends on axioms: [propext]
'Ern.MemoryModel.Stability.observation_bytes_stable' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.kpath_first' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.Stability.observation_bytes_stable_path' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.Stability.sim_pre' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.Stability.pre_ord' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.Stability.pre_sh' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.Stability.V1' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.Stability.V2' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.Stability.V3' depends on axioms: [propext, Quot.sound]
```

Tête de branche : `65955df5a1a2518046112ac3bba432f5c3025f59`.
