# Spec 3, bloc B5 — erreurs, nettoyage et terminaison anormale : rapport de formalisation exploratoire

Passe unique, livrée le 2026-12-17. Branche locale `formal/spec3-b5`.

| Repère | Valeur |
|---|---|
| Base de confiance `S` | `436141f84bf418cf7c130e614abd7ac333d8e680`, arbre `87f377326ff353c6145d5a04598ebf68639361af` |
| `T5` (pointe de `formal/spec3-b4`) | `31d3899d68cfa15a9924152aa7642061329c7870`, arbre `7100373b2313baef306a5cba020e257c3f3601b8` |
| Tête de code | `2646d220e53515696b2b1c9968c01884d3811ef5`, arbre `a7f940131ab3b363635359959b3d6daed54edbfd` |
| Commits de rapport antérieurs | `f5579c3d26f8dc3aa2d492d1643a1c374ef890e6`, arbre `baf179df5358dc847073834cb9ba43d3f54968f5` (première version de ce rapport) |

Aucun merge, push, PR ni étiquette. Ce rapport est commité après la tête de code, en deux commits qui ne touchent que ce fichier. Le SHA du second et celui de son arbre sont donnés dans le message final.

Livrables hors dépôt :
- `~/Downloads/spec3-b5.patch` (`git diff --binary S <tête de code>`) : SHA-256 `d106eac6b7f6c504907f92deb388966cf2def4633a90b969f2087722b8fe7324`, 7 162 090 octets.
- `~/Downloads/spec3-b5.exactdiff.tsv` (sortie finale, `S` contre la tête de code) : SHA-256 `d3663cb0a3ae55fe87debaf7fcd71f130686b4c02c7dd40b80994e22e5fe29c2`, 15 964 lignes.
- `~/Downloads/spec3-b5.exactdiff-initial.tsv` (sortie initiale, `S` contre `T5`) : SHA-256 `a56ed7107bbbdbd378fbcb39d9abdb441926ac9c6864531f47a0496be3f64451`, 14 012 lignes.

Le brief et les huit pièces jointes restent hors dépôt.

Conventions du rapport :
- Les étiquettes A1 à F2 sont locales au brief. Les identifiants E533+ et A546+ sont ceux de la section 5.4.
- Statuts : `proved`, `refuted`, `partial`, `open`, `blocking`.
- Classes : général, conditionnel, instance par calcul, test borné.
- Niveaux (brief, « Cinq niveaux ») : 1 formation, 2 discipline de protocole, 3 verdict du noyau, 4 contrat, 5 réalisation.
- Abréviations dans les blocs Lean : `B5.` pour `Ern.ControlFlow.B5.`, `B4.`, `B3.`, `B2.` pour les blocs précédents, `CF.` pour `Ern.ControlFlow.`, `Access.` pour `Ern.MemoryModel.Access.`, `Arena.` pour `Ern.MemoryModel.Arena.`, `Corpus.` pour `Ern.Corpus.`.
- « Arrêt à n » désigne `stopped n reject` : n opérations acceptées, la suivante rejetée. « Accepté (n) » désigne `accepted n`.

## 1. Tâche 0

Contrôles exécutés le 2026-12-17 avant tout fichier de campagne, Git à la racine, Lake dans `formal/`. Journaux conservés hors dépôt dans `~/Downloads/spec3-b5-work/logs/`.

| Contrôle | Attendu | Obtenu |
|---|---|---|
| `git cat-file -t 436141f…` | `commit` | `commit` |
| `git rev-parse 436141f…^{tree}` | `87f37732…` | `87f377326ff353c6145d5a04598ebf68639361af` |
| `git rev-parse formal/spec3-b4` | `31d3899d…` | `31d3899d68cfa15a9924152aa7642061329c7870` |
| `git rev-parse formal/spec3-b4^{tree}` | `7100373b…` | `7100373b2313baef306a5cba020e257c3f3601b8` |
| `git rev-parse 554aae2…^{tree}` | `87c93bab…` | `87c93bab4d0828336026e80f9e3dab84bf77cacb` |
| `merge-base --is-ancestor S 554aae2` | code 0 | code 0 |
| `merge-base --is-ancestor 554aae2 formal/spec3-b4` | code 0 | code 0 |
| `git diff --name-status 554aae2 formal/spec3-b4` | une ligne `A formal/reports/spec3-b4.md` | identique |
| SHA-256 de `formal/reports/spec3-b4.md` à la pointe | `546d402d…` | conforme |
| SHA-256 des trois textes gelés de `specs/` à `S` | `b2e712e8…`, `12fe3f80…`, `19e576ea…` | conformes |
| `git status --porcelain` | aucun suivi modifié ; quatre non suivis | conforme (inventaire ci-dessous) |
| `git switch -c formal/spec3-b5 formal/spec3-b4` | même pointe | branche créée à `31d3899` |
| `cat formal/lean-toolchain` | `leanprover/lean4:v4.35.0` | identique |
| `lake build` à la pointe | succès, 303 jobs, aucun avertissement | « Build completed successfully (303 jobs). », 0,49 s (arbre déjà construit), 0 avertissement |
| Derniers identifiants de `spec3-b4.md` | E532 et A545 | E532 et A545 |
| SHA-256 des huit pièces | liste du brief | les huit conformes |
| SHA-256 du script de comparaison | `428bff4b…`, 9 200 octets | conforme, 9 200 octets |
| Comparaison exacte `S` contre `T5` | exit 0 ; N 13 980 (7 633) ; M, Mt, A, R vides ; U 15 017 (9 701) ; externes 0/0/0 ; 2 768 avec `Classical.choice` ; 15 origines | exit 0 ; N 13 980 (7 633) ; M, Mt, A, R 0 ; U 15 017 (9 701) ; externes 0/0/0 ; 2 768 ; 15 origines ; 14 012 lignes, SHA-256 `a56ed710…` (identique à celui de la livraison précédente) ; durée 2 min 30 s |
| Les deux fichiers Lean joints, par `lake env lean` | 15 lignes `#print axioms`, 10 + 5, toutes `[propext, Quot.sound]` | 15 lignes, 10 pour `B5W1` et 5 pour `B5W2`, toutes `[propext, Quot.sound]` ; 2,38 s et 0,84 s |

Après le build de la pointe, le dossier `formal/` construit (`.lake` compris) a été copié dans `~/Downloads/spec3-b5-work/T5/formal`. Contrôle de la copie contre elle-même : N 0, U 28 997 (17 334), M, Mt, A, R 0, exit 0.

Fichiers non suivis à la tâche 0, inventoriés, jamais touchés : `formal/reports/spec1-archivage.md`, `formal/reports/spec1-dn001.md`, `formal/reports/spec1-gai.md`, `formal/reports/spec1-stability.md`. Ils le sont encore à la fin.

Écarts de transport des pièces : aucun. Les huit empreintes concordent sans normalisation.

## 2. État Git et build

### 2.1 Commits

Trente-neuf commits de code de `T5` à la tête de code, puis les deux commits de ce rapport (`f5579c3` et le suivant). Messages en anglais, Conventional Commits, sans `Co-Authored-By` ; le crochet local du dépôt ajoute une ligne `Entire-Checkpoint:`.

```
3718e3d feat(control-flow): add the B5 frame-held release commutation and release-list theorems
4e0a989 test(control-flow): add the B5 witness base of kernel-state projections
32c8999 test(control-flow): add B5 release witnesses: place-held contrast, three-reservation lists, derived contrast
ae84577 feat(control-flow): prove the persistence of a due reservation and its release preconditions on the kernel
2815a1d feat(control-flow): add annotated B5 plans and the decidable designation discipline
fec64da feat(control-flow): derive reservation persistence and release preconditions from the designation discipline
a25bb80 test(control-flow): add B5 designation-discipline witnesses: raw edges, supplementary cases and the yield twin
3700b33 feat(control-flow): derive the reservation cover of B4 on a disciplined interval and apply ResvRun.preserve
a45e399 docs(control-flow): state what the B5 designation discipline trusts and does not check
cb69d43 feat(control-flow): compose the designation discipline, persistence and the list theorem at an interrupted edge
9e7e7c5 docs(control-flow): say that the B5 due-point witness is a computation, not an application
8ca6658 test(control-flow): apply the composed B5 withdrawal statement to the executor run of the root edge
aeb7159 feat(control-flow): elaborate the B5 delivered-error edge with roles and check its withdrawal order
f1094c9 test(control-flow): execute the B5 delivered-error edge, its early-withdrawal twin, cut prefixes and local handling
c24ad02 feat(control-flow): elaborate try and its reference match separately and prove them equal
89f5b8d test(control-flow): add B5 injection, construction and payload witnesses for try
286ea6c feat(control-flow): elaborate the B5 success plan of a literal and check staged-value dispositions
85b40c6 test(control-flow): add B5 aggregate, duty and interrupted-replacement witnesses
6936a9d feat(control-flow): project the B5 closure reasons on the B2 exit classes and derive closure order
018eeef feat(control-flow): select the B5 closure reason from the prepared outer alternative
49c0637 test(control-flow): add B5 closure witnesses for trap, waiting, partial registration and reason selection
f9260f9 feat(control-flow): check B5 T2 local use and T1 end-self contracts
2a62bcd test(control-flow): add B5 T2, T1 and open-write-close witnesses
a5dd4b5 test(control-flow): add B5 end, unit, reset, pin and cut-prefix delivery witnesses
d63f43b test(control-flow): add B5 exhaustion and explicit allocation and issue failure witnesses
10ad4e9 feat(control-flow): prove the B5 entry and return intervals hold no observation point and check composite creation cuts
846d763 test(control-flow): add B5 cancellation observation and composite creation cut witnesses
c19b17f test(control-flow): add B5 termination, unpin attestation and final entry status witnesses
a2e88db refactor(control-flow): rename the B5 admission event of composite creation
0f0c4ba fix(control-flow): link the B5 closing cursor to the reason of the closing step
949ecd4 fix(control-flow): derive the class of the B5 error return witnesses from the selected reason
5f136c6 fix(control-flow): check B5 T2 on every statement position of a body
065271f test(control-flow): add the B5 T2 twin of a recoverable body element
a4a3fdb docs(control-flow): state what the B5 termination, unit and failure witnesses show
1f03bf5 test(control-flow): add the B5 reserved destination witness
74e582f test(control-flow): give the accepted prefix and next-step verdicts of the B5 static pin witness
3f72590 refactor(control-flow): drop the unused derived representation of B5 terms
957315b docs(control-flow): name the B5 edge-order check by its definition
2646d22 test(control-flow): witness the nested O1 under a B5 reservation
```

Écarts à la règle « un commit par module compilant » :
- `a2e88db` renomme le constructeur `CEv.admit` en `CEv.admitOk` dans `Boundary` et dans `CompositeWitnesses`, qui l'emploie : un renommage ne compile pas module par module.
- `a4a3fdb` reformule les docstrings de trois modules de témoins (`EndWitnesses`, `ExhaustWitnesses`, `TermWitnesses`), sans changer d'énoncé.
- Aux commits `10ad4e9` et `846d763`, le constructeur `CEv.admit` faisait répondre le `grep` d'`AGENTS.md` (le motif `\badmit\b`). Ce n'était pas un emploi de la tactique. Le renommage `a2e88db` rend le `grep` vide ; l'historique n'est pas réécrit.

### 2.2 Les trois `git diff` de l'audit

`git diff --name-status 436141f84bf418cf7c130e614abd7ac333d8e680 2646d22` : 221 lignes, `M formal/Ern.lean` et 220 lignes `A`, toutes sous `formal/Ern/ControlFlow/` et `formal/reports/`. Décompte :

```
 220 A
   1 M
```

`git diff --name-status T5 2646d22` : `M formal/Ern.lean` et 27 lignes `A`, les 27 modules de `formal/Ern/ControlFlow/B5/`.

`git diff T5 2646d22 -- formal/Ern.lean` : 27 lignes ajoutées, toutes de la forme `import Ern.ControlFlow.B5.<Module>`, aucune ligne retirée.

Au moment de l'audit : aucun fichier suivi modifié (`git status` ne montre que les quatre non suivis), build relancé.

### 2.3 Build

`lake build` à la tête de code : « Build completed successfully (330 jobs). », 0 avertissement dans la sortie. Le `grep` d'`AGENTS.md` ne renvoie rien ; `grep -rn 'noncomputable' formal/Ern/ControlFlow/` ne renvoie rien ; `grep -nE '\b[AE][0-9]{3}\b' formal/Ern/ControlFlow/B5/*.lean` ne renvoie rien (aucun numéro du rapport dans le code).

Le correctif s'applique sur une copie propre de `S` (`git worktree add --detach` puis `git apply --check --binary` et `git apply --binary`) et rend l'arbre `a7f940131ab3b363635359959b3d6daed54edbfd`, celui de la tête de code. `git apply` signale deux lignes à espaces finaux, qui viennent de `formal/reports/spec3-b4.md` (fichier de `T5`, inchangé).

Aucun emploi de `set_option maxHeartbeats` ni de `set_option synthInstance`.

### 2.4 Durées d'élaboration

`lake env lean formal/Ern/ControlFlow/B5/<Module>.lean`, une passe, arbre construit, temps réel, mesuré à `3f72590` pour les modules inchangés depuis et à la tête de code pour `AggregateWitnesses` et `Withdrawal`. Chaque module compile seul (`lake build Ern.ControlFlow.B5.<Module>`), sans avertissement.

| Module | Lot | Durée |
|---|---|---|
| `Release` | A | 0,36 s |
| `WitnessBase` | A | 0,37 s |
| `ReleaseWitnesses` | A | 1,26 s |
| `Persist` | B | 0,64 s |
| `Discipline` | B | 0,46 s |
| `PlanKernel` | B | 0,46 s |
| `DesigWitnesses` | B | 1,22 s |
| `ResvLink` | B | 0,39 s |
| `Withdrawal` | B | 0,50 s |
| `EdgeInstance` | B | 0,49 s |
| `EdgePlan` | C | 0,43 s |
| `EdgeWitnesses` | C | 4,24 s |
| `TryMatch` | C | 0,47 s |
| `TryWitnesses` | C | 1,20 s |
| `Aggregate` | C | 0,41 s |
| `AggregateWitnesses` | C | 1,01 s |
| `Closure` | D | 0,42 s |
| `ReasonSel` | D | 0,41 s |
| `ClosureWitnesses` | D | 1,10 s |
| `Formation` | D | 0,47 s |
| `FormationWitnesses` | D | 0,58 s |
| `EndWitnesses` | D | 1,42 s |
| `DestWitnesses` | D | 1,20 s |
| `ExhaustWitnesses` | E | 0,56 s |
| `Boundary` | E | 0,64 s |
| `CompositeWitnesses` | E | 0,41 s |
| `TermWitnesses` | E | 0,48 s |

## 3. Audit

### 3.1 Comparaison exacte `S` contre la tête de code

Base : arbre de travail détaché de `S` hors dépôt (`~/Downloads/spec3-b5-work/base-S`), construit par `lake build`, retiré à la fin. Commande, depuis le `formal/` de la tête de code :

```
lake env lean --run ~/Downloads/spec3-b5-work/exactdiff.lean ~/Downloads/spec3-b5-work/base-S/formal . --lists > ~/Downloads/spec3-b5.exactdiff.tsv
```

Code de sortie 0, durée 2 min 38 s. Lignes de synthèse, telles quelles :

```
constants: base 80989, head 96921; declarations Ern.*: base 15017, head 30949
N: 15932 (not auxiliary: 8782)
M: 0 (not auxiliary: 0)
Mt: 0 (not auxiliary: 0)
A: 0 (not auxiliary: 0)
U: 15017 (not auxiliary: 9701)
R: 0 (not auxiliary: 0)
U identical up to bound names or binder annotations only: 0
declarations whose module changed: 0
external constants: changed 0, only in head 0, only in base 0
axiom constants present in the head environment: #[isScalarObj, lcAny, lcCast, lcErased, lcProof, lcUnreachable, lcVoid, propext, sorryAx, Classical.choice, Quot.lcInv, Quot.sound]
N, M, A with an axiom outside the allowed set: 0 #[]
N, M, A using an external carrier directly: 0 #[]
N, M, A where the two axiom computations disagree: 0 #[]
N, M, A depending on Classical.choice: 2768
origins (U declarations carrying Classical.choice, used directly by N, M, A): 15 (not auxiliary: 15)
```

Contrôle explicite des compteurs : M, Mt, A et R valent 0 ; U vaut 15 017, le nombre de déclarations `Ern.*` de la base, donc toute déclaration de la base est U ; « U identical up to bound names or binder annotations only » vaut 0 (U strict) ; aucun module déplacé ; aucune constante externe changée ni présente d'un seul côté. Le nombre de déclarations dépendant de `Classical.choice` (2 768) et les quinze origines sont ceux de la comparaison initiale.

Comparaison initiale (`S` contre `T5`, tâche 0), lignes de synthèse :

```
constants: base 80989, head 94969; declarations Ern.*: base 15017, head 28997
N: 13980 (not auxiliary: 7633)
M: 0 (not auxiliary: 0)
Mt: 0 (not auxiliary: 0)
A: 0 (not auxiliary: 0)
U: 15017 (not auxiliary: 9701)
R: 0 (not auxiliary: 0)
U identical up to bound names or binder annotations only: 0
declarations whose module changed: 0
external constants: changed 0, only in head 0, only in base 0
axiom constants present in the head environment: #[isScalarObj, lcAny, lcCast, lcErased, lcProof, lcUnreachable, lcVoid, propext, sorryAx, Classical.choice, Quot.lcInv, Quot.sound]
N, M, A with an axiom outside the allowed set: 0 #[]
N, M, A using an external carrier directly: 0 #[]
N, M, A where the two axiom computations disagree: 0 #[]
N, M, A depending on Classical.choice: 2768
origins (U declarations carrying Classical.choice, used directly by N, M, A): 15 (not auxiliary: 15)
```

### 3.2 Contrôle direct du delta depuis `T5`

Même script, base égale à la copie construite de `T5` (`~/Downloads/spec3-b5-work/T5/formal`), tête égale à la tête de code. Sortie non livrée (`~/Downloads/spec3-b5-work/logs/delta-T5.tsv`). Code de sortie 0, durée 27 s. Lignes de synthèse, telles quelles :

```
constants: base 94969, head 96921; declarations Ern.*: base 28997, head 30949
N: 1952 (not auxiliary: 1149)
M: 0 (not auxiliary: 0)
Mt: 0 (not auxiliary: 0)
A: 0 (not auxiliary: 0)
U: 28997 (not auxiliary: 17334)
R: 0 (not auxiliary: 0)
U identical up to bound names or binder annotations only: 0
declarations whose module changed: 0
external constants: changed 0, only in head 0, only in base 0
axiom constants present in the head environment: #[isScalarObj, lcAny, lcCast, lcErased, lcProof, lcUnreachable, lcVoid, propext, sorryAx, Classical.choice, Quot.lcInv, Quot.sound]
N, M, A with an axiom outside the allowed set: 0 #[]
N, M, A using an external carrier directly: 0 #[]
N, M, A where the two axiom computations disagree: 0 #[]
N, M, A depending on Classical.choice: 0
origins (U declarations carrying Classical.choice, used directly by N, M, A): 0 (not auxiliary: 0)
```

Attendu : U égal à 28 997, M, Mt, A et R vides, aucune constante externe différente. Obtenu : conforme. Les 1 952 déclarations N sont toutes attribuées à un module `Ern.ControlFlow.B5.*` (commande : `awk -F'\t' '$1=="N" && $3 !~ /^Ern\.ControlFlow\.B5\./' delta-T5.tsv | wc -l` rend 0). 181 d'entre elles portent un nom hors de l'espace `Ern.ControlFlow.B5` ; ce sont des auxiliaires engendrés à la demande dans un module B5 sur des constantes d'autres espaces : lemmes d'équation (`Ern.ControlFlow.B4.KOp.auths.eq_1`, `Ern.ControlFlow.B4.installs.eq_def`, …), `splitter` de filtrages, et `Ern.Corpus.final.congr_simp`. Aucune ne dépend de `Classical.choice`.

### 3.3 Origines de `Classical.choice`

Aucune déclaration nouvelle d'un module B5 ne dépend de `Classical.choice` : le contrôle direct du delta compte 0 déclaration N avec `Classical.choice` et 0 origine. Les 2 768 déclarations et les quinze origines de la comparaison cumulative sont celles de la livraison précédente, toutes dans `Ern.ConcurrencyModel` :

```
origin	Ern.ConcurrencyModel.acquire_classes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.loss_marker_modify	Ern.ConcurrencyModel.LossMarker
origin	Ern.ConcurrencyModel.newMutex_outcomes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.no_race	Ern.ConcurrencyModel.SafeTrace
origin	Ern.ConcurrencyModel.pair_confined	Ern.ConcurrencyModel.SafeTrace
origin	Ern.ConcurrencyModel.pair_exclusive	Ern.ConcurrencyModel.SafeTrace
origin	Ern.ConcurrencyModel.requests_have_outcome	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.resetLock_outcomes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.unlock_outcomes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.witness_s8_twin	Ern.ConcurrencyModel.WitnessSafeShared
origin	Ern.ConcurrencyModel.Events.instDecidableRelFinMoToGraph	Ern.ConcurrencyModel.EventDecide
origin	Ern.ConcurrencyModel.Events.instDecidableRelFinRfToGraph	Ern.ConcurrencyModel.EventDecide
origin	Ern.ConcurrencyModel.Events.Graph.instDecidableConflictOfDecidableEq	Ern.ConcurrencyModel.EventDecide
origin	Ern.ConcurrencyModel.Events.Graph.instDecidableEventConsistent	Ern.ConcurrencyModel.EventDecide
origin	Ern.ConcurrencyModel.Events.Graph.instDecidableRelHB	Ern.ConcurrencyModel.EventDecide
```

Aucune origine nouvelle. Contrôle supplémentaire hors dépôt (`provall.lean`) : sur les 1 771 constantes des modules B5 (auxiliaires compris), 0 dépend de `Classical.choice`.

### 3.4 Axiomes des théorèmes nouveaux

`collectAxioms` sur chacun des 158 théorèmes écrits A546–A703 (outil hors dépôt) : 120 dépendent de `[propext, Quot.sound]`, 35 de `[propext]`, 3 d'aucun axiome. Aucun ne dépend de `Classical.choice` ni d'un autre axiome.

| Id | Module | Théorème | Axiomes |
|---|---|---|---|
| A546 | `Release` | `releaseEff_frame` | `[propext, Quot.sound]` |
| A547 | `Release` | `release_get_ne` | `[propext]` |
| A548 | `Release` | `frameHeld_release` | `[propext]` |
| A549 | `Release` | `releasePre_after_frame` | `[propext, Quot.sound]` |
| A550 | `Release` | `release_comm_frame` | `[propext, Quot.sound]` |
| A551 | `Release` | `release_commute_frame_held` | `[propext, Quot.sound]` |
| A552 | `Release` | `releaseStep_commute_frame_held` | `[propext, Quot.sound]` |
| A553 | `Release` | `release_list_keeps` | `[propext, Quot.sound]` |
| A554 | `Release` | `release_run_of` | `[propext, Quot.sound]` |
| A555 | `Release` | `release_list_run` | `[propext, Quot.sound]` |
| A556 | `Release` | `release_list_reverse` | `[propext, Quot.sound]` |
| A557 | `Release` | `releaseAll_perm` | `[propext, Quot.sound]` |
| A558 | `Release` | `release_list_perm` | `[propext, Quot.sound]` |
| A559 | `WitnessBase` | `W.frameHeld_of_B` | `[propext]` |
| A560 | `WitnessBase` | `W.not_frameHeld_of_B` | `[propext]` |
| A561 | `WitnessBase` | `W.releasable_of_B` | `[propext, Quot.sound]` |
| A562 | `WitnessBase` | `W.of_kst` | `[propext, Quot.sound]` |
| A563 | `ReleaseWitnesses` | `W.release_order_is_not_observable_between_sibling_reservations` | `[propext, Quot.sound]` |
| A564 | `ReleaseWitnesses` | `W.release_of_a_place_held_authority_does_not_commute` | `[propext, Quot.sound]` |
| A565 | `ReleaseWitnesses` | `W.holder_hypothesis_cannot_be_lifted_for_one_authority` | `[propext, Quot.sound]` |
| A566 | `ReleaseWitnesses` | `W.three_reservations_over_a_common_leaf` | `[propext, Quot.sound]` |
| A567 | `ReleaseWitnesses` | `W.three_reservations_over_common_and_disjoint_leaves` | `[propext, Quot.sound]` |
| A568 | `ReleaseWitnesses` | `W.three_reservations_over_disjoint_leaves` | `[propext, Quot.sound]` |
| A569 | `ReleaseWitnesses` | `W.three_reservations_reverse_and_permutations` | `[propext, Quot.sound]` |
| A570 | `ReleaseWitnesses` | `W.release_of_a_reservation_with_a_live_derivative_is_rejected` | `[propext, Quot.sound]` |
| A571 | `Persist` | `anchorsExist_init` | `[propext, Quot.sound]` |
| A572 | `Persist` | `length_le_of_append` | `[propext, Quot.sound]` |
| A573 | `Persist` | `anchorsExist_step` | `[propext, Quot.sound]` |
| A574 | `Persist` | `due_of_same` | `[propext]` |
| A575 | `Persist` | `noDesc_extend` | `[propext, Quot.sound]` |
| A576 | `Persist` | `due_acquire` | `[propext, Quot.sound]` |
| A577 | `Persist` | `due_not_freed` | `[propext, Quot.sound]` |
| A578 | `Persist` | `due_step` | `[propext, Quot.sound]` |
| A579 | `Persist` | `step_F` | `[propext, Quot.sound]` |
| A580 | `Persist` | `due_run` | `[propext, Quot.sound]` |
| A581 | `Persist` | `due_releasePre` | `[propext, Quot.sound]` |
| A582 | `Persist` | `due_release_list` | `[propext, Quot.sound]` |
| A583 | `Persist` | `due_not_anchor` | `[propext]` |
| A584 | `PlanKernel` | `breaks_desig` | `[propext]` |
| A585 | `PlanKernel` | `not_breaks` | `[propext, Quot.sound]` |
| A586 | `PlanKernel` | `depth_kop_cons` | `[propext]` |
| A587 | `PlanKernel` | `depth_append` | `[propext]` |
| A588 | `PlanKernel` | `dueOK_pre` | `[propext]` |
| A589 | `PlanKernel` | `dueOK_end` | `[propext, Quot.sound]` |
| A590 | `PlanKernel` | `desigFrom_at` | `[propext, Quot.sound]` |
| A591 | `PlanKernel` | `plan_persist` | `[propext, Quot.sound]` |
| A592 | `PlanKernel` | `plan_release_at_end` | `[propext, Quot.sound]` |
| A593 | `PlanKernel` | `plan_release_list` | `[propext, Quot.sound]` |
| A594 | `DesigWitnesses` | `W.anchor_on_a_reservation_blocks_its_release` | `[propext, Quot.sound]` |
| A595 | `DesigWitnesses` | `W.parameter_derived_from_a_reservation_reanchors_on_it` | `[propext, Quot.sound]` |
| A596 | `DesigWitnesses` | `W.designation_through_the_root_gives_an_accepted_edge` | `[propext, Quot.sound]` |
| A597 | `DesigWitnesses` | `W.designation_through_a_live_reservation_is_elaborated_and_blocks_the_withdrawal` | `[propext, Quot.sound]` |
| A598 | `DesigWitnesses` | `W.discipline_admits_the_root_edge_and_refuses_the_reservation_edge` | `[propext, Quot.sound]` |
| A599 | `DesigWitnesses` | `W.reservation_on_a_route_is_refused_by_the_discipline_only` | `[propext, Quot.sound]` |
| A600 | `DesigWitnesses` | `W.reservation_as_o5_anchor_is_refused_by_the_discipline` | `[propext, Quot.sound]` |
| A601 | `DesigWitnesses` | `W.stored_reservation_is_refused_by_the_discipline` | `[propext, Quot.sound]` |
| A602 | `DesigWitnesses` | `W.omitted_witness_is_caught_by_the_correspondence_check` | `[propext, Quot.sound]` |
| A603 | `DesigWitnesses` | `W.equal_place_and_authority_numbers_are_no_designation` | `[propext, Quot.sound]` |
| A604 | `DesigWitnesses` | `W.raw_nested_is_refused_by_the_discipline` | `[propext, Quot.sound]` |
| A605 | `DesigWitnesses` | `W.yielded_observation_is_reused_in_its_callee` | `[propext, Quot.sound]` |
| A606 | `DesigWitnesses` | `W.due_point_of_the_two_edges` | `[propext, Quot.sound]` |
| A607 | `ResvLink` | `due_resvRun` | `[propext, Quot.sound]` |
| A608 | `ResvLink` | `plan_resv` | `[propext, Quot.sound]` |
| A609 | `Withdrawal` | `anchorsExist_reachable` | `[propext, Quot.sound]` |
| A610 | `Withdrawal` | `ARun.orun` | `[propext, Quot.sound]` |
| A611 | `Withdrawal` | `ARun.split` | `[propext, Quot.sound]` |
| A612 | `Withdrawal` | `inv_run` | `[propext, Quot.sound]` |
| A613 | `Withdrawal` | `depth_shift` | `[propext, Quot.sound]` |
| A614 | `Withdrawal` | `frames_run` | `[propext, Quot.sound]` |
| A615 | `Withdrawal` | `mem_dueKeys` | `[propext, Quot.sound]` |
| A616 | `Withdrawal` | `dueKeys_sublist` | `[propext]` |
| A617 | `Withdrawal` | `acquisitions_append` | `[propext]` |
| A618 | `Withdrawal` | `disciplined_due_release` | `[propext, Quot.sound]` |
| A619 | `EdgeInstance` | `W.lstep_kop` | `[propext, Quot.sound]` |
| A620 | `EdgeInstance` | `W.arun_of` | `[propext, Quot.sound]` |
| A621 | `EdgeInstance` | `W.reach_pre` | `[propext, Quot.sound]` |
| A622 | `EdgeInstance` | `W.root_edge_facts` | `[propext, Quot.sound]` |
| A623 | `EdgeInstance` | `W.root_edge_due_release` | `[propext, Quot.sound]` |
| A624 | `EdgePlan` | `edgePre_append` | `[propext]` |
| A625 | `EdgePlan` | `edge_withdrawals_run` | `[propext, Quot.sound]` |
| A626 | `EdgeWitnesses` | `W.delivered_error_edge` | `[propext, Quot.sound]` |
| A627 | `EdgeWitnesses` | `W.e1_facts` | `[propext, Quot.sound]` |
| A628 | `EdgeWitnesses` | `W.reach_hTop` | `[propext, Quot.sound]` |
| A629 | `EdgeWitnesses` | `W.delivered_error_edge_withdrawals_run` | `[propext, Quot.sound]` |
| A630 | `EdgeWitnesses` | `W.early_withdrawal_is_kernel_accepted_and_refused` | `[propext, Quot.sound]` |
| A631 | `EdgeWitnesses` | `W.cut_prefix_is_not_the_edge` | `[propext, Quot.sound]` |
| A632 | `EdgeWitnesses` | `W.edge_without_due_reservation` | `[propext, Quot.sound]` |
| A633 | `EdgeWitnesses` | `W.locally_handled_error_keeps_the_enclosing_reservations` | `[propext, Quot.sound]` |
| A634 | `EdgeWitnesses` | `W.discriminated_container_contrasts` | `[propext, Quot.sound]` |
| A635 | `EdgeWitnesses` | `W.delivered_error_leaves_only_the_reservation_and_the_delivered_value` | `[propext, Quot.sound]` |
| A636 | `EdgeWitnesses` | `W.delivered_error_is_anchored_on_the_source_not_on_a_reservation` | `[propext, Quot.sound]` |
| A637 | `TryMatch` | `try_is_its_reference_match` | `[propext, Quot.sound]` |
| A638 | `TryWitnesses` | `W.injection_resolution` | `[propext]` |
| A639 | `TryWitnesses` | `W.try_site_is_the_edge` | `[propext]` |
| A640 | `TryWitnesses` | `W.direct_injection_construction` | `[propext, Quot.sound]` |
| A641 | `TryWitnesses` | `W.payload_identity_reaches_the_transfer_checks` | `[propext, Quot.sound]` |
| A642 | `TryWitnesses` | `W.stored_authority_follows_the_extracted_payload` | `[propext, Quot.sound]` |
| A643 | `TryWitnesses` | `W.observation_is_not_extraction` | `[propext, Quot.sound]` |
| A644 | `Aggregate` | `litPhase1_enter` | `[propext]` |
| A645 | `Aggregate` | `filter_map_none` | `[propext]` |
| A646 | `Aggregate` | `literal_creates_no_entry` | `[propext]` |
| A647 | `AggregateWitnesses` | `W.failed_operand_leaves_the_direct_source` | `[propext, Quot.sound]` |
| A648 | `AggregateWitnesses` | `W.nested_move_consumed_the_source` | `[propext, Quot.sound]` |
| A649 | `AggregateWitnesses` | `W.reservation_refuses_modification_admits_observation` | `[propext, Quot.sound]` |
| A650 | `AggregateWitnesses` | `W.two_direct_moves_of_one_source` | `[propext, Quot.sound]` |
| A651 | `AggregateWitnesses` | `W.anonymous_duty_value_is_refused` | `[propext, Quot.sound]` |
| A652 | `AggregateWitnesses` | `W.interrupted_replacement_keeps_the_effects_of_f` | `[propext, Quot.sound]` |
| A653 | `Closure` | `selection_table` | `[]` |
| A654 | `Closure` | `occs_sel` | `[propext]` |
| A655 | `Closure` | `selectActs_occ` | `[propext]` |
| A656 | `Closure` | `occs_ge` | `[propext]` |
| A657 | `Closure` | `occs_nodup` | `[propext]` |
| A658 | `Closure` | `selOcc_nodup` | `[propext]` |
| A659 | `Closure` | `ordinary_closing_step` | `[propext]` |
| A660 | `Closure` | `error_closing_step` | `[propext]` |
| A661 | `Closure` | `closure_under_reason` | `[propext, Quot.sound]` |
| A662 | `Closure` | `error_exit_path_run` | `[propext, Quot.sound]` |
| A663 | `Closure` | `ordinary_completion_run` | `[propext, Quot.sound]` |
| A664 | `ClosureWitnesses` | `W.trap_in_the_second_action` | `[propext, Quot.sound]` |
| A665 | `ClosureWitnesses` | `W.waiting_preserves_the_cursor` | `[propext, Quot.sound]` |
| A666 | `ClosureWitnesses` | `W.nested_occurrences_belong_to_their_activation` | `[propext, Quot.sound]` |
| A667 | `ClosureWitnesses` | `W.partial_registration` | `[propext, Quot.sound]` |
| A668 | `ClosureWitnesses` | `W.reason_of_the_prepared_alternative` | `[propext]` |
| A669 | `ClosureWitnesses` | `W.inner_block_closes_before_the_error_return` | `[propext, Quot.sound]` |
| A670 | `ClosureWitnesses` | `W.request_during_closure_changes_nothing` | `[propext, Quot.sound]` |
| A671 | `ClosureWitnesses` | `W.cfg1_starts` | `[propext, Quot.sound]` |
| A672 | `ClosureWitnesses` | `W.closure_under_reason_instance` | `[propext, Quot.sound]` |
| A673 | `ClosureWitnesses` | `W.corrupted_discriminant_is_refused` | `[propext, Quot.sound]` |
| A674 | `Formation` | `t2_bind` | `[propext]` |
| A675 | `Formation` | `t2_defer_recov` | `[propext]` |
| A676 | `FormationWitnesses` | `W.t2_twins` | `[propext]` |
| A677 | `FormationWitnesses` | `W.try_escaping_an_action_is_ill_formed` | `[propext]` |
| A678 | `FormationWitnesses` | `W.duty_binding_passes_t2_and_fails_at_the_boundary` | `[propext, Quot.sound]` |
| A679 | `FormationWitnesses` | `W.t1_instances` | `[]` |
| A680 | `FormationWitnesses` | `W.open_write_close` | `[propext, Quot.sound]` |
| A681 | `EndWitnesses` | `W.dependent_value_leaves_the_source_writable_stored_authority_does_not` | `[propext, Quot.sound]` |
| A682 | `EndWitnesses` | `W.reset_needs_the_end_of_the_block_and_of_its_dependents` | `[propext, Quot.sound]` |
| A683 | `EndWitnesses` | `W.surviving_dependent_error_against_autonomous_copy` | `[propext, Quot.sound]` |
| A684 | `EndWitnesses` | `W.skipped_action_keeps_its_preparation` | `[propext, Quot.sound]` |
| A685 | `EndWitnesses` | `W.unit_ends` | `[propext, Quot.sound]` |
| A686 | `EndWitnesses` | `W.each_dynamic_pin_needs_its_own_unpin` | `[propext, Quot.sound]` |
| A687 | `EndWitnesses` | `W.no_delivery_in_a_cut_prefix` | `[propext]` |
| A688 | `DestWitnesses` | `W.indirect_reach_of_the_destination` | `[propext, Quot.sound]` |
| A689 | `ExhaustWitnesses` | `W.physical_shortage_traps_before_entry` | `[propext, Quot.sound]` |
| A690 | `ExhaustWitnesses` | `W.explicit_failures_keep_the_input_state` | `[propext, Quot.sound]` |
| A691 | `Boundary` | `installs_phase` | `[propext, Quot.sound]` |
| A692 | `Boundary` | `elabEdge_tail` | `[]` |
| A693 | `Boundary` | `cc_late` | `[propext]` |
| A694 | `Boundary` | `cc_step_prep` | `[propext]` |
| A695 | `Boundary` | `cc_failure_exposes_nothing` | `[propext]` |
| A696 | `CompositeWitnesses` | `W.observed_cancellation_is_an_ordinary_error` | `[propext, Quot.sound]` |
| A697 | `CompositeWitnesses` | `W.composite_creation_cuts` | `[propext]` |
| A698 | `TermWitnesses` | `W.base_frame_never_exits_and_a_pinned_local_blocks_the_return` | `[propext, Quot.sound]` |
| A699 | `TermWitnesses` | `W.entry_returns_while_static_storage_stays_pinned` | `[propext, Quot.sound]` |
| A700 | `TermWitnesses` | `W.entry_returns_while_static_storage_stays_pinned_verdicts` | `[propext, Quot.sound]` |
| A701 | `TermWitnesses` | `W.unpin_needs_external_done` | `[propext, Quot.sound]` |
| A702 | `TermWitnesses` | `W.dependency_on_a_dying_local_is_refused` | `[propext, Quot.sound]` |
| A703 | `TermWitnesses` | `W.entry_final_status` | `[propext, Quot.sound]` |

### 3.5 Décomptes

Commande :

```
awk -F'\t' '$1=="N" && $3 ~ /^Ern\.ControlFlow\.B5\./ {print $4, $5}' ~/Downloads/spec3-b5.exactdiff.tsv | sort | uniq -c
```

Sortie :

```
   1 ctor aux
  84 ctor user
 328 def aux
 650 def user
  36 induct user
  38 rec user
 474 thm aux
 341 thm user
```

| Décompte | Nombre |
|---|---|
| Déclarations nouvelles des modules B5, auxiliaires compris | 1 952 |
| Définitions numérotées E533–E754 (`def`, `abbrev`, `structure`, `inductive`, `instance` écrits) | 222 |
| Théorèmes écrits A546–A703 | 158 |
| Déclarations de théorème totales (`thm`, utilisateur 341 et auxiliaires 474) | 815 |
| Théorèmes engendrés non auxiliaires (`sizeOf_spec` 71, `inj` 39, `injEq` 39, `eq_def` 13, lemmes `eq_n` 5, `ofNat_ctorIdx` 5, `brecOn` 3, projections de structures 7, `congr_simp` 1) | 183 |
| Auxiliaires (`aux` : définitions 328, théorèmes 474, constructeur 1) | 803 |
| Instances engendrées par `deriving DecidableEq, Repr`, non numérotées | 42 |

Les théorèmes écrits sont comptés sur les sources (mot-clé `theorem` en tête de ligne) et chacun est retrouvé dans l'environnement ; les théorèmes engendrés non auxiliaires sont la différence entre les `thm user` de la sortie et cette liste.

## 4. Décisions de lecture

Chaque choix que le brief ne fixait pas, avec la lecture retenue et ce qu'elle exclut.

1. **Résultat discriminé.** Une place conteneur à deux feuilles : la feuille de discriminant et un emplacement de charge commun aux deux alternatives (hypothèse locale de formalisation, déclarée dans les docstrings d'`EdgeWitnesses` et de `TryMatch`). La livraison est un seul O4 du conteneur entier de `P` vers `D`. Exclut : charges de formes différentes, représentations de Spec 8, niches.
2. **Valeur du discriminant.** Le raccordement au modèle de contenus du bloc B1 n'est pas fait. L'alternative livrée est une donnée du contrat de l'appelé par issue ; la lecture reste un O9 compté dans le plan (`Tag.discr`). La branche prise est celle du sous-plan exécuté : l'élaboration de l'arête d'erreur ne s'emploie qu'avec un appelé qui livre l'erreur. Exclut : toute conclusion sur la valeur lue.
3. **Réservation.** Un O1 `Observe` annoté `acquire r`, indexé par `RKey` (instance de protocole, activation propriétaire, occurrence d'opérande, identité fraîche). Les rôles sont produits par l'élaboration et lus tels quels par `desigDisc` : un O1 annoté `other` n'est pas une réservation pour ce contrôle.
4. **Ce que `Due` exige.** Active, mode propre `Observe`, dérivée, tenue par sa frame créatrice, frame sur la pile, aucune autorité ne l'a dans sa chaîne d'origine (aucun descendant, actif ou non) et aucune place ne l'a parmi ses ancres. C'est plus fort que `ReleasePre` (aucun descendant actif) : B5.5.2 interdit qu'une réservation due fournisse une autre autorité, donc toute dérivation depuis elle est une désignation. Exclut : rien de ce que la discipline admet.
5. **Pas qui rompent une réservation** (`Breaks`) : dérivation ou partage depuis elle, son O3, un O5 ancré sur elle, sa cession à une frame imbriquée, son stockage par O8. Un pas noyau qui rompt une réservation la désigne dans le plan (A584).
6. **Invariant auxiliaire `AnchorsExist`.** Toute ancre de toute place est une autorité existante. Ce n'est pas une clause de S1 §57 ; il est établi à l'état initial et préservé par tout pas accepté (A571, A573), donc vrai sur tout état atteignable (A609). Il figure en prémisse des énoncés généraux à côté de `KInv` et `HeldAnchored`.
7. **Ordre de l'arête.** `edgeOrder` est un contrôle booléen écrit séparément de l'élaborateur `elabEdge`. Il ne représente pas l'imbrication des protocoles : l'ordre inverse d'acquisition coïncide avec « du plus intérieur au plus extérieur » quand les protocoles ouverts sont imbriqués, ce qui vaut pour les protocoles d'opérandes d'une activation.
8. **Renommage de C2.** Les identités fraîches du fragment sont celles de l'évaluation de `e` et du contexte de retour, données communes aux deux élaborations ; la liaison de la charge désigne sa partie, sans place fraîche. Le renommage cohérent de B5.3.1 est donc l'identité. Exclut : des élaborations qui créeraient des places fraîches différentes.
9. **Devoir de terminaison.** Faute d'instance de `TermContract`/`EndOK` (B2.3.2) sur l'interface du noyau et d'`EndAdmissible` exploitable, un devoir actif est représenté par un pin dynamique (O15) : il bloque la sortie et la fin d'usage tant qu'il n'est pas retiré par O16 attesté. C'est un mandataire, pas un modèle des devoirs.
10. **Contrats de test.** `KB` reste tel quel. Deux contrats posés à côté, dans les modules de témoins : `kX` (dans `ExhaustWitnesses`, `KB` avec `Satisfiable` faux, pour qu'O14 échoue) et `KN` (dans `TermWitnesses`, `KB` avec `done := []`). Sous `kB`, O14 n'échoue jamais : `Satisfiable` y est toujours vrai.
11. **Porteur de taille nulle.** Le noyau n'a pas d'unité de taille nulle (un `alloc` de forme vide est rejeté). Lecture représentée : la dérivation d'empreinte vide (`enter`, `derive 0 [] observe`, `endUse 0`, accepté (3)), dans `unit_ends` (A685). Exclut : une place de taille nulle au sens de Spec 4.
12. **Pénurie physique de pile.** Une branche abstraite `chk` du site d'appel, sur la machine jouet du bloc B2, qui précède l'appel et finit en `trap` (`callSite`, `physical`). Le compteur logique de profondeur est l'autre branche, qui rend une erreur ordinaire (`depthLimit`).
13. **Création composite.** Le candidat de référence de B5.8.2 est un automate sur des événements abstraits (`CEv`, `CPh`, `ccStep`). Il ne représente ni C5 ni l'ordre des événements de S2 (bloc B7).
14. **Annulation observée.** Une erreur déclarée du canal ordinaire : sa propagation emploie le retour d'erreur `errRet`, dont la classe est celle que `retReason` sélectionne. La demande pendant une fermeture est le pas d'un autre contexte sur la machine jouet.
15. **Requête non activable** (B5.1.2, demandé par C1). Instanciée sur la machine du bloc B2 par un contexte en attente (`waiting_preserves_the_cursor`, A665) : aucune fermeture nouvelle, le curseur est conservé. Le fragment séquentiel du noyau n'a pas de requête non activable.
16. **Positions de T2.** Chaque élément d'un corps (bloc, sujet de `is`, corps d'appel) est une position d'instruction (`t2S`) ; la valeur rendue d'un bloc et les bras d'un `match` sont des positions de valeur (`t2O`, `t2L`) ; une liaison admet tout type extérieur ; le sujet d'un `is` est admis ; un appel remet à faux l'indicateur « dans une action ».
17. **Sélection du motif.** `retReason` lit l'alternative extérieure une fois. L'accord entre une variable contenant `Err(e)` et le constructeur direct vaut par définition de `Src.val` ; il n'est pas un résultat.
18. **Répartition de B5-T19 et B5-T20** : B5-T19 couvre les fins conjointes et partielles et l'O5 distant ; B5-T20 couvre le contenu suivi non vide et l'absence de contact après la mort effective.
19. **Numérotation.** Modules rangés par lot, puis déclarations dans l'ordre du fichier. `WitnessBase` est rangé au lot A, où il apparaît ; `DestWitnesses` au lot D (D3, B5-T08), bien qu'il ait été commité en dernier ; `EdgeInstance` au lot B (application de B4) ; `EdgePlan` au lot C.
20. **Statut d'une obligation sans théorème.** B1 (définition) et F2 (bilan) reçoivent `proved` quand ce que l'obligation demande est livré en entier ; A3 reçoit `partial` parce que la préservation des contrats d'abstraction reste `open`.
21. **Constituants de `ScopeClosed`.** Aucun n'est posé comme prémisse. Ceux qui ne sont pas dérivés restent `open` avec leur receveur (section 6.1, F1).

## 5. Définitions E533 et suivantes

### 5.1 Décisions de représentation

- **Plans annotés.** `AStep` (E564) enveloppe un pas de plan du bloc B4 (`PStep Nat`) avec un rôle (`Role` : acquisition, fin propre, autre) et une étiquette d'arête (`Tag` : `plain`, `discr`, `extract`, `prepare`, `close`, `deliver`). `AStep.erase` rend le plan du bloc B4 ; `kop` rend l'opération noyau qu'un pas de plan désigne.
- **Modèle de discriminant.** Voir les décisions 1 et 2. Ce que le noyau exécute : un O9 de la feuille de discriminant, des O4 de feuilles de charge, un O10 qui écrit la feuille de discriminant de `P`, un O4 du conteneur entier. Ce que le modèle pose : la valeur lue, et le fait que l'alternative préparée dans `P` soit celle de l'erreur. `prepStable` contrôle seulement qu'aucun pas après la fin de l'arête n'écrit une feuille de discriminant de `P`.
- **Machine de fermeture.** Aucune machine nouvelle : la machine structurée du bloc B2 (`SStep`, `SRun`, `TRun`) telle quelle. Les deux motifs se projettent sur ses deux classes (`Reason.cls`). Les occurrences sont numérotées dans une activation (`occs`) ; l'identité fantôme de l'activation distingue les activations.
- **T2 et T1.** `Tm` est un fragment de termes à type extérieur résolu (`OTy` : `plain` ou `recov`). `t2` est un contrôle booléen mutuellement récursif (`t2`, `t2L`, `t2S`, `t2O`). T1 est une relation booléenne entre les devoirs du receveur consommé et les alternatives de retour (`t1`, `t1Alt`, `discharges`).
- **Injection.** `Domain`, `Variant`, `Inj`, `resolveInj` : données sémantiques, sans syntaxe ; la graphie `@inject` n'apparaît nulle part.
- **Automate de création composite.** Voir la décision 13.

### 5.2 Prémisses nommées et leur témoin d'habitation

| Prémisse | Énoncés | Témoin d'habitation non trivial |
|---|---|---|
| `KInv s`, `HeldAnchored s` | A580, A591, A592, A607, A608, A612, A618, A625 | états atteints `st pre` et `st hTop`, atteignables (A621, A628), par `reachable_inv` |
| `AnchorsExist s` | mêmes énoncés | `anchorsExist_reachable` (A609) sur les mêmes états |
| `DDSound k` | mêmes énoncés | `KD.ddSound` pour `kB` (S) |
| `Due s a f` | A580–A583, A607 | établi par `due_acquire` (A576) ; `Due t 4 1` sur l'arête par la racine (A623), `Due t a 2` pour `a ∈ [9, 8, 7]` sur l'arête d'erreur livrée (A629) |
| `ORun`, `ARun` | A580, A591, A592, A607, A608, A618, A625 | `arun_of` (A620) ; runs exhibés dans A623 et A629 |
| `dueOK r 0 (pre ++ more)`, `desigDisc p` | A588–A593, A608, A618, A625 | plan annoté de l'arête par la racine (A622), arête d'erreur livrée `elabEdge e1` (A626) ; les deux portent au moins une réservation |
| `edgeOrder p` | A625 | `elabEdge e1` (A626) : trois réservations dues dans deux protocoles imbriqués |
| `Depth 0 (kops …) = some 0` | A618, A625 | A622, A627 |
| `ReleasableList s l` | A553–A556, A558 | les trois listes de trois réservations (A566–A569) par `releasable_of_B` |
| `FrameHeld`, `ReleasePre` de deux autorités distinctes | A549–A552 | `release_order_is_not_observable_between_sibling_reservations` (A563) |
| `SConfig.StartsWf`, `SRun`, item de fermeture `closing kd (selectActs r.cls acts) res ι` | A661 | `closure_under_reason_instance` (A672) : l'unité de `pMixed` fermée sous `Ordinary`, occurrences sélectionnées numérotées `[0, 2]` |
| prémisses d'`error_exit_path_run` et d'`ordinary_completion_run` | A662, A663 | celles de `exit_path_run` et `completion_path_run` du bloc B2 ; aucun témoin Lean de B5 n'applique A662 ni A663 |
| `B4.installs … = some ins` | A691 | non exhibé dans B5 |
| `ccRun p tr = some failed` depuis `prep` ou `admitted` | A693, A695 | lignes d'échec de `composite_creation_cuts` (A697) |

### 5.3 Clauses gelées que chaque contrôle ne représente pas

Chaque contrôle le dit dans sa docstring ; résumé :

| Contrôle | Non représenté |
|---|---|
| `desigDisc`, `dueOK`, `desigFrom`, `stepDesig` | persistance (une conclusion, A580), O5 distants, ancres indirectes survivant à une sortie imbriquée (S1 §73.4), S1 §62.5, atteinte par un programme source (B5.5.2 [O]) ; rôles pris tels quels |
| `witMatch`, `witMatchAll` | route et empreinte du témoin comparées à la chaîne d'exercice réelle du noyau |
| `edgeOrder` | imbrication des protocoles ; que la lecture, l'extraction et la préparation portent sur le conteneur livré et sur `P` ; actions de B5.6 ; interférence et isolation de `D` (B5.3.3 [O]) ; S1 §62.5 ; atteinte par un programme source |
| `dispositionOK` | ce qu'est un devoir et la légalité d'une action d'erreur (Specs 4, 8) ; copies, captures, constructions imbriquées partielles |
| `resolveInj` | types et formes de Specs 4 et 8 ; syntaxe de la déclaration |
| `t2` | typage ordinaire et contrôles de ressources, qui s'appliquent encore ; contextes d'argument et d'initialiseur de champ autres que par `bind` ; P05 et `EndAdmissible` ; atteignabilité d'un filtre `errdefer`, sévérité des diagnostics ; transferts de B2.7.3 autres que le retour d'un `try` |
| `t1` | droits réels de la ressource résiduelle ; types ; réemploi de l'ancien receveur par l'appelant |
| `retReason` | types et canaux ; lecture physique du tag et son raffinement (B5.1.3) ; constructions autres que les deux sources |
| `prepStable` | valeur du discriminant ; écritures par d'autres contextes |
| `destReserved` | atteinte de `D` par une autorité qui n'est pas nommée dans le pas ; interférence |
| `statusClean` | valeur administrative du statut, son type et ses adaptateurs ; places à plusieurs feuilles ; P30 |
| `ccStep`, `ccRun` | C5 et ses contrôles, exception de destination, publication et ordre des événements de S2 (B5.8.2 [O], bloc B7) ; effets des événements d'argument |

### 5.4 Table des identifiants

Les numéros suivent l'ordre des lots. Chaque module est rangé au lot de son objet principal (décision 19), puis ses déclarations sont numérotées dans l'ordre du fichier. Le lot F n'a pas de module.

| Lot | Modules, dans l'ordre |
|---|---|
| A | `Release`, `WitnessBase`, `ReleaseWitnesses` |
| B | `Persist`, `Discipline`, `PlanKernel`, `DesigWitnesses`, `ResvLink`, `Withdrawal`, `EdgeInstance` |
| C | `EdgePlan`, `EdgeWitnesses`, `TryMatch`, `TryWitnesses`, `Aggregate`, `AggregateWitnesses` |
| D | `Closure`, `ReasonSel`, `ClosureWitnesses`, `Formation`, `FormationWitnesses`, `EndWitnesses`, `DestWitnesses` |
| E | `ExhaustWitnesses`, `Boundary`, `CompositeWitnesses`, `TermWitnesses` |

| Id | Lot | Module | Sorte | Nom |
|---|---|---|---|---|
| A546 | A | `Release` | thm | `releaseEff_frame` |
| A547 | A | `Release` | thm | `release_get_ne` |
| E533 | A | `Release` | def | `FrameHeld` |
| A548 | A | `Release` | thm | `frameHeld_release` |
| A549 | A | `Release` | thm | `releasePre_after_frame` |
| A550 | A | `Release` | thm | `release_comm_frame` |
| A551 | A | `Release` | thm | `release_commute_frame_held` |
| A552 | A | `Release` | thm | `releaseStep_commute_frame_held` |
| E534 | A | `Release` | inductive | `ReleaseRun` |
| E535 | A | `Release` | def | `releaseAll` |
| E536 | A | `Release` | structure | `ReleasableList` |
| A553 | A | `Release` | thm | `release_list_keeps` |
| A554 | A | `Release` | thm | `release_run_of` |
| A555 | A | `Release` | thm | `release_list_run` |
| A556 | A | `Release` | thm | `release_list_reverse` |
| A557 | A | `Release` | thm | `releaseAll_perm` |
| A558 | A | `Release` | thm | `release_list_perm` |
| E537 | A | `WitnessBase` | def | `W.kst` |
| E538 | A | `WitnessBase` | def | `W.act` |
| E539 | A | `WitnessBase` | def | `W.acts` |
| E540 | A | `WitnessBase` | def | `W.ini` |
| E541 | A | `WitnessBase` | def | `W.inis` |
| E542 | A | `WitnessBase` | def | `W.dep` |
| E543 | A | `WitnessBase` | def | `W.hold` |
| E544 | A | `WitnessBase` | def | `W.pre` |
| E545 | A | `WitnessBase` | def | `W.frameHeldB` |
| A559 | A | `WitnessBase` | thm | `W.frameHeld_of_B` |
| A560 | A | `WitnessBase` | thm | `W.not_frameHeld_of_B` |
| E546 | A | `WitnessBase` | def | `W.releasableB` |
| A561 | A | `WitnessBase` | thm | `W.releasable_of_B` |
| A562 | A | `WitnessBase` | thm | `W.of_kst` |
| E547 | A | `ReleaseWitnesses` | def | `W.two` |
| E548 | A | `ReleaseWitnesses` | def | `W.same` |
| A563 | A | `ReleaseWitnesses` | thm | `W.release_order_is_not_observable_between_sibling_reservations` |
| E549 | A | `ReleaseWitnesses` | def | `W.held` |
| A564 | A | `ReleaseWitnesses` | thm | `W.release_of_a_place_held_authority_does_not_commute` |
| A565 | A | `ReleaseWitnesses` | thm | `W.holder_hypothesis_cannot_be_lifted_for_one_authority` |
| E550 | A | `ReleaseWitnesses` | def | `W.common3` |
| E551 | A | `ReleaseWitnesses` | def | `W.mixed3` |
| E552 | A | `ReleaseWitnesses` | def | `W.disjoint3` |
| E553 | A | `ReleaseWitnesses` | def | `W.orders3` |
| E554 | A | `ReleaseWitnesses` | def | `W.rels` |
| A566 | A | `ReleaseWitnesses` | thm | `W.three_reservations_over_a_common_leaf` |
| A567 | A | `ReleaseWitnesses` | thm | `W.three_reservations_over_common_and_disjoint_leaves` |
| A568 | A | `ReleaseWitnesses` | thm | `W.three_reservations_over_disjoint_leaves` |
| A569 | A | `ReleaseWitnesses` | thm | `W.three_reservations_reverse_and_permutations` |
| A570 | A | `ReleaseWitnesses` | thm | `W.release_of_a_reservation_with_a_live_derivative_is_rejected` |
| E555 | B | `Persist` | def | `AnchorsExist` |
| A571 | B | `Persist` | thm | `anchorsExist_init` |
| A572 | B | `Persist` | thm | `length_le_of_append` |
| A573 | B | `Persist` | thm | `anchorsExist_step` |
| E556 | B | `Persist` | structure | `Due` |
| E557 | B | `Persist` | def | `Breaks` |
| A574 | B | `Persist` | thm | `due_of_same` |
| A575 | B | `Persist` | thm | `noDesc_extend` |
| A576 | B | `Persist` | thm | `due_acquire` |
| A577 | B | `Persist` | thm | `due_not_freed` |
| A578 | B | `Persist` | thm | `due_step` |
| E558 | B | `Persist` | inductive | `ORun` |
| E559 | B | `Persist` | def | `Depth` |
| A579 | B | `Persist` | thm | `step_F` |
| A580 | B | `Persist` | thm | `due_run` |
| A581 | B | `Persist` | thm | `due_releasePre` |
| A582 | B | `Persist` | thm | `due_release_list` |
| A583 | B | `Persist` | thm | `due_not_anchor` |
| E560 | B | `Discipline` | structure | `RKey` |
| E561 | B | `Discipline` | inductive | `EndKind` |
| E562 | B | `Discipline` | inductive | `Role` |
| E563 | B | `Discipline` | inductive | `Tag` |
| E564 | B | `Discipline` | structure | `AStep` |
| E565 | B | `Discipline` | def | `AStep.erase` |
| E566 | B | `Discipline` | def | `stepDesig` |
| E567 | B | `Discipline` | def | `depthStep` |
| E568 | B | `Discipline` | def | `AStep.endsR` |
| E569 | B | `Discipline` | def | `AStep.endShape` |
| E570 | B | `Discipline` | def | `dueOK` |
| E571 | B | `Discipline` | def | `acquisitions` |
| E572 | B | `Discipline` | def | `desigFrom` |
| E573 | B | `Discipline` | def | `desigDisc` |
| E574 | B | `Discipline` | def | `rightAuths` |
| E575 | B | `Discipline` | def | `witMatch` |
| E576 | B | `Discipline` | def | `witMatchAll` |
| E577 | B | `PlanKernel` | def | `toMode` |
| E578 | B | `PlanKernel` | def | `kop` |
| E579 | B | `PlanKernel` | def | `kops` |
| A584 | B | `PlanKernel` | thm | `breaks_desig` |
| A585 | B | `PlanKernel` | thm | `not_breaks` |
| A586 | B | `PlanKernel` | thm | `depth_kop_cons` |
| A587 | B | `PlanKernel` | thm | `depth_append` |
| A588 | B | `PlanKernel` | thm | `dueOK_pre` |
| A589 | B | `PlanKernel` | thm | `dueOK_end` |
| A590 | B | `PlanKernel` | thm | `desigFrom_at` |
| A591 | B | `PlanKernel` | thm | `plan_persist` |
| A592 | B | `PlanKernel` | thm | `plan_release_at_end` |
| A593 | B | `PlanKernel` | thm | `plan_release_list` |
| E580 | B | `DesigWitnesses` | def | `W.ann` |
| E581 | B | `DesigWitnesses` | def | `W.kobs` |
| E582 | B | `DesigWitnesses` | def | `W.bs` |
| E583 | B | `DesigWitnesses` | def | `W.wn` |
| E584 | B | `DesigWitnesses` | def | `W.rx` |
| E585 | B | `DesigWitnesses` | def | `W.acqX` |
| E586 | B | `DesigWitnesses` | def | `W.wdX` |
| A594 | B | `DesigWitnesses` | thm | `W.anchor_on_a_reservation_blocks_its_release` |
| E587 | B | `DesigWitnesses` | def | `W.nested` |
| A595 | B | `DesigWitnesses` | thm | `W.parameter_derived_from_a_reservation_reanchors_on_it` |
| E588 | B | `DesigWitnesses` | def | `W.depCallee` |
| E589 | B | `DesigWitnesses` | def | `W.innerVia` |
| E590 | B | `DesigWitnesses` | def | `W.opsVia` |
| E591 | B | `DesigWitnesses` | def | `W.rawEdge` |
| E592 | B | `DesigWitnesses` | def | `W.edge` |
| A596 | B | `DesigWitnesses` | thm | `W.designation_through_the_root_gives_an_accepted_edge` |
| A597 | B | `DesigWitnesses` | thm | `W.designation_through_a_live_reservation_is_elaborated_and_blocks_the_withdrawal` |
| E593 | B | `DesigWitnesses` | def | `W.edgeRoles` |
| A598 | B | `DesigWitnesses` | thm | `W.discipline_admits_the_root_edge_and_refuses_the_reservation_edge` |
| E594 | B | `DesigWitnesses` | def | `W.routeCase` |
| A599 | B | `DesigWitnesses` | thm | `W.reservation_on_a_route_is_refused_by_the_discipline_only` |
| E595 | B | `DesigWitnesses` | def | `W.anchorCase` |
| A600 | B | `DesigWitnesses` | thm | `W.reservation_as_o5_anchor_is_refused_by_the_discipline` |
| E596 | B | `DesigWitnesses` | def | `W.storeCase` |
| E597 | B | `DesigWitnesses` | def | `W.storeTwin` |
| A601 | B | `DesigWitnesses` | thm | `W.stored_reservation_is_refused_by_the_discipline` |
| E598 | B | `DesigWitnesses` | def | `W.witCase` |
| A602 | B | `DesigWitnesses` | thm | `W.omitted_witness_is_caught_by_the_correspondence_check` |
| E599 | B | `DesigWitnesses` | def | `W.coinCase` |
| A603 | B | `DesigWitnesses` | thm | `W.equal_place_and_authority_numbers_are_no_designation` |
| E600 | B | `DesigWitnesses` | def | `W.nestedA` |
| A604 | B | `DesigWitnesses` | thm | `W.raw_nested_is_refused_by_the_discipline` |
| E601 | B | `DesigWitnesses` | def | `W.yieldReuse` |
| A605 | B | `DesigWitnesses` | thm | `W.yielded_observation_is_reused_in_its_callee` |
| A606 | B | `DesigWitnesses` | thm | `W.due_point_of_the_two_edges` |
| A607 | B | `ResvLink` | thm | `due_resvRun` |
| A608 | B | `ResvLink` | thm | `plan_resv` |
| A609 | B | `Withdrawal` | thm | `anchorsExist_reachable` |
| E602 | B | `Withdrawal` | inductive | `ARun` |
| A610 | B | `Withdrawal` | thm | `ARun.orun` |
| A611 | B | `Withdrawal` | thm | `ARun.split` |
| A612 | B | `Withdrawal` | thm | `inv_run` |
| A613 | B | `Withdrawal` | thm | `depth_shift` |
| A614 | B | `Withdrawal` | thm | `frames_run` |
| E603 | B | `Withdrawal` | def | `dueKeys` |
| A615 | B | `Withdrawal` | thm | `mem_dueKeys` |
| A616 | B | `Withdrawal` | thm | `dueKeys_sublist` |
| A617 | B | `Withdrawal` | thm | `acquisitions_append` |
| A618 | B | `Withdrawal` | thm | `disciplined_due_release` |
| A619 | B | `EdgeInstance` | thm | `W.lstep_kop` |
| E604 | B | `EdgeInstance` | def | `W.identsB` |
| A620 | B | `EdgeInstance` | thm | `W.arun_of` |
| A621 | B | `EdgeInstance` | thm | `W.reach_pre` |
| A622 | B | `EdgeInstance` | thm | `W.root_edge_facts` |
| A623 | B | `EdgeInstance` | thm | `W.root_edge_due_release` |
| E605 | C | `EdgePlan` | structure | `ROp` |
| E606 | C | `EdgePlan` | structure | `AProto` |
| E607 | C | `EdgePlan` | structure | `IEdge` |
| E608 | C | `EdgePlan` | def | `keysOps` |
| E609 | C | `EdgePlan` | def | `keysAll` |
| E610 | C | `EdgePlan` | def | `acqOps` |
| E611 | C | `EdgePlan` | def | `acqAll` |
| E612 | C | `EdgePlan` | def | `wdStep` |
| E613 | C | `EdgePlan` | def | `withdrawals` |
| E614 | C | `EdgePlan` | def | `tagged` |
| E615 | C | `EdgePlan` | def | `elabEdge` |
| E616 | C | `EdgePlan` | def | `wKey` |
| E617 | C | `EdgePlan` | def | `isWithdraw` |
| E618 | C | `EdgePlan` | def | `isTail` |
| E619 | C | `EdgePlan` | def | `edgePre` |
| E620 | C | `EdgePlan` | def | `edgeWs` |
| E621 | C | `EdgePlan` | def | `tailOK` |
| E622 | C | `EdgePlan` | def | `edgeOrder` |
| A624 | C | `EdgePlan` | thm | `edgePre_append` |
| A625 | C | `EdgePlan` | thm | `edge_withdrawals_run` |
| E623 | C | `EdgeWitnesses` | def | `W.hTop` |
| E624 | C | `EdgeWitnesses` | def | `W.gSub` |
| E625 | C | `EdgeWitnesses` | def | `W.e1` |
| E626 | C | `EdgeWitnesses` | def | `W.early` |
| E627 | C | `EdgeWitnesses` | def | `W.hobs` |
| E628 | C | `EdgeWitnesses` | def | `W.hk` |
| E629 | C | `EdgeWitnesses` | def | `W.hView` |
| A626 | C | `EdgeWitnesses` | thm | `W.delivered_error_edge` |
| A627 | C | `EdgeWitnesses` | thm | `W.e1_facts` |
| A628 | C | `EdgeWitnesses` | thm | `W.reach_hTop` |
| A629 | C | `EdgeWitnesses` | thm | `W.delivered_error_edge_withdrawals_run` |
| E630 | C | `EdgeWitnesses` | def | `W.e1c` |
| A630 | C | `EdgeWitnesses` | thm | `W.early_withdrawal_is_kernel_accepted_and_refused` |
| A631 | C | `EdgeWitnesses` | thm | `W.cut_prefix_is_not_the_edge` |
| E631 | C | `EdgeWitnesses` | def | `W.e0` |
| A632 | C | `EdgeWitnesses` | thm | `W.edge_without_due_reservation` |
| E632 | C | `EdgeWitnesses` | def | `W.handled` |
| A633 | C | `EdgeWitnesses` | thm | `W.locally_handled_error_keeps_the_enclosing_reservations` |
| A634 | C | `EdgeWitnesses` | thm | `W.discriminated_container_contrasts` |
| E633 | C | `EdgeWitnesses` | def | `W.call` |
| A635 | C | `EdgeWitnesses` | thm | `W.delivered_error_leaves_only_the_reservation_and_the_delivered_value` |
| E634 | C | `EdgeWitnesses` | def | `W.callDep` |
| A636 | C | `EdgeWitnesses` | thm | `W.delivered_error_is_anchored_on_the_source_not_on_a_reservation` |
| E635 | C | `TryMatch` | structure | `Variant` |
| E636 | C | `TryMatch` | structure | `Domain` |
| E637 | C | `TryMatch` | inductive | `Inj` |
| E638 | C | `TryMatch` | def | `resolveInj` |
| E639 | C | `TryMatch` | structure | `Scrut` |
| E640 | C | `TryMatch` | structure | `RetCtx` |
| E641 | C | `TryMatch` | structure | `TrySite` |
| E642 | C | `TryMatch` | abbrev | `TryPlan` |
| E643 | C | `TryMatch` | def | `elabTry` |
| E644 | C | `TryMatch` | inductive | `Body` |
| E645 | C | `TryMatch` | structure | `Arm` |
| E646 | C | `TryMatch` | structure | `MatchSite` |
| E647 | C | `TryMatch` | def | `bodyPlan` |
| E648 | C | `TryMatch` | def | `armPlans` |
| E649 | C | `TryMatch` | def | `coversOnce` |
| E650 | C | `TryMatch` | def | `elabMatch` |
| E651 | C | `TryMatch` | def | `okAlt` |
| E652 | C | `TryMatch` | def | `errAlt` |
| E653 | C | `TryMatch` | def | `asMatch` |
| E654 | C | `TryMatch` | def | `TryPlan.branches` |
| A637 | C | `TryMatch` | thm | `try_is_its_reference_match` |
| E655 | C | `TryWitnesses` | def | `W.fileErr` |
| E656 | C | `TryWitnesses` | def | `W.appErr` |
| E657 | C | `TryWitnesses` | def | `W.sameShape` |
| E658 | C | `TryWitnesses` | def | `W.ambiguous` |
| E659 | C | `TryWitnesses` | def | `W.outer` |
| A638 | C | `TryWitnesses` | thm | `W.injection_resolution` |
| E660 | C | `TryWitnesses` | def | `W.e1End` |
| E661 | C | `TryWitnesses` | def | `W.s1` |
| A639 | C | `TryWitnesses` | thm | `W.try_site_is_the_edge` |
| E662 | C | `TryWitnesses` | def | `W.injTop` |
| E663 | C | `TryWitnesses` | def | `W.s2` |
| E664 | C | `TryWitnesses` | def | `W.injObs` |
| A640 | C | `TryWitnesses` | thm | `W.direct_injection_construction` |
| E665 | C | `TryWitnesses` | def | `W.up` |
| A641 | C | `TryWitnesses` | thm | `W.payload_identity_reaches_the_transfer_checks` |
| E666 | C | `TryWitnesses` | def | `W.box` |
| E667 | C | `TryWitnesses` | def | `W.sto` |
| A642 | C | `TryWitnesses` | thm | `W.stored_authority_follows_the_extracted_payload` |
| A643 | C | `TryWitnesses` | thm | `W.observation_is_not_extraction` |
| E668 | C | `Aggregate` | inductive | `Field` |
| E669 | C | `Aggregate` | def | `litPhase1` |
| E670 | C | `Aggregate` | def | `litMoves` |
| E671 | C | `Aggregate` | def | `elabLit` |
| E672 | C | `Aggregate` | def | `isEnter` |
| E673 | C | `Aggregate` | def | `nestedPlans` |
| A644 | C | `Aggregate` | thm | `litPhase1_enter` |
| A645 | C | `Aggregate` | thm | `filter_map_none` |
| A646 | C | `Aggregate` | thm | `literal_creates_no_entry` |
| E674 | C | `Aggregate` | structure | `Staged` |
| E675 | C | `Aggregate` | def | `dispositionOK` |
| E676 | C | `AggregateWitnesses` | def | `W.gAt` |
| E677 | C | `AggregateWitnesses` | def | `W.fx` |
| A647 | C | `AggregateWitnesses` | thm | `W.failed_operand_leaves_the_direct_source` |
| E678 | C | `AggregateWitnesses` | def | `W.tx` |
| A648 | C | `AggregateWitnesses` | thm | `W.nested_move_consumed_the_source` |
| A649 | C | `AggregateWitnesses` | thm | `W.reservation_refuses_modification_admits_observation` |
| E679 | C | `AggregateWitnesses` | def | `W.litOps` |
| A650 | C | `AggregateWitnesses` | thm | `W.two_direct_moves_of_one_source` |
| E680 | C | `AggregateWitnesses` | def | `W.dutyTop` |
| A651 | C | `AggregateWitnesses` | thm | `W.anonymous_duty_value_is_refused` |
| E681 | C | `AggregateWitnesses` | def | `W.rxMove` |
| E682 | C | `AggregateWitnesses` | def | `W.rxRead` |
| A652 | C | `AggregateWitnesses` | thm | `W.interrupted_replacement_keeps_the_effects_of_f` |
| E683 | D | `Closure` | inductive | `Reason` |
| E684 | D | `Closure` | def | `Reason.cls` |
| A653 | D | `Closure` | thm | `selection_table` |
| E685 | D | `Closure` | def | `occs` |
| E686 | D | `Closure` | def | `selOcc` |
| A654 | D | `Closure` | thm | `occs_sel` |
| A655 | D | `Closure` | thm | `selectActs_occ` |
| A656 | D | `Closure` | thm | `occs_ge` |
| A657 | D | `Closure` | thm | `occs_nodup` |
| A658 | D | `Closure` | thm | `selOcc_nodup` |
| A659 | D | `Closure` | thm | `ordinary_closing_step` |
| A660 | D | `Closure` | thm | `error_closing_step` |
| A661 | D | `Closure` | thm | `closure_under_reason` |
| A662 | D | `Closure` | thm | `error_exit_path_run` |
| A663 | D | `Closure` | thm | `ordinary_completion_run` |
| E687 | D | `Closure` | def | `writesAny` |
| E688 | D | `Closure` | def | `prepStable` |
| E689 | D | `ReasonSel` | inductive | `Val` |
| E690 | D | `ReasonSel` | inductive | `Src` |
| E691 | D | `ReasonSel` | def | `Src.val` |
| E692 | D | `ReasonSel` | def | `retReason` |
| E693 | D | `ClosureWitnesses` | def | `W.code` |
| E694 | D | `ClosureWitnesses` | def | `W.view` |
| E695 | D | `ClosureWitnesses` | def | `W.pTrap2` |
| A664 | D | `ClosureWitnesses` | thm | `W.trap_in_the_second_action` |
| E696 | D | `ClosureWitnesses` | def | `W.pWait` |
| A665 | D | `ClosureWitnesses` | thm | `W.waiting_preserves_the_cursor` |
| E697 | D | `ClosureWitnesses` | def | `W.pNest` |
| A666 | D | `ClosureWitnesses` | thm | `W.nested_occurrences_belong_to_their_activation` |
| E698 | D | `ClosureWitnesses` | def | `W.pPart` |
| E699 | D | `ClosureWitnesses` | def | `W.pFull` |
| A667 | D | `ClosureWitnesses` | thm | `W.partial_registration` |
| A668 | D | `ClosureWitnesses` | thm | `W.reason_of_the_prepared_alternative` |
| E700 | D | `ClosureWitnesses` | def | `W.errRet` |
| E701 | D | `ClosureWitnesses` | def | `W.pInner` |
| E702 | D | `ClosureWitnesses` | def | `W.pProp` |
| A669 | D | `ClosureWitnesses` | thm | `W.inner_block_closes_before_the_error_return` |
| A670 | D | `ClosureWitnesses` | thm | `W.request_during_closure_changes_nothing` |
| E703 | D | `ClosureWitnesses` | def | `W.mixedActs` |
| E704 | D | `ClosureWitnesses` | def | `W.at13` |
| A671 | D | `ClosureWitnesses` | thm | `W.cfg1_starts` |
| A672 | D | `ClosureWitnesses` | thm | `W.closure_under_reason_instance` |
| E705 | D | `ClosureWitnesses` | def | `W.e1w` |
| A673 | D | `ClosureWitnesses` | thm | `W.corrupted_discriminant_is_refused` |
| E706 | D | `Formation` | inductive | `OTy` |
| E707 | D | `Formation` | def | `OTy.isRecov` |
| E708 | D | `Formation` | inductive | `Tm` |
| E709 | D | `Formation` | def | `outer` |
| E710 | D | `Formation` | def | `t2` |
| E711 | D | `Formation` | def | `t2L` |
| E712 | D | `Formation` | def | `t2S` |
| E713 | D | `Formation` | def | `t2O` |
| A674 | D | `Formation` | thm | `t2_bind` |
| A675 | D | `Formation` | thm | `t2_defer_recov` |
| E714 | D | `Formation` | structure | `RetAlt` |
| E715 | D | `Formation` | inductive | `Alt` |
| E716 | D | `Formation` | def | `t1Alt` |
| E717 | D | `Formation` | def | `t1` |
| E718 | D | `Formation` | def | `discharges` |
| E719 | D | `FormationWitnesses` | def | `W.rv` |
| E720 | D | `FormationWitnesses` | def | `W.pv` |
| A676 | D | `FormationWitnesses` | thm | `W.t2_twins` |
| A677 | D | `FormationWitnesses` | thm | `W.try_escaping_an_action_is_ill_formed` |
| A678 | D | `FormationWitnesses` | thm | `W.duty_binding_passes_t2_and_fails_at_the_boundary` |
| A679 | D | `FormationWitnesses` | thm | `W.t1_instances` |
| E721 | D | `FormationWitnesses` | def | `W.closeFail` |
| E722 | D | `FormationWitnesses` | def | `W.owcBlock` |
| E723 | D | `FormationWitnesses` | def | `W.owcFlat` |
| A680 | D | `FormationWitnesses` | thm | `W.open_write_close` |
| A681 | D | `EndWitnesses` | thm | `W.dependent_value_leaves_the_source_writable_stored_authority_does_not` |
| E724 | D | `EndWitnesses` | def | `W.blk` |
| A682 | D | `EndWitnesses` | thm | `W.reset_needs_the_end_of_the_block_and_of_its_dependents` |
| A683 | D | `EndWitnesses` | thm | `W.surviving_dependent_error_against_autonomous_copy` |
| A684 | D | `EndWitnesses` | thm | `W.skipped_action_keeps_its_preparation` |
| E725 | D | `EndWitnesses` | def | `W.uu` |
| A685 | D | `EndWitnesses` | thm | `W.unit_ends` |
| A686 | D | `EndWitnesses` | thm | `W.each_dynamic_pin_needs_its_own_unpin` |
| E726 | D | `EndWitnesses` | def | `W.intoD` |
| A687 | D | `EndWitnesses` | thm | `W.no_delivery_in_a_cut_prefix` |
| E727 | D | `DestWitnesses` | def | `W.touchesD` |
| E728 | D | `DestWitnesses` | def | `W.destReserved` |
| E729 | D | `DestWitnesses` | def | `W.eD` |
| A688 | D | `DestWitnesses` | thm | `W.indirect_reach_of_the_destination` |
| E730 | E | `ExhaustWitnesses` | def | `W.callSite` |
| E731 | E | `ExhaustWitnesses` | def | `W.physical` |
| E732 | E | `ExhaustWitnesses` | def | `W.depthLimit` |
| A689 | E | `ExhaustWitnesses` | thm | `W.physical_shortage_traps_before_entry` |
| E733 | E | `ExhaustWitnesses` | def | `W.kX` |
| E734 | E | `ExhaustWitnesses` | instance | `W.instDecidableDeclaredDisjointKX` |
| E735 | E | `ExhaustWitnesses` | instance | `W.instDecidablePredNatSharedMutableKX` |
| E736 | E | `ExhaustWitnesses` | instance | `W.instDecidablePredNatPinnedKX` |
| E737 | E | `ExhaustWitnesses` | instance | `W.instDecidablePredNatExternalDoneKX` |
| E738 | E | `ExhaustWitnesses` | instance | `W.instDecidablePredNatDeallocableKX` |
| E739 | E | `ExhaustWitnesses` | instance | `W.instDecidableFreeCompatKX` |
| E740 | E | `ExhaustWitnesses` | instance | `W.instDecidableSatisfiableKX` |
| E741 | E | `ExhaustWitnesses` | def | `W.xq` |
| A690 | E | `ExhaustWitnesses` | thm | `W.explicit_failures_keep_the_input_state` |
| A691 | E | `Boundary` | thm | `installs_phase` |
| A692 | E | `Boundary` | thm | `elabEdge_tail` |
| E742 | E | `Boundary` | inductive | `CEv` |
| E743 | E | `Boundary` | inductive | `CPh` |
| E744 | E | `Boundary` | def | `ccStep` |
| E745 | E | `Boundary` | def | `ccRun` |
| E746 | E | `Boundary` | def | `prepEv` |
| A693 | E | `Boundary` | thm | `cc_late` |
| A694 | E | `Boundary` | thm | `cc_step_prep` |
| A695 | E | `Boundary` | thm | `cc_failure_exposes_nothing` |
| E747 | E | `CompositeWitnesses` | def | `W.cancelled` |
| E748 | E | `CompositeWitnesses` | def | `W.checkSite` |
| E749 | E | `CompositeWitnesses` | def | `W.checkInAction` |
| A696 | E | `CompositeWitnesses` | thm | `W.observed_cancellation_is_an_ordinary_error` |
| A697 | E | `CompositeWitnesses` | thm | `W.composite_creation_cuts` |
| A698 | E | `TermWitnesses` | thm | `W.base_frame_never_exits_and_a_pinned_local_blocks_the_return` |
| E750 | E | `TermWitnesses` | def | `W.srun` |
| A699 | E | `TermWitnesses` | thm | `W.entry_returns_while_static_storage_stays_pinned` |
| A700 | E | `TermWitnesses` | thm | `W.entry_returns_while_static_storage_stays_pinned_verdicts` |
| E751 | E | `TermWitnesses` | def | `W.KN` |
| A701 | E | `TermWitnesses` | thm | `W.unpin_needs_external_done` |
| A702 | E | `TermWitnesses` | thm | `W.dependency_on_a_dying_local_is_refused` |
| E752 | E | `TermWitnesses` | def | `W.srun2` |
| E753 | E | `TermWitnesses` | def | `W.statusClean` |
| E754 | E | `TermWitnesses` | def | `W.entryStatus` |
| A703 | E | `TermWitnesses` | thm | `W.entry_final_status` |

### 5.5 Signatures élaborées

Sortie de `PrettyPrinter.ppSignature` sur chaque définition numérotée, avec les constructeurs des inductifs et des structures (outil hors dépôt), abréviations de l'en-tête. Paramètres implicites et instances apparaissent dans les signatures ; les arguments de preuve dans les termes s'affichent `⋯`.

```lean
-- E533 · Release
B5.FrameHeld (s : Access.S3) (a : Nat) : Prop

-- E534 · Release
B5.ReleaseRun :
  Access.S3 → List Nat → Access.S3 → Prop
  | B5.ReleaseRun.nil (s : Access.S3) :
  B5.ReleaseRun s [] s
  | B5.ReleaseRun.cons {s t u : Access.S3} {a : Nat} {l : List Nat} :
  Access.ReleaseStep a s (Access.Outcome3.ok t) →
    B5.ReleaseRun t l u → B5.ReleaseRun s (a :: l) u

-- E535 · Release
B5.releaseAll : Access.S3 → List Nat → Access.S3

-- E536 · Release
B5.ReleasableList (s : Access.S3) (l : List Nat) : Prop
  | B5.ReleasableList.mk {s : Access.S3} {l : List Nat}
  (nodup : l.Nodup) (held : ∀ (a : Nat), a ∈ l → B5.FrameHeld s a)
  (pre : ∀ (a : Nat), a ∈ l → Access.ReleasePre s a) :
  B5.ReleasableList s l

-- E537 · WitnessBase
B5.W.kst (os : List Corpus.Op) : Option Access.S3

-- E538 · WitnessBase
B5.W.act (os : List Corpus.Op) (a : Nat) : Option Bool

-- E539 · WitnessBase
B5.W.acts (os : List Corpus.Op) : List (Option Bool)

-- E540 · WitnessBase
B5.W.ini (os : List Corpus.Op) (l : Nat) : Option Access.InitSt

-- E541 · WitnessBase
B5.W.inis (os : List Corpus.Op) : List (Option Access.InitSt)

-- E542 · WitnessBase
B5.W.dep (os : List Corpus.Op) (q : Nat) : Option (List Nat)

-- E543 · WitnessBase
B5.W.hold (os : List Corpus.Op) (a : Nat) : Option Access.Holder

-- E544 · WitnessBase
B5.W.pre : List Corpus.Op

-- E545 · WitnessBase
B5.W.frameHeldB (s : Access.S3) (a : Nat) : Bool

-- E546 · WitnessBase
B5.W.releasableB (s : Access.S3) (l : List Nat) : Bool

-- E547 · ReleaseWitnesses
B5.W.two : List Corpus.Op

-- E548 · ReleaseWitnesses
B5.W.same : List Corpus.Op

-- E549 · ReleaseWitnesses
B5.W.held : List Corpus.Op

-- E550 · ReleaseWitnesses
B5.W.common3 : List Corpus.Op

-- E551 · ReleaseWitnesses
B5.W.mixed3 : List Corpus.Op

-- E552 · ReleaseWitnesses
B5.W.disjoint3 : List Corpus.Op

-- E553 · ReleaseWitnesses
B5.W.orders3 : List (List Nat)

-- E554 · ReleaseWitnesses
B5.W.rels (l : List Nat) : List Corpus.Op

-- E555 · Persist
B5.AnchorsExist (s : Access.S3) : Prop

-- E556 · Persist
B5.Due (s : Access.S3) (a f : Nat) : Prop
  | B5.Due.mk {s : Access.S3} {a f : Nat}
  (entry :
    ∃ y,
      s.A[a]? = some y ∧
        y.active = true ∧
          y.mode = Access.Mode.observe ∧
            y.origin ≠ none ∧ y.holder = Access.Holder.frame f)
  (live : f ∈ s.F) (noDesc : ∀ (j : Nat), ¬a ∈ s.ancs j) (noAnchor : ∀ (q : Nat), ¬a ∈ s.D q) :
  B5.Due s a f

-- E557 · Persist
B5.Breaks (a : Nat) : Access.KernelOp → Prop

-- E558 · Persist
B5.ORun (k : Access.K) :
  Access.S3 →
    List Access.KernelOp → Access.S3 → Prop
  | B5.ORun.nil {k : Access.K} (s : Access.S3) :
  B5.ORun k s [] s
  | B5.ORun.cons {k : Access.K} {s t u : Access.S3}
  {op : Access.KernelOp} {ops : List Access.KernelOp} :
  Access.KernelOp.Step k op s (Access.Outcome3.ok t) →
    B5.ORun k t ops u → B5.ORun k s (op :: ops) u

-- E559 · Persist
B5.Depth : Nat → List Access.KernelOp → Option Nat

-- E560 · Discipline
B5.RKey : Type
  | B5.RKey.mk (proto act occ ident : Nat) : B5.RKey

-- E561 · Discipline
B5.EndKind : Type
  | B5.EndKind.replace : B5.EndKind
  | B5.EndKind.yield : B5.EndKind
  | B5.EndKind.withdraw : B5.EndKind

-- E562 · Discipline
B5.Role : Type
  | B5.Role.acquire (r : B5.RKey) : B5.Role
  | B5.Role.ownEnd (r : B5.RKey) (e : B5.EndKind) :
  B5.Role
  | B5.Role.other : B5.Role

-- E563 · Discipline
B5.Tag : Type
  | B5.Tag.plain : B5.Tag
  | B5.Tag.discr : B5.Tag
  | B5.Tag.extract : B5.Tag
  | B5.Tag.prepare : B5.Tag
  | B5.Tag.close : B5.Tag
  | B5.Tag.deliver : B5.Tag

-- E564 · Discipline
B5.AStep : Type
  | B5.AStep.mk (st : B4.PStep Nat) (role : B5.Role)
  (tag : B5.Tag) : B5.AStep

-- E565 · Discipline
B5.AStep.erase (l : List B5.AStep) :
  List (B4.PStep Nat)

-- E566 · Discipline
B5.stepDesig (a : Nat) (s : B4.PStep Nat) : Bool

-- E567 · Discipline
B5.depthStep : B4.KOp Nat → Nat → Option Nat

-- E568 · Discipline
B5.AStep.endsR (r : B5.RKey) (x : B5.AStep) : Bool

-- E569 · Discipline
B5.AStep.endShape (r : B5.RKey) (x : B5.AStep) :
  Bool

-- E570 · Discipline
B5.dueOK (r : B5.RKey) : Nat → List B5.AStep → Bool

-- E571 · Discipline
B5.acquisitions : List B5.AStep → List B5.RKey

-- E572 · Discipline
B5.desigFrom : List B5.AStep → Bool

-- E573 · Discipline
B5.desigDisc (p : List B5.AStep) : Bool

-- E574 · Discipline
B5.rightAuths : B4.KOp Nat → List Nat

-- E575 · Discipline
B5.witMatch (s : B4.PStep Nat) : Bool

-- E576 · Discipline
B5.witMatchAll (p : List B5.AStep) : Bool

-- E577 · PlanKernel
B5.toMode : B4.KMode → Access.Mode

-- E578 · PlanKernel
B5.kop : B4.KOp Nat → Access.KernelOp

-- E579 · PlanKernel
B5.kops (l : List B5.AStep) : List Access.KernelOp

-- E580 · DesigWitnesses
B5.W.ann (rs : List (B5.Role × B5.Tag))
  (p : List (B4.PStep Nat)) : List B5.AStep

-- E581 · DesigWitnesses
B5.W.kobs (p : List B5.AStep) : B4.Obs

-- E582 · DesigWitnesses
B5.W.bs (o : B4.KOp Nat) (w : List (B4.AWit Nat))
  (r : B5.Role) : B5.AStep

-- E583 · DesigWitnesses
B5.W.wn (a : Nat) (rt : List Nat) (m : B4.KMode) (fp : List Nat) :
  B4.AWit Nat

-- E584 · DesigWitnesses
B5.W.rx : B5.RKey

-- E585 · DesigWitnesses
B5.W.acqX : B5.AStep

-- E586 · DesigWitnesses
B5.W.wdX : B5.AStep

-- E587 · DesigWitnesses
B5.W.nested : List Corpus.Op

-- E588 · DesigWitnesses
B5.W.depCallee : B4.Callee

-- E589 · DesigWitnesses
B5.W.innerVia (src : Nat) : B4.Site

-- E590 · DesigWitnesses
B5.W.opsVia (src : Nat) : List B4.Operand

-- E591 · DesigWitnesses
B5.W.rawEdge (src : Nat) : Option (List (B4.PStep Nat))

-- E592 · DesigWitnesses
B5.W.edge (src : Nat) :
  Option (List (B4.KOp Nat) × B4.Obs × List Nat)

-- E593 · DesigWitnesses
B5.W.edgeRoles : List (B5.Role × B5.Tag)

-- E594 · DesigWitnesses
B5.W.routeCase (rt : Nat) : List B5.AStep

-- E595 · DesigWitnesses
B5.W.anchorCase (x : Nat) : List B5.AStep

-- E596 · DesigWitnesses
B5.W.storeCase : List B5.AStep

-- E597 · DesigWitnesses
B5.W.storeTwin : List B5.AStep

-- E598 · DesigWitnesses
B5.W.witCase (src : Nat) (w : List (B4.AWit Nat)) :
  List B5.AStep

-- E599 · DesigWitnesses
B5.W.coinCase (a : Nat) (ls : List Nat) : List B5.AStep

-- E600 · DesigWitnesses
B5.W.nestedA : List B5.AStep

-- E601 · DesigWitnesses
B5.W.yieldReuse : List B5.AStep

-- E602 · Withdrawal
B5.ARun (k : Access.K) :
  Access.S3 → List B5.AStep → Access.S3 → Prop
  | B5.ARun.nil {k : Access.K} (s : Access.S3) :
  B5.ARun k s [] s
  | B5.ARun.cons {k : Access.K} {s t u : Access.S3}
  {x : B5.AStep} {l : List B5.AStep} :
  (∀ (r : B5.RKey),
      x.role = B5.Role.acquire r → r.ident = s.A.length) →
    Access.KernelOp.Step k (B5.kop x.st.op) s
        (Access.Outcome3.ok t) →
      B5.ARun k t l u → B5.ARun k s (x :: l) u

-- E603 · Withdrawal
B5.dueKeys : List B5.AStep → List B5.RKey

-- E604 · EdgeInstance
B5.W.identsB (L : Arena.LState) :
  List B5.AStep → Bool

-- E605 · EdgePlan
B5.ROp : Type
  | B5.ROp.mk (src : Nat) (fp : List Nat) : B5.ROp

-- E606 · EdgePlan
B5.AProto : Type
  | B5.AProto.mk (id : Nat) (ops : List B5.ROp) :
  B5.AProto

-- E607 · EdgePlan
B5.IEdge : Type
  | B5.IEdge.mk (act : Nat) (protos : List B5.AProto) (next : Nat)
  (sub : List (B4.PStep Nat)) (discr : B4.KOp Nat)
  (extract prepare close : List (B4.KOp Nat))
  (deliver : B4.KOp Nat) : B5.IEdge

-- E608 · EdgePlan
B5.keysOps (pid act : Nat) :
  Nat → Nat → List B5.ROp → List B5.RKey

-- E609 · EdgePlan
B5.keysAll (act : Nat) :
  Nat → List B5.AProto → List (List B5.RKey)

-- E610 · EdgePlan
B5.acqOps (pid act : Nat) :
  Nat → Nat → List B5.ROp → List B5.AStep

-- E611 · EdgePlan
B5.acqAll (act : Nat) :
  Nat → List B5.AProto → List B5.AStep

-- E612 · EdgePlan
B5.wdStep (r : B5.RKey) : B5.AStep

-- E613 · EdgePlan
B5.withdrawals (ks : List (List B5.RKey)) :
  List B5.AStep

-- E614 · EdgePlan
B5.tagged (ph : B4.Phase) (t : B5.Tag)
  (o : B4.KOp Nat) : B5.AStep

-- E615 · EdgePlan
B5.elabEdge (e : B5.IEdge) : List B5.AStep

-- E616 · EdgePlan
B5.wKey (x : B5.AStep) : Option B5.RKey

-- E617 · EdgePlan
B5.isWithdraw (x : B5.AStep) : Bool

-- E618 · EdgePlan
B5.isTail (x : B5.AStep) : Bool

-- E619 · EdgePlan
B5.edgePre (p : List B5.AStep) : List B5.AStep

-- E620 · EdgePlan
B5.edgeWs (p : List B5.AStep) : List B5.AStep

-- E621 · EdgePlan
B5.tailOK : List B5.AStep → Bool

-- E622 · EdgePlan
B5.edgeOrder (p : List B5.AStep) : Bool

-- E623 · EdgeWitnesses
B5.W.hTop : List Corpus.Op

-- E624 · EdgeWitnesses
B5.W.gSub (n : Nat) : List (B4.PStep Nat)

-- E625 · EdgeWitnesses
B5.W.e1 : B5.IEdge

-- E626 · EdgeWitnesses
B5.W.early (e : B5.IEdge) : List B5.AStep

-- E627 · EdgeWitnesses
B5.W.hobs (p : List B5.AStep) : B4.Obs

-- E628 · EdgeWitnesses
B5.W.hk (p : List B5.AStep) : Option Access.S3

-- E629 · EdgeWitnesses
B5.W.hView (p : List B5.AStep) :
  Option
    (List Nat × Access.InitSt × Access.InitSt × List (Option Bool))

-- E630 · EdgeWitnesses
B5.W.e1c : B5.IEdge

-- E631 · EdgeWitnesses
B5.W.e0 : B5.IEdge

-- E632 · EdgeWitnesses
B5.W.handled : List B5.AStep

-- E633 · EdgeWitnesses
B5.W.call : List Corpus.Op

-- E634 · EdgeWitnesses
B5.W.callDep : List Corpus.Op

-- E635 · TryMatch
B5.Variant : Type
  | B5.Variant.mk (tag payload : Nat) (injectFrom : Option Nat) :
  B5.Variant

-- E636 · TryMatch
B5.Domain : Type
  | B5.Domain.mk (id : Nat) (variants : List B5.Variant) :
  B5.Domain

-- E637 · TryMatch
B5.Inj : Type
  | B5.Inj.ident : B5.Inj
  | B5.Inj.variant (tag : Nat) : B5.Inj

-- E638 · TryMatch
B5.resolveInj (src : Nat) (tgt : B5.Domain) :
  Option B5.Inj

-- E639 · TryMatch
B5.Scrut : Type
  | B5.Scrut.mk (plan : List (B4.PStep Nat))
  (dom box auth disc pay : Nat) : B5.Scrut

-- E640 · TryMatch
B5.RetCtx : Type
  | B5.RetCtx.mk (auth : Nat) (dom : B5.Domain)
  (part : B5.Inj → Option Nat) (discs : B5.Inj → List Nat)
  (edgeEnd : List (B4.PStep Nat)) : B5.RetCtx

-- E641 · TryMatch
B5.TrySite : Type
  | B5.TrySite.mk (e : B5.Scrut) (dst : Nat)
  (ret : B5.RetCtx) : B5.TrySite

-- E642 · TryMatch
B5.TryPlan : Type

-- E643 · TryMatch
B5.elabTry (s : B5.TrySite) : Option B5.TryPlan

-- E644 · TryMatch
B5.Body : Type
  | B5.Body.yield : B5.Body
  | B5.Body.retErr : B5.Body

-- E645 · TryMatch
B5.Arm : Type
  | B5.Arm.mk (alt : Nat) (body : B5.Body) : B5.Arm

-- E646 · TryMatch
B5.MatchSite : Type
  | B5.MatchSite.mk (e : B5.Scrut) (alts : List Nat)
  (arms : List B5.Arm) (dst : Nat) (ret : B5.RetCtx) :
  B5.MatchSite

-- E647 · TryMatch
B5.bodyPlan (m : B5.MatchSite) :
  B5.Body → Option (List (B4.PStep Nat))

-- E648 · TryMatch
B5.armPlans (m : B5.MatchSite) :
  List B5.Arm → Option (List (Nat × List (B4.PStep Nat)))

-- E649 · TryMatch
B5.coversOnce (alts : List Nat) (arms : List B5.Arm) : Bool

-- E650 · TryMatch
B5.elabMatch (m : B5.MatchSite) :
  Option (List (B4.PStep Nat) × List (Nat × List (B4.PStep Nat)))

-- E651 · TryMatch
B5.okAlt : Nat

-- E652 · TryMatch
B5.errAlt : Nat

-- E653 · TryMatch
B5.asMatch (s : B5.TrySite) : B5.MatchSite

-- E654 · TryMatch
B5.TryPlan.branches (p : B5.TryPlan) :
  List (B4.PStep Nat) × List (Nat × List (B4.PStep Nat))

-- E655 · TryWitnesses
B5.W.fileErr : Nat

-- E656 · TryWitnesses
B5.W.appErr : B5.Domain

-- E657 · TryWitnesses
B5.W.sameShape : B5.Domain

-- E658 · TryWitnesses
B5.W.ambiguous : B5.Domain

-- E659 · TryWitnesses
B5.W.outer : B5.Domain

-- E660 · TryWitnesses
B5.W.e1End : List (B4.PStep Nat)

-- E661 · TryWitnesses
B5.W.s1 (tgt : B5.Domain) : B5.TrySite

-- E662 · TryWitnesses
B5.W.injTop : List Corpus.Op

-- E663 · TryWitnesses
B5.W.s2 : B5.TrySite

-- E664 · TryWitnesses
B5.W.injObs (s : B5.TrySite) : Option B4.Obs

-- E665 · TryWitnesses
B5.W.up : List Corpus.Op

-- E666 · TryWitnesses
B5.W.box : List Corpus.Op

-- E667 · TryWitnesses
B5.W.sto : List Corpus.Op

-- E668 · Aggregate
B5.Field : Type
  | B5.Field.move (src : Nat) (fp : List Nat) (place dst : Nat) :
  B5.Field
  | B5.Field.nested (plan : List (B4.PStep Nat)) :
  B5.Field

-- E669 · Aggregate
B5.litPhase1 : List B5.Field → List (B4.PStep Nat)

-- E670 · Aggregate
B5.litMoves : List B5.Field → List (Nat × List Nat × Nat × Nat)

-- E671 · Aggregate
B5.elabLit (n : Nat) (fs : List B5.Field) :
  List (B4.PStep Nat)

-- E672 · Aggregate
B5.isEnter (s : B4.PStep Nat) : Bool

-- E673 · Aggregate
B5.nestedPlans : List B5.Field → List (B4.PStep Nat)

-- E674 · Aggregate
B5.Staged : Type
  | B5.Staged.mk (duty named errAction : Bool) : B5.Staged

-- E675 · Aggregate
B5.dispositionOK (vs : List B5.Staged) : Bool

-- E676 · AggregateWitnesses
B5.W.gAt (n l : Nat) : List Corpus.Op

-- E677 · AggregateWitnesses
B5.W.fx : List Corpus.Op

-- E678 · AggregateWitnesses
B5.W.tx : List Corpus.Op

-- E679 · AggregateWitnesses
B5.W.litOps (fs : List B5.Field) : List Corpus.Op

-- E680 · AggregateWitnesses
B5.W.dutyTop : List Corpus.Op

-- E681 · AggregateWitnesses
B5.W.rxMove : List Corpus.Op

-- E682 · AggregateWitnesses
B5.W.rxRead : List Corpus.Op

-- E683 · Closure
B5.Reason : Type
  | B5.Reason.ordinary : B5.Reason
  | B5.Reason.error : B5.Reason

-- E684 · Closure
B5.Reason.cls : B5.Reason → CF.ExitClass

-- E685 · Closure
B5.occs {I : CF.OpInterface} :
  Nat →
    List (CF.DeferFilter × CF.SProg I) →
      List (Nat × CF.DeferFilter × CF.SProg I)

-- E686 · Closure
B5.selOcc {I : CF.OpInterface} (cls : CF.ExitClass)
  (acts : List (CF.DeferFilter × CF.SProg I)) :
  List (Nat × CF.DeferFilter × CF.SProg I)

-- E687 · Closure
B5.writesAny (ls : List Nat) (x : B5.AStep) : Bool

-- E688 · Closure
B5.prepStable (ls : List Nat) (p : List B5.AStep) : Bool

-- E689 · ReasonSel
B5.Val : Type
  | B5.Val.data (n : Nat) : B5.Val
  | B5.Val.ok (v : B5.Val) : B5.Val
  | B5.Val.err (v : B5.Val) : B5.Val

-- E690 · ReasonSel
B5.Src : Type
  | B5.Src.var (v : B5.Val) : B5.Src
  | B5.Src.ctor (v : B5.Val) : B5.Src

-- E691 · ReasonSel
B5.Src.val : B5.Src → B5.Val

-- E692 · ReasonSel
B5.retReason : Option B5.Src → B5.Reason

-- E693 · ClosureWitnesses
B5.W.code : CF.SKont CF.Toy.TI → Nat

-- E694 · ClosureWitnesses
B5.W.view (cfg : CF.SConfig CF.Toy.TI) (c : Nat) :
  Option (List Nat)

-- E695 · ClosureWitnesses
B5.W.pTrap2 : CF.SProg CF.Toy.TI

-- E696 · ClosureWitnesses
B5.W.pWait : CF.SProg CF.Toy.TI

-- E697 · ClosureWitnesses
B5.W.pNest : CF.SProg CF.Toy.TI

-- E698 · ClosureWitnesses
B5.W.pPart : CF.SProg CF.Toy.TI

-- E699 · ClosureWitnesses
B5.W.pFull : CF.SProg CF.Toy.TI

-- E700 · ClosureWitnesses
B5.W.errRet : CF.SProg CF.Toy.TI

-- E701 · ClosureWitnesses
B5.W.pInner : CF.SProg CF.Toy.TI

-- E702 · ClosureWitnesses
B5.W.pProp : CF.SProg CF.Toy.TI

-- E703 · ClosureWitnesses
B5.W.mixedActs :
  List (CF.DeferFilter × CF.SProg CF.Toy.TI)

-- E704 · ClosureWitnesses
B5.W.at13 :
  Option
    (List
        (CF.StepLabel CF.Toy.TI ×
          CF.SConfig CF.Toy.TI) ×
      CF.SConfig CF.Toy.TI)

-- E705 · ClosureWitnesses
B5.W.e1w : B5.IEdge

-- E706 · Formation
B5.OTy : Type
  | B5.OTy.plain : B5.OTy
  | B5.OTy.recov (payload : B5.OTy) : B5.OTy

-- E707 · Formation
B5.OTy.isRecov : B5.OTy → Bool

-- E708 · Formation
B5.Tm : Type
  | B5.Tm.val (ty : B5.OTy) : B5.Tm
  | B5.Tm.block (body : List B5.Tm)
  (yld : Option B5.Tm) : B5.Tm
  | B5.Tm.try_ (e : B5.Tm) : B5.Tm
  | B5.Tm.match_ (e : B5.Tm) (arms : List B5.Tm) :
  B5.Tm
  | B5.Tm.is_ (e : B5.Tm) (body : List B5.Tm) :
  B5.Tm
  | B5.Tm.call (body : List B5.Tm) (ty : B5.OTy) :
  B5.Tm
  | B5.Tm.expr (e : B5.Tm) : B5.Tm
  | B5.Tm.bind (e : B5.Tm) : B5.Tm
  | B5.Tm.ret (e : B5.Tm) : B5.Tm
  | B5.Tm.defer (a : B5.Tm) : B5.Tm
  | B5.Tm.errdefer (a : B5.Tm) : B5.Tm

-- E709 · Formation
B5.outer : B5.Tm → B5.OTy

-- E710 · Formation
B5.t2 (inAct : Bool) : B5.Tm → Bool

-- E711 · Formation
B5.t2L (inAct : Bool) : List B5.Tm → Bool

-- E712 · Formation
B5.t2S (inAct : Bool) : List B5.Tm → Bool

-- E713 · Formation
B5.t2O (inAct : Bool) : Option B5.Tm → Bool

-- E714 · Formation
B5.RetAlt : Type
  | B5.RetAlt.mk (onRecv inCharge ended : List Nat) : B5.RetAlt

-- E715 · Formation
B5.Alt : Type
  | B5.Alt.ret (a : B5.RetAlt) : B5.Alt
  | B5.Alt.noReturn : B5.Alt

-- E716 · Formation
B5.t1Alt (duties : List Nat) : B5.Alt → Bool

-- E717 · Formation
B5.t1 (duties : List Nat) (alts : List B5.Alt) : Bool

-- E718 · Formation
B5.discharges : B5.Alt → Nat → Bool

-- E719 · FormationWitnesses
B5.W.rv : B5.Tm

-- E720 · FormationWitnesses
B5.W.pv : B5.Tm

-- E721 · FormationWitnesses
B5.W.closeFail : CF.SProg CF.Toy.TI

-- E722 · FormationWitnesses
B5.W.owcBlock : CF.SProg CF.Toy.TI

-- E723 · FormationWitnesses
B5.W.owcFlat : CF.SProg CF.Toy.TI

-- E724 · EndWitnesses
B5.W.blk : List Corpus.Op

-- E725 · EndWitnesses
B5.W.uu : List Corpus.Op

-- E726 · EndWitnesses
B5.W.intoD (x : B5.AStep) : Bool

-- E727 · DestWitnesses
B5.W.touchesD (ds : List Nat) (x : B5.AStep) : Bool

-- E728 · DestWitnesses
B5.W.destReserved (ds : List Nat) (p : List B5.AStep) : Bool

-- E729 · DestWitnesses
B5.W.eD (ps : List (B4.KOp Nat)) : B5.IEdge

-- E730 · ExhaustWitnesses
B5.W.callSite (chk : CF.SProg CF.Toy.TI) :
  CF.SProg CF.Toy.TI

-- E731 · ExhaustWitnesses
B5.W.physical : CF.SProg CF.Toy.TI

-- E732 · ExhaustWitnesses
B5.W.depthLimit : CF.SProg CF.Toy.TI

-- E733 · ExhaustWitnesses
B5.W.kX : Access.K

-- E734 · ExhaustWitnesses
B5.W.instDecidableDeclaredDisjointKX (r r' : List Nat) :
  Decidable (B5.W.kX.DeclaredDisjoint r r')

-- E735 · ExhaustWitnesses
B5.W.instDecidablePredNatSharedMutableKX :
  DecidablePred B5.W.kX.SharedMutable

-- E736 · ExhaustWitnesses
B5.W.instDecidablePredNatPinnedKX : DecidablePred B5.W.kX.Pinned

-- E737 · ExhaustWitnesses
B5.W.instDecidablePredNatExternalDoneKX :
  DecidablePred B5.W.kX.ExternalDone

-- E738 · ExhaustWitnesses
B5.W.instDecidablePredNatDeallocableKX :
  DecidablePred B5.W.kX.Deallocable

-- E739 · ExhaustWitnesses
B5.W.instDecidableFreeCompatKX (p a : Nat) :
  Decidable (B5.W.kX.FreeCompat p a)

-- E740 · ExhaustWitnesses
B5.W.instDecidableSatisfiableKX (p : Nat) (ls : Access.LocalShape)
  (s : Access.S3) : Decidable (B5.W.kX.Satisfiable p ls s)

-- E741 · ExhaustWitnesses
B5.W.xq : List Corpus.Op

-- E742 · Boundary
B5.CEv : Type
  | B5.CEv.arg (n : Nat) : B5.CEv
  | B5.CEv.admitOk : B5.CEv
  | B5.CEv.admitFail : B5.CEv
  | B5.CEv.cancel : B5.CEv
  | B5.CEv.construct : B5.CEv
  | B5.CEv.consume (src : Nat) : B5.CEv
  | B5.CEv.yield_ : B5.CEv
  | B5.CEv.publish : B5.CEv
  | B5.CEv.start : B5.CEv
  | B5.CEv.trap : B5.CEv

-- E743 · Boundary
B5.CPh : Type
  | B5.CPh.prep : B5.CPh
  | B5.CPh.admitted : B5.CPh
  | B5.CPh.building : B5.CPh
  | B5.CPh.yielded : B5.CPh
  | B5.CPh.failed : B5.CPh
  | B5.CPh.trapped : B5.CPh
  | B5.CPh.done : B5.CPh

-- E744 · Boundary
B5.ccStep :
  B5.CPh → B5.CEv → Option B5.CPh

-- E745 · Boundary
B5.ccRun :
  B5.CPh → List B5.CEv → Option B5.CPh

-- E746 · Boundary
B5.prepEv : B5.CEv → Bool

-- E747 · CompositeWitnesses
B5.W.cancelled : CF.SProg CF.Toy.TI

-- E748 · CompositeWitnesses
B5.W.checkSite (chk : CF.SProg CF.Toy.TI) :
  CF.SProg CF.Toy.TI

-- E749 · CompositeWitnesses
B5.W.checkInAction : CF.SProg CF.Toy.TI

-- E750 · TermWitnesses
B5.W.srun (os : List Corpus.Op) : Option Arena.LState

-- E751 · TermWitnesses
B5.W.KN : Corpus.KD

-- E752 · TermWitnesses
B5.W.srun2 (os : List Corpus.Op) : Option Arena.LState

-- E753 · TermWitnesses
B5.W.statusClean (s : Access.S3) (p : Nat) : Bool

-- E754 · TermWitnesses
B5.W.entryStatus : List Corpus.Op
```

## 6. Obligations A1–F2

Prémisses noyau nommées des énoncés généraux :
- `DDSound k` ;
- `KInv s` (`WF3 ∧ Inv3 ∧ AnchorOrderHeld ∧ NoOrphan`), préservé par `op_preserves` ;
- `HeldAnchored s`, préservé par `op_preserves_heldAnchored` ;
- `AnchorsExist s` (décision 6), préservé par A573 ;
- un run d'un seul contexte (`ORun`, `ARun`) : l'interférence reste un paramètre du bloc B7.

Dans les témoins, ces invariants sont obtenus par `reachable_inv` (S1 §57) et `anchorsExist_reachable` (A609) sur l'état atteint, jamais décidés.

### 6.1 Table

| Obl. | Énoncé élaboré (Id) | Source | Statut | Prémisses | Niveau | Classe |
|---|---|---|---|---|---|---|
| A1 | Deux autorités distinctes à entrée existante tenues par des frames, chacune `ReleasePre` : chacun des retraits garde l'autre libérable et les deux ordres de `releaseEff` donnent des `S3` égaux (A551) ; corollaire sur `ReleaseStep` (A552). Contraste hors domaine : `held`, holder de 5 lu dans l'état (la place 2), 8, 8, arrêt à 8, accepté (9) (A564) ; l'hypothèse ne se lève pas pour une seule autorité (A565). | B5.5.4, S1 §62.1–§62.4 | `proved` | entrées `s.A[a]? = some x`, `s.A[b]? = some y`, holders `frame f`, `frame g`, `a ≠ b`, `ReleasePre s a`, `ReleasePre s b` ; ni mode, ni invariant global, ni absence de dérivation | 3 | général |
| A2 | Liste sans doublons d'autorités tenues par des frames, libérables (`ReleasableList`) : chaque retrait garde les restantes libérables (A553) ; tout ordre d'une sous-liste est un run accepté (A555) ; l'ordre inverse aussi (A556) ; toute permutation est acceptée et atteint le même état (A557, A558). Instances : trois réservations sur une feuille commune, sur feuilles communes et disjointes, sur feuilles disjointes, six ordres, projections d'activité et d'initialisation (A566–A569). Contraste : réservation dérivée d'une autre, parent d'abord arrêt à 5, ordre inverse accepté (7) (A570). | B5.5.3, B5.5.4 | `proved` | `ReleasableList s l` | 3 | général + instance |
| A3 | Limite de S1 §62.5 écrite dans la docstring du module `Release`, de A551 et des énoncés de liste ; aucune équivalence d'événements ni sous interférence n'est conclue de l'égalité de `S3`. La préservation des contrats d'abstraction est `open`, receveur : Spec 4 et les contrats d'abstraction (B5.5.4 [O]). Aucune extension sensible aux contrats n'est proposée. | B5.5.4 | `partial` | — | 3 | — |
| B1 | `desigDisc` (avec `dueOK`, `desigFrom`, `stepDesig`) : prédicat booléen sur un plan annoté ; `witMatch`, `witMatchAll` : correspondance des témoins et des opérandes réels. La docstring liste persistance, O5 distant, ancres indirectes survivantes, §62.5. | B5.5.2 | `proved` | — | 2 | définition |
| B2 | Par la racine 0 : ancres `[0]`, accepté (12) (A596) ; par la réservation 4 : ancres `[4]`, arrêt à 11 (A597) ; plans élaborés par `elabFail`, inchangé. La discipline admet le premier et refuse le second, avec les deux verdicts (A598). Cas supplémentaires et jumeaux : route (A599), ancre directe d'un O5 (A600), stockage par O8 (A601), témoin omis (A602), coïncidence place/autorité (A603), `nested` brut (A604). Points dus calculés sur les deux arêtes (A606). | B5.5.5 | `proved` | — | 2, 3 | instance par calcul |
| B3 | Sur tout préfixe accepté de l'intervalle d'une réservation d'un plan discipliné, depuis un état aux invariants hérités : `Due` pour la frame créatrice, pile égale à la pile créatrice surmontée des frames imbriquées du préfixe, `dueOK` sur la suite (A591, depuis A580 sur le noyau) ; couverture de `ResvRun` dérivée (A607) puis `ResvRun.preserve` appliqué avec ses prémisses exactes : feuille utilisable, initialisation inchangée, aucun `Modify` effectif (A608). Jumeau de cession : A605. | B5.5.1, B5.5.2 ; B4.4 | `proved` | `KInv s`, `HeldAnchored s`, `AnchorsExist s`, `DDSound k`, `r.ident = s.A.length`, O1 accepté de `s` à `s₁`, `dueOK r 0 (pre ++ more)`, aucune fin propre dans `pre`, `ORun k s₁ (kops pre) t` ; pour A608, aucune écriture partagée de `l` | 2, 3 | général |
| B4 | À la fin propre dans la frame propriétaire : la frame créatrice est de nouveau courante, les cinq composantes de `ReleasePre` valent et la fin a sa forme (A592, depuis A581) ; liste des réservations dues d'une frame : run de retraits en ordre inverse (A593, A582) ; composition à une arête interrompue (A618) ; corollaire : aucune ancre n'est une réservation due (A583), donc aucune ancre de la valeur livrée après un sous-appel achevé. Sans B1, le corollaire tombe : `nested` et l'arête par 4 donnent des ancres `[4]` (A595, A597). | B5.5.3, B5.5.4 | `proved` | celles de B3 ; ni `ReleasePre`, ni succès d'O3, ni couverture de `ResvRun` | 2, 3 | général |
| C1 | Arête d'erreur livrée élaborée (`elabEdge e1`) : `edgeOrder` et `desigDisc` vrais, accepté (25), retraits `[9, 8, 7]` contre acquisitions `[7, 8, 9]`, deux protocoles imbriqués dont l'un à deux réservations, `D` aux deux feuilles `Init` (A626) ; énoncé général (A625) appliqué au run (A629). Retrait avancé : refusé par `edgeOrder`, accepté par le noyau (25 et 26) (A630). Préfixes coupés : aucun n'est l'arête (A631), aucun O4 vers `D` (A687). Arête sans réservation due (A632). Erreur traitée localement : réservations englobantes gardées (A633). Requête non activable (A665), `trap` (A664, A689), `fail` (A690), `reject` (A597, A630). Voir 6.1.7. | B5.3.1–B5.3.3, B5.5.3, B5.1.2 | `partial` | pour A625 : `KInv`, `HeldAnchored`, `AnchorsExist`, `DDSound`, `desigDisc p`, `edgeOrder p`, `ARun k s (edgePre p) t`, `Depth 0 … = some 0` | 2, 3 | instance par calcul + général |
| C2 | Pour tout site `s` du fragment, l'élaboration de `match move` de référence égale l'élaboration de `try` (A637). Instances : résolution identité, directe, absente, ambiguë, de même forme non déclarée (A638) ; le site `try` donne l'arête (A639) ; construction par injection directe, feuille `Uninit` de variante inactive non transférable (arrêt à 2), écriture partielle (arrêt à 4) (A640) ; identité et effets de la charge vus par O4 (A641) ; autorité stockée qui suit la charge (A642) ; observation qui ne remplace pas l'extraction et conteneur résiduel (A643). | B5.3.1, B5.2.1, B5.2.2 | `proved` | aucune | 1, 3 | général + instance |
| C3 | Le plan d'un littéral crée exactement les O6 de ses productions imbriquées (A646). Instances : `f(move x, try g())` (A647), `transform(move x)` (A648), modification refusée et observation admise sous réservation, en accès et en O1 (A649), double déplacement direct : premier refus au second O1 `Modify` (arrêt à 8), footprint vide accepté (9), deux sources accepté (11) (A650), valeur anonyme à devoir refusée, poignée nommée admise (A651), `x = try f(x)` interrompu (A652). | B5.4, B5.3.4 | `proved` | aucune | 1, 2, 3 | général + instance |
| D1 | Voir 6.1.1. | B5.6.1, B5.6.2, B5.1.3 | `partial` | celles de `actions_order_run`, `exit_path_run`, `completion_path_run` | 2 | général + instance |
| D2 | Voir 6.1.2. | B5.1.4, B5.6.3, B5.6.4 | `partial` | — | 1, 3, 4 | définition + instance |
| D3 | Voir 6.1.3. | B5.3.3, B5.6.1, B5.6.2, B5.6.4, B5.6.5 | `partial` | — | 3 | instance par calcul |
| E1 | Pénurie physique : `trap` avant l'entrée, aucun pas ne suit ; compteur logique : erreur ordinaire ; admis (A689). Échecs explicites d'O14 (sous `kX`) et d'O18 : état d'entrée préservé, effets d'opérandes conservés, appelant qui continue, nouvel essai après reset accepté (9) (A690). Refus de préparation d'un contexte avant C5 : lignes d'admission de l'automate (A695, A697). Limites de pile réelles : `open`, receveur réalisation (B5.7.1 [H]). Voir 6.1.8. | B5.7 | `partial` | — | 3, 5 | instance par calcul |
| E2 | Voir 6.1.4. | B5.8 | `partial` | — | 2, 3 | général + instance |
| E3 | Voir 6.1.5. | B5.9 | `partial` | — | 3 | instance par calcul |
| F1 | Aucun énoncé Lean. Voir 6.1.6. | B5.10.1 | `partial` | — | — | conditionnel (non écrit) |
| F2 | Bilan de la section 6.3. | B5.10.2, B5.10.3 | `proved` | — | — | bilan |

Décompte : `proved` 9 (A1, A2, B1, B2, B3, B4, C2, C3, F2), `partial` 9 (A3, C1, D1, D2, D3, E1, E2, E3, F1), `refuted` 0, `open` 0, `blocking` 0. Comme au bloc B4 (B4.11.1), chaque ligne mesure la demande entière : une sous-exigence remplie seulement par un mandataire que ce rapport liste comme limite rend la ligne `partial`.

#### 6.1.1 D1

Établi, en réutilisant la machine du bloc B2 sans rien lui ajouter :
- table de sélection lue par `DeferFilter.sel` (A653) ; corps exécutés par `selectActs` égaux aux corps des occurrences sélectionnées, dans l'ordre (A654, A655) ; numéros distincts (A658) ;
- le pas de contrôle qui ferme une activation laisse dans son curseur `selectActs r.cls acts` : `Ordinary` à la complétion normale (A659), `Error` sur un transfert de la classe d'erreur (A660) ;
- `closure_under_reason` (A661, depuis `actions_order_run`) : les actions commencées pour l'item de fermeture sont les corps des `k` premières occurrences sélectionnées (aucune n'est rejouée) ; tant que l'item est là, il garde son motif et sa continuation et son curseur est le reste ; une fois retiré, toutes ont commencé ;
- `error_exit_path_run` (A662, depuis `exit_path_run`) : les activations retirées forment un préfixe de `exitItems`, du plus intérieur au plus extérieur ;
- `ordinary_completion_run` (A663, depuis `completion_path_run`).

Instances : `trap` dans la deuxième action (A664 : journal `[alloc 0, act 7, act 8]`, la première action achevée, la deuxième commencée, contexte piégé, aucun pas ne suit) ; attente sans rejeu (A665) ; occurrences imbriquées (A666) ; inscription partielle (A667) ; sélection du motif par l'alternative préparée (A668) ; bloc intérieur fermé sous `Ordinary` avant le retour d'erreur (A669) ; demande pendant une fermeture (A670) ; prémisses de A661 habitées (A672) ; discriminant corrompu (A673).

Non établi (`open`, receveur : référence du bloc B3 et bloc B8 pour la trace) : au plus une occurrence sélectionnée en cours par niveau (les items au-dessus de l'item de fermeture ne sont pas décrits par les énoncés du bloc B2 employés) ; la trace ne distingue pas la conclusion d'une action de son début (`startedOn` donne les débuts) ; complétude conditionnelle des projections au premier atterrissage. Ce sont des propriétés de contrôle : rien n'en est déduit sur la terminaison ni la sûreté mémoire.

#### 6.1.2 D2

Établi : `t2` est un contrôle booléen de formation (E710, avec `t2L`, `t2S`, `t2O`) et `t1` une relation booléenne (E717) ; une liaison satisfait T2 quel que soit le type (A674) ; l'action directe d'un `defer` ou d'un `errdefer` n'est pas récupérable (A675). Jumeaux (A676) : instruction nue refusée contre liaison admise ; action directe d'un `defer`, d'un `errdefer`, refusées, contre bloc avec `match` ; bloc contenant une instruction nue ; bloc dont la valeur rendue est abandonnée ; sujet d'un `is` admis ; liaison jamais inspectée admise. `try` dont le retour quitterait une action : mal formé dans l'action d'un `defer` et d'un `errdefer`, bien formé dans une fonction appelée (A677). Liaison qui passe T2 puis échoue à la frontière de ressource : T2 vrai, puis `dutyTop ++ [pin 3, exit]` arrêt à 5, jumeau accepté (7) (A678). T1 (A679) : succès qui termine le devoir et erreur qui le porte, satisfaisants ; erreur qui laisse le devoir sur le receveur, refusée ; préfixe sans retour : n'acquitte rien. Ouvrir, écrire, fermer (A680) : sans bloc intérieur, l'`errdefer` sélectionné porte sur une source déplacée (arrêt à 12) ; avec le bloc, accepté (11), et la machine du bloc B2 exécute les deux chemins (`owcBlock`, `owcFlat`).

Non établi : le devoir est un pin dynamique mandataire (décision 9). `TermContract`/`EndOK` (B2.3.2) n'est pas instancié et `EndAdmissible` n'a pas d'instance exploitable : `open`, obstacle : aucune instance de contrat de terminaison sur l'interface du noyau ; receveur : modèle de types de Spec 4 et bloc B6, avec B2-R08 et la référence du bloc B3.

#### 6.1.3 D3

Établi par instances : action ignorée dont la préparation demande encore une disposition (A684) ; O13 effectif d'une unité jamais initialisée (accepté (4)), fins partielles et conjointes, pin et O5 distant qui bloquent la fin, aucun contact après la fin, lecture indépendante admise, empreinte vide (A685) ; dépendance O5 contre autorité stockée O8 (A681) ; reset avec bloc et dépendant (A682) ; erreur survivante dépendante d'un bloc contre diagnostic copié (arrêt à 8, accepté (9)) (A683) ; chaque pin dynamique demande son O16 (A686) ; aucun O4 vers `D` dans un préfixe coupé de l'arête (A687) ; atteinte indirecte de `D` (A688) ; stabilité de `P` (A673) ; livraison finale (A626).

Non établi : `StorageEnded`, `NoInvalidSurvivor`, `TerminationObligationsSatisfied`, `BindingsClosed`, `ContinuationReady` ne sont pas dérivés (`open`, receveur : référence du bloc B3 pour B2-R03/H20, bloc B8 pour la composition) ; le porteur de taille nulle n'est représenté que par une empreinte vide (décision 11).

#### 6.1.4 E2

Établi : l'observation volontaire rend une erreur ordinaire, sa propagation sélectionne `Error` et l'`errdefer` s'exécute ; la même erreur dans une action se traite sur place (A696) ; une demande pendant une fermeture ne change rien (A670). Aucun point d'observation : après O6, l'élaboration du bloc B4 ne produit que des pas d'installation (A691) ; l'arête d'erreur livrée finit par son O4 puis O7, sans pas entre eux (A692). Coupures de B5.8.2 sur le candidat de référence, avec jumeaux (A697) ; un échec n'expose aucun événement de construction, de consommation, de cession, de publication ni de démarrage (A695).

Partiel : A691 n'est pas relié à la sortie de `callStep` et ne couvre que la partie de l'intervalle d'entrée qui suit O6 ; A692 vaut par calcul sur l'élaboration de B5 ; l'automate est abstrait (décision 13). Aucun raffinement de C5, aucune preuve de publication ni de progression : OB-C09 reste au bloc B7, OB-C14 reste distinct.

#### 6.1.5 E3

Établi : la base ne sort jamais ; un local pinned bloque la sortie et la fin d'usage ; sortie acceptée après le retrait du pin (A698). Place statique pinned qui survit au retour de l'entrée (A699), avec le préfixe accepté et le verdict du pas suivant (A700) ; sous `kB`, le run `[enter [] [lf], write 0 [0], pin 0, unpin 0]` aboutit ; sous `KN`, il n'aboutit pas (`isSome = false`), et le pin statique survit au retour sous `KN` (A701). A701 ne localise pas le pas qui échoue et ne distingue pas `reject` de `fail`. Statut final de l'entrée propre, et ses trois jumeaux refusés : dépendance, autorité stockée, pin (A703).

Partiel : « un descendant dépendant d'un local mourant interdit déjà O7 » n'est pas atteint : dans les séquences de A702, la dépendance d'un local extérieur sur un local intérieur est rejetée dès sa création (O5, arrêt à 4), de même que le stockage (O8, arrêt à 4) ; la dépendance inverse est acceptée et la frame intérieure sort (6). Les contrastes de CF-T61 sur les enfants vivants restent `open` (receveur : bloc B7 et Spec 9). `ExternallyQuiescent` reste une propriété du contrat d'hébergement (B5.9.2 [O]). Les états construits sont des états mémoire du noyau ; aucune configuration de contrôle n'est atteinte sous `EndedCoherent`.

#### 6.1.6 F1

Aucun théorème de composition n'est écrit. Résultats plus faibles, distincts de l'obligation :
- absence de `reject` sur les retraits dus d'une arête interrompue, sous la discipline et `edgeOrder`, depuis les invariants hérités (A618, A625) : c'est une part de l'absence de `PendingReject` pour les opérations de fermeture demandées ;
- `DeferredActionsResolved`, partiellement : au retrait de l'item de fermeture, toutes les occurrences sélectionnées ont commencé, sans rejeu (A661) ;
- `StorageEnded` n'est établi que par `close_post` du bloc B2 sur l'instance de référence, hors de B5.

`NoInvalidSurvivor`, `TerminationObligationsSatisfied`, `BindingsClosed`, `ContinuationReady`, la justification d'O7, C6 ou C7 et l'ordre des événements : `open`. Obstacles : pas de simulation du corps sur les préfixes et les issues (L5, référence du bloc B3), pas de transport des effets ni de couverture des plans (L9, B4-O19), pas de stabilité sous interférence (bloc B7). Receveurs : référence du bloc B3, blocs B7 et B8.

#### 6.1.7 C1

Établi : l'arête élaborée et exécutée jusqu'au bout, ses exigences de forme (deux réservations dans un protocole, deux protocoles imbriqués, retraits en ordre inverse d'acquisition distinct de l'ordre textuel, O4 du conteneur entier), l'énoncé général des retraits (A625) et son application (A629), le retrait avancé (A630), les préfixes coupés (A631, A687) et le traitement local (A633).

Partiel : la sélection du motif `Error` n'est pas reliée au plan de l'arête ; elle est établie sur la machine du bloc B2 (D1), sans correspondance construite avec `elabEdge`. La requête non activable n'est exercée que sur la machine jouet du bloc B2 (décision 15). `fail` et `trap` sont des témoins séparés, hors de l'arête (A664, A689, A690).

#### 6.1.8 E1

Établi : pénurie physique contre compteur logique et admission (A689) ; échecs explicites d'O14 et d'O18 avec état d'entrée préservé et effets d'opérandes conservés (A690). Aucun `fail` de noyau n'est ajouté ; le contrôle d'admission est distinct de la preuve de budget (B5.7.1 [H]).

Partiel : le refus de préparation d'un contexte avant C5 n'est représenté que par l'automate abstrait de création composite (décision 13), le même qui rend E2 `partial` ; la pénurie physique est une branche abstraite de la machine jouet (décision 12).

### 6.2 Énoncés élaborés des théorèmes

Sortie de `PrettyPrinter.ppSignature` sur chaque théorème écrit (outil hors dépôt), mêmes abréviations qu'en 5.5. Les arguments de preuve dans les termes s'affichent `⋯`.

```lean
-- A546 · Release
B5.releaseEff_frame {s : Access.S3} {a f : Nat}
  {x : Access.Authority} (hx : s.A[a]? = some x)
  (hf : x.holder = Access.Holder.frame f) :
  Access.releaseEff s a =
    { F := s.F, nF := s.nF, P := s.P, I := s.I,
      A :=
        s.A.set a
          { mode := x.mode, origin := x.origin, footprint := x.footprint, holder := x.holder,
            active := false },
      D := s.D, dead := s.dead, pins := s.pins }

-- A547 · Release
B5.release_get_ne {s : Access.S3} {a b : Nat} (hab : a ≠ b) :
  (Access.releaseEff s a).A[b]? = s.A[b]?

-- A548 · Release
B5.frameHeld_release {s : Access.S3} {a b : Nat}
  (h : B5.FrameHeld s b) :
  B5.FrameHeld (Access.releaseEff s a) b

-- A549 · Release
B5.releasePre_after_frame {s : Access.S3} {a b f g : Nat}
  {x y : Access.Authority} (hab : a ≠ b) (hx : s.A[a]? = some x)
  (hf : x.holder = Access.Holder.frame f) (hy : s.A[b]? = some y)
  (hg : y.holder = Access.Holder.frame g)
  (hb : Access.ReleasePre s b) :
  Access.ReleasePre (Access.releaseEff s a) b

-- A550 · Release
B5.release_comm_frame {s : Access.S3} {a b f g : Nat}
  {x y : Access.Authority} (hab : a ≠ b) (hx : s.A[a]? = some x)
  (hf : x.holder = Access.Holder.frame f) (hy : s.A[b]? = some y)
  (hg : y.holder = Access.Holder.frame g) :
  Access.releaseEff (Access.releaseEff s a) b =
    Access.releaseEff (Access.releaseEff s b) a

-- A551 · Release
B5.release_commute_frame_held {s : Access.S3} {a b f g : Nat}
  {x y : Access.Authority} (hab : a ≠ b) (hx : s.A[a]? = some x)
  (hf : x.holder = Access.Holder.frame f) (hy : s.A[b]? = some y)
  (hg : y.holder = Access.Holder.frame g)
  (ha : Access.ReleasePre s a) (hb : Access.ReleasePre s b) :
  Access.ReleasePre (Access.releaseEff s a) b ∧
    Access.ReleasePre (Access.releaseEff s b) a ∧
      Access.releaseEff (Access.releaseEff s a) b =
        Access.releaseEff (Access.releaseEff s b) a

-- A552 · Release
B5.releaseStep_commute_frame_held {s t t' : Access.S3}
  {a b f g : Nat} {x y : Access.Authority} (hab : a ≠ b) (hx : s.A[a]? = some x)
  (hf : x.holder = Access.Holder.frame f) (hy : s.A[b]? = some y)
  (hg : y.holder = Access.Holder.frame g)
  (ha : Access.ReleaseStep a s (Access.Outcome3.ok t))
  (hb : Access.ReleaseStep b s (Access.Outcome3.ok t')) :
  ∃ u,
    Access.ReleaseStep b t (Access.Outcome3.ok u) ∧
      Access.ReleaseStep a t' (Access.Outcome3.ok u)

-- A553 · Release
B5.release_list_keeps {s : Access.S3} {l : List Nat}
  (h : B5.ReleasableList s l) (a : Nat) :
  a ∈ l →
    ∀ (b : Nat),
      b ∈ l →
        a ≠ b →
          Access.ReleasePre (Access.releaseEff s a) b ∧
            B5.FrameHeld (Access.releaseEff s a) b

-- A554 · Release
B5.release_run_of {s : Access.S3} {l : List Nat} :
  l.Nodup →
    (∀ (a : Nat),
        a ∈ l → B5.FrameHeld s a ∧ Access.ReleasePre s a) →
      B5.ReleaseRun s l (B5.releaseAll s l)

-- A555 · Release
B5.release_list_run {s : Access.S3} {l : List Nat}
  (h : B5.ReleasableList s l) {l' : List Nat} (hn : l'.Nodup)
  (hsub : ∀ (a : Nat), a ∈ l' → a ∈ l) :
  B5.ReleaseRun s l' (B5.releaseAll s l')

-- A556 · Release
B5.release_list_reverse {s : Access.S3} {l : List Nat}
  (h : B5.ReleasableList s l) :
  B5.ReleaseRun s l.reverse (B5.releaseAll s l.reverse)

-- A557 · Release
B5.releaseAll_perm {l₁ l₂ : List Nat} (hp : l₁.Perm l₂)
  {s : Access.S3} :
  (∀ (a : Nat), a ∈ l₁ → B5.FrameHeld s a) →
    B5.releaseAll s l₁ = B5.releaseAll s l₂

-- A558 · Release
B5.release_list_perm {s : Access.S3} {l : List Nat}
  (h : B5.ReleasableList s l) {l' : List Nat} (hp : l'.Perm l) :
  B5.ReleaseRun s l' (B5.releaseAll s l') ∧
    B5.releaseAll s l' = B5.releaseAll s l

-- A559 · WitnessBase
B5.W.frameHeld_of_B {s : Access.S3} {a : Nat}
  (h : B5.W.frameHeldB s a = true) : B5.FrameHeld s a

-- A560 · WitnessBase
B5.W.not_frameHeld_of_B {s : Access.S3} {a : Nat}
  (h : B5.W.frameHeldB s a = false) : ¬B5.FrameHeld s a

-- A561 · WitnessBase
B5.W.releasable_of_B {s : Access.S3} {l : List Nat}
  (h : B5.W.releasableB s l = true) : B5.ReleasableList s l

-- A562 · WitnessBase
B5.W.of_kst {os : List Corpus.Op} {p : Access.S3 → Bool}
  (h : Option.map p (B5.W.kst os) = some true) :
  ∃ s, B5.W.kst os = some s ∧ p s = true

-- A563 · ReleaseWitnesses
B5.W.release_order_is_not_observable_between_sibling_reservations :
  B4.obs
        (B5.W.two ++ [Corpus.Op.release 4, Corpus.Op.release 5]) =
      B4.Obs.accepted 7 ∧
    B4.obs
          (B5.W.two ++ [Corpus.Op.release 5, Corpus.Op.release 4]) =
        B4.Obs.accepted 7 ∧
      B5.W.acts
            (B5.W.two ++ [Corpus.Op.release 4, Corpus.Op.release 5]) =
          B5.W.acts
            (B5.W.two ++ [Corpus.Op.release 5, Corpus.Op.release 4]) ∧
        B5.W.inis
              (B5.W.two ++ [Corpus.Op.release 4, Corpus.Op.release 5]) =
            B5.W.inis
              (B5.W.two ++ [Corpus.Op.release 5, Corpus.Op.release 4]) ∧
          B4.obs
                (B5.W.same ++
                  [Corpus.Op.release 4, Corpus.Op.release 5, Corpus.Op.write 0 [0]]) =
              B4.Obs.accepted 8 ∧
            B4.obs
                  (B5.W.same ++
                    [Corpus.Op.release 5, Corpus.Op.release 4, Corpus.Op.write 0 [0]]) =
                B4.Obs.accepted 8 ∧
              B5.W.acts
                    (B5.W.same ++
                      [Corpus.Op.release 4, Corpus.Op.release 5]) =
                  B5.W.acts
                    (B5.W.same ++
                      [Corpus.Op.release 5, Corpus.Op.release 4]) ∧
                B4.obs
                      (B5.W.same ++
                        [Corpus.Op.release 4, Corpus.Op.write 0 [0]]) =
                    B4.Obs.stopped 6 Corpus.Verdict.reject ∧
                  B4.obs
                      (B5.W.same ++
                        [Corpus.Op.release 5, Corpus.Op.write 0 [0]]) =
                    B4.Obs.stopped 6 Corpus.Verdict.reject

-- A564 · ReleaseWitnesses
B5.W.release_of_a_place_held_authority_does_not_commute :
  B5.W.hold B5.W.held 4 =
      some (Access.Holder.frame 2) ∧
    B5.W.hold B5.W.held 5 =
        some (Access.Holder.place 2) ∧
      B4.obs (B5.W.held ++ [Corpus.Op.release 4]) =
          B4.Obs.accepted 8 ∧
        B4.obs (B5.W.held ++ [Corpus.Op.release 5]) =
            B4.Obs.accepted 8 ∧
          B4.obs
                (B5.W.held ++ [Corpus.Op.release 4, Corpus.Op.release 5]) =
              B4.Obs.stopped 8 Corpus.Verdict.reject ∧
            B4.obs
                (B5.W.held ++ [Corpus.Op.release 5, Corpus.Op.release 4]) =
              B4.Obs.accepted 9

-- A565 · ReleaseWitnesses
B5.W.holder_hypothesis_cannot_be_lifted_for_one_authority :
  ∃ s,
    B5.W.kst B5.W.held = some s ∧
      B5.FrameHeld s 4 ∧
        ¬B5.FrameHeld s 5 ∧
          Access.ReleasePre s 4 ∧
            Access.ReleasePre s 5 ∧
              ¬Access.ReleasePre (Access.releaseEff s 4) 5 ∧
                Access.ReleasePre (Access.releaseEff s 5) 4

-- A566 · ReleaseWitnesses
B5.W.three_reservations_over_a_common_leaf :
  (∃ s,
      B5.W.kst B5.W.common3 = some s ∧
        B5.ReleasableList s [4, 5, 6]) ∧
    (B5.W.orders3.all fun l =>
          B4.obs (B5.W.common3 ++ B5.W.rels l) ==
            B4.Obs.accepted 9) =
        true ∧
      (B5.W.orders3.all fun l =>
            B5.W.acts
                (B5.W.common3 ++ B5.W.rels l) ==
              B5.W.acts
                (B5.W.common3 ++ B5.W.rels [6, 5, 4])) =
          true ∧
        (B5.W.orders3.all fun l =>
              B5.W.inis
                  (B5.W.common3 ++ B5.W.rels l) ==
                B5.W.inis
                  (B5.W.common3 ++ B5.W.rels [6, 5, 4])) =
            true ∧
          B5.W.acts
                (B5.W.common3 ++ B5.W.rels [6, 5, 4]) =
              [some true, some true, some true, some true, some false, some false, some false,
                none] ∧
            B4.obs
                  (B5.W.common3 ++ B5.W.rels [6, 5] ++
                    [Corpus.Op.write 0 [0]]) =
                B4.Obs.stopped 8 Corpus.Verdict.reject ∧
              B4.obs
                  (B5.W.common3 ++ B5.W.rels [6, 5, 4] ++
                    [Corpus.Op.write 0 [0]]) =
                B4.Obs.accepted 10

-- A567 · ReleaseWitnesses
B5.W.three_reservations_over_common_and_disjoint_leaves :
  (∃ s,
      B5.W.kst B5.W.mixed3 = some s ∧
        B5.ReleasableList s [4, 5, 6]) ∧
    (B5.W.orders3.all fun l =>
          B4.obs (B5.W.mixed3 ++ B5.W.rels l) ==
            B4.Obs.accepted 9) =
        true ∧
      (B5.W.orders3.all fun l =>
            B5.W.acts
                (B5.W.mixed3 ++ B5.W.rels l) ==
              B5.W.acts
                (B5.W.mixed3 ++ B5.W.rels [6, 5, 4])) =
          true ∧
        (B5.W.orders3.all fun l =>
              B5.W.inis
                  (B5.W.mixed3 ++ B5.W.rels l) ==
                B5.W.inis
                  (B5.W.mixed3 ++ B5.W.rels [6, 5, 4])) =
            true ∧
          B4.obs
                (B5.W.mixed3 ++ B5.W.rels [6, 5] ++
                  [Corpus.Op.write 0 [0]]) =
              B4.Obs.stopped 8 Corpus.Verdict.reject ∧
            B4.obs
                  (B5.W.mixed3 ++ B5.W.rels [6, 5] ++
                    [Corpus.Op.write 1 [1]]) =
                B4.Obs.accepted 9 ∧
              B4.obs
                  (B5.W.mixed3 ++ B5.W.rels [6, 5, 4] ++
                    [Corpus.Op.write 0 [0]]) =
                B4.Obs.accepted 10

-- A568 · ReleaseWitnesses
B5.W.three_reservations_over_disjoint_leaves :
  (∃ s,
      B5.W.kst B5.W.disjoint3 = some s ∧
        B5.ReleasableList s [4, 5, 6]) ∧
    (B5.W.orders3.all fun l =>
          B4.obs (B5.W.disjoint3 ++ B5.W.rels l) ==
            B4.Obs.accepted 10) =
        true ∧
      (B5.W.orders3.all fun l =>
            B5.W.acts
                (B5.W.disjoint3 ++ B5.W.rels l) ==
              B5.W.acts
                (B5.W.disjoint3 ++ B5.W.rels [6, 5, 4])) =
          true ∧
        (B5.W.orders3.all fun l =>
              B5.W.inis
                  (B5.W.disjoint3 ++ B5.W.rels l) ==
                B5.W.inis
                  (B5.W.disjoint3 ++ B5.W.rels [6, 5, 4])) =
            true ∧
          B4.obs
                (B5.W.disjoint3 ++ B5.W.rels [6] ++
                  [Corpus.Op.write 2 [2]]) =
              B4.Obs.accepted 9 ∧
            B4.obs
                (B5.W.disjoint3 ++ B5.W.rels [6] ++
                  [Corpus.Op.write 1 [1]]) =
              B4.Obs.stopped 8 Corpus.Verdict.reject

-- A569 · ReleaseWitnesses
B5.W.three_reservations_reverse_and_permutations :
  ∃ s,
    B5.W.kst B5.W.common3 = some s ∧
      B5.ReleaseRun s [6, 5, 4] (B5.releaseAll s [4, 5, 6]) ∧
        ∀ (l : List Nat),
          l ∈ B5.W.orders3 →
            B5.ReleaseRun s l (B5.releaseAll s [4, 5, 6])

-- A570 · ReleaseWitnesses
B5.W.release_of_a_reservation_with_a_live_derivative_is_rejected :
  B4.obs
        (B5.W.pre ++
          [Corpus.Op.derive 0 [0] Access.Mode.observe,
            Corpus.Op.derive 4 [0] Access.Mode.observe,
            Corpus.Op.release 4]) =
      B4.Obs.stopped 5 Corpus.Verdict.reject ∧
    B4.obs
          (B5.W.pre ++
            [Corpus.Op.derive 0 [0] Access.Mode.observe,
              Corpus.Op.derive 4 [0] Access.Mode.observe,
              Corpus.Op.release 5, Corpus.Op.release 4]) =
        B4.Obs.accepted 7 ∧
      ∃ s,
        B5.W.kst
              (B5.W.pre ++
                [Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.derive 4 [0] Access.Mode.observe]) =
            some s ∧
          ¬Access.ReleasePre s 4 ∧
            Access.ReleasePre s 5 ∧
              Access.ReleasePre (Access.releaseEff s 5) 4

-- A571 · Persist
B5.anchorsExist_init (st : Access.Statics) :
  B5.AnchorsExist (Access.S3.init st)

-- A572 · Persist
B5.length_le_of_append {s s' : Access.S3}
  {B : List Access.Authority} (hA : s'.A = s.A ++ B) : s.A.length ≤ s'.A.length

-- A573 · Persist
B5.anchorsExist_step {k : Access.K}
  {s s' : Access.S3} {op : Access.KernelOp}
  (h : B5.AnchorsExist s)
  (hop : Access.KernelOp.Step k op s (Access.Outcome3.ok s')) :
  B5.AnchorsExist s'

-- A574 · Persist
B5.due_of_same {s s' : Access.S3} {a f : Nat}
  (h : B5.Due s a f) (hA : s'.A[a]? = s.A[a]?) (hF : f ∈ s'.F)
  (hanc : s'.ancs = s.ancs) (hD : ∀ (q : Nat), a ∈ s'.D q → ∃ q', a ∈ s.D q') :
  B5.Due s' a f

-- A575 · Persist
B5.noDesc_extend {s s' : Access.S3} {a : Nat}
  {B : List Access.Authority} (hA : s'.A = s.A ++ B)
  (h : ∀ (j : Nat), ¬a ∈ s.ancs j)
  (hB :
    ∀ (z : Access.Authority),
      z ∈ B → z.origin = none ∨ ∃ src, z.origin = some src ∧ src ≠ a ∧ src < s.A.length)
  (j : Nat) : ¬a ∈ s'.ancs j

-- A576 · Persist
B5.due_acquire {s : Access.S3} {src : Nat} {region : List Nat}
  (hw : Access.WF3 s) (he : B5.AnchorsExist s)
  (hpre : Access.DerivePre s src region Access.Mode.observe) :
  B5.Due
    (Access.deriveEff s src region Access.Mode.observe) s.A.length
    s.top

-- A577 · Persist
B5.due_not_freed {k : Access.K} {s : Access.S3}
  {a f p g : Nat} (hinv : Access.KInv s) (h : B5.Due s a f)
  (hpre : Access.FreePre k s p g) {y : Access.Authority}
  (hy : s.A[a]? = some y) : ¬∃ l, l ∈ y.footprint ∧ Access.FreedPlace s.P p l

-- A578 · Persist
B5.due_step {k : Access.K} {s s' : Access.S3}
  {op : Access.KernelOp} {a f : Nat} (hinv : Access.KInv s)
  (h : B5.Due s a f)
  (hop : Access.KernelOp.Step k op s (Access.Outcome3.ok s'))
  (hn : ¬B5.Breaks a op)
  (hx : op = Access.KernelOp.exit → f ≠ s.top) : B5.Due s' a f

-- A579 · Persist
B5.step_F {k : Access.K} {s s' : Access.S3}
  {op : Access.KernelOp}
  (hop : Access.KernelOp.Step k op s (Access.Outcome3.ok s'))
  (he :
    ∀ (ps : List Nat) (ls : Access.LocalShape),
      op ≠ Access.KernelOp.enter ps ls)
  (hx : op ≠ Access.KernelOp.exit) : s'.F = s.F

-- A580 · Persist
B5.due_run {k : Access.K} {a f : Nat}
  (hdd : Access.DDSound k) {G : List Nat} (hG : G.head? = some f)
  {s s' : Access.S3} {ops : List Access.KernelOp} {d e : Nat} :
  B5.ORun k s ops s' →
    Access.KInv s →
      Access.HeldAnchored s →
        B5.Due s a f →
          (∃ fs, s.F = fs ++ G ∧ List.length fs = d) →
            (∀ (op : Access.KernelOp), op ∈ ops → ¬B5.Breaks a op) →
              B5.Depth d ops = some e →
                Access.KInv s' ∧
                  Access.HeldAnchored s' ∧
                    B5.Due s' a f ∧ ∃ fs, s'.F = fs ++ G ∧ List.length fs = e

-- A581 · Persist
B5.due_releasePre {s : Access.S3} {a f : Nat}
  (h : B5.Due s a f) (ht : s.top = f) : Access.ReleasePre s a

-- A582 · Persist
B5.due_release_list {s : Access.S3} {f : Nat} {l : List Nat}
  (hn : l.Nodup) (h : ∀ (a : Nat), a ∈ l → B5.Due s a f) (ht : s.top = f) :
  B5.ReleasableList s l

-- A583 · Persist
B5.due_not_anchor {s : Access.S3} {a f : Nat}
  (h : B5.Due s a f) (q : Nat) : ¬a ∈ s.D q

-- A584 · PlanKernel
B5.breaks_desig {a : Nat} {o : B4.KOp Nat}
  (h : B5.Breaks a (B5.kop o)) : a ∈ o.auths

-- A585 · PlanKernel
B5.not_breaks {a : Nat} {s : B4.PStep Nat}
  (h : B5.stepDesig a s = false) :
  ¬B5.Breaks a (B5.kop s.op)

-- A586 · PlanKernel
B5.depth_kop_cons (o : B4.KOp Nat)
  (l : List Access.KernelOp) (d : Nat) :
  B5.Depth d (B5.kop o :: l) =
    match B5.depthStep o d with
    | some d' => B5.Depth d' l
    | none => none

-- A587 · PlanKernel
B5.depth_append (l₁ l₂ : List Access.KernelOp) (d : Nat) :
  B5.Depth d (l₁ ++ l₂) =
    (B5.Depth d l₁).bind fun e => B5.Depth e l₂

-- A588 · PlanKernel
B5.dueOK_pre {r : B5.RKey}
  (pre more : List B5.AStep) (d : Nat) :
  B5.dueOK r d (pre ++ more) = true →
    (∀ (x : B5.AStep), x ∈ pre → B5.AStep.endsR r x = false) →
      (∀ (x : B5.AStep),
          x ∈ pre → B5.stepDesig r.ident x.st = false) ∧
        ∃ e,
          B5.Depth d (B5.kops pre) = some e ∧
            B5.dueOK r e more = true

-- A589 · PlanKernel
B5.dueOK_end {r : B5.RKey} {d : Nat} {x : B5.AStep}
  {more : List B5.AStep} (h : B5.dueOK r d (x :: more) = true)
  (hx : B5.AStep.endsR r x = true) :
  d = 0 ∧ B5.AStep.endShape r x = true

-- A590 · PlanKernel
B5.desigFrom_at {r : B5.RKey} {x : B5.AStep}
  (pre rest : List B5.AStep) :
  B5.desigFrom (pre ++ x :: rest) = true →
    x.role = B5.Role.acquire r →
      (∃ src fp,
          x.st.op = B4.KOp.derive src fp B4.KMode.observe ∧
            src ≠ r.ident) ∧
        B5.dueOK r 0 rest = true

-- A591 · PlanKernel
B5.plan_persist {k : Access.K}
  (hdd : Access.DDSound k) {s s₁ t : Access.S3}
  {r : B5.RKey} {src : Nat} {fp : List Nat} (hinv : Access.KInv s)
  (hh : Access.HeldAnchored s) (he : B5.AnchorsExist s)
  (hid : r.ident = s.A.length)
  (h₁ :
    Access.KernelOp.Step k
      (Access.KernelOp.derive src fp Access.Mode.observe) s
      (Access.Outcome3.ok s₁))
  {pre more : List B5.AStep}
  (hdue : B5.dueOK r 0 (pre ++ more) = true)
  (hpre : ∀ (x : B5.AStep), x ∈ pre → B5.AStep.endsR r x = false)
  (hrun : B5.ORun k s₁ (B5.kops pre) t) :
  B5.Due t r.ident s.top ∧
    ∃ e fs, t.F = fs ++ s₁.F ∧ List.length fs = e ∧ B5.dueOK r e more = true

-- A592 · PlanKernel
B5.plan_release_at_end {k : Access.K}
  (hdd : Access.DDSound k) {s s₁ t : Access.S3}
  {r : B5.RKey} {src : Nat} {fp : List Nat} (hinv : Access.KInv s)
  (hh : Access.HeldAnchored s) (he : B5.AnchorsExist s)
  (hid : r.ident = s.A.length)
  (h₁ :
    Access.KernelOp.Step k
      (Access.KernelOp.derive src fp Access.Mode.observe) s
      (Access.Outcome3.ok s₁))
  {pre more : List B5.AStep} {x : B5.AStep}
  (hdue : B5.dueOK r 0 (pre ++ x :: more) = true)
  (hpre : ∀ (y : B5.AStep), y ∈ pre → B5.AStep.endsR r y = false)
  (hx : B5.AStep.endsR r x = true)
  (hrun : B5.ORun k s₁ (B5.kops pre) t) :
  B5.Due t r.ident s.top ∧
    t.top = s.top ∧
      Access.ReleasePre t r.ident ∧ B5.AStep.endShape r x = true

-- A593 · PlanKernel
B5.plan_release_list {t : Access.S3} {f : Nat} {l : List Nat}
  (hn : l.Nodup) (h : ∀ (a : Nat), a ∈ l → B5.Due t a f) (ht : t.top = f) :
  B5.ReleaseRun t l.reverse (B5.releaseAll t l.reverse)

-- A594 · DesigWitnesses
B5.W.anchor_on_a_reservation_blocks_its_release :
  B5.W.dep
        (B5.W.pre ++
          [Corpus.Op.derive 0 [0] Access.Mode.observe,
            Corpus.Op.write 2 [2], Corpus.Op.depend 2 4])
        2 =
      some [4] ∧
    B4.obs
          (B5.W.pre ++
            [Corpus.Op.derive 0 [0] Access.Mode.observe,
              Corpus.Op.write 2 [2], Corpus.Op.depend 2 4, Corpus.Op.release 4]) =
        B4.Obs.stopped 6 Corpus.Verdict.reject ∧
      B4.obs
          (B5.W.pre ++
            [Corpus.Op.derive 0 [0] Access.Mode.observe,
              Corpus.Op.write 2 [2], Corpus.Op.depend 2 4, Corpus.Op.endUse 2,
              Corpus.Op.release 4]) =
        B4.Obs.accepted 8

-- A595 · DesigWitnesses
B5.W.parameter_derived_from_a_reservation_reanchors_on_it :
  B4.obs B5.W.nested = B4.Obs.accepted 11 ∧
    B5.W.dep B5.W.nested 2 = some [4] ∧
      B4.obs (B5.W.nested ++ [Corpus.Op.release 4]) =
          B4.Obs.stopped 11 Corpus.Verdict.reject ∧
        B4.obs
              (B5.W.nested ++
                [Corpus.Op.transfer 2 3, Corpus.Op.release 4]) =
            B4.Obs.stopped 12 Corpus.Verdict.reject ∧
          B4.obs
              (B5.W.nested ++ [Corpus.Op.endUse 2, Corpus.Op.release 4]) =
            B4.Obs.accepted 13

-- A596 · DesigWitnesses
B5.W.designation_through_the_root_gives_an_accepted_edge :
  B5.W.edge 0 =
    some
      ([B4.KOp.derive 0 [0] B4.KMode.observe,
          B4.KOp.derive 0 [0] B4.KMode.observe,
          B4.KOp.derive 2 [2] B4.KMode.modify,
          B4.KOp.enter [5, 6] [(none, 0)], B4.KOp.write 7 [4],
          B4.KOp.depend 4 5, B4.KOp.transfer 4 2,
          B4.KOp.exit, B4.KOp.release 4],
        B4.Obs.accepted 12, [0])

-- A597 · DesigWitnesses
B5.W.designation_through_a_live_reservation_is_elaborated_and_blocks_the_withdrawal :
  B5.W.edge 4 =
    some
      ([B4.KOp.derive 0 [0] B4.KMode.observe,
          B4.KOp.derive 4 [0] B4.KMode.observe,
          B4.KOp.derive 2 [2] B4.KMode.modify,
          B4.KOp.enter [5, 6] [(none, 0)], B4.KOp.write 7 [4],
          B4.KOp.depend 4 5, B4.KOp.transfer 4 2,
          B4.KOp.exit, B4.KOp.release 4],
        B4.Obs.stopped 11 Corpus.Verdict.reject, [4])

-- A598 · DesigWitnesses
B5.W.discipline_admits_the_root_edge_and_refuses_the_reservation_edge :
  Option.map
        (fun p =>
          B5.AStep.erase
              (B5.W.ann B5.W.edgeRoles p) ==
            p)
        (B5.W.rawEdge 0) =
      some true ∧
    Option.map
          (fun p =>
            B5.AStep.erase
                (B5.W.ann B5.W.edgeRoles p) ==
              p)
          (B5.W.rawEdge 4) =
        some true ∧
      Option.map
            (fun p =>
              B5.desigDisc
                (B5.W.ann B5.W.edgeRoles p))
            (B5.W.rawEdge 0) =
          some true ∧
        Option.map
              (fun p =>
                B5.desigDisc
                  (B5.W.ann B5.W.edgeRoles p))
              (B5.W.rawEdge 4) =
            some false ∧
          Option.map
                (fun p =>
                  B5.W.kobs
                    (B5.W.ann B5.W.edgeRoles p))
                (B5.W.rawEdge 0) =
              some (B4.Obs.accepted 12) ∧
            Option.map
                (fun p =>
                  B5.W.kobs
                    (B5.W.ann B5.W.edgeRoles p))
                (B5.W.rawEdge 4) =
              some (B4.Obs.stopped 11 Corpus.Verdict.reject)

-- A599 · DesigWitnesses
B5.W.reservation_on_a_route_is_refused_by_the_discipline_only :
  B5.desigDisc (B5.W.routeCase 4) = false ∧
    B5.W.kobs (B5.W.routeCase 4) =
        B4.Obs.accepted 6 ∧
      B5.desigDisc (B5.W.routeCase 0) = true ∧
        B5.W.kobs (B5.W.routeCase 0) =
          B4.Obs.accepted 6

-- A600 · DesigWitnesses
B5.W.reservation_as_o5_anchor_is_refused_by_the_discipline :
  B5.desigDisc (B5.W.anchorCase 4) = false ∧
    B5.W.kobs (B5.W.anchorCase 4) =
        B4.Obs.accepted 8 ∧
      B4.obs
            (B5.W.pre ++
              [Corpus.Op.derive 0 [0] Access.Mode.observe,
                Corpus.Op.write 2 [2], Corpus.Op.depend 2 4, Corpus.Op.release 4]) =
          B4.Obs.stopped 6 Corpus.Verdict.reject ∧
        B5.desigDisc (B5.W.anchorCase 0) = true ∧
          B5.W.kobs (B5.W.anchorCase 0) =
            B4.Obs.accepted 8

-- A601 · DesigWitnesses
B5.W.stored_reservation_is_refused_by_the_discipline :
  B5.desigDisc B5.W.storeCase = false ∧
    B5.W.kobs B5.W.storeCase = B4.Obs.accepted 6 ∧
      B5.W.hold
            (B5.W.pre ++
              [Corpus.Op.derive 0 [0] Access.Mode.observe,
                Corpus.Op.store 4 2])
            4 =
          some (Access.Holder.place 2) ∧
        B5.desigDisc B5.W.storeTwin = true ∧
          B5.W.kobs B5.W.storeTwin =
            B4.Obs.accepted 7

-- A602 · DesigWitnesses
B5.W.omitted_witness_is_caught_by_the_correspondence_check :
  B5.desigDisc
        (B5.W.witCase 4
          [B5.W.wn 0 [0] B4.KMode.observe [0]]) =
      false ∧
    B5.W.kobs
          (B5.W.witCase 4
            [B5.W.wn 0 [0] B4.KMode.observe [0]]) =
        B4.Obs.stopped 5 Corpus.Verdict.reject ∧
      B5.desigDisc (B5.W.witCase 0 []) = true ∧
        B5.witMatchAll (B5.W.witCase 0 []) = false ∧
          B5.desigDisc
                (B5.W.witCase 0
                  [B5.W.wn 0 [0] B4.KMode.observe [0]]) =
              true ∧
            B5.witMatchAll
                  (B5.W.witCase 0
                    [B5.W.wn 0 [0] B4.KMode.observe [0]]) =
                true ∧
              B5.W.kobs
                  (B5.W.witCase 0
                    [B5.W.wn 0 [0] B4.KMode.observe [0]]) =
                B4.Obs.accepted 6

-- A603 · DesigWitnesses
B5.W.equal_place_and_authority_numbers_are_no_designation :
  B5.desigDisc (B5.W.coinCase 5 [4]) = true ∧
    B5.W.kobs (B5.W.coinCase 5 [4]) =
        B4.Obs.accepted 8 ∧
      B5.desigDisc (B5.W.coinCase 4 [0]) = false ∧
        B5.W.kobs (B5.W.coinCase 4 [0]) =
          B4.Obs.stopped 5 Corpus.Verdict.reject

-- A604 · DesigWitnesses
B5.W.raw_nested_is_refused_by_the_discipline :
  B5.desigDisc B5.W.nestedA = false ∧
    B5.W.kobs B5.W.nestedA =
      B4.Obs.stopped 11 Corpus.Verdict.reject

-- A605 · DesigWitnesses
B5.W.yielded_observation_is_reused_in_its_callee :
  B5.desigDisc B5.W.yieldReuse = true ∧
    B5.W.kobs B5.W.yieldReuse = B4.Obs.accepted 12 ∧
      ((List.drop 3 B5.W.yieldReuse).any fun x =>
          B5.stepDesig 4 x.st) =
        true

-- A606 · DesigWitnesses
B5.W.due_point_of_the_two_edges :
  ((B5.W.rawEdge 0).bind fun p =>
        Option.map
          (fun s =>
            (s.top, decide (Access.ReleasePre s 4),
              B5.W.frameHeldB s 4,
              (List.range s.P.length).all fun q => !(s.D q).contains 4))
          (B5.W.kst
            (B5.W.pre ++
              List.map (fun x => B4.PW.toOp x.op) p.dropLast))) =
      some (1, true, true, true) ∧
    ((B5.W.rawEdge 4).bind fun p =>
        Option.map
          (fun s =>
            (s.top, decide (Access.ReleasePre s 4),
              B5.W.frameHeldB s 4,
              (List.range s.P.length).all fun q => !(s.D q).contains 4))
          (B5.W.kst
            (B5.W.pre ++
              List.map (fun x => B4.PW.toOp x.op) p.dropLast))) =
      some (1, false, true, false)

-- A607 · ResvLink
B5.due_resvRun {k : Access.K} {a f l : Nat}
  (hdd : Access.DDSound k) {G : List Nat} (hG : G.head? = some f)
  {s s' : Access.S3} {ops : List Access.KernelOp} {d e : Nat} :
  B5.ORun k s ops s' →
    Access.KInv s →
      Access.HeldAnchored s →
        B5.Due s a f →
          (∃ fs, s.F = fs ++ G ∧ List.length fs = d) →
            (∀ (op : Access.KernelOp), op ∈ ops → ¬B5.Breaks a op) →
              B5.Depth d ops = some e →
                (∀ (op : Access.KernelOp),
                    op ∈ ops →
                      ∀ (a' : Nat) (ls : List Nat),
                        op = Access.KernelOp.writeShared a' ls → ¬l ∈ ls) →
                  l ∈ s.afp a → B4.ResvRun k a l s ops s'

-- A608 · ResvLink
B5.plan_resv {k : Access.K} (hdd : Access.DDSound k)
  {s s₁ t : Access.S3} {r : B5.RKey} {src l : Nat} {fp : List Nat}
  (hinv : Access.KInv s) (hh : Access.HeldAnchored s)
  (he : B5.AnchorsExist s) (hid : r.ident = s.A.length)
  (h₁ :
    Access.KernelOp.Step k
      (Access.KernelOp.derive src fp Access.Mode.observe) s
      (Access.Outcome3.ok s₁))
  {pre more : List B5.AStep}
  (hdue : B5.dueOK r 0 (pre ++ more) = true)
  (hpre : ∀ (x : B5.AStep), x ∈ pre → B5.AStep.endsR r x = false)
  (hrun : B5.ORun k s₁ (B5.kops pre) t) (hl : l ∈ fp)
  (hw :
    ∀ (op : Access.KernelOp),
      op ∈ B5.kops pre →
        ∀ (a' : Nat) (ls : List Nat),
          op = Access.KernelOp.writeShared a' ls → ¬l ∈ ls) :
  t.Usable l ∧
    t.I l = s₁.I l ∧
      ∀ (b : Nat), Access.effective t b l ≠ some Access.Mode.modify

-- A609 · Withdrawal
B5.anchorsExist_reachable {k : Access.K}
  {st : Access.Statics} {s : Access.S3}
  (h : Access.Reachable k st s) : B5.AnchorsExist s

-- A610 · Withdrawal
B5.ARun.orun {k : Access.K} {s t : Access.S3}
  {l : List B5.AStep} :
  B5.ARun k s l t → B5.ORun k s (B5.kops l) t

-- A611 · Withdrawal
B5.ARun.split {k : Access.K} {s u : Access.S3}
  (l₁ l₂ : List B5.AStep) :
  B5.ARun k s (l₁ ++ l₂) u →
    ∃ t, B5.ARun k s l₁ t ∧ B5.ARun k t l₂ u

-- A612 · Withdrawal
B5.inv_run {k : Access.K} (hdd : Access.DDSound k)
  {s t : Access.S3} {ops : List Access.KernelOp} :
  B5.ORun k s ops t →
    Access.KInv s →
      Access.HeldAnchored s →
        B5.AnchorsExist s →
          Access.KInv t ∧
            Access.HeldAnchored t ∧ B5.AnchorsExist t

-- A613 · Withdrawal
B5.depth_shift (l : List Access.KernelOp) (d c e : Nat) :
  B5.Depth d l = some e → B5.Depth (d + c) l = some (e + c)

-- A614 · Withdrawal
B5.frames_run {k : Access.K} {G : List Nat}
  {s s' : Access.S3} {ops : List Access.KernelOp} {d e : Nat} :
  B5.ORun k s ops s' →
    (∃ fs, s.F = fs ++ G ∧ List.length fs = d) →
      B5.Depth d ops = some e → ∃ fs, s'.F = fs ++ G ∧ List.length fs = e

-- A615 · Withdrawal
B5.mem_dueKeys {r : B5.RKey} {p : List B5.AStep} :
  r ∈ B5.dueKeys p →
    ∃ p₁ x p₂,
      p = p₁ ++ x :: p₂ ∧
        x.role = B5.Role.acquire r ∧
          ∀ (y : B5.AStep), y ∈ p₂ → B5.AStep.endsR r y = false

-- A616 · Withdrawal
B5.dueKeys_sublist (p : List B5.AStep) :
  (B5.dueKeys p).Sublist (B5.acquisitions p)

-- A617 · Withdrawal
B5.acquisitions_append (p q : List B5.AStep) :
  B5.acquisitions (p ++ q) =
    B5.acquisitions p ++ B5.acquisitions q

-- A618 · Withdrawal
B5.disciplined_due_release {k : Access.K}
  (hdd : Access.DDSound k) {s t : Access.S3}
  (hinv : Access.KInv s) (hh : Access.HeldAnchored s)
  (he : B5.AnchorsExist s) {p rest : List B5.AStep}
  (hp : B5.desigDisc (p ++ rest) = true) (hrun : B5.ARun k s p t)
  (hD : B5.Depth 0 (B5.kops p) = some 0) :
  (∀ (r : B5.RKey),
      r ∈ B5.dueKeys p → B5.Due t r.ident s.top) ∧
    t.top = s.top ∧
      B5.ReleaseRun t
        (List.map (fun x => x.ident) (B5.dueKeys p)).reverse
        (B5.releaseAll t
          (List.map (fun x => x.ident) (B5.dueKeys p)).reverse)

-- A619 · EdgeInstance
B5.W.lstep_kop {L L' : Arena.LState}
  {o : B4.KOp Nat}
  (h :
    Corpus.lstep B2.Lot14.kB L (B4.PW.toOp o) =
      Access.Outcome3.ok L') :
  Access.KernelOp.Step B2.Lot14.kB (B5.kop o) L.kern
    (Access.Outcome3.ok L'.kern)

-- A620 · EdgeInstance
B5.W.arun_of (L : Arena.LState)
  (p : List B5.AStep) :
  B5.W.identsB L p = true →
    ∃ L', B5.ARun B2.Lot14.kB L.kern p L'.kern

-- A621 · EdgeInstance
B5.W.reach_pre :
  Access.Reachable B2.Lot14.kB []
    (B2.Lot14.st B5.W.pre)

-- A622 · EdgeInstance
B5.W.root_edge_facts :
  Option.map
      (fun p =>
        have a := B5.W.ann B5.W.edgeRoles p;
        (B5.W.identsB
            (Corpus.final B2.Lot14.kB [] B5.W.pre)
            (List.take 8 a),
          B5.desigDisc a,
          B5.Depth 0 (B5.kops (List.take 8 a)),
          B5.dueKeys (List.take 8 a),
          (B2.Lot14.st B5.W.pre).top))
      (B5.W.rawEdge 0) =
    some (true, true, some 0, [B5.W.rx], 1)

-- A623 · EdgeInstance
B5.W.root_edge_due_release (p : List (B4.PStep Nat)) :
  B5.W.rawEdge 0 = some p →
    have a := B5.W.ann B5.W.edgeRoles p;
    B5.dueKeys (List.take 8 a) = [B5.W.rx] ∧
      ∃ t,
        B5.ARun B2.Lot14.kB
            (B2.Lot14.st B5.W.pre) (List.take 8 a) t ∧
          B5.Due t 4 1 ∧
            t.top = 1 ∧ B5.ReleaseRun t [4] (B5.releaseAll t [4])

-- A624 · EdgePlan
B5.edgePre_append (p : List B5.AStep) :
  B5.edgePre p ++ List.dropWhile (fun x => !B5.isTail x) p = p

-- A625 · EdgePlan
B5.edge_withdrawals_run {k : Access.K}
  (hdd : Access.DDSound k) {s t : Access.S3}
  (hinv : Access.KInv s) (hh : Access.HeldAnchored s)
  (he : B5.AnchorsExist s) {p : List B5.AStep}
  (hd : B5.desigDisc p = true) (ho : B5.edgeOrder p = true)
  (hrun : B5.ARun k s (B5.edgePre p) t)
  (hD :
    B5.Depth 0 (B5.kops (B5.edgePre p)) = some 0) :
  have ws :=
    List.map (fun x => x.ident)
      (List.filterMap B5.wKey (B5.edgeWs p));
  (∀ (a : Nat), a ∈ ws → B5.Due t a s.top) ∧
    t.top = s.top ∧ B5.ReleaseRun t ws (B5.releaseAll t ws)

-- A626 · EdgeWitnesses
B5.W.delivered_error_edge :
  B5.edgeOrder (B5.elabEdge B5.W.e1) = true ∧
    B5.desigDisc (B5.elabEdge B5.W.e1) = true ∧
      B5.W.hobs (B5.elabEdge B5.W.e1) =
          B4.Obs.accepted 25 ∧
        List.map (fun x => x.ident)
              (List.filterMap B5.wKey
                (B5.elabEdge B5.W.e1)) =
            [9, 8, 7] ∧
          List.map (fun x => x.ident)
                (B5.acquisitions
                  (B5.elabEdge B5.W.e1)) =
              [7, 8, 9] ∧
            B5.W.hView (B5.elabEdge B5.W.e1) =
              some
                ([1, 0], Access.InitSt.init, Access.InitSt.init,
                  [some true, some false, some false, some false, some false, some false,
                    some false, some false, some false, some false, some false, some false,
                    some false])

-- A627 · EdgeWitnesses
B5.W.e1_facts :
  B5.W.identsB
        (Corpus.final B2.Lot14.kB [] B5.W.hTop)
        (B5.edgePre (B5.elabEdge B5.W.e1)) =
      true ∧
    B5.Depth 0
          (B5.kops
            (B5.edgePre (B5.elabEdge B5.W.e1))) =
        some 0 ∧
      B5.dueKeys
            (B5.edgePre (B5.elabEdge B5.W.e1)) =
          [{ proto := 0, act := 0, occ := 0, ident := 7 },
            { proto := 0, act := 0, occ := 1, ident := 8 },
            { proto := 1, act := 0, occ := 0, ident := 9 }] ∧
        (B2.Lot14.st B5.W.hTop).top = 2

-- A628 · EdgeWitnesses
B5.W.reach_hTop :
  Access.Reachable B2.Lot14.kB []
    (B2.Lot14.st B5.W.hTop)

-- A629 · EdgeWitnesses
B5.W.delivered_error_edge_withdrawals_run :
  ∃ t,
    B5.ARun B2.Lot14.kB
        (B2.Lot14.st B5.W.hTop)
        (B5.edgePre (B5.elabEdge B5.W.e1)) t ∧
      (∀ (a : Nat), a ∈ [9, 8, 7] → B5.Due t a 2) ∧
        t.top = 2 ∧
          B5.ReleaseRun t [9, 8, 7] (B5.releaseAll t [9, 8, 7])

-- A630 · EdgeWitnesses
B5.W.early_withdrawal_is_kernel_accepted_and_refused :
  B5.edgeOrder (B5.W.early B5.W.e1) = false ∧
    B5.desigDisc (B5.W.early B5.W.e1) = true ∧
      B5.W.hobs (B5.W.early B5.W.e1) =
          B4.Obs.accepted 25 ∧
        B5.edgeOrder (B5.elabEdge B5.W.e1c) = true ∧
          B5.W.hobs (B5.elabEdge B5.W.e1c) =
              B4.Obs.stopped 19 Corpus.Verdict.reject ∧
            B5.edgeOrder (B5.W.early B5.W.e1c) =
                false ∧
              B5.desigDisc (B5.W.early B5.W.e1c) =
                  true ∧
                B5.W.hobs (B5.W.early B5.W.e1c) =
                  B4.Obs.accepted 26

-- A631 · EdgeWitnesses
B5.W.cut_prefix_is_not_the_edge :
  ((List.range 19).all fun n =>
        !B5.edgeOrder
            (List.take n (B5.elabEdge B5.W.e1))) =
      true ∧
    (B5.elabEdge B5.W.e1).length = 19 ∧
      Option.map (fun v => (v.fst, v.snd.fst, v.snd.snd.fst))
            (B5.W.hView
              (List.take 8 (B5.elabEdge B5.W.e1))) =
          some
            ([3, 2, 1, 0], Access.InitSt.uninit,
              Access.InitSt.uninit) ∧
        Option.map (fun v => (v.fst, v.snd.fst, v.snd.snd.fst))
            (B5.W.hView
              (List.take 17 (B5.elabEdge B5.W.e1))) =
          some
            ([2, 1, 0], Access.InitSt.uninit, Access.InitSt.uninit)

-- A632 · EdgeWitnesses
B5.W.edge_without_due_reservation :
  B5.edgeOrder (B5.elabEdge B5.W.e0) = true ∧
    B5.desigDisc (B5.elabEdge B5.W.e0) = true ∧
      List.filterMap B5.wKey (B5.elabEdge B5.W.e0) =
          [] ∧
        B5.W.hobs (B5.elabEdge B5.W.e0) =
          B4.Obs.accepted 19

-- A633 · EdgeWitnesses
B5.W.locally_handled_error_keeps_the_enclosing_reservations :
  B5.desigDisc B5.W.handled = true ∧
    B5.edgeOrder B5.W.handled = false ∧
      B5.W.hobs B5.W.handled = B4.Obs.accepted 20 ∧
        Option.map (fun v => (v.fst, v.snd.snd.snd[7]?, v.snd.snd.snd[8]?, v.snd.snd.snd[9]?))
            (B5.W.hView B5.W.handled) =
          some ([2, 1, 0], some (some true), some (some true), some (some false))

-- A634 · EdgeWitnesses
B5.W.discriminated_container_contrasts :
  B4.obs
        [Corpus.Op.enter []
            [B2.Lot14.lf, B2.Lot14.pt 0,
              B2.Lot14.pt 0, B2.Lot14.pt 0,
              B2.Lot14.lf, B2.Lot14.pt 4,
              B2.Lot14.pt 4, B2.Lot14.pt 4],
          Corpus.Op.write 0 [1, 2], Corpus.Op.transfer 0 4] =
      B4.Obs.stopped 2 Corpus.Verdict.reject ∧
    B4.obs
          [Corpus.Op.enter []
              [B2.Lot14.lf, B2.Lot14.pt 0,
                B2.Lot14.pt 0, B2.Lot14.pt 0,
                B2.Lot14.lf, B2.Lot14.pt 4,
                B2.Lot14.pt 4, B2.Lot14.pt 4],
            Corpus.Op.write 0 [1, 2, 3], Corpus.Op.transfer 0 4] =
        B4.Obs.accepted 3 ∧
      B4.obs
            [Corpus.Op.enter []
                [B2.Lot14.lf, B2.Lot14.pt 0,
                  B2.Lot14.pt 0, B2.Lot14.pt 0,
                  B2.Lot14.lf, B2.Lot14.pt 4,
                  B2.Lot14.pt 4, B2.Lot14.pt 4],
              Corpus.Op.write 0 [1, 2], Corpus.Op.transfer 1 5,
              Corpus.Op.transfer 2 6] =
          B4.Obs.accepted 4 ∧
        B4.obs
              [Corpus.Op.enter []
                  [B2.Lot14.lf, B2.Lot14.pt 0,
                    B2.Lot14.pt 0, B2.Lot14.lf,
                    B2.Lot14.pt 3, B2.Lot14.pt 3],
                Corpus.Op.write 0 [1, 2], Corpus.Op.transfer 0 3] =
            B4.Obs.accepted 3 ∧
          B5.W.inis
                [Corpus.Op.enter []
                    [B2.Lot14.lf, B2.Lot14.pt 0,
                      B2.Lot14.pt 0, B2.Lot14.lf,
                      B2.Lot14.pt 3, B2.Lot14.pt 3],
                  Corpus.Op.write 0 [1, 2], Corpus.Op.transfer 0 3] =
              [some Access.InitSt.uninit, some Access.InitSt.moved,
                some Access.InitSt.moved, some Access.InitSt.uninit,
                some Access.InitSt.init] ∧
            B5.W.ini
                  [Corpus.Op.enter []
                      [B2.Lot14.lf, B2.Lot14.pt 0,
                        B2.Lot14.pt 0, B2.Lot14.lf,
                        B2.Lot14.pt 3, B2.Lot14.pt 3],
                    Corpus.Op.write 0 [1, 2], Corpus.Op.transfer 0 3]
                  5 =
                some Access.InitSt.init ∧
              B4.obs
                  [Corpus.Op.enter []
                      [B2.Lot14.lf, B2.Lot14.pt 0,
                        B2.Lot14.pt 0, B2.Lot14.lf,
                        B2.Lot14.pt 3, B2.Lot14.pt 3],
                    Corpus.Op.write 0 [1], Corpus.Op.transfer 0 3] =
                B4.Obs.stopped 2 Corpus.Verdict.reject

-- A635 · EdgeWitnesses
B5.W.delivered_error_leaves_only_the_reservation_and_the_delivered_value :
  B4.obs B5.W.call = B4.Obs.accepted 9 ∧
    B5.W.act B5.W.call 5 = some false ∧
      B5.W.act B5.W.call 4 = some true ∧
        B5.W.ini B5.W.call 0 =
            some Access.InitSt.init ∧
          B5.W.ini B5.W.call 2 =
              some Access.InitSt.init ∧
            B4.obs (B5.W.call ++ [Corpus.Op.write 0 [0]]) =
                B4.Obs.stopped 9 Corpus.Verdict.reject ∧
              B4.obs
                    (B5.W.call ++
                      [Corpus.Op.transfer 2 3, Corpus.Op.release 4,
                        Corpus.Op.write 0 [0]]) =
                  B4.Obs.accepted 12 ∧
                B4.obs
                      (B5.W.call ++
                        [Corpus.Op.release 4, Corpus.Op.transfer 2 3,
                          Corpus.Op.write 0 [0]]) =
                    B4.Obs.accepted 12 ∧
                  B5.W.ini
                        (B5.W.call ++ [Corpus.Op.transfer 2 3]) 2 =
                      some Access.InitSt.moved ∧
                    B5.W.ini
                        (B5.W.call ++ [Corpus.Op.transfer 2 3]) 3 =
                      some Access.InitSt.init

-- A636 · EdgeWitnesses
B5.W.delivered_error_is_anchored_on_the_source_not_on_a_reservation :
  B4.obs B5.W.callDep = B4.Obs.accepted 11 ∧
    B5.W.act B5.W.callDep 5 = some false ∧
      B5.W.dep B5.W.callDep 2 = some [1] ∧
        B4.obs
              (B5.W.callDep ++
                [Corpus.Op.release 4, Corpus.Op.write 0 [0], Corpus.Op.write 1 [1]]) =
            B4.Obs.accepted 14 ∧
          B4.obs (B5.W.callDep ++ [Corpus.Op.endUse 1]) =
              B4.Obs.stopped 11 Corpus.Verdict.reject ∧
            B4.obs
                (B5.W.callDep ++ [Corpus.Op.endUse 2, Corpus.Op.endUse 1]) =
              B4.Obs.accepted 13

-- A637 · TryMatch
B5.try_is_its_reference_match (s : B5.TrySite) :
  B5.elabMatch (B5.asMatch s) =
    Option.map B5.TryPlan.branches (B5.elabTry s)

-- A638 · TryWitnesses
B5.W.injection_resolution :
  B5.resolveInj B5.W.fileErr { id := 10, variants := [] } =
      some B5.Inj.ident ∧
    B5.resolveInj B5.W.fileErr B5.W.appErr =
        some (B5.Inj.variant 0) ∧
      B5.resolveInj B5.W.fileErr B5.W.sameShape =
          none ∧
        B5.resolveInj B5.W.fileErr B5.W.ambiguous =
            none ∧
          B5.resolveInj B5.W.fileErr B5.W.outer =
              none ∧
            B5.resolveInj 20 B5.W.outer =
              some (B5.Inj.variant 0)

-- A639 · TryWitnesses
B5.W.try_site_is_the_edge :
  Option.map (fun p => p.fst ++ p.snd.snd)
        (B5.elabTry (B5.W.s1 { id := 10, variants := [] })) =
      some
        (List.map (fun x => x.st)
          (List.drop 3 (B5.elabEdge B5.W.e1))) ∧
    B5.elabMatch
          (B5.asMatch (B5.W.s1 { id := 10, variants := [] })) =
        Option.map B5.TryPlan.branches
          (B5.elabTry (B5.W.s1 { id := 10, variants := [] })) ∧
      B5.elabTry (B5.W.s1 B5.W.ambiguous) = none ∧
        B5.elabMatch
            (B5.asMatch (B5.W.s1 B5.W.ambiguous)) =
          none

-- A640 · TryWitnesses
B5.W.direct_injection_construction :
  Option.map (fun p => List.map (fun x => x.op) p.snd.snd)
        (B5.elabTry B5.W.s2) =
      some
        [B4.KOp.transfer 6 10, B4.KOp.write 2 [8, 9],
          B4.KOp.transfer 7 0] ∧
    B5.W.injObs B5.W.s2 = some (B4.Obs.accepted 6) ∧
      B5.W.inis
            (B5.W.injTop ++
              [Corpus.Op.read 1 [5], Corpus.Op.transfer 6 10, Corpus.Op.write 2 [8, 9],
                Corpus.Op.transfer 7 0]) =
          [some Access.InitSt.uninit, some Access.InitSt.init,
            some Access.InitSt.init, some Access.InitSt.init,
            some Access.InitSt.uninit] ∧
        B4.obs (B5.W.injTop ++ [Corpus.Op.transfer 4 7]) =
            B4.Obs.stopped 2 Corpus.Verdict.reject ∧
          B4.obs
              (B5.W.injTop ++
                [Corpus.Op.transfer 6 10, Corpus.Op.write 2 [8],
                  Corpus.Op.transfer 7 0]) =
            B4.Obs.stopped 4 Corpus.Verdict.reject

-- A641 · TryWitnesses
B5.W.payload_identity_reaches_the_transfer_checks :
  B4.obs (B5.W.up ++ [Corpus.Op.transfer 3 0]) =
      B4.Obs.accepted 6 ∧
    B4.obs
          (B5.W.up ++
            [Corpus.Op.derive 2 [1] Access.Mode.observe,
              Corpus.Op.store 5 3, Corpus.Op.transfer 3 0]) =
        B4.Obs.stopped 7 Corpus.Verdict.reject ∧
      Option.map
            (fun s =>
              decide
                (Access.AnchorOrderHeld (Access.transferEff s 3 0)))
            (B5.W.kst
              (B5.W.up ++
                [Corpus.Op.derive 2 [1] Access.Mode.observe,
                  Corpus.Op.store 5 3])) =
          some false ∧
        B4.obs
              (B5.W.up ++
                [Corpus.Op.derive 2 [1] Access.Mode.observe,
                  Corpus.Op.store 5 3, Corpus.Op.transfer 3 4]) =
            B4.Obs.accepted 8 ∧
          B4.obs
                (B5.W.up ++
                  [Corpus.Op.depend 3 2, Corpus.Op.transfer 3 0]) =
              B4.Obs.stopped 6 Corpus.Verdict.reject ∧
            Option.map
                  (fun s =>
                    decide
                      (Access.AnchorOrder
                        (Access.transferEff s 3 0)))
                  (B5.W.kst
                    (B5.W.up ++ [Corpus.Op.depend 3 2])) =
                some false ∧
              B4.obs
                  (B5.W.up ++
                    [Corpus.Op.depend 3 2, Corpus.Op.transfer 3 4]) =
                B4.Obs.accepted 7

-- A642 · TryWitnesses
B5.W.stored_authority_follows_the_extracted_payload :
  B4.obs
        (B5.W.box ++
          [Corpus.Op.transfer 2 3, Corpus.Op.endUse 1, Corpus.Op.read 2 [3]]) =
      B4.Obs.accepted 6 ∧
    B5.W.ini
          (B5.W.box ++ [Corpus.Op.transfer 2 3, Corpus.Op.endUse 1]) 3 =
        some Access.InitSt.init ∧
      B4.obs (B5.W.sto ++ [Corpus.Op.write 0 [0]]) =
          B4.Obs.stopped 5 Corpus.Verdict.reject ∧
        B4.obs
              (B5.W.sto ++
                [Corpus.Op.transfer 2 3, Corpus.Op.endUse 1, Corpus.Op.write 0 [0]]) =
            B4.Obs.stopped 7 Corpus.Verdict.reject ∧
          B5.W.act
                (B5.W.sto ++ [Corpus.Op.transfer 2 3, Corpus.Op.endUse 1])
                3 =
              some true ∧
            B4.obs
                  (B5.W.sto ++
                    [Corpus.Op.transfer 2 3, Corpus.Op.endUse 1, Corpus.Op.endUse 3,
                      Corpus.Op.write 0 [0]]) =
                B4.Obs.accepted 9 ∧
              B4.obs
                    (B5.W.sto ++
                      [Corpus.Op.endUse 1, Corpus.Op.write 0 [0]]) =
                  B4.Obs.accepted 7 ∧
                B5.W.act (B5.W.sto ++ [Corpus.Op.endUse 1]) 3 =
                  some false

-- A643 · TryWitnesses
B5.W.observation_is_not_extraction :
  B4.obs
        (B5.W.sto ++ [Corpus.Op.read 1 [2], Corpus.Op.endUse 1]) =
      B4.Obs.accepted 7 ∧
    B5.W.act
          (B5.W.sto ++ [Corpus.Op.read 1 [2], Corpus.Op.endUse 1]) 3 =
        some false ∧
      B4.obs
            (B5.W.box ++ [Corpus.Op.transfer 2 3, Corpus.Op.endUse 1]) =
          B4.Obs.accepted 5 ∧
        B4.obs
            (B5.W.box ++ [Corpus.Op.endUse 1, Corpus.Op.transfer 2 3]) =
          B4.Obs.stopped 4 Corpus.Verdict.reject

-- A644 · Aggregate
B5.litPhase1_enter (fs : List B5.Field) :
  List.filter B5.isEnter (B5.litPhase1 fs) =
    List.filter B5.isEnter (B5.nestedPlans fs)

-- A645 · Aggregate
B5.filter_map_none {α : Type} (l : List α) (f : α → B4.PStep Nat)
  (h : ∀ (a : α), B5.isEnter (f a) = false) :
  List.filter B5.isEnter (List.map f l) = []

-- A646 · Aggregate
B5.literal_creates_no_entry (n : Nat) (fs : List B5.Field) :
  List.filter B5.isEnter (B5.elabLit n fs) =
    List.filter B5.isEnter (B5.nestedPlans fs)

-- A647 · AggregateWitnesses
B5.W.failed_operand_leaves_the_direct_source :
  B4.obs B5.W.fx = B4.Obs.accepted 9 ∧
    B4.obs (B5.W.fx ++ [Corpus.Op.write 0 [0]]) =
        B4.Obs.stopped 9 Corpus.Verdict.reject ∧
      B4.obs
            (B5.W.fx ++ [Corpus.Op.release 4, Corpus.Op.write 0 [0]]) =
          B4.Obs.accepted 11 ∧
        B5.W.ini (B5.W.fx ++ [Corpus.Op.release 4]) 0 =
            some Access.InitSt.init ∧
          List.countP
              (fun o =>
                match o with
                | Corpus.Op.enter ps ls => true
                | x => false)
              (List.drop 3 B5.W.fx) =
            1

-- A648 · AggregateWitnesses
B5.W.nested_move_consumed_the_source :
  B4.obs B5.W.tx = B4.Obs.accepted 16 ∧
    B5.W.ini B5.W.tx 0 = some Access.InitSt.moved ∧
      B5.W.ini B5.W.tx 3 = some Access.InitSt.init ∧
        B4.obs (B5.W.tx ++ [Corpus.Op.read 0 [0]]) =
            B4.Obs.stopped 16 Corpus.Verdict.reject ∧
          B4.obs (B5.W.tx ++ [Corpus.Op.endUse 3]) =
            B4.Obs.accepted 17

-- A649 · AggregateWitnesses
B5.W.reservation_refuses_modification_admits_observation :
  B4.obs
        (B5.W.pre ++
          [Corpus.Op.derive 0 [0] Access.Mode.observe,
            Corpus.Op.write 0 [0]]) =
      B4.Obs.stopped 4 Corpus.Verdict.reject ∧
    B4.obs
          (B5.W.pre ++
            [Corpus.Op.derive 0 [0] Access.Mode.observe,
              Corpus.Op.read 0 [0]]) =
        B4.Obs.accepted 5 ∧
      B4.obs
            (B5.W.pre ++
              [Corpus.Op.derive 0 [0] Access.Mode.observe,
                Corpus.Op.derive 0 [0] Access.Mode.modify]) =
          B4.Obs.stopped 4 Corpus.Verdict.reject ∧
        B4.obs
            (B5.W.pre ++
              [Corpus.Op.derive 0 [0] Access.Mode.observe,
                Corpus.Op.derive 0 [0] Access.Mode.observe]) =
          B4.Obs.accepted 5

-- A650 · AggregateWitnesses
B5.W.two_direct_moves_of_one_source :
  List.map (fun x => x.op)
        (B5.elabLit 4
          [B5.Field.move 0 [0] 0 2, B5.Field.move 0 [0] 0 3]) =
      [B4.KOp.derive 0 [0] B4.KMode.observe,
        B4.KOp.derive 0 [0] B4.KMode.observe,
        B4.KOp.release 4, B4.KOp.release 5,
        B4.KOp.derive 0 [0] B4.KMode.modify,
        B4.KOp.derive 0 [0] B4.KMode.modify,
        B4.KOp.transfer 0 2, B4.KOp.transfer 0 3] ∧
    B4.obs
          (B5.W.litOps
            [B5.Field.move 0 [0] 0 2, B5.Field.move 0 [0] 0 3]) =
        B4.Obs.stopped 8 Corpus.Verdict.reject ∧
      B4.obs
            (B5.W.pre ++
              [Corpus.Op.derive 0 [0] Access.Mode.observe,
                Corpus.Op.derive 0 [0] Access.Mode.observe,
                Corpus.Op.release 4, Corpus.Op.release 5,
                Corpus.Op.derive 0 [0] Access.Mode.modify,
                Corpus.Op.derive 0 [0] Access.Mode.modify]) =
          B4.Obs.stopped 8 Corpus.Verdict.reject ∧
        B4.obs
              (B5.W.pre ++
                [Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.release 4, Corpus.Op.release 5,
                  Corpus.Op.derive 0 [0] Access.Mode.modify,
                  Corpus.Op.derive 0 [] Access.Mode.modify]) =
            B4.Obs.accepted 9 ∧
          List.map (fun x => x.op)
                (B5.elabLit 4
                  [B5.Field.move 0 [0] 0 2,
                    B5.Field.move 1 [1] 1 3]) =
              [B4.KOp.derive 0 [0] B4.KMode.observe,
                B4.KOp.derive 1 [1] B4.KMode.observe,
                B4.KOp.release 4, B4.KOp.release 5,
                B4.KOp.derive 0 [0] B4.KMode.modify,
                B4.KOp.derive 1 [1] B4.KMode.modify,
                B4.KOp.transfer 0 2, B4.KOp.transfer 1 3] ∧
            B4.obs
                (B5.W.litOps
                  [B5.Field.move 0 [0] 0 2,
                    B5.Field.move 1 [1] 1 3]) =
              B4.Obs.accepted 11

-- A651 · AggregateWitnesses
B5.W.anonymous_duty_value_is_refused :
  B5.dispositionOK [{ duty := true, named := false, errAction := false }] = false ∧
    B5.dispositionOK [{ duty := true, named := true, errAction := true }] = true ∧
      B5.dispositionOK [{ duty := true, named := true, errAction := false }] =
          false ∧
        B5.dispositionOK [{ duty := false, named := false, errAction := false }] =
            true ∧
          B4.obs
                (B5.W.dutyTop ++ [Corpus.Op.pin 3, Corpus.Op.exit]) =
              B4.Obs.stopped 5 Corpus.Verdict.reject ∧
            B4.obs
                (B5.W.dutyTop ++
                  [Corpus.Op.pin 3, Corpus.Op.unpin 0, Corpus.Op.exit]) =
              B4.Obs.accepted 7

-- A652 · AggregateWitnesses
B5.W.interrupted_replacement_keeps_the_effects_of_f :
  B4.obs B5.W.rxMove = B4.Obs.accepted 12 ∧
    B5.W.ini B5.W.rxMove 0 =
        some Access.InitSt.moved ∧
      B5.W.ini B5.W.rxMove 2 =
          some Access.InitSt.init ∧
        B4.obs (B5.W.rxMove ++ [Corpus.Op.read 0 [0]]) =
            B4.Obs.stopped 12 Corpus.Verdict.reject ∧
          B4.obs B5.W.rxRead = B4.Obs.accepted 10 ∧
            B5.W.ini B5.W.rxRead 0 =
                some Access.InitSt.init ∧
              B5.W.ini B5.W.rxRead 2 =
                  some Access.InitSt.init ∧
                B4.obs
                    (B5.W.rxRead ++ [Corpus.Op.write 0 [0]]) =
                  B4.Obs.accepted 11

-- A653 · Closure
B5.selection_table :
  (∀ (r : B5.Reason), CF.DeferFilter.always.sel r.cls = true) ∧
    CF.DeferFilter.onError.sel B5.Reason.ordinary.cls = false ∧
      CF.DeferFilter.onError.sel B5.Reason.error.cls = true

-- A654 · Closure
B5.occs_sel {I : CF.OpInterface} (cls : CF.ExitClass)
  (n : Nat) (acts : List (CF.DeferFilter × CF.SProg I)) :
  List.map (fun x => x.snd.snd)
      (List.filter (fun o => o.snd.fst.sel cls) (B5.occs n acts)) =
    CF.selectActs cls acts

-- A655 · Closure
B5.selectActs_occ {I : CF.OpInterface}
  (cls : CF.ExitClass)
  (acts : List (CF.DeferFilter × CF.SProg I)) :
  CF.selectActs cls acts =
    List.map (fun x => x.snd.snd) (B5.selOcc cls acts)

-- A656 · Closure
B5.occs_ge {I : CF.OpInterface} (n : Nat)
  (acts : List (CF.DeferFilter × CF.SProg I)) (x : Nat) :
  x ∈ List.map (fun x => x.fst) (B5.occs n acts) → n ≤ x

-- A657 · Closure
B5.occs_nodup {I : CF.OpInterface} (n : Nat)
  (acts : List (CF.DeferFilter × CF.SProg I)) :
  (List.map (fun x => x.fst) (B5.occs n acts)).Nodup

-- A658 · Closure
B5.selOcc_nodup {I : CF.OpInterface} (cls : CF.ExitClass)
  (acts : List (CF.DeferFilter × CF.SProg I)) :
  (List.map (fun x => x.fst) (B5.selOcc cls acts)).Nodup

-- A659 · Closure
B5.ordinary_closing_step {I : CF.OpInterface}
  {th : CF.SThread I} {kd : CF.AKind}
  {acts : List (CF.DeferFilter × CF.SProg I)} {ι : Nat}
  {bd : CF.SProg I} {k : List (CF.SKont I)}
  (hf : th.focus = CF.SFocus.ret)
  (hk : th.kont = CF.SKont.act kd acts ι bd :: k) :
  th.ctlStep =
    some
      { focus := th.focus,
        kont :=
          CF.SKont.closing kd
              (CF.selectActs B5.Reason.ordinary.cls acts)
              CF.ARes.done ι ::
            k,
        env := th.env, trapped := th.trapped, fresh := th.fresh }

-- A660 · Closure
B5.error_closing_step {I : CF.OpInterface}
  {th : CF.SThread I} {t : CF.Target} {kd : CF.AKind}
  {acts : List (CF.DeferFilter × CF.SProg I)} {ι : Nat}
  {bd : CF.SProg I} {k : List (CF.SKont I)}
  (hf : th.focus = CF.SFocus.xfer t B5.Reason.error.cls)
  (hk : th.kont = CF.SKont.act kd acts ι bd :: k)
  (hkd : kd ≠ CF.AKind.root) :
  th.ctlStep =
    some
      { focus := CF.SFocus.ret,
        kont :=
          CF.SKont.closing kd
              (CF.selectActs B5.Reason.error.cls acts)
              (CF.ARes.going t B5.Reason.error.cls) ι ::
            k,
        env := th.env, trapped := th.trapped, fresh := th.fresh }

-- A661 · Closure
B5.closure_under_reason {I : CF.OpInterface}
  {S : CF.ScopeOps I} {c ι : Nat} {cfg₀ cfg cfg' : CF.SConfig I}
  {tr₀ tr : List (CF.StepLabel I × CF.SConfig I)}
  {th₀ : CF.SThread I} {kd : CF.AKind} {res : CF.ARes}
  {B J : List (CF.SKont I)} {r : B5.Reason}
  {acts : List (CF.DeferFilter × CF.SProg I)} (hst : cfg₀.StartsWf)
  (hr₀ : CF.SRun S cfg₀ tr₀ cfg) (hth : cfg.thr c = some th₀)
  (hk :
    th₀.kont =
      J ++ CF.SKont.closing kd (CF.selectActs r.cls acts) res ι :: B)
  (hr : CF.SRun S cfg tr cfg') :
  ∃ trc th k,
    cfg'.thr c = some th ∧
      CF.TRun S c th₀ trc th ∧
        CF.startedOn ι th₀ trc =
            List.map (fun x => x.snd.snd) (List.take k (B5.selOcc r.cls acts)) ∧
          (List.map (fun x => x.fst) (List.take k (B5.selOcc r.cls acts))).Nodup ∧
            (∀ (o : Nat × CF.DeferFilter × CF.SProg I),
                o ∈ List.take k (B5.selOcc r.cls acts) →
                  o.snd.fst.sel r.cls = true) ∧
              ((∃ J',
                  th.kont =
                    J' ++
                      CF.SKont.closing kd
                          (List.map (fun x => x.snd.snd)
                            (List.drop k (B5.selOcc r.cls acts)))
                          res ι ::
                        B) ∨
                ¬ι ∈ CF.itemIds th.kont ∧
                  k = (B5.selOcc r.cls acts).length)

-- A662 · Closure
B5.error_exit_path_run {I : CF.OpInterface}
  {S : CF.ScopeOps I} {c : Nat} {cfg₀ cfg cfg' : CF.SConfig I}
  {tr₀ tr : List (CF.StepLabel I × CF.SConfig I)}
  {th₀ : CF.SThread I} {t : CF.Target} (hst : cfg₀.StartsWf)
  (hr₀ : CF.SRun S cfg₀ tr₀ cfg) (hth : cfg.thr c = some th₀)
  (hf : th₀.focus = CF.SFocus.xfer t B5.Reason.error.cls)
  (hr : CF.SRun S cfg tr cfg')
  (hn :
    CF.NoneBefore
      (fun cfg =>
        ∃ th, cfg.thr c = some th ∧ CF.LandedOn t (CF.kept t th₀.kont) th)
      tr) :
  ∃ trc th,
    cfg'.thr c = some th ∧
      CF.TRun S c th₀ trc th ∧
        ∃ pre rem,
          CF.exitItems t th₀.kont = pre ++ rem ∧
            List.map (fun x => x.snd)
                  (CF.labeledRemovals (CF.exitItems t th₀.kont) th₀ trc) =
                pre ∧
              (∀ (x : CF.AKind × Nat),
                  x ∈ pre → ¬x ∈ CF.itemsOf th.kont) ∧
                (∀ (x : CF.AKind × Nat),
                    x ∈ rem → x ∈ CF.itemsOf th.kont) ∧
                  ((∃ J Rest,
                      th.kont = J ++ Rest ++ CF.kept t th₀.kont ∧
                        CF.itemsOf Rest = rem) ∨
                    rem = [] ∧ CF.Landed t th₀.kont th)

-- A663 · Closure
B5.ordinary_completion_run {I : CF.OpInterface}
  {S : CF.ScopeOps I} {c ι : Nat} {cfg₀ cfg cfg' : CF.SConfig I}
  {tr₀ tr : List (CF.StepLabel I × CF.SConfig I)}
  {th₀ : CF.SThread I} {kd : CF.AKind}
  {acts : List (CF.DeferFilter × CF.SProg I)}
  {bd : CF.SProg I} {k : List (CF.SKont I)} (hst : cfg₀.StartsWf)
  (hr₀ : CF.SRun S cfg₀ tr₀ cfg) (hth : cfg.thr c = some th₀)
  (hf : th₀.focus = CF.SFocus.ret)
  (hk : th₀.kont = CF.SKont.act kd acts ι bd :: k)
  (hr : CF.SRun S cfg tr cfg')
  (hn :
    CF.NoneBefore
      (fun cfg => ∃ th, cfg.thr c = some th ∧ ¬ι ∈ CF.itemIds th.kont) tr) :
  ∃ trc th,
    cfg'.thr c = some th ∧
      CF.TRun S c th₀ trc th ∧
        (trc = [] ∨
          ∃ l th₁ trc',
            trc = (l, th₁) :: trc' ∧
              th₁.kont =
                  CF.SKont.closing kd
                      (CF.selectActs B5.Reason.ordinary.cls acts)
                      CF.ARes.done ι ::
                    k ∧
                ((∃ J rest,
                    th.kont =
                        J ++
                          CF.SKont.closing kd rest CF.ARes.done ι :: k ∧
                      ∀ (i : Nat), i ∈ CF.itemIds J → th₀.fresh ≤ i) ∨
                  CF.CompLanded kd ι k th))

-- A664 · ClosureWitnesses
B5.W.trap_in_the_second_action :
  ∃ tr cfg',
    CF.SRun CF.Toy.tops
        (CF.Toy.cfg1 CF.Toy.ts0 B5.W.pTrap2) tr cfg' ∧
      cfg'.st.log =
          [CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 7,
            CF.Toy.TEv.act 8] ∧
        B5.W.view cfg' 0 = some [2, 10, 2] ∧
          cfg'.SomeTrapped ∧
            ∀
              (tr' :
                List
                  (CF.StepLabel CF.Toy.TI ×
                    CF.SConfig CF.Toy.TI))
              (cfg'' : CF.SConfig CF.Toy.TI),
              CF.SRun CF.Toy.tops cfg' tr' cfg'' → tr' = []

-- A665 · ClosureWitnesses
B5.W.waiting_preserves_the_cursor :
  Option.map
        (fun x =>
          (x.snd.st.log, B5.W.view x.snd 0,
            CF.Toy.blockedHead x.snd 0))
        (CF.Toy.srunC (CF.Toy.cfg2 B5.W.pWait)
          (CF.Toy.solo 0 11)) =
      some
        ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 7], some [2, 10, 2], true) ∧
    Option.map
          (fun x =>
            (x.snd.st.log, B5.W.view x.snd 0,
              CF.Toy.blockedHead x.snd 0, CF.Toy.finishedHead x.snd 1))
          (CF.Toy.srunC (CF.Toy.cfg2 B5.W.pWait)
            (CF.Toy.solo 0 11 ++ CF.Toy.solo 1 3)) =
        some
          ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 7,
              CF.Toy.TEv.act 9],
            some [2, 10, 2], true, true) ∧
      CF.Toy.srunC (CF.Toy.cfg2 B5.W.pWait)
          (CF.Toy.solo 0 11 ++ CF.Toy.solo 1 3 ++
            CF.Toy.solo 0 1) =
        none

-- A666 · ClosureWitnesses
B5.W.nested_occurrences_belong_to_their_activation :
  Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
      (CF.Toy.srunC
        (CF.Toy.cfg1 CF.Toy.ts0 B5.W.pNest)
        (CF.Toy.solo 0 24)) =
    some
      ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 7,
          CF.Toy.TEv.alloc 1, CF.Toy.TEv.act 11,
          CF.Toy.TEv.free 1, CF.Toy.TEv.free 0],
        true)

-- A667 · ClosureWitnesses
B5.W.partial_registration :
  Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
        (CF.Toy.srunC
          (CF.Toy.cfg1 CF.Toy.ts0 B5.W.pPart)
          (CF.Toy.solo 0 19)) =
      some
        ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 1,
            CF.Toy.TEv.free 0],
          true) ∧
    Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
        (CF.Toy.srunC
          (CF.Toy.cfg1 CF.Toy.ts0 B5.W.pFull)
          (CF.Toy.solo 0 26)) =
      some
        ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 2,
            CF.Toy.TEv.act 3, CF.Toy.TEv.act 1,
            CF.Toy.TEv.free 0],
          true)

-- A668 · ClosureWitnesses
B5.W.reason_of_the_prepared_alternative :
  B5.retReason
        (some (B5.Src.var (B5.Val.data 1).err)) =
      B5.Reason.error ∧
    B5.retReason
          (some (B5.Src.ctor (B5.Val.data 1).err)) =
        B5.Reason.error ∧
      B5.retReason
            (some (B5.Src.ctor (B5.Val.data 1).err.ok)) =
          B5.Reason.ordinary ∧
        B5.retReason
              (some (B5.Src.var (B5.Val.data 1).ok)) =
            B5.Reason.ordinary ∧
          B5.retReason none = B5.Reason.ordinary

-- A669 · ClosureWitnesses
B5.W.inner_block_closes_before_the_error_return :
  Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
        (CF.Toy.srunC
          (CF.Toy.cfg1 CF.Toy.ts0 B5.W.pInner)
          (CF.Toy.solo 0 25)) =
      some
        ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.alloc 1,
            CF.Toy.TEv.free 1, CF.Toy.TEv.act 1,
            CF.Toy.TEv.free 0],
          true) ∧
    Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
        (CF.Toy.srunC
          (CF.Toy.cfg1 CF.Toy.ts0 B5.W.pProp)
          (CF.Toy.solo 0 29)) =
      some
        ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.alloc 1,
            CF.Toy.TEv.act 2, CF.Toy.TEv.free 1,
            CF.Toy.TEv.act 1, CF.Toy.TEv.free 0],
          true)

-- A670 · ClosureWitnesses
B5.W.request_during_closure_changes_nothing :
  Option.map (fun x => B5.W.view x.snd 0)
        (CF.Toy.srunC
          (CF.Toy.cfg2
            (CF.Toy.pMixed B5.Reason.ordinary.cls))
          (CF.Toy.solo 0 13)) =
      some (some [12, 3, 2]) ∧
    Option.map
        (fun x =>
          (x.snd.st.log, CF.Toy.finishedHead x.snd 0,
            CF.Toy.finishedHead x.snd 1))
        (CF.Toy.srunC
          (CF.Toy.cfg2
            (CF.Toy.pMixed B5.Reason.ordinary.cls))
          (CF.Toy.solo 0 15 ++ CF.Toy.solo 1 3 ++
            CF.Toy.solo 0 11)) =
      some
        ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 3,
            CF.Toy.TEv.act 9, CF.Toy.TEv.act 1,
            CF.Toy.TEv.free 0],
          true, true)

-- A671 · ClosureWitnesses
B5.W.cfg1_starts (st : CF.Toy.TS)
  {p : CF.SProg CF.Toy.TI} (hp : p.wf [] = true) :
  (CF.Toy.cfg1 st p).StartsWf

-- A672 · ClosureWitnesses
B5.W.closure_under_reason_instance :
  ∃ tr₀ cfg th₀ B,
    CF.SRun CF.Toy.tops
        (CF.Toy.cfg1 CF.Toy.ts0
          (CF.Toy.pMixed B5.Reason.ordinary.cls))
        tr₀ cfg ∧
      cfg.thr 0 = some th₀ ∧
        th₀.kont =
            CF.SKont.closing (CF.AKind.unit 0)
                (CF.selectActs B5.Reason.ordinary.cls
                  B5.W.mixedActs)
                (CF.ARes.going (CF.Target.named 0)
                  CF.ExitClass.normal)
                2 ::
              B ∧
          List.map (fun x => x.fst)
                (B5.selOcc B5.Reason.ordinary.cls
                  B5.W.mixedActs) =
              [0, 2] ∧
            ∃ tr cfg',
              CF.SRun CF.Toy.tops cfg tr cfg' ∧
                ∃ trc th,
                  cfg'.thr 0 = some th ∧
                    CF.TRun CF.Toy.tops 0 th₀ trc th ∧
                      CF.startedOn 2 th₀ trc =
                          List.map (fun x => x.snd.snd)
                            (B5.selOcc B5.Reason.ordinary.cls
                              B5.W.mixedActs) ∧
                        ¬2 ∈ CF.itemIds th.kont

-- A673 · ClosureWitnesses
B5.W.corrupted_discriminant_is_refused :
  B5.prepStable [7] (B5.elabEdge B5.W.e1) = true ∧
    B5.prepStable [7] (B5.elabEdge B5.W.e1w) =
        false ∧
      B5.W.hobs (B5.elabEdge B5.W.e1w) =
        B4.Obs.accepted 26

-- A674 · Formation
B5.t2_bind (inAct : Bool) (e : B5.Tm) :
  B5.t2 inAct e.bind = B5.t2 inAct e

-- A675 · Formation
B5.t2_defer_recov (inAct : Bool) (a : B5.Tm)
  (h : (B5.outer a).isRecov = true) :
  B5.t2 inAct a.defer = false ∧ B5.t2 inAct a.errdefer = false

-- A676 · FormationWitnesses
B5.W.t2_twins :
  B5.t2 false B5.W.rv.expr = false ∧
    B5.t2 false B5.W.rv.bind = true ∧
      B5.t2 false B5.W.rv.defer = false ∧
        B5.t2 false B5.W.rv.errdefer = false ∧
          B5.t2 false
                (B5.Tm.block
                    [(B5.W.rv.match_
                          [B5.W.pv, B5.W.pv]).expr]
                    none).defer =
              true ∧
            B5.t2 false
                  (B5.Tm.block
                      [(B5.W.rv.match_
                            [B5.W.pv, B5.W.pv]).expr]
                      none).errdefer =
                true ∧
              B5.t2 false
                    (B5.Tm.block [B5.W.rv.expr] none).defer =
                  false ∧
                B5.t2 false
                      (B5.Tm.block [B5.W.rv.expr] none).bind =
                    false ∧
                  B5.t2 false
                        (B5.Tm.block [B5.W.rv] none).bind =
                      false ∧
                    B5.t2 false
                          (B5.Tm.block [B5.W.rv] none).defer =
                        false ∧
                      B5.t2 false
                            (B5.Tm.block [B5.W.pv] none).bind =
                          true ∧
                        B5.t2 false
                              (B5.Tm.block [] (some B5.W.rv)).expr =
                            false ∧
                          B5.t2 false
                                (B5.Tm.block []
                                    (some B5.W.rv)).bind =
                              true ∧
                            B5.t2 false (B5.W.rv.is_ []).expr = true

-- A677 · FormationWitnesses
B5.W.try_escaping_an_action_is_ill_formed :
  B5.t2 false
        (B5.Tm.block [B5.W.rv.try_.bind] none).defer =
      false ∧
    B5.t2 false
          (B5.Tm.block [B5.W.rv.try_.bind] none).errdefer =
        false ∧
      B5.t2 false
            (B5.Tm.block
                [(B5.Tm.block [B5.W.rv.try_.bind] none).bind]
                none).defer =
          false ∧
        B5.t2 false
              (B5.Tm.block
                  [(B5.Tm.call [B5.W.rv.try_.bind]
                        B5.OTy.plain.recov).bind]
                  none).defer =
            true ∧
          B5.t2 false
                (B5.Tm.block
                    [(B5.Tm.call [B5.W.rv.try_.bind]
                          B5.OTy.plain.recov).expr]
                    none).defer =
              false ∧
            B5.t2 false B5.W.rv.try_.bind = true

-- A678 · FormationWitnesses
B5.W.duty_binding_passes_t2_and_fails_at_the_boundary :
  B5.t2 false B5.W.rv.bind = true ∧
    B4.obs
          (B5.W.dutyTop ++ [Corpus.Op.pin 3, Corpus.Op.exit]) =
        B4.Obs.stopped 5 Corpus.Verdict.reject ∧
      B4.obs
          (B5.W.dutyTop ++
            [Corpus.Op.pin 3, Corpus.Op.unpin 0, Corpus.Op.exit]) =
        B4.Obs.accepted 7

-- A679 · FormationWitnesses
B5.W.t1_instances :
  B5.t1 [0]
        [B5.Alt.ret { onRecv := [], inCharge := [], ended := [0] },
          B5.Alt.ret { onRecv := [], inCharge := [0], ended := [] }] =
      true ∧
    B5.t1 [0]
          [B5.Alt.ret { onRecv := [], inCharge := [], ended := [0] },
            B5.Alt.ret { onRecv := [0], inCharge := [], ended := [] }] =
        false ∧
      B5.t1 [0]
            [B5.Alt.ret { onRecv := [], inCharge := [], ended := [0] },
              B5.Alt.ret { onRecv := [], inCharge := [], ended := [] }] =
          false ∧
        B5.discharges
              (B5.Alt.ret { onRecv := [], inCharge := [], ended := [0] }) 0 =
            true ∧
          B5.discharges B5.Alt.noReturn 0 = false ∧
            B5.t1 [0]
                [B5.Alt.ret { onRecv := [], inCharge := [], ended := [0] },
                  B5.Alt.noReturn] =
              true

-- A680 · FormationWitnesses
B5.W.open_write_close :
  Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
        (CF.Toy.srunC
          (CF.Toy.cfg1 CF.Toy.ts0 B5.W.owcBlock)
          (CF.Toy.solo 0 19)) =
      some
        ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 2,
            CF.Toy.TEv.free 0],
          true) ∧
    Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
          (CF.Toy.srunC
            (CF.Toy.cfg1 CF.Toy.ts0 B5.W.owcFlat)
            (CF.Toy.solo 0 20)) =
        some
          ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 2,
              CF.Toy.TEv.act 1, CF.Toy.TEv.free 0],
            true) ∧
      B4.obs B5.W.rxMove = B4.Obs.accepted 12 ∧
        B4.obs (B5.W.rxMove ++ [Corpus.Op.transfer 0 3]) =
            B4.Obs.stopped 12 Corpus.Verdict.reject ∧
          B4.obs (B5.W.rxRead ++ [Corpus.Op.transfer 0 3]) =
            B4.Obs.accepted 11

-- A681 · EndWitnesses
B5.W.dependent_value_leaves_the_source_writable_stored_authority_does_not :
  B4.obs
        (B5.W.pre ++
          [Corpus.Op.write 2 [2], Corpus.Op.depend 2 0, Corpus.Op.write 0 [0]]) =
      B4.Obs.accepted 6 ∧
    B4.obs
          (B5.W.pre ++
            [Corpus.Op.write 2 [2], Corpus.Op.depend 2 0, Corpus.Op.endUse 0]) =
        B4.Obs.stopped 5 Corpus.Verdict.reject ∧
      B4.obs
            (B5.W.pre ++
              [Corpus.Op.write 2 [2], Corpus.Op.depend 2 0, Corpus.Op.endUse 2,
                Corpus.Op.endUse 0]) =
          B4.Obs.accepted 7 ∧
        B4.obs
              (B5.W.pre ++
                [Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.store 4 2, Corpus.Op.write 0 [0]]) =
            B4.Obs.stopped 5 Corpus.Verdict.reject ∧
          B4.obs
              (B5.W.pre ++
                [Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.store 4 2, Corpus.Op.endUse 2, Corpus.Op.write 0 [0]]) =
            B4.Obs.accepted 7

-- A682 · EndWitnesses
B5.W.reset_needs_the_end_of_the_block_and_of_its_dependents :
  B4.obs (B5.W.blk ++ [Corpus.Op.reset 0]) =
      B4.Obs.stopped 6 Corpus.Verdict.reject ∧
    B4.obs
          (B5.W.blk ++ [Corpus.Op.endUse 2, Corpus.Op.reset 0]) =
        B4.Obs.accepted 8 ∧
      B4.obs
            (B5.W.blk ++
              [Corpus.Op.write 3 [3], Corpus.Op.depend 3 5, Corpus.Op.endUse 2]) =
          B4.Obs.stopped 8 Corpus.Verdict.reject ∧
        B4.obs
              (B5.W.blk ++
                [Corpus.Op.write 3 [3], Corpus.Op.depend 3 5, Corpus.Op.reset 0]) =
            B4.Obs.stopped 8 Corpus.Verdict.reject ∧
          B4.obs
              (B5.W.blk ++
                [Corpus.Op.write 3 [3], Corpus.Op.depend 3 5, Corpus.Op.endUse 3,
                  Corpus.Op.endUse 2, Corpus.Op.reset 0]) =
            B4.Obs.accepted 11

-- A683 · EndWitnesses
B5.W.surviving_dependent_error_against_autonomous_copy :
  B4.obs
        (B5.W.blk ++
          [Corpus.Op.write 3 [3], Corpus.Op.depend 3 5, Corpus.Op.endUse 2,
            Corpus.Op.reset 0]) =
      B4.Obs.stopped 8 Corpus.Verdict.reject ∧
    B4.obs
        (B5.W.blk ++
          [Corpus.Op.write 3 [3], Corpus.Op.endUse 2, Corpus.Op.reset 0]) =
      B4.Obs.accepted 9

-- A684 · EndWitnesses
B5.W.skipped_action_keeps_its_preparation :
  B4.obs
        (B5.W.pre ++
          [Corpus.Op.write 2 [2], Corpus.Op.depend 2 0, Corpus.Op.endUse 0]) =
      B4.Obs.stopped 5 Corpus.Verdict.reject ∧
    B4.obs
          (B5.W.pre ++
            [Corpus.Op.write 2 [2], Corpus.Op.depend 2 0, Corpus.Op.endUse 2,
              Corpus.Op.endUse 0]) =
        B4.Obs.accepted 7 ∧
      B4.obs
            (B5.W.dutyTop ++ [Corpus.Op.pin 3, Corpus.Op.exit]) =
          B4.Obs.stopped 5 Corpus.Verdict.reject ∧
        B4.obs
            (B5.W.dutyTop ++
              [Corpus.Op.pin 3, Corpus.Op.unpin 0, Corpus.Op.exit]) =
          B4.Obs.accepted 7

-- A685 · EndWitnesses
B5.W.unit_ends :
  B4.obs (B5.W.uu ++ [Corpus.Op.free 3 7]) =
      B4.Obs.accepted 4 ∧
    B4.obs
          (B5.W.uu ++ [Corpus.Op.write 3 [4], Corpus.Op.free 3 7]) =
        B4.Obs.accepted 5 ∧
      B4.obs
            (B5.W.uu ++
              [Corpus.Op.write 3 [4], Corpus.Op.endUse 4, Corpus.Op.free 3 7]) =
          B4.Obs.accepted 6 ∧
        B4.obs
              (B5.W.uu ++
                [Corpus.Op.write 3 [4], Corpus.Op.pin 4, Corpus.Op.free 3 7]) =
            B4.Obs.stopped 5 Corpus.Verdict.reject ∧
          B4.obs
                (B5.W.uu ++
                  [Corpus.Op.write 3 [4], Corpus.Op.pin 4, Corpus.Op.unpin 0,
                    Corpus.Op.free 3 7]) =
              B4.Obs.accepted 7 ∧
            B4.obs
                  (B5.W.uu ++
                    [Corpus.Op.write 3 [4], Corpus.Op.write 2 [2], Corpus.Op.depend 2 3,
                      Corpus.Op.free 3 7]) =
                B4.Obs.stopped 6 Corpus.Verdict.reject ∧
              B4.obs
                    (B5.W.uu ++
                      [Corpus.Op.write 3 [4], Corpus.Op.write 2 [2],
                        Corpus.Op.depend 2 3, Corpus.Op.endUse 2, Corpus.Op.free 3 7]) =
                  B4.Obs.accepted 8 ∧
                B4.obs
                      (B5.W.uu ++
                        [Corpus.Op.write 3 [4], Corpus.Op.free 3 7,
                          Corpus.Op.read 3 [4]]) =
                    B4.Obs.stopped 5 Corpus.Verdict.reject ∧
                  B4.obs
                        (B5.W.uu ++
                          [Corpus.Op.write 3 [4], Corpus.Op.free 3 7,
                            Corpus.Op.write 3 [4]]) =
                      B4.Obs.stopped 5 Corpus.Verdict.reject ∧
                    B4.obs
                          (B5.W.uu ++
                            [Corpus.Op.write 3 [4], Corpus.Op.free 3 7,
                              Corpus.Op.read 0 [0]]) =
                        B4.Obs.accepted 6 ∧
                      B4.obs
                          [Corpus.Op.enter [] [B2.Lot14.lf],
                            Corpus.Op.derive 0 [] Access.Mode.observe,
                            Corpus.Op.endUse 0] =
                        B4.Obs.accepted 3

-- A686 · EndWitnesses
B5.W.each_dynamic_pin_needs_its_own_unpin :
  B4.obs
        [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
          Corpus.Op.pin 0, Corpus.Op.pin 0, Corpus.Op.unpin 0, Corpus.Op.exit] =
      B4.Obs.stopped 5 Corpus.Verdict.reject ∧
    B4.obs
          [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
            Corpus.Op.pin 0, Corpus.Op.pin 0, Corpus.Op.unpin 0, Corpus.Op.unpin 0,
            Corpus.Op.exit] =
        B4.Obs.stopped 5 Corpus.Verdict.reject ∧
      B4.obs
          [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
            Corpus.Op.pin 0, Corpus.Op.pin 0, Corpus.Op.unpin 0, Corpus.Op.unpin 1,
            Corpus.Op.exit] =
        B4.Obs.accepted 7

-- A687 · EndWitnesses
B5.W.no_delivery_in_a_cut_prefix :
  ((List.range 18).all fun n =>
        !(List.take n (B5.elabEdge B5.W.e1)).any
            B5.W.intoD) =
      true ∧
    List.drop 17
        (List.map B5.W.intoD
          (B5.elabEdge B5.W.e1)) =
      [true, false]

-- A688 · DestWitnesses
B5.W.indirect_reach_of_the_destination :
  B5.W.hobs
        (B5.elabEdge
          (B5.W.eD [B4.KOp.depend 7 1])) =
      B4.Obs.accepted 26 ∧
    B5.W.destReserved [0, 1, 2]
          (B5.elabEdge
            (B5.W.eD [B4.KOp.depend 7 1])) =
        false ∧
      B5.W.hobs
            (B5.elabEdge
              (B5.W.eD [B4.KOp.write 1 [1]])) =
          B4.Obs.stopped 24 Corpus.Verdict.reject ∧
        B5.W.hobs (B5.elabEdge B5.W.e1) =
            B4.Obs.accepted 25 ∧
          B5.W.destReserved [0, 1, 2]
              (B5.elabEdge B5.W.e1) =
            true

-- A689 · ExhaustWitnesses
B5.W.physical_shortage_traps_before_entry :
  (∃ tr cfg',
      CF.SRun CF.Toy.tops
          (CF.Toy.cfg1 CF.Toy.ts0
            (B5.W.callSite B5.W.physical))
          tr cfg' ∧
        cfg'.st.log = [CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 5] ∧
          cfg'.SomeTrapped ∧
            ∀
              (tr' :
                List
                  (CF.StepLabel CF.Toy.TI ×
                    CF.SConfig CF.Toy.TI))
              (cfg'' : CF.SConfig CF.Toy.TI),
              CF.SRun CF.Toy.tops cfg' tr' cfg'' → tr' = []) ∧
    Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
          (CF.Toy.srunC
            (CF.Toy.cfg1 CF.Toy.ts0
              (B5.W.callSite B5.W.depthLimit))
            (CF.Toy.solo 0 22)) =
        some
          ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 5,
              CF.Toy.TEv.act 1, CF.Toy.TEv.free 0],
            true) ∧
      Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
          (CF.Toy.srunC
            (CF.Toy.cfg1 CF.Toy.ts0
              (B5.W.callSite
                (CF.Toy.opr (CF.Toy.TReq.act 9) ⋯)))
            (CF.Toy.solo 0 25)) =
        some
          ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 5,
              CF.Toy.TEv.act 9, CF.Toy.TEv.alloc 1,
              CF.Toy.TEv.act 7, CF.Toy.TEv.free 1,
              CF.Toy.TEv.act 1, CF.Toy.TEv.free 0],
            true)

-- A690 · ExhaustWitnesses
B5.W.explicit_failures_keep_the_input_state :
  Option.map
        (fun L =>
          (Corpus.verdictOf
              (Corpus.lstep B5.W.kX L
                (Corpus.Op.alloc 0 1 [B2.Lot14.lf])),
            L.kern.I 2, L.kern.I 3))
        (Corpus.lrun B5.W.kX (Arena.LState.init [])
          B5.W.xq) =
      some
        (Corpus.Verdict.fail, Access.InitSt.moved,
          Access.InitSt.init) ∧
    (Corpus.lrun B5.W.kX (Arena.LState.init [])
            (B5.W.xq ++ [Corpus.Op.read 3 [3], Corpus.Op.exit])).isSome =
        true ∧
      Option.map
            (fun L =>
              Corpus.verdictOf
                (Corpus.lstep B2.Lot14.kB L
                  (Corpus.Op.alloc 0 1 [B2.Lot14.lf])))
            (Corpus.lrun B2.Lot14.kB (Arena.LState.init [])
              B5.W.xq) =
          some Corpus.Verdict.ok ∧
        Option.map
              (fun L =>
                (Corpus.verdictOf
                    (Corpus.lstep B2.Lot14.kB L (Corpus.Op.issue 0 [5] 3)),
                  L.kern.I 0, L.kern.I 1))
              (Corpus.lrun B2.Lot14.kB (Arena.LState.init [])
                (List.take 6 B4.W.twoIssues)) =
            some
              (Corpus.Verdict.fail, Access.InitSt.init,
                Access.InitSt.init) ∧
          B4.obs
              (List.take 6 B4.W.twoIssues ++
                [Corpus.Op.endUse 2, Corpus.Op.reset 0, Corpus.Op.issue 0 [5] 3]) =
            B4.Obs.accepted 9

-- A691 · Boundary
B5.installs_phase {ls : List (Option Nat × Nat)} {p0 : Nat}
  {roots offs : List (Option Nat)} {mods : List (Nat × Nat)} {infos : List B4.OInfo}
  {ins : List (B4.PStep Nat)} :
  B4.installs ls p0 roots offs mods infos = some ins →
    ∀ (s : B4.PStep Nat),
      s ∈ ins → ∃ i, s.phase = B4.Phase.install i

-- A692 · Boundary
B5.elabEdge_tail (e : B5.IEdge) :
  ∃ p,
    B5.elabEdge e =
      p ++
        [B5.tagged B4.Phase.deliver B5.Tag.deliver
            e.deliver,
          B5.tagged B4.Phase.exit B5.Tag.plain
            B4.KOp.exit]

-- A693 · Boundary
B5.cc_late (tr : List B5.CEv) (p : B5.CPh) :
  p ≠ B5.CPh.prep →
    p ≠ B5.CPh.admitted →
      B5.ccRun p tr = some B5.CPh.failed →
        p = B5.CPh.failed ∧ tr = []

-- A694 · Boundary
B5.cc_step_prep {p q : B5.CPh} {x : B5.CEv}
  (hp : p = B5.CPh.prep ∨ p = B5.CPh.admitted)
  (hs : B5.ccStep p x = some q) :
  B5.prepEv x = true ∧
      (q = B5.CPh.prep ∨
        q = B5.CPh.admitted ∨ q = B5.CPh.failed) ∨
    q ≠ B5.CPh.prep ∧
      q ≠ B5.CPh.admitted ∧ q ≠ B5.CPh.failed

-- A695 · Boundary
B5.cc_failure_exposes_nothing (tr : List B5.CEv)
  (p : B5.CPh) :
  p = B5.CPh.prep ∨ p = B5.CPh.admitted →
    B5.ccRun p tr = some B5.CPh.failed →
      tr.all B5.prepEv = true

-- A696 · CompositeWitnesses
B5.W.observed_cancellation_is_an_ordinary_error :
  Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
        (CF.Toy.srunC
          (CF.Toy.cfg1 CF.Toy.ts0
            (B5.W.checkSite B5.W.cancelled))
          (CF.Toy.solo 0 19)) =
      some
        ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 1,
            CF.Toy.TEv.free 0],
          true) ∧
    Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
          (CF.Toy.srunC
            (CF.Toy.cfg1 CF.Toy.ts0
              (B5.W.checkSite
                (CF.Toy.opr (CF.Toy.TReq.act 4) ⋯)))
            (CF.Toy.solo 0 15)) =
        some
          ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 4,
              CF.Toy.TEv.act 7, CF.Toy.TEv.free 0],
            true) ∧
      Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
          (CF.Toy.srunC
            (CF.Toy.cfg1 CF.Toy.ts0 B5.W.checkInAction)
            (CF.Toy.solo 0 27)) =
        some
          ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 5,
              CF.Toy.TEv.act 2, CF.Toy.TEv.free 0],
            true)

-- A697 · CompositeWitnesses
B5.W.composite_creation_cuts :
  B5.ccRun B5.CPh.prep
        [B5.CEv.arg 0, B5.CEv.arg 1] =
      some B5.CPh.prep ∧
    B5.ccRun B5.CPh.prep [B5.CEv.admitFail] =
        some B5.CPh.failed ∧
      B5.ccRun B5.CPh.prep
            [B5.CEv.arg 0, B5.CEv.admitFail] =
          some B5.CPh.failed ∧
        B5.ccRun B5.CPh.prep
              [B5.CEv.arg 0, B5.CEv.admitOk,
                B5.CEv.cancel] =
            some B5.CPh.failed ∧
          B5.ccRun B5.CPh.prep
                [B5.CEv.arg 0, B5.CEv.admitOk,
                  B5.CEv.construct] =
              some B5.CPh.building ∧
            B5.ccRun B5.CPh.prep
                  [B5.CEv.arg 0, B5.CEv.admitOk,
                    B5.CEv.construct, B5.CEv.cancel] =
                none ∧
              B5.ccRun B5.CPh.prep
                    [B5.CEv.arg 0, B5.CEv.admitOk,
                      B5.CEv.construct, B5.CEv.consume 0,
                      B5.CEv.cancel] =
                  none ∧
                B5.ccRun B5.CPh.prep
                      [B5.CEv.arg 0, B5.CEv.admitOk,
                        B5.CEv.construct, B5.CEv.consume 0,
                        B5.CEv.admitFail] =
                    none ∧
                  B5.ccRun B5.CPh.prep
                        [B5.CEv.arg 0, B5.CEv.admitOk,
                          B5.CEv.construct, B5.CEv.consume 0,
                          B5.CEv.yield_, B5.CEv.cancel] =
                      none ∧
                    B5.ccRun B5.CPh.prep
                          [B5.CEv.arg 0, B5.CEv.admitOk,
                            B5.CEv.construct, B5.CEv.consume 0,
                            B5.CEv.yield_, B5.CEv.publish,
                            B5.CEv.start] =
                        some B5.CPh.done ∧
                      B5.ccRun B5.CPh.prep
                            [B5.CEv.arg 0, B5.CEv.admitOk,
                              B5.CEv.construct, B5.CEv.consume 0,
                              B5.CEv.yield_, B5.CEv.publish,
                              B5.CEv.start, B5.CEv.cancel] =
                          none ∧
                        B5.ccRun B5.CPh.prep
                              [B5.CEv.arg 0, B5.CEv.admitOk,
                                B5.CEv.construct, B5.CEv.consume 0,
                                B5.CEv.trap] =
                            some B5.CPh.trapped ∧
                          B5.ccRun B5.CPh.prep
                              [B5.CEv.arg 0, B5.CEv.admitOk,
                                B5.CEv.construct, B5.CEv.consume 0,
                                B5.CEv.trap, B5.CEv.cancel] =
                            none

-- A698 · TermWitnesses
B5.W.base_frame_never_exits_and_a_pinned_local_blocks_the_return :
  B4.obs [Corpus.Op.exit] =
      B4.Obs.stopped 0 Corpus.Verdict.reject ∧
    B4.obs
          [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.exit,
            Corpus.Op.exit] =
        B4.Obs.stopped 2 Corpus.Verdict.reject ∧
      B4.obs
            [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
              Corpus.Op.pin 0, Corpus.Op.exit] =
          B4.Obs.stopped 3 Corpus.Verdict.reject ∧
        B4.obs
              [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
                Corpus.Op.pin 0, Corpus.Op.endUse 0] =
            B4.Obs.stopped 3 Corpus.Verdict.reject ∧
          B4.obs
              [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
                Corpus.Op.pin 0, Corpus.Op.unpin 0, Corpus.Op.exit] =
            B4.Obs.accepted 5

-- A699 · TermWitnesses
B5.W.entry_returns_while_static_storage_stays_pinned :
  Option.map (fun x => x.kern.pins.length)
        (B5.W.srun
          [Corpus.Op.pin 0, Corpus.Op.enter [] [B2.Lot14.lf],
            Corpus.Op.write 1 [1], Corpus.Op.exit]) =
      some 1 ∧
    (B5.W.srun
            [Corpus.Op.pin 0, Corpus.Op.enter [] [B2.Lot14.lf],
              Corpus.Op.write 1 [1], Corpus.Op.exit, Corpus.Op.exit]).isSome =
        false ∧
      (B5.W.srun [Corpus.Op.pin 0, Corpus.Op.endUse 0]).isSome = false

-- A700 · TermWitnesses
B5.W.entry_returns_while_static_storage_stays_pinned_verdicts :
  Option.map
        (fun L =>
          (L.kern.pins.length,
            Corpus.verdictOf
              (Corpus.lstep B2.Lot14.kB L Corpus.Op.exit)))
        (B5.W.srun
          [Corpus.Op.pin 0, Corpus.Op.enter [] [B2.Lot14.lf],
            Corpus.Op.write 1 [1], Corpus.Op.exit]) =
      some (1, Corpus.Verdict.reject) ∧
    Option.map
        (fun L =>
          Corpus.verdictOf
            (Corpus.lstep B2.Lot14.kB L (Corpus.Op.endUse 0)))
        (B5.W.srun [Corpus.Op.pin 0]) =
      some Corpus.Verdict.reject

-- A701 · TermWitnesses
B5.W.unpin_needs_external_done :
  (Corpus.lrun B2.Lot14.kB (Arena.LState.init [])
          [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
            Corpus.Op.pin 0, Corpus.Op.unpin 0]).isSome =
      true ∧
    (Corpus.lrun B5.W.KN.toK (Arena.LState.init [])
            [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
              Corpus.Op.pin 0, Corpus.Op.unpin 0]).isSome =
        false ∧
      Option.map (fun x => x.kern.pins.length)
          (Corpus.lrun B5.W.KN.toK
            (Arena.LState.init [((none, none, 0), true)])
            [Corpus.Op.pin 0, Corpus.Op.enter [] [B2.Lot14.lf],
              Corpus.Op.write 1 [1], Corpus.Op.exit]) =
        some 1

-- A702 · TermWitnesses
B5.W.dependency_on_a_dying_local_is_refused :
  B4.obs
        [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
          Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 1 [1],
          Corpus.Op.depend 0 1] =
      B4.Obs.stopped 4 Corpus.Verdict.reject ∧
    B4.obs
          [Corpus.Op.enter [] [B2.Lot14.lf],
            Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 1 [1],
            Corpus.Op.derive 1 [1] Access.Mode.observe,
            Corpus.Op.store 2 0] =
        B4.Obs.stopped 4 Corpus.Verdict.reject ∧
      B4.obs
          [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
            Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 1 [1],
            Corpus.Op.depend 1 0, Corpus.Op.exit] =
        B4.Obs.accepted 6

-- A703 · TermWitnesses
B5.W.entry_final_status :
  Option.map (fun L => B5.W.statusClean L.kern 0)
        (B5.W.srun2 (B5.W.entryStatus ++ [Corpus.Op.exit])) =
      some true ∧
    Option.map (fun L => B5.W.statusClean L.kern 0)
          (B5.W.srun2
            (B5.W.entryStatus ++ [Corpus.Op.depend 0 1, Corpus.Op.exit])) =
        some false ∧
      Option.map (fun L => B5.W.statusClean L.kern 0)
            (B5.W.srun2
              [Corpus.Op.derive 1 [1] Access.Mode.observe,
                Corpus.Op.derive 0 [0] Access.Mode.modify,
                Corpus.Op.enter [2, 3] [B2.Lot14.lf], Corpus.Op.write 3 [0],
                Corpus.Op.store 2 0, Corpus.Op.exit]) =
          some false ∧
        Option.map (fun L => B5.W.statusClean L.kern 0)
            (B5.W.srun2
              (B5.W.entryStatus ++ [Corpus.Op.pin 0, Corpus.Op.exit])) =
          some false
```

### 6.3 Bilan F2

Aucun statut hérité ne change ; une ligne de bilan ne décharge aucune preuve. « Réalisé par B5 » désigne seulement ce que les énoncés et témoins de ce travail établissent, avec leurs prémisses.

#### 6.3.1 Les quinze lignes de B3.12.1 telles que B4.12 les porte

| Ligne héritée | Contribution de B5 | Reste, receveur |
|---|---|---|
| L1 / P26 / B1-R01 / B2-R01 | Identités de réservation indexées (`RKey`) ; fraîcheur noyau `r.ident = s.A.length` en prémisse | activations fraîches, rôles, substitutions : référence B3, B4–B6, B8 |
| L2–L3 / F3 | Préparation et ordre de l'arête d'erreur (`elabEdge`, `edgeOrder`) ; persistance sur l'intervalle (A591) | `Flow0`, contenus, rang maximal : référence B3, B8 |
| L4 / F2 | aucune | référence B3 |
| L5 / F1 | aucune simulation ; témoin manquant attrapé par `witMatchAll` (A602) | simulation et préservation : référence B3 ; B7 |
| B2-R03/H20 | Suffixe réel et actions LIFO sélectionnées par motif sur la machine du bloc B2 (A659–A663) ; inscription partielle (A667) ; unités créées (A685) | `ScopeClosed` en postcondition : référence B3, B5/B7/B8 |
| B2-H16 | O5 contre O8 (A681), fins partielles et conjointes (A685) | ancres de racine commune : référence B3 |
| B2-H17 / A150/A160 | aucune nouvelle | référence B3, B7 |
| B2-R08 / EX-22 | T1 (A679), devoir mandataire par pin (A678, A686) ; `EndAdmissible` non instancié | référence B3, Spec 4, B4/B7 |
| B2-R02 | aucune | référence B3, B4/B8, réalisation |
| L6 / B1-R02 | aucune | référence B3, Spec 4, B7, B8 |
| L7 / B1-R03 | aucun contact après la fin d'une unité (A685) ; atteinte indirecte de `D` (A688) | `ValidityOnce.ends`, `Touches` : référence B3, B7/B8 |
| B1-R04/R05 / B2-R04/R05/R06 | Issues, nettoyage et échec de préparation : arête d'erreur (A626), coupures (A631, A687), échecs explicites (A690), création composite (A695, A697) | captures (B6), annulation et interférence (B7) |
| L8 / B1-R06–08 / B2-R07/H19 | aucune (fragment séquentiel) | B7 |
| F3 / B1-R09/R10 / B2-R09 | aucune | B8, réalisation |
| L9 / P31/P35–37 | absence de `reject` pour les retraits dus (A618, A625), fragment de F1 | `LocalPres`, `PendingReject` : référence B3, B8 |

#### 6.3.2 Les vingt lignes de B4.9

| Ligne | Contribution de B5 | Statut hérité |
|---|---|---|
| B4-O01 | aucune | partial |
| B4-O02 | cession propre d'une réservation et réemploi dans l'appelé (A605) | partial |
| B4-O03 | après O6, seulement des installations (A691) | partial |
| B4-O04 | transferts de charge et de conteneur entier contrôlés par O4 (A634, A640, A641) | partial |
| B4-O05 | persistance d'une réservation sur l'intervalle (A580, A591, A608) | partial |
| B4-O06 | aucune | proved |
| B4-O07 | aucune | partial |
| B4-O08 | aucune | open |
| B4-O09 | aucune | open |
| B4-O10 | livraison réelle par un O4 du conteneur entier puis O7 (A626, A692) ; interférence : B7 | partial |
| B4-O11 | T1 et devoir mandataire (A678, A679) | open |
| B4-O12 | O5 contre O8 (A681), O5 distant (A685) | partial |
| B4-O13 | aucune | partial |
| B4-O14 | aucune | partial |
| B4-O15 | arêtes sélectionnées réelles (A626), unités créées (A685), fermeture LIFO (A661), effets de préfixe retenus (A647, A652) | partial |
| B4-O16 | aucune | open |
| B4-O17 | aucun contact après la fin (A685) | open |
| B4-O18 | aucune | open |
| B4-O19 | fragment de l'exclusion de `PendingReject` (A618, A625) | partial |
| B4-O20 | aucune | open |

#### 6.3.3 Limites de B4.10 et B4.11

Cas de B4.10 que B5 exerce : CF-T15 (A647, A648, A626, A633) ; CF-T43 (A652, remplacement interrompu ; le remplacement sur place distincte contre destruction d'ancre reste `open`) ; CF-T13 et CF-T14 (aucune contribution) ; B4-T13 (lecture différée après consommation : A680, `errdefer` sur source déplacée) ; B4-T14 (aucune) ; B4-T22 (A690, A689) ; B4-T23 (A685 : fin d'unité bloquée par pin et par O5 ; la fermeture qui échoue avant la livraison reste `open`) ; B4-T26 (A631, A687). Les autres lignes de B4.10.1 et B4.10.2 sont inchangées et hors du périmètre de B5.

Limites de B4.11 : la tâche B7 du bloc B4 (« B4/B5 must connect actual selected interruptions, prefixes and B1 trap semantics ») reçoit l'arête sélectionnée réelle (A626), les préfixes (A631, A687) et le `trap` de la machine du bloc B2 (A664, A689) ; D1 du bloc B4 (fermetures et non-livraison) reçoit A687 et A661 ; D4 du bloc B4 (livraison due) reçoit A626 ; D6 du bloc B4 (devoirs) reste `open`. La lecture de B4.11.3 sur A461 (une liste de fermetures pourrait contenir un O4 vers `D`) est confirmée par la nécessité d'un contrôle séparé : `edgeOrder` et A687. Les énoncés généraux du bloc B4 sur `KernelOp` excluent O17–O19 ; B5 n'étend pas cette quantification.

#### 6.3.4 Cas CF-T, cas liés et cas locaux

Voir la section 9.

## 7. Indépendance de l'élaboration et des disciplines

Contrôle demandé : aucune fonction d'élaboration ni aucun contrôle de désignation, de formation ou de fermeture ne mentionne, dans sa fermeture de dépendances, un pas du noyau, une de ses préconditions, ni le jugement du bloc B3.

Aucune fermeture ne contient de constante d'un module `Ern.MemoryModel.*`. Méthode (outil hors dépôt, `lake env lean`) : pour chaque racine, fermeture transitive des constantes employées (type et valeur), puis recherche de toute constante dont le nom contient `KernelOp.Step`, `lstep`, `lrun`, `judge`, `Judged`, `Outcome3`, ou, dans `Ern.MemoryModel`, `Pre` ou `Eff`. Résultat : aucune.

| Racine | Constantes dans la fermeture | Modules `Ern.*` de la fermeture |
|---|---|---|
| `desigDisc` | 556 | `B4.Plan`, `B4.PlanFacts`, `B5.Discipline` |
| `witMatchAll` | 457 | `B4.Plan`, `B5.Discipline` |
| `elabEdge` | 156 | `B4.Plan`, `B5.Discipline`, `B5.EdgePlan` |
| `edgeOrder` | 562 | `B4.Plan`, `B5.Discipline`, `B5.EdgePlan`, `B5.Withdrawal` (la définition `dueKeys` et ses auxiliaires seulement) |
| `elabTry` | 479 | `B4.Plan`, `B5.TryMatch` |
| `elabMatch` | 511 | `B4.Plan`, `B5.TryMatch` |
| `asMatch` | 78 | `B4.Plan`, `B5.TryMatch` |
| `resolveInj` | 406 | `B5.TryMatch` |
| `elabLit` | 113 | `B4.Plan`, `B5.Aggregate` |
| `dispositionOK` | 28 | `B5.Aggregate` |
| `t2` | 417 | `B5.Formation` |
| `t1` | 87 | `B5.Formation` |
| `selOcc` | 113 | `CF.Interface`, `CF.ScopeSyntax`, `CF.Syntax`, `B5.Closure` |
| `retReason` | 392 | `B5.Closure`, `B5.ReasonSel` |
| `prepStable` | 488 | `B4.Plan`, `B5.Closure`, `B5.Discipline`, `B5.EdgePlan` |
| `ccRun` | 416 | `B5.Boundary` |

Imports des modules d'énoncés généraux : pour chacun des treize modules `Release`, `Persist`, `Discipline`, `PlanKernel`, `ResvLink`, `Withdrawal`, `EdgePlan`, `TryMatch`, `Aggregate`, `Closure`, `ReasonSel`, `Formation`, `Boundary`, la fermeture transitive de ses imports ne contient ni `Ern.Corpus.Runner`, ni un module de témoins (`*Witnesses`, `WitnessBase`, `EdgeInstance`, ni les bases de témoins des blocs précédents). Les treize contrôles rendent la liste vide. Les modules de témoins, eux, importent l'exécuteur et comparent les plans aux verdicts du noyau.

## 8. Annexe 1

### 8.1 Les quinze théorèmes repris

Repris dans les modules de B5, énoncés reformulés avec `B4.obs` quand le fichier joint lisait un booléen ; les fichiers joints ne sont ni copiés ni importés.

| Théorème joint | Lot | Id | Verdicts attendus | Verdicts obtenus |
|---|---|---|---|---|
| `release_order_is_not_observable_between_sibling_reservations` | A2 | A563 | les deux ordres d'O3 acceptés, mêmes activités et initialisations ; une seule retirée : écriture rejetée (arrêt à 6) | conformes : accepté (7) et (8) dans les deux ordres, projections égales, arrêt à 6 |
| `release_of_a_reservation_with_a_live_derivative_is_rejected` | A2 | A570 | parent d'abord : arrêt à 5 ; inverse : accepté | conformes : arrêt à 5 ; accepté (7) ; `¬ReleasePre s 4` |
| `anchor_on_a_reservation_blocks_its_release` | B2 | A594 | ancres `[4]` ; O3 de 4 : arrêt à 6 ; accepté après la fin du dépendant | conformes : arrêt à 6 ; accepté (8) |
| `delivered_error_leaves_only_the_reservation_and_the_delivered_value` | C1 | A635 | sous-appel accepté (9) ; 5 inactive, 4 active, `D` `Init` ; écriture de `x` : arrêt à 9 ; déplacement et O3 dans les deux ordres, puis écriture acceptés | conformes : accepté (9), arrêt à 9, accepté (12) dans les deux ordres |
| `delivered_error_is_anchored_on_the_source_not_on_a_reservation` | B4 | A636 | ancres `[1]` ; O3 et écritures acceptés ; fin de la source : arrêt à 11, acceptée après la fin de la valeur | conformes : accepté (11) et (14), arrêt à 11, accepté (13) |
| `stored_authority_follows_the_extracted_payload` | C2 | A642 | extraction et fin du conteneur acceptées, charge `Init` ; écriture de la source : arrêt à 7 jusqu'à la fin de la nouvelle place ; conteneur terminé sans extraction : autorité inactive | conformes : accepté (6), `Init`, arrêt à 5 et à 7, accepté (9), accepté (7), autorité inactive |
| `dependent_value_leaves_the_source_writable_stored_authority_does_not` | D3 | A681 | O5 : écriture acceptée, fin de la source : arrêt à 5 ; O8 : écriture : arrêt à 5, acceptée après la fin du conteneur | conformes : accepté (6), arrêt à 5, accepté (7), arrêt à 5, accepté (7) |
| `reset_needs_the_end_of_the_block_and_of_its_dependents` | D3 | A682 | reset : arrêt à 6 tant que le bloc vit, accepté après la fin de sa place ; avec un dépendant : arrêt à 8 ; acceptés après la fin du dépendant | conformes : arrêt à 6, accepté (8), arrêt à 8 (deux fois), accepté (11) |
| `base_frame_never_exits_and_a_pinned_local_blocks_the_return` | E3 | A698 | base : arrêt à 0 ; local pinned : sortie et fin d'usage, arrêt à 3 ; sortie acceptée après le retrait du pin | conformes, plus `[enter, exit, exit]` arrêt à 2 ; accepté (5) |
| `entry_returns_while_static_storage_stays_pinned` | E3 | A699, A700 | retour de l'entrée accepté, un pin subsiste ; sortie de la base et fin de la place refusées ; préfixe accepté et verdict du pas suivant | A699 : un pin subsiste, les deux runs suivants n'aboutissent pas ; A700 : préfixe de quatre pas accepté avec un pin, sortie suivante `reject` ; après `pin 0`, `endUse 0` `reject` |
| `release_commute_frame_held` | A1 | A551 | théorème général | prouvé, mêmes hypothèses que le fichier joint |
| `release_of_a_place_held_authority_does_not_commute` | A1 | A564 | holder de 5 : la place 2 ; chaque O3 seul accepté (8) ; 4 puis 5 : arrêt à 8 ; 5 puis 4 : accepté (9) | conformes |
| `parameter_derived_from_a_reservation_reanchors_on_it` | B2 | A595 | `nested` accepté (11) ; ancres `[4]` ; O3 de 4 : arrêt à 11 ; après transfert : arrêt à 12 ; accepté après la fin du dépendant (13) | conformes |
| `designation_through_the_root_gives_an_accepted_edge` | B2 | A596 | `elabFail`, sœurs, ancres `[0]`, accepté (12) | conformes |
| `designation_through_a_live_reservation_is_elaborated_and_blocks_the_withdrawal` | B2 | A597 | `elabFail`, ancres `[4]`, arrêt à 11 | conformes |

### 8.2 Attentes de conception

| Situation | Plan ou contrôle | Attendu | Obtenu |
|---|---|---|---|
| `f(move x, try g())`, `g` livre une erreur | `fx` (A647) ; arête `elabEdge e1` (A626) | arête d'erreur ; `x` reste `Init` | `fx` accepté (9) ; écriture de `x` : arrêt à 9 ; après l'O3 de la réservation, `x` `Init` et écriture acceptée (11) ; un seul O6, celui du sous-appel ; aucun O4 de `x` |
| `f(transform(move x), try g())` | `tx` (A648) | `x` `Moved` | accepté (16) ; `x` `Moved` ; lecture : arrêt à 16 ; résultat de `transform` `Init`, sa fin acceptée (17) |
| `f(open(path), try g())`, devoir obligatoire | `dispositionOK` (A651) | refusé | `dispositionOK` faux pour la valeur anonyme (niveau 2) ; noyau sur le mandataire : `pin` puis `exit`, arrêt à 5 |
| poignée nommée, `errdefer` enregistré | `dispositionOK` (A651) | admis | `dispositionOK` vrai ; noyau : accepté (7) |
| `Splash { logo: move logo, background: try load(...) }`, échec | `fx` (A647), plan de littéral (A650) | `logo` non consommé ; `errdefer` légal après le retrait | même séquence que la première ligne : non consommé, écriture acceptée après l'O3 (11) ; le plan de littéral place les transferts après la dernière expression de champ |
| `S { a: move x, b: g(x) }` | A649 | admis | O9 sous réservation accepté (5) ; O1 `Observe` sous réservation accepté (5) |
| `S { a: move x, b: g(mut x) }` | A649 | refusé (O1 `Modify` sous réservation) | O1 `Modify` sous réservation : arrêt à 4 ; O10 : arrêt à 4 |
| `S { a: move x, b: move x }` | `elabLit` (A650) | refusé au second O1 `Modify` de remplacement | plan : `O1 Observe`, `O1 Observe`, deux O3, deux O1 `Modify`, deux O4 ; arrêt à 8 au second O1 `Modify`, avant tout transfert |
| résultat à discriminant et charge commune, `Init` | A634, A626 | livré, un seul O4 de `P` vers `D` | accepté (3), les deux feuilles de la destination `Init` ; l'arête complète livre par un O4 puis O7 (A692) |
| une partie par alternative, inactive `Uninit` | A634 | livraison rejetée | O4 du conteneur entier : arrêt à 2 ; partie par partie : accepté (4) |
| `try` entre domaines distincts, une injection | `resolveInj`, `elabTry` (A638, A640) | admis | variante résolue ; construction acceptée (6) |
| aucune injection ou deux | A638, A639 | mal formé | `resolveInj` rend `none` ; `elabTry` et `elabMatch` rendent `none` |
| variante de même forme non déclarée | A638 | mal formé | `none` |
| retour d'une variable contenant l'erreur extérieure | `retReason` (A668) | `Error` | `Error` ; égal au constructeur direct |
| retour de `Ok(Err(e))` | A668 | `Ordinary` | `Ordinary` |
| `defer file.close();`, `E!void` | `t2` (A676) | refusé à la formation | `t2` faux |
| `defer { try file.close(); }` | `t2` (A677) | mal formé | `t2` faux, aussi dans un bloc de l'action ; vrai pour une fonction appelée qui garde sa frontière |
| `let ignored = file.close();` | `t2` (A676, A678) | admis par T2 | `t2` vrai |
| `if step(...) is ::Err(error) { ... }` | `t2` (A676) | admis par T2 | `t2` vrai |
| ouvrir, écrire, fermer sans bloc intérieur, `close` échoue | `owcFlat`, `rxMove` (A680) | refusé | la machine sélectionne l'`errdefer` (`act 1`) ; noyau : son pas consommant sur la source déplacée, arrêt à 12 |
| avec bloc intérieur | `owcBlock`, `rxRead` (A680) | admis sur les deux chemins | chemin d'échec de `close` : aucune action sélectionnée ; jumeau noyau accepté (11) ; le chemin de succès n'est pas exécuté à part |
| `defer arena.reset()`, erreur dépendante d'un bloc | A683 | refusé | arrêt à 8 ; diagnostic copié : accepté (9) |
| appel ordinaire sans pile | `physical` (A689) | `trap` avant l'entrée | `trap` après `[alloc 0, act 5]`, aucun pas ne suit ; aucun `fail` d'O6 |
| retour de l'entrée avec pin dynamique sur statique | A699, A700, A701 | `NormalTerminal` possible, pin subsistant | retour accepté, un pin subsiste, aussi sous `KN` ; `NormalTerminal` lui-même n'est pas représenté |

### 8.3 Contrastes rejoués

| Séquence | Attendu | Obtenu (Id) |
|---|---|---|
| huit places, `write 0 [1, 2]`, `transfer 0 4` | arrêt à 2 | arrêt à 2 (A634) |
| même forme, `write 0 [1, 2, 3]`, `transfer 0 4` | accepté (3) | accepté (3) (A634) |
| même forme, `write 0 [1, 2]`, `transfer 1 5`, `transfer 2 6` | accepté (4) | accepté (4) (A634) |
| six places, `write 0 [1, 2]`, `transfer 0 3` ; avec `write 0 [1]` | accepté (3), destination `Init` ; arrêt à 2 | conformes (A634) |
| `pre ++ […, derive 0 [0] modify, derive 0 [0] modify]` | arrêt à 8 | arrêt à 8 (A650) |
| même préfixe, second O1 de footprint vide | accepté (9) | accepté (9) (A650) |
| deux sources distinctes | accepté (11) | accepté (11) (A650) |

## 9. Corpus

Exercice : F formation, P discipline de protocole, G énoncé général, N témoin noyau seulement, C contrat, I interface future nommée.

### 9.1 Les dix cas CF-T attribués à B5

| Cas | Exercice | Témoins, jumeau | Reste |
|---|---|---|---|
| CF-T06 | N, P | A684 : préparation d'une action ignorée, refus et jumeau accepté (7) ; A667 inscription partielle | captures réelles (B6) |
| CF-T15 | P, G, N | A647/A648 source préservée contre consommée ; A626 arête sélectionnée ; A633 traitement local | interférence (B7) |
| CF-T16 | N | A684, A667 | captures (B6) |
| CF-T17 | G, N | A666 occurrences imbriquées, A665 attente sans rejeu, A661 | au plus une occurrence en cours par niveau |
| CF-T18 | F, N | A680 ouvrir, écrire, fermer | — |
| CF-T37 | N | A664 `trap` pendant une action | `trap` global multi-contexte (B1-D01, B7) |
| CF-T38 | N | A689 chemin épuisé, compteur logique contre pénurie ; A695 | limites réelles (réalisation) |
| CF-T39 | N | A686 chaque pin demande son O16 ; A682/A683 reset | réemploi d'octroi (B7) |
| CF-T60 | N | A697 coupures, A695 | C5 (B7) |
| CF-T61 | N | A699–A703 statut d'entrée, pin statique | enfants vivants (B7, Spec 9) |

Cas liés cités par B5.10.3 : CF-T13 et CF-T14 (aucun témoin) ; CF-T22, CF-T34, CF-T35, CF-T40, CF-T46, CF-T49 (aucun témoin, bloc B7) ; CF-T31 et CF-T32 (coupures de l'automate abstrait, A697, sans C5 ; bloc B7) ; CF-T33 et CF-T36 (aucun témoin) ; CF-T43 (A652, partiel) ; B4-T22 (A690) ; B4-T23 (A685, partiel) ; B4-T26 (A631, A687) ; B4.6.2 (A688). Cas de B5.5.5 : `held` (A564), `nested` (A595, A604), `edge 0` et `edge 4` (A596–A598), plusieurs réservations sœurs (A563, A566–A569), O5 direct (A600), route cachée (A599).

### 9.2 Les cas B5-T01 à B5-T20

| Cas | Distinction | Exercice | Témoins et jumeau |
|---|---|---|---|
| B5-T01 | variable contenant l'erreur extérieure contre erreur imbriquée dans un succès | G (définition), N | A668 |
| B5-T02 | bloc intérieur fermé sous `Ordinary` contre propagation depuis le bloc actif | N (machine B2) | A669 : 25 pas `[alloc 0, alloc 1, free 1, act 1, free 0]` contre 29 pas avec `act 2` |
| B5-T03 | injection directe contre absente ou ambiguë | F, G | A638, A639, A640 |
| B5-T04 | réservations retenues par une erreur traitée localement contre abandonnées | P, N | A633 contre A626 |
| B5-T05 | liste vide ; échec tardif d'une préparation avant l'entrée | P, N | A632 ; A690 |
| B5-T06 | O13 bloqué avant la livraison | N | A685 (pin et O5 distant bloquent la fin, jumeaux acceptés) |
| B5-T07 | aucune sortie fabriquée sur un préfixe coupé | P, N | A631, A687 |
| B5-T08 | atteinte indirecte à `D` sans exercice de `r` | P, N | A688 : `depend 7 1` accepté (26) par le noyau, refusé par `destReserved` ; écriture de la feuille 1 : arrêt à 24 ; `e1` accepté (25) et `destReserved` vrai |
| B5-T09 | captures partielles ou d'une action ignorée | N | A684, A667 |
| B5-T10 | occurrences imbriquées et attente sans rejeu | G, N | A666, A665, A661 |
| B5-T11 | porteur de taille nulle et porteur non initialisé | N | A685 : O13 d'une unité jamais initialisée accepté (4) ; empreinte vide (décision 11) |
| B5-T12 | indisponibilité de l'arène contre reset illégal | N | A690 (O18 en échec, état préservé, reset puis nouvel essai accepté (9)) contre A682 |
| B5-T13 | interruption pendant `x = try f(x)` | N | A652 |
| B5-T14 | `trap` pendant un cleanup | N | A664 |
| B5-T15 | chemin de diagnostic épuisé | N | A689 |
| B5-T16 | statut d'entrée autonome | N | A703 |
| B5-T17 | discriminant préservé contre corrompu | P, N | A673 : `e1w` accepté (26) par le noyau, refusé par `prepStable` ; `e1` admis |
| B5-T18 | annulation observée avant le retour contre demande pendant une fermeture | N | A696, A670 |
| B5-T19 | fins conjointes et partielles ; O5 distant | N | A685 |
| B5-T20 | contenu suivi non vide ; aucun contact après la mort effective | N | A685 (contact après `free` : arrêt à 5 ; lecture indépendante acceptée (6)) |

### 9.3 Cas nouveaux

| Cas | Distinction | Témoins |
|---|---|---|
| B5-T21 | retrait avancé avant la préparation de l'erreur, accepté par le noyau, refusé par `edgeOrder` | A630 |
| B5-T22 | conteneur discriminé à une partie par alternative contre emplacement commun | A634 |
| B5-T23 | double déplacement direct d'une source contre deux sources et footprint vide | A650 |
| B5-T24 | ouvrir, écrire, fermer avec et sans bloc intérieur | A680 |
| B5-T25 | O16 sous un contrat sans attestation (run qui n'aboutit pas, pas non localisé) | A701 |
| B5-T26 | dépendance d'un local extérieur sur un local plus jeune, refusée à sa création | A702 |
| B5-T27 | coupures de création composite sur le candidat de référence | A697 |

## 10. Écarts entre noyau et protocole

Chaque plan que le noyau accepte et qu'une discipline de B5 refuse, avec son jumeau accepté par les deux.

| Plan | Noyau | Discipline en défaut | Jumeau | Id |
|---|---|---|---|---|
| réservation présente sur une route | accepté (6) | `desigDisc` (B5.5.2) | sans la route : `desigDisc` vrai, accepté (6) | A599 |
| réservation ancre directe d'un O5 | accepté (8) | `desigDisc` | ancre sur la racine : accepté (8) | A600 |
| réservation stockée par O8 | accepté (6) | `desigDisc` | stockage d'une autre autorité : accepté (7) | A601 |
| retrait avancé de l'arête `e1` | accepté (25) | `edgeOrder` (B5.3.2) | `elabEdge e1` : les deux admettent | A630 |
| retrait avancé de l'arête `e1c` | accepté (26) | `edgeOrder` | `elabEdge e1c` admis par `edgeOrder` et arrêté par le noyau à 19 : le contraste vaut dans l'autre sens | A630 |
| discriminant de `P` réécrit après la fin de l'arête (`e1w`) | accepté (26) | `prepStable` (B5.1.3) | `e1` | A673 |
| `depend 7 1` sur la feuille de `D` (`eD`) | accepté (26) | `destReserved` (B4.6.2) | `e1` | A688 |
| témoin d'autorité omis (dérivation depuis la racine sans témoin) | verdict non énoncé pour ce plan ; le jumeau avec témoin, aux mêmes opérations rendues, est accepté (6) | `witMatchAll` (B4.4) | témoin déclaré : les deux contrôles vrais, accepté (6) | A602 |

Refus sans plan exécutable : T2 (A676, A677), T1 (A679), résolution d'injection (A638) : « sans objet » pour le noyau. Valeur anonyme à devoir (A651) : `dispositionOK` refuse ; le noyau, sur le mandataire, refuse aussi la sortie (arrêt à 5). `dispositionOK` n'a donc pas de paire « acceptée par le noyau, refusée par B5 » : l'écart demandé par le brief manque pour cette discipline. Le contrôle de formation T2 n'a pas de plan.

## 11. Raccordements

### 11.1 Théorèmes réutilisés hors de B5

Théorèmes de `S` et des blocs B2 à B4 employés directement par un théorème écrit, avec leurs axiomes et les identifiants qui les emploient (outil hors dépôt) :

| Théorème | Module | Axiomes | Employé par |
|---|---|---|---|
| `B4.ResvRun.preserve` | `B4.Reservation` | `[propext, Quot.sound]` | A608 |
| `B4.Shrink.ancs` | `B4.Isolation` | `[propext, Quot.sound]` | A578 |
| `B4.Shrink.trans` | `B4.Isolation` | `[propext]` | A578 |
| `B4.ancs_append_lt` | `B4.Isolation` | `[propext, Quot.sound]` | A575 |
| `B4.exit_ancs_sub` | `B4.Isolation` | `[propext, Quot.sound]` | A578 |
| `B4.resv_after` | `B4.Reservation` | `[propext, Quot.sound]` | A577 |
| `B4.shrink_map` | `B4.Isolation` | `[propext, Quot.sound]` | A578 |
| `B4.step_old` | `B4.Reservation` | `[propext, Quot.sound]` | A607 |
| `CF.Toy.srunC_sound` | `CF.ScopeToy` | `[propext, Quot.sound]` | A664, A672, A689 |
| `CF.Toy.srun_trapped` | `CF.ScopeWitnesses` | `[propext, Quot.sound]` | A664, A689 |
| `CF.Toy.trappedAt_some` | `CF.ScopeWitnesses` | `[propext, Quot.sound]` | A664, A689 |
| `CF.actions_order_run` | `CF.ScopeRuns` | `[propext, Quot.sound]` | A661 |
| `CF.completion_path_run` | `CF.ScopeRuns` | `[propext, Quot.sound]` | A663 |
| `CF.exit_path_run` | `CF.ScopeRuns` | `[propext, Quot.sound]` | A662 |
| `CF.itemIds_append` | `CF.ScopeFrame` | `[propext]` | A672 |
| `CF.itemIds_closing` | `CF.ScopeFrame` | `[propext]` | A672 |
| `CF.sget.eq_2` | `CF.ScopeMachine` | `[]` | A671 |
| `Corpus.KD.ddSound` | `Corpus.Runner` | `[]` | A623, A629 |
| `Corpus.RunsTo.reach` | `Corpus.Runner` | `[propext, Quot.sound]` | A621, A628 |
| `Corpus.lstep_sound` | `Corpus.Runner` | `[propext, Quot.sound]` | A619 |
| `Corpus.runsTo` | `Corpus.Runner` | `[propext, Quot.sound]` | A621, A628 |
| `Access.DependPre.anchorActive` | `Access.Ops` | `[propext, Quot.sound]` | A573 |
| `Access.DerivePre.active` | `Access.Ops` | `[propext, Quot.sound]` | A576, A578 |
| `Access.ExitPre.origins` | `Access.Ops` | `[propext, Quot.sound]` | A578 |
| `Access.Frames.enter_ancs_lt` | `Access.Preserve.Frames` | `[propext, Quot.sound]` | A578 |
| `Access.Frames.enter_get` | `Access.Preserve.Frames` | `[propext, Quot.sound]` | A578 |
| `Access.Frames.enter_lt` | `Access.Preserve.Frames` | `[propext, Quot.sound]` | A578 |
| `Access.Frames.exitG_origin` | `Access.Preserve.Frames` | `[propext, Quot.sound]` | A578 |
| `Access.Frames.exitG_same` | `Access.Preserve.Frames` | `[propext, Quot.sound]` | A578 |
| `Access.Frames.exitG_surv` | `Access.Preserve.Frames` | `[propext, Quot.sound]` | A578 |
| `Access.Frames.exit_A_get` | `Access.Preserve.Frames` | `[propext, Quot.sound]` | A578 |
| `Access.Frames.firstSurv_some` | `Access.Preserve.Frames` | `[propext, Quot.sound]` | A573, A578 |
| `Access.FreePre.access` | `Access.Ops` | `[propext, Quot.sound]` | A577 |
| `Access.Guarded.ok_iff` | `Access.Lemmas` | `[]` | A552, A573, A578, A579, A580, A591, A592, A608 |
| `Access.ReleasePre.active` | `Access.Ops` | `[propext, Quot.sound]` | A549, A573, A578, A579 |
| `Access.ReleasePre.anchors` | `Access.Ops` | `[propext, Quot.sound]` | A549 |
| `Access.ReleasePre.derived` | `Access.Ops` | `[propext, Quot.sound]` | A549 |
| `Access.ReleasePre.holderRight` | `Access.Ops` | `[propext, Quot.sound]` | A549 |
| `Access.ReleasePre.noActiveDesc` | `Access.Ops` | `[propext, Quot.sound]` | A549 |
| `Access.S3.Usable.congr` | `Access.Lemmas` | `[propext]` | A549 |
| `Access.SplitPre.active` | `Access.Ops` | `[propext, Quot.sound]` | A578 |
| `Access.StorePre.derivedHeld` | `Access.Ops` | `[propext, Quot.sound]` | A573 |
| `Access.WF3.footprints` | `Access.Invariants` | `[propext, Quot.sound]` | A577 |
| `Access.WF3.frames` | `Access.Invariants` | `[propext, Quot.sound]` | A576, A580, A591, A608 |
| `Access.chain_cons` | `Access.Lemmas` | `[propext, Quot.sound]` | A575 |
| `Access.chain_lt` | `Access.Lemmas` | `[propext]` | A573, A576 |
| `Access.chain_none` | `Access.Lemmas` | `[propext]` | A575, A576, A578 |
| `Access.kstep_iff` | `Access.Main` | `[propext, Quot.sound]` | A609 |
| `Access.length_mapI` | `Access.Lemmas` | `[propext]` | A573 |
| `Access.lt_of_getElem?` | `Access.Basic` | `[propext]` | A548, A549, A573, A576, A577, A578, A607 |
| `Access.op_preserves` | `Access.Main` | `[propext, Quot.sound]` | A580, A591, A608, A612 |
| `Access.op_preserves_heldAnchored` | `Access.Main` | `[propext, Quot.sound]` | A580, A591, A608, A612 |
| `Access.reachable_inv` | `Access.Main` | `[propext, Quot.sound]` | A623, A629 |
| `Access.releaseEff_eq` | `Access.Lemmas` | `[propext]` | A546, A548, A573, A578, A579 |
| `Access.release_ancs` | `Access.Lemmas` | `[propext, Quot.sound]` | A549 |

Ils sont employés avec leurs prémisses exactes. Énoncés élaborés des principaux :
- `Access.op_preserves`, `Access.op_preserves_heldAnchored` : préservation de `KInv` et `HeldAnchored` par un pas accepté (S1 §57) ;
- `Access.reachable_inv` : `KInv` et `HeldAnchored` sur un état atteignable ;
- `B4.ResvRun.preserve` (A470 du bloc B4) : sur un `ResvRun`, la feuille reste utilisable, son initialisation inchangée, aucun `Modify` effectif ; B5 dérive la couverture `ResvRun` (A607) au lieu de la supposer ;
- `CF.actions_order_run`, `CF.exit_path_run`, `CF.completion_path_run` (bloc B2) : appliqués tels quels dans A661–A663 ;
- `Ern.Corpus.lstep_sound`, `Ern.Corpus.runsTo`, `Ern.Corpus.RunsTo.reach` : pont exécuteur-noyau dans `EdgeInstance` et `EdgeWitnesses`.

### 11.2 Correspondances construites

- `kop`, `kops` : l'opération noyau d'un pas de plan du bloc B4 ; `lstep_kop` (A619) : un pas `ok` de l'exécuteur sur un pas rendu est le pas noyau ; `arun_of` (A620) : un run de l'exécuteur est un `ARun`.
- `AStep.erase` : le plan du bloc B4 sous un plan annoté ; les plans du bloc B4 (`elabFail`) sont annotés par `ann edgeRoles` sans être modifiés.
- `Reason.cls` : les deux motifs sur les deux classes de sortie du bloc B2.
- `selectActs_occ` : `selectActs` du bloc B2 lu sur les occurrences numérotées.

### 11.3 Ce qui ne se raccorde pas

- La valeur du discriminant au modèle de contenus du bloc B1 (décision 2).
- `TermContract`/`EndOK` du bloc B2 et `EndAdmissible` (D2).
- `installs_phase` à la sortie de `callStep` du bloc B4 (E2).
- Les composantes de `ScopeClosed` autres que celles de F1.

## 12. Énoncés retirés, révisés ou affaiblis

Aucun énoncé retiré par le brief n'est réintroduit. Révisions faites pendant la campagne, toutes dans des fichiers créés par elle :

1. **`t2` (révisé, `f9260f9` → `5f136c6`).** Texte d'origine : `| .block body yld => t2L inAct body && t2O inAct yld`, `| .is_ e body => t2 inAct e && t2L inAct body`, `| .call body _ => t2L false body`. Raison : `t2L` lisait les éléments d'un corps comme des positions de valeur et admettait une expression récupérable nue dans un bloc. Révision : `t2S` pour les positions d'instruction (`!(outer t).isRecov && t2 inAct t && t2S inAct ts`). La définition devient plus stricte, conformément à B5.1.4.
2. **Jumeaux de T2.** Avant le premier commit de `FormationWitnesses`, `try_escaping_an_action_is_ill_formed` attendait faux pour `.defer (.block [.bind (.call [.bind (.try_ rv)] (.recov .plain))] none)` ; la valeur de la définition est vrai (une liaison du résultat d'une fonction qui garde sa frontière). L'attente a été corrigée et le jumeau faux `.defer (.block [.expr (.call …)] none)` ajouté. Puis `065271f` ajoute à `t2_twins` les conjonctions `t2 false (.bind (.block [rv] none)) = false`, `t2 false (.defer (.block [rv] none)) = false` et `t2 false (.bind (.block [pv] none)) = true`, qui exercent la révision 1.
3. **Témoins de retour d'erreur (révisé, `49c0637` → `949ecd4`).** Texte d'origine : `.xfer (.named 9) Reason.error.cls` écrit en dur dans `pInner` et `pProp`. Raison : la classe doit venir du motif que `retReason` sélectionne. Révision : `errRet := .xfer (.named 9) (retReason (some (.var (.err (.data 1))))).cls`.
4. **Lien entre curseur et motif (ajouté, `0f0c4ba`).** `ordinary_closing_step` et `error_closing_step` relient le motif au pas de fermeture ; la docstring de `closure_under_reason` dit que l'absence de rejeu est l'équation de préfixe, et que distinction et sélection valent par construction de `selOcc`.
5. **`CEv.admit` renommé `CEv.admitOk` (`a2e88db`).** Raison : le `grep` d'`AGENTS.md`.
6. **Docstrings reformulées (`a4a3fdb`).** `unit_ends` (empreinte vide comme lecture représentée), `explicit_failures_keep_the_input_state` (`fail` ne porte pas d'état, S1 §58), `dependency_on_a_dying_local_is_refused` (« dans ces séquences »). Aucun énoncé changé.
7. **`entry_returns_while_static_storage_stays_pinned_verdicts` (ajouté, `74e582f`).** Le brief demande le préfixe accepté et le verdict du pas suivant là où le fichier joint lit un booléen.
8. **`reservation_refuses_modification_admits_observation` (renforcé, `85b40c6` → `2646d22`).** Texte d'origine : `obs (pre ++ [.derive 0 [0] .observe, .write 0 [0]]) = .stopped 4 .reject ∧ obs (pre ++ [.derive 0 [0] .observe, .read 0 [0]]) = .accepted 5`. Ajout des deux conjonctions en O1 (`Modify` : arrêt à 4 ; `Observe` : accepté (5)), point discriminant de l'attente de conception.
9. **`Tm` sans `deriving Repr` (`3f72590`).** La dérivation engendrait une constante `opaque` partielle, inutilisée.
10. **Docstring de `Withdrawal` (`957315b`).** Elle nommait un module inexistant ; elle nomme maintenant `edgeOrder`.

11. **`error_exit_path_run` (révisé avant son premier commit, `6936a9d`).** Texte initial de la conclusion : `∃ trc th, cfg'.thr c = some th ∧ TRun S c th₀ trc th ∧ ∃ pre rem, exitItems t th₀.kont = pre ++ rem ∧ (labeledRemovals (exitItems t th₀.kont) th₀ trc).map (·.2) = pre ∧ (∀ x ∈ pre, x ∉ itemsOf th.kont) ∧ (rem = [] → Landed t th₀.kont th) ∧ (∀ x ∈ rem, x ∈ itemsOf th.kont)`. Raison : `exit_path_run` du bloc B2 ne donne pas l'implication `rem = [] → Landed` ; sa dernière conjonction est une disjonction (résolution en cours avec un reste `Rest`, ou atterrissage), et un run peut s'arrêter après le dernier retrait sans avoir atterri. Révision : la conclusion reprend cette disjonction telle quelle, `((∃ J Rest, th.kont = J ++ Rest ++ kept t th₀.kont ∧ itemsOf Rest = rem) ∨ (rem = [] ∧ Landed t th₀.kont th))`. La révision abandonne une conclusion que le théorème du bloc B2 ne donne pas ; elle n'affaiblit aucun énoncé prouvé.
12. **Docstrings de la discipline et du point dû (`a45e399`, `9e7e7c5`).** `desigDisc` dit ce qu'il prend tel quel (les rôles) et ce qu'il ne contrôle pas ; `due_point_of_the_two_edges` dit qu'il est un calcul, pas une application de `plan_release_at_end`. Aucun énoncé changé.

Hors la révision 11, aucun énoncé n'a été remplacé par un énoncé plus faible pour obtenir une preuve.

## 13. Constats sur les specs gelées

Aucun constat sur le texte gelé de `specs/`. Deux observations portent sur la formalisation gelée à `S`, sans proposition :
- Le noyau ne représente pas d'unité de taille nulle : `alloc` d'une forme vide est rejeté. Exemple : `[enter [] [lf, lf, lf], write 0 [0], alloc 0 1 []]` s'arrête à 2, et la même séquence avec la forme `[lf]` est acceptée (3) (évaluation hors module pendant la rédaction de ce rapport). B5.6.4 et B5-T11 demandent un porteur de taille nulle ; seule l'empreinte vide est représentable.
- Sous `KB`, `Satisfiable` est toujours vrai : O14 n'échoue jamais. L'échec explicite d'O14 de B5.7.2 n'est exerçable que sous un autre contrat de test (`kX`).

## 14. Constats

### 14.1 Bloquant une règle du document joint

Aucun. Aucune obligation réfutée ; aucune prémisse nécessaire hors de la conception. `AnchorsExist` est un invariant auxiliaire prouvé sur les états atteignables, pas une prémisse nouvelle de la conception.

### 14.2 Limites non bloquantes

1. B5.9.1, « un descendant dépendant d'un local mourant interdit déjà O7 » : dans les séquences de A702, la dépendance est refusée dès l'O5 ou l'O8. L'état visé n'est pas atteint ; aucun énoncé général n'exclut qu'il le soit autrement.
2. Le chemin de succès de `close` avec bloc intérieur n'est pas exécuté à part (8.2).
3. `edgeOrder` ne contrôle pas l'imbrication des protocoles (décision 7).
4. Les rôles des plans annotés sont pris tels quels par `desigDisc` (décision 3).
5. Les instances de la machine de fermeture sont calculées sur la machine jouet du bloc B2 (`ScopeToy`), pas sur une interface du noyau.
6. Les théorèmes généraux portent sur un seul contexte ; aucune garantie d'interférence.
7. `NormalTerminal` et `ExternallyQuiescent` ne sont pas représentés.
8. Un plan produit par une élaboration brute n'établit ni qu'un programme source l'atteint ni qu'un contrôle statique l'accepte (B5.5.5 [O]).
9. Non-vacuité : aucun témoin de B5 n'habite les prémisses de A662 (`error_exit_path_run`), de A663 (`ordinary_completion_run`) ni de A691 (`installs_phase`). Leurs prémisses sont celles des théorèmes du bloc B2 ou de l'élaboration du bloc B4 ; D1 et E2 restent `partial`.
10. A701 lit `isSome = false` sous `KN` : il ne localise pas le pas qui échoue et ne distingue pas `reject` de `fail`.
11. `dispositionOK` n'a pas de témoin accepté par le noyau et refusé par B5 (section 10).
12. Des docstrings nomment les blocs précédents « B2 », « B3 », « B4 » sans le mot « bloc » (`Closure`, `ClosureWitnesses`, `ExhaustWitnesses`, `FormationWitnesses`, `Boundary`, `ResvLink`). Ce ne sont pas des étiquettes d'obligation du brief ; aucune docstring ne cite le brief, une obligation A1–F2 ni un numéro du rapport.

### 14.3 Alternatives de conception rencontrées

- Représentation du devoir : pin dynamique mandataire contre instance de `TermContract` ; la seconde demande un modèle de types.
- Ordre de l'arête : contrôle séparé `edgeOrder` contre ordre garanti par construction de l'élaborateur ; le premier permet le témoin noyau-accepte/B5-refuse (A630).
- Lecture du discriminant : donnée du contrat de l'appelé contre valeur observée dans le modèle de contenus du bloc B1.

## 15. Ce que le travail n'établit pas

- Ni la soundness d'ERN, ni celle du bloc B3, ni la modularité du bloc B4, ni l'isolation de `D`, ni la complétude de `ResultDisc` : aucune n'est prémisse.
- Aucun théorème de composition F1 ; aucun `ScopeClosed`.
- Aucune propriété de terminaison, de sûreté mémoire ou de vivacité déduite de la machine de fermeture.
- Aucune garantie sous interférence, de publication, d'ordre d'événements, ni raffinement de C5.
- Aucune grammaire source, aucun type, aucune représentation de Spec 4 ou de Spec 8.
- Aucune limite de pile réelle, aucun budget.
- La couverture des obligations n'est pas celle des règles de la conception : chaque règle de B5 n'est exercée que par les énoncés et témoins nommés ci-dessus.

État des lignes de B5.10.2 après ce travail (aucun statut hérité ne change) :

| Interface | Après B5 |
|---|---|
| L1, L2–L3, L4, L5 · B4-O01–05, O07, O12–15 | persistance et retrait des réservations (A580–A593, A618), transferts successifs contrôlés (A634, A640, A650), issues interrompues réelles (A626) ; L4 et L5 inchangés |
| B2-R03/H20, H16, H17, R08/EX-22, R02 · B4-O08–11 | suffixe réel et actions sélectionnées (A659–A663), dépendances communes (A681, A685), devoirs par mandataire (A678, A686), livraison réelle (A626) ; R02, H17, `EndAdmissible` inchangés |
| L6, L7 · B4-O16–17 | aucun contact après la fin (A685), atteinte indirecte de `D` (A688) ; reste inchangé |
| B1-R04/R05, B2-R04/R05/R06, L8 · B4-O18 | issues, nettoyage, échecs de préparation (A626, A690, A695) ; interférence, O5 distant concurrent, C5 : bloc B7 |
| F3/B1-R09/R10/B2-R09, L9 · B4-O19–20 | fragment de l'exclusion de `PendingReject` (A618, A625) ; reste au bloc B8 et à la réalisation |
| B4-O06 | inchangé |
