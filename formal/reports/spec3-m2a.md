# Spec 3, jalon 2, phase A — modèle d'évaluation

Formalisation exploratoire. Rien ici n'est normatif : les specs gelées de `specs/` prévalent, et
les documents de conception sont des hypothèses mises à l'épreuve.

| Élément | Valeur |
|---|---|
| Branche | `formal/spec3-m2`, locale, jamais mergée ; aucun push, aucune PR, aucune étiquette |
| Base de confiance `S` | `main` à `436141f84bf418cf7c130e614abd7ac333d8e680` |
| `J1` (jalon 1 rebasé sur `S`) | `e09661226a81a9868bbc3e9b698ee7a55801aa33` |
| Tête de code | `c9060aee6e7ea20194020c0799448db3c20c2d78` |
| Documents de conception, non commités | `ERN_Spec_3_Control_Flow_B1.4_Working_Draft_v0.4.md` (SHA-256 `5f20d7b79bdcc4b78384cddc42dacae7e3b2ccf6e427bda3dbc2c5ea747a71de`) ; `ERN_Spec_3_Control_Flow_B1.1-B1.3_Consolidated_v2.md` (SHA-256 `85d3478d260f679528ff725cb9df3caac4d25cba0f17db955256880ca66151f2`) |

Les numéros E1 à E8 et A1 à A32 sont ceux de la demande. Les identifiants `B1.x`, `P..`, `IF-..`
et `J2-T..` sont ceux des documents de conception. Les noms Lean sont donnés sans le préfixe
`Ern.ControlFlow`.

## Résumé

Aucun cas d'arrêt. Les trente-deux énoncés ont un statut :

| Statut | Énoncés |
|---|---|
| Prouvé tel qu'écrit | A2, A3, A5, A6, A7, A8, A10, A11, A13, A14, A15, A16, A18, A19, A20, A21, A22, A23, A24, A26, A27, A28, A29, A31, A32 |
| Témoin ou contre-exemple attendu, obtenu | A4 (les deux contre-exemples se transposent), A12, A17 |
| Prouvé pour le fragment, dépendance montrée hors du fragment | A9 |
| Précisé | A1, A25, A30 |
| Réfuté en entier | aucun |
| Réfuté pour une de ses lectures, avec contre-exemple | A1, première moitié, lue sur l'instance de référence du jalon 1 : `rmw_no_common_request` |

Les trois précisions :

- **A1.** La projection sur `LRun` est prouvée. La projection sur une exécution du jalon 1 ne tient
  pas configuration par configuration sur l'instance de référence du jalon 1 : `rmw_no_common_request`
  le réfute pour un RMW. Ce qui est prouvé est un pas pour un pas, sur la même interface
  (`EStep.toKStep`, `KStep.toEStep`, `estep_iff_kstep`), et la projection de chaque pas et de
  chaque classe sur l'instance de référence (`estep_ref_step`, `evalStep_classes_ref`).
- **A25.** Prouvé sans l'hypothèse sur l'état initial : la validité de la valeur observée par un
  RMW vient du domaine typé, pas de l'état. Ce que cette hypothèse devait payer est donc reporté
  sur la couverture du domaine, qui relève de la phase B.
- **A30.** La prémisse « la feuille est dans le domaine de `V` » n'est pas une prémisse du
  théorème : la lecture rend le contenu de `V`, absent s'il n'y en a pas. Rien, dans cette phase,
  ne lie `Init` au domaine de `V`.

Quatre points que la porte devrait lire avant de décider (détail aux sections indiquées) :

1. Une lecture ordinaire `ok` peut rendre une composante absente (§4, E4 ; §12).
2. Un contrat de lecture qui lit le contenu fait dépendre la classe de `V` (A9 ; §11).
3. `TypeContracts` n'a de place que pour O9.3 et O10.3 ; `frame` ne peut lier aucun résultat ;
   `pin` crée une identité que la liste de B1.4.1.3 ne mentionne pas (§4, §10).
4. Sur une requête mal formée, deux statuts du jalon 1 tiennent ensemble par vacuité
   (`illFormed_vacuous`, A15).

## 1. Tâche 0 — rebasage du jalon 1 sur `S`

Aucun écart, aucun cas d'arrêt.

### Préconditions

| Contrôle | Attendu | Obtenu |
|---|---|---|
| `git ls-remote origin main` | `436141f84bf418cf7c130e614abd7ac333d8e680` | `436141f84bf418cf7c130e614abd7ac333d8e680	refs/heads/main` |
| `git rev-parse formal/spec3-m1` | `a97570f5007ad62b7e045192db15c504bff1165d` | `a97570f5007ad62b7e045192db15c504bff1165d` |
| `git rev-parse formal/spec3-m1^` | `1da52411d8128c970d4bccd6030ec91fbb0383f2` | `1da52411d8128c970d4bccd6030ec91fbb0383f2` |
| `git diff --name-status 9cc731c0ce9666904e888d265b0bab341c6c0f7f a97570f` | `M formal/Ern.lean` ; 19 lignes `A` sous `formal/Ern/ControlFlow/` ; `A formal/reports/spec3-m1.md` | conforme : 1 ligne `M`, 20 lignes `A`, dont 19 sous `formal/Ern/ControlFlow/` |
| `git diff 9cc731c… a97570f -- formal/Ern.lean` | uniquement des lignes `import` ajoutées | 19 lignes `+import`, aucune autre ligne modifiée |

### Rebasage

```text
git fetch origin main
git switch -c formal/spec3-m2 a97570f5007ad62b7e045192db15c504bff1165d
git rebase --onto 436141f84bf418cf7c130e614abd7ac333d8e680 9cc731c0ce9666904e888d265b0bab341c6c0f7f
```

Sans conflit. `formal/spec3-m1` est restée à `a97570f5007ad62b7e045192db15c504bff1165d`.
`J1 = e09661226a81a9868bbc3e9b698ee7a55801aa33`, de base `S`
(`git merge-base S J1` = `436141f84bf418cf7c130e614abd7ac333d8e680`).

Les dix-sept commits rebasés, du plus ancien au plus récent :

```text
8c310c09e2e21a48c0f1d106fb3501a1aef2efc9 feat(control-flow): add the operation interface and its reference instance
650b4e0da39ce6b8a400a47e4e32dd0230778f9e feat(control-flow): add the control machine and its general statements
95ba019842b3b0439a5c893f8bae80454a59d957 feat(control-flow): relate pre-executions to the reference machine
35e5ab3f1bc8971c9e16a6756e651f3fbc923237 test(control-flow): add a scheduled executor and the witnesses W1 to W8
c8600ed49479479826fc67bee0adf81494e64270 test(control-flow): add the witness W9 of a scoped parallel loop with a trap
0c2919d767ef7f34018b092368e9ad161c435a28 feat(control-flow): test local soundness with arbitrary atomic observations
89e03d4f89e79f64c1c96428742d9e6be60e7820 test(control-flow): add the witness W11 of one pre-execution with two graphs
5b83f08ff0d8e152462b9c60dfa08463e834c3ec fix(control-flow): keep the W11 membership check free of classical axioms
07d51c0496f1876fc947bcd62fc6c19f2f2953bc feat(control-flow): state two further facts on the reference instance
3f614d6fb5d5702df1d3f70add028a33353c8f9f test(control-flow): add bounded evidence for program (c) of W10
742d827048c93a4bd596fb6b34e186708dcde122 style(control-flow): wrap lines over 100 characters
e799eb8713593f379a017aef8a68f98224338d9f feat(control-flow): state step functionality of the reference instance
cca97bab57136e702cdf4f52a6284c16a3090a6e docs(control-flow): add the report of the control infrastructure milestone
e542f3d8b869fedc99c805874f27784221f38c0a test(control-flow): add counterexamples, scope witnesses and docstrings
6beea8ed2f15595f2704eb5e15381ebd658f15da feat(control-flow): prove local soundness of program (c) under prior writes
94bdebf521308f6c47282bd27c31362e944540f1 docs(control-flow): update the milestone report after the review fixes
e09661226a81a9868bbc3e9b698ee7a55801aa33 docs(control-flow): add the statements annex to the milestone report
```

### Contrôles sur `J1`

| Contrôle | Attendu | Obtenu |
|---|---|---|
| `git diff a97570f J1 -- formal/Ern/ControlFlow formal/reports` | vide | vide (0 octet) |
| `git diff --name-status S J1` | `M formal/Ern.lean` ; les mêmes 19 lignes `A` ; `A formal/reports/spec3-m1.md` | conforme : 1 ligne `M`, 20 lignes `A`, dont 19 sous `formal/Ern/ControlFlow/` |
| `git diff S J1 -- formal/Ern.lean` | les lignes `import` qu'ajoute `git diff 9cc731c… a97570f -- formal/Ern.lean`, et elles seules | les 19 mêmes lignes `+import` (`diff` des deux listes : vide), aucune autre ligne |
| `lake build` | succès, aucun avertissement de plus qu'à `S` | à `S` : 118 tâches, 0 avertissement ; à `J1` : 137 tâches, 0 avertissement |
| Comparaison exacte `S` contre `J1` | code de sortie 0 ; M, Mt, A, R vides ; trois compteurs externes à 0 ; N = 1 789 ; 275 avec `Classical.choice` ; huit origines | conforme, sortie ci-dessous |

Aucune preuve du jalon 1 ne lisait l'ancien conjoint 6 de `EventConsistent` : tout compile sur `S`
sans modification, `witness_w11` compris.

Lignes de synthèse de la comparaison exacte `S` contre `J1`, telles quelles :

```text
constants: base 80989, head 82778; declarations Ern.*: base 15017, head 16806
N: 1789 (not auxiliary: 1094)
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
N, M, A depending on Classical.choice: 275
origins (U declarations carrying Classical.choice, used directly by N, M, A): 8 (not auxiliary: 8)
```

Les huit origines sont celles de l'annexe du jalon 1 ; elles sont listées en section 3, la
comparaison de la tête de code rendant les mêmes.

## 2. État Git et build

| Élément | Valeur |
|---|---|
| Tête de code | `c9060aee6e7ea20194020c0799448db3c20c2d78` |
| Arbre de la tête de code | `2d37f2fe38504d4e4a7f1f06797f575029585f91` |
| Correctif, hors dépôt | `/Users/guygouri/Downloads/spec3-m2a.patch`, 706 303 octets, SHA-256 `7a2a96141b0ab6ff58329b0065b8ab41b90b3fe6b54d95fe05e695ad83f01afb` |
| Sortie de la comparaison exacte, hors dépôt | `/Users/guygouri/Downloads/spec3-m2a.exactdiff.tsv`, 243 018 octets, SHA-256 `a335cb47e49d450aa071fc9d424096ca6d24b4e2ab387a112357bb1f837885a4` |
| `git status --short` à la tête de code | vide |
| `lake build` à la tête de code, arbre propre | `Build completed successfully (147 jobs).`, 0 avertissement. À `S` : 118 tâches, 0 avertissement ; à `J1` : 137 tâches, 0 avertissement |
| `grep` d'`AGENTS.md` | aucune sortie |
| `grep -rn 'noncomputable' formal/Ern/ControlFlow/` | aucune sortie |
| Lignes de plus de 100 caractères dans les modules nouveaux | aucune |

Le correctif est `git diff --binary 436141f84bf418cf7c130e614abd7ac333d8e680 c9060aee6e7ea20194020c0799448db3c20c2d78`.
Vérification sans extraction, sur un index temporaire :

```text
GIT_INDEX_FILE=<tmp> git read-tree 436141f84bf418cf7c130e614abd7ac333d8e680
GIT_INDEX_FILE=<tmp> git apply --cached spec3-m2a.patch
GIT_INDEX_FILE=<tmp> git write-tree   →  2d37f2fe38504d4e4a7f1f06797f575029585f91
git rev-parse c9060ae^{tree}          →  2d37f2fe38504d4e4a7f1f06797f575029585f91
```

`git diff --name-status 436141f84bf418cf7c130e614abd7ac333d8e680 c9060ae` :

```text
M	formal/Ern.lean
A	formal/Ern/ControlFlow/Behavior.lean
A	formal/Ern/ControlFlow/Counterexamples.lean
A	formal/Ern/ControlFlow/EvalAtomic.lean
A	formal/Ern/ControlFlow/EvalClasses.lean
A	formal/Ern/ControlFlow/EvalExec.lean
A	formal/Ern/ControlFlow/EvalExecutor.lean
A	formal/Ern/ControlFlow/EvalInterface.lean
A	formal/Ern/ControlFlow/EvalMachine.lean
A	formal/Ern/ControlFlow/EvalRequest.lean
A	formal/Ern/ControlFlow/EvalResults.lean
A	formal/Ern/ControlFlow/EvalSafe.lean
A	formal/Ern/ControlFlow/EvalWitnesses.lean
A	formal/Ern/ControlFlow/Exec.lean
A	formal/Ern/ControlFlow/Interface.lean
A	formal/Ern/ControlFlow/LocalSoundness.lean
A	formal/Ern/ControlFlow/Machine.lean
A	formal/Ern/ControlFlow/Policy.lean
A	formal/Ern/ControlFlow/RefExec.lean
A	formal/Ern/ControlFlow/RefExecutor.lean
A	formal/Ern/ControlFlow/Reference.lean
A	formal/Ern/ControlFlow/ReferenceFrames.lean
A	formal/Ern/ControlFlow/Scope.lean
A	formal/Ern/ControlFlow/Status.lean
A	formal/Ern/ControlFlow/Steps.lean
A	formal/Ern/ControlFlow/Syntax.lean
A	formal/Ern/ControlFlow/WitnessBase.lean
A	formal/Ern/ControlFlow/WitnessGraphs.lean
A	formal/Ern/ControlFlow/WitnessOutcomes.lean
A	formal/Ern/ControlFlow/WitnessParallel.lean
A	formal/reports/spec3-m1.md
```

Seules des lignes `import` sont ajoutées à `formal/Ern.lean` : les 19 du jalon 1 et les dix de
cette phase. `git diff --name-status e096612 c9060ae` ne montre que `M formal/Ern.lean` et les dix
lignes `A` des modules `Eval*` : aucun fichier présent à `J1` n'est modifié hors ces imports.

Les douze commits de la phase, du plus ancien au plus récent. Aucun ne porte de ligne
`Co-Authored-By` ; chacun porte la ligne `Entire-Checkpoint` qu'ajoutent les hooks du dépôt.

```text
fd90ab6c0bb0d93cc3ef2613262df1133c0abcc8 feat(control-flow): add enriched requests, observation domains and type contracts
bed8d706bf85e872a2f46d2570c82c80389170cb feat(control-flow): add the enriched reference instance of the interface
e89219e3062ad83a837b24986ad61a0b8bf75a95 feat(control-flow): add the step relation with results
d90feafbaa6ee36aee9fdf46d63600434e9a3058 feat(control-flow): add enriched executions and their projection
a26e6df81b491eb172a20d8b6a36ed425cfb388f feat(control-flow): add the classes of enriched requests
beb2a2aa4dbdd801354ee7cb9fbe05c933505a56 feat(control-flow): add the safe abstract interface
a9508625e46d5e5e445cfcbd13d8ba3c97146add feat(control-flow): add written values, RMW and compare-and-exchange statements
a46a1c9f15d3210e9c9d4647360af6ca644b2cb4 feat(control-flow): add the results of the enriched instance
30794b99d73ce3fb5fdf3bf9852a75e06f036c5e feat(control-flow): add a scheduled executor for the step relation with results
c39141713fe8f0ad0289aa355f8af7a24711ea48 test(control-flow): add the witnesses of the evaluation model
bdf0b5c529aaec16c1c6102ec99f50e7b040e48c test(control-flow): add the store hypotheses and local soundness witnesses
c9060aee6e7ea20194020c0799448db3c20c2d78 test(control-flow): prove two domain exclusions without omega
```

Deux théorèmes de témoins portent `set_option maxHeartbeats 1000000 in` (`witness_wait_class`,
`witness_local_typed`). L'option relève la limite de travail de l'élaborateur pour une
déclaration ; elle ne change ni l'énoncé ni ce que le noyau vérifie. Ce qui a été observé : ces
témoins sont quantifiés sur l'effet `D` des requêtes différées, donc `decide` est refusé (variable
libre) et leurs conjoints calculés sont prouvés par `cases pol <;> rfl` ; sans l'option, dans un
fichier temporaire hors dépôt, les deux théorèmes échouent sur la limite par défaut
(« maximum number of heartbeats (200000) has been reached »). La base emploie la même option
(`Ern/Corpus/ConcurrencyExec.lean`, lignes 409 et 507, à 400 000). `formal/DESIGN.md` n'en dit
rien : je le signale au lieu de le décider.

## 3. Audit

### Comparaison exacte `S` contre la tête de code

Base construite à part, dans un arbre de travail détaché hors du dépôt, retiré après la
comparaison. Depuis `formal/` à la tête de code, arbre propre, build relancé juste avant :

```text
lake env lean --run exactdiff.lean <base>/formal . --lists > spec3-m2a.exactdiff.tsv
```

Code de sortie : 0. Lignes de synthèse, telles quelles :

```text
constants: base 80989, head 83575; declarations Ern.*: base 15017, head 17603
N: 2586 (not auxiliary: 1542)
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
N, M, A depending on Classical.choice: 379
origins (U declarations carrying Classical.choice, used directly by N, M, A): 8 (not auxiliary: 8)
```

Lecture : 2 586 déclarations nouvelles (1 789 au jalon 1, 797 dans cette phase) ; aucune
déclaration de `S` modifiée, retypée, d'axiomes changés ou retirée ; les 15 017 déclarations de
`S` sont identiques ; aucune constante externe ne diffère ; aucune déclaration nouvelle n'a
d'axiome hors de `{propext, Quot.sound, Classical.choice}` ni n'emploie directement une constante
externe porteuse ; les deux calculs d'axiomes coïncident.

Un premier passage, sur la tête `bdf0b5c`, a rendu le code de sortie 1 : deux preuves auxiliaires
de `witness_local_typed`, produites par `omega`, employaient directement une constante externe
porteuse de `Classical.choice`. Elles ont été remplacées par une réécriture et une décision
(commit `c9060ae`). La sortie livrée est celle du second passage.

### Origines de `Classical.choice`

Les huit origines, toutes hors auxiliaires, toutes dans la base :

```text
origin	Ern.ConcurrencyModel.acquire_classes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.newMutex_outcomes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.requests_have_outcome	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.resetLock_outcomes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.unlock_outcomes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.Events.instDecidableRelFinMoToGraph	Ern.ConcurrencyModel.EventDecide
origin	Ern.ConcurrencyModel.Events.instDecidableRelFinRfToGraph	Ern.ConcurrencyModel.EventDecide
origin	Ern.ConcurrencyModel.Events.Graph.instDecidableEventConsistent	Ern.ConcurrencyModel.EventDecide
```

Ce sont celles du jalon 1. `Classical.choice` n'entre dans cette phase que par elles : les classes
de l'instance enrichie s'appuient sur `refClasses`, donc sur `requests_have_outcome` et les
lemmes de classes de `Outcomes`. Toute preuve générique (pour toute interface) de cette phase a
ses axiomes dans `{propext, Quot.sound}`.

### `#print axioms` des théorèmes nouveaux

Les 142 théorèmes écrits dans cette phase et les deux projections de la structure `ECtxInv`.
Sortie de `#print axioms`, un théorème par commande, depuis un fichier temporaire hors dépôt qui
importe `Ern`. Elle coïncide, pour les 144, avec la colonne d'axiomes de la comparaison exacte.

| Axiomes | Nombre |
|---|---|
| aucun | 6 |
| `propext` | 42 |
| `propext`, `Quot.sound` | 47 |
| `propext`, `Classical.choice`, `Quot.sound` | 49 |

| Module | Théorème | Axiomes |
|---|---|---|
| `EvalRequest` | `permits_of_not_rw` | `propext` |
| `EvalRequest` | `refKind_toRef` | `propext` |
| `EvalRequest` | `regionObs_nonempty` | `propext` |
| `EvalRequest` | `wf_iff_obs` | `propext` |
| `EvalRequest` | `wf_of_inhabited` | `propext` |
| `EvalInterface` | `contract_reject` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalInterface` | `evalClasses` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalInterface` | `evalInterface_regular` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalInterface` | `evalInterface_stepFunctional` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalInterface` | `evalStep_ref` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalInterface` | `exactlyOne_guard` | aucun |
| `EvalInterface` | `exit_finish_noFail` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalInterface` | `refNotEnabled_toRef` | `propext`, `Quot.sound` |
| `EvalInterface` | `updateV_of_not_written` | `propext`, `Quot.sound` |
| `EvalMachine` | `ERun.snoc` | `propext` |
| `EvalMachine` | `EStep.op_ok` | `propext` |
| `EvalMachine` | `EStep.op_state` | `propext` |
| `EvalMachine` | `EStep.thr` | `propext` |
| `EvalMachine` | `EStep.toKStep` | `propext` |
| `EvalMachine` | `KStep.toEStep` | `propext` |
| `EvalMachine` | `eglobalStop_no_step` | `propext` |
| `EvalMachine` | `elegalWait_no_step` | `propext` |
| `EvalMachine` | `elocalStop_step_iff` | `propext` |
| `EvalMachine` | `ependingReject_no_step` | `propext` |
| `EvalMachine` | `erun_scoped` | `propext` |
| `EvalMachine` | `estep_ctl` | `propext` |
| `EvalMachine` | `estep_ctl_state` | `propext` |
| `EvalMachine` | `estep_det` | `propext` |
| `EvalMachine` | `estep_det_succ` | `propext` |
| `EvalMachine` | `estep_iff_kstep` | `propext` |
| `EvalMachine` | `estep_other` | `propext` |
| `EvalMachine` | `estep_same_req` | `propext` |
| `EvalMachine` | `estep_scoped` | `propext` |
| `EvalMachine` | `etrapped_no_step` | `propext` |
| `EvalMachine` | `noEStepOf_iff` | `propext` |
| `EvalMachine` | `noEStep_iff` | `propext` |
| `EvalMachine` | `resStep_control` | `propext` |
| `EvalMachine` | `resStep_m1` | `propext` |
| `EvalMachine` | `resStep_openFrames` | `propext` |
| `EvalMachine` | `resStep_scoped` | `propext` |
| `EvalExec` | `ECtxInv.ctxs` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `ECtxInv.frames` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `create_fresh` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `ectxInv_afterRes` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `ectxInv_init` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `epreExec_ectxInv` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `eproj_lrun` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `erun_ectxInv` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `erun_other_ref` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `estep_ectxInv` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `estep_other_ref` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `estep_ref_step` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `etrapped_stays` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `evalStep_classes_ref` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExec` | `rmw_no_common_request` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalClasses` | `cas_state` | `propext`, `Quot.sound` |
| `EvalClasses` | `class_store_free` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalClasses` | `ctlClass_store_free` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalClasses` | `eclass_obs` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalClasses` | `erun_globalStop` | `propext` |
| `EvalClasses` | `erun_same_request` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalClasses` | `evalStep_exists_iff` | `propext`, `Quot.sound` |
| `EvalClasses` | `exactlyOne_first` | aucun |
| `EvalClasses` | `fragContracts_storeFree` | aucun |
| `EvalClasses` | `fronts_congr` | aucun |
| `EvalClasses` | `fronts_unique` | aucun |
| `EvalClasses` | `illFormed_vacuous` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalClasses` | `lstep_obs` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalClasses` | `lstep_obs_state` | `propext`, `Quot.sound` |
| `EvalClasses` | `ok_all_obs` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalClasses` | `ok_obs_state` | `propext`, `Quot.sound` |
| `EvalClasses` | `ok_wf` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalClasses` | `permits_storeFree` | `propext` |
| `EvalClasses` | `refFail_toRef` | `propext`, `Quot.sound` |
| `EvalClasses` | `ref_step_obs` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalClasses` | `rmw_pre_obs` | `propext`, `Quot.sound` |
| `EvalClasses` | `rmw_state` | `propext`, `Quot.sound` |
| `EvalClasses` | `set_view` | `propext`, `Quot.sound` |
| `EvalClasses` | `shared_state` | `propext`, `Quot.sound` |
| `EvalSafe` | `ctlRestriction_succ` | `propext`, `Quot.sound` |
| `EvalSafe` | `read_ok_pre` | `propext`, `Quot.sound` |
| `EvalSafe` | `safeConcurrentTrace_local` | `propext`, `Quot.sound` |
| `EvalSafe` | `safeRestr_obs` | `propext`, `Quot.sound` |
| `EvalSafe` | `safeStep_kernel` | `propext`, `Quot.sound` |
| `EvalSafe` | `safeStep_obs` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalSafe` | `write_ok_pre` | `propext`, `Quot.sound` |
| `EvalAtomic` | `cas_failure` | `propext`, `Quot.sound` |
| `EvalAtomic` | `cas_failure_step` | `propext`, `Quot.sound` |
| `EvalAtomic` | `cas_success` | `propext`, `Quot.sound` |
| `EvalAtomic` | `cas_success_step` | `propext`, `Quot.sound` |
| `EvalAtomic` | `regionObs_product` | `propext` |
| `EvalAtomic` | `rmw_written` | `propext`, `Quot.sound` |
| `EvalAtomic` | `rmw_written_valid` | `propext`, `Quot.sound` |
| `EvalAtomic` | `shared_orders` | `propext`, `Quot.sound` |
| `EvalAtomic` | `step_not_fail` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalAtomic` | `written_valid` | `propext`, `Quot.sound` |
| `EvalResults` | `acquire_result` | `propext`, `Quot.sound` |
| `EvalResults` | `alloc_result` | `propext`, `Quot.sound` |
| `EvalResults` | `deriveSync_result` | `propext`, `Quot.sound` |
| `EvalResults` | `derive_result` | `propext`, `Quot.sound` |
| `EvalResults` | `enter_result` | `propext`, `Quot.sound` |
| `EvalResults` | `erun_store_untouched` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalResults` | `estep_det_ref` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalResults` | `estep_state_result` | `propext` |
| `EvalResults` | `estep_store_untouched` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalResults` | `fresh_append` | `propext`, `Quot.sound` |
| `EvalResults` | `issue_result` | `propext`, `Quot.sound` |
| `EvalResults` | `newArena_result` | `propext`, `Quot.sound` |
| `EvalResults` | `newMutex_result` | `propext`, `Quot.sound` |
| `EvalResults` | `readVals_get` | `propext` |
| `EvalResults` | `read_result` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalResults` | `shared_result` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalResults` | `spawnVal_result` | `propext`, `Quot.sound` |
| `EvalResults` | `spawn_result` | `propext`, `Quot.sound` |
| `EvalResults` | `split_result` | `propext`, `Quot.sound` |
| `EvalResults` | `storeEff_get` | `propext` |
| `EvalResults` | `write_store` | `propext`, `Quot.sound` |
| `EvalResults` | `write_then_read` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalExecutor` | `IExec.enext_sound` | `propext`, `Quot.sound` |
| `EvalExecutor` | `IExec.erun_of_ok` | `propext`, `Quot.sound` |
| `EvalExecutor` | `IExec.erun_sound` | `propext`, `Quot.sound` |
| `EvalExecutor` | `evalStep?_sound` | `propext`, `Quot.sound` |
| `EvalExecutor` | `kstep_withRes` | `propext` |
| `EvalExecutor` | `natContract_inhabited` | aucun |
| `EvalExecutor` | `natVal_of_valid` | `propext` |
| `EvalExecutor` | `step_of_evalStep?` | `propext`, `Quot.sound` |
| `EvalWitnesses` | `exitFails_counterexample_res` | `propext` |
| `EvalWitnesses` | `staleIdentity_counterexample_res` | `propext` |
| `EvalWitnesses` | `wPreExec` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalWitnesses` | `witness_avail_store_free` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalWitnesses` | `witness_cas_contracts` | `propext` |
| `EvalWitnesses` | `witness_cas_failure` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalWitnesses` | `witness_class_reads_store` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalWitnesses` | `witness_controller_access` | `propext`, `Quot.sound` |
| `EvalWitnesses` | `witness_illFormed` | `propext`, `Quot.sound` |
| `EvalWitnesses` | `witness_local_typed` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalWitnesses` | `witness_mixed_region` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalWitnesses` | `witness_observe_atomic` | `propext`, `Quot.sound` |
| `EvalWitnesses` | `witness_region_product` | `propext`, `Quot.sound` |
| `EvalWitnesses` | `witness_rmw_result` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalWitnesses` | `witness_untouched` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalWitnesses` | `witness_wait_class` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalWitnesses` | `witness_write_contract` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalWitnesses` | `witness_write_then_read` | `propext`, `Classical.choice`, `Quot.sound` |

Les déclarations engendrées (équations, `injEq`, `sizeOf_spec`, preuves auxiliaires) ne sont pas
dans ce tableau ; la comparaison exacte les couvre toutes.

## 4. Fragment et définitions E1 à E8

### Le fragment tel que formalisé

- **Requêtes.** Les seize sortes de `RefReq` sont couvertes pour le contrôle, la classification et
  la projection. `EReq` a dix-sept constructeurs : le `writeShared` concurrent y est scindé en
  `store` et `rmw`, que la référence distingue par un champ.
- **Requêtes porteuses de valeur.** `read` et `write` ordinaires sur une région, `writeShared`
  hérité, `readShared`, `store`, `rmw`, `cas`. Leur résultat et leur effet sur `V` sont définis.
- **Requêtes à identité.** Les onze de la liste de B1.4.1.3 : `derive`, `split`, `alloc`,
  `enterFrame`, `spawn`, `spawnVal`, `acquire`, `deriveSync`, `newMutex`, `newArena`, `issue`.
- **Types.** `K.tyOf` donne un type à chaque feuille, par identité ; seul celui des unités
  `Atomic` est employé. Un contenu de `V` est un `Nat` sans type déclaré.
- **Discipline.** `AtomicLeaf ks l` de la référence, fixée par identité de feuille.
- **Requêtes différées** (`EReq.Deferred`). Leur effet sur `V` est le paramètre `D`, que rien
  n'interprète. La liste est plus large que celle de la demande : voir E4.

### Décisions de représentation

Aucune ne change un programme accepté ni un comportement de la référence, qui n'est pas modifiée.
Elles sont listées pour être contrôlées.

1. **Un contenu est un `Nat`.** Valeurs observées, contenus écrits, contenus de `V` et composantes
   de résultat sont des `Nat`. Un contenu structuré demanderait un autre type de magasin.
2. **Les opérandes d'écriture sont une fonction `Nat → Nat`** des feuilles vers les contenus
   (`KWritten`), lue seulement sur la région de la requête.
3. **`store` et `rmw` sont deux constructeurs.** Le `rmw` porte une seule feuille, comme C39
   l'exige d'un RMW accepté ; un RMW sur une autre région, que la référence rejette, n'a pas de
   requête enrichie.
4. **Le domaine d'une lecture ordinaire est une fonction dépendante**, indexée par les feuilles
   `Atomic` de la région nommée. Une région sans feuille `Atomic` a un domaine à un élément.
5. **Une feuille `Atomic` de taille physique nulle compte comme `Atomic`** : `AtomicLeaf` de la
   référence ne lit pas la taille. Son unité a donc une composante d'observation. Voir §11.
6. **Les contrats de type sont une garde des classes du noyau** : `ok`, `fail` et « non activable »
   l'exigent, `reject` tient aussi quand elle échoue (`exactlyOne_guard`).
7. **Une seule fonction de résultat**, `evalResult`, regroupe `ResultId` et `ResultVal`. Elle ne
   lit ni le successeur ni le contexte.
8. **Le résultat d'un RMW a deux composantes** : la valeur observée et la valeur écrite. La seconde
   est l'image de la première par la fonction de la requête ; elle n'ajoute aucune lecture.
9. **Le statut d'un CAS est lié comme `1` ou `0`** dans l'environnement, qui ne tient que des
   `Nat`.
10. **Une composante absente ne lie rien** (`Env.bindList`) : la variable garde sa valeur. Elle
    n'arrive que pour une feuille non `Atomic` sans contenu dans `V`.
11. **Le pas enrichi est une nouvelle relation**, `EStep`, générique en l'interface et en la
    fonction de résultat. `KStep` du jalon 1 n'est pas modifié ; les deux sont reliés par
    `EStep.toKStep`, `KStep.toEStep` et `estep_iff_kstep`.
12. **L'étiquette d'un pas d'opération garde le champ `w` du jalon 1** (`th.wval`). La valeur
    écrite n'y est plus lue : c'est `EReq.written`.

### E1 — Requêtes enrichies

Sources : B1.4.1.1, B1.4.7 ; C39, C40 ; Spec 1 §67, §68.

Une requête ne porte ni valeur observée ni issue de comparaison. Elle est formée par la syntaxe du
jalon 1 à partir de l'environnement du contexte (`Prog.op`), donc de `q_c` seul.

**`KWritten`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 55 à 61. Déclaration entière :

```lean
/-- What an inherited operation writes (B1.4.7; Spec 1 §67, §68): a content for each leaf, for the
ordinary write and the inherited `writeShared`; nothing for the other operations. The contents are
operands of the request, never read from the current content of a place (B1.4.1.5). -/
def KWritten : KernelOp → Type
  | .write _ _ => Nat → Nat
  | .writeShared _ _ => Nat → Nat
  | _ => Unit
```

Sortie de `#check @Ern.ControlFlow.KWritten` :

```text
KWritten : KernelOp → Type
```

**`EReq`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 63 à 91. Déclaration entière :

```lean
/-- An enriched request (B1.4.1.1, B1.4.7): a request of the reference machine with its operands.

* `kernel op w`: an inherited operation, with the contents it writes (`KWritten`).
* `store a region ord w`: the concurrent `writeShared` of kind `store` (C39) writing the contents
  `w`.
* `rmw a l ord f`: the concurrent `writeShared` of kind RMW on the single leaf `l` (C39), with the
  total modification function `f`. It carries no observed value.
* `cas a l succ fail expected replacement`: a compare-and-exchange (C39) with its two orders
  (C40). It carries no branch.

The other requests are those of the reference machine. -/
inductive EReq where
  | kernel (op : KernelOp) (w : KWritten op)
  | spawn (ps : List Nat) (ls : LocalShape)
  | terminate
  | join (d : Nat)
  | deriveSync (g : Nat)
  | newMutex (g : Nat)
  | acquire (i : Nat)
  | unlock (i : Nat)
  | resetLock (i : Nat)
  | spawnVal (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat))
  | newArena (storage internal : Nat)
  | issue (arena : Nat) (region : List Nat) (dst : Nat)
  | reset (arena : Nat)
  | readShared (access leaf : Nat) (order : MemOrder)
  | store (access : Nat) (region : List Nat) (order : Option MemOrder) (w : Nat → Nat)
  | rmw (access leaf : Nat) (order : MemOrder) (f : Nat → Nat)
  | cas (access leaf : Nat) (succ fail : MemOrder) (expected replacement : Nat)
```

Sortie de `#check @Ern.ControlFlow.EReq` :

```text
EReq : Type
```

**`eKind`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 174 à 181. Déclaration entière :

```lean
/-- The structural requests (Spec 1 §72, §73; C4, C5, C7), as on the reference machine. -/
def eKind : EReq → ReqKind
  | .kernel (.enter _ _) _ => .enter
  | .kernel .exit _ => .exit
  | .spawn .. => .create
  | .spawnVal .. => .create
  | .terminate => .finish
  | _ => .plain
```

Sortie de `#check @Ern.ControlFlow.eKind` :

```text
eKind : EReq → ReqKind
```


**Ce que la phase B doit pouvoir ajouter.** `EReq` est un type inductif fermé. Les requêtes
différées y ont déjà leur constructeur, sans opérande de contenu : un transfert déplace un contenu
que `V` tient, il ne l'apporte pas. Si la phase B a besoin d'un opérande nouveau, par exemple le
type demandé par une lecture, elle ne peut pas l'ajouter sans modifier `EReq` : elle poserait un
nouveau type de requêtes et le projetterait sur celui-ci, comme `EReq` se projette sur `RefReq`.
Tant que le type lu est déterminé par l'identité des feuilles, `K.tyOf` suffit.

### E2 — Contrat typé et domaine d'observation

Sources : B1.4.7 ; C35 à C37, C39.

**`TyContract`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 34 à 47. Déclaration entière :

```lean
/-- The typed contract of the fragment (B1.4.7; C35, C37, C39): the type of each `Atomic` unit, by
leaf identity; the values intrinsically valid for a type, a decidable set; the comparison of a
compare-and-exchange and whether its contract is strong. The comparison and the strength are
parameters: neither is a decision on the compare-and-exchange of the language. -/
structure TyContract where
  Ty : Type
  tyOf : Nat → Ty
  Valid : Ty → Nat → Prop
  Match : Ty → Nat → Nat → Prop
  Strong : Bool
  validDec : ∀ τ v, Decidable (Valid τ v)
  matchDec : ∀ τ v e, Decidable (Match τ v e)

attribute [instance] TyContract.validDec TyContract.matchDec
```

Sortie de `#check @Ern.ControlFlow.TyContract` :

```text
TyContract : Type 1
```

**`TyContract.Inhabited`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 49 à 51. Déclaration entière :

```lean
/-- Every type of the contract has a valid value (B1.4.7). A hypothesis of the statements that
need an observation for every request; `natContract_inhabited` inhabits it. -/
def TyContract.Inhabited (K : TyContract) : Prop := ∀ τ, ∃ v, K.Valid τ v
```

Sortie de `#check @Ern.ControlFlow.TyContract.Inhabited` :

```text
TyContract.Inhabited : TyContract → Prop
```

**`EObs`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 93 à 111. Déclaration entière :

```lean
/-- The observation domain of a request (B1.4.7), determined by the request and the contracts:

* an ordinary read of a region (Spec 1 §66): one valid value for each `Atomic` unit of the region
  the request names (C35, C36), indexed by the unit; the components are independent;
* `readShared` (C37) and RMW (C39): a valid value of the type of the unit;
* compare-and-exchange (C39): a valid value and a branch; the success branch requires the
  comparison to hold, and under a strong contract the comparison forces it;
* any other request: the trivial observation.

No component is filtered by an event graph. -/
def EObs (ks : KShared) (K : TyContract) : EReq → Type
  | .kernel (.read _ ls) _ =>
    (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }
  | .readShared _ l _ => { v : Nat // K.Valid (K.tyOf l) v }
  | .rmw _ l _ _ => { v : Nat // K.Valid (K.tyOf l) v }
  | .cas _ l _ _ e _ =>
    { p : Nat × Bool // K.Valid (K.tyOf l) p.1 ∧ (p.2 = true → K.Match (K.tyOf l) p.1 e) ∧
      (K.Strong = true → K.Match (K.tyOf l) p.1 e → p.2 = true) }
  | _ => Unit
```

Sortie de `#check @Ern.ControlFlow.EObs` :

```text
EObs : KShared → TyContract → EReq → Type
```

**`EReq.WF`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 113 à 120. Déclaration entière :

```lean
/-- The formation condition of a request (B1.4.7): every `Atomic` unit that the request reads has a
valid value. It is a condition on the request and the contracts, not a filter by a graph. -/
def EReq.WF (ks : KShared) (K : TyContract) : EReq → Prop
  | .kernel (.read _ ls) _ => ∀ l ∈ ls, AtomicLeaf ks l → ∃ v, K.Valid (K.tyOf l) v
  | .readShared _ l _ => ∃ v, K.Valid (K.tyOf l) v
  | .rmw _ l _ _ => ∃ v, K.Valid (K.tyOf l) v
  | .cas _ l _ _ _ _ => ∃ v, K.Valid (K.tyOf l) v
  | _ => True
```

Sortie de `#check @Ern.ControlFlow.EReq.WF` :

```text
EReq.WF : KShared → TyContract → EReq → Prop
```


`Match` et `Strong` sont des paramètres : aucun n'est fixé. `Valid` est décidable ; son habitation
n'est pas un champ mais l'hypothèse `TyContract.Inhabited`, portée par les énoncés qui en ont
besoin et habitée par `natContract_inhabited`. La condition de formation `EReq.WF` équivaut à
l'habitation du domaine (`wf_iff_obs`) ; elle ne lit aucun graphe.

**Ce que la phase B doit pouvoir ajouter.** La correspondance des valeurs est une relation entre
les observations d'une exécution et un graphe d'événements. Les observations sont dans les
étiquettes des pas (`StepLabel.op c r o w`) et la valeur écrite s'en déduit par `EReq.written` :
la relation s'énonce sur une exécution enrichie sans toucher `EObs`. La couverture — toute
observation justifiée par un graphe cohérent est dans le domaine — est un énoncé sur `K`, à
ajouter comme hypothèse ou comme théorème. Une relation de décodage pour les contenus non `Atomic`
ne peut pas être un champ de `TyContract` sans le modifier ; elle se pose à côté, comme
`TypeContracts`.

### E3 — Magasin logique

Sources : B1.4.1.4.

**`VStore`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 238 à 241. Déclaration entière :

```lean
/-- The logical store `V` (B1.4.1.4): a partial function from leaves to a logical content, distinct
from the authorities and their relations. A content carries no declared type. No condition on its
domain is stated here. -/
abbrev VStore := Nat → Option Nat
```

Sortie de `#check @Ern.ControlFlow.VStore` :

```text
VStore : Type
```

**`EState`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 129 à 132. Déclaration entière :

```lean
/-- The state of the enriched instance (B1.4.1.1): the inherited state `(S_C, L)` and the logical
store `V`. With the control states of the contexts it forms the configuration
`(Q, S_C, V, L)`. -/
abbrev EState := RefState × VStore
```

Sortie de `#check @Ern.ControlFlow.EState` :

```text
EState : Type
```


Aucune condition de domaine n'est posée. L'état de l'instance enrichie est le couple de l'état
hérité `(S_C, L)` et de `V` ; avec les états de contrôle il forme `(Q, S_C, V, L)`.

**Ce que la phase B doit pouvoir ajouter.** L'invariant de domaine est un prédicat sur `EState`,
à prouver préservé par `EvalStep` sous des hypothèses sur `D`. Rien ne s'y oppose. `StoredAccess_S`
se définit sur `RefState`. Limite : un contenu est un `Nat`.

### E4 — Fonctions d'enrichissement

Sources : B1.4.1.3, B1.4.1.4, B1.4.5, B1.4.7.

| Notation de B1.4.1.3 | Lean | Entrées lues |
|---|---|---|
| `Written(r, q_c, o)` | `EReq.written r o l` | la requête et l'observation ; `q_c` n'intervient que par la requête, qui porte ses opérandes |
| `ResultId(r, c, o, s, s')` | `resultId r s` | la requête et l'état source |
| `ResultVal(r, c, o, s, V, …)` | `resultOf ks K r o s V` | la requête, l'observation, l'état source et `V` |
| `Result` | `evalResult ks L K T D` | regroupe les deux |
| `UpdateV(r, c, o, w, s, s', V)` | `updateV ks D r c o s s' V` | `w` est `EReq.written r o`, recalculé ; `s`, `s'` et `c` ne sont lus que par `D` |
| `Continue(q_c, k_id, k_val, …)` | `Thread.resStep th res`, dans `Config.afterRes` | l'état de contrôle et le résultat |

Toutes sont des fonctions totales. Aucune n'ajoute de source d'indétermination : `estep_det_succ`
(A26) et `estep_det_ref` (A27).

**`EReq.written`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 36 à 47. Déclaration entière :

```lean
/-- The content that the step of a request writes in leaf `l`, if it writes it (B1.4.7): an operand
of the request for an ordinary write (Spec 1 §67) and for a `writeShared` of kind `store` (Spec 1
§68; C39); the image of the observation of the same step by the modification function for an RMW
(C39); the replacement for the success branch of a compare-and-exchange, nothing for its failure
branch (C39). The current content of no place is consulted. -/
def EReq.written : (r : EReq) → EObs ks K r → Nat → Option Nat
  | .kernel (.write _ ls) w, _, l => if l ∈ ls then some (w l) else none
  | .kernel (.writeShared _ ls) w, _, l => if l ∈ ls then some (w l) else none
  | .store _ region _ w, _, l => if l ∈ region then some (w l) else none
  | .rmw _ l' _ f, v, l => if l = l' then some (f v.1) else none
  | .cas _ l' _ _ _ rep, p, l => if l = l' ∧ p.1.2 = true then some rep else none
  | _, _, _ => none
```

Sortie de `#check @Ern.ControlFlow.EReq.written` :

```text
@EReq.written : {ks : KShared} → {K : TyContract} → (r : EReq) → EObs ks K r → Nat → Option Nat
```

**`EReq.Deferred`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 51 à 74. Déclaration entière :

```lean
/-- The requests whose effect on the logical store is not stated here (B1.4.5): the transfer (Spec
1 §45, §64), the controlled storage of an authority and the release (Spec 1 §62, §65), whose effect
depends on the contents that a stored authority represents (B1.4.1.4); the frame exit, the end of
use, the deallocation and the context end (Spec 1 §69, §70, §73; C6, C7), which take leaves out of
the store; the by-value `spawn` (C5); the operations of the synchronization and arena libraries
(C13–C19; Spec 1 §76–§78), whose content contract the design text leaves to be inventoried. -/
def EReq.Deferred : EReq → Bool
  | .kernel (.transfer _ _) _ => true
  | .kernel (.store _ _) _ => true
  | .kernel (.release _) _ => true
  | .kernel .exit _ => true
  | .kernel (.endUse _) _ => true
  | .kernel (.free _ _) _ => true
  | .spawnVal .. => true
  | .terminate => true
  | .issue .. => true
  | .reset _ => true
  | .deriveSync _ => true
  | .newMutex _ => true
  | .acquire _ => true
  | .unlock _ => true
  | .resetLock _ => true
  | .newArena .. => true
  | _ => false
```

Sortie de `#check @Ern.ControlFlow.EReq.Deferred` :

```text
EReq.Deferred : EReq → Bool
```

**`DeferredV`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 76 à 79. Déclaration entière :

```lean
/-- The effect on the logical store of the requests of `EReq.Deferred` (B1.4.5): a parameter of the
instance, a function of the request, the context, the inherited state, its successor and the
store. Nothing interprets it. -/
abbrev DeferredV := EReq → Nat → RefState → RefState → VStore → VStore
```

Sortie de `#check @Ern.ControlFlow.DeferredV` :

```text
DeferredV : Type
```

**`updateV`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 81 à 96. Déclaration entière :

```lean
/-- The logical store after the successful step of a request (B1.4.1.3, B1.4.5), a function of the
request, the context, the observation, the inherited state, its successor and the store:

* a request of `EReq.Deferred`: the parameter `D`;
* any other request: the leaves that the step writes and that are not `Atomic` receive the written
  content (Spec 1 §67, §68); the `Atomic` leaves are not entries of the store (B1.4.1.4; C35), and
  every other entry is kept. In particular a read, a `readShared`, an RMW, a compare-and-exchange,
  an effect on authorities, anchors or pins only (Spec 1 §60, §61, §63, §74, §75) and the creation
  of places or frames, whose leaves are not initialized (Spec 1 §71, §72; C4), keep the store. -/
def updateV (ks : KShared) (D : DeferredV) (r : EReq) (c : Nat) (o : EObs ks K r)
    (s s' : RefState) (V : VStore) : VStore :=
  if r.Deferred = true then D r c s s' V
  else fun l =>
    match r.written o l with
    | some w => if AtomicLeaf ks l then V l else some w
    | none => V l
```

Sortie de `#check @Ern.ControlFlow.updateV` :

```text
@updateV : {K : TyContract} →
  (ks : KShared) → DeferredV → (r : EReq) → Nat → EObs ks K r → RefState → RefState → VStore → VStore
```

**`Res`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 40 à 49. Déclaration entière :

```lean
/-- What the successful step of an operation returns to the control state (B1.4.1.3): nothing;
the identities its effect creates; values, one component for each leaf read, absent when the
logical store has no content for the leaf; a value and a status. A result holds no resource: it is
a designation or a content, never a right (B1.4.1.1). -/
inductive Res where
  | none
  | ids (ns : List Nat)
  | vals (vs : List (Option Nat))
  | valStatus (v : Nat) (b : Bool)
deriving DecidableEq, Repr
```

Sortie de `#check @Ern.ControlFlow.Res` :

```text
Res : Type
```

**`Res.comps`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 51 à 56. Déclaration entière :

```lean
/-- The components of a result, in order. -/
def Res.comps : Res → List (Option Nat)
  | .none => []
  | .ids ns => ns.map some
  | .vals vs => vs
  | .valStatus v b => [some v, some (if b then 1 else 0)]
```

Sortie de `#check @Ern.ControlFlow.Res.comps` :

```text
Res.comps : Res → List (Option Nat)
```

**`Env.bindList`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 58 à 63. Déclaration entière :

```lean
/-- The environment with the components bound to consecutive variables from `x`; an absent
component binds nothing. -/
def Env.bindList : Env → Nat → List (Option Nat) → Env
  | e, _, [] => e
  | e, x, none :: vs => Env.bindList e (x + 1) vs
  | e, x, some v :: vs => Env.bindList (e.set x v) (x + 1) vs
```

Sortie de `#check @Ern.ControlFlow.Env.bindList` :

```text
Env.bindList : Env → Nat → List (Option Nat) → Env
```

**`Env.bindRes`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 65 à 69. Déclaration entière :

```lean
/-- The optional binding of a result (B1.4.1.3): its components are bound to consecutive variables
from the given one. -/
def Env.bindRes (e : Env) : Option Nat → Res → Env
  | none, _ => e
  | some x, res => e.bindList x res.comps
```

Sortie de `#check @Ern.ControlFlow.Env.bindRes` :

```text
Env.bindRes : Env → Option Nat → Res → Env
```

**`ResultFn`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 71 à 73. Déclaration entière :

```lean
/-- The result of a successful step (B1.4.1.3, B1.4.1.5): a function of the request, the context,
the observation, the state and its successor. -/
abbrev ResultFn (I : OpInterface) := (r : I.Req) → Nat → I.Obs r → I.State → I.State → Res
```

Sortie de `#check @Ern.ControlFlow.ResultFn` :

```text
ResultFn : OpInterface → Type
```

**`Thread.resStep`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 77 à 103. Déclaration entière :

```lean
/-- The control state after the successful step of the request it is in front of, with its result
(B1.3.8, B1.4.1.3): an operation completes and binds its result; an entered `frame` runs its body;
the exit of a `frame` lets the completion or the transfer continue; a creator completes and binds
its result. The constructs are those of the control infrastructure; a `frame` has no variable to
bind a result to. -/
def Thread.resStep (th : Thread I) (res : Res) : Thread I :=
  match th.focus with
  | .run p =>
    match p with
    | .op _ _ x _ => { th with focus := .ret, env := th.env.bindRes x res }
    | .frame _ _ body => { th with focus := .run body, kont := .frame :: th.kont }
    | .spawn _ _ _ x => { th with focus := .ret, env := th.env.bindRes x res }
    | .skip => th
    | .seq _ _ => th
    | .ite _ _ _ => th
    | .loop _ => th
    | .xfer _ => th
    | .block _ _ => th
  | .ret =>
    match th.kont with
    | .frame :: k => { th with kont := k }
    | .finish :: k => { th with kont := k }
    | _ => th
  | .xfer _ =>
    match th.kont with
    | .frame :: k => { th with kont := k }
    | _ => th
```

Sortie de `#check @Ern.ControlFlow.Thread.resStep` :

```text
@Thread.resStep : {I : OpInterface} → Thread I → Res → Thread I
```

**`Config.afterRes`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 139 à 146. Déclaration entière :

```lean
/-- The configuration after the successful step of the request of `c` with the result `res`
(B1.3.8, B1.4.1.3): the state is the successor the interface gives, the control of `c` advances
and binds the result, and a created context receives the identity the interface gives it and its
control state (C4). -/
def Config.afterRes (cfg : Config I) (c : Nat) (th : Thread I) (st' : I.State) (res : Res) :
    Config I :=
  ⟨st', (th.child.map fun u => (I.newCtx cfg.st, u)).toList ++
    setT c (th.resStep res) cfg.threads⟩
```

Sortie de `#check @Ern.ControlFlow.Config.afterRes` :

```text
@Config.afterRes : {I : OpInterface} → Config I → Nat → Thread I → I.State → Res → Config I
```

**`shapeIds`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 45 à 49. Déclaration entière :

```lean
/-- The identities of the places and of the root authorities that a shape creates from the state
`s` (Spec 1 §71, §72): the places `|P| + i`, then the root authorities `|A| + j`. -/
def shapeIds (s : RefState) (ls : LocalShape) : List Nat :=
  (List.range ls.length).map (s.1.P.length + ·) ++
    (List.range (rootIdx ls.toShape).length).map (s.1.A.length + ·)
```

Sortie de `#check @Ern.ControlFlow.shapeIds` :

```text
shapeIds : RefState → LocalShape → List Nat
```

**`resultId`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 51 à 70. Déclaration entière :

```lean
/-- The identities that the effect of a request creates from the state `s` (B1.4.1.3): the
authority of a `derive` (Spec 1 §60), of a `deriveSync` (C15), of an `acquire` (C16) and of an
`issue` (Spec 1 §77); the authorities of a `split` (Spec 1 §61); the places and the root
authorities of an `alloc` (Spec 1 §71) and of an `enterFrame` (Spec 1 §72); the context of a
`spawn` (C4, C5); the entry of a `newMutex` (C13) and of a `newArena` (Spec 1 §76). The machine
gives a new identity the next index of its component: the identities are a function of the request
and of the source state, without a choice. -/
def resultId : EReq → RefState → List Nat
  | .kernel (.derive _ _ _) _, s => [s.1.A.length]
  | .kernel (.split _ rs) _, s => (List.range rs.length).map (s.1.A.length + ·)
  | .kernel (.alloc _ _ ls) _, s => shapeIds s ls
  | .kernel (.enter _ ls) _, s => shapeIds s ls
  | .spawn _ _, s => [s.1.C.length]
  | .spawnVal _ _ _, s => [s.1.C.length]
  | .deriveSync _, s => [s.1.A.length]
  | .newMutex _, s => [s.2.1.length]
  | .acquire _, s => [s.1.A.length]
  | .newArena _ _, s => [s.2.2.length]
  | .issue _ _ _, s => [s.1.A.length]
  | _, _ => []
```

Sortie de `#check @Ern.ControlFlow.resultId` :

```text
resultId : EReq → RefState → List Nat
```

**`readVals`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 72 à 78. Déclaration entière :

```lean
/-- The components of the result of an ordinary read of the region `ls` (B1.4.1.4; Spec 1 §66;
C36, C42), in the order of the region: for an `Atomic` unit, the value the step observes for it;
for another leaf, the content of the logical store, absent when the store has none. -/
def readVals (ks : KShared) (K : TyContract) (V : VStore) (ls : List Nat)
    (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) :
    List (Option Nat) :=
  ls.attach.map fun x => if h : AtomicLeaf ks x.1 then some (o x.1 x.2 h).1 else V x.1
```

Sortie de `#check @Ern.ControlFlow.readVals` :

```text
readVals : (ks : KShared) →
  (K : TyContract) →
    VStore →
      (ls : List Nat) → ((l : Nat) → l ∈ ls → AtomicLeaf ks l → { v // K.Valid (K.tyOf l) v }) → List (Option Nat)
```

**`resultOf`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 80 à 93. Déclaration entière :

```lean
/-- The result of a successful step of a request (B1.4.1.3), from its observation, the source
state and the logical store: the values of an ordinary read (`readVals`); the value a
`readShared` observes (C37); the value an RMW observes and the value it writes (C39); the value a
compare-and-exchange observes and its branch (C39); the identities the effect creates
(`resultId`); nothing otherwise. -/
def resultOf (ks : KShared) (K : TyContract) : (r : EReq) → EObs ks K r → RefState → VStore → Res
  | .kernel (.read _ ls) _, o, _, V => .vals (readVals ks K V ls o)
  | .readShared _ _ _, v, _, _ => .vals [some v.1]
  | .rmw _ _ _ f, v, _, _ => .vals [some v.1, some (f v.1)]
  | .cas _ _ _ _ _ _, p, _, _ => .valStatus p.1.1 p.1.2
  | r, _, s, _ =>
    match resultId r s with
    | [] => .none
    | ns => .ids ns
```

Sortie de `#check @Ern.ControlFlow.resultOf` :

```text
resultOf : (ks : KShared) → (K : TyContract) → (r : EReq) → EObs ks K r → RefState → VStore → Res
```

**`evalResult`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 95 à 101. Déclaration entière :

```lean
/-- **The result function of the enriched instance** (B1.4.1.3): `resultOf` on the request, the
observation of the step, the inherited state and the logical store before the step. It reads
neither the successor nor the context: the identities of an effect are determined by the source
state. -/
def evalResult (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) : ResultFn (evalInterface ks L K T D) :=
  fun r _ o st _ => resultOf ks K r o st.1 st.2
```

Sortie de `#check @Ern.ControlFlow.evalResult` :

```text
evalResult : (ks : KShared) →
  (L : MutexLayout) → (K : TyContract) → (T : TypeContracts) → (D : DeferredV) → ResultFn (evalInterface ks L K T D)
```


**`EReq.Deferred` est plus large que la liste de la demande.** La demande diffère `transfer`,
`spawnVal`, `exit`, `endUse`, `free`, `issue` et `reset`. `EReq.Deferred` y ajoute :

| Requête | Raison de la laisser non interprétée |
|---|---|
| `store` du noyau (Spec 1 §65), `release` (Spec 1 §62) | elles changent le détenteur ou l'activité d'une autorité stockée, donc `StoredAccess_S`, donc le domaine candidat de `V` (B1.4.1.4) |
| `terminate` (C7) | fin d'un contexte, sortie de son cadre initial |
| `deriveSync`, `newMutex`, `acquire`, `unlock`, `resetLock`, `newArena` | opérations des bibliothèques, dont B1.4.5 laisse le contrat de contenu à inventorier |

Les autres requêtes ont un effet posé : les écritures inscrivent le contenu écrit dans les
feuilles non `Atomic` ; toute autre requête garde `V`. Pour `derive`, `split`, `depend`, `pin`,
`unpin` (effets sur les autorités, les ancres ou les épinglages seulement), `alloc`, `enterFrame`
et `spawn` sans valeur (places créées non initialisées), `join` (état inchangé), les lectures, le
RMW et le CAS (une unité `Atomic` n'est pas une entrée de `V`), garder `V` n'est pas présenté
comme une sémantique arbitraire : c'est ce que disent les effets cités dans la docstring de
`updateV`. C'est néanmoins une décision de cette phase, à contrôler.

**Ce que la phase B doit pouvoir ajouter.** L'effet des requêtes différées : il suffit
d'instancier `D`, fonction de la requête, du contexte, des deux états hérités et de `V`. `D` ne
reçoit pas l'observation, mais toute requête différée a une observation triviale. Si la phase B
constate qu'une requête non différée doit changer `V`, `updateV` ne peut pas le dire : il faudrait
une nouvelle fonction et une nouvelle instance. Un autre résultat se pose sans rien modifier :
`EStep` est générique en `R`. Limites : `Res` a quatre formes et ne tient que des `Nat` ; la
syntaxe du jalon 1 n'a pas de variable pour le résultat d'un `frame` (§10).

### E5 — Configuration et pas enrichis

Sources : B1.4.1.1, B1.4.1.3 ; B1.2.8, B1.3.8.

**`EvalStep`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 134 à 140. Déclaration entière :

```lean
/-- The successful step of the enriched instance (B1.4.1.1, B1.4.1.3): the type contract of the
request holds (Spec 1 §66.3, §67.3), the reference machine takes the step of the projected label,
and the store is updated. -/
def EvalStep (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (r : EReq) (c : Nat) (o : EObs ks K r) (st st' : EState) : Prop :=
  T.Permits r c st.1 st.2 ∧ LStep ks L (eLabel r c o) st.1 st'.1 ∧
    st'.2 = updateV ks D r c o st.1 st'.1 st.2
```

Sortie de `#check @Ern.ControlFlow.EvalStep` :

```text
EvalStep : (ks : KShared) →
  MutexLayout → (K : TyContract) → TypeContracts → DeferredV → (r : EReq) → Nat → EObs ks K r → EState → EState → Prop
```

**`evalInterface`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 156 à 178. Déclaration entière :

```lean
/-- **The enriched reference instance** of the operation interface (B1.4.1.1, B1.4.1.2): states
`(S_C, L)` with the logical store, enriched requests, their observation domains; the classes of
the reference instance under the type contracts of the ordinary read and write (Spec 1 §66.3,
§67.3), a failed contract being a `reject`. The identity of a created context is the one the
machine gives it (C4). -/
abbrev evalInterface (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) : OpInterface where
  State := EState
  Req := EReq
  Obs := EObs ks K
  step := EvalStep ks L K T D
  fail r c o st := T.Permits r c st.1 st.2 ∧ refFail ks (r.toRef o) c st.1
  reject r c o st :=
    ¬ T.Permits r c st.1 st.2 ∨ refReject ks L (r.toRef o) c (r.toRefObs o) st.1
  notEnabled r c o st := T.Permits r c st.1 st.2 ∧ refNotEnabled L (r.toRef o) c st.1
  kind := eKind
  exitReq := .kernel .exit ()
  finishReq := .terminate
  newCtx st := st.1.1.C.length
  obsVal r o := refObsVal (r.toRef o) (r.toRefObs o)
  classes := evalClasses ks L K T D
  exit_kind := rfl
  finish_kind := rfl
```

Sortie de `#check @Ern.ControlFlow.evalInterface` :

```text
evalInterface : KShared → MutexLayout → TyContract → TypeContracts → DeferredV → OpInterface
```

**`EStep`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 148 à 172. Déclaration entière :

```lean
/-- The step relation with results (B1.4.1.1, B1.4.1.3), for the realization parameters `P` and
the result function `R`.

* `ctl`: a pure control step, that of `KStep`.
* `op`: an operation step: the request is of class `ok` (a successful step of the interface, and
  the request is not realization-fallible or its realization is available); the result of the
  step is bound.
* `fail`: a failure step, that of `KStep`.

The label of an operation step keeps the field `w` of the labels of the control infrastructure;
the value an operation writes is an operand of its request. -/
inductive EStep (P : RealParams I) (R : ResultFn I) : Config I → StepLabel I → Config I → Prop
    where
  | ctl {cfg cfg' : Config I} {c : Nat} {th : Thread I} :
      cfg.thr c = some th → th.head = .ctl → cfg' = cfg.setThr c th.ctlStep →
      EStep P R cfg (.ctl c) cfg'
  | op {cfg cfg' : Config I} {c : Nat} {th : Thread I} {r : I.Req} {h : Option (Handler I)}
      {o : I.Obs r} {st' : I.State} {w : Nat} :
      cfg.thr c = some th → th.head = .req r h → I.step r c o cfg.st st' →
      (¬ P.fallible r ∨ P.avail r c cfg.st) → w = th.wval →
      cfg' = cfg.afterRes c th st' (R r c o cfg.st st') → EStep P R cfg (.op c r o w) cfg'
  | fail {cfg cfg' : Config I} {c : Nat} {th : Thread I} {r : I.Req} {h : Handler I}
      {o : I.Obs r} :
      cfg.thr c = some th → th.head = .req r (some h) → P.Fail r c o cfg.st →
      cfg' = cfg.setThr c (th.failStep h) → EStep P R cfg (.fail c r o) cfg'
```

Sortie de `#check @Ern.ControlFlow.EStep` :

```text
@EStep : {I : OpInterface} → RealParams I → ResultFn I → Config I → StepLabel I → Config I → Prop
```

**`EStepP`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 174 à 178. Déclaration entière :

```lean
/-- A step with results under a policy for the scope of a trap (B1.2.8): a step from a
configuration that the policy does not stop. -/
def EStepP (P : RealParams I) (R : ResultFn I) (pol : TrapPolicy) (cfg : Config I)
    (l : StepLabel I) (cfg' : Config I) : Prop :=
  ¬ pol.Halts cfg ∧ EStep P R cfg l cfg'
```

Sortie de `#check @Ern.ControlFlow.EStepP` :

```text
@EStepP : {I : OpInterface} → RealParams I → ResultFn I → TrapPolicy → Config I → StepLabel I → Config I → Prop
```

**`ERun`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 180 à 187. Déclaration entière :

```lean
/-- A run with results under a policy: a sequence of steps with its labels and the configurations
it reaches. -/
inductive ERun (P : RealParams I) (R : ResultFn I) (pol : TrapPolicy) :
    Config I → List (StepLabel I × Config I) → Config I → Prop where
  | nil {cfg : Config I} : ERun P R pol cfg [] cfg
  | cons {cfg cfg₁ cfg₂ : Config I} {l : StepLabel I} {tr : List (StepLabel I × Config I)} :
      EStepP P R pol cfg l cfg₁ → ERun P R pol cfg₁ tr cfg₂ →
      ERun P R pol cfg ((l, cfg₁) :: tr) cfg₂
```

Sortie de `#check @Ern.ControlFlow.ERun` :

```text
@ERun : {I : OpInterface} →
  RealParams I → ResultFn I → TrapPolicy → Config I → List (StepLabel I × Config I) → Config I → Prop
```

**`evalInit`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 38 à 44. Déclaration entière :

```lean
/-- The initial configuration `(Q, S_C, V, L)` of a program on the enriched instance (B1.4.1.1):
the initial state of Spec 1 §47 as a single-context state, with empty registries (C3, C12; Spec 1
§46), an initial logical store, and the program run by the initial context. -/
def evalInit (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (statics : Statics) (V₀ : VStore) (p : Prog (evalInterface ks L K T D)) :
    Config (evalInterface ks L K T D) :=
  Config.init (I := evalInterface ks L K T D) ((SC.ofS3 (S3.init statics), [], []), V₀) 0 p
```

Sortie de `#check @Ern.ControlFlow.evalInit` :

```text
evalInit : (ks : KShared) →
  (L : MutexLayout) →
    (K : TyContract) →
      (T : TypeContracts) →
        (D : DeferredV) → Statics → VStore → Prog (evalInterface ks L K T D) → Config (evalInterface ks L K T D)
```

**`EPreExec`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 46 à 52. Déclaration entière :

```lean
/-- An enriched pre-execution (B1.1.8, B1.4.1.1): a run with results from the initial configuration
of a program. -/
def EPreExec (P : RealParams (evalInterface ks L K T D)) (R : ResultFn (evalInterface ks L K T D))
    (pol : TrapPolicy) (statics : Statics) (V₀ : VStore) (p : Prog (evalInterface ks L K T D))
    (tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)))
    (cfg : Config (evalInterface ks L K T D)) : Prop :=
  ERun P R pol (evalInit ks L K T D statics V₀ p) tr cfg
```

Sortie de `#check @Ern.ControlFlow.EPreExec` :

```text
@EPreExec : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} →
      {T : TypeContracts} →
        {D : DeferredV} →
          RealParams (evalInterface ks L K T D) →
            ResultFn (evalInterface ks L K T D) →
              TrapPolicy →
                Statics →
                  VStore →
                    Prog (evalInterface ks L K T D) →
                      List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)) →
                        Config (evalInterface ks L K T D) → Prop
```


Un pas d'opération a pour prémisses un pas réussi de l'interface (`I.step`, ici `EvalStep` : le
contrat de type tient, la référence fait la transition de l'étiquette projetée, `V` est mis à
jour) et la disponibilité de la réalisation : c'est la classe `ok` de la couche de contrôle
(`EStep.op_ok`). Le pas de contrôle pur, le pas d'échec et la politique de `trap` sont ceux du
jalon 1, repris à l'identique dans `EStep.ctl`, `EStep.fail` et `EStepP`.

**Ce que la phase B doit pouvoir ajouter.** L'instance est paramétrée par `ks`, `L`, `K`, `T` et
`D` : contrats et effets différés s'instancient sans modification. Les énoncés de la phase B sur
les exécutions se posent sur `ERun` et `EPreExec`.

### E6 — Projection

Sources : B1.4.1.3 ; C37, C39.

**`EReq.toRef`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 126 à 146. Déclaration entière :

```lean
/-- The request of the reference machine that an enriched request and the observation of its step
project onto (B1.4.1.3). The operands are forgotten; the value an RMW observed, which the
reference machine keeps in the kind of the `writeShared` (C39), comes from the observation. -/
def EReq.toRef : (r : EReq) → EObs ks K r → RefReq
  | .kernel op _, _ => .kernel op
  | .spawn ps ls, _ => .spawn ps ls
  | .terminate, _ => .terminate
  | .join d, _ => .join d
  | .deriveSync g, _ => .deriveSync g
  | .newMutex g, _ => .newMutex g
  | .acquire i, _ => .acquire i
  | .unlock i, _ => .unlock i
  | .resetLock i, _ => .resetLock i
  | .spawnVal ps ls vs, _ => .spawnVal ps ls vs
  | .newArena sto i, _ => .newArena sto i
  | .issue a region dst, _ => .issue a region dst
  | .reset a, _ => .reset a
  | .readShared a l ord, _ => .readShared a l ord
  | .store a region ord _, _ => .writeShared a region ord .store
  | .rmw a l ord _, v => .writeShared a [l] (some ord) (.rmw v.1)
  | .cas a l succ fail _ _, _ => .cas a l succ fail
```

Sortie de `#check @Ern.ControlFlow.EReq.toRef` :

```text
@EReq.toRef : {ks : KShared} → {K : TyContract} → (r : EReq) → EObs ks K r → RefReq
```

**`EReq.toRefObs`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 148 à 168. Déclaration entière :

```lean
/-- The observation of the reference machine that the observation of an enriched step projects
onto (B1.4.1.3): the observed value of a `readShared` (C37); the branch of a compare-and-exchange
with its observed value (C39). -/
def EReq.toRefObs : (r : EReq) → (o : EObs ks K r) → RefObs (r.toRef o)
  | .kernel _ _, _ => ()
  | .spawn _ _, _ => ()
  | .terminate, _ => ()
  | .join _, _ => ()
  | .deriveSync _, _ => ()
  | .newMutex _, _ => ()
  | .acquire _, _ => ()
  | .unlock _, _ => ()
  | .resetLock _, _ => ()
  | .spawnVal _ _ _, _ => ()
  | .newArena _ _, _ => ()
  | .issue _ _ _, _ => ()
  | .reset _, _ => ()
  | .readShared _ _ _, v => v.1
  | .store _ _ _ _, _ => ()
  | .rmw _ _ _ _, _ => ()
  | .cas _ _ _ _ _ _, p => if p.1.2 = true then CasBranch.success p.1.1 else CasBranch.failure p.1.1
```

Sortie de `#check @Ern.ControlFlow.EReq.toRefObs` :

```text
@EReq.toRefObs : {ks : KShared} → {K : TyContract} → (r : EReq) → (o : EObs ks K r) → RefObs (r.toRef o)
```

**`eLabel`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 170 à 172. Déclaration entière :

```lean
/-- The label of the reference machine of an enriched request of context `c` with the observation
of its step (B1.4.1.3). -/
def eLabel (r : EReq) (c : Nat) (o : EObs ks K r) : Label := refLabel (r.toRef o) c (r.toRefObs o)
```

Sortie de `#check @Ern.ControlFlow.eLabel` :

```text
@eLabel : {ks : KShared} → {K : TyContract} → (r : EReq) → Nat → EObs ks K r → Label
```

**`eLabelOf`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 56 à 61. Déclaration entière :

```lean
/-- The label of the reference machine of an operation step of the enriched instance (B1.4.1.3);
a control step has none. -/
def eLabelOf : StepLabel (evalInterface ks L K T D) → Option Label
  | .op c r o _ => some (eLabel r c o)
  | .ctl _ => none
  | .fail _ _ _ => none
```

Sortie de `#check @Ern.ControlFlow.eLabelOf` :

```text
@eLabelOf : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} → {T : TypeContracts} → {D : DeferredV} → StepLabel (evalInterface ks L K T D) → Option Label
```

**`eprojLabels`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 63 à 67. Déclaration entière :

```lean
/-- The projection of an enriched run (B1.4.1.3): the labels of its operation steps. -/
def eprojLabels
    (tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))) :
    List Label :=
  tr.filterMap fun x => eLabelOf x.1
```

Sortie de `#check @Ern.ControlFlow.eprojLabels` :

```text
@eprojLabels : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} →
      {T : TypeContracts} →
        {D : DeferredV} → List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)) → List Label
```

**`m1Result`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 246 à 250. Déclaration entière :

```lean
/-- The result function under which a step with results is a kernel step of the control
infrastructure (B1.3.8): the value of the observation, or, for a context creation, the identity
of the created context. -/
def m1Result (I : OpInterface) : ResultFn I :=
  fun r _ o st _ => if I.kind r = .create then .ids [I.newCtx st] else .ids [I.obsVal r o]
```

Sortie de `#check @Ern.ControlFlow.m1Result` :

```text
m1Result : (I : OpInterface) → ResultFn I
```


La valeur observée d'un RMW et la branche d'un CAS viennent de l'observation. La projection d'une
exécution garde les étiquettes des pas d'opération et oublie `V`, les opérandes et les résultats.
Le lien avec les exécutions du jalon 1 est l'objet de A1.

**Ce que la phase B doit pouvoir ajouter.** La correspondance avec un graphe se pose sur
`eprojLabels tr`, qui est un `LRun` (`eproj_lrun`) : c'est la trace que lisent `Corresponds` et
`SafeConcurrentTrace` de la référence.

### E7 — Interface abstraite sûre

Sources : B1.4.1.2 ; C22, C42, C35 à C40, C51.

**`SafeRestr`** — `formal/Ern/ControlFlow/EvalSafe.lean`, lignes 40 à 47. Déclaration entière :

```lean
/-- The restrictions of the safe abstract interface on one step from `st` to `st'` with the label
`lbl` (B1.4.1.2): the six requirements of C22 (`EncapStep`: C22.1–C22.3 and C22.5, C22.4 with the
datum `pm` of the provider metadata, C22.6), the rule of C42 on an ordinary access to `Atomic`
storage, and the table of C35–C40 for an inherited `writeShared` (C51 item 2(e)). These are the
conditions of `SafeConcurrentTrace` that are stated on a single step. -/
def SafeRestr (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) (st : RefState) (lbl : Label)
    (st' : RefState) : Prop :=
  EncapStep pm ks L st lbl st' ∧ AtomicOrdinaryOK ks st.1 lbl ∧ InheritedOK ks lbl
```

Sortie de `#check @Ern.ControlFlow.SafeRestr` :

```text
SafeRestr : ProviderMeta → KShared → MutexLayout → RefState → Label → RefState → Prop
```

**`SafeStep`** — `formal/Ern/ControlFlow/EvalSafe.lean`, lignes 49 à 54. Déclaration entière :

```lean
/-- A successful step of the safe abstract interface (B1.4.1.2): a successful step of the enriched
instance, the kernel level, whose inherited transition satisfies the restrictions `SafeRestr`. -/
def SafeStep (pm : ProviderMeta) (ks : KShared) (L : MutexLayout) (K : TyContract)
    (T : TypeContracts) (D : DeferredV) (r : EReq) (c : Nat) (o : EObs ks K r)
    (st st' : EState) : Prop :=
  EvalStep ks L K T D r c o st st' ∧ SafeRestr pm ks L st.1 (eLabel r c o) st'.1
```

Sortie de `#check @Ern.ControlFlow.SafeStep` :

```text
SafeStep : ProviderMeta →
  (ks : KShared) →
    MutexLayout → (K : TyContract) → TypeContracts → DeferredV → (r : EReq) → Nat → EObs ks K r → EState → EState → Prop
```


Trois niveaux, distincts dans le code :

| Niveau | Lean |
|---|---|
| Légalité du noyau | `EvalStep`, contrats de type compris |
| Légalité de l'interface sûre | `SafeStep` : `EvalStep` et `SafeRestr` sur la transition héritée |
| Admissibilité de l'exécution sûre | `SafeConcurrentTrace` de la référence, sur la projection ; hors de cette phase |

`SafeRestr` réunit les prédicats de la référence qui portent sur un seul pas : `EncapStep`
(`RestrictedStep` pour C22.1 à C22.3 et C22.5, `ControllerRestriction` pour C22.4, `RightsReadFree`
pour C22.6), `AtomicOrdinaryOK` (C42) et `InheritedOK` (C35 à C40 pour le `writeShared` hérité).
`ProviderMeta` est un paramètre explicite. `safeConcurrentTrace_local` montre que le troisième
niveau donne le deuxième sur chaque pas de sa trace.

**Phases de C5.** Pour un `spawn` par valeur, `RestrictedStep` vaut
`EncapVals L reg c (spawnCreate s c ls) vs`, et `EncapVals` évalue chaque source dans l'état de
départ de sa phase : la première dans l'état qui suit la création du contexte et de son cadre
(`spawnCreate`), chacune des suivantes dans l'état qui suit les transferts précédents
(`transferEffC`). Le registre lu est celui de l'état source du pas composé. Aucun énoncé nouveau
n'est posé là-dessus.

**Ce que la phase B doit pouvoir ajouter.** Rien n'est à modifier : l'admissibilité s'énonce par
`SafeConcurrentTrace` sur `eprojLabels`.

### E8 — Contrats de type

Sources : Spec 1 §66.3, §67.3 ; B1.4.7.

**`TypeContracts`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 245 à 260. Déclaration entière :

```lean
/-- The type contracts of the fragment (Spec 1 §66.3, §67.3), parameters of the enriched interface:

* `readOK st V c a ls`: the type and storage contract permits the ordinary read of the region `ls`
  through the access `a` by context `c` (Spec 1 §66.3);
* `writeOK st V c a ls w`: the constraints of the relevant types, storage and abstractions remain
  valid after the ordinary write of the contents `w` (Spec 1 §67.3).

They are conditions of the kernel, which the reference machine does not represent (`Read3Pre`,
`Write3Pre`). They do not read the observation of the step. -/
structure TypeContracts where
  readOK : RefState → VStore → Nat → Nat → List Nat → Prop
  writeOK : RefState → VStore → Nat → Nat → List Nat → (Nat → Nat) → Prop
  readDec : ∀ st V c a ls, Decidable (readOK st V c a ls)
  writeDec : ∀ st V c a ls w, Decidable (writeOK st V c a ls w)

attribute [instance] TypeContracts.readDec TypeContracts.writeDec
```

Sortie de `#check @Ern.ControlFlow.TypeContracts` :

```text
TypeContracts : Type
```

**`TypeContracts.Permits`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 262 à 277. Déclaration entière :

```lean
/-- The type contract of a request holds (Spec 1 §66.3, §67.3): the contract of the ordinary read
or of the ordinary write; the other requests have none. -/
def TypeContracts.Permits (T : TypeContracts) : EReq → Nat → RefState → VStore → Prop
  | .kernel (.read a ls) _, c, st, V => T.readOK st V c a ls
  | .kernel (.write a ls) w, c, st, V => T.writeOK st V c a ls w
  | _, _, _, _ => True

instance (T : TypeContracts) (r : EReq) (c : Nat) (st : RefState) (V : VStore) :
    Decidable (T.Permits r c st V) := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls => exact T.readDec st V c a ls
    | write a ls => exact T.writeDec st V c a ls w
    | _ => exact instDecidableTrue
  | _ => exact instDecidableTrue
```

Sortie de `#check @Ern.ControlFlow.TypeContracts.Permits` :

```text
TypeContracts.Permits : TypeContracts → EReq → Nat → RefState → VStore → Prop
```

**`fragContracts`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 279 à 286. Déclaration entière :

```lean
/-- The type contracts of the fragment (Spec 1 §66.3, §67.3; B1.4.7): the contract of the read is
trivial; the contract of the write requires every content written in an `Atomic` unit to be a valid
value of the type of the unit. -/
def fragContracts (ks : KShared) (K : TyContract) : TypeContracts where
  readOK _ _ _ _ _ := True
  writeOK _ _ _ _ ls w := ∀ l ∈ ls, AtomicLeaf ks l → K.Valid (K.tyOf l) (w l)
  readDec _ _ _ _ _ := inferInstanceAs (Decidable True)
  writeDec _ _ _ _ _ _ := inferInstance
```

Sortie de `#check @Ern.ControlFlow.fragContracts` :

```text
fragContracts : KShared → TyContract → TypeContracts
```

**`TypeContracts.StoreFree`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 84 à 87. Déclaration entière :

```lean
/-- The type contracts do not read the logical store (Spec 1 §66.3, §67.3; B1.4.1.1). -/
def TypeContracts.StoreFree (T : TypeContracts) : Prop :=
  ∀ st V V' c a ls, (T.readOK st V c a ls ↔ T.readOK st V' c a ls) ∧
    ∀ w, T.writeOK st V c a ls w ↔ T.writeOK st V' c a ls w
```

Sortie de `#check @Ern.ControlFlow.TypeContracts.StoreFree` :

```text
TypeContracts.StoreFree : TypeContracts → Prop
```


- Ils sont au niveau du noyau : un contrat qui échoue donne la classe `reject` et aucune autre
  (`contract_reject`). Ce n'est ni une quatrième classe ni une condition de `SafeRestr`.
- Ils ne reçoivent pas l'observation : leur signature ne la contient pas.
- Instance du fragment : en écriture, tout contenu écrit dans une unité `Atomic` est valide pour
  son type. **En lecture, le contrat est trivial** : chaque unité n'a qu'un type, et la validité
  d'un contenu non `Atomic` pour le type lu est différée.
- La référence n'est pas modifiée, et rien ne prétend qu'elle vérifie ces contrats :
  `witness_write_contract` montre qu'elle ne le fait pas.

**Ce que la phase B doit pouvoir ajouter.** D'autres contrats s'instancient sans modification.
Deux limites :

1. `TypeContracts.Permits` ne donne de contrat qu'à la lecture et à l'écriture ordinaires. Un
   contrat pour O11.3 n'a pas de place : il demanderait une nouvelle structure et une nouvelle
   instance, reliée à celle-ci par projection.
2. Un contrat de lecture qui lit `V` est exprimable (`readOK` reçoit `V`), mais la classe dépend
   alors de `V` : `witness_class_reads_store`. La validité d'un contenu non `Atomic` pour le type
   lu, si elle est posée comme condition de O9.3, a cet effet.

## 5. Énoncés A1 à A32

Pour chaque énoncé : source, verdict attendu, verdict obtenu, nature, puis les théorèmes. Chaque
théorème est donné par son texte source, de la docstring au `:=`, au `where` ou à la première
alternative qui ouvre la preuve, et par la sortie de `#check @Ern.ControlFlow.<nom>`, qui montre
tous les paramètres et toutes les instances.
Les sorties viennent d'un fichier temporaire hors dépôt, lancé par `lake env lean` depuis
`formal/` à la tête de code ; il importe `Ern`, ouvre `Ern.ControlFlow` et les espaces de noms
`Ern.MemoryModel`, `Ern.MemoryModel.Access`, `Ern.ConcurrencyModel` et
`Ern.ConcurrencyModel.Events`, avec la largeur d'affichage par défaut.

Vocabulaire de la colonne « nature » :

- **générique** : pour toute interface `I : OpInterface`, tous paramètres de réalisation, toute
  fonction de résultat ;
- **instance** : pour l'instance enrichie `evalInterface ks L K T D`, tous `ks`, `L`, `K`, `T`,
  `D` sauf mention ;
- **exécution concrète** : un programme, un ordonnancement et un état donnés, vérifiés par calcul.

Les théorèmes de témoins sont donnés par leur `#check` ; leur source complet est en section 9.

### J2-T10 — conservation du jalon 1

#### A1 — projection des exécutions

- Source : B1.4.1.3 ; C26 ; énoncé 2 du jalon 1.
- Attendu : prouvé, instance, toute politique.
- Obtenu : **précisé**.
- Nature : instance, toute exécution depuis toute configuration, toute politique ; les trois
  théorèmes sur `EStep` et `KStep` sont génériques.

Prouvé tel quel : la projection d'une exécution enrichie est un `LRun` de la référence, entre les
états hérités, avec les étiquettes de ses pas d'opération (`eproj_lrun`). Elle ne dépend ni des
paramètres de réalisation, ni de la fonction de résultat, ni de la politique.

Précisé : « se projette sur une exécution du jalon 1 ». Trois lectures, trois réponses.

1. *Sur la même interface, pas pour pas.* Tout pas enrichi a, depuis la même configuration et avec
   la même étiquette, un pas du noyau du jalon 1 vers une configuration de même état d'interface,
   et réciproquement (`EStep.toKStep`, `KStep.toEStep`). Une configuration n'a aucun pas enrichi
   exactement quand elle n'a aucun pas du jalon 1 (`noEStep_iff`, `noEStepOf_iff`) : les énoncés
   du jalon 1 sur les configurations sans pas s'appliquent. Prouvé, générique.
2. *Sur la même interface, exécution pour exécution.* Avec la fonction de résultat `m1Result`, la
   relation `EStep` **est** `KStep` (`estep_iff_kstep`). Avec une autre fonction de résultat, les
   configurations atteintes diffèrent par les environnements dès qu'un résultat diffère : une
   exécution enrichie n'est alors pas, configuration par configuration, une exécution du jalon 1
   du même programme. Ni prouvé ni réfuté par un témoin ; la raison est celle-ci.
3. *Sur l'instance de référence du jalon 1, `refInterface`.* **Réfuté** pour un RMW par
   `rmw_no_common_request` : la requête de référence d'un RMW porte la valeur observée, deux
   observations différentes d'une même requête enrichie se projettent sur deux requêtes de
   référence, et un contexte du jalon 1 n'en présente qu'une (`kstep_same_req`). Ce qui tient sur
   `refInterface` : chaque pas d'opération enrichi est un pas réussi de `refInterface` pour la
   requête et l'observation projetées (`estep_ref_step`), et chaque classe se projette sur la
   classe de même nom, le rejet pouvant aussi venir d'un contrat de type
   (`evalStep_classes_ref`).

**`eproj_lrun`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 69 à 87. Texte source, preuve exclue :

```lean
/-- **B1.4.1.3**: the projection of an enriched run is a run of the reference machine,
`LRun ks L`, between the inherited states, with the labels of its operation steps. The projection
sees only the inherited transitions: it forgets the logical store, the operands and the results.
It does not depend on the realization parameters, on the result function nor on the policy.
Fragment: every run, from every configuration, hence every enriched pre-execution. -/
theorem eproj_lrun {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') : LRun ks L cfg.st.1 (eprojLabels tr) cfg'.st.1 :=
```

Sortie de `#check @Ern.ControlFlow.eproj_lrun` :

```text
@eproj_lrun : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))},
  ERun P R pol cfg tr cfg' → LRun ks L cfg.st.fst (eprojLabels tr) cfg'.st.fst
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`evalStep_ref`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 182 à 186. Texte source, preuve exclue :

```lean
/-- B1.4.1.3: a successful step of the enriched instance projects onto a successful step of the
reference instance, for the projected request and observation. -/
theorem evalStep_ref {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K T D r c o st st') :
    (refInterface ks L).step (r.toRef o) c (r.toRefObs o) st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.evalStep_ref` :

```text
@evalStep_ref : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K T D r c o st st' → (refInterface ks L).step (r.toRef o) c (r.toRefObs o) st.fst st'.fst
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`estep_ref_step`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 89 à 95. Texte source, preuve exclue :

```lean
/-- B1.4.1.3: every operation step of an enriched run is, on the inherited states, a successful
step of the reference instance of the control infrastructure for the projected request and
observation. -/
theorem estep_ref_step {cfg cfg' : Config (evalInterface ks L K T D)} {c w : Nat} {r : EReq}
    {o : EObs ks K r} (h : EStep P R cfg (.op c r o w) cfg') :
    (refInterface ks L).step (r.toRef o) c (r.toRefObs o) cfg.st.1 cfg'.st.1 :=
```

Sortie de `#check @Ern.ControlFlow.estep_ref_step` :

```text
@estep_ref_step : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)}
  {cfg cfg' : Config (evalInterface ks L K T D)} {c w : Nat} {r : EReq} {o : EObs ks K r},
  EStep P R cfg (StepLabel.op c r o w) cfg' →
    (refInterface ks L).step (r.toRef o) c (r.toRefObs o) cfg.st.fst cfg'.st.fst
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`evalStep_classes_ref`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 97 à 111. Texte source, preuve exclue :

```lean
/-- B1.4.1.2, B1.4.1.3: the classes of the enriched instance project onto those of the reference
instance: a successful step, a `fail` and a legal wait are a successful step, a `fail` and a legal
wait of the projected request; a `reject` is a `reject` of the projected request or a failed type
contract (Spec 1 §66.3, §67.3). -/
theorem evalStep_classes_ref (r : EReq) (c : Nat) (o : EObs ks K r) (st : EState) :
    ((∃ st', (evalInterface ks L K T D).step r c o st st') →
      ∃ s', (refInterface ks L).step (r.toRef o) c (r.toRefObs o) st.1 s') ∧
    ((evalInterface ks L K T D).fail r c o st →
      (refInterface ks L).fail (r.toRef o) c (r.toRefObs o) st.1) ∧
    ((evalInterface ks L K T D).reject r c o st →
      (refInterface ks L).reject (r.toRef o) c (r.toRefObs o) st.1 ∨
        ¬ T.Permits r c st.1 st.2) ∧
    ((evalInterface ks L K T D).notEnabled r c o st →
      (refInterface ks L).notEnabled (r.toRef o) c (r.toRefObs o) st.1) :=
```

Sortie de `#check @Ern.ControlFlow.evalStep_classes_ref` :

```text
@evalStep_classes_ref : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  (r : EReq) (c : Nat) (o : EObs ks K r) (st : EState),
  ((∃ st', (evalInterface ks L K T D).step r c o st st') →
      ∃ s', (refInterface ks L).step (r.toRef o) c (r.toRefObs o) st.fst s') ∧
    ((evalInterface ks L K T D).fail r c o st → (refInterface ks L).fail (r.toRef o) c (r.toRefObs o) st.fst) ∧
      ((evalInterface ks L K T D).reject r c o st →
          (refInterface ks L).reject (r.toRef o) c (r.toRefObs o) st.fst ∨ ¬T.Permits r c st.fst st.snd) ∧
        ((evalInterface ks L K T D).notEnabled r c o st →
          (refInterface ks L).notEnabled (r.toRef o) c (r.toRefObs o) st.fst)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`EStep.toKStep`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 201 à 209. Texte source, preuve exclue :

```lean
/-- B1.3.8, B1.4.1.3: a step with results has, from the same configuration and with the same
label, a kernel step of the control infrastructure, to a configuration with the same state of the
interface. -/
theorem EStep.toKStep {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg') :
    ∃ cfg'', KStep P cfg l cfg'' ∧ cfg''.st = cfg'.st :=
```

Sortie de `#check @Ern.ControlFlow.EStep.toKStep` :

```text
@EStep.toKStep : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P R cfg l cfg' → ∃ cfg'', KStep P cfg l cfg'' ∧ cfg''.st = cfg'.st
```

Axiomes : `propext`.

**`KStep.toEStep`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 211 à 219. Texte source, preuve exclue :

```lean
/-- B1.3.8, B1.4.1.3: a kernel step of the control infrastructure has, from the same
configuration and with the same label, a step with results, whatever the result function, to a
configuration with the same state of the interface. -/
theorem KStep.toEStep (R : ResultFn I) {cfg cfg' : Config I} {l : StepLabel I}
    (h : KStep P cfg l cfg') : ∃ cfg'', EStep P R cfg l cfg'' ∧ cfg''.st = cfg'.st :=
```

Sortie de `#check @Ern.ControlFlow.KStep.toEStep` :

```text
@KStep.toEStep : ∀ {I : OpInterface} {P : RealParams I} (R : ResultFn I) {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → ∃ cfg'', EStep P R cfg l cfg'' ∧ cfg''.st = cfg'.st
```

Axiomes : `propext`.

**`noEStep_iff`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 221 à 232. Texte source, preuve exclue :

```lean
/-- A configuration has no step with results under a policy exactly when it has no step of the
control infrastructure under it (B1.2.5): the statements on configurations without a step
(`noStepOf_iff`, `noStep_cases`) apply to the step relation with results. -/
theorem noEStep_iff {pol : TrapPolicy} {cfg : Config I} :
    (∀ l cfg', ¬ EStepP P R pol cfg l cfg') ↔ cfg.NoStep P pol :=
```

Sortie de `#check @Ern.ControlFlow.noEStep_iff` :

```text
@noEStep_iff : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy} {cfg : Config I},
  (∀ (l : StepLabel I) (cfg' : Config I), ¬EStepP P R pol cfg l cfg') ↔ Config.NoStep P pol cfg
```

Axiomes : `propext`.

**`noEStepOf_iff`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 234 à 244. Texte source, preuve exclue :

```lean
/-- The same, for the steps of one context (B1.2.5). -/
theorem noEStepOf_iff {pol : TrapPolicy} {cfg : Config I} {c : Nat} :
    (∀ l cfg', StepLabel.ctx l = c → ¬ EStepP P R pol cfg l cfg') ↔
      ∀ l cfg', StepLabel.ctx l = c → ¬ Step P pol cfg l cfg' :=
```

Sortie de `#check @Ern.ControlFlow.noEStepOf_iff` :

```text
@noEStepOf_iff : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy} {cfg : Config I} {c : Nat},
  (∀ (l : StepLabel I) (cfg' : Config I), l.ctx = c → ¬EStepP P R pol cfg l cfg') ↔
    ∀ (l : StepLabel I) (cfg' : Config I), l.ctx = c → ¬Step P pol cfg l cfg'
```

Axiomes : `propext`.

**`resStep_m1`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 252 à 282. Texte source, preuve exclue :

```lean
/-- The control state after a step with the result `m1Result` is the control state `okStep` of the
control infrastructure. -/
theorem resStep_m1 {th : Thread I} {r : I.Req} {h : Option (Handler I)} (hh : th.head = .req r h)
    (c : Nat) (o : I.Obs r) (st st' : I.State) :
    th.resStep (m1Result I r c o st st') = th.okStep (I.obsVal r o) (I.newCtx st) :=
```

Sortie de `#check @Ern.ControlFlow.resStep_m1` :

```text
@resStep_m1 : ∀ {I : OpInterface} {th : Thread I} {r : I.Req} {h : Option (Handler I)},
  th.head = Head.req r h →
    ∀ (c : Nat) (o : I.Obs r) (st st' : I.State),
      th.resStep (m1Result I r c o st st') = th.okStep (I.obsVal r o) (I.newCtx st)
```

Axiomes : `propext`.

**`estep_iff_kstep`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 284 à 306. Texte source, preuve exclue :

```lean
/-- **B1.3.8, B1.4.1.3**: with the result function `m1Result`, the step relation with results is
the kernel step relation of the control infrastructure. Fragment: every interface. -/
theorem estep_iff_kstep {cfg cfg' : Config I} {l : StepLabel I} :
    EStep P (m1Result I) cfg l cfg' ↔ KStep P cfg l cfg' :=
```

Sortie de `#check @Ern.ControlFlow.estep_iff_kstep` :

```text
@estep_iff_kstep : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P (m1Result I) cfg l cfg' ↔ KStep P cfg l cfg'
```

Axiomes : `propext`.

**`rmw_no_common_request`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 113 à 134. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: the request of the reference instance that the step of an RMW projects onto
carries the value the step observes (C39). Two steps of one RMW request that observe different
values project onto different requests, and no configuration of the control infrastructure on the
reference instance has, for one context, a step for each: a context presents one request
(`kstep_same_req`). An enriched execution with an RMW therefore has no projection, configuration
by configuration, onto an execution of the control infrastructure on the reference instance.
Fragment: every RMW request, every pair of observations with different values. -/
theorem rmw_no_common_request {PM : RealParams (refInterface ks L)}
    {cfgM cfg₁ cfg₂ : Config (refInterface ks L)} {c w₁ w₂ a l : Nat} {ord : MemOrder}
    {f : Nat → Nat} (v v' : EObs ks K (.rmw a l ord f)) (hne : v.1 ≠ v'.1)
    (h₁ : KStep PM cfgM
      (.op c ((EReq.rmw a l ord f).toRef v) ((EReq.rmw a l ord f).toRefObs v) w₁) cfg₁)
    (h₂ : KStep PM cfgM
      (.op c ((EReq.rmw a l ord f).toRef v') ((EReq.rmw a l ord f).toRefObs v') w₂) cfg₂) :
    False :=
```

Sortie de `#check @Ern.ControlFlow.rmw_no_common_request` :

```text
@rmw_no_common_request : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {PM : RealParams (refInterface ks L)}
  {cfgM cfg₁ cfg₂ : Config (refInterface ks L)} {c w₁ w₂ a l : Nat} {ord : MemOrder} {f : Nat → Nat}
  (v v' : EObs ks K (EReq.rmw a l ord f)),
  v.val ≠ v'.val →
    KStep PM cfgM (StepLabel.op c ((EReq.rmw a l ord f).toRef v) ((EReq.rmw a l ord f).toRefObs v) w₁) cfg₁ →
      KStep PM cfgM (StepLabel.op c ((EReq.rmw a l ord f).toRef v') ((EReq.rmw a l ord f).toRefObs v') w₂) cfg₂ → False
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A2 — classes exhaustives et exclusives

- Source : énoncés 3 et 4 du jalon 1 ; Spec 1 §58, §66.3, §67.3.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : instance pour les classes de l'interface ; générique pour celles de la couche de
  contrôle, par un théorème du jalon 1.

`evalClasses` : exactement une des quatre classes, contrats de type compris. `contract_reject` :
une requête dont le contrat échoue est `reject`, n'a aucun pas réussi, n'est ni `fail` ni « non
activable ». Le rejet prime donc sur les deux autres ; les précédences internes à la référence
(`join`, `acquire`) sont héritées par `refClasses`. Les classes de la couche de contrôle,
réalisation comprise, sont celles de `RealParams.classes` du jalon 1, qui s'applique tel quel à
`evalInterface` (cité, section 6).

**`exactlyOne_guard`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 110 à 125. Texte source, preuve exclue :

```lean
/-- Exactly one of four classes, when a decidable guard is added to each: the classes with a
successor, `fail` and "not enabled" require the guard; `reject` also holds when the guard fails
(Spec 1 §58, §66.3, §67.3). -/
theorem exactlyOne_guard {p a b c d a' : Prop} [Decidable p] (ha : a' ↔ p ∧ a)
    (h : ExactlyOne4 a b c d) : ExactlyOne4 a' (p ∧ b) (¬ p ∨ c) (p ∧ d) :=
```

Sortie de `#check @Ern.ControlFlow.exactlyOne_guard` :

```text
@exactlyOne_guard : ∀ {p a b c d a' : Prop} [Decidable p],
  (a' ↔ p ∧ a) → ExactlyOne4 a b c d → ExactlyOne4 a' (p ∧ b) (¬p ∨ c) (p ∧ d)
```

Axiomes : aucun.

**`evalClasses`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 142 à 154. Texte source, preuve exclue :

```lean
/-- **B1.2.4 on the enriched instance**: for every request, context, observation and state, exactly
one of the four classes applies. A request whose type contract fails is of class `reject` and of
no other class (Spec 1 §58, §66.3, §67.3). Fragment: every state, every store, every contract. -/
theorem evalClasses (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (r : EReq) (c : Nat) (o : EObs ks K r) (st : EState) :
    ExactlyOne4 (∃ st', EvalStep ks L K T D r c o st st')
      (T.Permits r c st.1 st.2 ∧ refFail ks (r.toRef o) c st.1)
      (¬ T.Permits r c st.1 st.2 ∨ refReject ks L (r.toRef o) c (r.toRefObs o) st.1)
      (T.Permits r c st.1 st.2 ∧ refNotEnabled L (r.toRef o) c st.1) :=
```

Sortie de `#check @Ern.ControlFlow.evalClasses` :

```text
evalClasses : ∀ (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV) (r : EReq)
  (c : Nat) (o : EObs ks K r) (st : EState),
  ExactlyOne4 (∃ st', EvalStep ks L K T D r c o st st') (T.Permits r c st.fst st.snd ∧ refFail ks (r.toRef o) c st.fst)
    (¬T.Permits r c st.fst st.snd ∨ refReject ks L (r.toRef o) c (r.toRefObs o) st.fst)
    (T.Permits r c st.fst st.snd ∧ refNotEnabled L (r.toRef o) c st.fst)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`contract_reject`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 223 à 231. Texte source, preuve exclue :

```lean
/-- Spec 1 §58, §66.3, §67.3: a request whose type contract fails is of class `reject`: it has no
successful step, no `fail` and is not a legal wait. Fragment: every request, every state. -/
theorem contract_reject {r : EReq} {c : Nat} {o : EObs ks K r} {st : EState}
    (h : ¬ T.Permits r c st.1 st.2) :
    (evalInterface ks L K T D).reject r c o st ∧
    (¬ ∃ st', (evalInterface ks L K T D).step r c o st st') ∧
    ¬ (evalInterface ks L K T D).fail r c o st ∧
    ¬ (evalInterface ks L K T D).notEnabled r c o st :=
```

Sortie de `#check @Ern.ControlFlow.contract_reject` :

```text
@contract_reject : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : EObs ks K r} {st : EState},
  ¬T.Permits r c st.fst st.snd →
    (evalInterface ks L K T D).reject r c o st ∧
      (¬∃ st', (evalInterface ks L K T D).step r c o st st') ∧
        ¬(evalInterface ks L K T D).fail r c o st ∧ ¬(evalInterface ks L K T D).notEnabled r c o st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A3 — attente légale et statut de tête

- Source : premières phrases des énoncés 5 et 7 du jalon 1.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : générique.

`elegalWait_no_step` : un contexte en attente légale n'a pas de pas enrichi. Le statut de tête est
`head_status` du jalon 1, qui porte sur l'état de contrôle seul et ne lit pas la relation de pas :
cité, non reprouvé (section 6).

**`elegalWait_no_step`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 356 à 360. Texte source, preuve exclue :

```lean
/-- B1.3.1: a context that waits legally has no step with results. -/
theorem elegalWait_no_step {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg')
    (hw : cfg.LegalWait l.ctx) : False :=
```

Sortie de `#check @Ern.ControlFlow.elegalWait_no_step` :

```text
@elegalWait_no_step : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P R cfg l cfg' → cfg.LegalWait l.ctx → False
```

Axiomes : `propext`.

**`ependingReject_no_step`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 362 à 366. Texte source, preuve exclue :

```lean
/-- B1.2.5: a context whose pending request is of class `reject` has no step with results. -/
theorem ependingReject_no_step {cfg cfg' : Config I} {l : StepLabel I}
    (h : EStep P R cfg l cfg') (hw : cfg.PendingReject l.ctx) : False :=
```

Sortie de `#check @Ern.ControlFlow.ependingReject_no_step` :

```text
@ependingReject_no_step : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I}
  {l : StepLabel I}, EStep P R cfg l cfg' → cfg.PendingReject l.ctx → False
```

Axiomes : `propext`.


#### A4 — les deux contre-exemples du jalon 1

- Source : rapport du jalon 1, §4 et §7.
- Attendu : contre-exemples conservés.
- Obtenu : **conservés**.
- Nature : deux interfaces de contre-exemple du jalon 1, toute fonction de résultat ; exécutions
  concrètes.

`exitFails_counterexample_res` : sans `OpInterface.Regular`, la configuration `exitFailsCfg` n'a
aucun pas enrichi et n'est dans aucune des situations d'une configuration sans pas.
`staleIdentity_counterexample_res` : sans fraîcheur de l'identité créée, le pas d'un autre
contexte change l'état de contrôle d'un contexte.

**`exitFails_counterexample_res`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.exitFails_counterexample_res` :

```text
exitFails_counterexample_res : ∀ (R : ResultFn exitFails) (pol : TrapPolicy),
  exitFailsCfg.Scoped ∧
    (∀ (l : StepLabel exitFails) (cfg' : Config exitFails), ¬EStepP (noRealFail exitFails) R pol exitFailsCfg l cfg') ∧
      ¬exitFailsCfg.Finished 0 ∧
        ¬exitFailsCfg.Trapped 0 ∧
          ¬exitFailsCfg.PendingReject 0 ∧ ¬exitFailsCfg.LegalWait 0 ∧ ¬pol.Halts exitFailsCfg ∧ ¬exitFails.Regular
```

Axiomes : `propext`.

**`staleIdentity_counterexample_res`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.staleIdentity_counterexample_res` :

```text
staleIdentity_counterexample_res : ∀ (R : ResultFn staleIdentity),
  ∃ cfg',
    EStep (noRealFail staleIdentity) R staleCfg (StepLabel.op 1 ReqKind.create () 0) cfg' ∧
      staleCfg.thr 0 = some staleThread ∧ cfg'.thr 0 ≠ some staleThread
```

Axiomes : `propext`.


#### A5 — `exitFrame` et `terminate` sans `fail`

- Source : IF-03 ; énoncé 14 du jalon 1 ; Spec 1 §58, §73 ; C7.
- Attendu : prouvé, instance.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : instance, tous paramètres de réalisation.

**`exit_finish_noFail`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 233 à 247. Texte source, preuve exclue :

```lean
/-- Spec 1 §73; C7 (B1.3.4): on the enriched instance, `exitFrame` and `terminate` are never of
class `fail` in the control layer, whatever the realization parameters: they have no `fail` of the
interface and are not realization-fallible. Fragment: every state, every realization
parameters. -/
theorem exit_finish_noFail (P : RealParams (evalInterface ks L K T D)) (c : Nat) (st : EState) :
    (∀ o, ¬ P.Fail (.kernel .exit ()) c o st) ∧ ∀ o, ¬ P.Fail .terminate c o st :=
```

Sortie de `#check @Ern.ControlFlow.exit_finish_noFail` :

```text
@exit_finish_noFail : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV}
  (P : RealParams (evalInterface ks L K T D)) (c : Nat) (st : EState),
  (∀ (o : (evalInterface ks L K T D).Obs (EReq.kernel KernelOp.exit ())),
      ¬P.Fail (EReq.kernel KernelOp.exit ()) c o st) ∧
    ∀ (o : (evalInterface ks L K T D).Obs EReq.terminate), ¬P.Fail EReq.terminate c o st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`evalInterface_regular`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 208 à 221. Texte source, preuve exclue :

```lean
/-- The enriched instance satisfies the further conditions `OpInterface.Regular` when every type
of the contract is inhabited (B1.4.7): every request then has an observation; enabledness does not
read the observation (C8, C16); `exitFrame` and `terminate` have no `fail` (Spec 1 §58, §73;
C7). -/
theorem evalInterface_regular (ks : KShared) (L : MutexLayout) {K : TyContract}
    (hK : K.Inhabited) (T : TypeContracts) (D : DeferredV) :
    (evalInterface ks L K T D).Regular where
```

Sortie de `#check @Ern.ControlFlow.evalInterface_regular` :

```text
evalInterface_regular : ∀ (ks : KShared) (L : MutexLayout) {K : TyContract},
  K.Inhabited → ∀ (T : TypeContracts) (D : DeferredV), (evalInterface ks L K T D).Regular
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A6 — localité des pas et identité fraîche

- Source : B1.4.1.1 ; IF-04 ; énoncé 5 du jalon 1 ; C4.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : `estep_other` générique, sous la prémisse de fraîcheur ; le reste instance.

`estep_other` porte la prémisse que l'identité créée n'est pas celle du contexte considéré ;
`staleIdentity_counterexample_res` (A4) montre qu'elle est nécessaire. Sur l'instance enrichie
elle est acquise par l'invariant `ECtxInv`, vrai de toute configuration d'une pré-exécution
(`epreExec_ectxInv`) : `estep_other_ref`. `create_fresh` : la création donne l'identité `|C|`,
sans état de contrôle avant, avec un après.

**`estep_other`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 381 à 402. Texte source, preuve exclue :

```lean
/-- **B1.4.1.1**: a step with results of another context changes neither the control state nor the
environment of a context, unless the step creates a context to which the interface gives the
identity of that context. Fragment: every interface, every result function; the statement does not
read the policy. -/
theorem estep_other {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg') {d : Nat}
    (hd : d ≠ l.ctx)
    (hfresh : ∀ c r (o : I.Obs r) w, l = .op c r o w → I.kind r = .create → I.newCtx cfg.st ≠ d) :
    cfg'.thr d = cfg.thr d :=
```

Sortie de `#check @Ern.ControlFlow.estep_other` :

```text
@estep_other : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P R cfg l cfg' →
    ∀ {d : Nat},
      d ≠ l.ctx →
        (∀ (c : Nat) (r : I.Req) (o : I.Obs r) (w : Nat),
            l = StepLabel.op c r o w → I.kind r = ReqKind.create → I.newCtx cfg.st ≠ d) →
          cfg'.thr d = cfg.thr d
```

Axiomes : `propext`.

**`ECtxInv`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 138 à 144. Déclaration entière :

```lean
/-- The correspondence between control states and `S_C` (B1.1.3) on the enriched instance: the
contexts that have a control state are those of the context list; the entered `frame`s of a live
context are the frames of its local stack other than its initial frame. -/
structure ECtxInv (cfg : Config (evalInterface ks L K T D)) : Prop where
  ctxs : ∀ c, (cfg.thr c).isSome = true ↔ c < cfg.st.1.1.C.length
  frames : ∀ c th, cfg.thr c = some th → cfg.st.1.1.Live c →
    openFrames th.kont + 1 = (cfg.st.1.1.stk c).length
```

Sortie de `#check @Ern.ControlFlow.ECtxInv` :

```text
@ECtxInv : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} → {T : TypeContracts} → {D : DeferredV} → Config (evalInterface ks L K T D) → Prop
```

**`ectxInv_init`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 146 à 165. Texte source, preuve exclue :

```lean
/-- The initial configuration satisfies `ECtxInv` (Spec 1 §47; C3). -/
theorem ectxInv_init (statics : Statics) (V₀ : VStore) (p : Prog (evalInterface ks L K T D)) :
    ECtxInv (evalInit ks L K T D statics V₀ p) where
```

Sortie de `#check @Ern.ControlFlow.ectxInv_init` :

```text
@ectxInv_init : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  (statics : Statics) (V₀ : VStore) (p : Prog (evalInterface ks L K T D)), ECtxInv (evalInit ks L K T D statics V₀ p)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`estep_ectxInv`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 196 à 280. Texte source, preuve exclue :

```lean
/-- B1.1.3; C4: every step with results on the enriched instance keeps `ECtxInv`. In particular a
context creation gives the created context an identity that no control state has: the length of
the context list. -/
theorem estep_ectxInv {cfg cfg' : Config (evalInterface ks L K T D)}
    {l : StepLabel (evalInterface ks L K T D)} (h : EStep P R cfg l cfg') (hi : ECtxInv cfg) :
    ECtxInv cfg' :=
```

Sortie de `#check @Ern.ControlFlow.estep_ectxInv` :

```text
@estep_ectxInv : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)}
  {cfg cfg' : Config (evalInterface ks L K T D)} {l : StepLabel (evalInterface ks L K T D)},
  EStep P R cfg l cfg' → ECtxInv cfg → ECtxInv cfg'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`epreExec_ectxInv`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 290 à 300. Texte source, preuve exclue :

```lean
/-- **B1.1.3**: in every configuration of an enriched pre-execution, the contexts that have a
control state are exactly those of `S_C`, and the number of entered `frame`s of a live context is
the height of its local stack minus one. No scope model is assumed. Fragment: enriched
pre-executions, every realization parameters, every result function, both readings of the scope
of a trap. -/
theorem epreExec_ectxInv {pol : TrapPolicy} {statics : Statics} {V₀ : VStore}
    {p : Prog (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    {cfg : Config (evalInterface ks L K T D)} (h : EPreExec P R pol statics V₀ p tr cfg) :
    ECtxInv cfg :=
```

Sortie de `#check @Ern.ControlFlow.epreExec_ectxInv` :

```text
@epreExec_ectxInv : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {statics : Statics} {V₀ : VStore} {p : Prog (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
  {cfg : Config (evalInterface ks L K T D)}, EPreExec P R pol statics V₀ p tr cfg → ECtxInv cfg
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`estep_other_ref`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 304 à 314. Texte source, preuve exclue :

```lean
/-- **B1.4.1.1 on the enriched instance**: in a configuration satisfying `ECtxInv`, hence in every
configuration of an enriched pre-execution, a step of another context changes neither the control
state nor the environment of a context: the identity of a created context is not that of an
existing one (C4). Fragment: the enriched instance, every realization parameters, every result
function; the statement does not read the policy. -/
theorem estep_other_ref {cfg cfg' : Config (evalInterface ks L K T D)}
    {l : StepLabel (evalInterface ks L K T D)} (h : EStep P R cfg l cfg') (hi : ECtxInv cfg)
    {d : Nat} {th : Thread (evalInterface ks L K T D)} (hth : cfg.thr d = some th)
    (hd : d ≠ l.ctx) : cfg'.thr d = some th :=
```

Sortie de `#check @Ern.ControlFlow.estep_other_ref` :

```text
@estep_other_ref : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)}
  {cfg cfg' : Config (evalInterface ks L K T D)} {l : StepLabel (evalInterface ks L K T D)},
  EStep P R cfg l cfg' →
    ECtxInv cfg →
      ∀ {d : Nat} {th : Thread (evalInterface ks L K T D)}, cfg.thr d = some th → d ≠ l.ctx → cfg'.thr d = some th
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`create_fresh`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 316 à 333. Texte source, preuve exclue :

```lean
/-- **C4 on the enriched instance**: the successful step of a context creation gives the created
context the identity `|C|` of the source state: no context has a control state under it before
the step, and it has one after. Fragment: configurations satisfying `ECtxInv`. -/
theorem create_fresh {cfg cfg' : Config (evalInterface ks L K T D)} {c w : Nat} {r : EReq}
    {o : EObs ks K r} (h : EStep P R cfg (.op c r o w) cfg') (hi : ECtxInv cfg)
    (hk : eKind r = .create) :
    cfg.thr cfg.st.1.1.C.length = none ∧ (cfg'.thr cfg.st.1.1.C.length).isSome = true :=
```

Sortie de `#check @Ern.ControlFlow.create_fresh` :

```text
@create_fresh : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)}
  {cfg cfg' : Config (evalInterface ks L K T D)} {c w : Nat} {r : EReq} {o : EObs ks K r},
  EStep P R cfg (StepLabel.op c r o w) cfg' →
    ECtxInv cfg →
      eKind r = ReqKind.create →
        cfg.thr cfg.st.fst.fst.C.length = none ∧ (cfg'.thr cfg.st.fst.fst.C.length).isSome = true
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A7 — `trap` et arrêt global

- Source : énoncés 10 et 11 du jalon 1 ; B1.2.8 ; C7.
- Attendu : prouvé, les deux politiques.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : `etrapped_no_step`, `eglobalStop_no_step`, `erun_globalStop`, `elocalStop_step_iff`
  génériques ; `etrapped_stays` instance, toute politique.

Sous `globalStop`, une exécution depuis une configuration où un contexte est en `trap` est vide
et la configuration est inchangée, composantes locales comprises (`erun_globalStop`).

**`etrapped_no_step`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 350 à 354. Texte source, preuve exclue :

```lean
/-- B1.2.8: a trapped context has no step with results. -/
theorem etrapped_no_step {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg')
    (ht : cfg.Trapped l.ctx) : False :=
```

Sortie de `#check @Ern.ControlFlow.etrapped_no_step` :

```text
@etrapped_no_step : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P R cfg l cfg' → cfg.Trapped l.ctx → False
```

Axiomes : `propext`.

**`etrapped_stays`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 353 à 386. Texte source, preuve exclue :

```lean
/-- B1.2.8; C7: along a run with results from a configuration satisfying `ECtxInv` in which
context `d` has trapped, `d` takes no step, keeps its control state, and keeps its lifecycle state
in `S_C` (`lstep_life`): only `terminate` requested by `d` would change it. Fragment: the enriched
instance, every result function, both readings of the scope of a trap. -/
theorem etrapped_stays {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') (hi : ECtxInv cfg) {d : Nat}
    {th : Thread (evalInterface ks L K T D)} (hth : cfg.thr d = some th)
    (ht : th.trapped = true) :
    (∀ x ∈ tr, x.1.ctx ≠ d) ∧ cfg'.thr d = some th ∧
      lifeOf cfg'.st.1.1 d = lifeOf cfg.st.1.1 d :=
```

Sortie de `#check @Ern.ControlFlow.etrapped_stays` :

```text
@etrapped_stays : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))},
  ERun P R pol cfg tr cfg' →
    ECtxInv cfg →
      ∀ {d : Nat} {th : Thread (evalInterface ks L K T D)},
        cfg.thr d = some th →
          th.trapped = true →
            (∀ (x : StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)), x ∈ tr → x.fst.ctx ≠ d) ∧
              cfg'.thr d = some th ∧ lifeOf cfg'.st.fst.fst d = lifeOf cfg.st.fst.fst d
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`eglobalStop_no_step`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 368 à 372. Texte source, preuve exclue :

```lean
/-- B1.2.8: under the reading `globalStop`, no context has a step with results once a context has
trapped; the configuration, hence every local component, is then unchanged. -/
theorem eglobalStop_no_step {cfg cfg' : Config I} {l : StepLabel I} (ht : cfg.SomeTrapped) :
    ¬ EStepP P R .globalStop cfg l cfg' :=
```

Sortie de `#check @Ern.ControlFlow.eglobalStop_no_step` :

```text
@eglobalStop_no_step : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  cfg.SomeTrapped → ¬EStepP P R TrapPolicy.globalStop cfg l cfg'
```

Axiomes : `propext`.

**`erun_globalStop`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 50 à 58. Texte source, preuve exclue :

```lean
/-- B1.2.8: under the reading `globalStop`, a run with results from a configuration with a trapped
context is empty: no context progresses, and every component of the configuration is unchanged.
Fragment: every interface. -/
theorem erun_globalStop {I : OpInterface} {P : RealParams I} {R : ResultFn I}
    {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)}
    (h : ERun P R .globalStop cfg tr cfg') (ht : cfg.SomeTrapped) : tr = [] ∧ cfg' = cfg :=
```

Sortie de `#check @Ern.ControlFlow.erun_globalStop` :

```text
@erun_globalStop : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I}
  {tr : List (StepLabel I × Config I)},
  ERun P R TrapPolicy.globalStop cfg tr cfg' → cfg.SomeTrapped → tr = [] ∧ cfg' = cfg
```

Axiomes : `propext`.

**`elocalStop_step_iff`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 374 à 377. Texte source, preuve exclue :

```lean
/-- B1.2.8: under the reading `localStop`, the steps with results are those of `EStep`. -/
theorem elocalStop_step_iff {cfg cfg' : Config I} {l : StepLabel I} :
    EStepP P R .localStop cfg l cfg' ↔ EStep P R cfg l cfg' :=
```

Sortie de `#check @Ern.ControlFlow.elocalStop_step_iff` :

```text
@elocalStop_step_iff : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStepP P R TrapPolicy.localStop cfg l cfg' ↔ EStep P R cfg l cfg'
```

Axiomes : `propext`.


### J2-T01 — localité

#### A8 — même `q_c`, même requête

- Source : P01.1.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : générique. Les deux configurations peuvent différer par tout le reste : états,
  magasins, autres contextes.

**`fronts_congr`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 34 à 39. Texte source, preuve exclue :

```lean
/-- **B1.4.1.5**: the request a context presents is determined by its control state: two contexts
with the same control state, in any two configurations, whatever their states, their logical
stores and their other contexts, are in front of the same requests. Fragment: every interface. -/
theorem fronts_congr {I : OpInterface} {cfg₁ cfg₂ : Config I} {c₁ c₂ : Nat}
    (h : cfg₁.thr c₁ = cfg₂.thr c₂) (r : I.Req) : cfg₁.Fronts c₁ r ↔ cfg₂.Fronts c₂ r :=
```

Sortie de `#check @Ern.ControlFlow.fronts_congr` :

```text
@fronts_congr : ∀ {I : OpInterface} {cfg₁ cfg₂ : Config I} {c₁ c₂ : Nat},
  cfg₁.thr c₁ = cfg₂.thr c₂ → ∀ (r : I.Req), cfg₁.Fronts c₁ r ↔ cfg₂.Fronts c₂ r
```

Axiomes : aucun.

**`fronts_unique`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 41 à 48. Texte source, preuve exclue :

```lean
/-- B1.4.1.5: a context is in front of at most one request. Fragment: every interface. -/
theorem fronts_unique {I : OpInterface} {cfg : Config I} {c : Nat} {r r' : I.Req}
    (h : cfg.Fronts c r) (h' : cfg.Fronts c r') : r = r' :=
```

Sortie de `#check @Ern.ControlFlow.fronts_unique` :

```text
@fronts_unique : ∀ {I : OpInterface} {cfg : Config I} {c : Nat} {r r' : I.Req},
  cfg.Fronts c r → cfg.Fronts c r' → r = r'
```

Axiomes : aucun.


#### A9 — la classe ne dépend pas de `V`

- Source : B1.4.1.3 ; E8.
- Attendu : à éprouver.
- Obtenu : **prouvé pour le fragment ; dépendance montrée pour un contrat qui lit `V`**.
- Nature : instance. `class_store_free` vaut pour tout contrat qui satisfait
  `TypeContracts.StoreFree`.

Aucun contrat du fragment ne lit `V` (`fragContracts_storeFree`) : les quatre classes de
l'interface sont alors indépendantes de `V` (`class_store_free`), et celles de la couche de
contrôle aussi quand la disponibilité d'une réalisation ne lit pas `V` (`ctlClass_store_free` ;
l'hypothèse est habitée par `witness_avail_store_free`).

L'hypothèse `StoreFree` est nécessaire : `witness_class_reads_store`. Sous `storeContracts`, qui
demande à toute feuille non `Atomic` lue d'avoir un contenu, la lecture de la feuille 5 depuis le
même état hérité est `ok` avec un magasin qui a un contenu et `reject` avec le magasin vide. Le
contrat est gardé tel quel ; rien n'est retiré ni affaibli.

**`permits_storeFree`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 94 à 104. Texte source, preuve exclue :

```lean
/-- Under contracts that do not read the logical store, what a contract permits does not depend
on the store. -/
theorem permits_storeFree (hT : T.StoreFree) (r : EReq) (c : Nat) (s : RefState)
    (V V' : VStore) : T.Permits r c s V ↔ T.Permits r c s V' :=
```

Sortie de `#check @Ern.ControlFlow.permits_storeFree` :

```text
@permits_storeFree : ∀ {T : TypeContracts},
  T.StoreFree → ∀ (r : EReq) (c : Nat) (s : RefState) (V V' : VStore), T.Permits r c s V ↔ T.Permits r c s V'
```

Axiomes : `propext`.

**`fragContracts_storeFree`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 89 à 92. Texte source, preuve exclue :

```lean
/-- The type contracts of the fragment do not read the logical store. -/
theorem fragContracts_storeFree (ks : KShared) (K : TyContract) :
    (fragContracts ks K).StoreFree :=
```

Sortie de `#check @Ern.ControlFlow.fragContracts_storeFree` :

```text
fragContracts_storeFree : ∀ (ks : KShared) (K : TyContract), (fragContracts ks K).StoreFree
```

Axiomes : aucun.

**`class_store_free`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 106 à 131. Texte source, preuve exclue :

```lean
/-- **B1.4.1.1**: at a fixed request, context, observation, inherited state and contracts, the
class of a request does not depend on the logical store, when the type contracts do not read it
(`TypeContracts.StoreFree`), which holds for the contracts of the fragment
(`fragContracts_storeFree`). Fragment: the enriched instance, the four classes of the interface. -/
theorem class_store_free (hT : T.StoreFree) (r : EReq) (c : Nat) (o : EObs ks K r)
    (s : RefState) (V V' : VStore) :
    ((∃ st', (evalInterface ks L K T D).step r c o (s, V) st') ↔
      ∃ st', (evalInterface ks L K T D).step r c o (s, V') st') ∧
    ((evalInterface ks L K T D).fail r c o (s, V) ↔
      (evalInterface ks L K T D).fail r c o (s, V')) ∧
    ((evalInterface ks L K T D).reject r c o (s, V) ↔
      (evalInterface ks L K T D).reject r c o (s, V')) ∧
    ((evalInterface ks L K T D).notEnabled r c o (s, V) ↔
      (evalInterface ks L K T D).notEnabled r c o (s, V')) :=
```

Sortie de `#check @Ern.ControlFlow.class_store_free` :

```text
@class_store_free : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV},
  T.StoreFree →
    ∀ (r : EReq) (c : Nat) (o : EObs ks K r) (s : RefState) (V V' : VStore),
      ((∃ st', (evalInterface ks L K T D).step r c o (s, V) st') ↔
          ∃ st', (evalInterface ks L K T D).step r c o (s, V') st') ∧
        ((evalInterface ks L K T D).fail r c o (s, V) ↔ (evalInterface ks L K T D).fail r c o (s, V')) ∧
          ((evalInterface ks L K T D).reject r c o (s, V) ↔ (evalInterface ks L K T D).reject r c o (s, V')) ∧
            ((evalInterface ks L K T D).notEnabled r c o (s, V) ↔ (evalInterface ks L K T D).notEnabled r c o (s, V'))
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ctlClass_store_free`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 133 à 143. Texte source, preuve exclue :

```lean
/-- B1.4.1.1, B1.3.5: the same for the classes of the control layer, when the availability of a
realization does not read the logical store either. -/
theorem ctlClass_store_free (hT : T.StoreFree) {P : RealParams (evalInterface ks L K T D)}
    (hP : ∀ r c s V V', P.avail r c (s, V) ↔ P.avail r c (s, V')) (r : EReq) (c : Nat)
    (o : EObs ks K r) (s : RefState) (V V' : VStore) :
    (P.Ok r c o (s, V) ↔ P.Ok r c o (s, V')) ∧ (P.Fail r c o (s, V) ↔ P.Fail r c o (s, V')) :=
```

Sortie de `#check @Ern.ControlFlow.ctlClass_store_free` :

```text
@ctlClass_store_free : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV},
  T.StoreFree →
    ∀ {P : RealParams (evalInterface ks L K T D)},
      (∀ (r : (evalInterface ks L K T D).Req) (c : Nat) (s : RefState) (V V' : VStore),
          P.avail r c (s, V) ↔ P.avail r c (s, V')) →
        ∀ (r : EReq) (c : Nat) (o : EObs ks K r) (s : RefState) (V V' : VStore),
          (P.Ok r c o (s, V) ↔ P.Ok r c o (s, V')) ∧ (P.Fail r c o (s, V) ↔ P.Fail r c o (s, V'))
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`witness_class_reads_store`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_class_reads_store` :

```text
witness_class_reads_store : ∀ (D : DeferredV) (o : EObs kAtomic wK (EReq.kernel (KernelOp.read 0 [5]) ())),
  ¬(storeContracts kAtomic).StoreFree ∧
    (∃ st',
        EvalStep kAtomic mutexLayout wK (storeContracts kAtomic) D (EReq.kernel (KernelOp.read 0 [5]) ()) 0 o
          ((v0, [], []), fun x => some 0) st') ∧
      (evalInterface kAtomic mutexLayout wK (storeContracts kAtomic) D).reject (EReq.kernel (KernelOp.read 0 [5]) ()) 0
          o ((v0, [], []), fun x => none) ∧
        ¬∃ st',
            EvalStep kAtomic mutexLayout wK (storeContracts kAtomic) D (EReq.kernel (KernelOp.read 0 [5]) ()) 0 o
              ((v0, [], []), fun x => none) st'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_avail_store_free`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_avail_store_free` :

```text
witness_avail_store_free : ∀ (D : DeferredV) (r : EReq) (c : Nat) (s : RefState) (V V' : VStore),
  (noRealFail (wI D)).avail r c (s, V) ↔ (noRealFail (wI D)).avail r c (s, V')
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A10 — pas de contrôle pur

- Source : P01.8.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : générique.

`estep_ctl` : le pas remplace l'état de contrôle de `c` par `Thread.ctlStep` de cet état, garde
l'état de l'interface — donc `S_C`, `L` et `V` sur l'instance enrichie — et l'état de contrôle de
tout autre contexte.

**`estep_ctl_state`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 330 à 336. Texte source, preuve exclue :

```lean
/-- B1.3.4, B1.3.8: a step that is not an operation step leaves the state of the interface
unchanged. -/
theorem estep_ctl_state {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg')
    (hl : ¬ l.IsOp) : cfg'.st = cfg.st :=
```

Sortie de `#check @Ern.ControlFlow.estep_ctl_state` :

```text
@estep_ctl_state : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P R cfg l cfg' → ¬l.IsOp → cfg'.st = cfg.st
```

Axiomes : `propext`.

**`estep_ctl`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 338 à 348. Texte source, preuve exclue :

```lean
/-- **B1.4.1.5**: a pure control step of context `c` is a function of the control state of `c`: it
replaces it by `Thread.ctlStep` of it, keeps the state of the interface, hence the inherited state
and the logical store, and keeps the control state of every other context. Fragment: every
interface. -/
theorem estep_ctl {cfg cfg' : Config I} {c : Nat} (h : EStep P R cfg (.ctl c) cfg') :
    ∃ th, cfg.thr c = some th ∧ cfg' = cfg.setThr c th.ctlStep ∧ cfg'.st = cfg.st ∧
      ∀ d, d ≠ c → cfg'.thr d = cfg.thr d :=
```

Sortie de `#check @Ern.ControlFlow.estep_ctl` :

```text
@estep_ctl : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {c : Nat},
  EStep P R cfg (StepLabel.ctl c) cfg' →
    ∃ th,
      cfg.thr c = some th ∧
        cfg' = cfg.setThr c th.ctlStep ∧ cfg'.st = cfg.st ∧ ∀ (d : Nat), d ≠ c → cfg'.thr d = cfg.thr d
```

Axiomes : `propext`.


#### A11 — requête stable pendant l'attente

- Source : B1.4.1.1.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : instance, toute politique, depuis toute configuration satisfaisant `ECtxInv`. La part
  « même `q_c`, même requête » est générique (A8).

**`erun_other_ref`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 335 à 349. Texte source, preuve exclue :

```lean
/-- **B1.4.1.1**: along a run with results from a configuration satisfying `ECtxInv`, a context
that takes no step keeps its control state, whatever the other contexts do; hence it stays in front
of the same request, while the class of this request may change. Fragment: the enriched instance,
both readings of the scope of a trap. -/
theorem erun_other_ref {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') (hi : ECtxInv cfg) {d : Nat}
    {th : Thread (evalInterface ks L K T D)} (hth : cfg.thr d = some th)
    (hno : ∀ x ∈ tr, x.1.ctx ≠ d) : cfg'.thr d = some th :=
```

Sortie de `#check @Ern.ControlFlow.erun_other_ref` :

```text
@erun_other_ref : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))},
  ERun P R pol cfg tr cfg' →
    ECtxInv cfg →
      ∀ {d : Nat} {th : Thread (evalInterface ks L K T D)},
        cfg.thr d = some th →
          (∀ (x : StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)), x ∈ tr → x.fst.ctx ≠ d) →
            cfg'.thr d = some th
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`erun_same_request`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 62 à 72. Texte source, preuve exclue :

```lean
/-- **B1.4.1.1**: along a run with results from a configuration satisfying `ECtxInv`, a context
that takes no step stays in front of the same request, whatever the other contexts do. Fragment:
the enriched instance, every result function, both readings of the scope of a trap. -/
theorem erun_same_request {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') (hi : ECtxInv cfg) {d : Nat}
    {th : Thread (evalInterface ks L K T D)} (hth : cfg.thr d = some th)
    (hno : ∀ x ∈ tr, x.1.ctx ≠ d) (r : EReq) : cfg.Fronts d r ↔ cfg'.Fronts d r :=
```

Sortie de `#check @Ern.ControlFlow.erun_same_request` :

```text
@erun_same_request : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))},
  ERun P R pol cfg tr cfg' →
    ECtxInv cfg →
      ∀ {d : Nat} {th : Thread (evalInterface ks L K T D)},
        cfg.thr d = some th →
          (∀ (x : StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)), x ∈ tr → x.fst.ctx ≠ d) →
            ∀ (r : EReq), cfg.Fronts d r ↔ cfg'.Fronts d r
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A12 — la classe change pendant l'attente

- Source : B1.4.1.1 ; C8.
- Attendu : témoin.
- Obtenu : **témoin** `witness_wait_class`.
- Nature : exécution concrète, les deux politiques, tout `D`.

Le créateur est devant `join(1)`, l'identité rendue par son `spawn`. Tant que le contexte 1 est
vivant la requête est légale et non activable ; après les seuls pas du contexte 1, qui termine, la
même requête a un pas réussi.

**`witness_wait_class`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_wait_class` :

```text
witness_wait_class : ∀ (D : DeferredV) (pol : TrapPolicy),
  wOk D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D ++ [emv D 0]) pol = true ∧
    (wFinal D (WJoin.prog D) (WJoin.toJoin D) pol).Fronts 0 (EReq.join 1) ∧
      (wFinal D (WJoin.prog D) (WJoin.toJoin D) pol).LegalWait 0 ∧
        (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).Fronts 0 (EReq.join 1) ∧
          (∃ st',
              EvalStep kAtomic mutexLayout wK wT D (EReq.join 1) 0 ()
                (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).st st') ∧
            ¬(wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).LegalWait 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


### J2-T02 — interface

#### A13 — la classe ne dépend pas de l'observation

- Source : IF-01.
- Attendu : prouvé, instance.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : instance, toute requête, tout contexte, tout état, tous contrats.

`eclass_obs` : chaque classe vaut pour une observation du domaine exactement quand elle vaut pour
toute autre. C'est l'écart (i) refermé : la valeur observée d'un RMW n'est plus dans la requête,
et ses préconditions ne la lisent pas (`rmw_pre_obs`).

**`refNotEnabled_toRef`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 198 à 206. Texte source, preuve exclue :

```lean
/-- The class "not enabled" of the reference machine does not read the observation of the step
(C8, C16). -/
theorem refNotEnabled_toRef {r : EReq} {c : Nat} (o o' : EObs ks K r) {s : RefState}
    (h : refNotEnabled L (r.toRef o) c s) : refNotEnabled L (r.toRef o') c s :=
```

Sortie de `#check @Ern.ControlFlow.refNotEnabled_toRef` :

```text
@refNotEnabled_toRef : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {r : EReq} {c : Nat} (o o' : EObs ks K r)
  {s : RefState}, refNotEnabled L (r.toRef o) c s → refNotEnabled L (r.toRef o') c s
```

Axiomes : `propext`, `Quot.sound`.

**`refFail_toRef`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 265 à 269. Texte source, preuve exclue :

```lean
/-- B1.4.1.2: the class `fail` of the reference instance does not read the observation of an
enriched request. -/
theorem refFail_toRef {r : EReq} {c : Nat} (o o' : EObs ks K r) {s : RefState}
    (h : refFail ks (r.toRef o) c s) : refFail ks (r.toRef o') c s :=
```

Sortie de `#check @Ern.ControlFlow.refFail_toRef` :

```text
@refFail_toRef : ∀ {ks : KShared} {K : TyContract} {r : EReq} {c : Nat} (o o' : EObs ks K r) {s : RefState},
  refFail ks (r.toRef o) c s → refFail ks (r.toRef o') c s
```

Axiomes : `propext`, `Quot.sound`.

**`rmw_pre_obs`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 151 à 160. Texte source, preuve exclue :

```lean
/-- C39: the preconditions of an RMW do not read the value it observes. -/
theorem rmw_pre_obs {s : SC} {c a : Nat} {region : List Nat} {ord : Option MemOrder} (v v' : Nat)
    (h : WriteSharedCPre ks s c a region ord (.rmw v)) :
    WriteSharedCPre ks s c a region ord (.rmw v') :=
```

Sortie de `#check @Ern.ControlFlow.rmw_pre_obs` :

```text
@rmw_pre_obs : ∀ {ks : KShared} {s : SC} {c a : Nat} {region : List Nat} {ord : Option MemOrder} (v v' : Nat),
  WriteSharedCPre ks s c a region ord (WriteKind.rmw v) → WriteSharedCPre ks s c a region ord (WriteKind.rmw v')
```

Axiomes : `propext`, `Quot.sound`.

**`ref_step_obs`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 219 à 229. Texte source, preuve exclue :

```lean
/-- B1.2.4 on the reference instance: the existence of a successful step does not depend on the
observation supplied (`refReject_obs`): the observed value of a `readShared` is not read (C37),
and the two branches of a compare-and-exchange succeed together (C39). -/
theorem ref_step_obs {r : RefReq} {c : Nat} (o o' : RefObs r) {s : RefState}
    (h : ∃ s', LStep ks L (refLabel r c o) s s') : ∃ s', LStep ks L (refLabel r c o') s s' :=
```

Sortie de `#check @Ern.ControlFlow.ref_step_obs` :

```text
@ref_step_obs : ∀ {ks : KShared} {L : MutexLayout} {r : RefReq} {c : Nat} (o o' : RefObs r) {s : RefState},
  (∃ s', LStep ks L (refLabel r c o) s s') → ∃ s', LStep ks L (refLabel r c o') s s'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`lstep_obs`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 231 à 247. Texte source, preuve exclue :

```lean
/-- **B1.4.1.2**: on the enriched instance, the existence of an inherited transition for a request
does not depend on the observation: the value an RMW observes is not read by its preconditions
(C39), nor the value of a `readShared` (C37), and the two branches of a compare-and-exchange have
a transition together (C39). Fragment: every request, every pair of observations. -/
theorem lstep_obs (r : EReq) (c : Nat) (o o' : EObs ks K r) {s : RefState}
    (h : ∃ s', LStep ks L (eLabel r c o) s s') : ∃ s', LStep ks L (eLabel r c o') s s' :=
```

Sortie de `#check @Ern.ControlFlow.lstep_obs` :

```text
@lstep_obs : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} (r : EReq) (c : Nat) (o o' : EObs ks K r)
  {s : RefState}, (∃ s', LStep ks L (eLabel r c o) s s') → ∃ s', LStep ks L (eLabel r c o') s s'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`eclass_obs`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 271 à 301. Texte source, preuve exclue :

```lean
/-- **B1.4.1.2**: on the enriched instance, the class of a request does not depend on the
observation: each of the four classes holds for one observation of the domain exactly when it
holds for every other. Fragment: every request, context and state, every contracts. -/
theorem eclass_obs (r : EReq) (c : Nat) (o o' : EObs ks K r) (st : EState) :
    ((∃ st', (evalInterface ks L K T D).step r c o st st') →
      ∃ st', (evalInterface ks L K T D).step r c o' st st') ∧
    ((evalInterface ks L K T D).fail r c o st → (evalInterface ks L K T D).fail r c o' st) ∧
    ((evalInterface ks L K T D).reject r c o st → (evalInterface ks L K T D).reject r c o' st) ∧
    ((evalInterface ks L K T D).notEnabled r c o st →
      (evalInterface ks L K T D).notEnabled r c o' st) :=
```

Sortie de `#check @Ern.ControlFlow.eclass_obs` :

```text
@eclass_obs : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} (r : EReq)
  (c : Nat) (o o' : EObs ks K r) (st : EState),
  ((∃ st', (evalInterface ks L K T D).step r c o st st') → ∃ st', (evalInterface ks L K T D).step r c o' st st') ∧
    ((evalInterface ks L K T D).fail r c o st → (evalInterface ks L K T D).fail r c o' st) ∧
      ((evalInterface ks L K T D).reject r c o st → (evalInterface ks L K T D).reject r c o' st) ∧
        ((evalInterface ks L K T D).notEnabled r c o st → (evalInterface ks L K T D).notEnabled r c o' st)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A14 — toute observation a un successeur

- Source : IF-02.
- Attendu : prouvé, instance ; sinon contre-exemple.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : instance, tous paramètres de réalisation.

`ok_all_obs`. Pour un CAS, la classe est celle des deux branches : la référence ne rejette jamais
une branche sans l'autre (`lstep_obs`, par `refReject_obs` du jalon 1). Aucun cas à rapporter. En
plus : le successeur hérité est le même pour toutes les observations (`ok_obs_state`,
`lstep_obs_state`), et un `readShared`, un RMW ou un CAS réussis laissent l'état hérité inchangé
(`shared_state`).

**`ok_all_obs`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 303 à 309. Texte source, preuve exclue :

```lean
/-- **B1.4.1.2**: a request of class `ok` in the control layer for one observation is of class
`ok` for every observation of its domain: every observation has a successor. For a
compare-and-exchange, the class is that of both branches. Fragment: the enriched instance, every
realization parameters. -/
theorem ok_all_obs {P : RealParams (evalInterface ks L K T D)} {r : EReq} {c : Nat}
    {o : EObs ks K r} {st : EState} (h : P.Ok r c o st) (o' : EObs ks K r) : P.Ok r c o' st :=
```

Sortie de `#check @Ern.ControlFlow.ok_all_obs` :

```text
@ok_all_obs : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {r : EReq} {c : Nat} {o : EObs ks K r} {st : EState},
  P.Ok r c o st → ∀ (o' : EObs ks K r), P.Ok r c o' st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`lstep_obs_state`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 249 à 263. Texte source, preuve exclue :

```lean
/-- **B1.4.1.2**: the inherited successor of a request does not depend on the observation: two
successful steps of one request from one state, with any two observations, reach the same
inherited state. Fragment: every request. -/
theorem lstep_obs_state (r : EReq) (c : Nat) (o o' : EObs ks K r) {s s₁ s₂ : RefState}
    (h₁ : LStep ks L (eLabel r c o) s s₁) (h₂ : LStep ks L (eLabel r c o') s s₂) : s₁ = s₂ :=
```

Sortie de `#check @Ern.ControlFlow.lstep_obs_state` :

```text
@lstep_obs_state : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} (r : EReq) (c : Nat) (o o' : EObs ks K r)
  {s s₁ s₂ : RefState}, LStep ks L (eLabel r c o) s s₁ → LStep ks L (eLabel r c o') s s₂ → s₁ = s₂
```

Axiomes : `propext`, `Quot.sound`.

**`ok_obs_state`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 311 à 316. Texte source, preuve exclue :

```lean
/-- B1.4.1.2: every observation of the domain of a request of class `ok` has the same inherited
successor. -/
theorem ok_obs_state {r : EReq} {c : Nat} {o o' : EObs ks K r} {st st₁ st₂ : EState}
    (h₁ : EvalStep ks L K T D r c o st st₁) (h₂ : EvalStep ks L K T D r c o' st st₂) :
    st₁.1 = st₂.1 :=
```

Sortie de `#check @Ern.ControlFlow.ok_obs_state` :

```text
@ok_obs_state : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o o' : EObs ks K r} {st st₁ st₂ : EState},
  EvalStep ks L K T D r c o st st₁ → EvalStep ks L K T D r c o' st st₂ → st₁.fst = st₂.fst
```

Axiomes : `propext`, `Quot.sound`.

**`shared_state`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 192 à 206. Texte source, preuve exclue :

```lean
/-- **C37, C39**: a successful `readShared`, RMW or compare-and-exchange of the enriched instance
leaves the inherited state unchanged, whatever it observes. Fragment: the three requests with a
shared atomic read component. -/
theorem shared_state {r : EReq} {c : Nat} {o : EObs ks K r} {s s' : RefState}
    (h : LStep ks L (eLabel r c o) s s')
    (hr : (∃ a l ord, r = .readShared a l ord) ∨ (∃ a l ord f, r = .rmw a l ord f) ∨
      ∃ a l su fa e rep, r = .cas a l su fa e rep) : s' = s :=
```

Sortie de `#check @Ern.ControlFlow.shared_state` :

```text
@shared_state : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {r : EReq} {c : Nat} {o : EObs ks K r}
  {s s' : RefState},
  LStep ks L (eLabel r c o) s s' →
    ((∃ a l ord, r = EReq.readShared a l ord) ∨
        (∃ a l ord f, r = EReq.rmw a l ord f) ∨ ∃ a l su fa e rep, r = EReq.cas a l su fa e rep) →
      s' = s
```

Axiomes : `propext`, `Quot.sound`.


#### A15 — domaine habité et requête mal formée

- Source : IF-05, P19 ; B1.4.7.
- Attendu : prouvé, et témoin de requête mal formée.
- Obtenu : **prouvé tel qu'écrit**, témoin `witness_illFormed`.
- Nature : `wf_iff_obs` pour toute requête et tout contrat ; `ok_wf` instance.

Une requête est bien formée exactement quand son domaine est habité (`wf_iff_obs`). La classe `ok`
est énoncée avec une observation : une requête à domaine vide n'a pas d'observation, donc n'est
`ok` par aucune vacuité (`ok_wf`). Sous un contrat habité, toute requête est bien formée
(`wf_of_inhabited`).

Constat, hors de l'énoncé : les statuts `PendingReject` et `LegalWait` du jalon 1 quantifient sur
toute observation. Sur une requête mal formée ils tiennent **ensemble**, par vacuité
(`illFormed_vacuous`). La condition de formation est ce qui l'exclut ; elle n'est pas dans
`OpInterface`.

**`wf_iff_obs`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 205 à 222. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: a request is well formed exactly when its observation domain is inhabited. In
particular a well-formed request has an observation, and a request whose domain is empty is not
well formed. Fragment: every request, every contract. -/
theorem wf_iff_obs (r : EReq) : r.WF ks K ↔ Nonempty (EObs ks K r) :=
```

Sortie de `#check @Ern.ControlFlow.wf_iff_obs` :

```text
@wf_iff_obs : ∀ {ks : KShared} {K : TyContract} (r : EReq), EReq.WF ks K r ↔ Nonempty (EObs ks K r)
```

Axiomes : `propext`.

**`wf_of_inhabited`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 224 à 234. Texte source, preuve exclue :

```lean
/-- Under a contract whose types are inhabited, every request is well formed (B1.4.7). -/
theorem wf_of_inhabited (hK : K.Inhabited) (r : EReq) : r.WF ks K :=
```

Sortie de `#check @Ern.ControlFlow.wf_of_inhabited` :

```text
@wf_of_inhabited : ∀ {ks : KShared} {K : TyContract}, K.Inhabited → ∀ (r : EReq), EReq.WF ks K r
```

Axiomes : `propext`.

**`ok_wf`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 320 à 325. Texte source, preuve exclue :

```lean
/-- **B1.4.1.2, B1.4.7**: a request of class `ok` is well formed: its observation domain is
inhabited. A request with an empty domain is of class `ok` by no vacuity: the class is stated with
an observation. Fragment: the enriched instance. -/
theorem ok_wf {P : RealParams (evalInterface ks L K T D)} {r : EReq} {c : Nat}
    {o : EObs ks K r} {st : EState} (_ : P.Ok r c o st) : r.WF ks K :=
```

Sortie de `#check @Ern.ControlFlow.ok_wf` :

```text
@ok_wf : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {r : EReq} {c : Nat} {o : EObs ks K r} {st : EState},
  P.Ok r c o st → EReq.WF ks K r
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`illFormed_vacuous`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 327 à 336. Texte source, preuve exclue :

```lean
/-- **B1.4.1.2, B1.4.7**: on a request that is not well formed, the statuses of the control
infrastructure that quantify over every observation hold together, vacuously: a context in front
of such a request both has a pending request of class `reject` and waits legally. The formation
condition of a typed read excludes these requests; under an inhabited typed contract every
request is well formed (`wf_of_inhabited`) and the two statuses exclude each other
(`legalWait_not_pendingReject`, `evalInterface_regular`). -/
theorem illFormed_vacuous {cfg : Config (evalInterface ks L K T D)} {c : Nat} {r : EReq}
    (hf : cfg.Fronts c r) (hw : ¬ r.WF ks K) : cfg.PendingReject c ∧ cfg.LegalWait c :=
```

Sortie de `#check @Ern.ControlFlow.illFormed_vacuous` :

```text
@illFormed_vacuous : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {cfg : Config (evalInterface ks L K T D)} {c : Nat} {r : EReq},
  cfg.Fronts c r → ¬EReq.WF ks K r → cfg.PendingReject c ∧ cfg.LegalWait c
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`witness_illFormed`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_illFormed` :

```text
witness_illFormed : ∀ (T : TypeContracts) (D : DeferredV) (V : VStore),
  ¬EReq.WF kAtomic emptyContract (EReq.readShared 0 1 MemOrder.seqCst) ∧
    (∀ (a : EObs kAtomic emptyContract (EReq.readShared 0 1 MemOrder.seqCst)), False) ∧
      (¬∃ o st',
            EvalStep kAtomic mutexLayout emptyContract T D (EReq.readShared 0 1 MemOrder.seqCst) 0 o ((v0, [], []), V)
              st') ∧
        EReq.WF kAtomic wK (EReq.readShared 0 1 MemOrder.seqCst) ∧
          ∀ (o : EObs kAtomic wK (EReq.readShared 0 1 MemOrder.seqCst)),
            ∃ st', EvalStep kAtomic mutexLayout wK T D (EReq.readShared 0 1 MemOrder.seqCst) 0 o ((v0, [], []), V) st'
```

Axiomes : `propext`, `Quot.sound`.


#### A16 — un succès sûr est un succès du noyau

- Source : B1.4.1.2.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : instance, toute requête.

L'énoncé ne donne ni l'égalité des deux domaines ni la correction de l'interface sûre.

**`safeStep_kernel`** — `formal/Ern/ControlFlow/EvalSafe.lean`, lignes 56 à 63. Texte source, preuve exclue :

```lean
/-- **B1.4.1.2**: a success of the safe abstract interface is a success of the kernel, with the
same successor: its projection is a transition of the reference machine. The statement gives
neither the equality of the two domains nor the soundness of the safe interface. Fragment: every
request. -/
theorem safeStep_kernel {pm : ProviderMeta} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState} (h : SafeStep pm ks L K T D r c o st st') :
    EvalStep ks L K T D r c o st st' ∧ LStep ks L (eLabel r c o) st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.safeStep_kernel` :

```text
@safeStep_kernel : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {pm : ProviderMeta} {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState},
  SafeStep pm ks L K T D r c o st st' → EvalStep ks L K T D r c o st st' ∧ LStep ks L (eLabel r c o) st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`safeConcurrentTrace_local`** — `formal/Ern/ControlFlow/EvalSafe.lean`, lignes 65 à 72. Texte source, preuve exclue :

```lean
/-- C51: the conditions of `SafeConcurrentTrace`, the third level of B1.4.1.2, give the
restrictions of the second level on each step of its trace. -/
theorem safeConcurrentTrace_local {E U V S : Type} {pm : ProviderMeta} {R : CtlOrders}
    {σ : Nat → RefState} {lbls : List Label} {G : Events.Graph E Nat U V S} {Kev : StepEvents E}
    {A : AccessData G lbls Kev} (h : SafeConcurrentTrace pm ks L R σ lbls G Kev A) (i : Nat)
    (hi : i < lbls.length) :
    LStep ks L lbls[i] (σ i) (σ (i + 1)) ∧ SafeRestr pm ks L (σ i) lbls[i] (σ (i + 1)) :=
```

Sortie de `#check @Ern.ControlFlow.safeConcurrentTrace_local` :

```text
@safeConcurrentTrace_local : ∀ {ks : KShared} {L : MutexLayout} {E U V S : Type} {pm : ProviderMeta} {R : CtlOrders}
  {σ : Nat → RefState} {lbls : List Label} {G : Graph E Nat U V S} {Kev : StepEvents E} {A : AccessData G lbls Kev},
  SafeConcurrentTrace pm ks L R σ lbls G Kev A →
    ∀ (i : Nat) (hi : i < lbls.length),
      LStep ks L lbls[i] (σ i) (σ (i + 1)) ∧ SafeRestr pm ks L (σ i) lbls[i] (σ (i + 1))
```

Axiomes : `propext`, `Quot.sound`.


#### A17 — la réciproque est fausse

- Source : B1.4.1.2 ; C42 ; C22.4.
- Attendu : deux témoins et leurs jumeaux.
- Obtenu : **deux témoins, deux jumeaux**.
- Nature : états concrets de la référence ; tout `ProviderMeta`, tout `D`, tout `V`, toute
  observation.

| Témoin | Refusé par l'interface sûre | Jumeau accepté |
|---|---|---|
| `witness_observe_atomic` (C42) | lecture ordinaire de la feuille `Atomic` 1 par l'autorité `Observe` 1, dans `v1` | la même lecture par l'autorité racine, dans `v0` |
| `witness_controller_access` (C22.4) | lecture ordinaire du contrôleur du mutex, dans `(m2, regFree, [])` | la même lecture avant `newMutex`, dans `(m2, [], [])` |

Les états sont pris tels quels dans la base, qui les établit atteignables : `v1` par le pas
`derive` de `witness_d12` ; `(m2, regFree, [])` et `(m2, [], [])` par `mutex_steps` et par les
traces des cas `R28` et `R28_twin` du corpus (`Ern/Corpus/ConcurrencyEncap.lean`). Les témoins ne
rejouent pas ces pas.

**`witness_observe_atomic`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_observe_atomic` :

```text
witness_observe_atomic : ∀ (pm : ProviderMeta) (D : DeferredV) (V : VStore)
  (o : EObs kAtomic wK (EReq.kernel (KernelOp.read 1 [1]) ())),
  (∃ st', EvalStep kAtomic mutexLayout wK wT D (EReq.kernel (KernelOp.read 1 [1]) ()) 0 o ((v1, [], []), V) st') ∧
    (∀ (st' : EState),
        ¬SafeStep pm kAtomic mutexLayout wK wT D (EReq.kernel (KernelOp.read 1 [1]) ()) 0 o ((v1, [], []), V) st') ∧
      ∃ st', SafeStep pm kAtomic mutexLayout wK wT D (EReq.kernel (KernelOp.read 0 [1]) ()) 0 o ((v0, [], []), V) st'
```

Axiomes : `propext`, `Quot.sound`.

**`witness_controller_access`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_controller_access` :

```text
witness_controller_access : ∀ (pm : ProviderMeta) (D : DeferredV) (V : VStore)
  (o : EObs kMutex mK (EReq.kernel (KernelOp.read 0 [2]) ())),
  (∃ st',
      EvalStep kMutex mutexLayout mK (fragContracts kMutex mK) D (EReq.kernel (KernelOp.read 0 [2]) ()) 0 o
        ((m2, regFree, []), V) st') ∧
    (∀ (st' : EState),
        ¬SafeStep pm kMutex mutexLayout mK (fragContracts kMutex mK) D (EReq.kernel (KernelOp.read 0 [2]) ()) 0 o
            ((m2, regFree, []), V) st') ∧
      ∃ st',
        SafeStep pm kMutex mutexLayout mK (fragContracts kMutex mK) D (EReq.kernel (KernelOp.read 0 [2]) ()) 0 o
          ((m2, [], []), V) st'
```

Axiomes : `propext`, `Quot.sound`.


#### A18 — restriction qui lit le successeur

- Source : B1.4.1.2 ; énoncé 8 du jalon 1 ; C22.4.
- Attendu : prouvé, par la fonctionnalité du pas ; rapporter tout successeur non unique.
- Obtenu : **prouvé tel qu'écrit**. Aucun successeur non unique : `lstep_det`.
- Nature : toute étiquette de la référence pour `ctlRestriction_succ` ; instance pour les deux
  autres.

En plus : les restrictions de l'interface sûre ne dépendent pas de l'observation (`safeRestr_obs`,
`safeStep_obs`).

**`ctlRestriction_succ`** — `formal/Ern/ControlFlow/EvalSafe.lean`, lignes 76 à 82. Texte source, preuve exclue :

```lean
/-- **B1.4.1.2; C22.4**: the restriction that reads the successor of a step,
`ControllerRestriction`, has the same verdict for all the successors the reference machine allows
to a label: the machine allows one (`lstep_det`). Fragment: every label. -/
theorem ctlRestriction_succ (pm : ProviderMeta) {lbl : Label} {st st₁ st₂ : RefState}
    (h₁ : LStep ks L lbl st st₁) (h₂ : LStep ks L lbl st st₂) :
    ControllerRestriction pm L st lbl st₁ ↔ ControllerRestriction pm L st lbl st₂ :=
```

Sortie de `#check @Ern.ControlFlow.ctlRestriction_succ` :

```text
@ctlRestriction_succ : ∀ {ks : KShared} {L : MutexLayout} (pm : ProviderMeta) {lbl : Label} {st st₁ st₂ : RefState},
  LStep ks L lbl st st₁ →
    LStep ks L lbl st st₂ → (ControllerRestriction pm L st lbl st₁ ↔ ControllerRestriction pm L st lbl st₂)
```

Axiomes : `propext`, `Quot.sound`.

**`safeRestr_obs`** — `formal/Ern/ControlFlow/EvalSafe.lean`, lignes 84 à 94. Texte source, preuve exclue :

```lean
/-- **B1.4.1.2**: the restrictions of the safe abstract interface on the step of a request do not
depend on the observation: the labels of two observations differ only by the observed value or
the branch of a compare-and-exchange, which no restriction reads, and the inherited successor is
the same (`lstep_obs_state`). Fragment: every request, every pair of observations. -/
theorem safeRestr_obs (pm : ProviderMeta) (r : EReq) (c : Nat) (o o' : EObs ks K r)
    {s s₁ s₂ : RefState} (h₁ : LStep ks L (eLabel r c o) s s₁)
    (h₂ : LStep ks L (eLabel r c o') s s₂) (h : SafeRestr pm ks L s (eLabel r c o) s₁) :
    SafeRestr pm ks L s (eLabel r c o') s₂ :=
```

Sortie de `#check @Ern.ControlFlow.safeRestr_obs` :

```text
@safeRestr_obs : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} (pm : ProviderMeta) (r : EReq) (c : Nat)
  (o o' : EObs ks K r) {s s₁ s₂ : RefState},
  LStep ks L (eLabel r c o) s s₁ →
    LStep ks L (eLabel r c o') s s₂ → SafeRestr pm ks L s (eLabel r c o) s₁ → SafeRestr pm ks L s (eLabel r c o') s₂
```

Axiomes : `propext`, `Quot.sound`.

**`safeStep_obs`** — `formal/Ern/ControlFlow/EvalSafe.lean`, lignes 96 à 103. Texte source, preuve exclue :

```lean
/-- **B1.4.1.2**: a request that has a successful step of the safe abstract interface for one
observation has one for every observation of its domain. Fragment: every request. -/
theorem safeStep_obs (pm : ProviderMeta) (r : EReq) (c : Nat) (o o' : EObs ks K r) {st : EState}
    (h : ∃ st', SafeStep pm ks L K T D r c o st st') :
    ∃ st', SafeStep pm ks L K T D r c o' st st' :=
```

Sortie de `#check @Ern.ControlFlow.safeStep_obs` :

```text
@safeStep_obs : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  (pm : ProviderMeta) (r : EReq) (c : Nat) (o o' : EObs ks K r) {st : EState},
  (∃ st', SafeStep pm ks L K T D r c o st st') → ∃ st', SafeStep pm ks L K T D r c o' st st'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A19 — contrats de type, respect et projection

- Source : Spec 1 §66.3, §67.3 ; écart (iv).
- Attendu : (a), (b) prouvés pour tout contrat ; (c) témoin et jumeau.
- Obtenu : **prouvé tel qu'écrit** ; témoin `witness_write_contract`.
- Nature : (a), (b) instance, tous contrats ; (c) état concret, tout `D`, tout `V`.

(c) : l'écriture ordinaire de la feuille `Atomic` 1 satisfait `Write3Pre`, et la référence fait la
transition, dont l'étiquette ne porte pas le contenu. Avec le contenu 5, hors des valeurs valides
du type, le contrat échoue : `reject`, aucun pas. Jumeau : avec le contenu 1, un pas réussi.

**`read_ok_pre`** — `formal/Ern/ControlFlow/EvalSafe.lean`, lignes 107 à 124. Texte source, preuve exclue :

```lean
/-- **Spec 1 §66**: a successful ordinary read of the enriched instance satisfies its type
contract and the preconditions of §66 on the view of the executing context. The converse does not
hold for a contract that is not trivial. Fragment: every state, every contracts. -/
theorem read_ok_pre {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : EObs ks K (.kernel (.read a ls) w)} {st st' : EState}
    (h : EvalStep ks L K T D (.kernel (.read a ls) w) c o st st') :
    T.readOK st.1 st.2 c a ls ∧ Read3Pre (st.1.1.view c) a ls :=
```

Sortie de `#check @Ern.ControlFlow.read_ok_pre` :

```text
@read_ok_pre : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {a c : Nat}
  {ls : List Nat} {w : KWritten (KernelOp.read a ls)} {o : EObs ks K (EReq.kernel (KernelOp.read a ls) w)}
  {st st' : EState},
  EvalStep ks L K T D (EReq.kernel (KernelOp.read a ls) w) c o st st' →
    T.readOK st.fst st.snd c a ls ∧ Read3Pre (st.fst.fst.view c) a ls
```

Axiomes : `propext`, `Quot.sound`.

**`write_ok_pre`** — `formal/Ern/ControlFlow/EvalSafe.lean`, lignes 126 à 143. Texte source, preuve exclue :

```lean
/-- **Spec 1 §67**: a successful ordinary write of the enriched instance satisfies its type
contract and the preconditions of §67 on the view of the executing context. The converse does not
hold for a contract that is not trivial. Fragment: every state, every contracts. -/
theorem write_ok_pre {a c : Nat} {ls : List Nat} {w : KWritten (.write a ls)}
    {o : EObs ks K (.kernel (.write a ls) w)} {st st' : EState}
    (h : EvalStep ks L K T D (.kernel (.write a ls) w) c o st st') :
    T.writeOK st.1 st.2 c a ls w ∧ Write3Pre (st.1.1.view c) a ls :=
```

Sortie de `#check @Ern.ControlFlow.write_ok_pre` :

```text
@write_ok_pre : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {a c : Nat}
  {ls : List Nat} {w : KWritten (KernelOp.write a ls)} {o : EObs ks K (EReq.kernel (KernelOp.write a ls) w)}
  {st st' : EState},
  EvalStep ks L K T D (EReq.kernel (KernelOp.write a ls) w) c o st st' →
    T.writeOK st.fst st.snd c a ls w ∧ Write3Pre (st.fst.fst.view c) a ls
```

Axiomes : `propext`, `Quot.sound`.


**`witness_write_contract`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_write_contract` :

```text
witness_write_contract : ∀ (D : DeferredV) (V : VStore),
  Write3Pre (v0.view 0) 0 [1] ∧
    (∃ s', LStep kAtomic mutexLayout (Label.kernel 0 (KernelOp.write 0 [1])) (v0, [], []) s') ∧
      (wI D).reject (EReq.kernel (KernelOp.write 0 [1]) fun x => 5) 0 () ((v0, [], []), V) ∧
        (¬∃ st',
              EvalStep kAtomic mutexLayout wK wT D (EReq.kernel (KernelOp.write 0 [1]) fun x => 5) 0 ()
                ((v0, [], []), V) st') ∧
          ∃ st',
            EvalStep kAtomic mutexLayout wK wT D (EReq.kernel (KernelOp.write 0 [1]) fun x => 1) 0 () ((v0, [], []), V)
              st'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


### J2-T12 — atomique et domaine

#### A20 — valeur écrite par un RMW

- Source : P01.7, P20 ; écart (i) ; C39.
- Attendu : prouvé ; hypothèse sur `Modify_r` explicite.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : toute requête RMW, toute observation, tout contrat.

**`rmw_written`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 31 à 39. Texte source, preuve exclue :

```lean
/-- **C39; B1.4.7**: the value an RMW writes is the image, by the modification function of the
request, of the value its step observes: it writes its leaf, and no other. The function is total,
and the written value is not obtained from another read. Fragment: every RMW request, every
observation. -/
theorem rmw_written (a l : Nat) (ord : MemOrder) (f : Nat → Nat)
    (v : EObs ks K (.rmw a l ord f)) :
    (EReq.rmw a l ord f).written v l = some (f v.1) ∧
      ∀ l', l' ≠ l → (EReq.rmw a l ord f).written v l' = none :=
```

Sortie de `#check @Ern.ControlFlow.rmw_written` :

```text
@rmw_written : ∀ {ks : KShared} {K : TyContract} (a l : Nat) (ord : MemOrder) (f : Nat → Nat)
  (v : EObs ks K (EReq.rmw a l ord f)),
  (EReq.rmw a l ord f).written v l = some (f v.val) ∧ ∀ (l' : Nat), l' ≠ l → (EReq.rmw a l ord f).written v l' = none
```

Axiomes : `propext`, `Quot.sound`.

**`rmw_written_valid`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 41 à 48. Texte source, preuve exclue :

```lean
/-- **C39; B1.4.7**: when the modification function of an RMW keeps the valid values of the type of
its leaf, the value the RMW writes is valid for that type: the observed value is valid by its
domain. The hypothesis on the function is explicit. -/
theorem rmw_written_valid (a l : Nat) (ord : MemOrder) (f : Nat → Nat)
    (hf : ∀ v, K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) (f v))
    (v : EObs ks K (.rmw a l ord f)) :
    ∃ w, (EReq.rmw a l ord f).written v l = some w ∧ K.Valid (K.tyOf l) w :=
```

Sortie de `#check @Ern.ControlFlow.rmw_written_valid` :

```text
@rmw_written_valid : ∀ {ks : KShared} {K : TyContract} (a l : Nat) (ord : MemOrder) (f : Nat → Nat),
  (∀ (v : Nat), K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) (f v)) →
    ∀ (v : EObs ks K (EReq.rmw a l ord f)), ∃ w, (EReq.rmw a l ord f).written v l = some w ∧ K.Valid (K.tyOf l) w
```

Axiomes : `propext`, `Quot.sound`.


#### A21 — les deux branches d'un CAS

- Source : C39 ; P20 ; écart (iii).
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : toute requête CAS ; `cas_success_step` et `cas_failure_step` portent sur la référence.

Branche succès : `Match_K(v, attendu)`, étiquette de succès, le pas écrit le remplacement
(`cas_success`) et se projette sur la transition du RMW de la feuille avec l'ordre de succès
(`cas_success_step`). L'étiquette de la référence ne porte pas la valeur écrite : le remplacement
est donné par `EReq.written`. Branche échec : étiquette d'échec, aucune feuille écrite
(`cas_failure`), projection sur la lecture C37 avec l'ordre d'échec (`cas_failure_step`). Un CAS
en échec est un succès de l'évaluation : `step_not_fail`.

**`cas_success`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 52 à 61. Texte source, preuve exclue :

```lean
/-- **C39; B1.4.7**: on the success branch of a compare-and-exchange, the observed value matches
the expected one, the label of the step is the success branch with the observed value, and the
step writes the replacement in the leaf. Fragment: every compare-and-exchange request. -/
theorem cas_success (c a l : Nat) (su fa : MemOrder) (e rep : Nat)
    (o : EObs ks K (.cas a l su fa e rep)) (hb : o.1.2 = true) :
    K.Match (K.tyOf l) o.1.1 e ∧
    eLabel (.cas a l su fa e rep) c o = .cas c a l su fa (.success o.1.1) ∧
    (EReq.cas a l su fa e rep).written o l = some rep :=
```

Sortie de `#check @Ern.ControlFlow.cas_success` :

```text
@cas_success : ∀ {ks : KShared} {K : TyContract} (c a l : Nat) (su fa : MemOrder) (e rep : Nat)
  (o : EObs ks K (EReq.cas a l su fa e rep)),
  o.val.snd = true →
    K.Match (K.tyOf l) o.val.fst e ∧
      eLabel (EReq.cas a l su fa e rep) c o = Label.cas c a l su fa (CasBranch.success o.val.fst) ∧
        (EReq.cas a l su fa e rep).written o l = some rep
```

Axiomes : `propext`, `Quot.sound`.

**`cas_success_step`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 63 à 73. Texte source, preuve exclue :

```lean
/-- **C39**: the success branch of a compare-and-exchange projects onto a modification: the
transition of the reference machine for the RMW of the leaf with the success order, which is a
successful step of Spec 1 §68 (`writeSharedC_ok_kernel`). -/
theorem cas_success_step {c a l v : Nat} {su fa : MemOrder} {st st' : RefState}
    (h : LStep ks L (.cas c a l su fa (.success v)) st st') :
    LStep ks L (.writeShared c a [l] (some su) (.rmw v)) st st' :=
```

Sortie de `#check @Ern.ControlFlow.cas_success_step` :

```text
@cas_success_step : ∀ {ks : KShared} {L : MutexLayout} {c a l v : Nat} {su fa : MemOrder} {st st' : RefState},
  LStep ks L (Label.cas c a l su fa (CasBranch.success v)) st st' →
    LStep ks L (Label.writeShared c a [l] (some su) (WriteKind.rmw v)) st st'
```

Axiomes : `propext`, `Quot.sound`.

**`cas_failure`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 75 à 83. Texte source, preuve exclue :

```lean
/-- **C39; B1.4.7**: on the failure branch of a compare-and-exchange, the label of the step is the
failure branch with the observed value, and the step writes no leaf. Fragment: every
compare-and-exchange request. -/
theorem cas_failure (c a l : Nat) (su fa : MemOrder) (e rep : Nat)
    (o : EObs ks K (.cas a l su fa e rep)) (hb : o.1.2 = false) :
    eLabel (.cas a l su fa e rep) c o = .cas c a l su fa (.failure o.1.1) ∧
    ∀ l', (EReq.cas a l su fa e rep).written o l' = none :=
```

Sortie de `#check @Ern.ControlFlow.cas_failure` :

```text
@cas_failure : ∀ {ks : KShared} {K : TyContract} (c a l : Nat) (su fa : MemOrder) (e rep : Nat)
  (o : EObs ks K (EReq.cas a l su fa e rep)),
  o.val.snd = false →
    eLabel (EReq.cas a l su fa e rep) c o = Label.cas c a l su fa (CasBranch.failure o.val.fst) ∧
      ∀ (l' : Nat), (EReq.cas a l su fa e rep).written o l' = none
```

Axiomes : `propext`, `Quot.sound`.

**`cas_failure_step`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 85 à 96. Texte source, preuve exclue :

```lean
/-- **C39**: the failure branch of a compare-and-exchange projects onto the `readShared`
observation of the leaf with the failure order (C37), without a modification. -/
theorem cas_failure_step {c a l v : Nat} {su fa : MemOrder} {st st' : RefState}
    (h : LStep ks L (.cas c a l su fa (.failure v)) st st') :
    LStep ks L (.readShared c a l fa v) st st' :=
```

Sortie de `#check @Ern.ControlFlow.cas_failure_step` :

```text
@cas_failure_step : ∀ {ks : KShared} {L : MutexLayout} {c a l v : Nat} {su fa : MemOrder} {st st' : RefState},
  LStep ks L (Label.cas c a l su fa (CasBranch.failure v)) st st' → LStep ks L (Label.readShared c a l fa v) st st'
```

Axiomes : `propext`, `Quot.sound`.

**`step_not_fail`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 98 à 105. Texte source, preuve exclue :

```lean
/-- **C39; B1.4.1.5**: a request that has a successful step is of no other class: in particular a
compare-and-exchange whose comparison fails is a successful step of the evaluation, neither a
`fail`, nor a `reject`, nor a wait. Fragment: the enriched instance, every request. -/
theorem step_not_fail {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K T D r c o st st') :
    ¬ (evalInterface ks L K T D).fail r c o st ∧ ¬ (evalInterface ks L K T D).reject r c o st ∧
      ¬ (evalInterface ks L K T D).notEnabled r c o st :=
```

Sortie de `#check @Ern.ControlFlow.step_not_fail` :

```text
@step_not_fail : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K T D r c o st st' →
    ¬(evalInterface ks L K T D).fail r c o st ∧
      ¬(evalInterface ks L K T D).reject r c o st ∧ ¬(evalInterface ks L K T D).notEnabled r c o st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A22 — domaine d'un CAS, contrat fort et contrat faible

- Source : P20.
- Attendu : prouvé ; un contrat témoin de chaque sorte.
- Obtenu : **prouvé tel qu'écrit** ; témoin `witness_cas_contracts`.
- Nature : `wf_iff_obs` (A15) pour tout contrat, fort ou faible ; le témoin sur deux contrats.

Sous les deux contrats le domaine contient la branche succès avec la valeur attendue et la branche
échec avec une autre valeur. La branche échec avec la valeur attendue est une observation du
contrat faible seulement. Aucun des deux n'est retenu.

**`witness_cas_contracts`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_cas_contracts` :

```text
witness_cas_contracts : (∃ o, o.val = (1, true)) ∧
  (∃ o, o.val = (0, false)) ∧
    (¬∃ o, o.val = (1, false)) ∧ (∃ o, o.val = (1, true)) ∧ (∃ o, o.val = (0, false)) ∧ ∃ o, o.val = (1, false)
```

Axiomes : `propext`.


#### A23 — ordres mémoire

- Source : C40.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : instance ; les quatre requêtes annotées.

`shared_orders` : un pas réussi a ses ordres dans leurs lignes de C40, par les prédicats de la
référence (`LoadOrderOK`, `WriteDisciplineOK`, `RMWOrderOK`, `CasOrdersOK`), qui ne lisent que la
requête. Le sens prouvé est : pas réussi ⇒ ordres de C40. Le sens inverse n'est pas un énoncé de
cette phase : qu'un ordre de C40 soit accepté dépend des autres préconditions de la référence.
L'indépendance de la légalité à l'observation est A13.

**`shared_orders`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 109 à 142. Texte source, preuve exclue :

```lean
/-- **C40**: the orders of a successful shared atomic step are in their rows: a `readShared` has
a load order; a concurrent `writeShared` of kind `store` satisfies the table of C35–C40 for its
region and its annotation; an RMW has an RMW order; a compare-and-exchange has a success order in
the RMW row and a failure order in its row. These conditions read the request only, not the
observation. Fragment: the four requests with an annotation. -/
theorem shared_orders {c : Nat} {st st' : RefState} :
    (∀ a l ord (o : EObs ks K (.readShared a l ord)),
      LStep ks L (eLabel (.readShared a l ord) c o) st st' → LoadOrderOK ord) ∧
    (∀ a region ord w (o : EObs ks K (.store a region ord w)),
      LStep ks L (eLabel (.store a region ord w) c o) st st' →
        WriteDisciplineOK ks region ord .store) ∧
    (∀ a l ord f (o : EObs ks K (.rmw a l ord f)),
      LStep ks L (eLabel (.rmw a l ord f) c o) st st' → RMWOrderOK ord) ∧
    (∀ a l su fa e rep (o : EObs ks K (.cas a l su fa e rep)),
      LStep ks L (eLabel (.cas a l su fa e rep) c o) st st' → CasOrdersOK su fa) :=
```

Sortie de `#check @Ern.ControlFlow.shared_orders` :

```text
@shared_orders : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {c : Nat} {st st' : RefState},
  (∀ (a l : Nat) (ord : MemOrder) (o : EObs ks K (EReq.readShared a l ord)),
      LStep ks L (eLabel (EReq.readShared a l ord) c o) st st' → LoadOrderOK ord) ∧
    (∀ (a : Nat) (region : List Nat) (ord : Option MemOrder) (w : Nat → Nat)
        (o : EObs ks K (EReq.store a region ord w)),
        LStep ks L (eLabel (EReq.store a region ord w) c o) st st' → WriteDisciplineOK ks region ord WriteKind.store) ∧
      (∀ (a l : Nat) (ord : MemOrder) (f : Nat → Nat) (o : EObs ks K (EReq.rmw a l ord f)),
          LStep ks L (eLabel (EReq.rmw a l ord f) c o) st st' → RMWOrderOK ord) ∧
        ∀ (a l : Nat) (su fa : MemOrder) (e rep : Nat) (o : EObs ks K (EReq.cas a l su fa e rep)),
          LStep ks L (eLabel (EReq.cas a l su fa e rep) c o) st st' → CasOrdersOK su fa
```

Axiomes : `propext`, `Quot.sound`.


#### A24 — domaine produit d'une lecture ordinaire

- Source : P19 ; écart (ii) ; C36.
- Attendu : prouvé ; témoin à deux unités `Atomic`.
- Obtenu : **prouvé tel qu'écrit** ; témoin `witness_region_product`.
- Nature : toute lecture ordinaire, tout contrat ; le témoin sur un état concret.

**`regionObs_product`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 146 à 152. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: the observation domain of an ordinary read of a region is a product: every family
of valid values, one for each `Atomic` unit, is the family of components of an observation. The
components are independent: there is no global snapshot. Fragment: every ordinary read. -/
theorem regionObs_product (a : Nat) (ls : List Nat) (w : KWritten (.read a ls))
    (g : (l : Nat) → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) :
    ∃ o : EObs ks K (.kernel (.read a ls) w), ∀ l hl ha, o l hl ha = g l ha :=
```

Sortie de `#check @Ern.ControlFlow.regionObs_product` :

```text
@regionObs_product : ∀ {ks : KShared} {K : TyContract} (a : Nat) (ls : List Nat) (w : KWritten (KernelOp.read a ls))
  (g : (l : Nat) → AtomicLeaf ks l → { v // K.Valid (K.tyOf l) v }),
  ∃ o, ∀ (l : Nat) (hl : l ∈ ls) (ha : AtomicLeaf ks l), o l hl ha = g l ha
```

Axiomes : `propext`.


**`witness_region_product`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_region_product` :

```text
witness_region_product : ∀ (D : DeferredV) (V : VStore) (p : Nat × Nat),
  p ∈ [(0, 0), (0, 1), (1, 0), (1, 1)] →
    ∃ o,
      (∃ st',
          EvalStep kAtomic mutexLayout wK wT D (EReq.kernel (KernelOp.read 0 [1, 2]) ()) 0 o ((v0, [], []), V) st') ∧
        resultOf kAtomic wK (EReq.kernel (KernelOp.read 0 [1, 2]) ()) o (v0, [], []) V =
          Res.vals [some p.fst, some p.snd]
```

Axiomes : `propext`, `Quot.sound`.


#### A25 — validité des valeurs écrites dans une unité `Atomic`

- Source : P19 ; Spec 1 §67.3.
- Attendu : prouvé, côté écriture, sous validité des opérandes et de l'état initial.
- Obtenu : **précisé** : prouvé sous la validité des opérandes seule.
- Nature : instance avec les contrats `fragContracts`, toute requête.

L'hypothèse sur l'état initial n'est pas employée. La seule valeur écrite qui ne soit pas un
opérande est celle d'un RMW, image de la valeur observée ; or l'observation est valide par son
domaine. La validité des contenus déjà présents n'entre donc nulle part. Le théorème est plus fort
que l'énoncé, mais il le doit au domaine typé : que toute observation justifiée par un graphe soit
dans ce domaine reste à établir en phase B, et c'est là que l'état initial reviendra. Pour `write`,
la validité vient du contrat de E8, pas de `ValidOperands`.

**`EReq.ValidOperands`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 156 à 165. Déclaration entière :

```lean
/-- The operands of a request are valid for the `Atomic` units it writes (B1.4.7): the values of a
`writeShared`, inherited or of kind `store`; the replacement of a compare-and-exchange; and the
modification function of an RMW keeps the valid values. An ordinary write is not listed: its
written values are constrained by its type contract (Spec 1 §67.3). -/
def EReq.ValidOperands (ks : KShared) (K : TyContract) : EReq → Prop
  | .kernel (.writeShared _ ls) w => ∀ l ∈ ls, AtomicLeaf ks l → K.Valid (K.tyOf l) (w l)
  | .store _ region _ w => ∀ l ∈ region, AtomicLeaf ks l → K.Valid (K.tyOf l) (w l)
  | .rmw _ l _ f => ∀ v, K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) (f v)
  | .cas _ l _ _ _ rep => K.Valid (K.tyOf l) rep
  | _ => True
```

Sortie de `#check @Ern.ControlFlow.EReq.ValidOperands` :

```text
EReq.ValidOperands : KShared → TyContract → EReq → Prop
```

**`written_valid`** — `formal/Ern/ControlFlow/EvalAtomic.lean`, lignes 167 à 205. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: every value that a successful step of the enriched instance writes in an `Atomic`
unit is a valid value of the type of the unit, under the type contracts of the fragment and the
validity of the operands of the request. For an ordinary write the validity comes from the type
contract (Spec 1 §67.3); for an RMW, from the observed value, valid by its domain. Fragment: the
contracts `fragContracts`, every request. -/
theorem written_valid {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K (fragContracts ks K) D r c o st st') (hv : r.ValidOperands ks K)
    (l w : Nat) (hw : r.written o l = some w) (ha : AtomicLeaf ks l) : K.Valid (K.tyOf l) w :=
```

Sortie de `#check @Ern.ControlFlow.written_valid` :

```text
@written_valid : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {D : DeferredV} {r : EReq} {c : Nat}
  {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K (fragContracts ks K) D r c o st st' →
    EReq.ValidOperands ks K r → ∀ (l w : Nat), r.written o l = some w → AtomicLeaf ks l → K.Valid (K.tyOf l) w
```

Axiomes : `propext`, `Quot.sound`.


### J2-T03 — résultats

#### A26 — unicité à successeur hérité fixé

- Source : P01.5.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : générique ; aucune hypothèse sur la relation de pas de l'interface.

**`estep_det_succ`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 406 à 454. Texte source, preuve exclue :

```lean
/-- **B1.4.1.3**: at a fixed configuration, context, observation and successor state of the
interface, a context has at most one successor with results, with one label: the result, the
binding and the control state are functions of these. No hypothesis is made on the step relation
of the interface. Fragment: every interface, every result function; the statement does not read
the policy. -/
theorem estep_det_succ {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I}
    (h₁ : EStep P R cfg l₁ cfg₁) (h₂ : EStep P R cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx)
    (ho : l₁.reqObs = l₂.reqObs) (hst : cfg₁.st = cfg₂.st) : l₁ = l₂ ∧ cfg₁ = cfg₂ :=
```

Sortie de `#check @Ern.ControlFlow.estep_det_succ` :

```text
@estep_det_succ : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg₁ cfg₂ : Config I}
  {l₁ l₂ : StepLabel I},
  EStep P R cfg l₁ cfg₁ →
    EStep P R cfg l₂ cfg₂ → l₁.ctx = l₂.ctx → l₁.reqObs = l₂.reqObs → cfg₁.st = cfg₂.st → l₁ = l₂ ∧ cfg₁ = cfg₂
```

Axiomes : `propext`.

**`estep_det`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 456 à 465. Texte source, preuve exclue :

```lean
/-- **B1.4.1.3**: at a fixed configuration, context and observation, a context has at most one
successor with results, with one label, when the successful step of the interface is functional.
Fragment: every interface with a functional step, every result function. -/
theorem estep_det (hf : I.StepFunctional) {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I}
    (h₁ : EStep P R cfg l₁ cfg₁) (h₂ : EStep P R cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx)
    (ho : l₁.reqObs = l₂.reqObs) : l₁ = l₂ ∧ cfg₁ = cfg₂ :=
```

Sortie de `#check @Ern.ControlFlow.estep_det` :

```text
@estep_det : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I},
  I.StepFunctional →
    ∀ {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I},
      EStep P R cfg l₁ cfg₁ → EStep P R cfg l₂ cfg₂ → l₁.ctx = l₂.ctx → l₁.reqObs = l₂.reqObs → l₁ = l₂ ∧ cfg₁ = cfg₂
```

Axiomes : `propext`.


#### A27 — unicité sur l'instance de référence

- Source : énoncé 8 du jalon 1 ; B1.4.1.3.
- Attendu : à prouver ; rapporter toute identité fraîche qui serait un choix.
- Obtenu : **prouvé tel qu'écrit**. Aucune identité fraîche n'est un choix.
- Nature : instance, toute fonction de résultat.

`evalInterface_stepFunctional` : le successeur hérité est unique (`lstep_det`) et `V'` en est une
fonction. `estep_det_ref` en déduit l'unicité de l'étiquette et de la configuration, donc de `V'`,
du résultat et de `q'_c`. La machine donne à une identité nouvelle l'indice suivant de sa
composante : `resultId` est une fonction de la requête et de l'état source.

**`evalInterface_stepFunctional`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 188 à 196. Texte source, preuve exclue :

```lean
/-- B1.1.7 on the enriched instance: at a fixed request, context and observation, a successful step
has one resulting state: the inherited successor is unique (`lstep_det`) and the store is a
function of it. Fragment: every state, every store, every contract. -/
theorem evalInterface_stepFunctional (ks : KShared) (L : MutexLayout) (K : TyContract)
    (T : TypeContracts) (D : DeferredV) : (evalInterface ks L K T D).StepFunctional :=
```

Sortie de `#check @Ern.ControlFlow.evalInterface_stepFunctional` :

```text
evalInterface_stepFunctional : ∀ (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV),
  (evalInterface ks L K T D).StepFunctional
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`estep_det_ref`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 103 à 112. Texte source, preuve exclue :

```lean
/-- **B1.4.1.3**: on the enriched instance, at a fixed configuration, context and observation, a
context has at most one successor, with one label: the transition of the reference machine is
functional (`lstep_det`), the update of the logical store and the result are functions. No fresh
identity is a choice. Fragment: the enriched instance, every result function. -/
theorem estep_det_ref {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {cfg cfg₁ cfg₂ : Config (evalInterface ks L K T D)}
    {l₁ l₂ : StepLabel (evalInterface ks L K T D)} (h₁ : EStep P R cfg l₁ cfg₁)
    (h₂ : EStep P R cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx) (ho : l₁.reqObs = l₂.reqObs) :
    l₁ = l₂ ∧ cfg₁ = cfg₂ :=
```

Sortie de `#check @Ern.ControlFlow.estep_det_ref` :

```text
@estep_det_ref : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)}
  {cfg cfg₁ cfg₂ : Config (evalInterface ks L K T D)} {l₁ l₂ : StepLabel (evalInterface ks L K T D)},
  EStep P R cfg l₁ cfg₁ → EStep P R cfg l₂ cfg₂ → l₁.ctx = l₂.ctx → l₁.reqObs = l₂.reqObs → l₁ = l₂ ∧ cfg₁ = cfg₂
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A28 — `ResultId` rend l'identité de l'effet

- Source : B1.4.1.3.
- Attendu : prouvé, opération par opération.
- Obtenu : **prouvé tel qu'écrit**, pour les onze opérations.
- Nature : toute transition de la référence pour l'étiquette de l'opération.

| Opération | Identité rendue | Attributs prouvés après le pas |
|---|---|---|
| `derive` | `\|A\|` | mode, origine, région, détenteur (cadre courant), active |
| `split` | `\|A\| + j`, une par région | `Modify`, origine la source, sa région, cadre courant, active |
| `alloc` | places `\|P\| + i`, puis autorités racines `\|A\| + j` | places présentes, `P` égal à `shapeP` ; autorités `Modify`, sans origine, empreinte de leur place, détenteur donné par la forme, actives |
| `enterFrame` | les mêmes, pour les locaux | les mêmes ; le cadre créé a l'identité `nF` |
| `spawn`, `spawnVal` | `\|C\|` | contexte vivant, pile réduite au cadre `nF`, parent le cadre courant du créateur |
| `deriveSync` | `\|A\|` | `Modify`, origine `guarded`, son empreinte, cadre courant, active |
| `acquire` | `\|A\|` | la même forme ; l'entrée du registre enregistre cette identité |
| `newMutex` | `\|reg\|` | entrée de `guarded`, sans octroi ; `S_C` inchangé |
| `newArena` | `\|ar\|` | entrée du stockage et de l'autorité interne, tout disponible, rien d'émis |
| `issue` | `\|A\|` | `Modify`, origine l'autorité interne, la région, détenue par la place de destination, active |

Chaque théorème dit aussi que l'identité est absente avant le pas.

**`fresh_append`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 116 à 123. Texte source, preuve exclue :

```lean
/-- The elements appended to a list have fresh indices: index `|l| + j` is not an index of `l` and
holds element `j` of the appended elements. -/
theorem fresh_append {α : Type} {l pre news : List α} (hp : pre.length = l.length) (j : Nat)
    (hj : j < news.length) :
    l[l.length + j]? = none ∧ (pre ++ news)[l.length + j]? = some news[j] :=
```

Sortie de `#check @Ern.ControlFlow.fresh_append` :

```text
@fresh_append : ∀ {α : Type} {l pre news : List α},
  pre.length = l.length →
    ∀ (j : Nat) (hj : j < news.length), l[l.length + j]? = none ∧ (pre ++ news)[l.length + j]? = some news[j]
```

Axiomes : `propext`, `Quot.sound`.

**`derive_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 125 à 145. Texte source, preuve exclue :

```lean
/-- **Spec 1 §60; B1.4.1.3**: the identity of a successful `derive` is that of the authority its
effect creates: absent before, and after it the authority of the requested mode, origin and
region, held by the current frame of the executing context, active. -/
theorem derive_result {c src : Nat} {region : List Nat} {m : Mode} {w : Unit}
    {st st' : RefState} (h : LStep ks L (.kernel c (.derive src region m)) st st') :
    resultId (.kernel (.derive src region m) w) st = [st.1.A.length] ∧
    st.1.A[st.1.A.length]? = none ∧
    st'.1.A[st.1.A.length]? = some ⟨m, some src, region, .frame (st.1.view c).top, true⟩ :=
```

Sortie de `#check @Ern.ControlFlow.derive_result` :

```text
@derive_result : ∀ {ks : KShared} {L : MutexLayout} {c src : Nat} {region : List Nat} {m : Mode} {w : Unit}
  {st st' : RefState},
  LStep ks L (Label.kernel c (KernelOp.derive src region m)) st st' →
    resultId (EReq.kernel (KernelOp.derive src region m) w) st = [st.fst.A.length] ∧
      st.fst.A[st.fst.A.length]? = none ∧
        st'.fst.A[st.fst.A.length]? =
          some
            { mode := m, origin := some src, footprint := region, holder := Holder.frame (st.fst.view c).top,
              active := true }
```

Axiomes : `propext`, `Quot.sound`.

**`split_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 147 à 171. Texte source, preuve exclue :

```lean
/-- **Spec 1 §61; B1.4.1.3**: the identities of a successful `split` are those of the authorities
its effect creates, one for each region, in order: absent before, and after it the `Modify`
authority of origin the source on its region, held by the current frame, active. -/
theorem split_result {c src : Nat} {rs : List (List Nat)} {w : Unit} {st st' : RefState}
    (h : LStep ks L (.kernel c (.split src rs)) st st') :
    resultId (.kernel (.split src rs) w) st = (List.range rs.length).map (st.1.A.length + ·) ∧
    ∀ j (hj : j < rs.length), st.1.A[st.1.A.length + j]? = none ∧
      st'.1.A[st.1.A.length + j]? =
        some ⟨.modify, some src, rs[j], .frame (st.1.view c).top, true⟩ :=
```

Sortie de `#check @Ern.ControlFlow.split_result` :

```text
@split_result : ∀ {ks : KShared} {L : MutexLayout} {c src : Nat} {rs : List (List Nat)} {w : Unit} {st st' : RefState},
  LStep ks L (Label.kernel c (KernelOp.split src rs)) st st' →
    resultId (EReq.kernel (KernelOp.split src rs) w) st =
        List.map (fun x => st.fst.A.length + x) (List.range rs.length) ∧
      ∀ (j : Nat) (hj : j < rs.length),
        st.fst.A[st.fst.A.length + j]? = none ∧
          st'.fst.A[st.fst.A.length + j]? =
            some
              { mode := Mode.modify, origin := some src, footprint := rs[j], holder := Holder.frame (st.fst.view c).top,
                active := true }
```

Axiomes : `propext`, `Quot.sound`.

**`alloc_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 173 à 214. Texte source, preuve exclue :

```lean
/-- **Spec 1 §71; B1.4.1.3**: the identities of a successful `alloc` are those of the places and
of the root authorities its effect creates: the places `|P| + i` are absent before and are after
it the elements of the shape, owned by their owning element or by the owner; the authorities
`|A| + j` are absent before and are after it the root `Modify` authorities, without origin,
active. -/
theorem alloc_result {c pr ow : Nat} {ls : LocalShape} {w : Unit} {st st' : RefState}
    (h : LStep ks L (.kernel c (.alloc pr ow ls)) st st') :
    resultId (.kernel (.alloc pr ow ls) w) st = shapeIds st ls ∧
    st'.1.P = shapeP st.1.P (.place ow) ls.toShape ∧
    (∀ i, i < ls.length → st.1.P[st.1.P.length + i]? = none ∧
      (st'.1.P[st.1.P.length + i]?).isSome = true) ∧
    ∀ j (hj : j < (rootIdx ls.toShape).length), st.1.A[st.1.A.length + j]? = none ∧
      st'.1.A[st.1.A.length + j]? = some ⟨.modify, none,
        footprint st'.1.P (st.1.P.length + (rootIdx ls.toShape)[j]),
        shapeOwner ls.toShape (.place ow) (rootIdx ls.toShape)[j], true⟩ :=
```

Sortie de `#check @Ern.ControlFlow.alloc_result` :

```text
@alloc_result : ∀ {ks : KShared} {L : MutexLayout} {c pr ow : Nat} {ls : LocalShape} {w : Unit} {st st' : RefState},
  LStep ks L (Label.kernel c (KernelOp.alloc pr ow ls)) st st' →
    resultId (EReq.kernel (KernelOp.alloc pr ow ls) w) st = shapeIds st ls ∧
      st'.fst.P = shapeP st.fst.P (Holder.place ow) ls.toShape ∧
        (∀ (i : Nat),
            i < List.length ls →
              st.fst.P[st.fst.P.length + i]? = none ∧ st'.fst.P[st.fst.P.length + i]?.isSome = true) ∧
          ∀ (j : Nat) (hj : j < (rootIdx ls.toShape).length),
            st.fst.A[st.fst.A.length + j]? = none ∧
              st'.fst.A[st.fst.A.length + j]? =
                some
                  { mode := Mode.modify, origin := none,
                    footprint := footprint st'.fst.P (st.fst.P.length + (rootIdx ls.toShape)[j]),
                    holder := shapeOwner ls.toShape (Holder.place ow) (rootIdx ls.toShape)[j], active := true }
```

Axiomes : `propext`, `Quot.sound`.

**`enter_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 216 à 254. Texte source, preuve exclue :

```lean
/-- **Spec 1 §72; B1.4.1.3**: the identities of a successful `enterFrame` are those of the places
and of the root authorities its effect creates for the locals: the places `|P| + i` are absent
before and present after; the authorities `|A| + j` are absent before and are after it the root
`Modify` authorities, without origin, active. The new frame has the identity `nF` of the source
state. -/
theorem enter_result {c : Nat} {ps : List Nat} {ls : LocalShape} {w : Unit} {st st' : RefState}
    (h : LStep ks L (.kernel c (.enter ps ls)) st st') :
    resultId (.kernel (.enter ps ls) w) st = shapeIds st ls ∧
    st'.1.P = shapeP st.1.P (.frame st.1.nF) ls.toShape ∧ st'.1.nF = st.1.nF + 1 ∧
    (∀ i, i < ls.length → st.1.P[st.1.P.length + i]? = none ∧
      (st'.1.P[st.1.P.length + i]?).isSome = true) ∧
    ∀ j (hj : j < (rootIdx ls.toShape).length), st.1.A[st.1.A.length + j]? = none ∧
      st'.1.A[st.1.A.length + j]? = some ⟨.modify, none,
        footprint st'.1.P (st.1.P.length + (rootIdx ls.toShape)[j]),
        shapeOwner ls.toShape (.frame st.1.nF) (rootIdx ls.toShape)[j], true⟩ :=
```

Sortie de `#check @Ern.ControlFlow.enter_result` :

```text
@enter_result : ∀ {ks : KShared} {L : MutexLayout} {c : Nat} {ps : List Nat} {ls : LocalShape} {w : Unit}
  {st st' : RefState},
  LStep ks L (Label.kernel c (KernelOp.enter ps ls)) st st' →
    resultId (EReq.kernel (KernelOp.enter ps ls) w) st = shapeIds st ls ∧
      st'.fst.P = shapeP st.fst.P (Holder.frame st.fst.nF) ls.toShape ∧
        st'.fst.nF = st.fst.nF + 1 ∧
          (∀ (i : Nat),
              i < List.length ls →
                st.fst.P[st.fst.P.length + i]? = none ∧ st'.fst.P[st.fst.P.length + i]?.isSome = true) ∧
            ∀ (j : Nat) (hj : j < (rootIdx ls.toShape).length),
              st.fst.A[st.fst.A.length + j]? = none ∧
                st'.fst.A[st.fst.A.length + j]? =
                  some
                    { mode := Mode.modify, origin := none,
                      footprint := footprint st'.fst.P (st.fst.P.length + (rootIdx ls.toShape)[j]),
                      holder := shapeOwner ls.toShape (Holder.frame st.fst.nF) (rootIdx ls.toShape)[j], active := true }
```

Axiomes : `propext`, `Quot.sound`.

**`spawn_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 256 à 270. Texte source, preuve exclue :

```lean
/-- **C4; B1.4.1.3**: the identity of a successful `spawn` is that of the context its effect
creates: absent before, and after it the live context whose stack is the new frame `nF`, parented
to the current frame of the creating context. -/
theorem spawn_result {c : Nat} {ps : List Nat} {ls : LocalShape} {st st' : RefState}
    (h : LStep ks L (.spawn c ps ls) st st') :
    resultId (.spawn ps ls) st = [st.1.C.length] ∧ st.1.C[st.1.C.length]? = none ∧
    st'.1.C[st.1.C.length]? = some ⟨[st.1.nF], .live, (st.1.stk c).head?⟩ :=
```

Sortie de `#check @Ern.ControlFlow.spawn_result` :

```text
@spawn_result : ∀ {ks : KShared} {L : MutexLayout} {c : Nat} {ps : List Nat} {ls : LocalShape} {st st' : RefState},
  LStep ks L (Label.spawn c ps ls) st st' →
    resultId (EReq.spawn ps ls) st = [st.fst.C.length] ∧
      st.fst.C[st.fst.C.length]? = none ∧
        st'.fst.C[st.fst.C.length]? = some { stack := [st.fst.nF], life := Life.live, parent := (st.fst.stk c).head? }
```

Axiomes : `propext`, `Quot.sound`.

**`spawnVal_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 272 à 290. Texte source, preuve exclue :

```lean
/-- **C5; B1.4.1.3**: the identity of a successful by-value `spawn` is that of the context its
effect creates: absent before, and after it the live context whose stack is the new frame `nF`,
parented to the current frame of the creating context. -/
theorem spawnVal_result {c : Nat} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)}
    {st st' : RefState} (h : LStep ks L (.spawnVal c ps ls vs) st st') :
    resultId (.spawnVal ps ls vs) st = [st.1.C.length] ∧ st.1.C[st.1.C.length]? = none ∧
    st'.1.C[st.1.C.length]? = some ⟨[st.1.nF], .live, (st.1.stk c).head?⟩ :=
```

Sortie de `#check @Ern.ControlFlow.spawnVal_result` :

```text
@spawnVal_result : ∀ {ks : KShared} {L : MutexLayout} {c : Nat} {ps : List Nat} {ls : LocalShape}
  {vs : List (Nat × Nat)} {st st' : RefState},
  LStep ks L (Label.spawnVal c ps ls vs) st st' →
    resultId (EReq.spawnVal ps ls vs) st = [st.fst.C.length] ∧
      st.fst.C[st.fst.C.length]? = none ∧
        st'.fst.C[st.fst.C.length]? = some { stack := [st.fst.nF], life := Life.live, parent := (st.fst.stk c).head? }
```

Axiomes : `propext`, `Quot.sound`.

**`deriveSync_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 292 à 308. Texte source, preuve exclue :

```lean
/-- **C15; B1.4.1.3**: the identity of a successful `deriveSync` is that of the authority its
effect creates: absent before, and after it the `Modify` authority of origin `guarded` on the
footprint of `guarded`, held by the current frame of the executing context, active. -/
theorem deriveSync_result {c g : Nat} {st st' : RefState}
    (h : LStep ks L (.deriveSync c g) st st') :
    resultId (.deriveSync g) st = [st.1.A.length] ∧ st.1.A[st.1.A.length]? = none ∧
    st'.1.A[st.1.A.length]? =
      some ⟨.modify, some g, (st.1.view c).afp g, .frame (st.1.view c).top, true⟩ :=
```

Sortie de `#check @Ern.ControlFlow.deriveSync_result` :

```text
@deriveSync_result : ∀ {ks : KShared} {L : MutexLayout} {c g : Nat} {st st' : RefState},
  LStep ks L (Label.deriveSync c g) st st' →
    resultId (EReq.deriveSync g) st = [st.fst.A.length] ∧
      st.fst.A[st.fst.A.length]? = none ∧
        st'.fst.A[st.fst.A.length]? =
          some
            { mode := Mode.modify, origin := some g, footprint := (st.fst.view c).afp g,
              holder := Holder.frame (st.fst.view c).top, active := true }
```

Axiomes : `propext`, `Quot.sound`.

**`acquire_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 310 à 328. Texte source, preuve exclue :

```lean
/-- **C16; B1.4.1.3**: the identity of a successful `acquire` is that of the grant its effect
creates: absent before; after it the `Modify` authority of origin the `guarded` of the entry, held
by the current frame of the executing context, active, and the identity the entry records. -/
theorem acquire_result {c i : Nat} {st st' : RefState} (h : LStep ks L (.acquire c i) st st') :
    resultId (.acquire i) st = [st.1.A.length] ∧ st.1.A[st.1.A.length]? = none ∧
    ∃ e, st.2.1[i]? = some e ∧
      st'.1.A[st.1.A.length]? = some ⟨.modify, some e.guarded, (st.1.view c).afp e.guarded,
        .frame (st.1.view c).top, true⟩ ∧
      st'.2.1[i]? = some { e with grant := some st.1.A.length } :=
```

Sortie de `#check @Ern.ControlFlow.acquire_result` :

```text
@acquire_result : ∀ {ks : KShared} {L : MutexLayout} {c i : Nat} {st st' : RefState},
  LStep ks L (Label.acquire c i) st st' →
    resultId (EReq.acquire i) st = [st.fst.A.length] ∧
      st.fst.A[st.fst.A.length]? = none ∧
        ∃ e,
          st.snd.fst[i]? = some e ∧
            st'.fst.A[st.fst.A.length]? =
                some
                  { mode := Mode.modify, origin := some e.guarded, footprint := (st.fst.view c).afp e.guarded,
                    holder := Holder.frame (st.fst.view c).top, active := true } ∧
              st'.snd.fst[i]? = some { guarded := e.guarded, grant := some st.fst.A.length }
```

Axiomes : `propext`, `Quot.sound`.

**`newMutex_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 330 à 342. Texte source, preuve exclue :

```lean
/-- **C13; B1.4.1.3**: the identity of a successful `newMutex` is that of the entry its effect
creates in the synchronization registry: absent before, and after it the entry of `guarded`
without a grant; `S_C` is unchanged. -/
theorem newMutex_result {c g : Nat} {st st' : RefState} (h : LStep ks L (.newMutex c g) st st') :
    resultId (.newMutex g) st = [st.2.1.length] ∧ st.2.1[st.2.1.length]? = none ∧
    st'.2.1[st.2.1.length]? = some ⟨g, none⟩ ∧ st'.1 = st.1 :=
```

Sortie de `#check @Ern.ControlFlow.newMutex_result` :

```text
@newMutex_result : ∀ {ks : KShared} {L : MutexLayout} {c g : Nat} {st st' : RefState},
  LStep ks L (Label.newMutex c g) st st' →
    resultId (EReq.newMutex g) st = [List.length st.snd.fst] ∧
      st.snd.fst[List.length st.snd.fst]? = none ∧
        st'.snd.fst[List.length st.snd.fst]? = some { guarded := g, grant := none } ∧ st'.fst = st.fst
```

Axiomes : `propext`, `Quot.sound`.

**`newArena_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 344 à 359. Texte source, preuve exclue :

```lean
/-- **Spec 1 §76; B1.4.1.3**: the identity of a successful `newArena` is that of the entry its
effect creates in the arena registry: absent before, and after it the entry of the storage and of
the internal authority, the whole storage available, nothing issued. -/
theorem newArena_result {c storage internal : Nat} {st st' : RefState}
    (h : LStep ks L (.newArena c storage internal) st st') :
    resultId (.newArena storage internal) st = [st.2.2.length] ∧
    st.2.2[st.2.2.length]? = none ∧
    st'.2.2[st.2.2.length]? = some ⟨storage, internal, footprint st.1.P storage, []⟩ :=
```

Sortie de `#check @Ern.ControlFlow.newArena_result` :

```text
@newArena_result : ∀ {ks : KShared} {L : MutexLayout} {c storage internal : Nat} {st st' : RefState},
  LStep ks L (Label.newArena c storage internal) st st' →
    resultId (EReq.newArena storage internal) st = [List.length st.snd.snd] ∧
      st.snd.snd[List.length st.snd.snd]? = none ∧
        st'.snd.snd[List.length st.snd.snd]? =
          some { storage := storage, internal := internal, available := footprint st.fst.P storage, issued := [] }
```

Axiomes : `propext`, `Quot.sound`.

**`storeEff_get`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 361 à 366. Texte source, preuve exclue :

```lean
/-- The authority a `store` stores is held by the target place after it (Spec 1 §65 effect). -/
theorem storeEff_get {t : S3} {a p : Nat} {y : Authority} (h : t.A[a]? = some y) :
    (storeEff t a p).A[a]? = some { y with holder := .place p } :=
```

Sortie de `#check @Ern.ControlFlow.storeEff_get` :

```text
@storeEff_get : ∀ {t : S3} {a p : Nat} {y : Authority},
  t.A[a]? = some y →
    (storeEff t a p).A[a]? =
      some
        { mode := y.mode, origin := y.origin, footprint := y.footprint, holder := Holder.place p, active := y.active }
```

Axiomes : `propext`.

**`issue_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 368 à 394. Texte source, preuve exclue :

```lean
/-- **Spec 1 §77; B1.4.1.3**: the identity of a successful `issue` is that of the block its effect
creates: absent before, and after it the `Modify` authority of origin the internal authority of
the arena on the region, held by the destination place, active. -/
theorem issue_result {c i dst : Nat} {region : List Nat} {st st' : RefState}
    (h : LStep ks L (.issue c i region dst) st st') :
    resultId (.issue i region dst) st = [st.1.A.length] ∧ st.1.A[st.1.A.length]? = none ∧
    ∃ E, st.2.2[i]? = some E ∧
      st'.1.A[st.1.A.length]? = some ⟨.modify, some E.internal, region, .place dst, true⟩ :=
```

Sortie de `#check @Ern.ControlFlow.issue_result` :

```text
@issue_result : ∀ {ks : KShared} {L : MutexLayout} {c i dst : Nat} {region : List Nat} {st st' : RefState},
  LStep ks L (Label.issue c i region dst) st st' →
    resultId (EReq.issue i region dst) st = [st.fst.A.length] ∧
      st.fst.A[st.fst.A.length]? = none ∧
        ∃ E,
          st.snd.snd[i]? = some E ∧
            st'.fst.A[st.fst.A.length]? =
              some
                { mode := Mode.modify, origin := some E.internal, footprint := region, holder := Holder.place dst,
                  active := true }
```

Axiomes : `propext`, `Quot.sound`.


#### A29 — lier un résultat ne change pas `S_C`

- Source : P01.3.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : générique.

`EStep.op_state` : l'état après un pas d'opération est le successeur que donne l'interface, quel
que soit le résultat lié. `estep_state_result` : quand le pas de l'interface est fonctionnel
(`OpInterface.StepFunctional`, habité par `evalInterface_stepFunctional`), il ne dépend pas de la
fonction de résultat.
Un résultat est une désignation ou un contenu ; la liaison ne touche que l'environnement.

**`EStep.op_state`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 322 à 328. Texte source, preuve exclue :

```lean
/-- **B1.4.1.3**: the state of the interface after an operation step is the successor that the
interface gives to the request: binding the result of the step does not change it. Fragment: every
interface, every result function. -/
theorem EStep.op_state {cfg cfg' : Config I} {c w : Nat} {r : I.Req} {o : I.Obs r}
    (h : EStep P R cfg (.op c r o w) cfg') : I.step r c o cfg.st cfg'.st :=
```

Sortie de `#check @Ern.ControlFlow.EStep.op_state` :

```text
@EStep.op_state : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {c w : Nat} {r : I.Req}
  {o : I.Obs r}, EStep P R cfg (StepLabel.op c r o w) cfg' → I.step r c o cfg.st cfg'.st
```

Axiomes : `propext`.

**`estep_state_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 31 à 39. Texte source, preuve exclue :

```lean
/-- **B1.4.1.3**: the state a step with results reaches does not depend on the result function:
binding a result changes the control state of the context only, when the successful step of the
interface is functional. Fragment: every interface with a functional step. -/
theorem estep_state_result {I : OpInterface} {P : RealParams I} {R R' : ResultFn I}
    (hf : I.StepFunctional) {cfg cfg₁ cfg₂ : Config I} {l : StepLabel I}
    (h₁ : EStep P R cfg l cfg₁) (h₂ : EStep P R' cfg l cfg₂) : cfg₁.st = cfg₂.st :=
```

Sortie de `#check @Ern.ControlFlow.estep_state_result` :

```text
@estep_state_result : ∀ {I : OpInterface} {P : RealParams I} {R R' : ResultFn I},
  I.StepFunctional →
    ∀ {cfg cfg₁ cfg₂ : Config I} {l : StepLabel I}, EStep P R cfg l cfg₁ → EStep P R' cfg l cfg₂ → cfg₁.st = cfg₂.st
```

Axiomes : `propext`.


#### A30 — lecture d'une feuille non `Atomic`

- Source : P01.6 ; B1.4.1.4 ; Spec 1 §66, §67.
- Attendu : prouvé, sous les prémisses que la feuille est dans le domaine de `V` et qu'aucune
  opération différée ne la touche entre-temps.
- Obtenu : **précisé** sur la première prémisse ; prouvé pour le reste.
- Nature : instance, toute fonction de résultat pour `write_then_read`, toute politique.

Première phrase : la composante d'une feuille non `Atomic` dans le résultat d'une lecture
ordinaire est `V l` (`read_result`, `readVals_get`). Le théorème n'a pas la prémisse d'appartenance
au domaine : si `V` n'a pas de contenu, la composante est absente. La prémisse serait vraie sous
un invariant de domaine que cette phase ne pose pas.

Seconde phrase : après une écriture ordinaire de `w` dans la feuille, puis une exécution dont
chaque pas laisse la feuille intacte, la composante lue est `w` (`write_then_read`). « Intacte »
est `Untouched` : un pas qui n'est pas d'opération ; un pas d'une requête non différée qui n'écrit
pas la feuille ; un pas d'une requête différée **pour lequel le paramètre `D` garde le contenu de
la feuille**. Cette dernière condition est une hypothèse sur le paramètre non interprété, dite
dans l'énoncé ; elle ne dit rien de l'effet réel de ces requêtes. Les hypothèses sont habitées :
`witness_untouched`, `witness_write_then_read`.

**`readVals_get`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 398 à 414. Texte source, preuve exclue :

```lean
/-- B1.4.1.4: component `i` of the result of an ordinary read: the value observed for the unit
when leaf `i` of the region is `Atomic`, the content of the logical store otherwise. -/
theorem readVals_get (V : VStore) (ls : List Nat)
    (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) (i : Nat)
    (hi : i < ls.length) :
    (readVals ks K V ls o)[i]? =
      some (if h : AtomicLeaf ks ls[i] then some (o ls[i] (List.getElem_mem hi) h).1
        else V ls[i]) :=
```

Sortie de `#check @Ern.ControlFlow.readVals_get` :

```text
@readVals_get : ∀ {ks : KShared} {K : TyContract} (V : VStore) (ls : List Nat)
  (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v // K.Valid (K.tyOf l) v }) (i : Nat) (hi : i < ls.length),
  (readVals ks K V ls o)[i]? = some (if h : AtomicLeaf ks ls[i] then some (o ls[i] ⋯ h).val else V ls[i])
```

Axiomes : `propext`.

**`read_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 416 à 424. Texte source, preuve exclue :

```lean
/-- **B1.4.1.3, B1.4.1.4**: the result of a successful ordinary read is the list `readVals` of its
region: each component for an `Atomic` unit is the value the same step observes for it; each
component for another leaf is the content of the logical store before the step. The components of
a mixed region come from these two sources, leaf by leaf. Fragment: every ordinary read. -/
theorem read_result (a c : Nat) (ls : List Nat) (w : KWritten (.read a ls))
    (o : EObs ks K (.kernel (.read a ls) w)) (st st' : EState) :
    evalResult ks L K T D (.kernel (.read a ls) w) c o st st' =
      .vals (readVals ks K st.2 ls o) :=
```

Sortie de `#check @Ern.ControlFlow.read_result` :

```text
@read_result : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} (a c : Nat)
  (ls : List Nat) (w : KWritten (KernelOp.read a ls)) (o : EObs ks K (EReq.kernel (KernelOp.read a ls) w))
  (st st' : EState),
  evalResult ks L K T D (EReq.kernel (KernelOp.read a ls) w) c o st st' = Res.vals (readVals ks K st.snd ls o)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Untouched`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 442 à 450. Déclaration entière :

```lean
/-- The step with the label `lbl` leaves the content of leaf `l` in the logical store as it is
(B1.4.1.4): a step that is not an operation step; an operation step of a request whose effect on
the store is stated, when it does not write the leaf; an operation step of a request whose effect
on the store is the parameter `D`, when the parameter keeps the content of the leaf. The last
condition is a hypothesis on the uninterpreted parameter. -/
def Untouched (D : DeferredV) (l : Nat) : StepLabel (evalInterface ks L K T D) → Prop
  | .op c r o _ => (r.Deferred = false → r.written o l = none) ∧
      (r.Deferred = true → ∀ s s' V, D r c s s' V l = V l)
  | _ => True
```

Sortie de `#check @Ern.ControlFlow.Untouched` :

```text
@Untouched : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} → {T : TypeContracts} → (D : DeferredV) → Nat → StepLabel (evalInterface ks L K T D) → Prop
```

**`estep_store_untouched`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 452 à 465. Texte source, preuve exclue :

```lean
/-- B1.4.1.4: a step that leaves leaf `l` untouched keeps its content in the logical store. -/
theorem estep_store_untouched {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {cfg cfg' : Config (evalInterface ks L K T D)}
    {lbl : StepLabel (evalInterface ks L K T D)} (h : EStep P R cfg lbl cfg') {l : Nat}
    (hu : Untouched D l lbl) : cfg'.st.2 l = cfg.st.2 l :=
```

Sortie de `#check @Ern.ControlFlow.estep_store_untouched` :

```text
@estep_store_untouched : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)}
  {cfg cfg' : Config (evalInterface ks L K T D)} {lbl : StepLabel (evalInterface ks L K T D)},
  EStep P R cfg lbl cfg' → ∀ {l : Nat}, Untouched D l lbl → cfg'.st.snd l = cfg.st.snd l
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`erun_store_untouched`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 467 à 480. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4**: along a run with results every step of which leaves leaf `l` untouched, the
content of `l` in the logical store is unchanged. Fragment: the enriched instance, every result
function, both readings of the scope of a trap. -/
theorem erun_store_untouched {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') {l : Nat} (hu : ∀ x ∈ tr, Untouched D l x.1) :
    cfg'.st.2 l = cfg.st.2 l :=
```

Sortie de `#check @Ern.ControlFlow.erun_store_untouched` :

```text
@erun_store_untouched : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))},
  ERun P R pol cfg tr cfg' →
    ∀ {l : Nat},
      (∀ (x : StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)), x ∈ tr → Untouched D l x.fst) →
        cfg'.st.snd l = cfg.st.snd l
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`write_store`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 482 à 492. Texte source, preuve exclue :

```lean
/-- **Spec 1 §67 effect; B1.4.1.4**: after a successful ordinary write, the logical store holds,
for each written leaf that is not `Atomic`, the value the request writes in it; the content of an
`Atomic` unit is not an entry of the store, and the other leaves are unchanged. -/
theorem write_store {a c : Nat} {ls : List Nat} {w : Nat → Nat}
    {o : EObs ks K (.kernel (.write a ls) w)} {st st' : EState}
    (h : EvalStep ks L K T D (.kernel (.write a ls) w) c o st st') (l : Nat) :
    st'.2 l = if l ∈ ls ∧ ¬ AtomicLeaf ks l then some (w l) else st.2 l :=
```

Sortie de `#check @Ern.ControlFlow.write_store` :

```text
@write_store : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {a c : Nat}
  {ls : List Nat} {w : Nat → Nat} {o : EObs ks K (EReq.kernel (KernelOp.write a ls) w)} {st st' : EState},
  EvalStep ks L K T D (EReq.kernel (KernelOp.write a ls) w) c o st st' →
    ∀ (l : Nat), st'.snd l = if l ∈ ls ∧ ¬AtomicLeaf ks l then some (w l) else st.snd l
```

Axiomes : `propext`, `Quot.sound`.

**`write_then_read`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 494 à 515. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4**: an ordinary read of a leaf that is not `Atomic` returns the content of the
logical store (`read_result`, `readVals_get`); after a successful ordinary write of `w` in the
leaf, and a run every step of which leaves the leaf untouched (no other write of it, and no
request with an uninterpreted effect on the store that changes it), the component of the leaf in
the result of an ordinary read is `w`. Fragment: the enriched instance, every result function,
both readings of the scope of a trap. -/
theorem write_then_read {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
    {cfg₀ cfg₁ cfg₂ : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    {c a wv : Nat} {ls : List Nat} {w : Nat → Nat} {o : EObs ks K (.kernel (.write a ls) w)}
    (hw : EStep P R cfg₀ (.op c (.kernel (.write a ls) w) o wv) cfg₁)
    (hrun : ERun P R pol cfg₁ tr cfg₂) {l : Nat} (hl : l ∈ ls) (hna : ¬ AtomicLeaf ks l)
    (hu : ∀ x ∈ tr, Untouched D l x.1) (ls' : List Nat)
    (o' : (l : Nat) → l ∈ ls' → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) (i : Nat)
    (hi : i < ls'.length) (hli : ls'[i] = l) :
    (readVals ks K cfg₂.st.2 ls' o')[i]? = some (some (w l)) :=
```

Sortie de `#check @Ern.ControlFlow.write_then_read` :

```text
@write_then_read : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {cfg₀ cfg₁ cfg₂ : Config (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))} {c a wv : Nat} {ls : List Nat}
  {w : Nat → Nat} {o : EObs ks K (EReq.kernel (KernelOp.write a ls) w)},
  EStep P R cfg₀ (StepLabel.op c (EReq.kernel (KernelOp.write a ls) w) o wv) cfg₁ →
    ERun P R pol cfg₁ tr cfg₂ →
      ∀ {l : Nat},
        l ∈ ls →
          ¬AtomicLeaf ks l →
            (∀ (x : StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)),
                x ∈ tr → Untouched D l x.fst) →
              ∀ (ls' : List Nat) (o' : (l : Nat) → l ∈ ls' → AtomicLeaf ks l → { v // K.Valid (K.tyOf l) v }) (i : Nat)
                (hi : i < ls'.length), ls'[i] = l → (readVals ks K cfg₂.st.snd ls' o')[i]? = some (some (w l))
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`witness_untouched`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_untouched` :

```text
witness_untouched : ∀ (D : DeferredV) (o : EObs kAtomic wK (EReq.kernel (KernelOp.read 0 [1, 5]) ())) (w : Nat),
  Untouched D 5 (StepLabel.op 0 (EReq.kernel (KernelOp.read 0 [1, 5]) ()) o w) ∧
    ∃ D', Untouched D' 5 (StepLabel.op 0 EReq.terminate () w)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_write_then_read`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_write_then_read` :

```text
witness_write_then_read : ∀ (D : DeferredV) (pol : TrapPolicy)
  (o' : (l : Nat) → l ∈ [1, 5] → AtomicLeaf kAtomic l → { v // wK.Valid (wK.tyOf l) v }),
  ∃ cfg₁,
    EStep (noRealFail (wI D)) (evalResult kAtomic mutexLayout wK wT D)
        (wInit D (erq D (EReq.kernel (KernelOp.write 0 [5]) fun x => 7) ⋯))
        (StepLabel.op 0 (EReq.kernel (KernelOp.write 0 [5]) fun x => 7) () 0) cfg₁ ∧
      (readVals kAtomic wK cfg₁.st.snd [1, 5] o')[1]? = some (some 7)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A31 — résultat d'un `readShared`, d'un RMW, d'un CAS

- Source : P19, P20 ; C37, C39.
- Attendu : prouvé.
- Obtenu : **prouvé tel qu'écrit**.
- Nature : instance, tout état, tout magasin.

Le résultat ne lit ni l'état ni `V` : il n'y a pas de seconde lecture. Pour le RMW, la seconde
composante est la valeur écrite, `EReq.written`.

**`shared_result`** — `formal/Ern/ControlFlow/EvalResults.lean`, lignes 426 à 440. Texte source, preuve exclue :

```lean
/-- **B1.4.1.3**: the result of a `readShared`, of an RMW and of a compare-and-exchange is a
function of the observation of the same step: the observed value; the observed value and the
value written, the image of the observed value by the modification function; the observed value
and the branch. It reads neither the state nor the logical store: there is no second read.
Fragment: the three requests. -/
theorem shared_result (c : Nat) (st st' : EState) :
    (∀ a l ord (v : EObs ks K (.readShared a l ord)),
      evalResult ks L K T D (.readShared a l ord) c v st st' = .vals [some v.1]) ∧
    (∀ a l ord f (v : EObs ks K (.rmw a l ord f)),
      evalResult ks L K T D (.rmw a l ord f) c v st st' =
        .vals [some v.1, (EReq.rmw a l ord f).written v l]) ∧
    (∀ a l su fa e rep (p : EObs ks K (.cas a l su fa e rep)),
      evalResult ks L K T D (.cas a l su fa e rep) c p st st' = .valStatus p.1.1 p.1.2) :=
```

Sortie de `#check @Ern.ControlFlow.shared_result` :

```text
@shared_result : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} (c : Nat)
  (st st' : EState),
  (∀ (a l : Nat) (ord : MemOrder) (v : EObs ks K (EReq.readShared a l ord)),
      evalResult ks L K T D (EReq.readShared a l ord) c v st st' = Res.vals [some v.val]) ∧
    (∀ (a l : Nat) (ord : MemOrder) (f : Nat → Nat) (v : EObs ks K (EReq.rmw a l ord f)),
        evalResult ks L K T D (EReq.rmw a l ord f) c v st st' =
          Res.vals [some v.val, (EReq.rmw a l ord f).written v l]) ∧
      ∀ (a l : Nat) (su fa : MemOrder) (e rep : Nat) (p : EObs ks K (EReq.cas a l su fa e rep)),
        evalResult ks L K T D (EReq.cas a l su fa e rep) c p st st' = Res.valStatus p.val.fst p.val.snd
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A32 — lecture d'une région mixte

- Source : P19 ; B1.4.1.4 ; C36.
- Attendu : prouvé ; témoin d'une région mixte.
- Obtenu : **prouvé tel qu'écrit** (`read_result`, `readVals_get`, donnés en A30) ; témoin
  `witness_mixed_region`.
- Nature : instance ; le témoin est une exécution concrète, les deux politiques, tout `D`.

Chaque composante `Atomic` vient de l'observation du même pas, chaque composante non `Atomic` de
`V` avant le pas. Le pas n'ajoute ni lecture ni instantané. Le contrat de lecture du fragment
étant trivial, « sous son contrat » ne contraint rien ici.

**`witness_mixed_region`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_mixed_region` :

```text
witness_mixed_region : ∀ (D : DeferredV) (pol : TrapPolicy),
  AtomicLeaf kAtomic 1 ∧
    ¬AtomicLeaf kAtomic 5 ∧
      wOk D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol = true ∧
        (wFinal D (WMixed.prog D) (WMixed.toRead D) pol).st.snd 5 = some 7 ∧
          (wFinal D (WMixed.prog D) (WMixed.toRead D) pol).st.snd 1 = none ∧
            (wFinal D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol).envAt 0 0 = some 1 ∧
              (wFinal D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol).envAt 0 1 = some 7 ∧
                (wFinal D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol).Finished 0 ∧
                  (resultOf kAtomic wK (EReq.kernel (KernelOp.read 0 [1, 5]) ())
                      (natPick kAtomic wTy true (fun x => 1) false (EReq.kernel (KernelOp.read 0 [1, 5]) ()))
                      (v0, [], []) fun x => none) =
                    Res.vals [some 1, none]
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


## 6. Théorèmes du jalon 1 réutilisés

Les théorèmes du jalon 1 ne sont pas une base de confiance : leurs axiomes sont recalculés à la
tête de code, par `#print axioms`.

### Les cinq théorèmes nommés par la demande

| Théorème | Usage dans cette phase |
|---|---|
| `IExec.run_sound` | **non réutilisé**. Son pendant pour la relation avec résultats, `IExec.erun_sound`, est reprouvé par la même récurrence ; il s'appuie sur `IExec.next_sound` du jalon 1, par `IExec.enext_sound` et `kstep_withRes`. |
| `init_scoped` | **s'applique tel quel** : `evalInit` est `Config.init`. Aucune preuve de cette phase ne l'invoque. |
| `kstep_scoped` | **non réutilisé**. Son pendant `estep_scoped` est reprouvé à partir des lemmes du jalon 1 sur les composantes (`ctlStep_scoped`, `failStep_scoped`, `child_scoped`, `scoped_setThr`) et de `resStep_scoped`. |
| `run_scoped` | **non réutilisé**. Pendant : `erun_scoped`. |
| `trapped_stays` | **non réutilisé**. Pendant sur l'instance enrichie : `etrapped_stays` (A7). |

**`IExec.run_sound`** (jalon 1). Sortie de `#check @Ern.ControlFlow.IExec.run_sound` :

```text
@IExec.run_sound : ∀ {I : OpInterface} (X : IExec I) (P : RealParams I) [inst : DecidablePred P.fallible]
  [inst_1 : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] {pol : TrapPolicy}
  {ms : List (Move I)} {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)},
  X.run P pol cfg ms = some (tr, cfg') → Run P pol cfg tr cfg'
```

Axiomes : `propext`, `Quot.sound`.

**`IExec.next_sound`** (jalon 1). Sortie de `#check @Ern.ControlFlow.IExec.next_sound` :

```text
@IExec.next_sound : ∀ {I : OpInterface} (X : IExec I) (P : RealParams I) [inst : DecidablePred P.fallible]
  [inst_1 : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] {pol : TrapPolicy}
  {cfg cfg' : Config I} {m : Move I} {l : StepLabel I}, X.next P pol cfg m = some (l, cfg') → Step P pol cfg l cfg'
```

Axiomes : `propext`, `Quot.sound`.

**`init_scoped`** (jalon 1). Sortie de `#check @Ern.ControlFlow.init_scoped` :

```text
@init_scoped : ∀ {I : OpInterface} {st : I.State} {c₀ : Nat} {p : Prog I}, p.wf [] = true → (Config.init st c₀ p).Scoped
```

Axiomes : `propext`.

**`kstep_scoped`** (jalon 1). Sortie de `#check @Ern.ControlFlow.kstep_scoped` :

```text
@kstep_scoped : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → cfg.Scoped → cfg'.Scoped
```

Axiomes : `propext`.

**`run_scoped`** (jalon 1). Sortie de `#check @Ern.ControlFlow.run_scoped` :

```text
@run_scoped : ∀ {I : OpInterface} {P : RealParams I} {pol : TrapPolicy} {cfg cfg' : Config I}
  {tr : List (StepLabel I × Config I)}, Run P pol cfg tr cfg' → cfg.Scoped → cfg'.Scoped
```

Axiomes : `propext`.

**`trapped_stays`** (jalon 1). Sortie de `#check @Ern.ControlFlow.trapped_stays` :

```text
@trapped_stays : ∀ {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)} {pol : TrapPolicy}
  {cfg cfg' : Config (refInterface ks L)} {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))},
  Run P pol cfg tr cfg' →
    CtxInv cfg →
      ∀ {d : Nat} {th : Thread (refInterface ks L)},
        cfg.thr d = some th →
          th.trapped = true →
            (∀ (x : StepLabel (refInterface ks L) × Config (refInterface ks L)), x ∈ tr → x.fst.ctx ≠ d) ∧
              cfg'.thr d = some th ∧ lifeOf cfg'.st.fst d = lifeOf cfg.st.fst d
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`trapped_stays` et IF-04.** Ses hypothèses : une exécution `Run P pol cfg tr cfg'` sur
`refInterface`, l'invariant `CtxInv cfg`, un contexte `d` dont l'état de contrôle `th` est en
`trap`. Sa conclusion : `d` ne fait aucun pas, garde `th`, et garde son cycle de vie dans `S_C`.
`CtxInv` est ce qui donne IF-04 : les contextes qui ont un état de contrôle sont ceux de `S_C`,
donc l'identité `|C|` d'un contexte créé n'est celle d'aucun contexte existant, et le pas d'un
autre contexte ne remplace pas `th`. Le théorème n'est pas généralisé à toute interface : sa
conclusion sur le cycle de vie lit `S_C`. Sa part générique est `etrapped_no_step`, plus
`estep_other` sous la prémisse de fraîcheur, que `staleIdentity_counterexample_res` montre
nécessaire. `etrapped_stays` a les mêmes hypothèses, avec `ECtxInv` et `ERun`, sur
`evalInterface`.

### Théorèmes du jalon 1 cités sans être reprouvés

**`RealParams.classes`** (jalon 1). Sortie de `#check @Ern.ControlFlow.RealParams.classes` :

```text
@RealParams.classes : ∀ {I : OpInterface} (P : RealParams I) [DecidablePred P.fallible]
  [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] (r : I.Req) (c : Nat) (o : I.Obs r)
  (st : I.State), ExactlyOne4 (P.Ok r c o st) (P.Fail r c o st) (I.reject r c o st) (I.notEnabled r c o st)
```

Axiomes : aucun.

**`head_status`** (jalon 1). Sortie de `#check @Ern.ControlFlow.head_status` :

```text
@head_status : ∀ {I : OpInterface} {th : Thread I},
  th.scoped = true →
    ExactlyOne4 (th.head = Head.ctl) (∃ r h, th.head = Head.req r h) (th.head = Head.finished) (th.head = Head.trapped)
```

Axiomes : `propext`.

**`legalWait_no_step`** (jalon 1). Sortie de `#check @Ern.ControlFlow.legalWait_no_step` :

```text
@legalWait_no_step : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → cfg.LegalWait l.ctx → False
```

Axiomes : `propext`.

**`noStepOf_iff`** (jalon 1). Sortie de `#check @Ern.ControlFlow.noStepOf_iff` :

```text
@noStepOf_iff : ∀ {I : OpInterface} {P : RealParams I} [DecidablePred P.fallible]
  [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)],
  I.Regular →
    ∀ {pol : TrapPolicy} {cfg : Config I} {c : Nat} {th : Thread I},
      cfg.thr c = some th →
        th.scoped = true →
          ((∀ (l : StepLabel I) (cfg' : Config I), l.ctx = c → ¬Step P pol cfg l cfg') ↔
            cfg.Finished c ∨ cfg.Trapped c ∨ cfg.PendingReject c ∨ cfg.LegalWait c ∨ pol.Halts cfg)
```

Axiomes : `propext`, `Quot.sound`.

**`noStep_cases`** (jalon 1). Sortie de `#check @Ern.ControlFlow.noStep_cases` :

```text
@noStep_cases : ∀ {I : OpInterface} {P : RealParams I} [DecidablePred P.fallible]
  [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)],
  I.Regular →
    ∀ {pol : TrapPolicy} {cfg : Config I},
      cfg.Scoped →
        Config.NoStep P pol cfg →
          ExactlyOne4 (pol.Halts cfg) (¬pol.Halts cfg ∧ ∃ c, cfg.PendingReject c) (Config.Deadlock P pol cfg)
            (¬pol.Halts cfg ∧ cfg.AllEnded)
```

Axiomes : `propext`, `Quot.sound`.

**`legalWait_not_pendingReject`** (jalon 1). Sortie de `#check @Ern.ControlFlow.legalWait_not_pendingReject` :

```text
@legalWait_not_pendingReject : ∀ {I : OpInterface},
  I.Regular → ∀ {cfg : Config I} {c : Nat}, cfg.LegalWait c → ¬cfg.PendingReject c
```

Axiomes : aucun.

**`refInterface_stepFunctional`** (jalon 1). Sortie de `#check @Ern.ControlFlow.refInterface_stepFunctional` :

```text
refInterface_stepFunctional : ∀ (ks : KShared) (L : MutexLayout), (refInterface ks L).StepFunctional
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`lstep_det`** (jalon 1). Sortie de `#check @Ern.ControlFlow.lstep_det` :

```text
@lstep_det : ∀ {ks : KShared} {L : MutexLayout} {lbl : Label} {st st₁ st₂ : RefState},
  LStep ks L lbl st st₁ → LStep ks L lbl st st₂ → st₁ = st₂
```

Axiomes : `propext`, `Quot.sound`.

**`refClasses`** (jalon 1). Sortie de `#check @Ern.ControlFlow.refClasses` :

```text
refClasses : ∀ (ks : KShared) (L : MutexLayout) (r : RefReq) (c : Nat) (o : RefObs r) (st : RefState),
  ExactlyOne4 (∃ st', LStep ks L (refLabel r c o) st st') (refFail ks r c st) (refReject ks L r c o st)
    (refNotEnabled L r c st)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`refReject_obs`** (jalon 1). Sortie de `#check @Ern.ControlFlow.refReject_obs` :

```text
@refReject_obs : ∀ {ks : KShared} {L : MutexLayout} {r : RefReq} {c : Nat} (o o' : RefObs r) {st : RefState},
  refReject ks L r c o st → refReject ks L r c o' st
```

Axiomes : `propext`, `Quot.sound`.

**`kstep_same_req`** (jalon 1). Sortie de `#check @Ern.ControlFlow.kstep_same_req` :

```text
@kstep_same_req : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I},
  KStep P cfg l₁ cfg₁ →
    KStep P cfg l₂ cfg₂ →
      l₁.ctx = l₂.ctx → Option.map (fun x => x.fst) l₁.reqObs = Option.map (fun x => x.fst) l₂.reqObs
```

Axiomes : `propext`.

**`exitFails_counterexample`** (jalon 1). Sortie de `#check @Ern.ControlFlow.exitFails_counterexample` :

```text
exitFails_counterexample : ∀ (pol : TrapPolicy),
  exitFailsCfg.Scoped ∧
    Config.NoStep (noRealFail exitFails) pol exitFailsCfg ∧
      ¬exitFailsCfg.Finished 0 ∧
        ¬exitFailsCfg.Trapped 0 ∧
          ¬exitFailsCfg.PendingReject 0 ∧
            ¬exitFailsCfg.LegalWait 0 ∧
              ¬pol.Halts exitFailsCfg ∧
                ¬Config.Deadlock (noRealFail exitFails) pol exitFailsCfg ∧ ¬exitFailsCfg.AllEnded ∧ ¬exitFails.Regular
```

Axiomes : `propext`.

**`staleIdentity_counterexample`** (jalon 1). Sortie de `#check @Ern.ControlFlow.staleIdentity_counterexample` :

```text
staleIdentity_counterexample : ∃ cfg',
  KStep (noRealFail staleIdentity) staleCfg (StepLabel.op 1 ReqKind.create () 0) cfg' ∧
    staleCfg.thr 0 = some staleThread ∧ cfg'.thr 0 ≠ some staleThread
```

Axiomes : `propext`.

**`witness_w10_b`** (jalon 1). Sortie de `#check @Ern.ControlFlow.witness_w10_b` :

```text
witness_w10_b : ∀ (pol : TrapPolicy),
  PriorWrite (W10.trace (W10.progB 5) (W10.schedB 5) pol) ∧
    (W10.final (W10.progB 5) (W10.schedB 5) pol).PendingReject 0 ∧
      ¬SoundPriorWrite (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5) ∧
        ¬SoundAll (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_w10_c`** (jalon 1). Sortie de `#check @Ern.ControlFlow.witness_w10_c` :

```text
witness_w10_c : ∀ (pol : TrapPolicy),
  (W10.final W10.progC (W10.schedC 9) pol).PendingReject 0 ∧
    ¬PriorWrite (W10.trace W10.progC (W10.schedC 9) pol) ∧
      ¬SoundAll (availAll W10.kA mutexLayout) pol W10.statics W10.progC ∧
        PriorWrite (W10.trace W10.progC (W10.schedC 1) pol) ∧ (W10.final W10.progC (W10.schedC 1) pol).LegalWait 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


### Théorèmes du jalon 1 employés dans les preuves

| Théorème du jalon 1 | Module | Employé dans | Axiomes |
|---|---|---|---|
| `IExec.next_sound` | `Exec` | `EvalExecutor` | `propext`, `Quot.sound` |
| `KStep.op_ok` | `Steps` | `EvalMachine` | `propext` |
| `KStep.thr` | `Steps` | `EvalMachine` | `propext` |
| `RealParams.fallible_kind` | `Interface` | `EvalInterface` | aucun |
| `RealParams.ok_not_fail` | `Interface` | `EvalMachine` | aucun |
| `child_kind` | `Steps` | `EvalMachine` | `propext` |
| `child_scoped` | `Scope` | `EvalMachine` | `propext` |
| `ctlStep_openFrames` | `Behavior` | `EvalExec` | `propext` |
| `ctlStep_scoped` | `Scope` | `EvalMachine` | `propext` |
| `exitFails_counterexample` | `Counterexamples` | `EvalWitnesses` | `propext` |
| `failStep_kont` | `Behavior` | `EvalExec` | aucun |
| `failStep_scoped` | `Scope` | `EvalMachine` | `propext` |
| `finished_of_status` | `Exec` | `EvalWitnesses` | `propext` |
| `fronts_of_front?` | `Exec` | `EvalWitnesses` | `propext` |
| `getT_setT_isSome` | `Machine` | `EvalExec` | `propext` |
| `getT_setT_ne` | `Machine` | `EvalExec`, `EvalMachine` | `propext` |
| `getT_setT_self` | `Machine` | `EvalExec` | `propext` |
| `head_trapped_iff` | `Status` | `EvalExec` | `propext` |
| `kstep_ctl_state` | `Steps` | `EvalMachine` | `propext` |
| `kstep_det` | `Steps` | `EvalMachine`, `EvalResults` | `propext` |
| `kstep_same_req` | `Steps` | `EvalExec`, `EvalMachine` | `propext` |
| `labelKind_refLabel` | `ReferenceFrames` | `EvalExec` | `propext` |
| `legalWait_no_step` | `Status` | `EvalMachine` | `propext` |
| `live_before` | `ReferenceFrames` | `EvalExec` | `propext`, `Quot.sound` |
| `lstep_det` | `Reference` | `EvalClasses`, `EvalInterface`, `EvalSafe` | `propext`, `Quot.sound` |
| `lstep_stk` | `ReferenceFrames` | `EvalExec` | `propext`, `Quot.sound` |
| `not_halts_localStop` | `Policy` | `EvalMachine` | aucun |
| `okStep_scoped` | `Scope` | `EvalMachine` | `propext` |
| `okStep_shape` | `Behavior` | `EvalExec` | `propext` |
| `opStepC_fail_alloc` | `Reference` | `EvalInterface` | `propext`, `Quot.sound` |
| `pendingReject_no_step` | `Status` | `EvalMachine` | `propext` |
| `refClasses` | `Reference` | `EvalClasses`, `EvalInterface` | `propext`, `Classical.choice`, `Quot.sound` |
| `refFail?_sound` | `RefExecutor` | `EvalExecutor` | `propext`, `Quot.sound` |
| `refLabel_requester` | `Reference` | `EvalExec` | `propext` |
| `refReject_obs` | `Reference` | `EvalClasses` | `propext`, `Quot.sound` |
| `refStep?_sound` | `RefExecutor` | `EvalExecutor` | `propext`, `Quot.sound` |
| `scoped_setThr` | `Scope` | `EvalMachine` | `propext` |
| `terminate_not_live` | `ReferenceFrames` | `EvalExec` | `propext`, `Quot.sound` |
| `trapped_no_step` | `Status` | `EvalMachine` | `propext` |

39 théorèmes, relevés sur les termes élaborés : toute constante d'un module `Eval*`, auxiliaires comprises, et les théorèmes des autres modules de `Ern.ControlFlow` que son terme emploie directement. Les axiomes sont ceux de la colonne de la comparaison exacte.

Énoncés élaborés des 32 qui ne sont pas donnés plus haut dans cette section :

**`KStep.op_ok`** (jalon 1). Sortie de `#check @Ern.ControlFlow.KStep.op_ok` :

```text
@KStep.op_ok : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {c w : Nat} {r : I.Req} {o : I.Obs r},
  KStep P cfg (StepLabel.op c r o w) cfg' → P.Ok r c o cfg.st
```

Axiomes : `propext`.

**`KStep.thr`** (jalon 1). Sortie de `#check @Ern.ControlFlow.KStep.thr` :

```text
@KStep.thr : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → ∃ th, cfg.thr l.ctx = some th
```

Axiomes : `propext`.

**`RealParams.fallible_kind`** (jalon 1). Sortie de `#check @Ern.ControlFlow.RealParams.fallible_kind` :

```text
@RealParams.fallible_kind : ∀ {I : OpInterface} (self : RealParams I) (r : I.Req),
  self.fallible r → I.kind r = ReqKind.enter ∨ I.kind r = ReqKind.create
```

Axiomes : aucun.

**`RealParams.ok_not_fail`** (jalon 1). Sortie de `#check @Ern.ControlFlow.RealParams.ok_not_fail` :

```text
@RealParams.ok_not_fail : ∀ {I : OpInterface} (P : RealParams I) {r : I.Req} {c : Nat} {o : I.Obs r} {st : I.State},
  P.Ok r c o st → ¬P.Fail r c o st
```

Axiomes : aucun.

**`child_kind`** (jalon 1). Sortie de `#check @Ern.ControlFlow.child_kind` :

```text
@child_kind : ∀ {I : OpInterface} {th : Thread I} {r : I.Req} {h : Option (Handler I)},
  th.head = Head.req r h → th.child ≠ none → I.kind r = ReqKind.create
```

Axiomes : `propext`.

**`child_scoped`** (jalon 1). Sortie de `#check @Ern.ControlFlow.child_scoped` :

```text
@child_scoped : ∀ {I : OpInterface} {th u : Thread I}, th.scoped = true → th.child = some u → u.scoped = true
```

Axiomes : `propext`.

**`ctlStep_openFrames`** (jalon 1). Sortie de `#check @Ern.ControlFlow.ctlStep_openFrames` :

```text
@ctlStep_openFrames : ∀ {I : OpInterface} (th : Thread I), openFrames th.ctlStep.kont = openFrames th.kont
```

Axiomes : `propext`.

**`ctlStep_scoped`** (jalon 1). Sortie de `#check @Ern.ControlFlow.ctlStep_scoped` :

```text
@ctlStep_scoped : ∀ {I : OpInterface} {th : Thread I}, th.scoped = true → th.ctlStep.scoped = true
```

Axiomes : `propext`.

**`failStep_kont`** (jalon 1). Sortie de `#check @Ern.ControlFlow.failStep_kont` :

```text
@failStep_kont : ∀ {I : OpInterface} (th : Thread I) (h : Handler I), (th.failStep h).kont = th.kont
```

Axiomes : aucun.

**`failStep_scoped`** (jalon 1). Sortie de `#check @Ern.ControlFlow.failStep_scoped` :

```text
@failStep_scoped : ∀ {I : OpInterface} {th : Thread I} {r : I.Req} {h : Handler I},
  th.scoped = true → th.head = Head.req r (some h) → (th.failStep h).scoped = true
```

Axiomes : `propext`.

**`finished_of_status`** (jalon 1). Sortie de `#check @Ern.ControlFlow.finished_of_status` :

```text
@finished_of_status : ∀ {I : OpInterface} {cfg : Config I} {c : Nat},
  cfg.status? c = some HeadKind.finished → cfg.Finished c
```

Axiomes : `propext`.

**`fronts_of_front?`** (jalon 1). Sortie de `#check @Ern.ControlFlow.fronts_of_front?` :

```text
@fronts_of_front? : ∀ {I : OpInterface} {cfg : Config I} {c : Nat} {r : I.Req}, cfg.front? c = some r → cfg.Fronts c r
```

Axiomes : `propext`.

**`getT_setT_isSome`** (jalon 1). Sortie de `#check @Ern.ControlFlow.getT_setT_isSome` :

```text
@getT_setT_isSome : ∀ {I : OpInterface} {c d : Nat} {t : Thread I} (l : List (Nat × Thread I)),
  (getT d (setT c t l)).isSome = (getT d l).isSome
```

Axiomes : `propext`.

**`getT_setT_ne`** (jalon 1). Sortie de `#check @Ern.ControlFlow.getT_setT_ne` :

```text
@getT_setT_ne : ∀ {I : OpInterface} {c d : Nat} {t : Thread I},
  d ≠ c → ∀ (l : List (Nat × Thread I)), getT d (setT c t l) = getT d l
```

Axiomes : `propext`.

**`getT_setT_self`** (jalon 1). Sortie de `#check @Ern.ControlFlow.getT_setT_self` :

```text
@getT_setT_self : ∀ {I : OpInterface} {c : Nat} {t u : Thread I} {l : List (Nat × Thread I)},
  getT c l = some u → getT c (setT c t l) = some t
```

Axiomes : `propext`.

**`head_trapped_iff`** (jalon 1). Sortie de `#check @Ern.ControlFlow.head_trapped_iff` :

```text
@head_trapped_iff : ∀ {I : OpInterface} {th : Thread I}, th.head = Head.trapped ↔ th.trapped = true
```

Axiomes : `propext`.

**`kstep_ctl_state`** (jalon 1). Sortie de `#check @Ern.ControlFlow.kstep_ctl_state` :

```text
@kstep_ctl_state : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → ¬l.IsOp → cfg'.st = cfg.st
```

Axiomes : `propext`.

**`kstep_det`** (jalon 1). Sortie de `#check @Ern.ControlFlow.kstep_det` :

```text
@kstep_det : ∀ {I : OpInterface} {P : RealParams I},
  I.StepFunctional →
    ∀ {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I},
      KStep P cfg l₁ cfg₁ → KStep P cfg l₂ cfg₂ → l₁.ctx = l₂.ctx → l₁.reqObs = l₂.reqObs → l₁ = l₂ ∧ cfg₁ = cfg₂
```

Axiomes : `propext`.

**`labelKind_refLabel`** (jalon 1). Sortie de `#check @Ern.ControlFlow.labelKind_refLabel` :

```text
labelKind_refLabel : ∀ (r : RefReq) (c : Nat) (o : RefObs r), labelKind (refLabel r c o) = refKind r
```

Axiomes : `propext`.

**`live_before`** (jalon 1). Sortie de `#check @Ern.ControlFlow.live_before` :

```text
@live_before : ∀ {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : RefState},
  LStep ks L lbl st st' → ∀ {d : Nat}, d < st.fst.C.length → st'.fst.Live d → st.fst.Live d
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_stk`** (jalon 1). Sortie de `#check @Ern.ControlFlow.lstep_stk` :

```text
@lstep_stk : ∀ {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : RefState},
  LStep ks L lbl st st' → StkFacts lbl st st'
```

Axiomes : `propext`, `Quot.sound`.

**`not_halts_localStop`** (jalon 1). Sortie de `#check @Ern.ControlFlow.not_halts_localStop` :

```text
@not_halts_localStop : ∀ {I : OpInterface} (cfg : Config I), ¬TrapPolicy.localStop.Halts cfg
```

Axiomes : aucun.

**`okStep_scoped`** (jalon 1). Sortie de `#check @Ern.ControlFlow.okStep_scoped` :

```text
@okStep_scoped : ∀ {I : OpInterface} {th : Thread I}, th.scoped = true → ∀ (v id : Nat), (th.okStep v id).scoped = true
```

Axiomes : `propext`.

**`okStep_shape`** (jalon 1). Sortie de `#check @Ern.ControlFlow.okStep_shape` :

```text
@okStep_shape : ∀ {I : OpInterface} {th : Thread I} {r : I.Req} {h : Option (Handler I)},
  th.head = Head.req r h →
    ∀ (v id : Nat),
      I.kind r = ReqKind.plain ∧ th.child = none ∧ openFrames (th.okStep v id).kont = openFrames th.kont ∨
        I.kind r = ReqKind.enter ∧ th.child = none ∧ openFrames (th.okStep v id).kont = openFrames th.kont + 1 ∨
          I.kind r = ReqKind.create ∧
              (∃ u, th.child = some u ∧ openFrames u.kont = 0) ∧ openFrames (th.okStep v id).kont = openFrames th.kont ∨
            r = I.exitReq ∧ th.child = none ∧ openFrames (th.okStep v id).kont + 1 = openFrames th.kont ∨
              r = I.finishReq ∧ th.child = none ∧ openFrames (th.okStep v id).kont = openFrames th.kont
```

Axiomes : `propext`.

**`opStepC_fail_alloc`** (jalon 1). Sortie de `#check @Ern.ControlFlow.opStepC_fail_alloc` :

```text
@opStepC_fail_alloc : ∀ {k : K} {op : KernelOp} {c : Nat} {s : SC},
  opStepC k op c s Outcome3.fail → ∃ pr ow ls, op = KernelOp.alloc pr ow ls
```

Axiomes : `propext`, `Quot.sound`.

**`pendingReject_no_step`** (jalon 1). Sortie de `#check @Ern.ControlFlow.pendingReject_no_step` :

```text
@pendingReject_no_step : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → cfg.PendingReject l.ctx → False
```

Axiomes : `propext`.

**`refFail?_sound`** (jalon 1). Sortie de `#check @Ern.ControlFlow.refFail?_sound` :

```text
refFail?_sound : ∀ (ks : KShared) [inst : DecidablePred ks.SharedMutable]
  [inst_1 : (p : Nat) → (ls : LocalShape) → (s : S3) → Decidable (ks.Satisfiable p ls s)] {r : RefReq} {c : Nat}
  {o : RefObs r} {st : RefState}, refFail? ks r c o st = true → refFail ks r c st
```

Axiomes : `propext`, `Quot.sound`.

**`refLabel_requester`** (jalon 1). Sortie de `#check @Ern.ControlFlow.refLabel_requester` :

```text
refLabel_requester : ∀ (r : RefReq) (c : Nat) (o : RefObs r), (refLabel r c o).requester = c
```

Axiomes : `propext`.

**`refStep?_sound`** (jalon 1). Sortie de `#check @Ern.ControlFlow.refStep?_sound` :

```text
refStep?_sound : ∀ (ks : KShared) (L : MutexLayout) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 : (p : Nat) → (ls : LocalShape) → (s : S3) → Decidable (ks.Satisfiable p ls s)] {r : RefReq} {c : Nat}
  {o : RefObs r} {st st' : RefState}, refStep? ks L r c o st = some st' → LStep ks L (refLabel r c o) st st'
```

Axiomes : `propext`, `Quot.sound`.

**`scoped_setThr`** (jalon 1). Sortie de `#check @Ern.ControlFlow.scoped_setThr` :

```text
@scoped_setThr : ∀ {I : OpInterface} {cfg : Config I} {c : Nat} {t : Thread I},
  cfg.Scoped → t.scoped = true → (cfg.setThr c t).Scoped
```

Axiomes : `propext`.

**`terminate_not_live`** (jalon 1). Sortie de `#check @Ern.ControlFlow.terminate_not_live` :

```text
@terminate_not_live : ∀ {ks : KShared} {L : MutexLayout} {c : Nat} {st st' : RefState},
  LStep ks L (Label.terminate c) st st' → ¬st'.fst.Live c
```

Axiomes : `propext`, `Quot.sound`.

**`trapped_no_step`** (jalon 1). Sortie de `#check @Ern.ControlFlow.trapped_no_step` :

```text
@trapped_no_step : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → cfg.Trapped l.ctx → False
```

Axiomes : `propext`.

## 7. Écarts au jalon 1

### (i) Valeur observée du RMW

Au jalon 1, la requête de référence d'un RMW est `RefReq.writeShared a region ord (.rmw v)` : la
valeur observée `v` est dans la requête, et son observation est triviale. Ici la requête est
`EReq.rmw a l ord f`, sans valeur observée ; l'observation est une valeur valide du type de
l'unité ; la projection `EReq.toRef` remet la valeur dans la requête de référence.

Conséquences prouvées : la classe ne dépend pas de la valeur observée (`eclass_obs`, par
`rmw_pre_obs`) ; la valeur écrite est `f v` (`rmw_written`) ; une exécution enrichie avec un RMW
n'a pas de projection configuration par configuration sur le jalon 1 (`rmw_no_common_request`,
A1).

### (ii) Observations et résultats de la lecture ordinaire

Au jalon 1, une lecture ordinaire a une observation triviale, et son pas lie la valeur 0
(`refObsVal`). Ici son
domaine a une composante par unité `Atomic` de la région nommée (`EObs`), indépendantes
(`regionObs_product`) ; son résultat a une composante par feuille de la région, dans l'ordre :
la valeur observée pour une unité `Atomic`, le contenu de `V` sinon (`readVals`, `read_result`).

### (iii) CAS

Au jalon 1, la requête `RefReq.cas a l succ fail` n'a ni attendu ni remplacement, et son
observation est une branche avec une valeur quelconque. Ici la requête porte l'attendu et le
remplacement ; l'observation est un couple `(v, b)` contraint par `Valid`, `Match` et `Strong`
(`EObs`) ; la projection choisit la branche de la référence selon `b` (`EReq.toRefObs`) ; le
résultat est la valeur et le statut ; la branche succès écrit le remplacement (A21).

### (iv) Contraintes de type de `Read3Pre` et `Write3Pre`

`Read3Pre` et `Write3Pre` ne représentent de Spec 1 §66.3 et §67.3 que la validité des ancres.
Le reste est porté par `TypeContracts`, garde des classes du noyau de l'instance enrichie. Un pas
réussi satisfait le contrat et la précondition de la référence (`read_ok_pre`, `write_ok_pre`) ;
la réciproque est fausse (`witness_write_contract`). La référence n'est pas modifiée.

## 8. Hypothèses H1 à H6

| Hypothèse | Verdict au jalon 1 | Se transpose ? | Par quoi |
|---|---|---|---|
| H1 | tient | **oui** | l'instance enrichie est posée sur `LStep` sans modifier la référence ; `eproj_lrun`, `estep_ref_step` |
| H2 | tient, à observation fixée | **oui, et renforcé** | `evalClasses` ; la classe ne dépend plus de l'observation, RMW compris (`eclass_obs`) |
| H3 | (a) prouvé sous F-all ; (b) échoue sous F-all et sous F-priorWrite ; (c) échoue sous F-all, prouvé sous F-priorWrite | **les deux échecs sous F-all : oui sous un contrat qui admet toute valeur, non sous un contrat borné** ; les deux preuves ne sont pas rejouées | `witness_local_typed` |
| H4 | tient | **oui** | aucune transition gelée touchée ; un résultat est lié dans l'environnement, `Outcome3` et `Life` inchangés |
| H5 | tient | **oui** | `epreExec_ectxInv`, sans modèle de portée |
| H6 | table des deux politiques, aucune incompatibilité trouvée | **oui pour six lignes sur onze** ; trois non transposées ; les deux témoins W9 non rejoués | détail ci-dessous |

**H2.** L'écart de représentation relevé au jalon 1 — la valeur observée d'un RMW dans la requête —
est refermé : écart (i).

**H3, contre-exemples rejoués.** `witness_local_typed` rejoue les programmes (b) et (c) sur
l'instance enrichie, les deux politiques, tout `D`.

- Sous un contrat dont le type admet toute valeur, les verdicts du jalon 1 se retrouvent : le
  programme (b), dont la lecture observe 5, arrive devant la lecture ordinaire d'une feuille qui
  n'existe pas, `reject` ; le programme (c), dont la lecture observe 9, arrive devant `join(9)`,
  `reject`.
- Sous un contrat dont le type n'admet que les valeurs inférieures à 2, ni 5 ni 9 n'est une
  observation du `readShared` : ces deux exécutions n'existent pas.

Le verdict de F-all dépend donc du contrat typé : c'est le sens de « F-all restreint au domaine
structurel typé ». Que le programme (b) soit localement sûr sur ce domaine n'est **pas** énoncé
ici ; et le programme (b) écrit 5, qu'un contrat d'écriture pourrait refuser — son `store` n'a
pas de contrat dans cette phase (E8, limite 1).

Non rejoué comme tel : l'échec de (b) sous F-priorWrite. L'exécution rejouée est celle du jalon 1,
où la lecture observe la valeur écrite, mais le prédicat `PriorWrite` n'est pas défini sur
l'instance enrichie. Non rejouées non plus : les deux preuves positives du jalon 1 (`soundAll_a`,
`soundPriorWrite_c`), qui portent sur `refInterface`. La soundness locale relève de la phase B.

**H6.** H6 n'a pas de contre-exemple à rejouer : W8 et W9 sont des témoins. Ligne par ligne :

| Ligne de H6 au jalon 1 | Sur la version enrichie |
|---|---|
| Le passage en `trap` laisse l'état inchangé (`trap_passage`) | **non transposé comme tel** ; prouvé : un pas qui n'est pas d'opération laisse l'état inchangé (`estep_ctl_state`) |
| Un contexte en `trap` n'a plus de pas (`trapped_no_step`) | `etrapped_no_step`, générique |
| Son cycle de vie ne change plus (`trapped_stays`) | `etrapped_stays`, instance |
| Aucun `join` qui le vise n'est `ok` (`trap_terminal`) | **non transposé** |
| Ses `frame` ouverts restent ouverts (`preExec_ctxInv`, W8) | invariant `ECtxInv` : `epreExec_ectxInv` ; W8 non rejoué |
| Statut d'un contexte ; sans pas ; quatre situations (`head_status`, `noStepOf_iff`, `noStep_cases`) | `head_status` ne lit que l'état de contrôle ; `noEStep_iff` et `noEStepOf_iff` ramènent les configurations sans pas enrichi à celles sans pas du jalon 1 |
| Mêmes pas sans création de contexte (`run_no_create`) | **non transposé** |
| Aucun pas dès qu'un contexte est en `trap` (`globalStop_no_step`) | `eglobalStop_no_step`, `erun_globalStop`, génériques |
| W9 sous `globalStop` (`witness_w9_global`) | **non rejoué** |
| Les autres contextes gardent les pas du noyau (`localStop_step_iff`) | `elocalStop_step_iff`, générique |
| W9 sous `localStop` (`witness_w9_local`) | **non rejoué** |

Les témoins W9 sont des exécutions sur `refInterface`. Avec `m1Result`, toute exécution du jalon 1
sur une interface est une exécution avec résultats sur la même interface (`estep_iff_kstep`) ;
cela ne les porte pas sur `evalInterface`.

Les deux contre-exemples du jalon 1 proprement dits sont ceux de A4, transposés.

## 9. Témoins

Chaque témoin établit la non-vacuité d'une conjonction ; aucun ne remplace une preuve générale.

| Témoin | Pour | Ce qu'il établit | Jumeau |
|---|---|---|---|
| `exitFails_counterexample_res` | A4 | configuration sans pas enrichi, dans aucune des quatre situations | — (contre-exemple) |
| `staleIdentity_counterexample_res` | A4 | le pas d'un autre contexte change `q_0` quand l'identité créée n'est pas fraîche | `create_fresh` |
| `witness_class_reads_store` | A9 | sous un contrat qui lit `V`, `reject` avec le magasin vide | `ok` avec un magasin qui a le contenu |
| `witness_wait_class` | A12 | `join(1)` légal et non activable, puis activable, sans pas du créateur | le second état |
| `witness_illFormed` | A15 | `readShared` sans observation sous `emptyContract` | la même requête sous `wK`, un pas pour toute observation |
| `witness_observe_atomic` | A17 | succès du noyau refusé par C42 | lecture par la racine |
| `witness_controller_access` | A17 | succès du noyau refusé par C22.4 | lecture avant `newMutex` |
| `witness_write_contract` | A19 | `write` de 5 accepté par la référence, refusé par le contrat | `write` de 1 |
| `witness_cas_contracts` | A22 | domaines sous contrat fort et sous contrat faible | l'un pour l'autre |
| `witness_region_product` | A24 | les quatre couples sur deux unités `Atomic` | — |
| `witness_mixed_region` | A32 | région `{1, 5}` : 1 observé, 7 lu dans `V` | depuis le magasin vide : composante absente |
| `witness_rmw_result` | cas 38 de l'annexe B de B1.4 | même requête, même état : observation 0 → (0, 1) ; observation 1 → (1, 0) | l'une pour l'autre |
| `witness_cas_failure` | CAS en échec | pas d'opération, résultat (0, échec), état hérité inchangé, contexte fini | observation 1 : (1, succès) |
| `witness_untouched` | A30 | `Untouched` est satisfiable | — |
| `witness_write_then_read` | A30 | les hypothèses de `write_then_read` sont satisfiables | — |
| `witness_avail_store_free` | A9 | l'hypothèse de `ctlClass_store_free` est satisfiable | — |
| `witness_local_typed` | H3 | programmes (b) et (c) sous deux contrats | les deux contrats |

Habitation des hypothèses et des structures d'hypothèses :

| Hypothèse | Témoin d'habitation |
|---|---|
| `TyContract.Inhabited` | `natContract_inhabited` |
| `EReq.WF` | `wf_of_inhabited` ; `witness_illFormed` (quatrième conjoint) |
| `TypeContracts.StoreFree` | `fragContracts_storeFree` |
| `OpInterface.StepFunctional` | `evalInterface_stepFunctional` |
| `OpInterface.Regular` | `evalInterface_regular` |
| `ECtxInv` | `ectxInv_init`, `epreExec_ectxInv` |
| prémisse de fraîcheur de `estep_other` | `estep_other_ref`, `create_fresh` |
| `EReq.ValidOperands` ; hypothèse de `rmw_written_valid` | `witness_rmw_result` (premier conjoint) |
| `Untouched` | `witness_untouched` |
| hypothèses de `write_then_read` | `witness_write_then_read` |
| disponibilité indépendante de `V` (`ctlClass_store_free`) | `witness_avail_store_free` |
| `SafeStep` | jumeaux de `witness_observe_atomic` et `witness_controller_access` |
| branche succès, branche échec (`cas_success`, `cas_failure`) | `witness_cas_contracts`, `witness_cas_failure` |
| `EPreExec` | `wPreExec`, sur chaque ordonnancement des témoins |
| `SafeConcurrentTrace` (`safeConcurrentTrace_local`) | témoins de la base (`Ern/ConcurrencyModel/WitnessSafe.lean`) ; non rejoués |

`#check` des théorèmes du module qui ne sont pas donnés en section 5, puis le source complet.

**`wPreExec`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.wPreExec` :

```text
@wPreExec : ∀ {D : DeferredV} {p : Prog (wI D)} {ms : List (Move (wI D))} {pol : TrapPolicy},
  wOk D p ms pol = true →
    EPreExec (noRealFail (wI D)) (evalResult kAtomic mutexLayout wK wT D) pol atomicStatics (fun x => none) p
      (wTrace D p ms pol) (wFinal D p ms pol)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_cas_failure`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_cas_failure` :

```text
witness_cas_failure : ∀ (D : DeferredV) (pol : TrapPolicy),
  wOk D (WCas.prog D) [emv D 0] pol = true ∧
    tags (wTrace D (WCas.prog D) [emv D 0] pol) = [(0, StepTag.op)] ∧
      (wFinal D (WCas.prog D) [emv D 0] pol).envAt 0 0 = some 0 ∧
        (wFinal D (WCas.prog D) [emv D 0] pol).envAt 0 1 = some 0 ∧
          (wFinal D (WCas.prog D) [emv D 0] pol).st.fst = (v0, [], []) ∧
            (wFinal D (WCas.prog D) [emv D 0] pol).Finished 0 ∧
              wOk D (WCas.prog D) [emv D 0 fun x => 1] pol = true ∧
                tags (wTrace D (WCas.prog D) [emv D 0 fun x => 1] pol) = [(0, StepTag.op)] ∧
                  (wFinal D (WCas.prog D) [emv D 0 fun x => 1] pol).envAt 0 0 = some 1 ∧
                    (wFinal D (WCas.prog D) [emv D 0 fun x => 1] pol).envAt 0 1 = some 1 ∧
                      (wFinal D (WCas.prog D) [emv D 0 fun x => 1] pol).Finished 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_rmw_result`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_rmw_result` :

```text
witness_rmw_result : ∀ (D : DeferredV) (pol : TrapPolicy),
  EReq.ValidOperands kAtomic wK (EReq.rmw 0 1 MemOrder.seqCst fun v => 1 - v) ∧
    wOk D (WRmw.prog D) [emv D 0] pol = true ∧
      tags (wTrace D (WRmw.prog D) [emv D 0] pol) = [(0, StepTag.op)] ∧
        (wFinal D (WRmw.prog D) [emv D 0] pol).envAt 0 0 = some 0 ∧
          (wFinal D (WRmw.prog D) [emv D 0] pol).envAt 0 1 = some 1 ∧
            wOk D (WRmw.prog D) [emv D 0 fun x => 1] pol = true ∧
              (wFinal D (WRmw.prog D) [emv D 0 fun x => 1] pol).envAt 0 0 = some 1 ∧
                (wFinal D (WRmw.prog D) [emv D 0 fun x => 1] pol).envAt 0 1 = some 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_local_typed`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_local_typed` :

```text
witness_local_typed : ∀ (D : DeferredV) (pol : TrapPolicy),
  WLocal.ok 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol = true ∧
    (WLocal.final 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol).PendingReject 0 ∧
      WLocal.ok 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol = true ∧
        (WLocal.final 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol).PendingReject 0 ∧
          (¬∃ o, o.val = 5) ∧ ¬∃ o, o.val = 9
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Source complet de `formal/Ern/ControlFlow/EvalWitnesses.lean` à la tête de code. Le contrat typé
des témoins (`natContract`, `natVal`, `natPick`) et l'exécuteur sont dans `EvalExecutor.lean`,
donné en annexe A.

```lean
import Ern.ControlFlow.EvalExecutor
import Ern.ControlFlow.EvalSafe
import Ern.ControlFlow.Counterexamples
import Ern.ControlFlow.LocalSoundness
import Ern.ConcurrencyModel.WitnessLegality
import Ern.ConcurrencyModel.WitnessMutex

/-!
# Evaluation model: witnesses

Witnesses and counterexamples of the statements of the evaluation model (sections B1.4.1.1 to
B1.4.1.5 and B1.4.7 of the design text, which is not normative). Each witness establishes that a
conjunction is satisfiable, and each rejection has an accepted twin. The states are those of the
witnesses of the concurrency model (`v0`, `v1`, `m2`); the runs are built by the executable check
(`Ern.ControlFlow.EvalExecutor`) from the initial state of Spec 1 §47. The expected verdict of a
witness comes from the clause it cites, never from the model. The effect on the logical store of
the requests of `EReq.Deferred` is a variable of every witness: none interprets it.

* `exitFails_counterexample_res`, `staleIdentity_counterexample_res`: the counterexamples of the
  control infrastructure on the step relation with results.
* `witness_class_reads_store`: a type contract that reads the logical store.
* `witness_wait_class`: the class of a pending request changes during a wait (C8).
* `witness_illFormed`: a request whose observation domain is empty.
* `witness_observe_atomic`, `witness_controller_access`: successes of the kernel that the safe
  interface excludes (C42, C22.4).
* `witness_write_contract`: a write refused by its type contract (Spec 1 §67.3).
* `witness_cas_contracts`: a strong and a weak contract of the compare-and-exchange (C39).
* `witness_region_product`: an ordinary read of two `Atomic` units (C36).
* `witness_mixed_region`: an ordinary read of an `Atomic` unit and of a leaf that is not `Atomic`.
* `witness_rmw_result`: an RMW whose result binds the observation of its step (C39).
* `witness_cas_failure`: a compare-and-exchange whose comparison fails (C39).
* `witness_untouched`, `witness_write_then_read`, `witness_avail_store_free`: the hypotheses of
  the statements on the logical store are satisfiable.
* `witness_local_typed`: the programs (b) and (c) of the local soundness witnesses of the control
  infrastructure, on the enriched instance (B1.1.9).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The counterexamples of the control infrastructure (B1.2.5, B1.3.3) -/

/-- **B1.2.5, B1.3.9 without `OpInterface.Regular`, on the step relation with results**: the
configuration `exitFailsCfg` has no step with results under either reading of the scope of a
trap, whatever the result function, and is in none of the situations of a configuration without a
step (`exitFails_counterexample`). -/
theorem exitFails_counterexample_res (R : ResultFn exitFails) (pol : TrapPolicy) :
    exitFailsCfg.Scoped ∧
    (∀ l cfg', ¬ EStepP (noRealFail exitFails) R pol exitFailsCfg l cfg') ∧
    ¬ exitFailsCfg.Finished 0 ∧ ¬ exitFailsCfg.Trapped 0 ∧ ¬ exitFailsCfg.PendingReject 0 ∧
    ¬ exitFailsCfg.LegalWait 0 ∧ ¬ pol.Halts exitFailsCfg ∧ ¬ exitFails.Regular := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, h10⟩ := exitFails_counterexample pol
  exact ⟨h1, noEStep_iff.2 h2, h3, h4, h5, h6, h7, h10⟩

/-- **B1.3.3 without the premise of `estep_other`, on the step relation with results**: on
`staleIdentity`, a step of context 1, the creation of a context to which the interface gives the
identity 0, changes the control state of context 0, whatever the result function
(`staleIdentity_counterexample`). -/
theorem staleIdentity_counterexample_res (R : ResultFn staleIdentity) :
    ∃ cfg' : Config staleIdentity,
      EStep (noRealFail staleIdentity) R staleCfg (.op 1 ReqKind.create () 0) cfg' ∧
      staleCfg.thr 0 = some staleThread ∧ cfg'.thr 0 ≠ some staleThread := by
  refine ⟨_, .op (th := ⟨.run (.spawn (fun _ => ⟨ReqKind.create, rfl⟩) .trap .skip none), [],
    Env.empty, false⟩) (h := some .trap) (st' := ()) rfl rfl rfl (.inl id) rfl rfl, rfl, ?_⟩
  intro h
  have h' := congrArg (fun o : Option (Thread staleIdentity) => o.map fun th => th.kont.length) h
  exact absurd (show (some 1 : Option Nat) = some 0 from h') (by decide)

/-! ## Shared material -/

/-- The types of the units of the witnesses: the `Atomic` leaves 1 and 2 of `kAtomic` hold the
values below 2; the type of every other leaf admits every value. -/
def wTy (l : Nat) : Nat := if l = 1 ∨ l = 2 then 2 else 0

/-- The typed contract of the witnesses on `kAtomic`, with a strong compare-and-exchange. -/
abbrev wK : TyContract := natContract wTy true

/-- The type contracts of the witnesses: those of the fragment. -/
abbrev wT : TypeContracts := fragContracts kAtomic wK

/-- The enriched instance of the witnesses, for an effect `D` of the deferred requests on the
logical store. -/
abbrev wI (D : DeferredV) : OpInterface := evalInterface kAtomic mutexLayout wK wT D

/-- An operation with a fixed ordinary request, an optional binding of its result, and the failure
handling `trap`. -/
def erq (D : DeferredV) (r : EReq) (hr : eKind r = .plain := by rfl) (x : Option Nat := none) :
    Prog (wI D) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) x .trap

/-- A move of context `c` supplying the value `g l` for the unit `l` (and the failure branch of a
compare-and-exchange whose comparison fails). -/
def emv (D : DeferredV) (c : Nat) (g : Nat → Nat := fun _ => 0) : Move (wI D) :=
  ⟨c, natPick kAtomic wTy true g false⟩

/-- The initial configuration of a program on the statics of `kAtomic`, with an empty logical
store. -/
def wInit (D : DeferredV) (p : Prog (wI D)) : Config (wI D) :=
  evalInit kAtomic mutexLayout wK wT D atomicStatics (fun _ => none) p

/-- The executor follows the schedule, with the results of the enriched instance and no
realization failure. -/
def wOk (D : DeferredV) (p : Prog (wI D)) (ms : List (Move (wI D))) (pol : TrapPolicy) : Bool :=
  (evalIExec kAtomic mutexLayout wK wT D).eok (noRealFail (wI D))
    (evalResult kAtomic mutexLayout wK wT D) pol (wInit D p) ms

/-- The trace of that run. -/
def wTrace (D : DeferredV) (p : Prog (wI D)) (ms : List (Move (wI D))) (pol : TrapPolicy) :
    List (StepLabel (wI D) × Config (wI D)) :=
  (evalIExec kAtomic mutexLayout wK wT D).etrace (noRealFail (wI D))
    (evalResult kAtomic mutexLayout wK wT D) pol (wInit D p) ms

/-- The last configuration of that run. -/
def wFinal (D : DeferredV) (p : Prog (wI D)) (ms : List (Move (wI D))) (pol : TrapPolicy) :
    Config (wI D) :=
  (evalIExec kAtomic mutexLayout wK wT D).efinal (noRealFail (wI D))
    (evalResult kAtomic mutexLayout wK wT D) pol (wInit D p) ms

/-- A schedule the executable check follows gives an enriched pre-execution (B1.1.8,
B1.4.1.1). -/
theorem wPreExec {D : DeferredV} {p : Prog (wI D)} {ms : List (Move (wI D))} {pol : TrapPolicy}
    (h : wOk D p ms pol = true) :
    EPreExec (noRealFail (wI D)) (evalResult kAtomic mutexLayout wK wT D) pol atomicStatics
      (fun _ => none) p (wTrace D p ms pol) (wFinal D p ms pol) :=
  IExec.erun_of_ok _ _ _ h

/-! ## A type contract that reads the logical store (Spec 1 §66.3; B1.4.1.2) -/

/-- A type contract of the ordinary read that reads the logical store: every leaf read that is
not `Atomic` has a content. It does not satisfy `TypeContracts.StoreFree`: it is the contract of
a counterexample, not a contract of the fragment. -/
def storeContracts (ks : KShared) : TypeContracts where
  readOK _ V _ _ ls := ∀ l ∈ ls, ¬ AtomicLeaf ks l → (V l).isSome = true
  writeOK _ _ _ _ _ _ := True
  readDec _ _ _ _ _ := inferInstance
  writeDec _ _ _ _ _ _ := inferInstanceAs (Decidable True)

/-- **Counterexample to the independence of the class from the logical store without
`TypeContracts.StoreFree`** (B1.4.1.2; Spec 1 §66.3). Under `storeContracts`, the ordinary read of
leaf 5 through the root authority, from the same inherited state: with a store that has a content
for the leaf the request is of class `ok`; with the empty store it is of class `reject` and has no
successful step. The contract is kept: the hypothesis `StoreFree` is necessary, and the contracts
of the fragment satisfy it (`fragContracts_storeFree`). -/
theorem witness_class_reads_store (D : DeferredV)
    (o : EObs kAtomic wK (.kernel (.read 0 [5]) ())) :
    ¬ (storeContracts kAtomic).StoreFree ∧
    (∃ st', EvalStep kAtomic mutexLayout wK (storeContracts kAtomic) D (.kernel (.read 0 [5]) ())
      0 o ((v0, [], []), fun _ => some 0) st') ∧
    (evalInterface kAtomic mutexLayout wK (storeContracts kAtomic) D).reject
      (.kernel (.read 0 [5]) ()) 0 o ((v0, [], []), fun _ => none) ∧
    ¬ ∃ st', EvalStep kAtomic mutexLayout wK (storeContracts kAtomic) D
      (.kernel (.read 0 [5]) ()) 0 o ((v0, [], []), fun _ => none) st' := by
  have hno : ¬ (storeContracts kAtomic).Permits (.kernel (.read 0 [5]) ()) 0 (v0, [], [])
      (fun _ => none) :=
    fun h => Bool.noConfusion (h 5 (List.mem_singleton_self 5) (by decide))
  refine ⟨fun h => ?_, ?_, .inl hno, (contract_reject hno).2.1⟩
  · exact hno ((h (v0, [], []) (fun _ => some 0) (fun _ => none) 0 0 [5]).1.1
      fun _ _ _ => rfl)
  · exact evalStep_exists_iff.2 ⟨fun _ _ _ => rfl, _, .kernel ⟨_, .ok (by decide), rfl⟩⟩

/-! ## The class of a pending request changes during a wait (C8; B1.4.1.5) -/

namespace WJoin

/-- `d := spawn(skip)`, then `join(d)` (C4, C8): the identity of the created context is the
result of the `spawn`. -/
def prog (D : DeferredV) : Prog (wI D) :=
  .seq (.spawn (fun _ => ⟨.spawn [] [], rfl⟩) .trap .skip (some 0))
    (.op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap)

/-- The creator runs to its `join`. -/
def toJoin (D : DeferredV) : List (Move (wI D)) := [emv D 0, emv D 0, emv D 0]

/-- The created context runs its body and terminates (C7). -/
def childEnds (D : DeferredV) : List (Move (wI D)) := [emv D 1, emv D 1]

end WJoin

set_option maxHeartbeats 1000000 in
/-- **Witness: the class of a pending request changes during a wait** (C8; B1.4.1.5). The creator
is in front of `join(1)`, the identity that the `spawn` returned, while context 1 is live: the
request is legal and not enabled, and the creator waits (`LegalWait`). After the steps of context
1 alone, which runs `terminate` (C7), the creator is in front of the same request
(`erun_same_request`), which now has a successful step: the creator no longer waits. Fragment:
both readings of the scope of a trap, every effect of the deferred requests on the store. -/
theorem witness_wait_class (D : DeferredV) (pol : TrapPolicy) :
    wOk D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D ++ [emv D 0]) pol = true ∧
    (wFinal D (WJoin.prog D) (WJoin.toJoin D) pol).Fronts 0 (.join 1) ∧
    (wFinal D (WJoin.prog D) (WJoin.toJoin D) pol).LegalWait 0 ∧
    (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).Fronts 0 (.join 1) ∧
    (∃ st', EvalStep kAtomic mutexLayout wK wT D (.join 1) 0 ()
      (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).st st') ∧
    ¬ (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).LegalWait 0 := by
  have hf₁ : (wFinal D (WJoin.prog D) (WJoin.toJoin D) pol).Fronts 0 (.join 1) :=
    fronts_of_front? (by cases pol <;> rfl)
  have hf₂ : (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).Fronts 0
      (.join 1) := fronts_of_front? (by cases pol <;> rfl)
  have hstep : ∃ st', EvalStep kAtomic mutexLayout wK wT D (.join 1) 0 ()
      (wFinal D (WJoin.prog D) (WJoin.toJoin D ++ WJoin.childEnds D) pol).st st' :=
    step_of_evalStep? _ _ _ _ _ (by cases pol <;> rfl)
  refine ⟨by cases pol <;> rfl, hf₁, ⟨.join 1, hf₁, fun _ => ⟨trivial, ?_⟩⟩, hf₂, hstep, ?_⟩
  · show JoinNotEnabled (wFinal D (WJoin.prog D) (WJoin.toJoin D) pol).st.1.1 0 1
    unfold JoinNotEnabled
    exact of_decide_eq_true (by cases pol <;> rfl)
  · rintro ⟨r, hf, hn⟩
    cases fronts_unique hf hf₂
    obtain ⟨st', hs⟩ := hstep
    exact (step_not_fail hs).2.2 (hn ())

/-! ## A request that is not well formed (B1.4.7) -/

/-- A typed contract without any valid value: a witness of an empty observation domain. -/
def emptyContract : TyContract where
  Ty := Unit
  tyOf _ := ()
  Valid _ _ := False
  Match _ _ _ := True
  Strong := true
  validDec _ _ := inferInstanceAs (Decidable False)
  matchDec _ _ _ := inferInstanceAs (Decidable True)

/-- **Witness: a request that is not well formed** (B1.4.7, B1.4.1.2). Under `emptyContract`, the
`readShared` of leaf 1 is not well formed: its observation domain is empty, and it has no
successful step, for want of an observation; it is of class `ok` by no vacuity (`ok_wf`). Twin:
under the contract of the witnesses the same request is well formed and has a successful step
from `v0` for every observation of its domain (C37). Fragment: every type contracts, every
store. -/
theorem witness_illFormed (T : TypeContracts) (D : DeferredV) (V : VStore) :
    ¬ (EReq.readShared 0 1 .seqCst).WF kAtomic emptyContract ∧
    (EObs kAtomic emptyContract (.readShared 0 1 .seqCst) → False) ∧
    (¬ ∃ (o : EObs kAtomic emptyContract (.readShared 0 1 .seqCst)) (st' : EState),
      EvalStep kAtomic mutexLayout emptyContract T D (.readShared 0 1 .seqCst) 0 o
        ((v0, [], []), V) st') ∧
    (EReq.readShared 0 1 .seqCst).WF kAtomic wK ∧
    ∀ o : EObs kAtomic wK (.readShared 0 1 .seqCst),
      ∃ st', EvalStep kAtomic mutexLayout wK T D (.readShared 0 1 .seqCst) 0 o
        ((v0, [], []), V) st' :=
  ⟨fun ⟨_, h⟩ => h, fun o => o.2, fun ⟨o, _⟩ => o.2, natContract_inhabited wTy true _,
    fun _ => evalStep_exists_iff.2 ⟨trivial, _, .readShared (.ok (by decide))⟩⟩

/-! ## Successes of the kernel that the safe interface excludes (C42, C22.4; B1.4.1.2) -/

/-- **Witness: an ordinary read of an `Atomic` unit under `Observe`** (C42; B1.4.1.2). After
`derive(root, Observe, {1})`, the ordinary read of the `Atomic` leaf 1 through the `Observe`
authority 1 is a success of the kernel (Spec 1 §66), and no step of the safe interface: the rule
of C42 does not hold (`witness_d12`). Twin: in the initial state the same read through the root
authority, exercisable in `Modify`, is a step of the safe interface. Fragment: every provider
metadata, every store, every observation. -/
theorem witness_observe_atomic (pm : ProviderMeta) (D : DeferredV) (V : VStore)
    (o : EObs kAtomic wK (.kernel (.read 1 [1]) ())) :
    (∃ st', EvalStep kAtomic mutexLayout wK wT D (.kernel (.read 1 [1]) ()) 0 o
      ((v1, [], []), V) st') ∧
    (∀ st', ¬ SafeStep pm kAtomic mutexLayout wK wT D (.kernel (.read 1 [1]) ()) 0 o
      ((v1, [], []), V) st') ∧
    ∃ st', SafeStep pm kAtomic mutexLayout wK wT D (.kernel (.read 0 [1]) ()) 0 o
      ((v0, [], []), V) st' := by
  refine ⟨evalStep_exists_iff.2 ⟨trivial, _, .kernel witness_d12.2.2.1⟩,
    fun st' h => witness_d12.2.2.2.1 h.2.2.1,
    ⟨((v0, [], []), _), ⟨trivial, .kernel witness_d12.2.2.2.2.1, rfl⟩, ?_,
      witness_d12.2.2.2.2.2, trivial⟩⟩
  show EncapStep pm kAtomic mutexLayout (v0, [], []) (.kernel 0 (.read 0 [1])) (v0, [], [])
  exact ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩

/-- The typed contract of the witness on `kMutex`: every value is valid. -/
abbrev mK : TyContract := natContract (fun _ => 0) true

/-- **Witness: an access to the controller of a mutex** (C22.4; B1.4.1.2). On the reference
mutex with its entry, the ordinary read of the controller `lock` through the root authority of
the mutex is a success of the kernel (Spec 1 §66), and no step of the safe interface: the
restriction of C22.4 does not hold (corpus case R28). Twin: the same read before `newMutex`, when
the registry has no entry, is a step of the safe interface. Fragment: every provider metadata,
every store, every observation. -/
theorem witness_controller_access (pm : ProviderMeta) (D : DeferredV) (V : VStore)
    (o : EObs kMutex mK (.kernel (.read 0 [2]) ())) :
    (∃ st', EvalStep kMutex mutexLayout mK (fragContracts kMutex mK) D
      (.kernel (.read 0 [2]) ()) 0 o ((m2, regFree, []), V) st') ∧
    (∀ st', ¬ SafeStep pm kMutex mutexLayout mK (fragContracts kMutex mK) D
      (.kernel (.read 0 [2]) ()) 0 o ((m2, regFree, []), V) st') ∧
    ∃ st', SafeStep pm kMutex mutexLayout mK (fragContracts kMutex mK) D
      (.kernel (.read 0 [2]) ()) 0 o ((m2, [], []), V) st' := by
  have hl : ∀ reg : SyncReg, LStep kMutex mutexLayout (.kernel 0 (.read 0 [2])) (m2, reg, [])
      (m2.set (m2.view 0), reg, []) := fun _ => .kernel ⟨_, .ok (by decide), rfl⟩
  have hno : ¬ ControllerRestriction pm mutexLayout (m2, regFree, []) (.kernel 0 (.read 0 [2]))
      (m2.set (m2.view 0), regFree, []) := by decide_ctl
  have hat : AtomicOrdinaryOK kMutex m2 (.kernel 0 (.read 0 [2])) := by
    intro l hl _
    rw [List.mem_singleton.1 hl]
    exact ⟨by decide, by decide⟩
  refine ⟨evalStep_exists_iff.2 ⟨trivial, _, hl regFree⟩, fun st' h => ?_,
    ⟨((m2.set (m2.view 0), [], []), _), ⟨trivial, hl [], rfl⟩, ?_, hat, trivial⟩⟩
  · exact hno ((ctlRestriction_succ pm h.1.2.1 (hl regFree)).1 h.2.1.2.1)
  · show EncapStep pm kMutex mutexLayout (m2, [], []) (.kernel 0 (.read 0 [2]))
      (m2.set (m2.view 0), [], [])
    exact ⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩

/-! ## A write refused by its type contract (Spec 1 §67.3; B1.4.7) -/

/-- **Witness: a write refused by its type contract** (Spec 1 §67.3; B1.4.7). The ordinary write
of the `Atomic` leaf 1 through the root authority satisfies the preconditions of the reference
machine (`Write3Pre`), whose label does not carry the content. With the content 5, which is not a
valid value of the type of the unit, the type contract fails: the request is of class `reject`
and has no successful step. Twin: with the valid content 1 the request has a successful step.
The preconditions of the reference machine do not imply the type contract. Fragment: every
store. -/
theorem witness_write_contract (D : DeferredV) (V : VStore) :
    Write3Pre (v0.view 0) 0 [1] ∧
    (∃ s', LStep kAtomic mutexLayout (.kernel 0 (.write 0 [1])) (v0, [], []) s') ∧
    (wI D).reject (.kernel (.write 0 [1]) fun _ => 5) 0 () ((v0, [], []), V) ∧
    (¬ ∃ st', EvalStep kAtomic mutexLayout wK wT D (.kernel (.write 0 [1]) fun _ => 5) 0 ()
      ((v0, [], []), V) st') ∧
    ∃ st', EvalStep kAtomic mutexLayout wK wT D (.kernel (.write 0 [1]) fun _ => 1) 0 ()
      ((v0, [], []), V) st' := by
  have hl : LStep kAtomic mutexLayout (.kernel 0 (.write 0 [1])) (v0, [], [])
      (v0.set (write3Eff (v0.view 0) [1]), [], []) := .kernel ⟨_, .ok (by decide), rfl⟩
  have hno : ¬ wT.Permits (.kernel (.write 0 [1]) fun _ => 5) 0 (v0, [], []) V := fun h =>
    absurd (h 1 (List.mem_singleton_self 1) (by decide)) (by decide)
  refine ⟨by decide, ⟨_, hl⟩, .inl hno, (contract_reject hno).2.1,
    evalStep_exists_iff.2 ⟨fun l hl' _ => ?_, _, hl⟩⟩
  rw [List.mem_singleton.1 hl']
  exact Or.inr (by decide : (1 : Nat) < 2)

/-! ## Strong and weak compare-and-exchange (C39; B1.4.7) -/

/-- **Witness: a strong and a weak contract of the compare-and-exchange** (C39; B1.4.7). For the
compare-and-exchange of leaf 1 expecting 1, the observation domain is inhabited under both
contracts: the success branch with the observed value 1, and the failure branch with the observed
value 0. The failure branch with the observed value 1, a failure although the comparison holds,
is an observation of the weak contract and not of the strong one. The strength is a parameter of
the contract: neither is the compare-and-exchange of the language. -/
theorem witness_cas_contracts :
    (∃ o : EObs kAtomic (natContract wTy true) (.cas 0 1 .seqCst .seqCst 1 0), o.1 = (1, true)) ∧
    (∃ o : EObs kAtomic (natContract wTy true) (.cas 0 1 .seqCst .seqCst 1 0), o.1 = (0, false)) ∧
    (¬ ∃ o : EObs kAtomic (natContract wTy true) (.cas 0 1 .seqCst .seqCst 1 0),
      o.1 = (1, false)) ∧
    (∃ o : EObs kAtomic (natContract wTy false) (.cas 0 1 .seqCst .seqCst 1 0), o.1 = (1, true)) ∧
    (∃ o : EObs kAtomic (natContract wTy false) (.cas 0 1 .seqCst .seqCst 1 0),
      o.1 = (0, false)) ∧
    ∃ o : EObs kAtomic (natContract wTy false) (.cas 0 1 .seqCst .seqCst 1 0),
      o.1 = (1, false) := by
  refine ⟨⟨⟨(1, true), Or.inr (by decide : (1 : Nat) < 2), fun _ => rfl, fun _ _ => rfl⟩, rfl⟩,
    ⟨⟨(0, false), Or.inr (by decide : (0 : Nat) < 2), fun h => Bool.noConfusion h,
      fun _ h => absurd h (by decide)⟩, rfl⟩, ?_,
    ⟨⟨(1, true), Or.inr (by decide : (1 : Nat) < 2), fun _ => rfl, fun _ _ => rfl⟩, rfl⟩,
    ⟨⟨(0, false), Or.inr (by decide : (0 : Nat) < 2), fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h⟩, rfl⟩,
    ⟨⟨(1, false), Or.inr (by decide : (1 : Nat) < 2), fun h => Bool.noConfusion h,
      fun h => Bool.noConfusion h⟩, rfl⟩⟩
  rintro ⟨o, e⟩
  have h : o.1.2 = true := o.2.2.2 rfl (congrArg Prod.fst e)
  rw [e] at h
  cases h

/-! ## An ordinary read of two `Atomic` units (C36; B1.4.7) -/

/-- **Witness: an ordinary read of two `Atomic` units** (C36; B1.4.7). The ordinary read of the
`Atomic` leaves 1 and 2 through the root authority, from one state: each of the four pairs of
valid values is the pair of components of an observation, the request has a successful step with
it, and its result holds the two values. The components are independent: the domain is the
product, and there is no global snapshot. Fragment: every store. -/
theorem witness_region_product (D : DeferredV) (V : VStore) :
    ∀ p ∈ [((0 : Nat), (0 : Nat)), (0, 1), (1, 0), (1, 1)],
      ∃ o : EObs kAtomic wK (.kernel (.read 0 [1, 2]) ()),
        (∃ st', EvalStep kAtomic mutexLayout wK wT D (.kernel (.read 0 [1, 2]) ()) 0 o
          ((v0, [], []), V) st') ∧
        resultOf kAtomic wK (.kernel (.read 0 [1, 2]) ()) o (v0, [], []) V =
          .vals [some p.1, some p.2] := by
  have hl : LStep kAtomic mutexLayout (.kernel 0 (.read 0 [1, 2])) (v0, [], [])
      (v0.set (v0.view 0), [], []) := .kernel ⟨_, .ok (by decide), rfl⟩
  intro p hp
  refine ⟨fun l _ _ => natVal (wTy l) (if l = 1 then p.1 else p.2),
    evalStep_exists_iff.2 ⟨trivial, _, hl⟩, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> rfl

/-! ## An ordinary read of a mixed region (B1.4.1.4) -/

namespace WMixed

/-- An ordinary write of 7 in leaf 5, which is not `Atomic`, then an ordinary read of the region
of the `Atomic` leaf 1 and of leaf 5, whose result is bound from variable 0. -/
def prog (D : DeferredV) : Prog (wI D) :=
  .seq (erq D (.kernel (.write 0 [5]) fun _ => 7))
    (erq D (.kernel (.read 0 [1, 5]) ()) (x := some 0))

/-- The context writes. -/
def toRead (D : DeferredV) : List (Move (wI D)) := [emv D 0, emv D 0, emv D 0]

/-- The context reads, observing the value 1 for the `Atomic` leaf 1. -/
def reads (D : DeferredV) : List (Move (wI D)) := [emv D 0 fun _ => 1]

end WMixed

/-- **Witness: an ordinary read of a mixed region** (B1.4.1.4; Spec 1 §66, §67; C36). After the
ordinary write of 7 in leaf 5, which is not `Atomic`, the logical store holds 7 for it and
nothing for the `Atomic` leaf 1. The ordinary read of the region `{1, 5}` then returns, for leaf
1, the value 1 that its step observes, and for leaf 5 the content 7 of the store: variables 0 and
1 hold them. Twin: from the empty store the same read returns the observed value for leaf 1 and
no content for leaf 5. Fragment: both readings of the scope of a trap, every effect of the
deferred requests on the store. -/
theorem witness_mixed_region (D : DeferredV) (pol : TrapPolicy) :
    AtomicLeaf kAtomic 1 ∧ ¬ AtomicLeaf kAtomic 5 ∧
    wOk D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol = true ∧
    (wFinal D (WMixed.prog D) (WMixed.toRead D) pol).st.2 5 = some 7 ∧
    (wFinal D (WMixed.prog D) (WMixed.toRead D) pol).st.2 1 = none ∧
    (wFinal D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol).envAt 0 0 = some 1 ∧
    (wFinal D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol).envAt 0 1 = some 7 ∧
    (wFinal D (WMixed.prog D) (WMixed.toRead D ++ WMixed.reads D) pol).Finished 0 ∧
    resultOf kAtomic wK (.kernel (.read 0 [1, 5]) ())
      (natPick kAtomic wTy true (fun _ => 1) false (.kernel (.read 0 [1, 5]) ())) (v0, [], [])
      (fun _ => none) = .vals [some 1, none] :=
  ⟨by decide, by decide, by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl,
    by cases pol <;> rfl, by cases pol <;> rfl, finished_of_status (by cases pol <;> rfl), rfl⟩

/-! ## An RMW whose result binds the observation of its step (C39; B1.4.7) -/

namespace WRmw

/-- An RMW on the `Atomic` leaf 1 through the root authority, with the total modification function
`v ↦ 1 - v`, whose result is bound from variable 0. -/
def prog (D : DeferredV) : Prog (wI D) :=
  erq D (.rmw 0 1 .seqCst fun v => 1 - v) (x := some 0)

end WRmw

/-- **Witness: an RMW whose result binds the observation of its step** (C39; B1.4.7). The request
carries no observed value. With the observation 0 its step returns the observed value 0 and the
written value 1; with the observation 1, the observed value 1 and the written value 0: the
written value is the image of the observation of the same step, and the request and the state
are the same. Every such step leaves the inherited state unchanged (`shared_state`), and the
modification function keeps the valid values (`EReq.ValidOperands`). Fragment: both readings of
the scope of a trap. -/
theorem witness_rmw_result (D : DeferredV) (pol : TrapPolicy) :
    (EReq.rmw 0 1 .seqCst fun v => 1 - v).ValidOperands kAtomic wK ∧
    wOk D (WRmw.prog D) [emv D 0 fun _ => 0] pol = true ∧
    tags (wTrace D (WRmw.prog D) [emv D 0 fun _ => 0] pol) = [(0, .op)] ∧
    (wFinal D (WRmw.prog D) [emv D 0 fun _ => 0] pol).envAt 0 0 = some 0 ∧
    (wFinal D (WRmw.prog D) [emv D 0 fun _ => 0] pol).envAt 0 1 = some 1 ∧
    wOk D (WRmw.prog D) [emv D 0 fun _ => 1] pol = true ∧
    (wFinal D (WRmw.prog D) [emv D 0 fun _ => 1] pol).envAt 0 0 = some 1 ∧
    (wFinal D (WRmw.prog D) [emv D 0 fun _ => 1] pol).envAt 0 1 = some 0 := by
  refine ⟨fun v _ => ?_, by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl,
    by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl⟩
  show (2 : Nat) = 0 ∨ 1 - v < 2
  omega

/-! ## A compare-and-exchange whose comparison fails (C39) -/

namespace WCas

/-- A compare-and-exchange on the `Atomic` leaf 1 through the root authority, expecting 1 and
replacing by 0, whose result is bound from variable 0. -/
def prog (D : DeferredV) : Prog (wI D) :=
  erq D (.cas 0 1 .seqCst .seqCst 1 0) (x := some 0)

end WCas

/-- **Witness: a compare-and-exchange whose comparison fails** (C39; B1.4.1.5). With the observed
value 0, which is not the expected value 1, the request takes an operation step, not a failure
step: it is a success of the evaluation (`step_not_fail`). Its result is the observed value 0 and
the status of the failure branch; the inherited state is unchanged and the context finishes.
Twin: with the observed value 1 the step is on the success branch and its result is the observed
value 1 and the status of the success branch. Fragment: both readings of the scope of a trap. -/
theorem witness_cas_failure (D : DeferredV) (pol : TrapPolicy) :
    wOk D (WCas.prog D) [emv D 0 fun _ => 0] pol = true ∧
    tags (wTrace D (WCas.prog D) [emv D 0 fun _ => 0] pol) = [(0, .op)] ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 0] pol).envAt 0 0 = some 0 ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 0] pol).envAt 0 1 = some 0 ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 0] pol).st.1 = (v0, [], []) ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 0] pol).Finished 0 ∧
    wOk D (WCas.prog D) [emv D 0 fun _ => 1] pol = true ∧
    tags (wTrace D (WCas.prog D) [emv D 0 fun _ => 1] pol) = [(0, .op)] ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 1] pol).envAt 0 0 = some 1 ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 1] pol).envAt 0 1 = some 1 ∧
    (wFinal D (WCas.prog D) [emv D 0 fun _ => 1] pol).Finished 0 :=
  ⟨by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl,
    by cases pol <;> rfl, finished_of_status (by cases pol <;> rfl), by cases pol <;> rfl,
    by cases pol <;> rfl, by cases pol <;> rfl, by cases pol <;> rfl,
    finished_of_status (by cases pol <;> rfl)⟩

/-! ## The hypothesis on the steps that leave a leaf untouched (B1.4.1.4) -/

/-- **The hypothesis `Untouched` is satisfiable** (B1.4.1.4). The operation step of the ordinary
read of the region `{1, 5}` leaves leaf 5 untouched, whatever the effect of the deferred requests
on the store; and for a request with an uninterpreted effect on the store, here `terminate`, the
hypothesis holds of the parameter that keeps the store. That parameter is a witness of the
hypothesis: it is not the effect of `terminate` on the store. -/
theorem witness_untouched (D : DeferredV) (o : EObs kAtomic wK (.kernel (.read 0 [1, 5]) ()))
    (w : Nat) :
    Untouched (ks := kAtomic) (L := mutexLayout) (K := wK) (T := wT) D 5
      (.op 0 (.kernel (.read 0 [1, 5]) ()) o w) ∧
    ∃ D' : DeferredV, Untouched (ks := kAtomic) (L := mutexLayout) (K := wK) (T := wT) D' 5
      (.op 0 .terminate () w) :=
  ⟨⟨fun _ => rfl, fun h => Bool.noConfusion h⟩,
    ⟨fun _ _ _ _ V => V, fun h => Bool.noConfusion h, fun _ _ _ _ => rfl⟩⟩

/-- **The hypotheses of `write_then_read` are satisfiable** (B1.4.1.4). From the initial
configuration of the program that writes 7 in leaf 5, the operation step of the write exists, and
after it the component of leaf 5 in the result of an ordinary read of the region `{1, 5}` is 7,
whatever the read observes for the `Atomic` leaf 1. The run after the write is empty here; a run
with steps is `witness_mixed_region`. -/
theorem witness_write_then_read (D : DeferredV) (pol : TrapPolicy)
    (o' : (l : Nat) → l ∈ [1, 5] → AtomicLeaf kAtomic l → { v : Nat // wK.Valid (wK.tyOf l) v }) :
    ∃ cfg₁ : Config (wI D),
      EStep (noRealFail (wI D)) (evalResult kAtomic mutexLayout wK wT D)
        (wInit D (erq D (.kernel (.write 0 [5]) fun _ => 7)))
        (.op 0 (.kernel (.write 0 [5]) fun _ => 7) () 0) cfg₁ ∧
      (readVals kAtomic wK cfg₁.st.2 [1, 5] o')[1]? = some (some 7) := by
  have hs : EvalStep kAtomic mutexLayout wK wT D (.kernel (.write 0 [5]) fun _ => 7) 0 ()
      ((v0, [], []), fun _ => none)
      ((v0.set (write3Eff (v0.view 0) [5]), [], []),
        updateV kAtomic D (.kernel (.write 0 [5]) fun _ => 7) 0 () (v0, [], [])
          (v0.set (write3Eff (v0.view 0) [5]), [], []) fun _ => none) :=
    ⟨fun l hl ha => absurd (List.mem_singleton.1 hl ▸ ha) (by decide),
      .kernel ⟨_, .ok (by decide), rfl⟩, rfl⟩
  have hw : EStep (noRealFail (wI D)) (evalResult kAtomic mutexLayout wK wT D)
      (wInit D (erq D (.kernel (.write 0 [5]) fun _ => 7)))
      (.op 0 (.kernel (.write 0 [5]) fun _ => 7) () 0) _ :=
    .op (h := some .trap) rfl rfl hs (.inl id) rfl rfl
  exact ⟨_, hw, write_then_read (pol := pol) hw .nil (List.mem_singleton_self 5) (by decide)
    (fun _ h => absurd h List.not_mem_nil) [1, 5] o' 1 (by decide) rfl⟩

/-- **The hypothesis of `ctlClass_store_free` on the realization parameters is satisfiable**
(B1.3.5, B1.4.1.2): the availability of the parameters without a fallible request does not read
the logical store. -/
theorem witness_avail_store_free (D : DeferredV) (r : EReq) (c : Nat) (s : RefState)
    (V V' : VStore) :
    (noRealFail (wI D)).avail r c (s, V) ↔ (noRealFail (wI D)).avail r c (s, V') :=
  Iff.rfl

/-! ## The local soundness witnesses of the control infrastructure (B1.1.9) -/

namespace WLocal

/-- The typed contract on the contract `W10.kA` of the local soundness witnesses: `bound` is the
type of every unit; `0` admits every value. -/
abbrev lK (bound : Nat) : TyContract := natContract (fun _ => bound) true

/-- The type contracts: those of the fragment. -/
abbrev lT (bound : Nat) : TypeContracts := fragContracts W10.kA (lK bound)

/-- The enriched instance on `W10.kA`. -/
abbrev lI (bound : Nat) (D : DeferredV) : OpInterface :=
  evalInterface W10.kA mutexLayout (lK bound) (lT bound) D

/-- `store(u, v)`: an atomic store of the content `v` on `u` (C39). -/
def write (bound : Nat) (D : DeferredV) (v : Env → Nat) : Prog (lI bound D) :=
  .op (fun env => ⟨.store 0 [0] (some .relaxed) fun _ => v env, rfl⟩) (fun _ => 0) none .trap

/-- `x := readShared(u)`: the result is bound to the variable `x` (C37). -/
def read (bound : Nat) (D : DeferredV) (x : Nat) : Prog (lI bound D) :=
  .op (fun _ => ⟨.readShared 0 0 .relaxed, rfl⟩) (fun _ => 0) (some x) .trap

/-- Program (b): `store(u, v); x := readShared(u); read(buffer[x])`. -/
def progB (bound : Nat) (D : DeferredV) (v : Nat) : Prog (lI bound D) :=
  .seq (write bound D fun _ => v)
    (.seq (read bound D 0)
      (.op (fun env => ⟨.kernel (.read 1 [2 + env 0]) (), rfl⟩) (fun _ => 0) none .trap))

/-- Program (c): `d := spawn(skip); store(u, d); x := readShared(u); join(x)`. -/
def progC (bound : Nat) (D : DeferredV) : Prog (lI bound D) :=
  .seq (.spawn (fun _ => ⟨.spawn [] [], rfl⟩) .trap .skip (some 0))
    (.seq (write bound D fun env => env 0)
      (.seq (read bound D 1) (.op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap)))

/-- A move of context 0 supplying the value `x` where an observation is needed. -/
def lmv (bound : Nat) (D : DeferredV) (x : Nat := 0) : Move (lI bound D) :=
  ⟨0, natPick W10.kA (fun _ => bound) true (fun _ => x) false⟩

/-- Context 0 takes `n` steps, its read observes `x`, and it reaches its next request. -/
def sched (bound : Nat) (D : DeferredV) (n x : Nat) : List (Move (lI bound D)) :=
  List.replicate n (lmv bound D) ++ [lmv bound D x] ++ [lmv bound D]

/-- The executor follows the schedule. -/
def ok (bound : Nat) (D : DeferredV) (p : Prog (lI bound D)) (ms : List (Move (lI bound D)))
    (pol : TrapPolicy) : Bool :=
  (evalIExec W10.kA mutexLayout (lK bound) (lT bound) D).eok (noRealFail (lI bound D))
    (evalResult W10.kA mutexLayout (lK bound) (lT bound) D) pol
    (evalInit W10.kA mutexLayout (lK bound) (lT bound) D W10.statics (fun _ => none) p) ms

/-- The last configuration of that run. -/
def final (bound : Nat) (D : DeferredV) (p : Prog (lI bound D)) (ms : List (Move (lI bound D)))
    (pol : TrapPolicy) : Config (lI bound D) :=
  (evalIExec W10.kA mutexLayout (lK bound) (lT bound) D).efinal (noRealFail (lI bound D))
    (evalResult W10.kA mutexLayout (lK bound) (lT bound) D) pol
    (evalInit W10.kA mutexLayout (lK bound) (lT bound) D W10.statics (fun _ => none) p) ms

end WLocal

set_option maxHeartbeats 1000000 in
/-- **The programs (b) and (c) of the local soundness witnesses, on the enriched instance**
(B1.1.9; Spec 1 §66; C8, C37). Under a typed contract whose type admits every value, the
observation domain of the `readShared` holds 5 and 9: program (b), whose read observes 5, reaches
the ordinary read of the leaf of index 5 of the buffer, which does not exist, of class `reject`
(Spec 1 §66.1); program (c), whose read observes 9, reaches `join(9)`, an identifier unknown to
the execution, of class `reject` (C8). These are the verdicts of `witness_w10_b` and
`witness_w10_c`. Under a contract whose type admits the values below 2 only, neither value is an
observation of the `readShared`: the domain is determined by the contract, and whether a program
is locally sound over it is not stated here. Fragment: both readings of the scope of a trap. -/
theorem witness_local_typed (D : DeferredV) (pol : TrapPolicy) :
    WLocal.ok 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol = true ∧
    (WLocal.final 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol).PendingReject 0 ∧
    WLocal.ok 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol = true ∧
    (WLocal.final 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol).PendingReject 0 ∧
    (¬ ∃ o : EObs W10.kA (WLocal.lK 2) (.readShared 0 0 .relaxed), o.1 = 5) ∧
    ¬ ∃ o : EObs W10.kA (WLocal.lK 2) (.readShared 0 0 .relaxed), o.1 = 9 := by
  have hb : (WLocal.final 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol).st.1 =
      (writeSharedCEff (SC.ofS3 (S3.init W10.statics)) 0 [0], [], []) := by cases pol <;> rfl
  have hc : (WLocal.final 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol).st.1 =
      (writeSharedCEff (spawnEff (SC.ofS3 (S3.init W10.statics)) 0 [] []) 0 [0], [], []) := by
    cases pol <;> rfl
  refine ⟨by cases pol <;> rfl,
    ⟨.kernel (.read 1 [7]) (), fronts_of_front? (by cases pol <;> rfl), fun _ => .inr ?_⟩,
    by cases pol <;> rfl,
    ⟨.join 9, fronts_of_front? (by cases pol <;> rfl), fun _ => .inr ?_⟩,
    fun ⟨o, e⟩ => ?_, fun ⟨o, e⟩ => ?_⟩
  · show opStepC W10.kA.toK (.read 1 [7]) 0
      (WLocal.final 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol).st.1.1 .reject
    rw [hb]
    exact ⟨.reject, .reject (by decide), rfl⟩
  · show JoinReject (WLocal.final 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol).st.1.1 0 9
    rw [hc]
    unfold JoinReject
    decide
  · have h : (2 : Nat) = 0 ∨ o.1 < 2 := o.2
    rw [e] at h
    exact absurd h (by decide)
  · have h : (2 : Nat) = 0 ∨ o.1 < 2 := o.2
    rw [e] at h
    exact absurd h (by decide)

end Ern.ControlFlow
```

## 10. Table des résultats

Les seize sortes de requêtes de `RefReq`. Pour la sorte `kernel`, une ligne par opération. « Lié »
dit ce que `evalResult` rend et que le pas lie à partir de la variable de l'opération.

| Sorte | Opération | Rend | Justification |
|---|---|---|---|
| `kernel` | `derive` (O1) | une identité | l'autorité créée est désignée par les requêtes suivantes ; son indice dépend de l'état, que d'autres contextes changent |
| `kernel` | `split` (O2) | une identité par région | idem |
| `kernel` | `release` (O3) | rien | B1.4.1.3 : peut achever sans identité nouvelle |
| `kernel` | `transfer` (O4) | rien | aucune identité créée ; l'effet sur `V` est différé |
| `kernel` | `depend` (O5) | rien | effet sur les ancres seulement |
| `kernel` | `enterFrame` (O6) | les identités des places et des autorités racines des locaux | **calculées et prouvées (`enter_result`), mais non liées** : `frame` n'a pas de variable. L'identité du cadre n'est pas rendue : aucune requête ne la désigne |
| `kernel` | `exitFrame` (O7) | rien | — |
| `kernel` | `store` (O8) | rien | — |
| `kernel` | `read` (O9) | une valeur par feuille de la région | P01.6, P19 : observation pour une unité `Atomic`, contenu de `V` sinon |
| `kernel` | `write` (O10) | rien | la valeur écrite est un opérande |
| `kernel` | `writeShared` (O11) | rien | idem |
| `kernel` | `endUse` (O12), `free` (O13) | rien | — |
| `kernel` | `alloc` (O14) | les identités des places et des autorités racines | désignées par les requêtes suivantes |
| `kernel` | `pin` (O15) | **rien** | voir le constat ci-dessous |
| `kernel` | `unpin` (O16) | rien | — |
| `spawn` | | l'identité du contexte | désignée par `join` (C8) : `witness_wait_class` |
| `spawnVal` | | l'identité du contexte | idem |
| `terminate` | | rien | — |
| `join` | | rien | C8 : l'état est inchangé, aucune valeur de complétion |
| `deriveSync` | | une identité | l'autorité créée est désignée ensuite |
| `newMutex` | | une identité | l'entrée est désignée par `acquire`, `unlock`, `resetLock` |
| `acquire` | | une identité | l'octroi est désigné pour accéder au contenu gardé ; `unlock` désigne l'entrée, pas l'octroi |
| `unlock`, `resetLock` | | rien | — |
| `newArena` | | une identité | l'entrée est désignée par `issue` et `reset` |
| `issue` | | une identité | le bloc émis est désigné pour y accéder |
| `reset` | | rien | — |
| `readShared` | | une valeur | C37 : « return an observed value » |
| `writeShared` concurrent | `store` | rien | la valeur écrite est un opérande |
| `writeShared` concurrent | RMW | deux valeurs : observée, écrite | P01.7 ; cas 38 de l'annexe B de B1.4 : l'observation et la valeur écrite du même pas |
| `cas` | | une valeur et un statut | C39 : la valeur observée et la branche |

**Un résultat est-il réellement requis ?** Pour les onze opérations à identité de B1.4.1.3 : oui
dès qu'une requête ultérieure désigne l'identité créée, puisque l'indice que donne la machine
dépend d'un état que les autres contextes changent. Deux réserves :

- `enterFrame` : les identités des locaux sont requises pour y accéder, mais la syntaxe du jalon 1
  ne peut pas les lier. Dans cette phase un programme ne peut donc désigner un local que par un
  indice connu d'avance.
- `spawn`, `spawnVal` : seule l'identité du contexte est rendue. Les places et les autorités
  racines des locaux du contexte créé, et son cadre, ne sont rendus à aucun des deux contextes.

**Constat sur `pin`.** Spec 1 §74 installe « a dynamic pinning obligation of fresh identity » et
§75 dit que `unpin` « designates one active dynamic pinning obligation ». Le contrat de `pin` crée
donc une identité qu'une requête ultérieure désigne. La liste de B1.4.1.3 ne mentionne pas `pin`,
et la demande borne les opérations à identité à cette liste : `resultId` ne rend rien pour `pin`,
et rien n'a été ajouté. Dans la référence, l'obligation créée a l'indice `|pins|` de l'état
source. Exemple : après un `pin` réussi, un programme ne peut demander le `unpin` correspondant
que s'il connaît cet indice par ailleurs.

Aucun résultat public n'est imposé à une opération qui n'en a pas besoin : toute opération sans
identité créée ni valeur lue rend « rien ».

## 11. Constats sur les specs gelées

Passage et exemple, sans proposition de rédaction. Aucun n'a été traité comme un cas d'arrêt :
pour le constat 2, la demande prévoit les deux issues (A9) et les deux verdicts sont donnés ; pour
les constats 1 et 3, la demande fixe ce qui est à formaliser (A19 ; A31 et le témoin du cas 38) ;
aucun verdict de la demande ne dépend du constat 4.

**1. Spec 1 §67, précondition 3.** « Anchors and constraints of the relevant types, storage, and
abstractions remain valid. » La condition porte sur ce qui reste valide après l'écriture, donc
sur le contenu écrit. La requête O10 de la référence à `S`, `KernelOp.write access region`, ne
porte pas de contenu, et `Write3Pre` ne représente que les ancres. Exemple :
`witness_write_contract` — l'écriture de la feuille `Atomic` 1 est acceptée par la référence quel
que soit le contenu ; un contrat sur le contenu refuse 5 et accepte 1. Le passage ne dit pas
quelles entrées la condition lit.

**2. Spec 1 §66, précondition 3.** « Required anchors are valid, and the type and storage contract
permits this read. » Le passage ne dit pas si le contrat peut lire le contenu des feuilles lues.
Exemple : `witness_class_reads_store` — avec un contrat qui exige un contenu pour chaque feuille
non `Atomic` lue, la même requête depuis le même état `(S_C, L)` est `ok` ou `reject` selon `V`.
Dans cette phase le contrat de lecture du fragment est trivial.

**3. C39, RMW.** « […] the frozen O11 gains neither an implicit read result nor a multi-leaf atomic
transaction. » Et, sur `mo` : « For a successful atomic RMW, its read component obtains the
immediately preceding modification of its atomic location ». L'interface enrichie rend la valeur
observée par un RMW comme résultat du pas. Elle la prend dans l'observation du pas, pas dans
l'effet d'O11 : la transition héritée d'un RMW réussi laisse l'état inchangé (`shared_state`).
La référence à `S` porte de même la valeur observée dans le genre de l'écriture
(`WriteKind.rmw`). Exemple : `witness_rmw_result`. La demande présuppose un résultat de RMW (A31 ;
témoin du cas 38). Le rapport ne dit pas si la phrase de C39 vise la seule signature d'O11 ou
aussi une opération que la Spec 3 poserait au-dessus : le point est signalé.

**4. C38, feuille `Atomic` de taille physique nulle.** « An `Atomic(size, align)` leaf with zero
physical size cannot satisfy the supported atomic-unit requirement; `readShared` or concurrent
`writeShared` targeting that leaf is `reject`. » Et : « The latter still has a logical leaf, whose
initialization and selected discipline apply. » Le passage ne dit rien d'une lecture ordinaire
d'une telle feuille. Dans la référence, `AtomicLeaf` ne lit pas la taille, et la base établit
qu'une lecture ordinaire de la feuille 6 de `kAtomic`, `Atomic(0, 4)`, satisfait `Read3Pre` alors
que son `readShared` est `reject` (`witness_d10`). Exemple : par la définition de `EObs`, cette
feuille a une composante dans le domaine d'observation d'une lecture ordinaire qui la nomme, bien
qu'aucun `readShared` ne puisse la lire. Aucun théorème de cette phase ne porte sur elle.

Aucun passage gelé n'a été trouvé contradictoire avec un autre dans le périmètre de la phase.

## 12. Ce que la phase n'établit pas

Laissé à la phase B, sans préjuger de sa rédaction :

- **Invariant de domaine de `V` et `StoredAccess_S`** (J2-T04). Rien ne lie `Init`, `Usable` ou
  `Atomic` au domaine de `V`. Conséquence visible : une lecture ordinaire `ok` peut rendre une
  composante absente, qui ne lie rien.
- **Effet sur `V` des requêtes différées.** `D` est un paramètre. Les énoncés sur `V` (A30) le
  disent dans `Untouched` ; A32 ne porte que sur le pas de lecture.
- **Correspondance des valeurs avec le graphe** (J2-T05). Aucun graphe d'événements n'apparaît
  dans cette phase. En particulier : rien ne dit qu'une observation du domaine est justifiée par
  un graphe cohérent, ni l'inverse. A25 ne couvre que les écritures.
- **Représentabilité** (J2-T06), **couverture H3** (J2-T07), **corpus** (J2-T09), **modes et
  contrôle** (J2-T11) : non abordés. La soundness locale n'est énoncée pour aucun programme sur
  l'instance enrichie.
- **Étude des contrats de type** (J2-T08). Seuls O9.3 et O10.3 sont posés, avec une instance
  triviale en lecture. O11.3 n'a pas de place dans `TypeContracts`. La validité d'un contenu non
  `Atomic` pour le type lu n'est pas posée.
- **Admissibilité de l'exécution sûre.** Le troisième niveau de B1.4.1.2 est seulement relié au
  deuxième (`safeConcurrentTrace_local`).
- **CAS fort ou faible, débordement.** `Match` et `Strong` sont des paramètres ; la fonction de
  modification d'un RMW est une fonction totale quelconque. Rien n'est fixé.

Non fait, à l'intérieur du périmètre :

- **A1, lecture 2.** L'absence de projection, exécution pour exécution, d'une exécution enrichie
  sur une exécution du jalon 1 du même programme n'est appuyée que par un raisonnement, pas par un
  témoin.
- **A17.** Les deux témoins partent d'états de la base sans rejouer les pas qui y mènent.
- **H6.** Les témoins W8 et W9 ne sont pas rejoués sur `evalInterface` ; `trap_passage`,
  `trap_terminal` et `run_no_create` n'ont pas de pendant (§8).
- **H3.** L'échec de (b) sous F-priorWrite n'est pas rejoué comme tel (§8).
- **`enterFrame`, `spawn`.** Les identités des locaux ne sont pas liées (§10).
- **Écritures de métadonnées de fournisseur** d'un `alloc` : non traitées dans `updateV`.

Décisions de conception que `formal/DESIGN.md` ne règle pas, proposées et non prises :

1. Garder ou non `set_option maxHeartbeats … in` sur deux témoins (§2).
2. Donner ou non un résultat à `pin`, que la liste de B1.4.1.3 ne mentionne pas (§10).
3. Ajouter une variable de liaison au `frame` du jalon 1, par un nouveau constructeur, pour lier
   les identités des locaux (§10).
4. Faire de la condition de formation une composante de l'interface, pour que les statuts du
   jalon 1 ne soient pas vacueusement vrais sur une requête mal formée (A15).

## Annexe A — Autres déclarations

Les déclarations des modules de la phase qui ne sont pas données plus haut : lemmes auxiliaires,
exécuteur des témoins, contrat typé des témoins. Même forme qu'en section 5. Les déclarations de
`EvalWitnesses.lean` sont en section 9.

### `EvalRequest.lean`

**`refKind_toRef`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 183 à 187. Texte source, preuve exclue :

```lean
/-- The role of an enriched request is the role of its projection. -/
theorem refKind_toRef (r : EReq) (o : EObs ks K r) : refKind (r.toRef o) = eKind r :=
```

Sortie de `#check @Ern.ControlFlow.refKind_toRef` :

```text
@refKind_toRef : ∀ {ks : KShared} {K : TyContract} (r : EReq) (o : EObs ks K r), refKind (r.toRef o) = eKind r
```

Axiomes : `propext`.

**`regionObs_nonempty`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 191 à 203. Texte source, preuve exclue :

```lean
/-- A choice of one valid value for each `Atomic` unit of a finite region. -/
theorem regionObs_nonempty : ∀ ls : List Nat,
    (∀ l ∈ ls, AtomicLeaf ks l → ∃ v, K.Valid (K.tyOf l) v) →
    Nonempty ((l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
```

Sortie de `#check @Ern.ControlFlow.regionObs_nonempty` :

```text
@regionObs_nonempty : ∀ {ks : KShared} {K : TyContract} (ls : List Nat),
  (∀ (l : Nat), l ∈ ls → AtomicLeaf ks l → ∃ v, K.Valid (K.tyOf l) v) →
    Nonempty ((l : Nat) → l ∈ ls → AtomicLeaf ks l → { v // K.Valid (K.tyOf l) v })
```

Axiomes : `propext`.

**`permits_of_not_rw`** — `formal/Ern/ControlFlow/EvalRequest.lean`, lignes 288 à 298. Texte source, preuve exclue :

```lean
/-- A request other than an ordinary read or write has no type contract (Spec 1 §66.3, §67.3). -/
theorem permits_of_not_rw (T : TypeContracts) {r : EReq} (c : Nat) (st : RefState) (V : VStore)
    (hr : ∀ a ls w, r ≠ .kernel (.read a ls) w) (hw : ∀ a ls w, r ≠ .kernel (.write a ls) w) :
    T.Permits r c st V :=
```

Sortie de `#check @Ern.ControlFlow.permits_of_not_rw` :

```text
permits_of_not_rw : ∀ (T : TypeContracts) {r : EReq} (c : Nat) (st : RefState) (V : VStore),
  (∀ (a : Nat) (ls : List Nat) (w : KWritten (KernelOp.read a ls)), r ≠ EReq.kernel (KernelOp.read a ls) w) →
    (∀ (a : Nat) (ls : List Nat) (w : KWritten (KernelOp.write a ls)), r ≠ EReq.kernel (KernelOp.write a ls) w) →
      T.Permits r c st V
```

Axiomes : `propext`.

### `EvalInterface.lean`

**`updateV_of_not_written`** — `formal/Ern/ControlFlow/EvalInterface.lean`, lignes 98 à 106. Texte source, preuve exclue :

```lean
/-- The store after a step that is not deferred and writes no content keeps every entry
(B1.4.5). -/
theorem updateV_of_not_written {D : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r}
    {s s' : RefState} {V : VStore} (hd : r.Deferred = false) (hw : ∀ l, r.written o l = none) :
    updateV ks D r c o s s' V = V :=
```

Sortie de `#check @Ern.ControlFlow.updateV_of_not_written` :

```text
@updateV_of_not_written : ∀ {ks : KShared} {K : TyContract} {D : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r}
  {s s' : RefState} {V : VStore},
  r.Deferred = false → (∀ (l : Nat), r.written o l = none) → updateV ks D r c o s s' V = V
```

Axiomes : `propext`, `Quot.sound`.

### `EvalMachine.lean`

**`resStep_control`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 105 à 121. Texte source, preuve exclue :

```lean
/-- The control state after a successful step with a result is, its environment aside, the control
state `Thread.okStep` of the control infrastructure (B1.3.8). -/
theorem resStep_control (th : Thread I) (res : Res) (v id : Nat) :
    (th.resStep res).focus = (th.okStep v id).focus ∧
    (th.resStep res).kont = (th.okStep v id).kont ∧
    (th.resStep res).trapped = (th.okStep v id).trapped :=
```

Sortie de `#check @Ern.ControlFlow.resStep_control` :

```text
@resStep_control : ∀ {I : OpInterface} (th : Thread I) (res : Res) (v id : Nat),
  (th.resStep res).focus = (th.okStep v id).focus ∧
    (th.resStep res).kont = (th.okStep v id).kont ∧ (th.resStep res).trapped = (th.okStep v id).trapped
```

Axiomes : `propext`.

**`resStep_scoped`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 123 à 130. Texte source, preuve exclue :

```lean
/-- B1.2.2: binding a result keeps the second form rule on the control state. -/
theorem resStep_scoped {th : Thread I} (hs : th.scoped = true) (res : Res) :
    (th.resStep res).scoped = true :=
```

Sortie de `#check @Ern.ControlFlow.resStep_scoped` :

```text
@resStep_scoped : ∀ {I : OpInterface} {th : Thread I}, th.scoped = true → ∀ (res : Res), (th.resStep res).scoped = true
```

Axiomes : `propext`.

**`resStep_openFrames`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 132 à 135. Texte source, preuve exclue :

```lean
/-- The number of entered `frame`s after a successful step does not depend on the result. -/
theorem resStep_openFrames (th : Thread I) (res : Res) (v id : Nat) :
    openFrames (th.resStep res).kont = openFrames (th.okStep v id).kont :=
```

Sortie de `#check @Ern.ControlFlow.resStep_openFrames` :

```text
@resStep_openFrames : ∀ {I : OpInterface} (th : Thread I) (res : Res) (v id : Nat),
  openFrames (th.resStep res).kont = openFrames (th.okStep v id).kont
```

Axiomes : `propext`.

**`ERun.snoc`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 191 à 197. Texte source, preuve exclue :

```lean
/-- Appending a step to a run. -/
theorem ERun.snoc {pol : TrapPolicy} {cfg cfg₁ cfg₂ : Config I} {l : StepLabel I}
    {tr : List (StepLabel I × Config I)} (h : ERun P R pol cfg tr cfg₁)
    (hs : EStepP P R pol cfg₁ l cfg₂) : ERun P R pol cfg (tr ++ [(l, cfg₂)]) cfg₂ :=
```

Sortie de `#check @Ern.ControlFlow.ERun.snoc` :

```text
@ERun.snoc : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy} {cfg cfg₁ cfg₂ : Config I}
  {l : StepLabel I} {tr : List (StepLabel I × Config I)},
  ERun P R pol cfg tr cfg₁ → EStepP P R pol cfg₁ l cfg₂ → ERun P R pol cfg (tr ++ [(l, cfg₂)]) cfg₂
```

Axiomes : `propext`.

**`EStep.thr`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 310 à 314. Texte source, preuve exclue :

```lean
/-- The context of a step has a control state. -/
theorem EStep.thr {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg') :
    ∃ th, cfg.thr l.ctx = some th :=
```

Sortie de `#check @Ern.ControlFlow.EStep.thr` :

```text
@EStep.thr : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P R cfg l cfg' → ∃ th, cfg.thr l.ctx = some th
```

Axiomes : `propext`.

**`EStep.op_ok`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 316 à 320. Texte source, preuve exclue :

```lean
/-- B1.3.5: the request of an operation step is of class `ok` in the control layer. -/
theorem EStep.op_ok {cfg cfg' : Config I} {c w : Nat} {r : I.Req} {o : I.Obs r}
    (h : EStep P R cfg (.op c r o w) cfg') : P.Ok r c o cfg.st :=
```

Sortie de `#check @Ern.ControlFlow.EStep.op_ok` :

```text
@EStep.op_ok : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {c w : Nat} {r : I.Req}
  {o : I.Obs r}, EStep P R cfg (StepLabel.op c r o w) cfg' → P.Ok r c o cfg.st
```

Axiomes : `propext`.

**`estep_same_req`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 467 à 475. Texte source, preuve exclue :

```lean
/-- B1.4.1.1: two steps with results of one context from one configuration concern the same
request, or are the same control step: the request a context presents is determined by its control
state. Fragment: every interface. -/
theorem estep_same_req {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I}
    (h₁ : EStep P R cfg l₁ cfg₁) (h₂ : EStep P R cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx) :
    l₁.reqObs.map (·.1) = l₂.reqObs.map (·.1) :=
```

Sortie de `#check @Ern.ControlFlow.estep_same_req` :

```text
@estep_same_req : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg₁ cfg₂ : Config I}
  {l₁ l₂ : StepLabel I},
  EStep P R cfg l₁ cfg₁ →
    EStep P R cfg l₂ cfg₂ →
      l₁.ctx = l₂.ctx → Option.map (fun x => x.fst) l₁.reqObs = Option.map (fun x => x.fst) l₂.reqObs
```

Axiomes : `propext`.

**`estep_scoped`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 479 à 503. Texte source, preuve exclue :

```lean
/-- B1.2.2: every step with results keeps the second form rule on the configuration. -/
theorem estep_scoped {cfg cfg' : Config I} {l : StepLabel I} (h : EStep P R cfg l cfg')
    (hs : cfg.Scoped) : cfg'.Scoped :=
```

Sortie de `#check @Ern.ControlFlow.estep_scoped` :

```text
@estep_scoped : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P R cfg l cfg' → cfg.Scoped → cfg'.Scoped
```

Axiomes : `propext`.

**`erun_scoped`** — `formal/Ern/ControlFlow/EvalMachine.lean`, lignes 505 à 511. Texte source, preuve exclue :

```lean
/-- B1.2.2: a run with results keeps the second form rule. -/
theorem erun_scoped {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (h : ERun P R pol cfg tr cfg') (hs : cfg.Scoped) :
    cfg'.Scoped :=
```

Sortie de `#check @Ern.ControlFlow.erun_scoped` :

```text
@erun_scoped : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy} {cfg cfg' : Config I}
  {tr : List (StepLabel I × Config I)}, ERun P R pol cfg tr cfg' → cfg.Scoped → cfg'.Scoped
```

Axiomes : `propext`.

### `EvalExec.lean`

**`ectxInv_afterRes`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 167 à 194. Texte source, preuve exclue :

```lean
/-- `ECtxInv` after the successful step of a request that creates no context. -/
theorem ectxInv_afterRes {cfg : Config (evalInterface ks L K T D)} {c : Nat}
    {th : Thread (evalInterface ks L K T D)} {st' : EState} {res : Res}
    (hi : ECtxInv cfg) (hth : cfg.thr c = some th) (hch : th.child = none)
    (hlen : st'.1.1.C.length = cfg.st.1.1.C.length)
    (hothers : ∀ d, d ≠ c → d < cfg.st.1.1.C.length → st'.1.1.stk d = cfg.st.1.1.stk d)
    (hback : ∀ d, d < cfg.st.1.1.C.length → st'.1.1.Live d → cfg.st.1.1.Live d)
    (hself : st'.1.1.Live c → openFrames (th.resStep res).kont + 1 = (st'.1.1.stk c).length) :
    ECtxInv (cfg.afterRes c th st' res) :=
```

Sortie de `#check @Ern.ControlFlow.ectxInv_afterRes` :

```text
@ectxInv_afterRes : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {cfg : Config (evalInterface ks L K T D)} {c : Nat} {th : Thread (evalInterface ks L K T D)} {st' : EState}
  {res : Res},
  ECtxInv cfg →
    cfg.thr c = some th →
      th.child = none →
        st'.fst.fst.C.length = cfg.st.fst.fst.C.length →
          (∀ (d : Nat), d ≠ c → d < cfg.st.fst.fst.C.length → st'.fst.fst.stk d = cfg.st.fst.fst.stk d) →
            (∀ (d : Nat), d < cfg.st.fst.fst.C.length → st'.fst.fst.Live d → cfg.st.fst.fst.Live d) →
              (st'.fst.fst.Live c → openFrames (th.resStep res).kont + 1 = (st'.fst.fst.stk c).length) →
                ECtxInv (cfg.afterRes c th st' res)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`erun_ectxInv`** — `formal/Ern/ControlFlow/EvalExec.lean`, lignes 282 à 288. Texte source, preuve exclue :

```lean
/-- A run with results on the enriched instance keeps `ECtxInv`. -/
theorem erun_ectxInv {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') (hi : ECtxInv cfg) : ECtxInv cfg' :=
```

Sortie de `#check @Ern.ControlFlow.erun_ectxInv` :

```text
@erun_ectxInv : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))},
  ERun P R pol cfg tr cfg' → ECtxInv cfg → ECtxInv cfg'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `EvalClasses.lean`

**`evalStep_exists_iff`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 76 à 82. Texte source, preuve exclue :

```lean
/-- A successful step of the enriched instance exists exactly when the type contract of the
request holds and the reference machine has a step for its label (Spec 1 §66.3, §67.3). -/
theorem evalStep_exists_iff {r : EReq} {c : Nat} {o : EObs ks K r} {st : EState} :
    (∃ st', EvalStep ks L K T D r c o st st') ↔
      T.Permits r c st.1 st.2 ∧ ∃ s', LStep ks L (eLabel r c o) st.1 s' :=
```

Sortie de `#check @Ern.ControlFlow.evalStep_exists_iff` :

```text
@evalStep_exists_iff : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {r : EReq} {c : Nat} {o : EObs ks K r} {st : EState},
  (∃ st', EvalStep ks L K T D r c o st st') ↔ T.Permits r c st.fst st.snd ∧ ∃ s', LStep ks L (eLabel r c o) st.fst s'
```

Axiomes : `propext`, `Quot.sound`.

**`set_view`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 147 à 149. Texte source, preuve exclue :

```lean
/-- Writing back the view of a context is the identity (C2). -/
theorem set_view (s : SC) (c : Nat) : s.set (s.view c) = s :=
```

Sortie de `#check @Ern.ControlFlow.set_view` :

```text
set_view : ∀ (s : SC) (c : Nat), s.set (s.view c) = s
```

Axiomes : `propext`, `Quot.sound`.

**`rmw_state`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 162 à 171. Texte source, preuve exclue :

```lean
/-- C39; Spec 1 §68 effect: a successful RMW leaves the inherited state unchanged: it modifies a
leaf that is `Init` and stays `Init`. -/
theorem rmw_state {c a v : Nat} {region : List Nat} {ord : Option MemOrder} {st st' : RefState}
    (h : LStep ks L (.writeShared c a region ord (.rmw v)) st st') : st' = st :=
```

Sortie de `#check @Ern.ControlFlow.rmw_state` :

```text
@rmw_state : ∀ {ks : KShared} {L : MutexLayout} {c a v : Nat} {region : List Nat} {ord : Option MemOrder}
  {st st' : RefState}, LStep ks L (Label.writeShared c a region ord (WriteKind.rmw v)) st st' → st' = st
```

Axiomes : `propext`, `Quot.sound`.

**`cas_state`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 173 à 190. Texte source, preuve exclue :

```lean
/-- C39, C40; Spec 1 §68 effect: a successful compare-and-exchange leaves the inherited state
unchanged on both branches. -/
theorem cas_state {c a l : Nat} {succ fail : MemOrder} {br : CasBranch} {st st' : RefState}
    (h : LStep ks L (.cas c a l succ fail br) st st') : st' = st :=
```

Sortie de `#check @Ern.ControlFlow.cas_state` :

```text
@cas_state : ∀ {ks : KShared} {L : MutexLayout} {c a l : Nat} {succ fail : MemOrder} {br : CasBranch}
  {st st' : RefState}, LStep ks L (Label.cas c a l succ fail br) st st' → st' = st
```

Axiomes : `propext`, `Quot.sound`.

**`exactlyOne_first`** — `formal/Ern/ControlFlow/EvalClasses.lean`, lignes 210 à 217. Texte source, preuve exclue :

```lean
/-- In a partition into four classes, the first class excludes the others. -/
theorem exactlyOne_first {a b c d : Prop} (h : ExactlyOne4 a b c d) (ha : a) :
    ¬ b ∧ ¬ c ∧ ¬ d :=
```

Sortie de `#check @Ern.ControlFlow.exactlyOne_first` :

```text
@exactlyOne_first : ∀ {a b c d : Prop}, ExactlyOne4 a b c d → a → ¬b ∧ ¬c ∧ ¬d
```

Axiomes : aucun.

### `EvalExecutor.lean`

**`Config.withRes`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 28 à 38. Déclaration entière :

```lean
/-- The configuration that a step reaches when the result of an operation step is bound
(B1.4.1.3), from the configuration `cfg₁` that the same step reaches on the control
infrastructure: the state is that of `cfg₁`; a control step and a failure step are unchanged. -/
def Config.withRes {I : OpInterface} (R : ResultFn I) (cfg : Config I) :
    StepLabel I → Config I → Config I
  | .op c r o _, cfg₁ =>
    match cfg.thr c with
    | some th => cfg.afterRes c th cfg₁.st (R r c o cfg.st cfg₁.st)
    | none => cfg₁
  | .ctl _, cfg₁ => cfg₁
  | .fail _ _ _, cfg₁ => cfg₁
```

Sortie de `#check @Ern.ControlFlow.Config.withRes` :

```text
@Config.withRes : {I : OpInterface} → ResultFn I → Config I → StepLabel I → Config I → Config I
```

**`kstep_withRes`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 40 à 50. Texte source, preuve exclue :

```lean
/-- A kernel step of the control infrastructure gives the step with results to `Config.withRes`
(B1.3.8, B1.4.1.3). -/
theorem kstep_withRes {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg₁ : Config I}
    {l : StepLabel I} (h : KStep P cfg l cfg₁) : EStep P R cfg l (cfg.withRes R l cfg₁) :=
```

Sortie de `#check @Ern.ControlFlow.kstep_withRes` :

```text
@kstep_withRes : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg₁ : Config I} {l : StepLabel I},
  KStep P cfg l cfg₁ → EStep P R cfg l (Config.withRes R cfg l cfg₁)
```

Axiomes : `propext`.

**`IExec.enext`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 57 à 60. Déclaration entière :

```lean
/-- The step with results that a move takes from a configuration, if the executor finds one. -/
def IExec.enext (pol : TrapPolicy) (cfg : Config I) (m : Move I) :
    Option (StepLabel I × Config I) :=
  (X.next P pol cfg m).map fun x => (x.1, cfg.withRes R x.1 x.2)
```

Sortie de `#check @Ern.ControlFlow.IExec.enext` :

```text
@IExec.enext : {I : OpInterface} →
  IExec I →
    (P : RealParams I) →
      [DecidablePred P.fallible] →
        [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] →
          ResultFn I → TrapPolicy → Config I → Move I → Option (StepLabel I × Config I)
```

**`IExec.enext_sound`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 62 à 74. Texte source, preuve exclue :

```lean
/-- The step the executor takes is a step with results under the policy. -/
theorem IExec.enext_sound {pol : TrapPolicy} {cfg cfg' : Config I} {m : Move I}
    {l : StepLabel I} (h : X.enext P R pol cfg m = some (l, cfg')) : EStepP P R pol cfg l cfg' :=
```

Sortie de `#check @Ern.ControlFlow.IExec.enext_sound` :

```text
@IExec.enext_sound : ∀ {I : OpInterface} (X : IExec I) (P : RealParams I) [inst : DecidablePred P.fallible]
  [inst_1 : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] (R : ResultFn I) {pol : TrapPolicy}
  {cfg cfg' : Config I} {m : Move I} {l : StepLabel I},
  X.enext P R pol cfg m = some (l, cfg') → EStepP P R pol cfg l cfg'
```

Axiomes : `propext`, `Quot.sound`.

**`IExec.erun`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 76 à 87. Déclaration entière :

```lean
/-- The run with results that a schedule follows from a configuration, if the executor can follow
it. -/
def IExec.erun (pol : TrapPolicy) :
    Config I → List (Move I) → Option (List (StepLabel I × Config I) × Config I)
  | cfg, [] => some ([], cfg)
  | cfg, m :: ms =>
    match X.enext P R pol cfg m with
    | none => none
    | some (l, cfg₁) =>
      match IExec.erun pol cfg₁ ms with
      | none => none
      | some (tr, cfg₂) => some ((l, cfg₁) :: tr, cfg₂)
```

Sortie de `#check @Ern.ControlFlow.IExec.erun` :

```text
@IExec.erun : {I : OpInterface} →
  IExec I →
    (P : RealParams I) →
      [DecidablePred P.fallible] →
        [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] →
          ResultFn I → TrapPolicy → Config I → List (Move I) → Option (List (StepLabel I × Config I) × Config I)
```

**`IExec.erun_sound`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 89 à 107. Texte source, preuve exclue :

```lean
/-- Every run the executor returns is a run with results. -/
theorem IExec.erun_sound {pol : TrapPolicy} :
    ∀ {ms : List (Move I)} {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)},
      X.erun P R pol cfg ms = some (tr, cfg') → ERun P R pol cfg tr cfg'
```

Sortie de `#check @Ern.ControlFlow.IExec.erun_sound` :

```text
@IExec.erun_sound : ∀ {I : OpInterface} (X : IExec I) (P : RealParams I) [inst : DecidablePred P.fallible]
  [inst_1 : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] (R : ResultFn I) {pol : TrapPolicy}
  {ms : List (Move I)} {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)},
  X.erun P R pol cfg ms = some (tr, cfg') → ERun P R pol cfg tr cfg'
```

Axiomes : `propext`, `Quot.sound`.

**`IExec.eok`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 109 à 111. Déclaration entière :

```lean
/-- The executor follows the whole schedule. -/
def IExec.eok (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) : Bool :=
  (X.erun P R pol cfg ms).isSome
```

Sortie de `#check @Ern.ControlFlow.IExec.eok` :

```text
@IExec.eok : {I : OpInterface} →
  IExec I →
    (P : RealParams I) →
      [DecidablePred P.fallible] →
        [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] →
          ResultFn I → TrapPolicy → Config I → List (Move I) → Bool
```

**`IExec.etrace`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 113 à 118. Déclaration entière :

```lean
/-- The trace of the run with results of a schedule; empty if the executor cannot follow it. -/
def IExec.etrace (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) :
    List (StepLabel I × Config I) :=
  match X.erun P R pol cfg ms with
  | some (tr, _) => tr
  | none => []
```

Sortie de `#check @Ern.ControlFlow.IExec.etrace` :

```text
@IExec.etrace : {I : OpInterface} →
  IExec I →
    (P : RealParams I) →
      [DecidablePred P.fallible] →
        [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] →
          ResultFn I → TrapPolicy → Config I → List (Move I) → List (StepLabel I × Config I)
```

**`IExec.efinal`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 120 à 125. Déclaration entière :

```lean
/-- The last configuration of the run with results of a schedule; the first one if the executor
cannot follow it. A witness always states `IExec.eok` beside it. -/
def IExec.efinal (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) : Config I :=
  match X.erun P R pol cfg ms with
  | some (_, cfg') => cfg'
  | none => cfg
```

Sortie de `#check @Ern.ControlFlow.IExec.efinal` :

```text
@IExec.efinal : {I : OpInterface} →
  IExec I →
    (P : RealParams I) →
      [DecidablePred P.fallible] →
        [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] →
          ResultFn I → TrapPolicy → Config I → List (Move I) → Config I
```

**`IExec.erun_of_ok`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 127 à 136. Texte source, preuve exclue :

```lean
/-- A schedule the executor follows gives a run with results from the configuration to its last
one. -/
theorem IExec.erun_of_ok {pol : TrapPolicy} {cfg : Config I} {ms : List (Move I)}
    (h : X.eok P R pol cfg ms = true) :
    ERun P R pol cfg (X.etrace P R pol cfg ms) (X.efinal P R pol cfg ms) :=
```

Sortie de `#check @Ern.ControlFlow.IExec.erun_of_ok` :

```text
@IExec.erun_of_ok : ∀ {I : OpInterface} (X : IExec I) (P : RealParams I) [inst : DecidablePred P.fallible]
  [inst_1 : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] (R : ResultFn I) {pol : TrapPolicy}
  {cfg : Config I} {ms : List (Move I)},
  X.eok P R pol cfg ms = true → ERun P R pol cfg (X.etrace P R pol cfg ms) (X.efinal P R pol cfg ms)
```

Axiomes : `propext`, `Quot.sound`.

**`Config.envAt`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 138 à 139. Déclaration entière :

```lean
/-- The value of variable `x` in the environment of context `c`, if it has a control state. -/
def Config.envAt (cfg : Config I) (c x : Nat) : Option Nat := (cfg.thr c).map fun th => th.env x
```

Sortie de `#check @Ern.ControlFlow.Config.envAt` :

```text
@Config.envAt : {I : OpInterface} → Config I → Nat → Nat → Option Nat
```

**`evalStep?`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 151 à 158. Déclaration entière :

```lean
/-- The resulting state of an enriched request of context `c` with its observation, when its type
contract holds (Spec 1 §66.3, §67.3) and the check of the reference instance finds the
preconditions of the projected request. -/
def evalStep? (r : EReq) (c : Nat) (o : EObs ks K r) (st : EState) : Option EState :=
  if T.Permits r c st.1 st.2 then
    (refStep? ks L (r.toRef o) c (r.toRefObs o) st.1).map fun s' =>
      (s', updateV ks D r c o st.1 s' st.2)
  else none
```

Sortie de `#check @Ern.ControlFlow.evalStep?` :

```text
evalStep? : (ks : KShared) →
  MutexLayout →
    [DecidablePred ks.Pinned] →
      [DecidablePred ks.SharedMutable] →
        [(p : Nat) → (ls : LocalShape) → (s : S3) → Decidable (ks.Satisfiable p ls s)] →
          (K : TyContract) → TypeContracts → DeferredV → (r : EReq) → Nat → EObs ks K r → EState → Option EState
```

**`evalStep?_sound`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 160 à 169. Texte source, preuve exclue :

```lean
/-- Every result of `evalStep?` is a successful step of the enriched instance. -/
theorem evalStep?_sound {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : evalStep? ks L K T D r c o st = some st') : EvalStep ks L K T D r c o st st' :=
```

Sortie de `#check @Ern.ControlFlow.evalStep?_sound` :

```text
evalStep?_sound : ∀ (ks : KShared) (L : MutexLayout) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 : (p : Nat) → (ls : LocalShape) → (s : S3) → Decidable (ks.Satisfiable p ls s)] (K : TyContract)
  (T : TypeContracts) (D : DeferredV) {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState},
  evalStep? ks L K T D r c o st = some st' → EvalStep ks L K T D r c o st st'
```

Axiomes : `propext`, `Quot.sound`.

**`step_of_evalStep?`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 171 à 177. Texte source, preuve exclue :

```lean
/-- A request for which `evalStep?` finds a state has a successful step. -/
theorem step_of_evalStep? {r : EReq} {c : Nat} {o : EObs ks K r} {st : EState}
    (h : (evalStep? ks L K T D r c o st).isSome = true) :
    ∃ st', EvalStep ks L K T D r c o st st' :=
```

Sortie de `#check @Ern.ControlFlow.step_of_evalStep?` :

```text
step_of_evalStep? : ∀ (ks : KShared) (L : MutexLayout) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 : (p : Nat) → (ls : LocalShape) → (s : S3) → Decidable (ks.Satisfiable p ls s)] (K : TyContract)
  (T : TypeContracts) (D : DeferredV) {r : EReq} {c : Nat} {o : EObs ks K r} {st : EState},
  (evalStep? ks L K T D r c o st).isSome = true → ∃ st', EvalStep ks L K T D r c o st st'
```

Axiomes : `propext`, `Quot.sound`.

**`evalFail?`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 179 à 182. Déclaration entière :

```lean
/-- The `fail` of the enriched instance, as a Boolean: the type contract holds and the check of
the reference instance finds the `fail` (Spec 1 §71). -/
def evalFail? (r : EReq) (c : Nat) (o : EObs ks K r) (st : EState) : Bool :=
  decide (T.Permits r c st.1 st.2) && refFail? ks (r.toRef o) c (r.toRefObs o) st.1
```

Sortie de `#check @Ern.ControlFlow.evalFail?` :

```text
evalFail? : (ks : KShared) →
  [DecidablePred ks.SharedMutable] →
    [(p : Nat) → (ls : LocalShape) → (s : S3) → Decidable (ks.Satisfiable p ls s)] →
      (K : TyContract) → TypeContracts → (r : EReq) → Nat → EObs ks K r → EState → Bool
```

**`evalIExec`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 184 à 191. Déclaration entière :

```lean
/-- The executable check of the enriched instance. -/
def evalIExec : IExec (evalInterface ks L K T D) where
  step? := evalStep? ks L K T D
  fail? := evalFail? ks K T
  step?_sound := evalStep?_sound ks L K T D
  fail?_sound h := by
    simp only [evalFail?, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, refFail?_sound ks h.2⟩
```

Sortie de `#check @Ern.ControlFlow.evalIExec` :

```text
evalIExec : (ks : KShared) →
  (L : MutexLayout) →
    [DecidablePred ks.Pinned] →
      [DecidablePred ks.SharedMutable] →
        [(p : Nat) → (ls : LocalShape) → (s : S3) → Decidable (ks.Satisfiable p ls s)] →
          (K : TyContract) → (T : TypeContracts) → (D : DeferredV) → IExec (evalInterface ks L K T D)
```

**`natContract`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 197 à 208. Déclaration entière :

```lean
/-- A typed contract for witnesses (B1.4.7): a type is a bound; the valid values of the type `0`
are all the values, those of a type `n + 1` are the values up to `n`; the comparison of a
compare-and-exchange is the equality; `strong` is the strength of its contract. It is not a
contract of the language. -/
def natContract (ty : Nat → Nat) (strong : Bool) : TyContract where
  Ty := Nat
  tyOf := ty
  Valid τ v := τ = 0 ∨ v < τ
  Match _ v e := v = e
  Strong := strong
  validDec _ _ := inferInstance
  matchDec _ v e := Nat.decEq v e
```

Sortie de `#check @Ern.ControlFlow.natContract` :

```text
natContract : (Nat → Nat) → Bool → TyContract
```

**`natContract_inhabited`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 210 à 214. Texte source, preuve exclue :

```lean
/-- Every type of the witness contract has a valid value: `TyContract.Inhabited` is
satisfiable. -/
theorem natContract_inhabited (ty : Nat → Nat) (strong : Bool) :
    (natContract ty strong).Inhabited :=
```

Sortie de `#check @Ern.ControlFlow.natContract_inhabited` :

```text
natContract_inhabited : ∀ (ty : Nat → Nat) (strong : Bool), (natContract ty strong).Inhabited
```

Axiomes : aucun.

**`natVal`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 216 à 218. Déclaration entière :

```lean
/-- A valid value of a type of the witness contract: `v` when it is valid, `0` otherwise. -/
def natVal (τ v : Nat) : { v : Nat // τ = 0 ∨ v < τ } :=
  if h : τ = 0 ∨ v < τ then ⟨v, h⟩ else ⟨0, Nat.eq_zero_or_pos τ⟩
```

Sortie de `#check @Ern.ControlFlow.natVal` :

```text
natVal : (τ : Nat) → Nat → { v // τ = 0 ∨ v < τ }
```

**`natVal_of_valid`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 220 à 222. Texte source, preuve exclue :

```lean
/-- `natVal` of a valid value is the value. -/
theorem natVal_of_valid {τ v : Nat} (h : τ = 0 ∨ v < τ) : (natVal τ v).1 = v :=
```

Sortie de `#check @Ern.ControlFlow.natVal_of_valid` :

```text
@natVal_of_valid : ∀ {τ v : Nat}, τ = 0 ∨ v < τ → (natVal τ v).val = v
```

Axiomes : `propext`.

**`natPick`** — `formal/Ern/ControlFlow/EvalExecutor.lean`, lignes 224 à 271. Déclaration entière :

```lean
/-- The observation a move supplies under the witness contract (B1.4.7): the value `g l` for each
`Atomic` unit `l` of an ordinary read, for a `readShared` and for an RMW; for a
compare-and-exchange the value `g l` and the success branch when the comparison holds and either
the contract is strong or `succ` holds, the failure branch otherwise. A value that is not valid
is replaced by `0`. -/
def natPick (ks : KShared) (ty : Nat → Nat) (strong : Bool) (g : Nat → Nat) (succ : Bool) :
    (r : EReq) → EObs ks (natContract ty strong) r
  | .kernel (.read _ _) _ => fun l _ _ => natVal (ty l) (g l)
  | .readShared _ l _ => natVal (ty l) (g l)
  | .rmw _ l _ _ => natVal (ty l) (g l)
  | .cas _ l _ _ e _ =>
    if hm : (natVal (ty l) (g l)).1 = e then
      if hs : succ = true ∨ strong = true then
        ⟨((natVal (ty l) (g l)).1, true), (natVal (ty l) (g l)).2, fun _ => hm, fun _ _ => rfl⟩
      else
        ⟨((natVal (ty l) (g l)).1, false), (natVal (ty l) (g l)).2,
          fun h => Bool.noConfusion h, fun h _ => absurd (Or.inr h) hs⟩
    else
      ⟨((natVal (ty l) (g l)).1, false), (natVal (ty l) (g l)).2, fun h => Bool.noConfusion h,
        fun _ h => absurd h hm⟩
  | .kernel (.derive ..) _ => ()
  | .kernel (.split ..) _ => ()
  | .kernel (.release _) _ => ()
  | .kernel (.transfer ..) _ => ()
  | .kernel (.depend ..) _ => ()
  | .kernel (.enter ..) _ => ()
  | .kernel .exit _ => ()
  | .kernel (.write ..) _ => ()
  | .kernel (.writeShared ..) _ => ()
  | .kernel (.pin _) _ => ()
  | .kernel (.unpin _) _ => ()
  | .kernel (.endUse _) _ => ()
  | .kernel (.free ..) _ => ()
  | .kernel (.alloc ..) _ => ()
  | .kernel (.store ..) _ => ()
  | .spawn .. => ()
  | .terminate => ()
  | .join _ => ()
  | .deriveSync _ => ()
  | .newMutex _ => ()
  | .acquire _ => ()
  | .unlock _ => ()
  | .resetLock _ => ()
  | .spawnVal .. => ()
  | .newArena .. => ()
  | .issue .. => ()
  | .reset _ => ()
  | .store .. => ()
```

Sortie de `#check @Ern.ControlFlow.natPick` :

```text
natPick : (ks : KShared) →
  (ty : Nat → Nat) → (strong : Bool) → (Nat → Nat) → Bool → (r : EReq) → EObs ks (natContract ty strong) r
```

## Annexe B — Passages implémentés

Par module, les emplacements que citent ses docstrings.

| Module | Spec 1 | Spec 2 | Documents de conception |
|---|---|---|---|
| `EvalRequest.lean` | §66 §66.3 §67 §67.3 §68 §72 §73 | C4 C5 C7 C35 C36 C37 C39 C40 | B1.4.1.1 B1.4.1.2 B1.4.1.3 B1.4.1.4 B1.4.1.5 B1.4.7 |
| `EvalInterface.lean` | §45 §58 §60 §61 §62 §63 §64 §65 §66.3 §67 §67.3 §68 §69 §70 §71 §72 §73 §74 §75 §76 §78 | C4 C5 C6 C7 C8 C13 C16 C19 C35 C39 | B1.1.7 B1.2.4 B1.3.4 B1.4.1.1 B1.4.1.2 B1.4.1.3 B1.4.1.4 B1.4.5 B1.4.7 |
| `EvalMachine.lean` | — | C4 | B1.2.2 B1.2.5 B1.2.8 B1.3.1 B1.3.3 B1.3.4 B1.3.5 B1.3.8 B1.4.1.1 B1.4.1.3 B1.4.1.5 |
| `EvalExec.lean` | §46 §47 §66.3 §67.3 | C3 C4 C7 C12 C39 | B1.1.3 B1.1.8 B1.2.8 B1.4.1.1 B1.4.1.2 B1.4.1.3 B1.4.7 |
| `EvalClasses.lean` | §66.3 §67.3 §68 | C2 C37 C39 C40 | B1.2.4 B1.2.8 B1.3.5 B1.4.1.1 B1.4.1.2 B1.4.1.5 B1.4.7 |
| `EvalSafe.lean` | §66 §66.3 §67 §67.3 | C22 C22.1 C22.3 C22.4 C22.5 C22.6 C35 C40 C42 C51 | B1.4.1.2 |
| `EvalAtomic.lean` | §67.3 §68 | C35 C37 C39 C40 | B1.4.1.5 B1.4.7 |
| `EvalResults.lean` | §60 §61 §65 §66 §67 §71 §72 §76 §77 | C4 C5 C13 C15 C16 C36 C37 C39 C42 | B1.4.1.3 B1.4.1.4 |
| `EvalExecutor.lean` | §66.3 §67.3 §71 | — | B1.3.8 B1.4.1.3 B1.4.7 |
| `EvalWitnesses.lean` | §47 §66 §66.1 §66.3 §67 §67.3 | C4 C7 C8 C22.4 C36 C37 C39 C42 | B1.1.8 B1.1.9 B1.2.5 B1.3.3 B1.3.5 B1.3.9 B1.4.1.1 B1.4.1.2 B1.4.1.4 B1.4.1.5 B1.4.7 |
