# Spec 3, jalon 2, phase B — domaine de `V`, contrats de type, valeurs et couverture

Formalisation exploratoire. Rien ici n'est normatif : les specs gelées de `specs/` prévalent, et
les documents de conception sont des hypothèses mises à l'épreuve. Cette phase ne prouve pas la
soundness d'ERN.

| Élément | Valeur |
|---|---|
| Branche | `formal/spec3-m2`, locale, jamais mergée ; aucun push, aucune PR, aucune étiquette |
| Base de confiance `S` | `main` à `436141f84bf418cf7c130e614abd7ac333d8e680` |
| `T0` (pointe contrôlée par la tâche 0) | `a963be4d12993ffe41032c97e8ed6f0f5cafb058` |
| Tête de code | `00301d1ec8c04fc0abda4974749ada59df14e446` |
| Documents de conception, non commités | `ERN_Spec_3_Control_Flow_B1.4_Working_Draft_v0.4.md` (SHA-256 `5f20d7b79bdcc4b78384cddc42dacae7e3b2ccf6e427bda3dbc2c5ea747a71de`) ; `ERN_Spec_3_Control_Flow_B1.1-B1.3_Consolidated_v2.md` (SHA-256 `85d3478d260f679528ff725cb9df3caac4d25cba0f17db955256880ca66151f2`) |

Les numéros E9 à E16, A33 à A74 et les noms `H-…` sont ceux de la demande. Les identifiants
`B1.x`, `P..` et `J2-T..` sont ceux des documents de conception. Les noms Lean sont donnés sans
le préfixe `Ern.ControlFlow`. « Référence » désigne la formalisation de la Spec 2 v0.1 à `S`.

## Résumé

Aucun cas d'arrêt. Les quarante-deux énoncés ont un statut :

| Statut | Énoncés |
|---|---|
| Prouvé tel qu'écrit | A37, A38, A39, A41, A44, A47, A49, A50, A51, A58, A70, A71, A73 |
| Témoin ou contre-exemple attendu, obtenu | A40 (a), A42, A45, A46, A48, A52 (`SafeConcurrentTrace` comprise), A53, A55, A56, A57, A61, A65, A67 (a), A68 (témoin de la phase A, cité), A72 |
| Précisé | A34, A35, A36, A40 (b), A43, A59, A63, A64, A67 (b) |
| Prouvé pour une partie, réfuté pour l'autre | A54, A69 |
| Réfuté avec son contre-exemple | A33, première phrase |
| Non prouvé, obstacle donné | A60 (avec un contre-exemple à l'énoncé tel qu'écrit ; son lien avec l'énoncé est un argument, non un théorème), A62, A66, le jumeau de A68 sur toutes les pré-exécutions, la seconde phrase de A64 au niveau du programme |
| Cités, non reprouvés | A74 |

Six points que la lecture devrait voir en premier (détail aux sections indiquées) :

1. **Une valeur sans origine circule par `V` dans une trace que la référence dit sûre.**
   L'exécution de `witness_cycle_through_store` (A65 b) est cohérente, satisfait `Corresponds`,
   `StepOrders`, `UnitLeaf`, `ValueCorr` et la couverture ; `witness_cycle_safe` prouve qu'elle
   est de plus une `SafeConcurrentTrace` sans course. Une observation y vaut 1 alors que toute
   écriture initiale vaut 0 et que chaque contexte recopie ce qu'il lit. Les deux accès de la
   feuille `Synchronized` sont ordonnés par `hb`, la lecture avant l'écriture ; la trace a
   l'écriture avant la lecture, et `V` suit la trace. Ni la référence ni B1.4 ne lient ces deux
   ordres : `H-ord` n'est pas une conséquence de `SafeConcurrentTrace` (A69, `witness_sync_unordered`).
   Cette exécution contredit aussi la conclusion de A60 tel qu'écrit : ses pas sont totalement
   ordonnés par `≺`, et aucune trace du même programme dans cet ordre n'a les mêmes résultats
   (argument de la section 5, non un théorème du code commité).
2. **A33 est réfuté.** La machine de référence accepte le `store` d'une autorité dérivée dans une
   feuille `Atomic` (`witness_atomic_stored`) : les classes `Atomic` et `StoredAccess` ne sont pas
   disjointes sur les états atteints.
3. **`H-ord` tel qu'écrit ne donne pas la maximalité de A54.** Dans `witness_trace_order`
   (cas 11), `H-ord` vaut et le contenu lu n'est pas celui du pas maximal pour `≺`.
4. **Deux conditions que `TypeContracts` ne peut pas porter.** Un `store` concurrent `ok` vise une
   feuille `StoredAccess` et rompt `VInv` (A46, prémisse `SharedWriteFree`) ; la référence accepte
   le transfert d'une feuille `Atomic` vers une feuille non `Atomic`, qui entre dans `VDom` sans
   contenu (A40, `H-xfer`).
5. **Cinq familles de pas restent hors des invariants génériques** de A34 à A36 : entrée de
   cadre, `alloc`, `spawn`, `spawn` par valeur, `transfer`. Les réductions exactes
   (`writeAcc_of_vinv`, `vinv_iff_entryCovered`) valent pour elles ; la condition qu'elles
   demandent n'y est établie que sur des exécutions concrètes.
6. **Le niveau du programme n'est atteint que pour un programme à une opération.** `H-lwf` est
   habitée sur toutes les pré-exécutions pour une écriture constante (`witness_locally_wf`) ; pour
   les programmes des cas 41 et 42 elle n'est vérifiée que le long d'une trace. A66, le jumeau de
   A68 et la seconde phrase de A64 demandent une inversion sur toutes les pré-exécutions d'un
   programme de l'instance enrichie, qui n'est pas faite.

## 1. Tâche 0

Aucun écart, aucun cas d'arrêt. Contrôles faits avant tout fichier nouveau, sans rebasage.

| Contrôle | Attendu | Obtenu |
|---|---|---|
| `git ls-remote origin main` | `436141f84bf418cf7c130e614abd7ac333d8e680` | `436141f84bf418cf7c130e614abd7ac333d8e680	refs/heads/main` |
| `git rev-parse --short=7 formal/spec3-m2` | `a963be4` | `a963be4` ; `T0 = a963be4d12993ffe41032c97e8ed6f0f5cafb058` |
| `git rev-parse c9060aee6e7ea20194020c0799448db3c20c2d78^{tree}` | `2d37f2fe38504d4e4a7f1f06797f575029585f91` | `2d37f2fe38504d4e4a7f1f06797f575029585f91` |
| `git merge-base --is-ancestor c9060aee… formal/spec3-m2` | code 0 | code 0 |
| `git diff --name-status c9060aee… formal/spec3-m2` | `A formal/reports/spec3-m2a.md`, rien d'autre | `A	formal/reports/spec3-m2a.md`, rien d'autre |
| `git status --porcelain` | vide | vide |
| `lake build` | succès, 147 jobs, aucun avertissement | `Build completed successfully (147 jobs).`, 0 avertissement |
| Comparaison exacte, `S` contre la pointe | code 0 ; N 2 586 ; M, Mt, A, R vides ; U 15 017 ; trois compteurs externes à 0 ; 379 déclarations avec `Classical.choice` ; les huit origines | code 0 ; N 2 586 (1 542 hors auxiliaires) ; M, Mt, A, R à 0 ; U 15 017 (9 701) ; externes 0, 0, 0 ; 379 ; les huit mêmes origines |

Compléments :

- la sortie de cette comparaison est identique, octet pour octet, à
  `~/Downloads/spec3-m2a.exactdiff.tsv` de la phase A ;
- le script de comparaison de la demande est identique à celui de la phase A (SHA-256
  `428bff4b952d53f2ef990d7d1eb506afa1ad10ae238ec7e5d9168fd99fdb4490`) ;
- la base a été construite à part, dans un arbre de travail détaché à `S` :
  `Build completed successfully (118 jobs).`, 0 avertissement ;
- les deux documents joints ont les SHA-256 annoncés.

## 2. État Git et build

| Élément | Valeur |
|---|---|
| Tête de code | `00301d1ec8c04fc0abda4974749ada59df14e446` |
| Arbre de la tête de code | `ee4555435dc7f1d83afacd69f71a84a0722b4ffa` |
| Correctif, hors dépôt | `~/Downloads/spec3-m2b.patch`, 1 466 486 octets, SHA-256 `a4448482cc94276fb4abab9a8f1bed1b8742b7e6c570618314aa98a3b60e6b06` |
| Sortie de la comparaison exacte, hors dépôt | `~/Downloads/spec3-m2b.exactdiff.tsv`, 429 662 octets, SHA-256 `b5f7d230c7a251c7c8bbf5e1618214d48ca6aaaeab1711328d76dfadb757ad3e` |
| `git status --porcelain` à la tête de code, avant et après la comparaison | vide |
| `lake build` à la tête de code, arbre propre | `Build completed successfully (170 jobs).`, 0 avertissement sur toute la sortie. Les produits de compilation des 23 modules de la phase et de `Ern` ont été supprimés avant ce build : ils sont tous reconstruits. À `S` : 118 tâches, 0 avertissement |
| `grep` d'`AGENTS.md` | aucune sortie |
| `grep -rn 'noncomputable' formal/Ern/ControlFlow/` | aucune sortie |
| Lignes de plus de 100 caractères dans les modules nouveaux | aucune |
| Noms de travail (`E9`…`E16`, `A33`…`A74`, `H-…`) dans les fichiers nouveaux | aucun |

Le correctif est `git diff --binary 436141f84bf418cf7c130e614abd7ac333d8e680 00301d1ec8c04fc0abda4974749ada59df14e446`.
Il contient le jalon 1 rebasé, la phase A et cette phase. Vérification sans extraction, sur un
index temporaire :

```text
GIT_INDEX_FILE=<tmp> git read-tree 436141f84bf418cf7c130e614abd7ac333d8e680
GIT_INDEX_FILE=<tmp> git apply --cached spec3-m2b.patch
GIT_INDEX_FILE=<tmp> git write-tree   →  ee4555435dc7f1d83afacd69f71a84a0722b4ffa
git rev-parse 00301d1^{tree}          →  ee4555435dc7f1d83afacd69f71a84a0722b4ffa
```

`git diff --name-status 436141f84bf418cf7c130e614abd7ac333d8e680 00301d1` : une ligne `M` et
54 lignes `A`, toutes sous `formal/Ern/ControlFlow/` ou `formal/reports/`.

```text
M	formal/Ern.lean
A	formal/Ern/ControlFlow/Behavior.lean
A	formal/Ern/ControlFlow/Counterexamples.lean
A	formal/Ern/ControlFlow/EvalAtomic.lean
A	formal/Ern/ControlFlow/EvalClasses.lean
A	formal/Ern/ControlFlow/EvalControl.lean
A	formal/Ern/ControlFlow/EvalControlWitnesses.lean
A	formal/Ern/ControlFlow/EvalExec.lean
A	formal/Ern/ControlFlow/EvalExecutor.lean
A	formal/Ern/ControlFlow/EvalInterface.lean
A	formal/Ern/ControlFlow/EvalMachine.lean
A	formal/Ern/ControlFlow/EvalRequest.lean
A	formal/Ern/ControlFlow/EvalResults.lean
A	formal/Ern/ControlFlow/EvalSafe.lean
A	formal/Ern/ControlFlow/EvalSoundness.lean
A	formal/Ern/ControlFlow/EvalWitnesses.lean
A	formal/Ern/ControlFlow/Exec.lean
A	formal/Ern/ControlFlow/GraphWitnessBase.lean
A	formal/Ern/ControlFlow/GraphWitnesses.lean
A	formal/Ern/ControlFlow/GraphWitnessesOrder.lean
A	formal/Ern/ControlFlow/GraphWitnessesPrior.lean
A	formal/Ern/ControlFlow/GraphWitnessesSafe.lean
A	formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean
A	formal/Ern/ControlFlow/Interface.lean
A	formal/Ern/ControlFlow/LocalSoundness.lean
A	formal/Ern/ControlFlow/Machine.lean
A	formal/Ern/ControlFlow/OrderSafe.lean
A	formal/Ern/ControlFlow/Policy.lean
A	formal/Ern/ControlFlow/PremiseWitnesses.lean
A	formal/Ern/ControlFlow/Propagation.lean
A	formal/Ern/ControlFlow/RawImage.lean
A	formal/Ern/ControlFlow/RefExec.lean
A	formal/Ern/ControlFlow/RefExecutor.lean
A	formal/Ern/ControlFlow/Reference.lean
A	formal/Ern/ControlFlow/ReferenceFrames.lean
A	formal/Ern/ControlFlow/Reorder.lean
A	formal/Ern/ControlFlow/ReorderWitnesses.lean
A	formal/Ern/ControlFlow/Scope.lean
A	formal/Ern/ControlFlow/Status.lean
A	formal/Ern/ControlFlow/Steps.lean
A	formal/Ern/ControlFlow/StoreDomain.lean
A	formal/Ern/ControlFlow/StoreEffect.lean
A	formal/Ern/ControlFlow/StoreFamilies.lean
A	formal/Ern/ControlFlow/StoreRead.lean
A	formal/Ern/ControlFlow/StoreValid.lean
A	formal/Ern/ControlFlow/StoreWitnessBase.lean
A	formal/Ern/ControlFlow/StoreWitnesses.lean
A	formal/Ern/ControlFlow/Syntax.lean
A	formal/Ern/ControlFlow/ValueCorr.lean
A	formal/Ern/ControlFlow/WitnessBase.lean
A	formal/Ern/ControlFlow/WitnessGraphs.lean
A	formal/Ern/ControlFlow/WitnessOutcomes.lean
A	formal/Ern/ControlFlow/WitnessParallel.lean
A	formal/reports/spec3-m1.md
A	formal/reports/spec3-m2a.md
```

`git diff --name-status a963be4 00301d1` :

```text
M	formal/Ern.lean
A	formal/Ern/ControlFlow/EvalControl.lean
A	formal/Ern/ControlFlow/EvalControlWitnesses.lean
A	formal/Ern/ControlFlow/EvalSoundness.lean
A	formal/Ern/ControlFlow/GraphWitnessBase.lean
A	formal/Ern/ControlFlow/GraphWitnesses.lean
A	formal/Ern/ControlFlow/GraphWitnessesOrder.lean
A	formal/Ern/ControlFlow/GraphWitnessesPrior.lean
A	formal/Ern/ControlFlow/GraphWitnessesSafe.lean
A	formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean
A	formal/Ern/ControlFlow/OrderSafe.lean
A	formal/Ern/ControlFlow/PremiseWitnesses.lean
A	formal/Ern/ControlFlow/Propagation.lean
A	formal/Ern/ControlFlow/RawImage.lean
A	formal/Ern/ControlFlow/Reorder.lean
A	formal/Ern/ControlFlow/ReorderWitnesses.lean
A	formal/Ern/ControlFlow/StoreDomain.lean
A	formal/Ern/ControlFlow/StoreEffect.lean
A	formal/Ern/ControlFlow/StoreFamilies.lean
A	formal/Ern/ControlFlow/StoreRead.lean
A	formal/Ern/ControlFlow/StoreValid.lean
A	formal/Ern/ControlFlow/StoreWitnessBase.lean
A	formal/Ern/ControlFlow/StoreWitnesses.lean
A	formal/Ern/ControlFlow/ValueCorr.lean
```

`git diff a963be4 00301d1 -- formal/Ern.lean`, lignes ajoutées ou retirées : 23 lignes `import`
ajoutées, aucune retirée.

```text
+import Ern.ControlFlow.StoreDomain
+import Ern.ControlFlow.StoreEffect
+import Ern.ControlFlow.StoreFamilies
+import Ern.ControlFlow.StoreRead
+import Ern.ControlFlow.StoreValid
+import Ern.ControlFlow.StoreWitnessBase
+import Ern.ControlFlow.StoreWitnesses
+import Ern.ControlFlow.ValueCorr
+import Ern.ControlFlow.Propagation
+import Ern.ControlFlow.Reorder
+import Ern.ControlFlow.EvalControl
+import Ern.ControlFlow.EvalSoundness
+import Ern.ControlFlow.GraphWitnessBase
+import Ern.ControlFlow.GraphWitnesses
+import Ern.ControlFlow.GraphWitnessesOrder
+import Ern.ControlFlow.GraphWitnessesPrior
+import Ern.ControlFlow.EvalControlWitnesses
+import Ern.ControlFlow.GraphWitnessesSafe
+import Ern.ControlFlow.GraphWitnessesSafeStore
+import Ern.ControlFlow.PremiseWitnesses
+import Ern.ControlFlow.ReorderWitnesses
+import Ern.ControlFlow.RawImage
+import Ern.ControlFlow.OrderSafe
```

Aucun fichier présent à `T0` n'est modifié hors ces imports. Les fichiers créés dans cette phase
ont pu être repris par un commit ultérieur de la phase : `EvalControlWitnesses.lean`,
`EvalSoundness.lean`, `GraphWitnessBase.lean`, `GraphWitnessesPrior.lean`,
`GraphWitnessesSafe.lean`, `PremiseWitnesses.lean`, `RawImage.lean`, `StoreFamilies.lean` et
`ValueCorr.lean`.

Les 24 commits de la phase, du plus ancien au plus récent. Aucun ne porte de ligne
`Co-Authored-By` ; chacun porte la ligne `Entire-Checkpoint` qu'ajoutent les hooks du dépôt.

```text
d69463a6e79c2b109a4edf105d7464e1b5247f9b feat(control-flow): add the leaf classes, the completed result and the store effect
5d8ccd0a43a175e2084f1f7dd4a18be8b76f530b feat(control-flow): prove the domain invariant of the logical store family by family
e16f95ec29e45f7d7ad7e4c8b816ccfd2d899c20 test(control-flow): add the witnesses on the domain of the logical store and on the type contracts
3157903f6cf5deeefe81c4788ac6a5bdb3a07ac8 feat(control-flow): add the read components, the validity of the store contents and the abstract decoding
f997d78c2d5cf7802db40a495debc9f5514db0b8 feat(control-flow): add the correspondence of values, the order of steps and the ordinary source
3c2ab5d13d5a7c3caa5025fc0f6cddc94723a2a8 feat(control-flow): add the raw machine, the executions, the local well-formedness and the propagation along the causal past
d09614536707630883362331f0b9540329a0bdfa feat(control-flow): add the reordering lemma, a class of commuting steps, the conditional choice and the dependency on a result
0391991e67b0bd435c648380643c6411d9f3fcd7 feat(control-flow): state the local soundness on the enriched instance and prove that an overwritten prior write has no consistent graph
0dc64f6f8b5e0713b653392a59133dedda0b83f7 test(control-flow): add the material of the witnesses with an event graph
fd9b5c7a8cb3ab5509fbdd4ea3e7540f7b629a7d test(control-flow): add the executions with two writers of one unit and with crossed writes
399c454ec6afc162aaf1f9c369f55ad2aab8fcde test(control-flow): add the executions on the order of the trace and on a value that circulates through the logical store
41468cd172f4a5378ebd99cf9bbe5392176e7efb test(control-flow): add the witnesses of the prior writes, of a leaf without unit and of a grouping cycle
2bf51296a4bf4cf4569cd05b759f27b0b37f48c6 test(control-flow): add the witnesses of the conditional choice and of a guarded access
7bffe0a10f8bd5c565561737caf0491666c9dff7 feat(control-flow): derive the coverage of observations and writes from the unit condition and add the witnesses of the two necessary premises
eac3e3adc8597ce0452460990eb03fbcd9ea5ae5 test(control-flow): prove the execution with crossed writes is a safe concurrent trace without race
8f620ed69f40c9f82756ff1916c94b10dbbd3d6d test(control-flow): add the executions that satisfy the premises on shared writes, valid writes and typed transfers
f2904ab21fe3020dfeb5c10f48c56374fb282b78 test(control-flow): add the execution in which two derivations do not commute
9103a16fa2e9081837c497d139b55acf703f6e54 feat(control-flow): prove that a raw chain with valid observations is the image of a typed chain
c252ada3b7c718ac29608c65f771585353e0fc0b style(control-flow): wrap a line of the header of the image module
c0587687d14bc0fa711478a43de0835036de356e test(control-flow): prove that both executions through the logical store are safe concurrent traces without race
321f38a59557a1ed3c105c3c457585d725b9592d test(control-flow): add the join of an identity kept since its creation, on its complete interleavings
b13edc51b5dfd49635da5323debeb9a4d1890e96 feat(control-flow): derive the order of steps from a safe concurrent trace for confined leaves and exclusive pairs
fa50bd7725afc73dce8061ff42131801e784d56c fix(control-flow): prove the valid values of the guarded access witness without a classical instance
00301d1ec8c04fc0abda4974749ada59df14e446 test(control-flow): add a locally well-formed program over all its pre-executions and the legal wait of the kept join
```

### Emplois de `set_option … in`

38 emplois, tous sur une déclaration, aucun sur un fichier. `maxHeartbeats` relève la limite
de travail de l'élaborateur pour la déclaration ; elle ne change ni l'énoncé ni ce que le noyau
vérifie.

| Module | Déclaration | Options |
|---|---|---|
| `GraphWitnesses` | `witness_two_writers` | `maxHeartbeats 4000000` |
| `GraphWitnesses` | `witness_two_writers_same` | `maxHeartbeats 4000000` |
| `GraphWitnesses` | `witness_values_not_carried` | `maxHeartbeats 4000000` |
| `GraphWitnesses` | `witness_crossed_writes` | `maxHeartbeats 8000000` |
| `GraphWitnessesOrder` | `witness_trace_order` | `maxHeartbeats 8000000` |
| `GraphWitnessesOrder` | `witness_trace_order_twin` | `maxHeartbeats 8000000` |
| `GraphWitnessesOrder` | `witness_cycle_through_store` | `maxHeartbeats 8000000` |
| `GraphWitnessesOrder` | `witness_invalid_through_store` | `maxHeartbeats 8000000` |
| `GraphWitnessesOrder` | `witness_store_ordered` | `maxHeartbeats 8000000` |
| `GraphWitnessesPrior` | `witness_reads_initial_write` | `maxHeartbeats 4000000` |
| `GraphWitnessesPrior` | `witness_prior_write_trace` | `maxHeartbeats 4000000` |
| `GraphWitnessesPrior` | `prior_write_no_graph` | `maxHeartbeats 4000000` |
| `GraphWitnessesPrior` | `witness_initial_write_justifies` | `maxHeartbeats 4000000` |
| `GraphWitnessesPrior` | `witness_write_cover_needed` | `maxHeartbeats 4000000` |
| `GraphWitnessesPrior` | `witness_zero_size` | `maxHeartbeats 4000000` |
| `GraphWitnessesSafe` | `GW7.labels_eq` | `maxHeartbeats 4000000` |
| `GraphWitnessesSafe` | `GW7.encapRun` | `maxHeartbeats 8000000` |
| `GraphWitnessesSafe` | `GW7.dat` | `maxHeartbeats 8000000` |
| `GraphWitnessesSafe` | `witness_crossed_safe` | `synthInstance.maxSize 4096` ; `synthInstance.maxHeartbeats 400000` ; `maxHeartbeats 16000000` |
| `GraphWitnessesSafeStore` | `GW42.labelsT_eq` | `maxHeartbeats 4000000` |
| `GraphWitnessesSafeStore` | `GW42.encapRunT` | `maxHeartbeats 8000000` |
| `GraphWitnessesSafeStore` | `GW42.datT` | `maxHeartbeats 8000000` |
| `GraphWitnessesSafeStore` | `GW42.labelsC_eq` | `maxHeartbeats 4000000` |
| `GraphWitnessesSafeStore` | `GW42.encapRunC` | `maxHeartbeats 8000000` |
| `GraphWitnessesSafeStore` | `GW42.datC` | `maxHeartbeats 8000000` |
| `GraphWitnessesSafeStore` | `witness_store_safe` | `synthInstance.maxSize 4096` ; `synthInstance.maxHeartbeats 400000` ; `maxHeartbeats 16000000` |
| `GraphWitnessesSafeStore` | `witness_cycle_safe` | `synthInstance.maxSize 4096` ; `synthInstance.maxHeartbeats 400000` ; `maxHeartbeats 16000000` |
| `PremiseWitnesses` | `witness_valid_writes` | `maxHeartbeats 4000000` |
| `PremiseWitnesses` | `witness_domain_run` | `maxHeartbeats 4000000` |
| `PremiseWitnesses` | `witness_transfer_typed` | `maxHeartbeats 4000000` |
| `ReorderWitnesses` | `witness_derive_order` | `maxHeartbeats 4000000` |
| `OrderSafe` | `witness_sync_unordered` | `maxHeartbeats 4000000` |

**Écart à signaler.** La demande admet `set_option maxHeartbeats … in`. Trois théorèmes
(`witness_crossed_safe`, `witness_store_safe`, `witness_cycle_safe`) portent en plus
`set_option synthInstance.maxSize 4096 in` et `set_option synthInstance.maxHeartbeats 400000 in`.
Ces deux options relèvent les limites de la recherche d'instances ; elles sont nécessaires pour
décider les conditions de `SafeConcurrentTrace` par le critère `confinedExcl_of_check` de la
référence. Les fichiers de témoins de la référence les posent au niveau du fichier
(`Ern/ConcurrencyModel/WitnessSafeCycle.lean`) ; ici elles sont posées par déclaration. La demande
ne les nomme pas : je le signale au lieu de le décider.

## 3. Audit

### Comparaison exacte `S` contre la tête de code

Depuis `formal/` à la tête de code, arbre propre, les deux arbres reconstruits juste avant :
`lake env lean --run exactdiff.lean <base>/formal . --lists`, code de sortie 0. Lignes de
synthèse, telles quelles :

```text
constants: base 80989, head 85228; declarations Ern.*: base 15017, head 19256
N: 4239 (not auxiliary: 2255)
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
N, M, A depending on Classical.choice: 1157
origins (U declarations carrying Classical.choice, used directly by N, M, A): 13 (not auxiliary: 13)
```

Lecture : 4 239 déclarations nouvelles depuis `S`, jalon 1 et phase A compris, dont 2 255 hors
auxiliaires ; M, Mt, A et R vides ; les 15 017 déclarations de la base sont U ; aucune constante
externe ne diffère ; toute déclaration N a ses axiomes dans `{propext, Quot.sound,
Classical.choice}` ; aucune n'emploie directement une constante externe porteuse ; les deux
calculs d'axiomes coïncident.

**Un échec intermédiaire, corrigé.** La comparaison lancée sur le commit `b13edc5` a échoué
(code 1) : l'auxiliaire `witness_guarded_access._proof_1_4` employait directement
`Classical.propDecidable`, constante externe porteuse, par un appel à `omega`. La preuve a été
réécrite sans `omega` (commit `fa50bd7`) ; les comparaisons sur `fa50bd7` puis sur la tête de
code sont propres. `#print axioms` ne distinguait pas ce cas : il affichait les trois axiomes
admis.

### Origines de `Classical.choice`

1 157 déclarations N dépendent de `Classical.choice`. Il n'entre que par treize déclarations de la
base, que le script liste :

```text
origin	Ern.ConcurrencyModel.acquire_classes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.newMutex_outcomes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.no_race	Ern.ConcurrencyModel.SafeTrace
origin	Ern.ConcurrencyModel.pair_confined	Ern.ConcurrencyModel.SafeTrace
origin	Ern.ConcurrencyModel.pair_exclusive	Ern.ConcurrencyModel.SafeTrace
origin	Ern.ConcurrencyModel.requests_have_outcome	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.resetLock_outcomes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.unlock_outcomes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.Events.instDecidableRelFinMoToGraph	Ern.ConcurrencyModel.EventDecide
origin	Ern.ConcurrencyModel.Events.instDecidableRelFinRfToGraph	Ern.ConcurrencyModel.EventDecide
origin	Ern.ConcurrencyModel.Events.Graph.instDecidableConflictOfDecidableEq	Ern.ConcurrencyModel.EventDecide
origin	Ern.ConcurrencyModel.Events.Graph.instDecidableEventConsistent	Ern.ConcurrencyModel.EventDecide
origin	Ern.ConcurrencyModel.Events.Graph.instDecidableRelHB	Ern.ConcurrencyModel.EventDecide
```

Huit sont celles de la phase A. Les cinq nouvelles viennent de ce que cette phase emploie pour la
première fois :

- `pair_confined` et `pair_exclusive`, appliqués par `ordAt_of_safe` (A69) ;
- `no_race`, appliqué par les trois témoins de `SafeConcurrentTrace` (`witness_crossed_safe`,
  `witness_store_safe`, `witness_cycle_safe`) ;
- `Events.Graph.instDecidableRelHB` et `Events.Graph.instDecidableConflictOfDecidableEq`,
  instances de décision de la référence, employées par les témoins qui décident `hb` ou le
  conflit sur un graphe fini.

Aucun fichier de cette phase n'écrit `Classical.*`, `Exists.choose` ou `.choose_spec`. La
tactique `omega` reste employée dans `GraphWitnessBase.lean`, `GraphWitnesses.lean` et
`PremiseWitnesses.lean` ; la comparaison exacte montre qu'aucun de ces emplois n'introduit de
constante porteuse.

### `#print axioms` des théorèmes nouveaux

280 théorèmes dans les 23 modules de la phase. Sorties de `#print axioms`, lancées par
`lake env lean` depuis `formal/` à la tête de code, dans un fichier temporaire hors dépôt qui
importe `Ern`. Les preuves indépendantes de la référence sont dans `{propext, Quot.sound}` ;
`Classical.choice` n'apparaît que par les origines ci-dessus.

| Module | Théorème | Axiomes |
|---|---|---|
| `StoreDomain` | `storedName_isSome` | `propext`, `Quot.sound` |
| `StoreDomain` | `storedName_spec` | `propext` |
| `StoreDomain` | `vdom_iff_neither` | `propext` |
| `StoreDomain` | `three_classes` | `propext` |
| `StoreDomain` | `evalResultB_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreDomain` | `readValsB_eq_of_not_stored` | `propext`, `Quot.sound` |
| `StoreDomain` | `readValsB_get` | `propext` |
| `StoreDomain` | `pin_result` | `propext`, `Quot.sound` |
| `StoreEffect` | `storeD_dom` | `propext`, `Quot.sound` |
| `StoreEffect` | `storeD_keep` | `propext`, `Quot.sound` |
| `StoreEffect` | `domContracts_read_iff` | `propext`, `Quot.sound` |
| `StoreEffect` | `store_kept` | `propext`, `Quot.sound` |
| `StoreEffect` | `estep_store_kept` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreEffect` | `erun_store_kept` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreEffect` | `vinv_of_writeAcc` | `propext`, `Quot.sound` |
| `StoreEffect` | `writeAcc_of_vinv` | `propext`, `Quot.sound` |
| `StoreEffect` | `vinv_iff_entryCovered` | `propext`, `Quot.sound` |
| `StoreEffect` | `entryCovered_of_noGain` | `propext`, `Quot.sound` |
| `StoreFamilies` | `storedBy_iff` | `propext` |
| `StoreFamilies` | `storedAccess_iff` | `propext`, `Quot.sound` |
| `StoreFamilies` | `storedAccess_of_A` | `propext`, `Quot.sound` |
| `StoreFamilies` | `storedAccess_append` | `propext`, `Quot.sound` |
| `StoreFamilies` | `storedUnique_of_A` | `propext` |
| `StoreFamilies` | `storedUnique_append` | `propext` |
| `StoreFamilies` | `usable_anti` | `propext` |
| `StoreFamilies` | `Ground.usable` | `propext` |
| `StoreFamilies` | `Ground.refl` | `propext` |
| `StoreFamilies` | `ground_set` | `propext` |
| `StoreFamilies` | `ground_set_anti` | `propext` |
| `StoreFamilies` | `Ground.trans` | `propext` |
| `StoreFamilies` | `vdom_iff_of` | `propext` |
| `StoreFamilies` | `noGain_of_ground` | `propext` |
| `StoreFamilies` | `vinv_of_same_dom` | `propext`, `Quot.sound` |
| `StoreFamilies` | `vinv_of_noGain` | `propext`, `Quot.sound` |
| `StoreFamilies` | `viewStep_ok` | `propext`, `Quot.sound` |
| `StoreFamilies` | `Deact.refl` | `propext` |
| `StoreFamilies` | `Deact.trans` | `propext` |
| `StoreFamilies` | `deact_map` | `propext` |
| `StoreFamilies` | `deact_release` | `propext` |
| `StoreFamilies` | `releaseEff_ground` | `propext` |
| `StoreFamilies` | `storedBy_of_deact` | `propext` |
| `StoreFamilies` | `storedUnique_of_deact` | `propext` |
| `StoreFamilies` | `Keeps.refl` | `propext` |
| `StoreFamilies` | `Keeps.vdom` | `propext` |
| `StoreFamilies` | `Keeps.loses` | `propext` |
| `StoreFamilies` | `Loses.noGain` | `propext` |
| `StoreFamilies` | `Keeps.then` | `propext` |
| `StoreFamilies` | `set_same` | `propext`, `Quot.sound` |
| `StoreFamilies` | `set_append` | `propext`, `Quot.sound` |
| `StoreFamilies` | `set_deact` | `propext` |
| `StoreFamilies` | `derive_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `split_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `read_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `pin_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `unpin_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `depend_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `release_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `storeEff_facts` | `propext` |
| `StoreFamilies` | `store_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `deact_cleanup` | `propext`, `Quot.sound` |
| `StoreFamilies` | `endUse_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `free_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `exitG_facts` | `propext`, `Quot.sound` |
| `StoreFamilies` | `deact_exit` | `propext`, `Quot.sound` |
| `StoreFamilies` | `exit_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `leaf_usable_of` | `propext`, `Quot.sound` |
| `StoreFamilies` | `writeAcc_write` | `propext`, `Quot.sound` |
| `StoreFamilies` | `write_unique` | `propext`, `Quot.sound` |
| `StoreFamilies` | `write_set` | `propext`, `Quot.sound` |
| `StoreFamilies` | `writeShared_set` | `propext`, `Quot.sound` |
| `StoreFamilies` | `releaseEff_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `deriveSyncEff_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `lstep_kernel` | `propext`, `Quot.sound` |
| `StoreFamilies` | `lstep_writeShared` | `propext`, `Quot.sound` |
| `StoreFamilies` | `join_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `readShared_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `terminate_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `deriveSync_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `newMutex_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `acquire_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `unlock_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `resetLock_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `newArena_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `issue_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `reset_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `lstep_keeps` | `propext`, `Quot.sound` |
| `StoreFamilies` | `lstep_loses` | `propext`, `Quot.sound` |
| `StoreFamilies` | `lstep_writes` | `propext`, `Quot.sound` |
| `StoreFamilies` | `lstep_unique` | `propext`, `Quot.sound` |
| `StoreFamilies` | `ite_some_ne_none` | `propext` |
| `StoreFamilies` | `vinv_of_write` | `propext`, `Quot.sound` |
| `StoreFamilies` | `lstep_cas_failure` | `propext`, `Quot.sound` |
| `StoreFamilies` | `lstep_cas_success` | `propext`, `Quot.sound` |
| `StoreFamilies` | `step_vinv` | `propext`, `Quot.sound` |
| `StoreFamilies` | `erun_inv` | `propext` |
| `StoreFamilies` | `erun_vinv` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreRead` | `evalResultB_read` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreRead` | `read_components` | `propext`, `Quot.sound` |
| `StoreRead` | `storedName_unique` | `propext` |
| `StoreRead` | `inherited_succ_eq` | `propext`, `Quot.sound` |
| `StoreRead` | `estep_state_of_result` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreRead` | `classes_of_permits` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreValid` | `written_valid_all` | `propext`, `Quot.sound` |
| `StoreValid` | `xferSource_typed` | `propext`, `Quot.sound` |
| `StoreValid` | `step_vvalid` | `propext`, `Quot.sound` |
| `StoreValid` | `domContracts_read_of_valid` | `propext`, `Quot.sound` |
| `StoreValid` | `read_ok_of_valid` | `propext`, `Quot.sound` |
| `StoreValid` | `read_step_same` | `propext`, `Quot.sound` |
| `StoreValid` | `write_step_store` | `propext`, `Quot.sound` |
| `StoreValid` | `transfer_source_moved` | `propext`, `Quot.sound` |
| `StoreValid` | `deferred_outside` | `propext`, `Quot.sound` |
| `StoreValid` | `transfer_step_store` | `propext`, `Quot.sound` |
| `StoreValid` | `decContracts_read_iff` | `propext`, `Quot.sound` |
| `StoreValid` | `decContracts_declared` | `propext`, `Quot.sound` |
| `StoreValid` | `decoded_components` | `propext`, `Quot.sound` |
| `StoreValid` | `dec_read_class` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreValid` | `reissued_read` | `propext`, `Classical.choice`, `Quot.sound` |
| `ValueCorr` | `opSteps_labels` | `propext`, `Classical.choice`, `Quot.sound` |
| `ValueCorr` | `opSteps_chain` | `propext`, `Classical.choice`, `Quot.sound` |
| `ValueCorr` | `Chain.split` | `propext`, `Quot.sound` |
| `ValueCorr` | `readOn_of_valR` | `propext` |
| `ValueCorr` | `not_writes_of_valW` | `propext` |
| `ValueCorr` | `rf_transport` | `propext`, `Quot.sound` |
| `ValueCorr` | `rmw_values` | `propext`, `Quot.sound` |
| `ValueCorr` | `cas_values` | `propext`, `Quot.sound` |
| `ValueCorr` | `getElem?_split` | `propext` |
| `ValueCorr` | `getElem?_append_cons` | `propext` |
| `ValueCorr` | `getElem?_split_two` | `propext` |
| `ValueCorr` | `step_not_fixes` | `propext`, `Quot.sound` |
| `ValueCorr` | `chain_kept` | `propext`, `Quot.sound` |
| `ValueCorr` | `Chain.step_at` | `propext`, `Quot.sound` |
| `ValueCorr` | `read_source` | `propext`, `Quot.sound` |
| `ValueCorr` | `read_initial` | `propext`, `Quot.sound` |
| `ValueCorr` | `lastFix_cases` | `propext`, `Quot.sound` |
| `ValueCorr` | `ordinary_source` | `propext`, `Quot.sound` |
| `ValueCorr` | `source_maximal` | `propext`, `Quot.sound` |
| `ValueCorr` | `source_unique` | `propext`, `Quot.sound` |
| `Propagation` | `written_phi` | `propext`, `Quot.sound` |
| `Propagation` | `deferred_written` | `propext`, `Quot.sound` |
| `Propagation` | `erun_prefix` | `propext`, `Classical.choice`, `Quot.sound` |
| `Propagation` | `localWF_of_locally` | `propext`, `Classical.choice`, `Quot.sound` |
| `Propagation` | `mem_unitLeaves` | `propext`, `Quot.sound` |
| `Propagation` | `classify_units` | `propext`, `Quot.sound` |
| `Propagation` | `units_eq_of_mem` | `propext`, `Quot.sound` |
| `Propagation` | `labels_getElem` | `propext` |
| `Propagation` | `stepAccess_units` | `propext`, `Quot.sound` |
| `Propagation` | `steps_po` | `propext` |
| `Propagation` | `propagate_core` | `propext`, `Quot.sound` |
| `Propagation` | `xferPhi_of_typed` | `propext`, `Quot.sound` |
| `Propagation` | `propagation` | `propext`, `Quot.sound` |
| `Propagation` | `propagation_exec` | `propext`, `Classical.choice`, `Quot.sound` |
| `Propagation` | `read_contract_ok` | `propext`, `Quot.sound` |
| `Propagation` | `validity_coverage` | `propext`, `Quot.sound` |
| `Reorder` | `Reord.refl` | aucun |
| `Reorder` | `Reord.swap` | `propext` |
| `Reorder` | `run_pull` | aucun |
| `Reorder` | `reorder_run` | aucun |
| `Reorder` | `neutral_commute` | `propext`, `Quot.sound` |
| `Reorder` | `readShared_neutral` | `propext`, `Quot.sound` |
| `Reorder` | `read_neutral` | `propext`, `Quot.sound` |
| `Reorder` | `setT_comm` | `propext` |
| `Reorder` | `estep_neutral_commute` | `propext`, `Quot.sound` |
| `EvalControl` | `head_ite` | aucun |
| `EvalControl` | `head_op` | aucun |
| `EvalControl` | `estep_ite` | `propext` |
| `EvalControl` | `estep_op_dependency` | `propext` |
| `EvalSoundness` | `ESoundAll.priorWrite` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalSoundness` | `overwritten_read` | `propext` |
| `EvalSoundness` | `writes_of_valW` | `propext` |
| `EvalSoundness` | `obs_or_written_none` | `propext`, `Quot.sound` |
| `EvalSoundness` | `unit_event_components` | `propext`, `Quot.sound` |
| `EvalSoundness` | `covered_of_unitLeaf` | `propext`, `Quot.sound` |
| `EvalSoundness` | `prior_write_unjustified` | `propext`, `Quot.sound` |
| `RawImage` | `eLabel_typed` | `propext`, `Quot.sound` |
| `RawImage` | `obsAt_typed` | `propext`, `Quot.sound` |
| `RawImage` | `written_typed` | `propext`, `Quot.sound` |
| `RawImage` | `updateV_typed` | `propext`, `Quot.sound` |
| `RawImage` | `evalStep_typed` | `propext`, `Quot.sound` |
| `RawImage` | `reject_typed` | `propext`, `Classical.choice`, `Quot.sound` |
| `RawImage` | `chain_typed` | `propext`, `Quot.sound` |
| `RawImage` | `raw_chain_image` | `propext`, `Quot.sound` |
| `StoreWitnessBase` | `bPreExec` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnessBase` | `vinv_of_seven` | `propext` |
| `StoreWitnesses` | `storedUnique_of_roots` | `propext` |
| `StoreWitnesses` | `witness_store_init` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_atomic_stored` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_place_root` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_dead_place` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `atomic_store_blind` | `propext`, `Quot.sound` |
| `StoreWitnesses` | `step_store_determined` | `propext`, `Quot.sound` |
| `StoreWitnesses` | `witness_atomic_transfer` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_store_leaf` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_residual_read` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_stored_write` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_shared_write_stored` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_copy` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_name_copy` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_stale_name` | `propext`, `Classical.choice`, `Quot.sound` |
| `StoreWitnesses` | `witness_read_contract` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessBase` | `gPreExec` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessBase` | `vcStep_sound` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `valueCorr_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `covered_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `obsWrite_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `obsCovered_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `vcStep_complete` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `valueCorr_check_complete` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `valueCorr_read_unique` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `readsV_cases` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `readsV_of_region` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `lastFix_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `lastFix_unique` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `obsAt_mem` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `priorWrite_iff` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `writesOK_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `readRegion_eq` | `propext` |
| `GraphWitnessBase` | `written_mem` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `storeInDom_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `xferSource_none` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `xferPhi_of_none` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `initWrites_of_value` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `nonUnitObs_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `obsOKB_of` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `readOKB_of` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `localWF_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `readsV_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `not_ordAt_of_rev` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `stepPremises_of_check` | `propext`, `Quot.sound` |
| `GraphWitnessBase` | `bV0_none` | `propext`, `Quot.sound` |
| `GraphWitnesses` | `gExec` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnesses` | `witness_two_writers` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnesses` | `witness_two_writers_same` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnesses` | `witness_values_not_carried` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnesses` | `witness_crossed_writes` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnesses` | `no_total_order` | `propext`, `Quot.sound` |
| `GraphWitnessesOrder` | `witness_trace_order` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesOrder` | `witness_trace_order_twin` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesOrder` | `validB_zero` | aucun |
| `GraphWitnessesOrder` | `ty0_total` | aucun |
| `GraphWitnessesOrder` | `witness_cycle_through_store` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesOrder` | `witness_invalid_through_store` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesOrder` | `witness_store_ordered` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesPrior` | `getElem?_pred` | `propext` |
| `GraphWitnessesPrior` | `witness_reads_initial_write` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesPrior` | `witness_prior_write_trace` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesPrior` | `prior_write_no_graph` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesPrior` | `witness_initial_write_justifies` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesPrior` | `witness_write_cover_needed` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesPrior` | `read_obs_determined` | `propext`, `Quot.sound` |
| `GraphWitnessesPrior` | `witness_zero_size` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesPrior` | `witness_grouping_cycle` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesSafe` | `eNamed_zero` | `propext`, `Quot.sound` |
| `GraphWitnessesSafe` | `chain_lstep` | `propext`, `Quot.sound` |
| `GraphWitnessesSafe` | `GW7.labels_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesSafe` | `GW7.encapRun` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesSafe` | `witness_crossed_safe` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesSafeStore` | `GW42.labelsT_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesSafeStore` | `GW42.encapRunT` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesSafeStore` | `GW42.labelsC_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesSafeStore` | `GW42.encapRunC` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesSafeStore` | `witness_store_safe` | `propext`, `Classical.choice`, `Quot.sound` |
| `GraphWitnessesSafeStore` | `witness_cycle_safe` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalControlWitnesses` | `witness_unselected_reject` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalControlWitnesses` | `witness_guarded_access` | `propext`, `Classical.choice`, `Quot.sound` |
| `EvalControlWitnesses` | `witness_join_kept` | `propext`, `Classical.choice`, `Quot.sound` |
| `PremiseWitnesses` | `sharedWriteFree_iff` | `propext`, `Quot.sound` |
| `PremiseWitnesses` | `validWrites_of_writesOK` | `propext` |
| `PremiseWitnesses` | `not_validWrites_of_store` | `propext`, `Quot.sound` |
| `PremiseWitnesses` | `xferTyped_of_check` | `propext`, `Quot.sound` |
| `PremiseWitnesses` | `opSteps_end` | `propext`, `Classical.choice`, `Quot.sound` |
| `PremiseWitnesses` | `chain_vvalid` | `propext`, `Quot.sound` |
| `PremiseWitnesses` | `witness_valid_writes` | `propext`, `Classical.choice`, `Quot.sound` |
| `PremiseWitnesses` | `witness_domain_run` | `propext`, `Classical.choice`, `Quot.sound` |
| `PremiseWitnesses` | `witness_transfer_typed` | `propext`, `Classical.choice`, `Quot.sound` |
| `PremiseWitnesses` | `singleOp_step` | `propext` |
| `PremiseWitnesses` | `singleOp_fronts` | `propext` |
| `PremiseWitnesses` | `witness_locally_wf` | `propext`, `Classical.choice`, `Quot.sound` |
| `ReorderWitnesses` | `witness_derive_order` | `propext`, `Classical.choice`, `Quot.sound` |
| `OrderSafe` | `ordAt_of_safe` | `propext`, `Classical.choice`, `Quot.sound` |
| `OrderSafe` | `witness_sync_unordered` | `propext`, `Classical.choice`, `Quot.sound` |


## 4. Fragment, prémisses nommées et définitions E9 à E16

Chaque définition est donnée par sa déclaration entière et par la sortie de
`#check @Ern.ControlFlow.<nom>`, qui montre tous les paramètres et toutes les instances. Les
sorties viennent d'un fichier temporaire hors dépôt, lancé par `lake env lean` depuis `formal/` à
la tête de code ; il importe `Ern`, ouvre `Ern.ControlFlow` et les espaces de noms
`Ern.MemoryModel`, `Ern.MemoryModel.Access`, `Ern.ConcurrencyModel` et
`Ern.ConcurrencyModel.Events`, avec la largeur d'affichage par défaut.

### Le fragment tel que formalisé

- **Instance.** Tout est posé sur `evalInterface ks L K T D` de la phase A, sans seconde
  interface ni type de requêtes nouveau. Les résultats généraux sont quantifiés sur `ks`, `L`,
  `K`, et, sauf mention, sur `T` et `D`.
- **Types.** `K.tyOf` donne à chaque feuille un type déclaré, et un seul. Le contenu logique d'une
  feuille non `Atomic` est sa valeur ; le seul codage est celui de E13.
- **Valeurs du graphe.** Les graphes ont des contextes et des valeurs dans `Nat`
  (`Events.Graph E Nat U Nat S`). `rf` n'est pas étendu aux feuilles non `Atomic` : leurs valeurs
  restent du côté de la machine.
- **Traces.** Finies. L'énumération des traces non bornées n'est pas traitée.
- **Un événement par pas.** La correspondance `StepEvents` de la référence est employée telle
  quelle : `ValueCorr` ne contraint que les pas qui ont exactement une unité.
- **Machine brute.** L'instance sur le contrat `rawK K`. Les théorèmes de propagation sont
  énoncés pour tout contrat `K`, donc pour elle.

### Décisions de représentation

1. **Utilisabilité d'une feuille** (`VDom`) : lue sur l'état de tous les contextes (`SC.flat`),
   non sur la vue du contexte demandeur. Elle lit l'appartenance des cadres aux piles.
2. **Nom d'une autorité stockée** (`storedName`) : la première autorité active et dérivée de la
   liste dont le détenteur est la feuille. Sous l'unicité de A34 c'est la seule
   (`storedName_unique`).
3. **Feuille des deux classes** : `readValsB` rend l'observation pour une feuille `Atomic`, même
   si elle détient une autorité stockée. A33 étant réfuté, ce cas existe.
4. **Effet différé** (`storeD`) : une seule fonction pour les seize familles, selon le principe
   de E11. Une feuille entrante qui était déjà `Init`, utilisable et `StoredAccess` reçoit le
   contenu résiduel `resid a l` ; toute autre feuille entrante reçoit le contenu de sa source
   `xferSource`, ou rien.
5. **Source d'un transfert** (`xferSource`) : pour un `spawn` par valeur, le premier de ses
   transferts qui a une source pour la feuille, lu sur les places du successeur, où les
   destinations existent.
6. **Pas d'opération d'une trace** (`OpStep`, `opSteps`, `Chain`) : la liste des pas d'opération,
   chacun avec son contexte, sa requête, son observation et les états enrichis avant et après.
   L'indice d'un pas dans cette liste est son indice dans `eprojLabels`.
7. **Pas qui fixe un contenu** (`OpStep.Fixes`) : il écrit la feuille, non `Atomic`, ou la feuille
   entre dans `VDom` par lui. La seconde branche couvre le transfert et le contenu résiduel sans
   les distinguer.
8. **`H-ord`** : `OrdAt` en un pas, `TraceOrdered` en tous. La forme locale sert à A63, qui ne
   demande l'ordre que dans le passé causal d'un événement.
9. **`H-cov`** (`StepCovered`) : la première composante demande un événement à tout pas qui a une
   unité, en plus des pas qui lisent ou fixent un contenu.
10. **`H-lwf`** : deux formes. `LocalWF` porte sur la liste des pas d'une trace ; `LocallyWF`
    porte sur le programme, par toutes ses pré-exécutions. `localWF_of_locally` passe de la
    seconde à la première.
11. **Témoins de la machine brute.** Ils tournent sur l'instance de contrat `gK ty0`, dont le
    domaine d'observation est total (`ty0_total`), avec les contrats de type des bornes `tyB`.
    Ce n'est pas, syntaxiquement, `rawK (gK tyB)` : les deux contrats ont les mêmes valeurs
    observables, et les contrats de type et `H-wfw` sont ceux de `tyB`.
12. **Soundness locale** : `ESoundAll`, `EPriorWrite` et `ESoundPriorWrite` sont posés sur
    l'instance enrichie. `EPriorWrite` porte sur toute observation d'unité (`EReq.obsAt`), non
    sur le seul `readShared`.

### E9 — Fonction de résultat complétée

**`readValsB`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 107 à 117. Déclaration entière :

```lean
/-- The components of the result of an ordinary read of the region `ls` (B1.4.1.3, B1.4.1.4;
Spec 1 §66), in the order of the region, by the class of the leaf: for an `Atomic` unit, the value
the step observes for it; for a leaf that holds a stored authority, the name of that authority,
read from `S_C`; for another leaf, the content of the logical store. A leaf that is both `Atomic`
and `StoredAccess` gives the observation. -/
def readValsB (ks : KShared) (K : TyContract) (s : SC) (V : VStore) (ls : List Nat)
    (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) :
    List (Option Nat) :=
  ls.attach.map fun x =>
    if h : AtomicLeaf ks x.1 then some (o x.1 x.2 h).1
    else if StoredAccess s x.1 then storedName s x.1 else V x.1
```

Sortie de `#check @Ern.ControlFlow.readValsB` :

```text
readValsB : (ks : KShared) →
  (K : TyContract) →
    SC →
      VStore →
        (ls : List Nat) → ((l : Nat) → l ∈ ls → AtomicLeaf ks l → { v // K.Valid (K.tyOf l) v }) → List (Option Nat)
```

**`resultOfB`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 119 à 125. Déclaration entière :

```lean
/-- The completed result of a successful step (B1.4.1.3): the result `resultOf` of the enriched
instance, except that `pin` returns the identity of the pinning obligation its step creates (Spec
1 §74), and that an ordinary read returns `readValsB`. -/
def resultOfB (ks : KShared) (K : TyContract) : (r : EReq) → EObs ks K r → RefState → VStore → Res
  | .kernel (.pin _) _, _, s, _ => .ids [s.1.pins.length]
  | .kernel (.read _ ls) _, o, s, V => .vals (readValsB ks K s.1 V ls o)
  | r, o, s, V => resultOf ks K r o s V
```

Sortie de `#check @Ern.ControlFlow.resultOfB` :

```text
resultOfB : (ks : KShared) → (K : TyContract) → (r : EReq) → EObs ks K r → RefState → VStore → Res
```

**`evalResultB`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 127 à 132. Déclaration entière :

```lean
/-- **The completed result function of the enriched instance** (B1.4.1.3): `resultOfB` on the
request, the observation of the step, the inherited state and the logical store before the step.
A name it returns is a designation: the function reads `S_C` and changes nothing. -/
def evalResultB (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) : ResultFn (evalInterface ks L K T D) :=
  fun r _ o st _ => resultOfB ks K r o st.1 st.2
```

Sortie de `#check @Ern.ControlFlow.evalResultB` :

```text
evalResultB : (ks : KShared) →
  (L : MutexLayout) → (K : TyContract) → (T : TypeContracts) → (D : DeferredV) → ResultFn (evalInterface ks L K T D)
```

**`evalResultB_eq`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 134 à 145. Texte source, preuve exclue :

```lean
/-- The completed result function is the result function `evalResult` on every request other than
a `pin` and an ordinary read (B1.4.1.3). -/
theorem evalResultB_eq {r : EReq} (hp : ∀ p w, r ≠ .kernel (.pin p) w)
    (hr : ∀ a ls w, r ≠ .kernel (.read a ls) w) (c : Nat) (o : EObs ks K r) (st st' : EState) :
    evalResultB ks L K T D r c o st st' = evalResult ks L K T D r c o st st' :=
```

Sortie de `#check @Ern.ControlFlow.evalResultB_eq` :

```text
@evalResultB_eq : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {r : EReq},
  (∀ (p : Nat) (w : KWritten (KernelOp.pin p)), r ≠ EReq.kernel (KernelOp.pin p) w) →
    (∀ (a : Nat) (ls : List Nat) (w : KWritten (KernelOp.read a ls)), r ≠ EReq.kernel (KernelOp.read a ls) w) →
      ∀ (c : Nat) (o : EObs ks K r) (st st' : EState),
        evalResultB ks L K T D r c o st st' = evalResult ks L K T D r c o st st'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


`evalResultB` est une `ResultFn (evalInterface ks L K T D)`. `evalResultB_eq` l'identifie à
`evalResult` hors `pin` et lecture ordinaire. La composante d'une feuille `StoredAccess` est un
nom lu dans `S_C` : la fonction ne change rien (A39).

### E10 — Classes de feuilles, domaine candidat, invariants

**`StoredBy`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 32 à 38. Déclaration entière :

```lean
/-- Authority `a` is active, derived, and has the place `l` for holder (B1.4.1.4; Spec 1 §42,
§65). -/
def StoredBy (s : SC) (l a : Nat) : Prop :=
  OptP (s.A[a]?) (fun y => y.active = true ∧ y.origin ≠ none ∧ y.holder = .place l) False

instance (s : SC) (l a : Nat) : Decidable (StoredBy s l a) := by
  unfold StoredBy; infer_instance
```

Sortie de `#check @Ern.ControlFlow.StoredBy` :

```text
StoredBy : SC → Nat → Nat → Prop
```

**`StoredAccess`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 40 à 45. Déclaration entière :

```lean
/-- `StoredAccess` (B1.4.1.4): an active, derived authority of the state has the leaf `l` for
holder (Spec 1 §42, §65). A root authority held by a place does not make it so. -/
def StoredAccess (s : SC) (l : Nat) : Prop := ∃ a ∈ List.range s.A.length, StoredBy s l a

instance (s : SC) (l : Nat) : Decidable (StoredAccess s l) := by
  unfold StoredAccess; infer_instance
```

Sortie de `#check @Ern.ControlFlow.StoredAccess` :

```text
StoredAccess : SC → Nat → Prop
```

**`storedName`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 47 à 50. Déclaration entière :

```lean
/-- The identity of the stored authority that leaf `l` holds, read from `S_C` (B1.4.1.4, B1.4.3):
the first active, derived authority whose holder is `l`. It is a designation, not a right. -/
def storedName (s : SC) (l : Nat) : Option Nat :=
  (List.range s.A.length).find? fun a => decide (StoredBy s l a)
```

Sortie de `#check @Ern.ControlFlow.storedName` :

```text
storedName : SC → Nat → Option Nat
```

**`VDom`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 68 à 76. Déclaration entière :

```lean
/-- `VDom` (B1.4.1.4), the candidate domain of the logical store: `l` is a leaf, usable, `Init`,
neither `Atomic` (C35) nor `StoredAccess`. Usability is that of the leaf itself, on the state of
all contexts (`SC.flat`): it reads the membership of frames in the stacks, not the requesting
context. -/
def VDom (ks : KShared) (s : SC) (l : Nat) : Prop :=
  isLeaf s.P l ∧ s.flat.Usable l ∧ s.I l = .init ∧ ¬ AtomicLeaf ks l ∧ ¬ StoredAccess s l

instance (ks : KShared) (s : SC) (l : Nat) : Decidable (VDom ks s l) := by
  unfold VDom; infer_instance
```

Sortie de `#check @Ern.ControlFlow.VDom` :

```text
VDom : KShared → SC → Nat → Prop
```

**`VInv`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 78 à 79. Déclaration entière :

```lean
/-- `VInv` (B1.4.1.4): the domain of the logical store is exactly `VDom`, in both directions. -/
def VInv (ks : KShared) (s : SC) (V : VStore) : Prop := ∀ l, (V l).isSome = true ↔ VDom ks s l
```

Sortie de `#check @Ern.ControlFlow.VInv` :

```text
VInv : KShared → SC → VStore → Prop
```

**`VValid`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 81 à 83. Déclaration entière :

```lean
/-- `VValid` (B1.4.1.4; Spec 1 §15.4, §84): every entry of the logical store is a valid value of
the declared type of its leaf. It says nothing of the domain: it is distinct from `VInv`. -/
def VValid (K : TyContract) (V : VStore) : Prop := ∀ l v, V l = some v → K.Valid (K.tyOf l) v
```

Sortie de `#check @Ern.ControlFlow.VValid` :

```text
VValid : TyContract → VStore → Prop
```


`VDom` n'a pas été modifié pour faire passer une preuve.

### E11 — Effet différé du fragment

**`xferSource`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 35 à 45. Déclaration entière :

```lean
/-- The source leaf whose content the step of a request moves into leaf `l` (B1.4.5): for a
`transfer` (Spec 1 §63), the leaf of the source that corresponds to `l`; for a by-value `spawn`
(C5), the same for the first of its transfers that has one, read on the places of the successor,
where the destinations exist. No other request moves a content. -/
def xferSource : EReq → RefState → RefState → Nat → Option Nat
  | .kernel (.transfer src dst) _, s, _, l =>
    (footprint s.1.P src).find? fun l' => decide (corr s.1.P src dst l' = some l)
  | .spawnVal _ _ vs, _, s', l =>
    vs.findSome? fun v =>
      (footprint s'.1.P v.1).find? fun l' => decide (corr s'.1.P v.1 v.2 l' = some l)
  | _, _, _, _ => none
```

Sortie de `#check @Ern.ControlFlow.xferSource` :

```text
xferSource : EReq → RefState → RefState → Nat → Option Nat
```

**`storeD`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 47 à 65. Déclaration entière :

```lean
/-- **The deferred effect of the fragment** (B1.4.5; Spec 1 §59), an instance of `DeferredV`, a
function of the request, the inherited state, its successor and the store:

* a leaf outside `VDom` of the successor has no content;
* a leaf in `VDom` before and after keeps its content;
* a leaf that enters `VDom` and held a stored authority, being already a usable `Init` leaf,
  receives the residual content `resid a l` of the authority `a` it held;
* another leaf that enters `VDom` receives the content of its source leaf `xferSource`, and none
  when it has no source.

The residual content `resid` is a parameter that nothing interprets, a function of the identity
of the authority and of the leaf. -/
def storeD (ks : KShared) (resid : Nat → Nat → Nat) : DeferredV := fun r _ s s' V l =>
  if VDom ks s'.1 l then
    if VDom ks s.1 l then V l
    else if StoredAccess s.1 l ∧ isLeaf s.1.P l ∧ s.1.flat.Usable l ∧ s.1.I l = .init then
      (storedName s.1 l).map fun a => resid a l
    else (xferSource r s s' l).bind V
  else none
```

Sortie de `#check @Ern.ControlFlow.storeD` :

```text
storeD : KShared → (Nat → Nat → Nat) → DeferredV
```

**`storeD_dom`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 67 à 73. Texte source, preuve exclue :

```lean
/-- B1.4.5: after a deferred step the store is restricted to `VDom` of the successor. -/
theorem storeD_dom {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {s s' : RefState} {V : VStore}
    {l : Nat} (h : (storeD ks resid r c s s' V l).isSome = true) : VDom ks s'.1 l :=
```

Sortie de `#check @Ern.ControlFlow.storeD_dom` :

```text
@storeD_dom : ∀ {ks : KShared} {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {s s' : RefState} {V : VStore} {l : Nat},
  (storeD ks resid r c s s' V l).isSome = true → VDom ks s'.fst l
```

Axiomes : `propext`, `Quot.sound`.

**`storeD_keep`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 75 à 78. Texte source, preuve exclue :

```lean
/-- B1.4.5: a leaf in `VDom` before and after a deferred step keeps its content. -/
theorem storeD_keep {resid : Nat → Nat → Nat} (r : EReq) (c : Nat) {s s' : RefState} (V : VStore)
    {l : Nat} (h : VDom ks s.1 l) (h' : VDom ks s'.1 l) : storeD ks resid r c s s' V l = V l :=
```

Sortie de `#check @Ern.ControlFlow.storeD_keep` :

```text
@storeD_keep : ∀ {ks : KShared} {resid : Nat → Nat → Nat} (r : EReq) (c : Nat) {s s' : RefState} (V : VStore) {l : Nat},
  VDom ks s.fst l → VDom ks s'.fst l → storeD ks resid r c s s' V l = V l
```

Axiomes : `propext`, `Quot.sound`.


### E12 — Contrats de type du fragment

**`domContracts`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 82 à 98. Déclaration entière :

```lean
/-- **The type contracts of the fragment** (Spec 1 §15.4, §16.4, §66.3, §67.3, §82.3), an instance
of `TypeContracts`:

* read: every leaf of the region that is in `VDom` has in the store a content that is a valid
  value of its declared type (Spec 1 §15.4, §66.3);
* write: every content written is a valid value of the declared type of its leaf, `Atomic` or not
  (Spec 1 §16.4, §67.3), and no written leaf holds a stored authority (Spec 1 §82.3).

The contract of the read reads the logical store: it does not satisfy
`TypeContracts.StoreFree`. -/
def domContracts (ks : KShared) (K : TyContract) : TypeContracts where
  readOK st V _ _ ls :=
    ∀ l ∈ ls, VDom ks st.1 l → OptP (V l) (fun v => K.Valid (K.tyOf l) v) False
  writeOK st _ _ _ ls w :=
    (∀ l ∈ ls, K.Valid (K.tyOf l) (w l)) ∧ ∀ l ∈ ls, ¬ StoredAccess st.1 l
  readDec _ _ _ _ _ := inferInstance
  writeDec _ _ _ _ _ _ := inferInstance
```

Sortie de `#check @Ern.ControlFlow.domContracts` :

```text
domContracts : KShared → TyContract → TypeContracts
```

**`domContracts_read_iff`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 100 à 107. Texte source, preuve exclue :

```lean
/-- The contract of the read of `domContracts`, as the existence of a valid content. -/
theorem domContracts_read_iff {st : RefState} {V : VStore} {c a : Nat} {ls : List Nat} :
    (domContracts ks K).readOK st V c a ls ↔
      ∀ l ∈ ls, VDom ks st.1 l → ∃ v, V l = some v ∧ K.Valid (K.tyOf l) v :=
```

Sortie de `#check @Ern.ControlFlow.domContracts_read_iff` :

```text
@domContracts_read_iff : ∀ {ks : KShared} {K : TyContract} {st : RefState} {V : VStore} {c a : Nat} {ls : List Nat},
  (domContracts ks K).readOK st V c a ls ↔
    ∀ (l : Nat), l ∈ ls → VDom ks st.fst l → ∃ v, V l = some v ∧ K.Valid (K.tyOf l) v
```

Axiomes : `propext`, `Quot.sound`.


Le contrat de lecture lit `V` : il ne satisfait pas `TypeContracts.StoreFree`.

### E13 — Contrat de décodage abstrait

**`decContracts`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 278 à 291. Déclaration entière :

```lean
/-- **The read contracts with an abstract decoding** (Spec 1 §15.4, §84, §86; B1.4.1.4, B1.4.5), a
family of `TypeContracts`. Parameters: `rty a l`, the type at which the access `a` reads the leaf
`l`; `Decode l τ x v`, a relation between a content `x` of the leaf `l` and a value `v` at the
type `τ`, of which no uniqueness is assumed; the decidability of the existence of a valid decoded
value. The read is permitted when every content of the domain it reads decodes, at the type
requested, into a valid value of that type. The write contract is that of `domContracts`. -/
def decContracts (ks : KShared) (K : TyContract) (rty : Nat → Nat → K.Ty)
    (Decode : Nat → K.Ty → Nat → Nat → Prop)
    (dec : ∀ l τ x, Decidable (∃ v, Decode l τ x v ∧ K.Valid τ v)) : TypeContracts where
  readOK st V _ a ls := ∀ l ∈ ls, VDom ks st.1 l →
    OptP (V l) (fun x => ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v) False
  writeOK := (domContracts ks K).writeOK
  readDec _ _ _ _ _ := haveI := dec; inferInstance
  writeDec := (domContracts ks K).writeDec
```

Sortie de `#check @Ern.ControlFlow.decContracts` :

```text
decContracts : KShared →
  (K : TyContract) →
    (Nat → Nat → K.Ty) →
      (Decode : Nat → K.Ty → Nat → Nat → Prop) →
        ((l : Nat) → (τ : K.Ty) → (x : Nat) → Decidable (∃ v, Decode l τ x v ∧ K.Valid τ v)) → TypeContracts
```

**`decContracts_read_iff`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 296 à 304. Texte source, preuve exclue :

```lean
/-- The read contract of `decContracts`, as the existence of a content that decodes. -/
theorem decContracts_read_iff {st : RefState} {V : VStore} {c a : Nat} {ls : List Nat} :
    (decContracts ks K rty Decode dec).readOK st V c a ls ↔
      ∀ l ∈ ls, VDom ks st.1 l →
        ∃ x, V l = some x ∧ ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v :=
```

Sortie de `#check @Ern.ControlFlow.decContracts_read_iff` :

```text
@decContracts_read_iff : ∀ {ks : KShared} {K : TyContract} {rty : Nat → Nat → K.Ty}
  {Decode : Nat → K.Ty → Nat → Nat → Prop}
  {dec : (l : Nat) → (τ : K.Ty) → (x : Nat) → Decidable (∃ v, Decode l τ x v ∧ K.Valid τ v)} {st : RefState}
  {V : VStore} {c a : Nat} {ls : List Nat},
  (decContracts ks K rty Decode dec).readOK st V c a ls ↔
    ∀ (l : Nat), l ∈ ls → VDom ks st.fst l → ∃ x, V l = some x ∧ ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v
```

Axiomes : `propext`, `Quot.sound`.

**`declDec`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 306 à 309. Déclaration entière :

```lean
/-- The decidability of the decoding by equality. -/
def declDec (K : TyContract) (l : Nat) (τ : K.Ty) (x : Nat) :
    Decidable (∃ v, (fun (_ : Nat) (_ : K.Ty) (x v : Nat) => x = v) l τ x v ∧ K.Valid τ v) :=
  decidable_of_iff (K.Valid τ x) ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩
```

Sortie de `#check @Ern.ControlFlow.declDec` :

```text
declDec : (K : TyContract) →
  (l : Nat) → (τ : K.Ty) → (x : Nat) → Decidable (∃ v, (fun x x_1 x_2 v => x_2 = v) l τ x v ∧ K.Valid τ v)
```

**`decContracts_declared`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 311 à 326. Texte source, preuve exclue :

```lean
/-- **Spec 1 §15.4; B1.4.5**: the type contracts of the fragment are the contracts with decoding
in which the type requested is the declared type of the leaf and the decoding is the equality:
the two permit the same requests. -/
theorem decContracts_declared (r : EReq) (c : Nat) (st : RefState) (V : VStore) :
    (decContracts ks K (fun _ l => K.tyOf l) (fun _ _ x v => x = v) (declDec K)).Permits r c st V ↔
      (domContracts ks K).Permits r c st V :=
```

Sortie de `#check @Ern.ControlFlow.decContracts_declared` :

```text
@decContracts_declared : ∀ {ks : KShared} {K : TyContract} (r : EReq) (c : Nat) (st : RefState) (V : VStore),
  (decContracts ks K (fun x l => K.tyOf l) (fun x x_1 x_2 v => x_2 = v) (declDec K)).Permits r c st V ↔
    (domContracts ks K).Permits r c st V
```

Axiomes : `propext`, `Quot.sound`.


`Decode` est une relation ; son unicité n'est pas supposée. La décidabilité de l'existence d'une
valeur décodée valide est un paramètre, parce que `TypeContracts` demande des contrats décidables.

### E14 — Correspondance des valeurs

**`OpStep`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 35 à 42. Déclaration entière :

```lean
/-- An operation step of an enriched run (B1.4.1.3): its context, its request, its observation,
the enriched states before and after it. -/
structure OpStep (ks : KShared) (K : TyContract) where
  ctx : Nat
  req : EReq
  obs : EObs ks K req
  pre : EState
  post : EState
```

Sortie de `#check @Ern.ControlFlow.OpStep` :

```text
OpStep : KShared → TyContract → Type
```

**`opSteps`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 44 à 52. Déclaration entière :

```lean
/-- The operation steps of a trace that starts in the state `st`, in order (B1.4.1.3). The index
of a step in this list is its index in the projection `eprojLabels`. -/
def opSteps : EState →
    List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)) →
    List (OpStep ks K)
  | _, [] => []
  | st, (.op c r o _, cfg) :: tr => ⟨c, r, o, st, cfg.st⟩ :: opSteps cfg.st tr
  | _, (.ctl _, cfg) :: tr => opSteps cfg.st tr
  | _, (.fail _ _ _, cfg) :: tr => opSteps cfg.st tr
```

Sortie de `#check @Ern.ControlFlow.opSteps` :

```text
@opSteps : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} →
      {T : TypeContracts} →
        {D : DeferredV} →
          EState → List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)) → List (OpStep ks K)
```

**`Chain`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 67 à 74. Déclaration entière :

```lean
/-- A list of operation steps is a chain from the state `st`: each is a successful step of the
enriched instance, from the state the previous one reaches (B1.4.1.3). -/
inductive Chain (L : MutexLayout) (T : TypeContracts) (D : DeferredV) :
    EState → List (OpStep ks K) → Prop where
  | nil {st : EState} : Chain L T D st []
  | cons {x : OpStep ks K} {xs : List (OpStep ks K)} :
      EvalStep ks L K T D x.req x.ctx x.obs x.pre x.post → Chain L T D x.post xs →
      Chain L T D x.pre (x :: xs)
```

Sortie de `#check @Ern.ControlFlow.Chain` :

```text
@Chain : {ks : KShared} →
  {K : TyContract} → MutexLayout → TypeContracts → DeferredV → EState → List (OpStep ks K) → Prop
```

**`EReq.obsAt`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 120 à 129. Déclaration entière :

```lean
/-- The value that the step of a request observes for the `Atomic` leaf `l` (C36, C37, C39;
B1.4.7): the component of an ordinary read for an `Atomic` leaf of its region; the value of a
`readShared`, of an RMW, of a compare-and-exchange for their leaf. -/
def EReq.obsAt : (r : EReq) → EObs ks K r → Nat → Option Nat
  | .kernel (.read _ ls) _, o, l =>
    if h : l ∈ ls ∧ AtomicLeaf ks l then some (o l h.1 h.2).1 else none
  | .readShared _ l' _, v, l => if l = l' then some v.1 else none
  | .rmw _ l' _ _, v, l => if l = l' then some v.1 else none
  | .cas _ l' _ _ _ _, p, l => if l = l' then some p.1.1 else none
  | _, _, _ => none
```

Sortie de `#check @Ern.ControlFlow.EReq.obsAt` :

```text
@EReq.obsAt : {ks : KShared} → {K : TyContract} → (r : EReq) → EObs ks K r → Nat → Option Nat
```

**`unitLeaves`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 131 à 134. Déclaration entière :

```lean
/-- The `Atomic` leaves of nonzero size among those of a region (C35, C38): those that have an
atomic unit. -/
def unitLeaves (ks : KShared) (ls : List Nat) : List Nat :=
  ls.filter fun l => decide (AtomicLeaf ks l ∧ ¬ ZeroAtomic ks l)
```

Sortie de `#check @Ern.ControlFlow.unitLeaves` :

```text
unitLeaves : KShared → List Nat → List Nat
```

**`EReq.units`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 136 à 145. Déclaration entière :

```lean
/-- The `Atomic` leaves of nonzero size that a request reads or writes (C36–C39). -/
def EReq.units (ks : KShared) : EReq → List Nat
  | .kernel (.read _ ls) _ => unitLeaves ks ls
  | .kernel (.write _ ls) _ => unitLeaves ks ls
  | .kernel (.writeShared _ ls) _ => unitLeaves ks ls
  | .readShared _ l _ => unitLeaves ks [l]
  | .store _ region _ _ => unitLeaves ks region
  | .rmw _ l _ _ => unitLeaves ks [l]
  | .cas _ l _ _ _ _ => unitLeaves ks [l]
  | _ => []
```

Sortie de `#check @Ern.ControlFlow.EReq.units` :

```text
EReq.units : KShared → EReq → List Nat
```

**`OneUnit`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 147 à 149. Déclaration entière :

```lean
/-- Named premise (C26, C27; B1.4.7): the request reads or writes at most one `Atomic` leaf of
nonzero size. The correspondence of the reference gives at most one event to a step. -/
def OneUnit (ks : KShared) (r : EReq) : Prop := (r.units ks).length ≤ 1
```

Sortie de `#check @Ern.ControlFlow.OneUnit` :

```text
OneUnit : KShared → EReq → Prop
```

**`ValueCorr`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 151 à 161. Déclaration entière :

```lean
/-- **The correspondence of values** (C31, C34.1, C37, C39; B1.4.7), a predicate distinct from the
conditions of the reference: for a step that reads or writes exactly one `Atomic` leaf of nonzero
size and has an event, the value read by the read component of the event is the observation of
the step for that leaf, and the value written by its write component is the content the step
writes in it. No validity of a value is assumed. It constrains no step that has several such
leaves. -/
def ValueCorr {E U S : Type} (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph E Nat U Nat S) (ρ : StepEvents E) : Prop :=
  ∀ i x e l, steps[i]? = some x → ρ.ev i = some e → x.req.units ks = [l] →
    (∀ v, G.valR e = some v → x.req.obsAt x.obs l = some v) ∧
    (∀ v, G.valW e = some v → x.req.written x.obs l = some v)
```

Sortie de `#check @Ern.ControlFlow.ValueCorr` :

```text
@ValueCorr : {K : TyContract} →
  {E U S : Type} → (ks : KShared) → List (OpStep ks K) → Graph E Nat U Nat S → StepEvents E → Prop
```

**`StepCovered`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 206 à 214. Déclaration entière :

```lean
/-- Named premise of coverage (C27–C29, C50; B1.4.7), an obligation that the reference exports
and does not prove: every step that reads or fixes a content, or that has an `Atomic` unit, has
an event; every event that designates a unit is an initial write or the event of a step. -/
structure StepCovered {E U S : Type} (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph E Nat U Nat S) (ρ : StepEvents E) (init : E → Bool) : Prop where
  step : ∀ i x, steps[i]? = some x →
    (x.req.units ks ≠ [] ∨ (∃ l, x.Fixes ks l) ∨ ∃ l, x.ReadsV ks l) → ∃ e, ρ.ev i = some e
  unit : ∀ e u, G.unitOf e = some u →
    init e = true ∨ ∃ i, i < steps.length ∧ ρ.ev i = some e
```

Sortie de `#check @Ern.ControlFlow.StepCovered` :

```text
@StepCovered : {K : TyContract} →
  {E U S : Type} → (ks : KShared) → List (OpStep ks K) → Graph E Nat U Nat S → StepEvents E → (E → Bool) → Prop
```


Les conditions de la référence (`Corresponds`, `StepOrders`, `UnitLeaf`) sont employées telles
quelles, sur `eprojLabels` et sur les états nommés `eNamed`. `ValueCorr` en est distinct, et ne
suppose la validité d'aucune valeur.

**`eNamed`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 330 à 335. Déclaration entière :

```lean
/-- The named states of a list of operation steps from the state `st₀` (B1.1.8): state `i` is the
inherited state before step `i`, and the last one the state the steps reach. -/
def eNamed (st₀ : EState) (steps : List (OpStep ks K)) (i : Nat) : RefState :=
  match steps[i]? with
  | some x => x.pre.1
  | none => (chainEnd st₀ steps).1
```

Sortie de `#check @Ern.ControlFlow.eNamed` :

```text
@eNamed : {ks : KShared} → {K : TyContract} → EState → List (OpStep ks K) → Nat → RefState
```


### E15 — Ordre des pas, source ordinaire, `H-ord`

**`OpStep.Fixes`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 165 à 172. Déclaration entière :

```lean
/-- The step fixes the content of leaf `l` in the logical store (B1.4.5, B1.4.7): it writes `l`,
which is not `Atomic`, or `l` enters the domain by it, by a transfer or by a residual content. -/
def OpStep.Fixes (ks : KShared) (x : OpStep ks K) (l : Nat) : Prop :=
  (x.req.written x.obs l ≠ none ∧ ¬ AtomicLeaf ks l) ∨
    (VDom ks x.post.1.1 l ∧ ¬ VDom ks x.pre.1.1 l)

instance (x : OpStep ks K) (l : Nat) : Decidable (x.Fixes ks l) := by
  unfold OpStep.Fixes; infer_instance
```

Sortie de `#check @Ern.ControlFlow.OpStep.Fixes` :

```text
@OpStep.Fixes : {K : TyContract} → (ks : KShared) → OpStep ks K → Nat → Prop
```

**`OpStep.ReadsV`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 174 à 180. Déclaration entière :

```lean
/-- The step reads the content of leaf `l` of the domain in the logical store (B1.4.5, B1.4.7):
it returns it, as an ordinary read whose region holds `l`, or it moves it, as the source of a
`transfer` or of a `spawn` by value. -/
def OpStep.ReadsV (ks : KShared) (x : OpStep ks K) (l : Nat) : Prop :=
  VDom ks x.pre.1.1 l ∧
    ((∃ a ls w, x.req = .kernel (.read a ls) w ∧ l ∈ ls) ∨
      ∃ l', xferSource x.req x.pre.1 x.post.1 l' = some l)
```

Sortie de `#check @Ern.ControlFlow.OpStep.ReadsV` :

```text
@OpStep.ReadsV : {K : TyContract} → (ks : KShared) → OpStep ks K → Nat → Prop
```

**`StepPrec`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 182 à 186. Déclaration entière :

```lean
/-- The order of steps (B1.4.7; C33): steps `i` and `j` have an event, and `hb` relates the event
of `i` to that of `j`. -/
def StepPrec {E U V S : Type} (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (i j : Nat) :
    Prop :=
  ∃ a b, ρ.ev i = some a ∧ ρ.ev j = some b ∧ G.HB a b
```

Sortie de `#check @Ern.ControlFlow.StepPrec` :

```text
@StepPrec : {E U V S : Type} → Graph E Nat U V S → StepEvents E → Nat → Nat → Prop
```

**`LastFix`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 188 à 191. Déclaration entière :

```lean
/-- Step `k` is the last step before `j` that fixes the content of `l` (B1.4.7). -/
def LastFix (ks : KShared) (steps : List (OpStep ks K)) (l k j : Nat) : Prop :=
  k < j ∧ (∃ y, steps[k]? = some y ∧ y.Fixes ks l) ∧
    ∀ m z, k < m → m < j → steps[m]? = some z → ¬ z.Fixes ks l
```

Sortie de `#check @Ern.ControlFlow.LastFix` :

```text
@LastFix : {K : TyContract} → (ks : KShared) → List (OpStep ks K) → Nat → Nat → Nat → Prop
```

**`OrdAt`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 193 à 198. Déclaration entière :

```lean
/-- Named premise at step `j` (B1.4.1.4, B1.4.7): for every content of the logical store that
step `j` reads, the step that fixes it before `j` precedes `j` in the order of steps. A content of
the initial state has no step of origin. -/
def OrdAt {E U V S : Type} (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (j : Nat) : Prop :=
  ∀ x l k, steps[j]? = some x → x.ReadsV ks l → LastFix ks steps l k j → StepPrec G ρ k j
```

Sortie de `#check @Ern.ControlFlow.OrdAt` :

```text
@OrdAt : {K : TyContract} →
  {E U V S : Type} → (ks : KShared) → List (OpStep ks K) → Graph E Nat U V S → StepEvents E → Nat → Prop
```

**`TraceOrdered`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 200 à 204. Déclaration entière :

```lean
/-- Named premise (B1.4.1.4, B1.4.7): `OrdAt` at every step. It links the order of the trace to
`hb`, which the correspondence of the reference does not give. -/
def TraceOrdered {E U V S : Type} (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) : Prop :=
  ∀ j, OrdAt ks steps G ρ j
```

Sortie de `#check @Ern.ControlFlow.TraceOrdered` :

```text
@TraceOrdered : {K : TyContract} →
  {E U V S : Type} → (ks : KShared) → List (OpStep ks K) → Graph E Nat U V S → StepEvents E → Prop
```


### E16 — Machine brute, exécutions, bonne formation locale

**`rawK`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 34 à 45. Déclaration entière :

```lean
/-- The contract of values with a total observation domain (B1.4.7): every value is valid for
every type; the types, the comparison and the strength are those of `K`. The raw machine is the
enriched instance `evalInterface ks L (rawK K) (domContracts ks K) D`: its type contracts and the
formation of its written contents stay those of `K`. -/
def rawK (K : TyContract) : TyContract where
  Ty := K.Ty
  tyOf := K.tyOf
  Valid _ _ := True
  Match := K.Match
  Strong := K.Strong
  validDec _ _ := instDecidableTrue
  matchDec := K.matchDec
```

Sortie de `#check @Ern.ControlFlow.rawK` :

```text
rawK : TyContract → TyContract
```

**`EExecution`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 337 à 354. Déclaration entière :

```lean
/-- **An execution of the enriched instance** (B1.1.8): a pre-execution, an event graph that is
`EventConsistent` (C34) and has a finite causal past, and the correspondence of the reference
(C26–C28) between the projection of the pre-execution and the graph. Nothing else enters it:
neither `SafeConcurrentTrace`, nor the correspondence of values, nor a link between the order of
the trace and `hb`; these are premises of the statements that need them. -/
structure EExecution {E U S : Type} (P : RealParams (evalInterface ks L K T D))
    (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) (p : Prog (evalInterface ks L K T D))
    (tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)))
    (cfg : Config (evalInterface ks L K T D)) (G : Events.Graph E Nat U Nat S)
    (ρ : StepEvents E) : Prop where
  pre : EPreExec P R pol statics V₀ p tr cfg
  consistent : G.EventConsistent
  finitePast : G.FiniteCausalPast
  corresponds : Corresponds G
    (eNamed (evalInit ks L K T D statics V₀ p).st
      (opSteps (evalInit ks L K T D statics V₀ p).st tr))
    (eprojLabels tr) ρ
```

Sortie de `#check @Ern.ControlFlow.EExecution` :

```text
@EExecution : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} →
      {T : TypeContracts} →
        {D : DeferredV} →
          {E U S : Type} →
            RealParams (evalInterface ks L K T D) →
              ResultFn (evalInterface ks L K T D) →
                TrapPolicy →
                  Statics →
                    VStore →
                      Prog (evalInterface ks L K T D) →
                        List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D)) →
                          Config (evalInterface ks L K T D) → Graph E Nat U Nat S → StepEvents E → Prop
```

**`EReq.WritesOK`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 49 à 58. Déclaration entière :

```lean
/-- The contents that a request writes satisfy `Φ`, as a condition on the request (B1.4.7): the
operands of a write, ordinary or shared; the image by the function of an RMW of a value that
satisfies `Φ`; the replacement of a compare-and-exchange. -/
def EReq.WritesOK (Φ : Nat → Nat → Prop) : EReq → Prop
  | .kernel (.write _ ls) w => ∀ l ∈ ls, Φ l (w l)
  | .kernel (.writeShared _ ls) w => ∀ l ∈ ls, Φ l (w l)
  | .store _ region _ w => ∀ l ∈ region, Φ l (w l)
  | .rmw _ l _ f => ∀ v, Φ l v → Φ l (f v)
  | .cas _ l _ _ _ rep => Φ l rep
  | _ => True
```

Sortie de `#check @Ern.ControlFlow.EReq.WritesOK` :

```text
EReq.WritesOK : (Nat → Nat → Prop) → EReq → Prop
```

**`OpStep.ObsOK`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 107 à 109. Déclaration entière :

```lean
/-- The observations of the step satisfy `Φ` (B1.4.7). -/
def OpStep.ObsOK (Φ : Nat → Nat → Prop) (x : OpStep ks K) : Prop :=
  ∀ l v, x.req.obsAt x.obs l = some v → Φ l v
```

Sortie de `#check @Ern.ControlFlow.OpStep.ObsOK` :

```text
@OpStep.ObsOK : {ks : KShared} → {K : TyContract} → (Nat → Nat → Prop) → OpStep ks K → Prop
```

**`OpStep.ReadOK`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 111 à 115. Déclaration entière :

```lean
/-- The contents of the logical store that the step returns, as an ordinary read, satisfy `Φ`
(B1.4.7). -/
def OpStep.ReadOK (ks : KShared) (Φ : Nat → Nat → Prop) (x : OpStep ks K) : Prop :=
  ∀ a ls w, x.req = .kernel (.read a ls) w → ∀ l ∈ ls, VDom ks x.pre.1.1 l →
    ∀ v, x.pre.2 l = some v → Φ l v
```

Sortie de `#check @Ern.ControlFlow.OpStep.ReadOK` :

```text
@OpStep.ReadOK : {K : TyContract} → (ks : KShared) → (Nat → Nat → Prop) → OpStep ks K → Prop
```

**`OpStep.WrOK`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 117 à 119. Déclaration entière :

```lean
/-- The contents that the step writes satisfy `Φ` (B1.4.7). -/
def OpStep.WrOK (Φ : Nat → Nat → Prop) (x : OpStep ks K) : Prop :=
  ∀ l v, x.req.written x.obs l = some v → Φ l v
```

Sortie de `#check @Ern.ControlFlow.OpStep.WrOK` :

```text
@OpStep.WrOK : {ks : KShared} → {K : TyContract} → (Nat → Nat → Prop) → OpStep ks K → Prop
```

**`LocalWF`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 121 à 128. Déclaration entière :

```lean
/-- Local well-formedness along a list of operation steps (B1.4.7): if every result that the
earlier steps of the context of a step returned satisfies `Φ`, observations of units and contents
read in the logical store, then the contents that the request of the step writes satisfy `Φ`. -/
def LocalWF (ks : KShared) (Φ : Nat → Nat → Prop) (steps : List (OpStep ks K)) : Prop :=
  ∀ (j : Nat) (x : OpStep ks K), steps[j]? = some x →
    (∀ (i : Nat) (y : OpStep ks K), i < j → steps[i]? = some y → y.ctx = x.ctx →
      y.ObsOK Φ ∧ y.ReadOK ks Φ) →
    x.req.WritesOK Φ
```

Sortie de `#check @Ern.ControlFlow.LocalWF` :

```text
@LocalWF : {K : TyContract} → (ks : KShared) → (Nat → Nat → Prop) → List (OpStep ks K) → Prop
```

**`LocallyWF`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 130 à 141. Déclaration entière :

```lean
/-- **Named premise: the program is locally well-formed for `Φ`** (B1.4.7; B1.1.9): for every
pre-execution of the program and every context, if every result that the steps of the context
returned so far satisfies `Φ`, then the contents written by the request the context presents
satisfy `Φ`. It is stated on the instance the pre-executions are taken on; for the raw machine,
on the contract `rawK`. -/
def LocallyWF (Φ : Nat → Nat → Prop) (P : RealParams (evalInterface ks L K T D))
    (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) (p : Prog (evalInterface ks L K T D)) : Prop :=
  ∀ tr cfg, EPreExec P R pol statics V₀ p tr cfg → ∀ c r, cfg.Fronts c r →
    (∀ y ∈ opSteps (evalInit ks L K T D statics V₀ p).st tr, y.ctx = c →
      y.ObsOK Φ ∧ y.ReadOK ks Φ) →
    r.WritesOK Φ
```

Sortie de `#check @Ern.ControlFlow.LocallyWF` :

```text
@LocallyWF : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} →
      {T : TypeContracts} →
        {D : DeferredV} →
          (Nat → Nat → Prop) →
            RealParams (evalInterface ks L K T D) →
              ResultFn (evalInterface ks L K T D) →
                TrapPolicy → Statics → VStore → Prog (evalInterface ks L K T D) → Prop
```

**`localWF_of_locally`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 177 à 194. Texte source, preuve exclue :

```lean
/-- A program that is locally well-formed for `Φ` is so along the operation steps of each of its
pre-executions (B1.4.7). -/
theorem localWF_of_locally {Φ : Nat → Nat → Prop} {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics}
    {V₀ : VStore} {p : Prog (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    {cfg : Config (evalInterface ks L K T D)} (hl : LocallyWF Φ P R pol statics V₀ p)
    (h : EPreExec P R pol statics V₀ p tr cfg) :
    LocalWF ks Φ (opSteps (evalInit ks L K T D statics V₀ p).st tr) :=
```

Sortie de `#check @Ern.ControlFlow.localWF_of_locally` :

```text
@localWF_of_locally : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ : Nat → Nat → Prop} {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)}
  {pol : TrapPolicy} {statics : Statics} {V₀ : VStore} {p : Prog (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
  {cfg : Config (evalInterface ks L K T D)},
  LocallyWF Φ P R pol statics V₀ p →
    EPreExec P R pol statics V₀ p tr cfg → LocalWF ks Φ (opSteps (evalInit ks L K T D statics V₀ p).st tr)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`ESoundAll`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 32 à 37. Déclaration entière :

```lean
/-- Local soundness over all the enriched pre-executions (B1.1.9): no pre-execution of the
program, whatever its observations, reaches a pending request of class `reject`. -/
def ESoundAll (P : RealParams (evalInterface ks L K T D))
    (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) (p : Prog (evalInterface ks L K T D)) : Prop :=
  ∀ tr cfg, EPreExec P R pol statics V₀ p tr cfg → ∀ c, ¬ cfg.PendingReject c
```

Sortie de `#check @Ern.ControlFlow.ESoundAll` :

```text
@ESoundAll : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} →
      {T : TypeContracts} →
        {D : DeferredV} →
          RealParams (evalInterface ks L K T D) →
            ResultFn (evalInterface ks L K T D) → TrapPolicy → Statics → VStore → Prog (evalInterface ks L K T D) → Prop
```

**`EPriorWrite`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 39 à 45. Déclaration entière :

```lean
/-- Each value that a step observes on a leaf is one that an earlier step of the trace wrote on
the same leaf. A device of this formalization for B1.1.9: it follows the order of the trace,
which is not a memory order (C26). -/
def EPriorWrite (steps : List (OpStep ks K)) : Prop :=
  ∀ (j : Nat) (x : OpStep ks K) (l v : Nat), steps[j]? = some x →
    x.req.obsAt x.obs l = some v →
    ∃ (i : Nat) (y : OpStep ks K), i < j ∧ steps[i]? = some y ∧ y.req.written y.obs l = some v
```

Sortie de `#check @Ern.ControlFlow.EPriorWrite` :

```text
@EPriorWrite : {ks : KShared} → {K : TyContract} → List (OpStep ks K) → Prop
```

**`ESoundPriorWrite`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 47 à 53. Déclaration entière :

```lean
/-- Local soundness over the enriched pre-executions that satisfy `EPriorWrite` (B1.1.9; an
intermediate device). -/
def ESoundPriorWrite (P : RealParams (evalInterface ks L K T D))
    (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) (p : Prog (evalInterface ks L K T D)) : Prop :=
  ∀ tr cfg, EPreExec P R pol statics V₀ p tr cfg →
    EPriorWrite (opSteps (evalInit ks L K T D statics V₀ p).st tr) → ∀ c, ¬ cfg.PendingReject c
```

Sortie de `#check @Ern.ControlFlow.ESoundPriorWrite` :

```text
@ESoundPriorWrite : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} →
      {T : TypeContracts} →
        {D : DeferredV} →
          RealParams (evalInterface ks L K T D) →
            ResultFn (evalInterface ks L K T D) → TrapPolicy → Statics → VStore → Prog (evalInterface ks L K T D) → Prop
```

**`ESoundAll.priorWrite`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 55 à 59. Texte source, preuve exclue :

```lean
/-- `ESoundAll` implies `ESoundPriorWrite`: the second ranges over fewer pre-executions. -/
theorem ESoundAll.priorWrite {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics}
    {V₀ : VStore} {p : Prog (evalInterface ks L K T D)} (h : ESoundAll P R pol statics V₀ p) :
    ESoundPriorWrite P R pol statics V₀ p :=
```

Sortie de `#check @Ern.ControlFlow.ESoundAll.priorWrite` :

```text
@ESoundAll.priorWrite : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {statics : Statics} {V₀ : VStore} {p : Prog (evalInterface ks L K T D)},
  ESoundAll P R pol statics V₀ p → ESoundPriorWrite P R pol statics V₀ p
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


`EExecution` est la définition de B1.1.8 sans filtre : ni `SafeConcurrentTrace`, ni `ValueCorr`,
ni `H-ord` n'y entrent.

### Prémisses nommées

Les sept prémisses de la demande :

| Nom de travail | Forme Lean | Témoin d'habitation | Témoin de nécessité |
|---|---|---|---|
| `H-init` | pas de structure unique : `KInvCA`, `VInv`, `StoredUnique` sur le premier état (`erun_vinv`) ; `VValid` sur le premier magasin (`chain_vvalid`) ; `hinit` et `InitWritesOK` (`propagation`) | `witness_store_init` (domaine, validité, unicité) ; `witness_domain_run` ; `witness_store_ordered` (`InitWritesOK`) | `witness_initial_write_justifies` pour la partie sur les écritures initiales (A67 b) |
| `H-wfw` | `EReq.ValidWrites` (validité) ; `EReq.WritesOK` (tout `Φ`) | `witness_valid_writes` | `witness_valid_writes`, seconde moitié, sur la trace de `witness_invalid_through_store` : un `store` de 2 dans une feuille de valeurs valides 0 et 1 est `ok`, les contrats de type ne lisant que O9 et O10 |
| `H-xfer` | `XferTyped` ; `XferPhi` pour un `Φ` quelconque (`xferPhi_of_typed`) | `witness_transfer_typed` | `witness_atomic_transfer` |
| `H-one` | `OneUnit` | tout témoin à graphe (`StepPremises.one`) | pas de témoin : c'est la forme de `StepEvents`, un événement au plus par pas |
| `H-cov` | `StepCovered` | tout témoin à graphe (`GWitness.covered`) | pas de témoin propre ; pour la composante d'écriture d'un RMW, voir `WriteCovered` ci-dessous |
| `H-ord` | `OrdAt`, `TraceOrdered` | `witness_store_ordered`, `witness_trace_order`, `witness_trace_order_twin` | `witness_cycle_through_store`, `witness_invalid_through_store` |
| `H-lwf` | `LocalWF` (trace), `LocallyWF` (programme) | programme : `witness_locally_wf`, écriture constante ; trace : `StepPremises.lwf` des témoins du cas 42 | `witness_locally_wf`, second programme (il écrit 2) |

**`EReq.ValidWrites`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 34 à 45. Déclaration entière :

```lean
/-- Named premise of formation (Spec 1 §16.4; B1.4.3): the contents that a request writes outside
an ordinary write are valid values of the declared type of their leaf, `Atomic` or not: the
operands of a `writeShared`, inherited or of kind `store`; the image of a valid value by the
function of an RMW; the replacement of a compare-and-exchange. It is a function of the request and
of the contract of values alone. An ordinary write is not listed: its contents are constrained by
its type contract (Spec 1 §67.3). -/
def EReq.ValidWrites (K : TyContract) : EReq → Prop
  | .kernel (.writeShared _ ls) w => ∀ l ∈ ls, K.Valid (K.tyOf l) (w l)
  | .store _ region _ w => ∀ l ∈ region, K.Valid (K.tyOf l) (w l)
  | .rmw _ l _ f => ∀ v, K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) (f v)
  | .cas _ l _ _ _ rep => K.Valid (K.tyOf l) rep
  | _ => True
```

Sortie de `#check @Ern.ControlFlow.EReq.ValidWrites` :

```text
EReq.ValidWrites : TyContract → EReq → Prop
```

**`XferTyped`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 85 à 96. Déclaration entière :

```lean
/-- Named premise of the transfers (Spec 1 §63; C5; B1.4.5): the leaves that a `transfer` or a
`spawn` by value puts in correspondence have the same class, `Atomic` or not, and the same
declared type. The request `transfer` has no observation and the reference machine does not
require it (`witness_atomic_transfer`). -/
def XferTyped (ks : KShared) (K : TyContract) : EReq → RefState → RefState → Prop
  | .kernel (.transfer src dst) _, s, _ =>
    ∀ l' ∈ footprint s.1.P src, ∀ l, corr s.1.P src dst l' = some l →
      (AtomicLeaf ks l' ↔ AtomicLeaf ks l) ∧ K.tyOf l' = K.tyOf l
  | .spawnVal _ _ vs, _, s' =>
    ∀ v ∈ vs, ∀ l' ∈ footprint s'.1.P v.1, ∀ l, corr s'.1.P v.1 v.2 l' = some l →
      (AtomicLeaf ks l' ↔ AtomicLeaf ks l) ∧ K.tyOf l' = K.tyOf l
  | _, _, _ => True
```

Sortie de `#check @Ern.ControlFlow.XferTyped` :

```text
XferTyped : KShared → TyContract → EReq → RefState → RefState → Prop
```


Les prémisses que les preuves ont demandées en plus. Aucune n'est un filtre caché dans une
définition : chacune est une hypothèse de l'énoncé qui l'emploie.

| Prémisse | Énoncés | Contenu | Habitation | Nécessité |
|---|---|---|---|---|
| `SharedWriteFree` | A36 | aucune feuille non `Atomic` qu'écrit la requête ne détient d'autorité stockée | `witness_domain_run` | `witness_shared_write_stored` |
| Familles traitées (`DomStep`, `domFam`) | A34, A35, A36 | le pas n'est ni une entrée de cadre, ni `alloc`, ni `spawn`, ni `spawn` par valeur, ni `transfer` | `witness_domain_run` | pas de témoin : aucune de ces cinq familles n'est montrée fautive sous `H-xfer` ; restriction de la preuve, non du modèle |
| `KInvCA` (C20), unicité globale des cadres (C3) | A34, A36 | invariant de noyau de la référence | `witness_domain_run` | pas de témoin |
| Contenu résiduel valide | A43 | tout contenu résiduel que le pas fait entrer est valide | `witness_residual_read`, jumeau | `witness_residual_read` |
| `NoCtl` | A63, A64, A67 b | la requête n'est pas une opération du mutex de référence | tout témoin à graphe (`StepPremises.noCtl`) | pas de témoin : l'instance ne donne à ces accès de contrôleur ni observation ni contenu écrit |
| `ObsCovered` | A63, A64, A67 b | l'observation d'une unité a un événement à composante de lecture | tout témoin à graphe (`GWitness.obs`) ; se déduit hors RMW et CAS (`covered_of_unitLeaf`) | pas de témoin pour un RMW ou un CAS |
| `WriteCovered` | A67 b | l'écriture d'une unité a un événement à composante d'écriture | tout témoin à graphe (`GWitness.writes`) ; se déduit hors RMW et CAS | `witness_write_cover_needed` |
| `NonUnitObsOK` | A63, A64 | les observations des feuilles sans unité satisfont `Φ` | `StepPremises.nonUnit` | `witness_zero_size` |
| `InitWritesOK` | A63, A64 | forme de la seconde moitié de `H-init` : la valeur d'une écriture initiale est rapportée à la feuille du pas qui la lit | `witness_store_ordered` | — (c'est `H-init`) |
| `XferPhi` | A63 | forme de `H-xfer` pour `Φ` : `Φ` passe de la feuille source à la feuille destination | `StepPremises.xfer` (sans transfert dans la trace) ; `witness_transfer_typed` avec `xferPhi_of_typed` | `witness_atomic_transfer` pour la validité |
| `ResidOK` | A63 | le contenu résiduel satisfait `Φ` | `StepPremises.resid` (le contenu résiduel des témoins est 0, qui satisfait `Φ`) | partielle : `witness_residual_read` montre un contenu résiduel non valide entrer dans `V` ; sous E12 sa lecture est `reject`. Pas de témoin d'une lecture `ok` d'un tel contenu |
| `StoreInDom` | A63 | avant chaque pas, `V` n'a pas de contenu hors de `VDom` : une moitié de `VInv` | `StepPremises.dom` | pas de témoin |
| `href`, `hcmp` | A54 | l'ordre `≺` raffine l'ordre de la trace entre les pas qui fixent la feuille ; ils sont deux à deux ordonnés | pas de théorème d'habitation ; `witness_trace_order_twin` est l'exécution où les deux ordres coïncident | `witness_trace_order` |
| `hpair`, `hev` | A69 | la paire (dernier pas qui fixe, lecteur) est d'un contexte, ou une paire en conflit de la référence, `Confined` ou exclusive ; les deux pas ont un événement | pas de témoin non vacu : `ordAt_of_safe` n'est appliqué à aucune exécution concrète ; `SafeConcurrentTrace` est habitée par `witness_store_safe`, où `H-ord` est vérifié directement | `witness_sync_unordered` |
| Pas d'écriture initiale de valeur `v` | A67 b | — | `witness_prior_write_trace` | `witness_initial_write_justifies` |

**`SharedWriteFree`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 881 à 885. Déclaration entière :

```lean
/-- **Named premise of the shared writes** (Spec 1 §68.3; B1.4.3): no leaf that the request
writes, other than an `Atomic` leaf, holds a stored authority. The contracts of
`TypeContracts` read O9 and O10 only and cannot carry it for O11 and the concurrent writes. -/
def SharedWriteFree (ks : KShared) (r : EReq) (o : EObs ks K r) (s : SC) : Prop :=
  ∀ l, r.written o l ≠ none → ¬ AtomicLeaf ks l → ¬ StoredAccess s l
```

Sortie de `#check @Ern.ControlFlow.SharedWriteFree` :

```text
@SharedWriteFree : {K : TyContract} → (ks : KShared) → (r : EReq) → EObs ks K r → SC → Prop
```

**`DomStep`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 1032 à 1038. Déclaration entière :

```lean
/-- The condition on a step of a run for the domain invariant: an operation step is of a treated
family and satisfies `SharedWriteFree` in the configuration it starts from. -/
def DomStep (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (cfg : Config (evalInterface ks L K T D)) :
    StepLabel (evalInterface ks L K T D) → Prop
  | .op c r o _ => domFam (eLabel r c o) ≠ .other ∧ SharedWriteFree ks r o cfg.st.1.1
  | _ => True
```

Sortie de `#check @Ern.ControlFlow.DomStep` :

```text
DomStep : (ks : KShared) →
  (L : MutexLayout) →
    (K : TyContract) →
      (T : TypeContracts) →
        (D : DeferredV) → Config (evalInterface ks L K T D) → StepLabel (evalInterface ks L K T D) → Prop
```

**`StepsAll`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 1014 à 1018. Déclaration entière :

```lean
/-- The steps of a run, each with the configuration it starts from. -/
def StepsAll {I : OpInterface} (G : Config I → StepLabel I → Prop) :
    Config I → List (StepLabel I × Config I) → Prop
  | _, [] => True
  | cfg, (l, cfg₁) :: tr => G cfg l ∧ StepsAll G cfg₁ tr
```

Sortie de `#check @Ern.ControlFlow.StepsAll` :

```text
@StepsAll : {I : OpInterface} → (Config I → StepLabel I → Prop) → Config I → List (StepLabel I × Config I) → Prop
```

**`NoCtl`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 198 à 206. Déclaration entière :

```lean
/-- Named premise of fragment (C13–C18, C48): the request is not an operation of the reference
mutex. The controller accesses of these operations have an event that designates a unit, and the
enriched instance gives them neither an observation nor a written content. -/
def NoCtl : EReq → Prop
  | .newMutex _ => False
  | .acquire _ => False
  | .unlock _ => False
  | .resetLock _ => False
  | _ => True
```

Sortie de `#check @Ern.ControlFlow.NoCtl` :

```text
NoCtl : EReq → Prop
```

**`ObsCovered`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 457 à 463. Déclaration entière :

```lean
/-- Named premise (C27, C31; B1.4.7): the observation of a unit by a step has an event with a
read component. The conditions of the reference go from the event to the step
(`StepOrders`), not from the observation of the step to the event. -/
def ObsCovered (ks : KShared) (steps : List (OpStep ks K)) (G : Events.Graph E Nat U Nat S)
    (ρ : StepEvents E) : Prop :=
  ∀ (i : Nat) (x : OpStep ks K) (l v : Nat), steps[i]? = some x → x.req.units ks = [l] →
    x.req.obsAt x.obs l = some v → ∃ e v', ρ.ev i = some e ∧ G.valR e = some v'
```

Sortie de `#check @Ern.ControlFlow.ObsCovered` :

```text
@ObsCovered : {K : TyContract} →
  {E U S : Type} → (ks : KShared) → List (OpStep ks K) → Graph E Nat U Nat S → StepEvents E → Prop
```

**`WriteCovered`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 87 à 93. Déclaration entière :

```lean
/-- Named premise (C27, C31; B1.4.7): the write of a unit by a step has an event with a write
component. The conditions of the reference go from the event to the step (`StepOrders`), not from
the content the step writes to the event. -/
def WriteCovered (ks : KShared) (steps : List (OpStep ks K)) (G : Events.Graph E Nat U Nat S)
    (ρ : StepEvents E) : Prop :=
  ∀ (i : Nat) (x : OpStep ks K) (l v : Nat), steps[i]? = some x → x.req.units ks = [l] →
    x.req.written x.obs l = some v → ∃ e v', ρ.ev i = some e ∧ G.valW e = some v'
```

Sortie de `#check @Ern.ControlFlow.WriteCovered` :

```text
@WriteCovered : {K : TyContract} →
  {E U S : Type} → (ks : KShared) → List (OpStep ks K) → Graph E Nat U Nat S → StepEvents E → Prop
```

**`NonUnitObsOK`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 465 à 468. Déclaration entière :

```lean
/-- Named premise (C38; B1.4.5, B1.4.7): the observations on the leaves that have no unit satisfy
`Φ`. An `Atomic` leaf of zero size has no unit, hence no source `rf`. -/
def NonUnitObsOK (ks : KShared) (Φ : Nat → Nat → Prop) (steps : List (OpStep ks K)) : Prop :=
  ∀ x ∈ steps, ∀ l v, l ∉ x.req.units ks → x.req.obsAt x.obs l = some v → Φ l v
```

Sortie de `#check @Ern.ControlFlow.NonUnitObsOK` :

```text
@NonUnitObsOK : {K : TyContract} → (ks : KShared) → (Nat → Nat → Prop) → List (OpStep ks K) → Prop
```

**`InitWritesOK`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 470 à 476. Déclaration entière :

```lean
/-- Named premise (C31, C34.1; B1.4.7): the initial writes satisfy `Φ`. The reference gives no
map from units to leaves: the value of an initial write is related to the leaf of the step whose
event reads it. -/
def InitWritesOK (ks : KShared) (Φ : Nat → Nat → Prop) (steps : List (OpStep ks K))
    (G : Events.Graph E Nat U Nat S) (ρ : StepEvents E) (init : E → Bool) : Prop :=
  ∀ (w d : E) (j : Nat) (x : OpStep ks K) (l v : Nat), init w = true → G.rf w d →
    ρ.ev j = some d → steps[j]? = some x → x.req.units ks = [l] → G.valW w = some v → Φ l v
```

Sortie de `#check @Ern.ControlFlow.InitWritesOK` :

```text
@InitWritesOK : {K : TyContract} →
  {E U S : Type} →
    (ks : KShared) → (Nat → Nat → Prop) → List (OpStep ks K) → Graph E Nat U Nat S → StepEvents E → (E → Bool) → Prop
```

**`XferPhi`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 478 à 481. Déclaration entière :

```lean
/-- Named premise of the transfers (Spec 1 §63; C5; B1.4.5): `Φ` passes from a leaf to the leaf
that a `transfer` or a `spawn` by value puts in correspondence with it. -/
def XferPhi (Φ : Nat → Nat → Prop) (steps : List (OpStep ks K)) : Prop :=
  ∀ x ∈ steps, ∀ l l', xferSource x.req x.pre.1 x.post.1 l' = some l → ∀ v, Φ l v → Φ l' v
```

Sortie de `#check @Ern.ControlFlow.XferPhi` :

```text
@XferPhi : {ks : KShared} → {K : TyContract} → (Nat → Nat → Prop) → List (OpStep ks K) → Prop
```

**`ResidOK`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 483 à 488. Déclaration entière :

```lean
/-- Named premise (Spec 1 §62, §65; B1.4.5): the residual content of a leaf that holds a stored
authority satisfies `Φ`. -/
def ResidOK (Φ : Nat → Nat → Prop) (resid : Nat → Nat → Nat) (steps : List (OpStep ks K)) :
    Prop :=
  ∀ x ∈ steps, ∀ l a, StoredAccess x.pre.1.1 l → storedName x.pre.1.1 l = some a →
    Φ l (resid a l)
```

Sortie de `#check @Ern.ControlFlow.ResidOK` :

```text
@ResidOK : {ks : KShared} → {K : TyContract} → (Nat → Nat → Prop) → (Nat → Nat → Nat) → List (OpStep ks K) → Prop
```

**`StoreInDom`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 490 à 493. Déclaration entière :

```lean
/-- Named premise (B1.4.1.4, B1.4.5): before each step, the logical store has no content outside
its domain. It is one half of the domain invariant. -/
def StoreInDom (ks : KShared) (steps : List (OpStep ks K)) : Prop :=
  ∀ x ∈ steps, ∀ l, (x.pre.2 l).isSome = true → VDom ks x.pre.1.1 l
```

Sortie de `#check @Ern.ControlFlow.StoreInDom` :

```text
@StoreInDom : {K : TyContract} → (ks : KShared) → List (OpStep ks K) → Prop
```


Les structures d'hypothèses des témoins :

**`StepPremises`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 727 à 737. Déclaration entière :

```lean
/-- The premises of `propagation` that bear on the steps alone, gathered for the check of a
concrete trace (B1.4.7). -/
structure StepPremises (ks : KShared) (Φ : Nat → Nat → Prop) (resid : Nat → Nat → Nat)
    (steps : List (OpStep ks K)) : Prop where
  one : ∀ x ∈ steps, OneUnit ks x.req
  noCtl : ∀ x ∈ steps, NoCtl x.req
  nonUnit : NonUnitObsOK ks Φ steps
  xfer : XferPhi Φ steps
  resid : ResidOK Φ resid steps
  dom : StoreInDom ks steps
  lwf : LocalWF ks Φ steps
```

Sortie de `#check @Ern.ControlFlow.StepPremises` :

```text
@StepPremises : {K : TyContract} → (ks : KShared) → (Nat → Nat → Prop) → (Nat → Nat → Nat) → List (OpStep ks K) → Prop
```

**`GWitness`** — `formal/Ern/ControlFlow/GraphWitnessesOrder.lean`, lignes 185 à 201. Déclaration entière :

```lean
/-- The conditions that the witnesses check together on a run of the executor with a list graph
(B1.1.8, B1.4.7; C26–C34): the execution, the conditions `StepOrders` and `UnitLeaf` of the
reference, the correspondence of values and the premises of coverage. -/
structure GWitness {n : Nat} (ty : Nat → Nat) (T : TypeContracts) (D : DeferredV) (V₀ : VStore)
    (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D))) (G : ListGraph n Nat Nat Nat Nat)
    (ρ : StepEvents (Fin n)) (init : Fin n → Bool) : Prop where
  exec : EExecution (noRealFail (gI ty T D)) (evalResultB kAtomic mutexLayout (gK ty) T D)
    .localStop atomicStatics V₀ p (gTrace ty T D V₀ p ms .localStop)
    (gFinal ty T D V₀ p ms .localStop) G.toGraph ρ
  orders : StepOrders kAtomic mutexLayout refOrders (gNamed ty T D V₀ p ms .localStop)
    (eprojLabels (gTrace ty T D V₀ p ms .localStop)) G.toGraph ρ
  unitLeaf : UnitLeaf kAtomic mutexLayout refOrders (gNamed ty T D V₀ p ms .localStop)
    (eprojLabels (gTrace ty T D V₀ p ms .localStop)) G.toGraph ρ
  values : ValueCorr kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ
  covered : StepCovered kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ init
  obs : ObsCovered kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ
  writes : WriteCovered kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ
```

Sortie de `#check @Ern.ControlFlow.GWitness` :

```text
@GWitness : {n : Nat} →
  (ty : Nat → Nat) →
    (T : TypeContracts) →
      (D : DeferredV) →
        VStore →
          Prog (gI ty T D) →
            List (Move (gI ty T D)) → ListGraph n Nat Nat Nat Nat → StepEvents (Fin n) → (Fin n → Bool) → Prop
```


Elles sont habitées par `witness_store_ordered`, `witness_cycle_through_store`,
`witness_invalid_through_store`, `witness_reads_initial_write` et `witness_zero_size`.


## 5. Énoncés A33 à A74

Pour chaque énoncé : source, verdict attendu, verdict obtenu, nature, puis les théorèmes. Chaque
théorème est donné par son texte source, de la docstring au `:=`, au `where` ou à la première
alternative qui ouvre la preuve, et par la sortie de `#check @Ern.ControlFlow.<nom>`. Les
théorèmes de témoins sont donnés par leur `#check` ; leur source complet est en section 8.

Vocabulaire de la ligne « nature » :

- **générique** : pour toute interface `I : OpInterface`, ou pour tout système de transitions ;
- **instance** : pour l'instance enrichie `evalInterface ks L K T D`, tous `ks`, `L`, `K`, `T`,
  `D` sauf mention ;
- **exécution concrète** : un programme, un ordonnancement, un état et, le cas échéant, un graphe
  fini donnés, vérifiés par calcul (`decide +kernel`).

Un témoin établit la non-vacuité d'une conjonction ; il ne remplace aucune preuve générale.

### J2-T04 — domaine et invariant de `V`

#### A33 — trois classes

- Source : B1.4.1.4 ; S1 §65.2 ; C35.
- Attendu : à éprouver.
- Obtenu : **réfuté** pour la première phrase, par un état atteint ; la seconde phrase est
  **prouvée** sous l'hypothèse que la première énonce.
- Nature : exécution concrète pour le contre-exemple ; instance, tout état, pour les deux lemmes.

La machine de référence accepte le `store` (O8) d'une autorité dérivée dans la feuille `Atomic` 1
de `kAtomic`. Dans l'état atteint, la feuille est utilisable, `Init`, `Atomic`, et détient une
autorité active et dérivée. Les préconditions représentées de O8 n'excluent donc pas une cible
`Atomic`.

**`witness_atomic_stored`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 93 à 104 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_atomic_stored` :

```text
witness_atomic_stored : ∀ (pol : TrapPolicy),
  bRuns bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol ∧
    AtomicLeaf kAtomic 1 ∧
      StoredAccess (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.fst.fst 1 ∧
        isLeaf (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.fst.fst.P 1 ∧
          (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.fst.fst.flat.Usable 1 ∧
            (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.fst.fst.I 1 = InitSt.init
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Une feuille utilisable et `Init` est dans `VDom` exactement quand elle n'est dans aucune des deux
autres classes (`vdom_iff_neither`, sans hypothèse) ; elle est dans exactement une des trois
quand aucune feuille n'est des deux (`three_classes`).

**`vdom_iff_neither`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 85 à 89. Texte source, preuve exclue :

```lean
/-- The three classes on the state (B1.4.1.4): a leaf that is usable and `Init` is `Atomic`,
`StoredAccess` or in `VDom`; it is in `VDom` exactly when it is in neither of the two others. -/
theorem vdom_iff_neither {s : SC} {l : Nat} (hl : isLeaf s.P l) (hu : s.flat.Usable l)
    (hi : s.I l = .init) : VDom ks s l ↔ ¬ AtomicLeaf ks l ∧ ¬ StoredAccess s l :=
```

Sortie de `#check @Ern.ControlFlow.vdom_iff_neither` :

```text
@vdom_iff_neither : ∀ {ks : KShared} {s : SC} {l : Nat},
  isLeaf s.P l → s.flat.Usable l → s.I l = InitSt.init → (VDom ks s l ↔ ¬AtomicLeaf ks l ∧ ¬StoredAccess s l)
```

Axiomes : `propext`.

**`three_classes`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 91 à 103. Texte source, preuve exclue :

```lean
/-- B1.4.1.4: a leaf that is usable and `Init` is in exactly one of the three classes `Atomic`,
`StoredAccess`, `VDom`, when no leaf is both `Atomic` and `StoredAccess`. The hypothesis is not an
invariant of the reference machine (`witness_atomic_stored`). -/
theorem three_classes {s : SC} {l : Nat} (hl : isLeaf s.P l) (hu : s.flat.Usable l)
    (hi : s.I l = .init) (hx : ¬ (AtomicLeaf ks l ∧ StoredAccess s l)) :
    (AtomicLeaf ks l ∧ ¬ StoredAccess s l ∧ ¬ VDom ks s l) ∨
    (¬ AtomicLeaf ks l ∧ StoredAccess s l ∧ ¬ VDom ks s l) ∨
    (¬ AtomicLeaf ks l ∧ ¬ StoredAccess s l ∧ VDom ks s l) :=
```

Sortie de `#check @Ern.ControlFlow.three_classes` :

```text
@three_classes : ∀ {ks : KShared} {s : SC} {l : Nat},
  isLeaf s.P l →
    s.flat.Usable l →
      s.I l = InitSt.init →
        ¬(AtomicLeaf ks l ∧ StoredAccess s l) →
          AtomicLeaf ks l ∧ ¬StoredAccess s l ∧ ¬VDom ks s l ∨
            ¬AtomicLeaf ks l ∧ StoredAccess s l ∧ ¬VDom ks s l ∨ ¬AtomicLeaf ks l ∧ ¬StoredAccess s l ∧ VDom ks s l
```

Axiomes : `propext`.


#### A34 — unicité de l'autorité stockée

- Source : S1 §65.2 ; B1.4.1.4.
- Attendu : prouvé ; sinon l'opération qui le brise et son témoin.
- Obtenu : **précisé**. Prouvé pour tout pas de la référence dont l'étiquette est d'une famille
  traitée ; **non prouvé** pour cinq familles, sans contre-exemple.
- Nature : instance de référence, tout état dont les cadres sont globalement uniques (C3).

Les cinq familles hors du théorème sont l'entrée de cadre, `alloc`, `spawn`, `spawn` par valeur
et `transfer` (`domFam … = .other`). Obstacle : ces pas changent les places ou les cadres, que
les relations `Ground`, `Keeps` et `Loses` de la preuve supposent conservés. Aucune de ces cinq
opérations n'a été trouvée qui brise l'unicité.

**`StoredUnique`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 45 à 47. Déclaration entière :

```lean
/-- Uniqueness of the stored authority of a leaf (Spec 1 §65.2; B1.4.1.4): at most one active
derived authority has a given leaf for holder. -/
def StoredUnique (s : SC) : Prop := ∀ l a b, StoredBy s l a → StoredBy s l b → a = b
```

Sortie de `#check @Ern.ControlFlow.StoredUnique` :

```text
StoredUnique : SC → Prop
```

**`lstep_unique`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 857 à 870. Texte source, preuve exclue :

```lean
/-- **Spec 1 §65.2; B1.4.1.4**: every step of the reference machine of a treated family keeps the
uniqueness of the stored authority of a leaf. Fragment: every label but those of the frame entry,
the allocation, the context creations and the transfers; states whose frames are globally
unique (C3). -/
theorem lstep_unique {lbl : Label} (hnd : st.1.frames.Nodup) (h : LStep ks L lbl st st')
    (hf : domFam lbl ≠ .other) (hu : StoredUnique st.1) : StoredUnique st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.lstep_unique` :

```text
@lstep_unique : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {lbl : Label},
  st.fst.frames.Nodup → LStep ks L lbl st st' → domFam lbl ≠ DomFam.other → StoredUnique st.fst → StoredUnique st'.fst
```

Axiomes : `propext`, `Quot.sound`.


L'opération qui crée une autorité stockée, O8, la crée seule sur sa cible (`store_loses`, §65.2) :

**`store_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 396 à 454. Texte source, preuve exclue :

```lean
/-- `store` (Spec 1 §65): the target becomes `Init` and holds the stored authority, the only
stored authority of the target (§65.2); no other leaf becomes `Init`. -/
theorem store_loses {a p : Nat} (h : opStepC ks.toK (.store a p) c s (.ok s')) :
    Loses s s' ∧ StoredBy s' p a :=
```

Sortie de `#check @Ern.ControlFlow.store_loses` :

```text
@store_loses : ∀ {ks : KShared} {c : Nat} {s s' : SC} {a p : Nat},
  opStepC ks.toK (KernelOp.store a p) c s (Outcome3.ok s') → Loses s s' ∧ StoredBy s' p a
```

Axiomes : `propext`, `Quot.sound`.


#### A35 — entrées et sorties de `VDom`

- Source : S1 §59 ; B1.4.5.
- Attendu : à éprouver, opération par opération.
- Obtenu : **précisé**. Sur les familles traitées, l'inventaire est conforme à la liste attendue
  et aucune entrée ni sortie hors liste n'existe ; sur les cinq autres familles, il est observé
  sur des exécutions concrètes, non prouvé.
- Nature : instance de référence.

L'inventaire opération par opération est en section 7. Trois théorèmes le portent : un pas d'une
famille `keeps` conserve les ingrédients du domaine ; un pas d'une famille `loses` ne rend `Init`
aucune feuille autre qu'une feuille qui détient une autorité stockée, donc n'y fait entrer une
feuille que par la fin de `StoredAccess` ; un pas de la famille `writes` conserve l'état ou est
l'effet de O11 sur une région de feuilles de places utilisables.

**`DomFam`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 746 à 754. Déclaration entière :

```lean
/-- The treatment of a label by this module: its step keeps the ingredients of the domain; it
loses at most; it is a write; it is not treated here (frame entry, allocation, context creations,
transfers). -/
inductive DomFam where
  | keeps
  | loses
  | writes
  | other
  deriving DecidableEq
```

Sortie de `#check @Ern.ControlFlow.DomFam` :

```text
DomFam : Type
```

**`domFam`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 756 à 786. Déclaration entière :

```lean
/-- The family of a label. The families `loses` are those of the deferred requests
(`EReq.Deferred`) treated here; the families `keeps` those of the requests that are neither
deferred nor writes. -/
def domFam : Label → DomFam
  | .kernel _ (.derive ..) => .keeps
  | .kernel _ (.split ..) => .keeps
  | .kernel _ (.read ..) => .keeps
  | .kernel _ (.pin _) => .keeps
  | .kernel _ (.unpin _) => .keeps
  | .kernel _ (.depend ..) => .keeps
  | .join .. => .keeps
  | .readShared .. => .keeps
  | .kernel _ (.release _) => .loses
  | .kernel _ (.store ..) => .loses
  | .kernel _ .exit => .loses
  | .kernel _ (.endUse _) => .loses
  | .kernel _ (.free ..) => .loses
  | .terminate _ => .loses
  | .issue .. => .loses
  | .reset .. => .loses
  | .deriveSync .. => .loses
  | .newMutex .. => .loses
  | .acquire .. => .loses
  | .unlock .. => .loses
  | .resetLock .. => .loses
  | .newArena .. => .loses
  | .kernel _ (.write ..) => .writes
  | .kernel _ (.writeShared ..) => .writes
  | .writeShared .. => .writes
  | .cas .. => .writes
  | _ => .other
```

Sortie de `#check @Ern.ControlFlow.domFam` :

```text
domFam : Label → DomFam
```

**`Keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 257 à 264. Déclaration entière :

```lean
/-- `Keeps s s'`: the step keeps the ground both ways, the initialization states, the stored
authorities of every leaf and the uniqueness. -/
structure Keeps (s s' : SC) : Prop where
  fwd : Ground s s'
  bwd : Ground s' s
  init : s'.I = s.I
  stored : ∀ l, StoredAccess s' l ↔ StoredAccess s l
  unique : StoredUnique s → StoredUnique s'
```

Sortie de `#check @Ern.ControlFlow.Keeps` :

```text
Keeps : SC → SC → Prop
```

**`Loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 266 à 271. Déclaration entière :

```lean
/-- `Loses s s'`: the step keeps the ground, makes `Init` no leaf other than leaves holding a
stored authority, and keeps the uniqueness. -/
structure Loses (s s' : SC) : Prop where
  ground : Ground s s'
  init : ∀ l, s'.I l = .init → ¬ StoredAccess s' l → s.I l = .init
  unique : StoredUnique s → StoredUnique s'
```

Sortie de `#check @Ern.ControlFlow.Loses` :

```text
Loses : SC → SC → Prop
```

**`lstep_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 792 à 808. Texte source, preuve exclue :

```lean
/-- A step of a family `keeps` keeps the ingredients of the domain. -/
theorem lstep_keeps {lbl : Label} (h : LStep ks L lbl st st') (hf : domFam lbl = .keeps) :
    Keeps st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.lstep_keeps` :

```text
@lstep_keeps : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {lbl : Label},
  LStep ks L lbl st st' → domFam lbl = DomFam.keeps → Keeps st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 810 à 832. Texte source, preuve exclue :

```lean
/-- A step of a family `loses` loses at most, on states whose frames are globally unique (C3). -/
theorem lstep_loses {lbl : Label} (hnd : st.1.frames.Nodup) (h : LStep ks L lbl st st')
    (hf : domFam lbl = .loses) : Loses st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.lstep_loses` :

```text
@lstep_loses : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {lbl : Label},
  st.fst.frames.Nodup → LStep ks L lbl st st' → domFam lbl = DomFam.loses → Loses st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_writes`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 834 à 855. Texte source, preuve exclue :

```lean
/-- A step of the family `writes` keeps the state or is the O11 effect on a region of leaves of
usable places, written back (Spec 1 §67, §68; C39). -/
theorem lstep_writes {lbl : Label} (h : LStep ks L lbl st st') (hf : domFam lbl = .writes) :
    st'.1 = st.1 ∨ ∃ c ls, st.1.Live c ∧ st'.1 = st.1.set (write3Eff (st.1.view c) ls) ∧
      ∀ l ∈ ls, LeafOfUsable (st.1.view c) l :=
```

Sortie de `#check @Ern.ControlFlow.lstep_writes` :

```text
@lstep_writes : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {lbl : Label},
  LStep ks L lbl st st' →
    domFam lbl = DomFam.writes →
      st'.fst = st.fst ∨
        ∃ c ls,
          st.fst.Live c ∧
            st'.fst = st.fst.set (write3Eff (st.fst.view c) ls) ∧ ∀ (l : Nat), l ∈ ls → LeafOfUsable (st.fst.view c) l
```

Axiomes : `propext`, `Quot.sound`.


Ce qui met fin à une autorité stockée autrement que par O3, sur les familles traitées : la sortie
de cadre et la fin de contexte (`exit_loses`, `terminate_loses`), la fin d'usage et la libération
de stockage (`endUse_loses`, `free_loses`), `unlock` (`unlock_loses`). Toutes passent par la même
relation `Deact` : une autorité garde son détenteur et ne devient ni active ni dérivée. `newMutex`,
`resetLock`, `newArena`, `acquire` et `deriveSync` conservent les ingrédients du domaine ; `issue`
est un `split` suivi d'un `store` dans la destination ; `reset` est un `derive` suivi du `release`
de l'autorité dérivée. Le réancrage (S1 §73) ne change pas le détenteur.

**Métadonnées de fournisseur.** Une feuille de fournisseur peut être dans `VDom` :
`witness_place_root` montre la feuille 4, fournisseur d'un `alloc`, dans `VDom` après ce pas, avec
le contenu qu'elle avait avant, qu'une lecture ordinaire rend. Ce que `V` lui donne après `alloc`
n'est justifié par rien : `updateV` conserve son contenu. Le témoin est un pas de la machine de
référence ; que ce pas soit un pas de l'interface sûre dépend du paramètre `ProviderMeta`, et
n'est pas établi ici.

#### A36 — préservation de `VInv`

- Source : B1.4.1.4 ; B1.4.5.
- Attendu : à éprouver famille par famille.
- Obtenu : **précisé**. Prouvé pour les familles traitées sous E11, E12, `SharedWriteFree` et
  l'invariant de noyau C20 ; réduction exacte pour toute requête ; une famille échoue sans
  `H-xfer`, avec son état et sa feuille ; cinq familles **non prouvées** sous `H-xfer`.
- Nature : instance, contrats `domContracts` et effet `storeD`.

Les deux réductions exactes. Une requête non différée préserve `VInv` exactement quand ses
écritures rendent compte du changement de domaine (`WriteAcc`). Une requête différée le préserve,
sous `storeD`, exactement quand toute feuille entrante est couverte (`EntryCovered`). Elles
valent pour toute requête, les cinq familles non traitées comprises.

**`WriteAcc`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 169 à 175. Déclaration entière :

```lean
/-- The account of the domain by the writes of a request whose effect on the store is stated by
`updateV` (B1.4.5), between the inherited state `s` and its successor `s'`: a leaf that the step
writes and that is not `Atomic` is in `VDom` of the successor; every other leaf is in `VDom` of
the successor exactly when it was in `VDom`. -/
def WriteAcc (ks : KShared) (r : EReq) (o : EObs ks K r) (s s' : SC) : Prop :=
  (∀ l w, r.written o l = some w → ¬ AtomicLeaf ks l → VDom ks s' l) ∧
  ∀ l, (r.written o l = none ∨ AtomicLeaf ks l) → (VDom ks s' l ↔ VDom ks s l)
```

Sortie de `#check @Ern.ControlFlow.WriteAcc` :

```text
@WriteAcc : {K : TyContract} → (ks : KShared) → (r : EReq) → EObs ks K r → SC → SC → Prop
```

**`vinv_of_writeAcc`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 177 à 195. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4, B1.4.5**: a successful step of a request that is not deferred preserves `VInv`
when the writes of the request account for the change of the domain (`WriteAcc`). Fragment: every
type contracts, every deferred effect. -/
theorem vinv_of_writeAcc {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hacc : WriteAcc ks r o st.1.1 st'.1.1) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 :=
```

Sortie de `#check @Ern.ControlFlow.vinv_of_writeAcc` :

```text
@vinv_of_writeAcc : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K T D r c o st st' →
    r.Deferred = false →
      WriteAcc ks r o st.fst.fst st'.fst.fst → VInv ks st.fst.fst st.snd → VInv ks st'.fst.fst st'.snd
```

Axiomes : `propext`, `Quot.sound`.

**`writeAcc_of_vinv`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 197 à 218. Texte source, preuve exclue :

```lean
/-- Conversely, when a successful step of a request that is not deferred preserves `VInv`, its
writes account for the change of the domain: `WriteAcc` is the exact condition. -/
theorem writeAcc_of_vinv {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hv : VInv ks st.1.1 st.2) (hv' : VInv ks st'.1.1 st'.2) :
    WriteAcc ks r o st.1.1 st'.1.1 :=
```

Sortie de `#check @Ern.ControlFlow.writeAcc_of_vinv` :

```text
@writeAcc_of_vinv : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K T D r c o st st' →
    r.Deferred = false →
      VInv ks st.fst.fst st.snd → VInv ks st'.fst.fst st'.snd → WriteAcc ks r o st.fst.fst st'.fst.fst
```

Axiomes : `propext`, `Quot.sound`.

**`EntryCovered`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 220 à 226. Déclaration entière :

```lean
/-- Every leaf that enters `VDom` between the inherited state `s` and its successor `s'` receives
a content from the deferred effect `storeD` (B1.4.5): it held a stored authority, being already a
usable `Init` leaf, or it has a source leaf with a content. -/
def EntryCovered (ks : KShared) (r : EReq) (s s' : RefState) (V : VStore) : Prop :=
  ∀ l, VDom ks s'.1 l → ¬ VDom ks s.1 l →
    (StoredAccess s.1 l ∧ isLeaf s.1.P l ∧ s.1.flat.Usable l ∧ s.1.I l = .init) ∨
    ∃ l', xferSource r s s' l = some l' ∧ (V l').isSome = true
```

Sortie de `#check @Ern.ControlFlow.EntryCovered` :

```text
EntryCovered : KShared → EReq → RefState → RefState → VStore → Prop
```

**`vinv_iff_entryCovered`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 228 à 270. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4, B1.4.5**: a successful step of a deferred request preserves `VInv` under the
deferred effect `storeD` exactly when every leaf that enters the domain is covered
(`EntryCovered`). Fragment: every type contracts, every residual content. -/
theorem vinv_iff_entryCovered {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState} (h : EvalStep ks L K T (storeD ks resid) r c o st st')
    (hr : r.Deferred = true) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 ↔ EntryCovered ks r st.1 st'.1 st.2 :=
```

Sortie de `#check @Ern.ControlFlow.vinv_iff_entryCovered` :

```text
@vinv_iff_entryCovered : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}
  {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K T (storeD ks resid) r c o st st' →
    r.Deferred = true →
      VInv ks st.fst.fst st.snd → (VInv ks st'.fst.fst st'.snd ↔ EntryCovered ks r st.fst st'.fst st.snd)
```

Axiomes : `propext`, `Quot.sound`.

**`NoGain`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 272 à 276. Déclaration entière :

```lean
/-- No leaf gains, between the state `s` and its successor `s'`, one of the conditions of `VDom`
that a state gives (B1.4.5): a leaf in `VDom` of the successor was already a usable `Init`
leaf. -/
def NoGain (ks : KShared) (s s' : SC) : Prop :=
  ∀ l, VDom ks s' l → isLeaf s.P l ∧ s.flat.Usable l ∧ s.I l = .init
```

Sortie de `#check @Ern.ControlFlow.NoGain` :

```text
NoGain : KShared → SC → SC → Prop
```

**`entryCovered_of_noGain`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 278 à 286. Texte source, preuve exclue :

```lean
/-- B1.4.5: when no leaf gains a condition of `VDom` that the state gives, every leaf that enters
`VDom` held a stored authority: the entries are covered, whatever the request. -/
theorem entryCovered_of_noGain {r : EReq} {s s' : RefState} {V : VStore}
    (h : NoGain ks s.1 s'.1) : EntryCovered ks r s s' V :=
```

Sortie de `#check @Ern.ControlFlow.entryCovered_of_noGain` :

```text
@entryCovered_of_noGain : ∀ {ks : KShared} {r : EReq} {s s' : RefState} {V : VStore},
  NoGain ks s.fst s'.fst → EntryCovered ks r s s' V
```

Axiomes : `propext`, `Quot.sound`.


Le pas, puis la récurrence sur une exécution :

**`step_vinv`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 921 à 1010. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4, B1.4.5**: a step of the enriched instance of a treated family preserves the
domain invariant, under the type contracts and the deferred effect of the fragment. The ordinary
write is guarded by its contract; the other writes need the premise `SharedWriteFree`. Fragment:
every request but the frame entry, the allocation, the context creations and the transfers;
well-formed states (C20). -/
theorem step_vinv {K' : TyContract} {resid : Nat → Nat → Nat} {r : EReq} {c : Nat}
    {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K (domContracts ks K') (storeD ks resid) r c o st st')
    (hfam : domFam (eLabel r c o) ≠ .other) (hwf : ConcurrentWF st.1.1)
    (hfree : SharedWriteFree ks r o st.1.1) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 :=
```

Sortie de `#check @Ern.ControlFlow.step_vinv` :

```text
@step_vinv : ∀ {ks : KShared} {L : MutexLayout} {K K' : TyContract} {resid : Nat → Nat → Nat} {r : EReq} {c : Nat}
  {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K (domContracts ks K') (storeD ks resid) r c o st st' →
    domFam (eLabel r c o) ≠ DomFam.other →
      ConcurrentWF st.fst.fst →
        SharedWriteFree ks r o st.fst.fst → VInv ks st.fst.fst st.snd → VInv ks st'.fst.fst st'.snd
```

Axiomes : `propext`, `Quot.sound`.

**`erun_vinv`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 1040 à 1069. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4**: along a run of the enriched instance whose operation steps are of the treated
families and satisfy `SharedWriteFree`, from a state that satisfies the kernel invariant of the
reference (C20), the domain invariant and the uniqueness, the three hold at the last
configuration. The kernel invariant is that of `lstep_kInvCA`, under its hypothesis on
`DeclaredDisjoint`. Fragment: the type contracts and the deferred effect of the fragment, every
result function, both readings of the scope of a trap; no frame entry, allocation, context
creation or transfer. -/
theorem erun_vinv {K' : TyContract} {resid : Nat → Nat → Nat}
    {P : RealParams (evalInterface ks L K (domContracts ks K') (storeD ks resid))}
    {R : ResultFn (evalInterface ks L K (domContracts ks K') (storeD ks resid))}
    {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K (domContracts ks K') (storeD ks resid))}
    {tr : List (StepLabel (evalInterface ks L K (domContracts ks K') (storeD ks resid)) ×
      Config (evalInterface ks L K (domContracts ks K') (storeD ks resid)))}
    (hdd : DDSound ks.toK) (h : ERun P R pol cfg tr cfg')
    (hg : StepsAll (DomStep ks L K (domContracts ks K') (storeD ks resid)) cfg tr)
    (hk : KInvCA cfg.st.1.1) (hv : VInv ks cfg.st.1.1 cfg.st.2)
    (hu : StoredUnique cfg.st.1.1) :
    KInvCA cfg'.st.1.1 ∧ VInv ks cfg'.st.1.1 cfg'.st.2 ∧ StoredUnique cfg'.st.1.1 :=
```

Sortie de `#check @Ern.ControlFlow.erun_vinv` :

```text
@erun_vinv : ∀ {ks : KShared} {L : MutexLayout} {K K' : TyContract} {resid : Nat → Nat → Nat}
  {P : RealParams (evalInterface ks L K (domContracts ks K') (storeD ks resid))}
  {R : ResultFn (evalInterface ks L K (domContracts ks K') (storeD ks resid))} {pol : TrapPolicy}
  {cfg cfg' : Config (evalInterface ks L K (domContracts ks K') (storeD ks resid))}
  {tr :
    List
      (StepLabel (evalInterface ks L K (domContracts ks K') (storeD ks resid)) ×
        Config (evalInterface ks L K (domContracts ks K') (storeD ks resid)))},
  DDSound ks.toK →
    ERun P R pol cfg tr cfg' →
      StepsAll (DomStep ks L K (domContracts ks K') (storeD ks resid)) cfg tr →
        KInvCA cfg.st.fst.fst →
          VInv ks cfg.st.fst.fst cfg.st.snd →
            StoredUnique cfg.st.fst.fst →
              KInvCA cfg'.st.fst.fst ∧ VInv ks cfg'.st.fst.fst cfg'.st.snd ∧ StoredUnique cfg'.st.fst.fst
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Ruptures, chacune avec son état et sa feuille :

| Rupture | Témoin | Ce qui l'exclut |
|---|---|---|
| écriture ordinaire d'une feuille `StoredAccess` | `witness_stored_write` (feuille 5) | le contrat d'écriture de E12 |
| `store` concurrent d'une feuille `StoredAccess` | `witness_shared_write_stored` (feuille 3) | la prémisse `SharedWriteFree`, que `TypeContracts` ne porte pas |
| transfert d'une feuille `Atomic` vers une feuille non `Atomic` | `witness_atomic_transfer` (feuille 7, dans `VDom` sans contenu) | `H-xfer` |

Non prouvé : sous `H-xfer`, `transfer` et `spawn` par valeur satisfont-ils `EntryCovered` ;
l'entrée de cadre, `alloc` et `spawn` satisfont-ils `WriteAcc`. Obstacle : le même que pour A34.
Des exécutions concrètes traversent ces pas (`witness_dead_place`, `witness_place_root`,
`witness_transfer_typed`) ; elles montrent le domaine et le contenu des feuilles en jeu après le
pas, non `VInv` à chaque configuration.

#### A37 — conservation du contenu

- Source : B1.4.5 ; S1 §78, §86.
- Attendu : prouvé.
- Obtenu : **prouvé**.
- Nature : instance, effet `storeD`, tout `T`, tout contenu résiduel ; toute fonction de résultat
  et toute politique pour l'exécution.

Le cas de la feuille administrée qui survit à un `reset` puis à une réémission est celui de
`erun_store_kept` : les pas de l'exécution sont quelconques, pourvu que la feuille reste dans
`VDom` et qu'aucun ne l'écrive.

**`store_kept`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 113 à 124. Texte source, preuve exclue :

```lean
/-- **B1.4.5**: on the enriched instance with the deferred effect `storeD`, a leaf that is in
`VDom` before and after a successful step that does not write it keeps its content in the logical
store. Fragment: every request, every type contracts, every residual content. -/
theorem store_kept {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState} (h : EvalStep ks L K T (storeD ks resid) r c o st st') {l : Nat}
    (hd : VDom ks st.1.1 l) (hd' : VDom ks st'.1.1 l) (hw : r.written o l = none) :
    st'.2 l = st.2 l :=
```

Sortie de `#check @Ern.ControlFlow.store_kept` :

```text
@store_kept : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {resid : Nat → Nat → Nat}
  {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K T (storeD ks resid) r c o st st' →
    ∀ {l : Nat}, VDom ks st.fst.fst l → VDom ks st'.fst.fst l → r.written o l = none → st'.snd l = st.snd l
```

Axiomes : `propext`, `Quot.sound`.

**`NotWritten`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 126 à 129. Déclaration entière :

```lean
/-- The step with the label `lbl` writes no content in leaf `l` (B1.4.5). -/
def NotWritten (D : DeferredV) (l : Nat) : StepLabel (evalInterface ks L K T D) → Prop
  | .op _ r o _ => r.written o l = none
  | _ => True
```

Sortie de `#check @Ern.ControlFlow.NotWritten` :

```text
@NotWritten : {ks : KShared} →
  {L : MutexLayout} →
    {K : TyContract} → {T : TypeContracts} → (D : DeferredV) → Nat → StepLabel (evalInterface ks L K T D) → Prop
```

**`estep_store_kept`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 131 à 143. Texte source, preuve exclue :

```lean
/-- B1.4.5: a step with results that does not write leaf `l`, in `VDom` before and after it,
keeps the content of `l`. -/
theorem estep_store_kept {resid : Nat → Nat → Nat}
    {P : RealParams (evalInterface ks L K T (storeD ks resid))}
    {R : ResultFn (evalInterface ks L K T (storeD ks resid))}
    {cfg cfg' : Config (evalInterface ks L K T (storeD ks resid))}
    {lbl : StepLabel (evalInterface ks L K T (storeD ks resid))} (h : EStep P R cfg lbl cfg')
    {l : Nat} (hd : VDom ks cfg.st.1.1 l) (hd' : VDom ks cfg'.st.1.1 l)
    (hw : NotWritten (storeD ks resid) l lbl) : cfg'.st.2 l = cfg.st.2 l :=
```

Sortie de `#check @Ern.ControlFlow.estep_store_kept` :

```text
@estep_store_kept : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {resid : Nat → Nat → Nat}
  {P : RealParams (evalInterface ks L K T (storeD ks resid))} {R : ResultFn (evalInterface ks L K T (storeD ks resid))}
  {cfg cfg' : Config (evalInterface ks L K T (storeD ks resid))}
  {lbl : StepLabel (evalInterface ks L K T (storeD ks resid))},
  EStep P R cfg lbl cfg' →
    ∀ {l : Nat},
      VDom ks cfg.st.fst.fst l →
        VDom ks cfg'.st.fst.fst l → NotWritten (storeD ks resid) l lbl → cfg'.st.snd l = cfg.st.snd l
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`erun_store_kept`** — `formal/Ern/ControlFlow/StoreEffect.lean`, lignes 145 à 165. Texte source, preuve exclue :

```lean
/-- **B1.4.5; Spec 1 §78, §86**: along a run with results at every configuration of which leaf `l`
is in `VDom`, and no step of which writes `l`, the content of `l` in the logical store is
unchanged. The steps of the run are arbitrary otherwise: in particular the release of a view, a
`reset` and a new `issue` on an administered leaf that stays in `VDom`. Fragment: the enriched
instance with `storeD`, every result function, both readings of the scope of a trap. -/
theorem erun_store_kept {resid : Nat → Nat → Nat}
    {P : RealParams (evalInterface ks L K T (storeD ks resid))}
    {R : ResultFn (evalInterface ks L K T (storeD ks resid))} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T (storeD ks resid))}
    {tr : List (StepLabel (evalInterface ks L K T (storeD ks resid)) ×
      Config (evalInterface ks L K T (storeD ks resid)))}
    (h : ERun P R pol cfg tr cfg') {l : Nat} (hd : VDom ks cfg.st.1.1 l)
    (hds : ∀ x ∈ tr, VDom ks x.2.st.1.1 l)
    (hw : ∀ x ∈ tr, NotWritten (storeD ks resid) l x.1) : cfg'.st.2 l = cfg.st.2 l :=
```

Sortie de `#check @Ern.ControlFlow.erun_store_kept` :

```text
@erun_store_kept : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {resid : Nat → Nat → Nat}
  {P : RealParams (evalInterface ks L K T (storeD ks resid))} {R : ResultFn (evalInterface ks L K T (storeD ks resid))}
  {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T (storeD ks resid))}
  {tr :
    List (StepLabel (evalInterface ks L K T (storeD ks resid)) × Config (evalInterface ks L K T (storeD ks resid)))},
  ERun P R pol cfg tr cfg' →
    ∀ {l : Nat},
      VDom ks cfg.st.fst.fst l →
        (∀
            (x :
              StepLabel (evalInterface ks L K T (storeD ks resid)) × Config (evalInterface ks L K T (storeD ks resid))),
            x ∈ tr → VDom ks x.snd.st.fst.fst l) →
          (∀
              (x :
                StepLabel (evalInterface ks L K T (storeD ks resid)) ×
                  Config (evalInterface ks L K T (storeD ks resid))),
              x ∈ tr → NotWritten (storeD ks resid) l x.fst) →
            cfg'.st.snd l = cfg.st.snd l
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A38 — composantes d'une lecture

- Source : B1.4.1.4 ; B1.4.1.5.
- Attendu : prouvé ; si A33 est réfuté, dire quelle source vaut pour une feuille des deux classes.
- Obtenu : **prouvé**.
- Nature : instance, tout `T`, tout `D`.

A33 étant réfuté : une feuille à la fois `Atomic` et `StoredAccess` rend l'observation du pas.
C'est une décision de `readValsB`, non une conséquence d'une clause ; le nom de l'autorité qu'elle
détient n'est alors pas rendu par la lecture.

**`read_components`** — `formal/Ern/ControlFlow/StoreRead.lean`, lignes 36 à 64. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4, B1.4.1.5; Spec 1 §66**: under the domain invariant, on a well-formed state, a
successful ordinary read returns a component for every leaf of its region; none is absent, and
each comes from the source of the class of its leaf: the observation of the step for an `Atomic`
unit; the name of an authority stored in the leaf, read from `S_C`, for a leaf that is not
`Atomic` and holds a stored authority; the content of the logical store for a leaf of the domain.
A leaf that is both `Atomic` and `StoredAccess` (`witness_atomic_stored`) gives the observation.
Fragment: every type contracts, every deferred effect. -/
theorem read_components {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }}
    {st st' : EState} (h : EvalStep ks L K T D (.kernel (.read a ls) w) c o st st')
    (hwf : ConcurrentWF st.1.1) (hv : VInv ks st.1.1 st.2) (i : Nat) (hi : i < ls.length) :
    ∃ v, (readValsB ks K st.1.1 st.2 ls o)[i]? = some (some v) ∧
      ((∃ ha : AtomicLeaf ks ls[i], v = (o ls[i] (List.getElem_mem hi) ha).1) ∨
       (¬ AtomicLeaf ks ls[i] ∧ StoredBy st.1.1 ls[i] v) ∨
       (¬ AtomicLeaf ks ls[i] ∧ VDom ks st.1.1 ls[i] ∧ st.2 ls[i] = some v)) :=
```

Sortie de `#check @Ern.ControlFlow.read_components` :

```text
@read_components : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {a c : Nat}
  {ls : List Nat} {w : KWritten (KernelOp.read a ls)}
  {o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v // K.Valid (K.tyOf l) v }} {st st' : EState},
  EvalStep ks L K T D (EReq.kernel (KernelOp.read a ls) w) c o st st' →
    ConcurrentWF st.fst.fst →
      VInv ks st.fst.fst st.snd →
        ∀ (i : Nat) (hi : i < ls.length),
          ∃ v,
            (readValsB ks K st.fst.fst st.snd ls o)[i]? = some (some v) ∧
              ((∃ ha, v = (o ls[i] ⋯ ha).val) ∨
                ¬AtomicLeaf ks ls[i] ∧ StoredBy st.fst.fst ls[i] v ∨
                  ¬AtomicLeaf ks ls[i] ∧ VDom ks st.fst.fst ls[i] ∧ st.snd ls[i] = some v)
```

Axiomes : `propext`, `Quot.sound`.

**`storedName_unique`** — `formal/Ern/ControlFlow/StoreRead.lean`, lignes 66 à 70. Texte source, preuve exclue :

```lean
/-- Under the uniqueness of the stored authority, the name a read returns for a leaf is the
identity of the stored authority of the leaf (Spec 1 §65.2; B1.4.1.4). -/
theorem storedName_unique {s : SC} {l a b : Nat} (hu : StoredUnique s) (h : storedName s l = some a)
    (hb : StoredBy s l b) : b = a :=
```

Sortie de `#check @Ern.ControlFlow.storedName_unique` :

```text
@storedName_unique : ∀ {s : SC} {l a b : Nat}, StoredUnique s → storedName s l = some a → StoredBy s l b → b = a
```

Axiomes : `propext`.

**`readValsB_get`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 158 à 175. Texte source, preuve exclue :

```lean
/-- The component of index `i` of a completed read (B1.4.1.3, B1.4.1.4). -/
theorem readValsB_get (s : SC) (V : VStore) (ls : List Nat)
    (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) (i : Nat)
    (hi : i < ls.length) :
    (readValsB ks K s V ls o)[i]? =
      some (if h : AtomicLeaf ks ls[i] then some (o ls[i] (List.getElem_mem hi) h).1
        else if StoredAccess s ls[i] then storedName s ls[i] else V ls[i]) :=
```

Sortie de `#check @Ern.ControlFlow.readValsB_get` :

```text
@readValsB_get : ∀ {ks : KShared} {K : TyContract} (s : SC) (V : VStore) (ls : List Nat)
  (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v // K.Valid (K.tyOf l) v }) (i : Nat) (hi : i < ls.length),
  (readValsB ks K s V ls o)[i]? =
    some
      (if h : AtomicLeaf ks ls[i] then some (o ls[i] ⋯ h).val
      else if StoredAccess s ls[i] then storedName s ls[i] else V ls[i])
```

Axiomes : `propext`.


#### A39 — `S_C` reste la source de vérité

- Source : B1.4.1.4 ; B1.4.3.
- Attendu : prouvé ; cite la projection et l'énoncé A29 de la phase A.
- Obtenu : **prouvé**.
- Nature : instance pour `inherited_succ_eq` ; instance, toute paire de fonctions de résultat,
  pour `estep_state_of_result`.

**`inherited_succ_eq`** — `formal/Ern/ControlFlow/StoreRead.lean`, lignes 74 à 83. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4**: the inherited successor of a successful step of the enriched instance does not
depend on the logical store, on the type contracts or on the deferred effect: two steps of the
same request, context and observation from enriched states of the same inherited state reach the
same inherited state. Fragment: every request. -/
theorem inherited_succ_eq {T' : TypeContracts} {D' : DeferredV} {r : EReq} {c : Nat}
    {o : EObs ks K r} {st st₁ st' st₁' : EState} (h : EvalStep ks L K T D r c o st st₁)
    (h' : EvalStep ks L K T' D' r c o st' st₁') (e : st.1 = st'.1) : st₁.1 = st₁'.1 :=
```

Sortie de `#check @Ern.ControlFlow.inherited_succ_eq` :

```text
@inherited_succ_eq : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {T' : TypeContracts} {D' : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r} {st st₁ st' st₁' : EState},
  EvalStep ks L K T D r c o st st₁ → EvalStep ks L K T' D' r c o st' st₁' → st.fst = st'.fst → st₁.fst = st₁'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`estep_state_of_result`** — `formal/Ern/ControlFlow/StoreRead.lean`, lignes 85 à 93. Texte source, preuve exclue :

```lean
/-- **B1.4.1.3, B1.4.3**: the state of the interface after an operation step does not depend on
the result function: binding a result in the local state of the context, in particular the name
of a stored authority, changes neither the inherited state nor the logical store. Fragment: the
enriched instance, every pair of result functions. -/
theorem estep_state_of_result {P : RealParams (evalInterface ks L K T D)}
    {R R' : ResultFn (evalInterface ks L K T D)} {cfg cfg₁ cfg₂ : Config (evalInterface ks L K T D)}
    {c w : Nat} {r : EReq} {o : EObs ks K r} (h : EStep P R cfg (.op c r o w) cfg₁)
    (h' : EStep P R' cfg (.op c r o w) cfg₂) : cfg₁.st = cfg₂.st :=
```

Sortie de `#check @Ern.ControlFlow.estep_state_of_result` :

```text
@estep_state_of_result : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R R' : ResultFn (evalInterface ks L K T D)}
  {cfg cfg₁ cfg₂ : Config (evalInterface ks L K T D)} {c w : Nat} {r : EReq} {o : EObs ks K r},
  EStep P R cfg (StepLabel.op c r o w) cfg₁ → EStep P R' cfg (StepLabel.op c r o w) cfg₂ → cfg₁.st = cfg₂.st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


L'énoncé A29 de la phase A (`estep_state_result`, `EStep.op_state`) est cité en section 6.

#### A40 — transfert d'un contenu `Atomic` vers une feuille non `Atomic`

- Source : B1.4.1.4 ; B1.4.5 ; cas 15.
- Attendu : (a) témoin, ou preuve que la référence le rejette ; (b) témoin si (a).
- Obtenu : (a) **témoin** : la référence l'admet comme pas `ok`. (b) **précisé** : le témoin, plus
  deux lemmes généraux qui remplacent la quantification directe sur `DeferredV`.
- Nature : exécutions concrètes ; les deux lemmes sont d'instance.

Deux exécutions écrivent 0 et 1 dans la feuille `Atomic` 1, puis la transfèrent dans la feuille
locale 7, sans discipline. Le transfert est `ok` dans les deux ; après lui la feuille 7 est dans
`VDom`, et les magasins des deux exécutions coïncident. `atomic_store_blind` dit pourquoi : l'état
enrichi n'enregistre pas le contenu d'une feuille `Atomic`, donc les deux exécutions sont dans le
même état après leur premier pas. `step_store_determined` dit que le magasin après un pas est une
fonction de `(r, c, o, s, s', V)`, quel que soit l'effet différé. Aucune instance de `DeferredV`
ne distingue donc les deux exécutions. L'énoncé direct « pour tout `D` » sur les deux exécutions
n'a pas été obtenu par calcul (dépassement de la limite de l'élaborateur) ; il se compose des
trois théorèmes.

**`witness_atomic_transfer`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 226 à 246 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_atomic_transfer` :

```text
witness_atomic_transfer : ∀ (pol : TrapPolicy),
  bRuns bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 9 pol ∧
    bRuns bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 9 pol ∧
      AtomicLeaf kAtomic 1 ∧
        ¬AtomicLeaf kAtomic 7 ∧
          VDom kAtomic (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 8 pol).st.fst.fst 7 ∧
            VDom kAtomic (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 8 pol).st.fst.fst 7 ∧
              (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 8 pol).st.snd 7 = none ∧
                (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 8 pol).st.snd 7 = none ∧
                  (∀ (l : Nat),
                      l < 8 →
                        (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 7 pol).st.snd l =
                          (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 7 pol).st.snd l) ∧
                    ∀ (l : Nat),
                      l < 8 →
                        (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 8 pol).st.snd l =
                          (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 8 pol).st.snd l
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`atomic_store_blind`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 180 à 203. Texte source, preuve exclue :

```lean
/-- A concurrent `store` on `Atomic` leaves does not change the enriched state beyond what its
label says: two stores of the same region with different contents, from the same state, reach
the same state. The enriched state does not record the content of an `Atomic` leaf (B1.4.1.4). -/
theorem atomic_store_blind {ks : KShared} {L : MutexLayout} {K : TyContract}
    {T : TypeContracts} {D : DeferredV} {a c : Nat} {ls : List Nat} {ord : Option MemOrder}
    {w w' : Nat → Nat} {st st₁ st₂ : EState} (ha : ∀ l ∈ ls, AtomicLeaf ks l)
    (h₁ : EvalStep ks L K T D (.store a ls ord w) c () st st₁)
    (h₂ : EvalStep ks L K T D (.store a ls ord w') c () st st₂) : st₁ = st₂ :=
```

Sortie de `#check @Ern.ControlFlow.atomic_store_blind` :

```text
@atomic_store_blind : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {a c : Nat} {ls : List Nat} {ord : Option MemOrder} {w w' : Nat → Nat} {st st₁ st₂ : EState},
  (∀ (l : Nat), l ∈ ls → AtomicLeaf ks l) →
    EvalStep ks L K T D (EReq.store a ls ord w) c () st st₁ →
      EvalStep ks L K T D (EReq.store a ls ord w') c () st st₂ → st₁ = st₂
```

Axiomes : `propext`, `Quot.sound`.

**`step_store_determined`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 205 à 212. Texte source, preuve exclue :

```lean
/-- The store after a step is a function of the request, the context, the observation, the
states before and after and the store before: two steps that agree on these agree on the store,
whatever the deferred effect (B1.4.5). -/
theorem step_store_determined {ks : KShared} {L : MutexLayout} {K : TyContract}
    {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st₁ st₂ : EState} (h₁ : EvalStep ks L K T D r c o st st₁)
    (h₂ : EvalStep ks L K T D r c o st st₂) : st₁.2 = st₂.2 :=
```

Sortie de `#check @Ern.ControlFlow.step_store_determined` :

```text
@step_store_determined : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {r : EReq} {c : Nat} {o : EObs ks K r} {st st₁ st₂ : EState},
  EvalStep ks L K T D r c o st st₁ → EvalStep ks L K T D r c o st st₂ → st₁.snd = st₂.snd
```

Axiomes : `propext`, `Quot.sound`.


`H-xfer` est donc nécessaire à ce niveau. Ce que devrait porter la requête à observation qui la
lèverait : une composante d'observation par feuille `Atomic` de la source, comme en a la lecture
ordinaire, pour que le contenu de la destination soit une fonction du pas ; et, pour une source
`Atomic` de taille non nulle, un événement à composante de lecture sur son unité. Elle n'est pas
construite.

### J2-T08 — contrats de type

#### A41 — la classe ne dépend de `V` que par `Permits`

- Source : S1 §66.3, §67.3.
- Attendu : prouvé ; la projection sur `Read3Pre` et `Write3Pre` est l'énoncé A19 de la phase A.
- Obtenu : **prouvé**.
- Nature : instance, tout `T`, tout `D`, les quatre classes.

**`classes_of_permits`** — `formal/Ern/ControlFlow/StoreRead.lean`, lignes 97 à 115. Texte source, preuve exclue :

```lean
/-- **Spec 1 §66.3, §67.3**: for every type contracts, the class of a request depends on the
logical store only through the type contract of the request: at two stores that agree on it, the
request has the same class, for the four classes of the interface. Fragment: every type contracts,
every deferred effect. -/
theorem classes_of_permits (T : TypeContracts) (D : DeferredV) {r : EReq} {c : Nat}
    {o : EObs ks K r} {s : RefState} {V V' : VStore}
    (hp : T.Permits r c s V ↔ T.Permits r c s V') :
    ((∃ st', EvalStep ks L K T D r c o (s, V) st') ↔
      ∃ st', EvalStep ks L K T D r c o (s, V') st') ∧
    ((evalInterface ks L K T D).fail r c o (s, V) ↔
      (evalInterface ks L K T D).fail r c o (s, V')) ∧
    ((evalInterface ks L K T D).reject r c o (s, V) ↔
      (evalInterface ks L K T D).reject r c o (s, V')) ∧
    ((evalInterface ks L K T D).notEnabled r c o (s, V) ↔
      (evalInterface ks L K T D).notEnabled r c o (s, V')) :=
```

Sortie de `#check @Ern.ControlFlow.classes_of_permits` :

```text
@classes_of_permits : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} (T : TypeContracts) (D : DeferredV) {r : EReq}
  {c : Nat} {o : EObs ks K r} {s : RefState} {V V' : VStore},
  (T.Permits r c s V ↔ T.Permits r c s V') →
    ((∃ st', EvalStep ks L K T D r c o (s, V) st') ↔ ∃ st', EvalStep ks L K T D r c o (s, V') st') ∧
      ((evalInterface ks L K T D).fail r c o (s, V) ↔ (evalInterface ks L K T D).fail r c o (s, V')) ∧
        ((evalInterface ks L K T D).reject r c o (s, V) ↔ (evalInterface ks L K T D).reject r c o (s, V')) ∧
          ((evalInterface ks L K T D).notEnabled r c o (s, V) ↔ (evalInterface ks L K T D).notEnabled r c o (s, V'))
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


`read_ok_pre` et `write_ok_pre` (A19 de la phase A) sont cités en section 6.

#### A42 — sous E12 la classe d'une lecture dépend de `V`

- Source : S1 §15.4 ; B1.4.1.3.
- Attendu : témoin et jumeau ; la seconde phrase par la forme des définitions.
- Obtenu : **témoin et jumeau**.
- Nature : exécution concrète, tout effet différé, toute observation.

**`witness_read_contract`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 490 à 512 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_read_contract` :

```text
witness_read_contract : ∀ (D : DeferredV) (o : EObs kAtomic bK (EReq.kernel (KernelOp.read 0 [5]) ())),
  Read3Pre (v0.view 0) 0 [5] ∧
    (∃ st', EvalStep kAtomic mutexLayout bK bT D (EReq.kernel (KernelOp.read 0 [5]) ()) 0 o ((v0, [], []), bV1) st') ∧
      (bI bT D).reject (EReq.kernel (KernelOp.read 0 [5]) ()) 0 o
          ((v0, [], []), fun l => if l = 5 then some 7 else bV1 l) ∧
        ¬∃ st',
            EvalStep kAtomic mutexLayout bK bT D (EReq.kernel (KernelOp.read 0 [5]) ()) 0 o
              ((v0, [], []), fun l => if l = 5 then some 7 else bV1 l) st'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


La seconde phrase, par la forme des définitions. `TypeContracts.readOK` a pour arguments l'état
hérité, le magasin, le contexte, l'accès et la région : l'observation du pas n'en est pas un. Le
contrat est un conjoint de la classe `ok` et son échec un cas de la classe `reject` de
l'interface ; il n'ajoute ni constructeur à `EStep`, ni étiquette à `eprojLabels`, ni événement.

#### A43 — préservation de `VValid`

- Source : S1 §16.4 ; B1.4.3, B1.4.5.
- Attendu : à éprouver ; liste exacte des exceptions.
- Obtenu : **précisé** : prouvé pour tout pas, sous `H-wfw`, `H-xfer` et l'hypothèse que tout
  contenu résiduel que le pas fait entrer est valide. Cette hypothèse est l'exception, exactement.
- Nature : instance, contrats `domContracts` et effet `storeD`, toute requête.

L'exception porte sur un pas après lequel une feuille qui détenait une autorité stockée est dans
`VDom`. Un témoin : le `release` de `witness_residual_read`, avec un contenu résiduel non valide.
Quelles opérations déclenchent l'exception n'est pas établi au-delà de ce témoin : par A35, c'est
un pas d'une famille `loses` qui désactive une autorité stockée dont la feuille reste `Init` et
utilisable.

**`written_valid_all`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 47 à 83. Texte source, preuve exclue :

```lean
/-- Under the write contract of the fragment and the premise `EReq.ValidWrites`, every content
that a successful step writes is a valid value of the declared type of its leaf (Spec 1 §16.4,
§67.3; B1.4.3). -/
theorem written_valid_all {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K (domContracts ks K) D r c o st st') (hv : r.ValidWrites K)
    (l w : Nat) (hw : r.written o l = some w) : K.Valid (K.tyOf l) w :=
```

Sortie de `#check @Ern.ControlFlow.written_valid_all` :

```text
@written_valid_all : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {D : DeferredV} {r : EReq} {c : Nat}
  {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K (domContracts ks K) D r c o st st' →
    EReq.ValidWrites K r → ∀ (l w : Nat), r.written o l = some w → K.Valid (K.tyOf l) w
```

Axiomes : `propext`, `Quot.sound`.

**`xferSource_typed`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 98 à 116. Texte source, preuve exclue :

```lean
/-- The source leaf that the deferred effect gives to a destination leaf is in correspondence
with it (Spec 1 §63; C5). -/
theorem xferSource_typed {r : EReq} {s s' : RefState} {l l' : Nat} (hx : XferTyped ks K r s s')
    (h : xferSource r s s' l = some l') :
    (AtomicLeaf ks l' ↔ AtomicLeaf ks l) ∧ K.tyOf l' = K.tyOf l :=
```

Sortie de `#check @Ern.ControlFlow.xferSource_typed` :

```text
@xferSource_typed : ∀ {ks : KShared} {K : TyContract} {r : EReq} {s s' : RefState} {l l' : Nat},
  XferTyped ks K r s s' → xferSource r s s' l = some l' → (AtomicLeaf ks l' ↔ AtomicLeaf ks l) ∧ K.tyOf l' = K.tyOf l
```

Axiomes : `propext`, `Quot.sound`.

**`step_vvalid`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 120 à 169. Texte source, preuve exclue :

```lean
/-- **Spec 1 §16.4; B1.4.3, B1.4.5**: a successful step of the enriched instance, with the
deferred effect and the type contracts of the fragment, keeps the validity of the contents of the
logical store, under the premises `EReq.ValidWrites` and `XferTyped`, when every residual content
that the step makes enter is valid. The last hypothesis holds in particular for a step after
which no leaf that held a stored authority is in the domain; it fails for the `release` of
`witness_residual_read`. Fragment: every request. -/
theorem step_vvalid {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState}
    (h : EvalStep ks L K (domContracts ks K) (storeD ks resid) r c o st st')
    (hw : r.ValidWrites K) (hx : XferTyped ks K r st.1 st'.1)
    (hres : ∀ l a, StoredAccess st.1.1 l → VDom ks st'.1.1 l → storedName st.1.1 l = some a →
      K.Valid (K.tyOf l) (resid a l))
    (hv : VValid K st.2) : VValid K st'.2 :=
```

Sortie de `#check @Ern.ControlFlow.step_vvalid` :

```text
@step_vvalid : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {resid : Nat → Nat → Nat} {r : EReq} {c : Nat}
  {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K (domContracts ks K) (storeD ks resid) r c o st st' →
    EReq.ValidWrites K r →
      XferTyped ks K r st.fst st'.fst →
        (∀ (l a : Nat),
            StoredAccess st.fst.fst l →
              VDom ks st'.fst.fst l → storedName st.fst.fst l = some a → K.Valid (K.tyOf l) (resid a l)) →
          VValid K st.snd → VValid K st'.snd
```

Axiomes : `propext`, `Quot.sound`.

**`chain_vvalid`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 174 à 190. Texte source, preuve exclue :

```lean
/-- **Spec 1 §16.4; B1.4.3, B1.4.5**: along a chain of steps of the enriched instance, with the
deferred effect and the type contracts of the fragment, the contents of the logical store stay
valid, under the premises `EReq.ValidWrites` and `XferTyped` on each step, when every residual
content is valid. Fragment: every request. -/
theorem chain_vvalid {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L (domContracts ks K) (storeD ks resid) st₀ steps)
    (hw : ∀ x ∈ steps, x.req.ValidWrites K)
    (hx : ∀ x ∈ steps, XferTyped ks K x.req x.pre.1 x.post.1)
    (hres : ∀ l a, K.Valid (K.tyOf l) (resid a l)) (hv : VValid K st₀.2) :
    VValid K (chainEnd st₀ steps).2 :=
```

Sortie de `#check @Ern.ControlFlow.chain_vvalid` :

```text
@chain_vvalid : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {resid : Nat → Nat → Nat} {st₀ : EState}
  {steps : List (OpStep ks K)},
  Chain L (domContracts ks K) (storeD ks resid) st₀ steps →
    (∀ (x : OpStep ks K), x ∈ steps → EReq.ValidWrites K x.req) →
      (∀ (x : OpStep ks K), x ∈ steps → XferTyped ks K x.req x.pre.fst x.post.fst) →
        (∀ (l a : Nat), K.Valid (K.tyOf l) (resid a l)) → VValid K st₀.snd → VValid K (chainEnd st₀ steps).snd
```

Axiomes : `propext`, `Quot.sound`.


#### A44 — le contrat de lecture sous `VInv` et `VValid`

- Source : S1 §66.3 ; B1.4.3.
- Attendu : prouvé ; témoin (cas 10) et jumeau à contenu résiduel valide.
- Obtenu : **prouvé**, **témoin et jumeau**.
- Nature : instance pour le théorème ; exécution concrète pour le témoin.

**`domContracts_read_of_valid`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 173 à 179. Texte source, preuve exclue :

```lean
/-- Under the domain invariant and the validity of the contents, the read contract of the
fragment holds for every region (Spec 1 §15.4, §66.3). -/
theorem domContracts_read_of_valid {s : RefState} {V : VStore} (hv : VInv ks s.1 V)
    (hval : VValid K V) (c a : Nat) (ls : List Nat) : (domContracts ks K).readOK s V c a ls :=
```

Sortie de `#check @Ern.ControlFlow.domContracts_read_of_valid` :

```text
@domContracts_read_of_valid : ∀ {ks : KShared} {K : TyContract} {s : RefState} {V : VStore},
  VInv ks s.fst V → VValid K V → ∀ (c a : Nat) (ls : List Nat), (domContracts ks K).readOK s V c a ls
```

Axiomes : `propext`, `Quot.sound`.

**`read_ok_of_valid`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 181 à 192. Texte source, preuve exclue :

```lean
/-- **Spec 1 §66.3; B1.4.3**: under the domain invariant and the validity of the contents, the
read contract of the fragment rejects no read that the reference machine accepts: a read whose
preconditions `Read3Pre` hold on the view of its context has a successful step, for every
observation. Outside the validity of the contents the contract is an effective guard
(`witness_residual_read`). Fragment: every deferred effect. -/
theorem read_ok_of_valid {st : EState} {c a : Nat} {ls : List Nat} (w : KWritten (.read a ls))
    (o : EObs ks K (.kernel (.read a ls) w)) (hv : VInv ks st.1.1 st.2) (hval : VValid K st.2)
    (hp : Read3Pre (st.1.1.view c) a ls) :
    ∃ st', EvalStep ks L K (domContracts ks K) D (.kernel (.read a ls) w) c o st st' :=
```

Sortie de `#check @Ern.ControlFlow.read_ok_of_valid` :

```text
@read_ok_of_valid : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {D : DeferredV} {st : EState} {c a : Nat}
  {ls : List Nat} (w : KWritten (KernelOp.read a ls)) (o : EObs ks K (EReq.kernel (KernelOp.read a ls) w)),
  VInv ks st.fst.fst st.snd →
    VValid K st.snd →
      Read3Pre (st.fst.fst.view c) a ls →
        ∃ st', EvalStep ks L K (domContracts ks K) D (EReq.kernel (KernelOp.read a ls) w) c o st st'
```

Axiomes : `propext`, `Quot.sound`.


**`witness_residual_read`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 300 à 329 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_residual_read` :

```text
witness_residual_read : ∀ (pol : TrapPolicy),
  bRuns bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol ∧
    VDom kAtomic (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.fst.fst 5 ∧
      (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.snd 5 = some 7 ∧
        ¬bK.Valid (bK.tyOf 5) 7 ∧
          Read3Pre ((bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.fst.fst.view 0) 0 [5] ∧
            (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).front? 0 =
                some (EReq.kernel (KernelOp.read 0 [5]) ()) ∧
              (∀ (o : (bI bT (bD 7)).Obs (EReq.kernel (KernelOp.read 0 [5]) ())),
                  (bI bT (bD 7)).reject (EReq.kernel (KernelOp.read 0 [5]) ()) 0 o
                    (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st) ∧
                ¬bRuns bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 10 pol ∧
                  bRuns bT (bD 1) bV1 (WResidual.prog bT (bD 1)) 10 pol ∧
                    (bAfter bT (bD 1) bV1 (WResidual.prog bT (bD 1)) 10 pol).st.snd 5 = some 1 ∧
                      (bAfter bT (bD 1) bV1 (WResidual.prog bT (bD 1)) 10 pol).envAt 0 0 = some 1
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Cas 34 : c'est ce témoin. Un contenu que le contrat ne valide pas n'entre pas dans `Q` : la
lecture est `reject`, et aucun pas ne lie de résultat.

#### A45 — écriture ordinaire d'une feuille `StoredAccess`

- Source : S1 §67.3, §82.3 ; B1.4.3.
- Attendu : témoin (cas 30), jumeau accepté sur une feuille de `VDom`, témoin de rupture.
- Obtenu : **témoin, jumeau et rupture**.
- Nature : exécution concrète.

`Write3Pre` accepte l'écriture ; A36 a donc besoin du refus de E12.

**`witness_stored_write`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 346 à 375 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_stored_write` :

```text
witness_stored_write : ∀ (pol : TrapPolicy),
  bRuns bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol ∧
    StoredAccess (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st.fst.fst 5 ∧
      Write3Pre ((bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st.fst.fst.view 0) 0 [5] ∧
        (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).front? 0 =
            some (EReq.kernel (KernelOp.write 0 [5]) fun x => 1) ∧
          (bI bT (bD 0)).reject (EReq.kernel (KernelOp.write 0 [5]) fun x => 1) 0 ()
              (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st ∧
            ¬bRuns bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 7 pol ∧
              bRuns fT (bD 0) bV1 (WStoredWrite.prog fT (bD 0)) 7 pol ∧
                (bAfter fT (bD 0) bV1 (WStoredWrite.prog fT (bD 0)) 7 pol).st.snd 5 = some 1 ∧
                  ¬VDom kAtomic (bAfter fT (bD 0) bV1 (WStoredWrite.prog fT (bD 0)) 7 pol).st.fst.fst 5 ∧
                    bRuns bT (bD 0) bV1 (WStoredWrite.twin bT (bD 0)) 1 pol ∧
                      VDom kAtomic (bAfter bT (bD 0) bV1 (WStoredWrite.twin bT (bD 0)) 1 pol).st.fst.fst 5 ∧
                        (bAfter bT (bD 0) bV1 (WStoredWrite.twin bT (bD 0)) 1 pol).st.snd 5 = some 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A46 — écriture partagée d'une feuille `StoredAccess`

- Source : S1 §68.3 ; B1.4.3.
- Attendu : à éprouver.
- Obtenu : **témoin** : oui. La prémisse nommée est `SharedWriteFree`.
- Nature : exécution concrète.

La requête du témoin est le `store` concurrent de C39, dont l'étiquette héritée est
`writeShared`, sur la feuille `Synchronized` 3. Elle est `ok` sous les contrats de E12, qui ne
lisent que O9 et O10. Après le pas le magasin a un contenu pour la feuille 3, qui détient
toujours son autorité.

**`witness_shared_write_stored`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 389 à 401 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_shared_write_stored` :

```text
witness_shared_write_stored : ∀ (pol : TrapPolicy),
  bRuns bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol ∧
    ¬AtomicLeaf kAtomic 3 ∧
      StoredAccess (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 6 pol).st.fst.fst 3 ∧
        StoredAccess (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol).st.fst.fst 3 ∧
          (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol).st.snd 3 = some 1 ∧
            ¬VDom kAtomic (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol).st.fst.fst 3
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A47 — copie, transfert, nom

- Source : B1.4.5 ; S1 §63, §66, §67.
- Attendu : prouvé ; témoins (cas 8, cas 24).
- Obtenu : **prouvé**, **témoins**.
- Nature : instance pour les quatre théorèmes ; exécutions concrètes pour les témoins.

**`read_step_same`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 196 à 211. Texte source, preuve exclue :

```lean
/-- **Spec 1 §66; B1.4.5**: a successful ordinary read changes neither the logical store, nor the
authorities and their holders, nor the initialization states, nor the domain. Fragment: every
type contracts, every deferred effect. -/
theorem read_step_same {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : EObs ks K (.kernel (.read a ls) w)} {st st' : EState}
    (h : EvalStep ks L K T D (.kernel (.read a ls) w) c o st st') :
    st'.2 = st.2 ∧ st'.1.1.A = st.1.1.A ∧ st'.1.1.I = st.1.1.I ∧
    ∀ l, VDom ks st'.1.1 l ↔ VDom ks st.1.1 l :=
```

Sortie de `#check @Ern.ControlFlow.read_step_same` :

```text
@read_step_same : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {a c : Nat}
  {ls : List Nat} {w : KWritten (KernelOp.read a ls)} {o : EObs ks K (EReq.kernel (KernelOp.read a ls) w)}
  {st st' : EState},
  EvalStep ks L K T D (EReq.kernel (KernelOp.read a ls) w) c o st st' →
    st'.snd = st.snd ∧
      st'.fst.fst.A = st.fst.fst.A ∧
        st'.fst.fst.I = st.fst.fst.I ∧ ∀ (l : Nat), VDom ks st'.fst.fst l ↔ VDom ks st.fst.fst l
```

Axiomes : `propext`, `Quot.sound`.

**`write_step_store`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 213 à 237. Texte source, preuve exclue :

```lean
/-- **Spec 1 §67; B1.4.5**: a successful ordinary write, under the type contracts of the
fragment, changes no authority and no holder; every leaf of its region is `Init` and holds no
stored authority after it, and has the content written when it is not `Atomic`; the store is
unchanged outside the region. Writing a content read elsewhere, in particular the name of a
stored authority, duplicates no right. Fragment: every deferred effect. -/
theorem write_step_store {a c : Nat} {ls : List Nat} {w : Nat → Nat} {st st' : EState}
    (h : EvalStep ks L K (domContracts ks K) D (.kernel (.write a ls) w) c () st st') :
    st'.1.1.A = st.1.1.A ∧
    (∀ l ∈ ls, st'.1.1.I l = .init ∧ ¬ StoredAccess st'.1.1 l ∧
      (¬ AtomicLeaf ks l → st'.2 l = some (w l))) ∧
    ∀ l, l ∉ ls → st'.2 l = st.2 l :=
```

Sortie de `#check @Ern.ControlFlow.write_step_store` :

```text
@write_step_store : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {D : DeferredV} {a c : Nat} {ls : List Nat}
  {w : Nat → Nat} {st st' : EState},
  EvalStep ks L K (domContracts ks K) D (EReq.kernel (KernelOp.write a ls) w) c () st st' →
    st'.fst.fst.A = st.fst.fst.A ∧
      (∀ (l : Nat),
          l ∈ ls →
            st'.fst.fst.I l = InitSt.init ∧ ¬StoredAccess st'.fst.fst l ∧ (¬AtomicLeaf ks l → st'.snd l = some (w l))) ∧
        ∀ (l : Nat), ¬l ∈ ls → st'.snd l = st.snd l
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_source_moved`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 239 à 248. Texte source, preuve exclue :

```lean
/-- **Spec 1 §63**: after a successful `transfer`, a leaf of the source that is not a leaf of the
destination is `Moved`. -/
theorem transfer_source_moved {c src dst : Nat} {s s' : SC}
    (h : opStepC ks.toK (.transfer src dst) c s (.ok s')) {l : Nat}
    (hl : l ∈ footprint s.P src) (hd : l ∉ footprint s.P dst) : s'.I l = .moved :=
```

Sortie de `#check @Ern.ControlFlow.transfer_source_moved` :

```text
@transfer_source_moved : ∀ {ks : KShared} {c src dst : Nat} {s s' : SC},
  opStepC ks.toK (KernelOp.transfer src dst) c s (Outcome3.ok s') →
    ∀ {l : Nat}, l ∈ footprint s.P src → ¬l ∈ footprint s.P dst → s'.I l = InitSt.moved
```

Axiomes : `propext`, `Quot.sound`.

**`deferred_outside`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 250 à 256. Texte source, preuve exclue :

```lean
/-- B1.4.5: after a deferred step, a leaf outside the domain has no content. -/
theorem deferred_outside {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState} (h : EvalStep ks L K T (storeD ks resid) r c o st st')
    (hr : r.Deferred = true) {l : Nat} (hl : ¬ VDom ks st'.1.1 l) : st'.2 l = none :=
```

Sortie de `#check @Ern.ControlFlow.deferred_outside` :

```text
@deferred_outside : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {resid : Nat → Nat → Nat}
  {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K T (storeD ks resid) r c o st st' →
    r.Deferred = true → ∀ {l : Nat}, ¬VDom ks st'.fst.fst l → st'.snd l = none
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_step_store`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 258 à 274. Texte source, preuve exclue :

```lean
/-- **Spec 1 §63; B1.4.5**: a successful `transfer` removes from the logical store every leaf of
its source that is not a leaf of its destination, and gives to a leaf that enters the domain
without having held a stored authority the content of its source leaf. Fragment: every type
contracts, every residual content. -/
theorem transfer_step_store {resid : Nat → Nat → Nat} {c src dst : Nat} {st st' : EState}
    (h : EvalStep ks L K T (storeD ks resid) (.kernel (.transfer src dst) ()) c () st st') :
    (∀ l ∈ footprint st.1.1.P src, l ∉ footprint st.1.1.P dst →
      st'.1.1.I l = .moved ∧ st'.2 l = none) ∧
    ∀ l, VDom ks st'.1.1 l → ¬ VDom ks st.1.1 l → ¬ StoredAccess st.1.1 l →
      st'.2 l = (xferSource (.kernel (.transfer src dst) ()) st.1 st'.1 l).bind st.2 :=
```

Sortie de `#check @Ern.ControlFlow.transfer_step_store` :

```text
@transfer_step_store : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {resid : Nat → Nat → Nat}
  {c src dst : Nat} {st st' : EState},
  EvalStep ks L K T (storeD ks resid) (EReq.kernel (KernelOp.transfer src dst) ()) c () st st' →
    (∀ (l : Nat),
        l ∈ footprint st.fst.fst.P src →
          ¬l ∈ footprint st.fst.fst.P dst → st'.fst.fst.I l = InitSt.moved ∧ st'.snd l = none) ∧
      ∀ (l : Nat),
        VDom ks st'.fst.fst l →
          ¬VDom ks st.fst.fst l →
            ¬StoredAccess st.fst.fst l →
              st'.snd l = (xferSource (EReq.kernel (KernelOp.transfer src dst) ()) st.fst st'.fst l).bind st.snd
```

Axiomes : `propext`, `Quot.sound`.


Cas 8 : `witness_copy` pour la copie, `witness_dead_place` pour le transfert, dont la source
devient `Moved` et sort de `V`. Cas 24 : `witness_name_copy`, où la liste des autorités après
l'écriture du nom est celle d'avant la lecture.

**`witness_copy`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 425 à 435 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_copy` :

```text
witness_copy : ∀ (pol : TrapPolicy),
  bRuns bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol ∧
    (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.fst.fst.I 5 = InitSt.init ∧
      VDom kAtomic (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.fst.fst 5 ∧
        (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.snd 5 = some 1 ∧
          VDom kAtomic (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.fst.fst 4 ∧
            (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.snd 4 = some 1
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_name_copy`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 437 à 452 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_name_copy` :

```text
witness_name_copy : ∀ (pol : TrapPolicy),
  bRuns bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol ∧
    (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).envAt 0 0 = some 1 ∧
      (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.fst.fst.A =
          (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 5 pol).st.fst.fst.A ∧
        StoredBy (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.fst.fst 5 1 ∧
          VDom kAtomic (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.fst.fst 4 ∧
            ¬StoredAccess (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.fst.fst 4 ∧
              (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.snd 4 = some 1
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_dead_place`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 157 à 176 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_dead_place` :

```text
witness_dead_place : ∀ (pol : TrapPolicy),
  bRuns bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol ∧
    bRuns bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol ∧
      VDom kAtomic (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.fst.fst 7 ∧
        (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.snd 7 = some 1 ∧
          (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).envAt 0 0 = some 1 ∧
            (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.fst.fst.I 5 = InitSt.moved ∧
              (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.snd 5 = none ∧
                isLeaf (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.fst.fst.P 7 ∧
                  (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.fst.fst.I 7 = InitSt.init ∧
                    ¬(bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.fst.fst.flat.Usable 7 ∧
                      ¬VDom kAtomic (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.fst.fst 7 ∧
                        (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.snd 7 = none
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A48 — validité contextuelle

- Source : B1.4.3, B1.4.6 ; C8.
- Attendu : témoins et jumeaux ; le second est le cas 41, à rapprocher de `witness_w10_c`.
- Obtenu : **témoins et jumeaux**.
- Nature : exécutions concrètes.

Premier témoin : le nom 1 lu dans la feuille 5 est un entier valide pour son type ; après le
`release` de l'autorité, le `derive` depuis ce nom est `reject`. Jumeau : sans le `release`, le
même `derive` est `ok`.

**`witness_stale_name`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 468 à 486 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_stale_name` :

```text
witness_stale_name : ∀ (pol : TrapPolicy),
  bRuns bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol ∧
    (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol).envAt 0 0 = some 1 ∧
      (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol).front? 0 =
          some (EReq.kernel (KernelOp.derive 1 [2] Mode.observe) ()) ∧
        (bI bT (bD 0)).reject (EReq.kernel (KernelOp.derive 1 [2] Mode.observe) ()) 0 ()
            (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol).st ∧
          ¬bRuns bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 13 pol ∧
            bRuns bT (bD 0) bV0 (WStaleName.prog bT (bD 0) false) 10 pol ∧
              (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) false) 10 pol).st.fst.fst.A.length = 3
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Second témoin, cas 41 : le programme (c) de `witness_local_typed` (phase A, citée en section 6)
charge une identité par `readShared` et atteint un `join` de classe `reject` pour une valeur
valide. `witness_w10_c` (jalon 1) est le même programme sur l'instance de référence. Jumeau :
`witness_join_kept`, donné sous A68.

#### A49 — décodage abstrait

- Source : S1 §15.4, §84, §86 ; B1.4.5 ; cas 32.
- Attendu : (a) prouvé ; (b) prouvé au niveau du contrat et de A37 ; témoin d'arène si un témoin
  d'arène du jalon 1 ou de la phase A convient, sinon limite motivée.
- Obtenu : (a) **prouvé** ; (b) **prouvé** au niveau du contrat ; **pas de témoin d'arène**.
- Nature : instance, tout contrat de E13, tout `D`.

**`decoded_components`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 328 à 342. Texte source, preuve exclue :

```lean
/-- **Spec 1 §15.4, §84; B1.4.5**: for every contract with decoding, the component that a
successful ordinary read returns for a leaf of the domain is a content of the logical store that
decodes, at the type the access requests, into a valid value of that type. The contract says
nothing of the component of a leaf that holds a stored authority, which is a name. Fragment:
every deferred effect. -/
theorem decoded_components {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }}
    {st st' : EState}
    (h : EvalStep ks L K (decContracts ks K rty Decode dec) D (.kernel (.read a ls) w) c o st st')
    (i : Nat) (hi : i < ls.length) (hd : VDom ks st.1.1 ls[i]) :
    ∃ x v, (readValsB ks K st.1.1 st.2 ls o)[i]? = some (some x) ∧ st.2 ls[i] = some x ∧
      Decode ls[i] (rty a ls[i]) x v ∧ K.Valid (rty a ls[i]) v :=
```

Sortie de `#check @Ern.ControlFlow.decoded_components` :

```text
@decoded_components : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {D : DeferredV} {rty : Nat → Nat → K.Ty}
  {Decode : Nat → K.Ty → Nat → Nat → Prop}
  {dec : (l : Nat) → (τ : K.Ty) → (x : Nat) → Decidable (∃ v, Decode l τ x v ∧ K.Valid τ v)} {a c : Nat} {ls : List Nat}
  {w : KWritten (KernelOp.read a ls)} {o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v // K.Valid (K.tyOf l) v }}
  {st st' : EState},
  EvalStep ks L K (decContracts ks K rty Decode dec) D (EReq.kernel (KernelOp.read a ls) w) c o st st' →
    ∀ (i : Nat) (hi : i < ls.length),
      VDom ks st.fst.fst ls[i] →
        ∃ x v,
          (readValsB ks K st.fst.fst st.snd ls o)[i]? = some (some x) ∧
            st.snd ls[i] = some x ∧ Decode ls[i] (rty a ls[i]) x v ∧ K.Valid (rty a ls[i]) v
```

Axiomes : `propext`, `Quot.sound`.

**`dec_read_class`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 344 à 376. Texte source, preuve exclue :

```lean
/-- **Spec 1 §15.4, §84, §86; B1.4.5**: the class of the read of one leaf of the domain under a
contract with decoding. If the content of the leaf decodes, at the type the access requests, into
a valid value, the read has a successful step whenever the preconditions `Read3Pre` hold;
otherwise it is of class `reject` and has no successful step. Fragment: every deferred effect,
every observation. -/
theorem dec_read_class {st : EState} {c a l x : Nat} (hd : VDom ks st.1.1 l)
    (hx : st.2 l = some x) (o : EObs ks K (.kernel (.read a [l]) ())) :
    ((∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v) → Read3Pre (st.1.1.view c) a [l] →
      ∃ st', EvalStep ks L K (decContracts ks K rty Decode dec) D (.kernel (.read a [l]) ()) c o
        st st') ∧
    ((¬ ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v) →
      (evalInterface ks L K (decContracts ks K rty Decode dec) D).reject
        (.kernel (.read a [l]) ()) c o st ∧
      ¬ ∃ st', EvalStep ks L K (decContracts ks K rty Decode dec) D (.kernel (.read a [l]) ()) c o
        st st') :=
```

Sortie de `#check @Ern.ControlFlow.dec_read_class` :

```text
@dec_read_class : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {D : DeferredV} {rty : Nat → Nat → K.Ty}
  {Decode : Nat → K.Ty → Nat → Nat → Prop}
  {dec : (l : Nat) → (τ : K.Ty) → (x : Nat) → Decidable (∃ v, Decode l τ x v ∧ K.Valid τ v)} {st : EState}
  {c a l x : Nat},
  VDom ks st.fst.fst l →
    st.snd l = some x →
      ∀ (o : EObs ks K (EReq.kernel (KernelOp.read a [l]) ())),
        ((∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v) →
            Read3Pre (st.fst.fst.view c) a [l] →
              ∃ st',
                EvalStep ks L K (decContracts ks K rty Decode dec) D (EReq.kernel (KernelOp.read a [l]) ()) c o st
                  st') ∧
          ((¬∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v) →
            (evalInterface ks L K (decContracts ks K rty Decode dec) D).reject (EReq.kernel (KernelOp.read a [l]) ()) c
                o st ∧
              ¬∃ st',
                  EvalStep ks L K (decContracts ks K rty Decode dec) D (EReq.kernel (KernelOp.read a [l]) ()) c o st
                    st')
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`reissued_read`** — `formal/Ern/ControlFlow/StoreValid.lean`, lignes 378 à 408. Texte source, preuve exclue :

```lean
/-- **Spec 1 §78, §86; B1.4.5**: along a run at every configuration of which leaf `l` is in the
domain and no step of which writes `l`, the content of `l` is the one it had; a read of `l`
after the run, through any access, is permitted by a contract with decoding exactly when that
content decodes, at the type the access requests, into a valid value. The steps of the run are
arbitrary otherwise: in particular the release of a view, a `reset` and an issue. Fragment: every
type contracts of the run, every residual content. -/
theorem reissued_read {resid : Nat → Nat → Nat}
    {P : RealParams (evalInterface ks L K T (storeD ks resid))}
    {R : ResultFn (evalInterface ks L K T (storeD ks resid))} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T (storeD ks resid))}
    {tr : List (StepLabel (evalInterface ks L K T (storeD ks resid)) ×
      Config (evalInterface ks L K T (storeD ks resid)))}
    (h : ERun P R pol cfg tr cfg') {l x : Nat} (hd : VDom ks cfg.st.1.1 l)
    (hds : ∀ y ∈ tr, VDom ks y.2.st.1.1 l)
    (hw : ∀ y ∈ tr, NotWritten (storeD ks resid) l y.1) (hd' : VDom ks cfg'.st.1.1 l)
    (hx : cfg.st.2 l = some x) (c a : Nat) :
    cfg'.st.2 l = some x ∧
    ((decContracts ks K rty Decode dec).readOK cfg'.st.1 cfg'.st.2 c a [l] ↔
      ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v) :=
```

Sortie de `#check @Ern.ControlFlow.reissued_read` :

```text
@reissued_read : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {rty : Nat → Nat → K.Ty}
  {Decode : Nat → K.Ty → Nat → Nat → Prop}
  {dec : (l : Nat) → (τ : K.Ty) → (x : Nat) → Decidable (∃ v, Decode l τ x v ∧ K.Valid τ v)} {resid : Nat → Nat → Nat}
  {P : RealParams (evalInterface ks L K T (storeD ks resid))} {R : ResultFn (evalInterface ks L K T (storeD ks resid))}
  {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T (storeD ks resid))}
  {tr :
    List (StepLabel (evalInterface ks L K T (storeD ks resid)) × Config (evalInterface ks L K T (storeD ks resid)))},
  ERun P R pol cfg tr cfg' →
    ∀ {l x : Nat},
      VDom ks cfg.st.fst.fst l →
        (∀
            (y :
              StepLabel (evalInterface ks L K T (storeD ks resid)) × Config (evalInterface ks L K T (storeD ks resid))),
            y ∈ tr → VDom ks y.snd.st.fst.fst l) →
          (∀
              (y :
                StepLabel (evalInterface ks L K T (storeD ks resid)) ×
                  Config (evalInterface ks L K T (storeD ks resid))),
              y ∈ tr → NotWritten (storeD ks resid) l y.fst) →
            VDom ks cfg'.st.fst.fst l →
              cfg.st.snd l = some x →
                ∀ (c a : Nat),
                  cfg'.st.snd l = some x ∧
                    ((decContracts ks K rty Decode dec).readOK cfg'.st.fst cfg'.st.snd c a [l] ↔
                      ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Limite motivée pour le témoin d'arène : l'exécuteur de la phase A ne suit pas `newArena`, `issue`
ni `reset` (`refStep?` rend `none` sur ces requêtes), et il n'existe pas de témoin d'arène sur
l'instance enrichie dans la phase A. Un témoin demanderait soit un exécuteur dans un fichier
nouveau, soit une exécution donnée relationnellement ; ni l'un ni l'autre n'est fait.

#### Validité intrinsèque, validité contextuelle, obligation de maintien

| Condition rencontrée | Nature | Où elle est portée |
|---|---|---|
| le contenu lu d'une feuille de `VDom` est valide pour son type déclaré | intrinsèque | contrat de lecture de E12 (`domContracts`) |
| le contenu écrit par `write` est valide pour le type déclaré | intrinsèque | contrat d'écriture de E12 |
| le contenu écrit par `writeShared`, `store`, RMW, CAS est valide | intrinsèque | prémisse `H-wfw` (`EReq.ValidWrites`) |
| l'observation d'une unité est valide | intrinsèque | domaine d'observation typé (`EObs`), par construction ; sa couverture est A64 |
| un contenu se décode au type demandé en une valeur valide | intrinsèque, relative à l'accès | contrat de E13 (`decContracts`) |
| le nom lu désigne une autorité active | contextuelle | préconditions héritées de l'opération qui l'emploie (`witness_stale_name`) |
| l'identité de contexte lue est connue | contextuelle | C8, classe `reject` de `join` (`witness_local_typed`) |
| une feuille écrite ne détient pas d'autorité stockée | contextuelle | contrat d'écriture de E12 pour `write` ; `SharedWriteFree` pour les autres écritures |
| les feuilles en correspondance d'un transfert ont même classe et même type | contextuelle | prémisse `H-xfer` (`XferTyped`) |
| le contenu d'une feuille de `VDom` reste valide jusqu'à sa prochaine lecture | maintien | `step_vvalid`, sous `H-wfw`, `H-xfer` et la validité des contenus résiduels |
| le contenu résiduel laissé par la fin d'une autorité stockée est valide, ou n'est pas lu | maintien | hypothèse de `step_vvalid` ; garde du contrat de lecture (`witness_residual_read`) |
| le contenu d'une feuille administrée réémise se décode au type de la nouvelle vue | maintien | `reissued_read` |

Conditions de type devenues des prémisses parce que `TypeContracts` ne les porte pas :

- la validité des contenus écrits hors de `write` (`EReq.ValidWrites`) ;
- l'absence d'autorité stockée sur une feuille non `Atomic` écrite hors de `write`
  (`SharedWriteFree`) ;
- l'égalité de classe et de type des feuilles d'un transfert (`XferTyped`) ;
- la validité du contenu résiduel qui entre dans `V`.


### J2-T05 — correspondance des valeurs

Les exécutions de cette section sont concrètes : programme, ordonnancement, trace obtenue par
l'exécuteur de la phase A avec la fonction de résultat de E9, graphe fini de la référence
(`ListGraph`), conditions décidées par calcul. Le pas d'une lecture ne demande pas de source
`rf` : la classe d'une requête est sans graphe par construction.

#### A50 — transport par `rf`

- Source : C34.1 ; B1.4.7.
- Attendu : prouvé, sous `H-one` et `H-cov`.
- Obtenu : **prouvé**.
- Nature : instance, tout graphe ; pas ayant exactement une unité.

**`rf_transport`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 266 à 291. Texte source, preuve exclue :

```lean
/-- **C34.1; B1.4.7**: transport by `rf`. Under conjunct 1 of `EventConsistent`, the
correspondence of values and the coverage of units, the value that a step observes on its unit is
the value written by the source `rf` of its event, which is an initial write or the event of a
step; that step, when it has exactly one unit, writes that value in it. Fragment: steps with
exactly one unit; every graph. -/
theorem rf_transport {steps : List (OpStep ks K)} {ρ : StepEvents E} {init : E → Bool}
    (hc : G.EventConsistent) (hvc : ValueCorr ks steps G ρ)
    (hcov : StepCovered ks steps G ρ init) {j : Nat} {x : OpStep ks K} {d : E} {l v : Nat}
    (hj : steps[j]? = some x) (hd : ρ.ev j = some d) (hu : x.req.units ks = [l])
    (hv : G.valR d = some v) :
    x.req.obsAt x.obs l = some v ∧
    ∃ w, G.rf w d ∧ G.valW w = some v ∧
      (init w = true ∨ ∃ i y, steps[i]? = some y ∧ ρ.ev i = some w ∧
        ∀ l', y.req.units ks = [l'] → y.req.written y.obs l' = some v) :=
```

Sortie de `#check @Ern.ControlFlow.rf_transport` :

```text
@rf_transport : ∀ {ks : KShared} {K : TyContract} {E U S : Type} {G : Graph E Nat U Nat S} {steps : List (OpStep ks K)}
  {ρ : StepEvents E} {init : E → Bool},
  G.EventConsistent →
    ValueCorr ks steps G ρ →
      StepCovered ks steps G ρ init →
        ∀ {j : Nat} {x : OpStep ks K} {d : E} {l v : Nat},
          steps[j]? = some x →
            ρ.ev j = some d →
              EReq.units ks x.req = [l] →
                G.valR d = some v →
                  x.req.obsAt x.obs l = some v ∧
                    ∃ w,
                      G.rf w d ∧
                        G.valW w = some v ∧
                          (init w = true ∨
                            ∃ i y,
                              steps[i]? = some y ∧
                                ρ.ev i = some w ∧
                                  ∀ (l' : Nat), EReq.units ks y.req = [l'] → y.req.written y.obs l' = some v)
```

Axiomes : `propext`, `Quot.sound`.


#### A51 — RMW et CAS

- Source : C34.2, C34.3, C39 ; B1.4.7.
- Attendu : prouvé.
- Obtenu : **prouvé**.
- Nature : instance, tout graphe ; RMW ou CAS sur une feuille `Atomic` de taille non nulle.

**`rmw_values`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 293 à 312. Texte source, preuve exclue :

```lean
/-- **C34.3, C39; B1.4.7**: one event carries the observation of an RMW and the content it
writes: under the correspondence of values, the value read by the event of an RMW step is its
observation, and the value written is the image of the observation by the modification function.
Fragment: an RMW on an `Atomic` leaf of nonzero size. -/
theorem rmw_values {steps : List (OpStep ks K)} {ρ : StepEvents E}
    (hvc : ValueCorr ks steps G ρ) {i c a l : Nat} {ord : MemOrder} {f : Nat → Nat}
    {o : EObs ks K (.rmw a l ord f)} {pre post : EState} {e : E}
    (hi : steps[i]? = some ⟨c, .rmw a l ord f, o, pre, post⟩) (he : ρ.ev i = some e)
    (hu : AtomicLeaf ks l ∧ ¬ ZeroAtomic ks l) :
    (∀ v, G.valR e = some v → v = o.1) ∧ ∀ v, G.valW e = some v → v = f o.1 :=
```

Sortie de `#check @Ern.ControlFlow.rmw_values` :

```text
@rmw_values : ∀ {ks : KShared} {K : TyContract} {E U S : Type} {G : Graph E Nat U Nat S} {steps : List (OpStep ks K)}
  {ρ : StepEvents E},
  ValueCorr ks steps G ρ →
    ∀ {i c a l : Nat} {ord : MemOrder} {f : Nat → Nat} {o : EObs ks K (EReq.rmw a l ord f)} {pre post : EState} {e : E},
      steps[i]? = some { ctx := c, req := EReq.rmw a l ord f, obs := o, pre := pre, post := post } →
        ρ.ev i = some e →
          AtomicLeaf ks l ∧ ¬ZeroAtomic ks l →
            (∀ (v : Nat), G.valR e = some v → v = o.val) ∧ ∀ (v : Nat), G.valW e = some v → v = f o.val
```

Axiomes : `propext`, `Quot.sound`.

**`cas_values`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 314 à 350. Texte source, preuve exclue :

```lean
/-- **C34.2, C39; B1.4.7**: the two branches of a compare-and-exchange. Under the correspondence
of values, the event of a failure branch that designates a unit has no write component, hence,
under conjunct 2 of `EventConsistent`, is related by `mo` to no event; the value written by the
event of a success branch is the replacement. In both, the value read is the observation.
Fragment: a compare-and-exchange on an `Atomic` leaf of nonzero size. -/
theorem cas_values {steps : List (OpStep ks K)} {ρ : StepEvents E}
    (hvc : ValueCorr ks steps G ρ) {i c a l : Nat} {su fa : MemOrder} {ex rep : Nat}
    {o : EObs ks K (.cas a l su fa ex rep)} {pre post : EState} {e : E}
    (hi : steps[i]? = some ⟨c, .cas a l su fa ex rep, o, pre, post⟩) (he : ρ.ev i = some e)
    (hu : AtomicLeaf ks l ∧ ¬ ZeroAtomic ks l) :
    (∀ v, G.valR e = some v → v = o.1.1) ∧
    (o.1.2 = true → ∀ v, G.valW e = some v → v = rep) ∧
    (o.1.2 = false → G.valW e = none ∧
      ∀ u, G.unitOf e = some u → ¬ G.Writes e ∧ (G.MoTotal → ∀ x, ¬ G.mo e x ∧ ¬ G.mo x e)) :=
```

Sortie de `#check @Ern.ControlFlow.cas_values` :

```text
@cas_values : ∀ {ks : KShared} {K : TyContract} {E U S : Type} {G : Graph E Nat U Nat S} {steps : List (OpStep ks K)}
  {ρ : StepEvents E},
  ValueCorr ks steps G ρ →
    ∀ {i c a l : Nat} {su fa : MemOrder} {ex rep : Nat} {o : EObs ks K (EReq.cas a l su fa ex rep)} {pre post : EState}
      {e : E},
      steps[i]? = some { ctx := c, req := EReq.cas a l su fa ex rep, obs := o, pre := pre, post := post } →
        ρ.ev i = some e →
          AtomicLeaf ks l ∧ ¬ZeroAtomic ks l →
            (∀ (v : Nat), G.valR e = some v → v = o.val.fst) ∧
              (o.val.snd = true → ∀ (v : Nat), G.valW e = some v → v = rep) ∧
                (o.val.snd = false →
                  G.valW e = none ∧
                    ∀ (u : U), G.unitOf e = some u → ¬G.Writes e ∧ (G.MoTotal → ∀ (x : E), ¬G.mo e x ∧ ¬G.mo x e))
```

Axiomes : `propext`, `Quot.sound`.


#### A52 — cas 7, écritures croisées

- Source : B1.4.1.4 ; C28, C31, C34, C40.
- Attendu : témoin, et énoncé décidé sur les ordres ; `SafeConcurrentTrace` à éprouver.
- Obtenu : **témoin** ; **énoncé décidé** ; `SafeConcurrentTrace` **prouvée**, sans course.
- Nature : exécution concrète ; `no_total_order` est un énoncé d'arithmétique sur quatre
  positions.

Le programme : deux unités `x` (feuille 1) et `y` (feuille 2) ; le contexte 1 écrit `x = 1` puis
`y = 2`, le contexte 2 écrit `y = 1` puis `x = 2`, en `relaxed` ; le créateur rejoint les deux
puis lit `x`, puis `y`. Le graphe est `EventConsistent`, de passé causal fini ; il satisfait
`Corresponds`, `StepOrders`, `UnitLeaf`, `ValueCorr` et la couverture ; le créateur observe
`x = 1` et `y = 1`.

**`witness_crossed_writes`** — `formal/Ern/ControlFlow/GraphWitnesses.lean`, lignes 266 à 290 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_crossed_writes` :

```text
witness_crossed_writes : EExecution (noRealFail (gI ty0 GW7.T GW7.D))
    (evalResultB kAtomic mutexLayout (gK ty0) GW7.T GW7.D) TrapPolicy.localStop atomicStatics bV0 GW7.prog GW7.tr
    GW7.fin GW7.G.toGraph GW7.K ∧
  StepOrders kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph GW7.K ∧
    UnitLeaf kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph GW7.K ∧
      ValueCorr kAtomic GW7.steps GW7.G.toGraph GW7.K ∧
        StepCovered kAtomic GW7.steps GW7.G.toGraph GW7.K GW7.init ∧
          ObsCovered kAtomic GW7.steps GW7.G.toGraph GW7.K ∧
            WriteCovered kAtomic GW7.steps GW7.G.toGraph GW7.K ∧ GW7.fin.envAt 0 2 = some 1 ∧ GW7.fin.envAt 0 3 = some 1
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`no_total_order`** — `formal/Ern/ControlFlow/GraphWitnesses.lean`, lignes 292 à 297. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4; C28**: no total order of the four writes that is compatible with `po` (`x = 1`
before `y = 2`, `y = 1` before `x = 2`) has `x = 1` and `y = 1` for last writes of their units.
The positions are those of `x = 1`, `y = 2`, `y = 1`, `x = 2` in the order. -/
theorem no_total_order (x1 y2 y1 x2 : Nat) (h1 : x1 < y2) (h2 : y1 < x2) :
    ¬ (x2 < x1 ∧ y2 < y1) :=
```

Sortie de `#check @Ern.ControlFlow.no_total_order` :

```text
no_total_order : ∀ (x1 y2 y1 x2 : Nat), x1 < y2 → y1 < x2 → ¬(x2 < x1 ∧ y2 < y1)
```

Axiomes : `propext`, `Quot.sound`.


Cette exécution est une `SafeConcurrentTrace` ; Q1 à Q4 et la condition sur les feuilles de
contrôleur tiennent ; aucune paire d'événements n'est en course. Une trace sûre et sans course a
donc des observations qu'aucun ordre total de ses quatre écritures, compatible avec `po`, ne donne
comme dernières écritures de leurs unités.

**`witness_crossed_safe`** — `formal/Ern/ControlFlow/GraphWitnessesSafe.lean`, lignes 124 à 161 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_crossed_safe` :

```text
@witness_crossed_safe : ∀ {pm : ProviderMeta},
  SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph GW7.K GW7.dat ∧
    CorrQ1 GW7.G.toGraph (eprojLabels GW7.tr) GW7.K GW7.dat ∧
      CorrQ2 kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph GW7.K GW7.dat ∧
        CorrQ3 GW7.dat ∧
          CorrQ4 kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.K ∧
            CtlAtomic kAtomic mutexLayout GW7.σ (eprojLabels GW7.tr) ∧ ∀ (a b : Fin 20), ¬GW7.G.toGraph.Race a b
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A53 — cas 2, deux écrivains d'une unité

- Source : C31, C34, C42 ; B1.4.7.
- Attendu : témoin, deux exécutions ; sous `ValueCorr`, une même trace enrichie n'admet pas deux
  valeurs lues.
- Obtenu : **témoin** ; la phrase générale **prouvée**.
- Nature : exécutions concrètes ; `valueCorr_read_unique` est d'instance, pour deux graphes
  quelconques.

Les deux exécutions ont le même programme, le même ordonnancement des contextes et la même
projection ; elles diffèrent par l'observation de la lecture finale et par `mo`. Dans les deux le
dernier pas d'écriture de la trace est celui du contexte 2, de valeur 1 ; dans l'une la lecture
lit l'écriture du contexte 1, de valeur 0, dernière pour `mo`.

**`witness_two_writers`** — `formal/Ern/ControlFlow/GraphWitnesses.lean`, lignes 121 à 150 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_two_writers` :

```text
witness_two_writers : ∀ (b : Bool),
  EExecution (noRealFail (gI bTy GW1.T GW1.D)) (evalResultB kAtomic mutexLayout (gK bTy) GW1.T GW1.D)
      TrapPolicy.localStop atomicStatics bV0 GW1.prog (GW1.tr b) (GW1.fin b) (GW1.G b).toGraph GW1.K ∧
    StepOrders kAtomic mutexLayout refOrders (GW1.σ b) (eprojLabels (GW1.tr b)) (GW1.G b).toGraph GW1.K ∧
      UnitLeaf kAtomic mutexLayout refOrders (GW1.σ b) (eprojLabels (GW1.tr b)) (GW1.G b).toGraph GW1.K ∧
        ValueCorr kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K ∧
          StepCovered kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K GW1.init ∧
            ObsCovered kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K ∧
              WriteCovered kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K ∧
                (GW1.fin b).envAt 0 2 = some (if b = true then 1 else 0)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_two_writers_same`** — `formal/Ern/ControlFlow/GraphWitnesses.lean`, lignes 152 à 168 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_two_writers_same` :

```text
witness_two_writers_same : eprojLabels (GW1.tr true) = eprojLabels (GW1.tr false) ∧
  List.map (fun x => x.ctx) (GW1.sched true) = List.map (fun x => x.ctx) (GW1.sched false) ∧
    ((GW1.steps false)[6]?.bind fun x => x.req.written x.obs 1) = some 1 ∧
      (∀ (m : Nat),
          m < (GW1.steps false).length → 6 < m → ((GW1.steps false)[m]?.bind fun x => x.req.written x.obs 1) = none) ∧
        (GW1.G false).toGraph.rf 7 15 ∧
          (GW1.G false).toGraph.valW 7 = some 0 ∧
            (GW1.G false).toGraph.mo 10 7 ∧ (GW1.G true).toGraph.mo 7 10 ∧ (GW1.G true).toGraph.rf 10 15
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`valueCorr_read_unique`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 282 à 290. Texte source, preuve exclue :

```lean
/-- **C31, C34.1; B1.4.7**: an enriched trace carries its observations. Under the correspondence
of values, two graphs give the same value to the read component of the event of a step. -/
theorem valueCorr_read_unique {E E' U' S' : Type} {steps : List (OpStep ks K)}
    {G : Events.Graph E Nat U Nat S} {G' : Events.Graph E' Nat U' Nat S'} {ρ : StepEvents E}
    {ρ' : StepEvents E'} (h : ValueCorr ks steps G ρ) (h' : ValueCorr ks steps G' ρ') {i l : Nat}
    {x : OpStep ks K} {e : E} {e' : E'} {v v' : Nat} (hx : steps[i]? = some x)
    (he : ρ.ev i = some e) (he' : ρ'.ev i = some e') (hu : x.req.units ks = [l])
    (hv : G.valR e = some v) (hv' : G'.valR e' = some v') : v = v' :=
```

Sortie de `#check @Ern.ControlFlow.valueCorr_read_unique` :

```text
@valueCorr_read_unique : ∀ {ks : KShared} {K : TyContract} {U S E E' U' S' : Type} {steps : List (OpStep ks K)}
  {G : Graph E Nat U Nat S} {G' : Graph E' Nat U' Nat S'} {ρ : StepEvents E} {ρ' : StepEvents E'},
  ValueCorr ks steps G ρ →
    ValueCorr ks steps G' ρ' →
      ∀ {i l : Nat} {x : OpStep ks K} {e : E} {e' : E'} {v v' : Nat},
        steps[i]? = some x →
          ρ.ev i = some e →
            ρ'.ev i = some e' → EReq.units ks x.req = [l] → G.valR e = some v → G'.valR e' = some v' → v = v'
```

Axiomes : `propext`, `Quot.sound`.


#### A54 — source ordinaire

- Source : B1.4.7.
- Attendu : à éprouver ; existence et unicité prouvées, ou la décomposition nécessaire expliquée.
- Obtenu : **prouvé pour une partie, réfuté pour l'autre**. Prouvé : le pas qui fixe `V(l)` avant
  `j` existe ou non, est unique, et le contenu lu est celui qu'il a fixé, ou celui de l'état
  initial. Réfuté : sous `H-ord` tel qu'écrit, ce pas n'est pas maximal pour `≺`.
- Nature : instance, effet `storeD`, toute chaîne, tout graphe ; exécution concrète pour le
  contre-exemple.

Ce qui est prouvé :

**`read_source`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 425 à 439. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: the content of a leaf of the domain before step `j` is the content it had after
the last step before `j` that fixes it, and the leaf is in the domain after that step. Fragment:
every chain of the enriched instance with the deferred effect of the fragment, every type
contracts. -/
theorem read_source {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L T (storeD ks resid) st₀ steps) {j k l : Nat} {x y : OpStep ks K}
    (hj : steps[j]? = some x) (hd : VDom ks x.pre.1.1 l) (hlast : LastFix ks steps l k j)
    (hk : steps[k]? = some y) : VDom ks y.post.1.1 l ∧ x.pre.2 l = y.post.2 l :=
```

Sortie de `#check @Ern.ControlFlow.read_source` :

```text
@read_source : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {resid : Nat → Nat → Nat}
  {st₀ : EState} {steps : List (OpStep ks K)},
  Chain L T (storeD ks resid) st₀ steps →
    ∀ {j k l : Nat} {x y : OpStep ks K},
      steps[j]? = some x →
        VDom ks x.pre.fst.fst l →
          LastFix ks steps l k j → steps[k]? = some y → VDom ks y.post.fst.fst l ∧ x.pre.snd l = y.post.snd l
```

Axiomes : `propext`, `Quot.sound`.

**`read_initial`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 441 à 453. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: the content of a leaf of the domain before step `j`, when no step before `j`
fixes it, is its content in the initial state of the chain. -/
theorem read_initial {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L T (storeD ks resid) st₀ steps) {j l : Nat} {x : OpStep ks K}
    (hj : steps[j]? = some x) (hd : VDom ks x.pre.1.1 l)
    (hno : ∀ m z, m < j → steps[m]? = some z → ¬ z.Fixes ks l) :
    VDom ks st₀.1.1 l ∧ x.pre.2 l = st₀.2 l :=
```

Sortie de `#check @Ern.ControlFlow.read_initial` :

```text
@read_initial : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {resid : Nat → Nat → Nat}
  {st₀ : EState} {steps : List (OpStep ks K)},
  Chain L T (storeD ks resid) st₀ steps →
    ∀ {j l : Nat} {x : OpStep ks K},
      steps[j]? = some x →
        VDom ks x.pre.fst.fst l →
          (∀ (m : Nat) (z : OpStep ks K), m < j → steps[m]? = some z → ¬OpStep.Fixes ks z l) →
            VDom ks st₀.fst.fst l ∧ x.pre.snd l = st₀.snd l
```

Axiomes : `propext`, `Quot.sound`.

**`lastFix_cases`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 455 à 480. Texte source, preuve exclue :

```lean
/-- Before step `j`, either a last step fixes the content of leaf `l`, or none does. -/
theorem lastFix_cases (steps : List (OpStep ks K)) (l : Nat) :
    ∀ j, (∃ k, LastFix ks steps l k j) ∨
      ∀ m z, m < j → steps[m]? = some z → ¬ z.Fixes ks l
```

Sortie de `#check @Ern.ControlFlow.lastFix_cases` :

```text
@lastFix_cases : ∀ {ks : KShared} {K : TyContract} (steps : List (OpStep ks K)) (l j : Nat),
  (∃ k, LastFix ks steps l k j) ∨ ∀ (m : Nat) (z : OpStep ks K), m < j → steps[m]? = some z → ¬OpStep.Fixes ks z l
```

Axiomes : `propext`, `Quot.sound`.

**`lastFix_unique`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 353 à 361. Texte source, preuve exclue :

```lean
/-- The last step that fixes the content of a leaf before a step is unique. -/
theorem lastFix_unique {steps : List (OpStep ks K)} {l k k' j : Nat}
    (h : LastFix ks steps l k j) (h' : LastFix ks steps l k' j) : k = k' :=
```

Sortie de `#check @Ern.ControlFlow.lastFix_unique` :

```text
@lastFix_unique : ∀ {ks : KShared} {K : TyContract} {steps : List (OpStep ks K)} {l k k' j : Nat},
  LastFix ks steps l k j → LastFix ks steps l k' j → k = k'
```

Axiomes : `propext`, `Quot.sound`.

**`ordinary_source`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 482 à 498. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: the ordinary source. Under the premise `OrdAt` at step `j`, the content of the
logical store that step `j` reads for leaf `l` is the content fixed by the last step before `j`
that fixes it, which precedes `j` in the order of steps; or no step before `j` fixes it, and it
is the content of the initial state. Fragment: every chain of the enriched instance with the
deferred effect of the fragment, every graph. -/
theorem ordinary_source {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
    {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L T (storeD ks resid) st₀ steps) {j l : Nat} {x : OpStep ks K}
    (hord : OrdAt ks steps G ρ j) (hj : steps[j]? = some x) (hr : x.ReadsV ks l) :
    (∃ k y, LastFix ks steps l k j ∧ steps[k]? = some y ∧ VDom ks y.post.1.1 l ∧
      x.pre.2 l = y.post.2 l ∧ StepPrec G ρ k j) ∨
    ((∀ m z, m < j → steps[m]? = some z → ¬ z.Fixes ks l) ∧ x.pre.2 l = st₀.2 l) :=
```

Sortie de `#check @Ern.ControlFlow.ordinary_source` :

```text
@ordinary_source : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {E U V S : Type}
  {G : Graph E Nat U V S} {ρ : StepEvents E} {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)},
  Chain L T (storeD ks resid) st₀ steps →
    ∀ {j l : Nat} {x : OpStep ks K},
      OrdAt ks steps G ρ j →
        steps[j]? = some x →
          OpStep.ReadsV ks x l →
            (∃ k y,
                LastFix ks steps l k j ∧
                  steps[k]? = some y ∧ VDom ks y.post.fst.fst l ∧ x.pre.snd l = y.post.snd l ∧ StepPrec G ρ k j) ∨
              (∀ (m : Nat) (z : OpStep ks K), m < j → steps[m]? = some z → ¬OpStep.Fixes ks z l) ∧
                x.pre.snd l = st₀.snd l
```

Axiomes : `propext`, `Quot.sound`.


Le contre-exemple est `witness_trace_order` (cas 11, sous A55). `H-ord` y vaut : le dernier pas de
la trace qui fixe la feuille 3 avant la lecture est le pas 7, et `hb` le relie à la lecture. Mais
le pas 5, qui fixe la même feuille, est après le pas 7 pour `≺` et avant la lecture : le pas 7
n'est pas maximal. `H-ord` relie le *dernier pas de la trace* au lecteur ; il ne dit rien des
autres pas qui fixent la feuille.

La décomposition nécessaire. La maximalité demande que `≺` raffine l'ordre de la trace entre les
pas qui fixent la feuille et vers le lecteur (`href`) ; l'unicité du maximal demande en plus que
ces pas soient deux à deux ordonnés avec le dernier (`hcmp`). Aucune de ces deux prémisses ne suit
de la correspondance de la référence.

**`source_maximal`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 500 à 510. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: maximality of the ordinary source. When the order of steps refines the order of
the trace between the steps that fix the content of `l` and towards step `j`, no step that fixes
it lies between the last such step before `j` and `j` in the order of steps. The premise does not
follow from the correspondence of the reference. -/
theorem source_maximal {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
    {steps : List (OpStep ks K)} {l k j : Nat} (hlast : LastFix ks steps l k j)
    (href : ∀ m z, steps[m]? = some z → z.Fixes ks l →
      (StepPrec G ρ k m → k < m) ∧ (StepPrec G ρ m j → m < j))
    {m : Nat} {z : OpStep ks K} (hm : steps[m]? = some z) (hz : z.Fixes ks l)
    (h1 : StepPrec G ρ k m) : ¬ StepPrec G ρ m j :=
```

Sortie de `#check @Ern.ControlFlow.source_maximal` :

```text
@source_maximal : ∀ {ks : KShared} {K : TyContract} {E U V S : Type} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (OpStep ks K)} {l k j : Nat},
  LastFix ks steps l k j →
    (∀ (m : Nat) (z : OpStep ks K),
        steps[m]? = some z → OpStep.Fixes ks z l → (StepPrec G ρ k m → k < m) ∧ (StepPrec G ρ m j → m < j)) →
      ∀ {m : Nat} {z : OpStep ks K}, steps[m]? = some z → OpStep.Fixes ks z l → StepPrec G ρ k m → ¬StepPrec G ρ m j
```

Axiomes : `propext`, `Quot.sound`.

**`source_unique`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 512 à 531. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: uniqueness of the ordinary source. When, moreover, the last step `k` that fixes
the content of `l` before `j` precedes `j` and every other step that fixes it is ordered with
`k`, `k` is the only step that fixes it, precedes `j` and is maximal for that. Without an order
between two such steps, two maximal ones may exist. -/
theorem source_unique {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
    {steps : List (OpStep ks K)} {l k j : Nat} (hlast : LastFix ks steps l k j)
    (hkj : StepPrec G ρ k j)
    (href : ∀ m z, steps[m]? = some z → z.Fixes ks l →
      (StepPrec G ρ k m → k < m) ∧ (StepPrec G ρ m j → m < j))
    (hcmp : ∀ m z, steps[m]? = some z → z.Fixes ks l → m ≠ k →
      StepPrec G ρ m k ∨ StepPrec G ρ k m)
    {m : Nat} {z : OpStep ks K} (hm : steps[m]? = some z) (hz : z.Fixes ks l)
    (hmj : StepPrec G ρ m j)
    (hmax : ∀ m' z', steps[m']? = some z' → z'.Fixes ks l → StepPrec G ρ m m' →
      ¬ StepPrec G ρ m' j) : m = k :=
```

Sortie de `#check @Ern.ControlFlow.source_unique` :

```text
@source_unique : ∀ {ks : KShared} {K : TyContract} {E U V S : Type} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (OpStep ks K)} {l k j : Nat},
  LastFix ks steps l k j →
    StepPrec G ρ k j →
      (∀ (m : Nat) (z : OpStep ks K),
          steps[m]? = some z → OpStep.Fixes ks z l → (StepPrec G ρ k m → k < m) ∧ (StepPrec G ρ m j → m < j)) →
        (∀ (m : Nat) (z : OpStep ks K),
            steps[m]? = some z → OpStep.Fixes ks z l → m ≠ k → StepPrec G ρ m k ∨ StepPrec G ρ k m) →
          ∀ {m : Nat} {z : OpStep ks K},
            steps[m]? = some z →
              OpStep.Fixes ks z l →
                StepPrec G ρ m j →
                  (∀ (m' : Nat) (z' : OpStep ks K),
                      steps[m']? = some z' → OpStep.Fixes ks z' l → StepPrec G ρ m m' → ¬StepPrec G ρ m' j) →
                    m = k
```

Axiomes : `propext`, `Quot.sound`.


#### A55 — cas 11, `V` suit l'ordre de la trace

- Source : B1.4.1.4 ; C51.2(d) ; B1.4.5.
- Attendu : témoin sans `H-ord` ; jumeau à trace réordonnée.
- Obtenu : **témoin et jumeau**. Le témoin est plus fort que demandé : `H-ord` y vaut.
- Nature : exécutions concrètes.

La feuille 3 est `Synchronized` ; l'unité de la feuille 1 sert de drapeau. Le contexte 1 écrit 10
dans la feuille 3 par un `store` partagé sans annotation d'ordre, puis le drapeau en `release` ;
le contexte 2 lit le drapeau en `acquire`, puis écrit 20 dans la feuille 3 ; le créateur rejoint
les deux et lit la feuille 3. Le protocole ordonne donc le contexte 1 avant le contexte 2 dans le
graphe. Dans la trace du témoin le contexte 2 passe le premier : sa lecture du drapeau observe la
valeur d'un `store` placé après elle dans la trace. La lecture finale rend 10, contenu du dernier
pas de la trace, alors que la modification maximale pour `≺` a écrit 20.

**`witness_trace_order`** — `formal/Ern/ControlFlow/GraphWitnessesOrder.lean`, lignes 99 à 156 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_trace_order` :

```text
witness_trace_order : EExecution (noRealFail (gI ty0 GW11.T GW11.D))
    (evalResultB kAtomic mutexLayout (gK ty0) GW11.T GW11.D) TrapPolicy.localStop atomicStatics bV0 GW11.prog
    (GW11.tr true) (GW11.fin true) GW11.G.toGraph (GW11.K true) ∧
  ValueCorr kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) ∧
    StepCovered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) GW11.init ∧
      ObsCovered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) ∧
        WriteCovered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) ∧
          (GW11.fin true).envAt 0 2 = some 10 ∧
            fixesAt kAtomic (GW11.steps true) 3 5 = true ∧
              fixesAt kAtomic (GW11.steps true) 3 7 = true ∧
                ((GW11.steps true)[5]?.bind fun x => x.req.written x.obs 3) = some 20 ∧
                  ((GW11.steps true)[7]?.bind fun x => x.req.written x.obs 3) = some 10 ∧
                    StepPrec GW11.G.toGraph (GW11.K true) 7 5 ∧
                      StepPrec GW11.G.toGraph (GW11.K true) 5 12 ∧
                        TraceOrdered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Jumeau : même programme, même graphe, trace dans l'ordre du graphe. La lecture rend 20 et les
deux ordres coïncident.

**`witness_trace_order_twin`** — `formal/Ern/ControlFlow/GraphWitnessesOrder.lean`, lignes 158 à 181 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_trace_order_twin` :

```text
witness_trace_order_twin : EExecution (noRealFail (gI ty0 GW11.T GW11.D))
    (evalResultB kAtomic mutexLayout (gK ty0) GW11.T GW11.D) TrapPolicy.localStop atomicStatics bV0 GW11.prog
    (GW11.tr false) (GW11.fin false) GW11.G.toGraph (GW11.K false) ∧
  ValueCorr kAtomic (GW11.steps false) GW11.G.toGraph (GW11.K false) ∧
    StepCovered kAtomic (GW11.steps false) GW11.G.toGraph (GW11.K false) GW11.init ∧
      (GW11.fin false).envAt 0 2 = some 20 ∧
        fixesAt kAtomic (GW11.steps false) 3 4 = true ∧
          fixesAt kAtomic (GW11.steps false) 3 8 = true ∧
            ((GW11.steps false)[8]?.bind fun x => x.req.written x.obs 3) = some 20 ∧
              StepPrec GW11.G.toGraph (GW11.K false) 4 8 ∧
                StepPrec GW11.G.toGraph (GW11.K false) 8 12 ∧ LastFix kAtomic (GW11.steps false) 3 8 12
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A56 — feuille `Atomic` de taille nulle

- Source : C38 ; B1.4.5.
- Attendu : à éprouver.
- Obtenu : **prouvé** pour un type à une seule valeur valide ; **témoin** dans la machine brute.
- Nature : instance pour `read_obs_determined` ; exécutions concrètes pour le témoin.

La feuille n'a pas d'unité, donc ni `rf` ni `mo`. Si son type a une seule valeur valide,
l'observation typée est déterminée. Dans la machine brute, la lecture de la feuille 6 observe 0 ou
1 ; le même graphe, avec la même correspondance, donne une exécution dans les deux cas : rien du
graphe ne contraint l'observation.

**`read_obs_determined`** — `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`, lignes 316 à 326. Texte source, preuve exclue :

```lean
/-- **C38; B1.4.5**: on a leaf whose type has a single valid value, the typed observation of an
ordinary read is determined: two observations of the request agree on the leaf. -/
theorem read_obs_determined {ks : KShared} {K : TyContract} {a : Nat} {ls : List Nat} {l : Nat}
    (h1 : ∀ v v', K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) v' → v = v')
    (o o' : EObs ks K (.kernel (.read a ls) ())) :
    EReq.obsAt (.kernel (.read a ls) ()) o l = EReq.obsAt (.kernel (.read a ls) ()) o' l :=
```

Sortie de `#check @Ern.ControlFlow.read_obs_determined` :

```text
@read_obs_determined : ∀ {ks : KShared} {K : TyContract} {a : Nat} {ls : List Nat} {l : Nat},
  (∀ (v v' : Nat), K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) v' → v = v') →
    ∀ (o o' : EObs ks K (EReq.kernel (KernelOp.read a ls) ())),
      (EReq.kernel (KernelOp.read a ls) ()).obsAt o l = (EReq.kernel (KernelOp.read a ls) ()).obsAt o' l
```

Axiomes : `propext`, `Quot.sound`.


**`witness_zero_size`** — `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`, lignes 360 à 381 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_zero_size` :

```text
witness_zero_size : ∀ (b : Bool),
  GWitness ty0 GW56.T GW56.D bV0 GW56.prog (GW56.sched b) GW56.G GW56.K GW56.init ∧
    ((GW56.steps b)[0]?.bind fun x => x.req.obsAt x.obs 6) = some (if b = true then 1 else 0) ∧
      ∀ (x : OpStep kAtomic (gK ty0)), x ∈ GW56.steps b → EReq.units kAtomic x.req = []
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A57 — les conditions de la référence ne portent pas les valeurs

- Source : B1.4.5, B1.4.7.
- Attendu : témoin.
- Obtenu : **témoin**.
- Nature : exécution concrète, deux graphes pour une trace.

**`witness_values_not_carried`** — `formal/Ern/ControlFlow/GraphWitnesses.lean`, lignes 170 à 191 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_values_not_carried` :

```text
witness_values_not_carried : EExecution (noRealFail (gI bTy GW1.T GW1.D))
    (evalResultB kAtomic mutexLayout (gK bTy) GW1.T GW1.D) TrapPolicy.localStop atomicStatics bV0 GW1.prog (GW1.tr true)
    (GW1.fin true) (GW1.G false).toGraph GW1.K ∧
  StepOrders kAtomic mutexLayout refOrders (GW1.σ true) (eprojLabels (GW1.tr true)) (GW1.G false).toGraph GW1.K ∧
    UnitLeaf kAtomic mutexLayout refOrders (GW1.σ true) (eprojLabels (GW1.tr true)) (GW1.G false).toGraph GW1.K ∧
      ¬ValueCorr kAtomic (GW1.steps true) (GW1.G false).toGraph GW1.K ∧
        ValueCorr kAtomic (GW1.steps true) (GW1.G true).toGraph GW1.K
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### Transfert `Atomic` vers `Atomic` (cas 15)

Non construit. La conservation de la valeur entre l'événement de la source et celui de la
destination demande deux événements pour un pas ; `StepEvents` en donne un au plus. `OneUnit`
exclut ce pas des énoncés de cette section.

### J2-T06 — représentabilité

#### A58 — lemme de réorganisation

- Source : B1.4.1.4.
- Attendu : prouvé, générique.
- Obtenu : **prouvé**.
- Nature : générique, tout système de transitions étiqueté, toute relation de dépendance.

**`LRunOf`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 32 à 36. Déclaration entière :

```lean
/-- A finite execution of a labelled transition system, with its labels. -/
inductive LRunOf (step : σ → α → σ → Prop) : σ → List α → σ → Prop where
  | nil {s : σ} : LRunOf step s [] s
  | cons {s s₁ s₂ : σ} {a : α} {l : List α} :
      step s a s₁ → LRunOf step s₁ l s₂ → LRunOf step s (a :: l) s₂
```

Sortie de `#check @Ern.ControlFlow.LRunOf` :

```text
@LRunOf : {σ α : Type} → (σ → α → σ → Prop) → σ → List α → σ → Prop
```

**`Reord`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 38 à 44. Déclaration entière :

```lean
/-- `Reord dep l l'`: `l'` is a reordering of `l` that keeps the order of the dependent steps
(B1.4.1.4). The first step of `l'` is a step of `l` that depends on none of those that precede it
in `l`, and the rest of `l'` is such a reordering of the rest of `l`. -/
inductive Reord (dep : α → α → Prop) : List α → List α → Prop where
  | nil : Reord dep [] []
  | pick {xs ys l' : List α} {a : α} :
      (∀ x ∈ xs, ¬ dep x a) → Reord dep (xs ++ ys) l' → Reord dep (xs ++ a :: ys) (a :: l')
```

Sortie de `#check @Ern.ControlFlow.Reord` :

```text
@Reord : {α : Type} → (α → α → Prop) → List α → List α → Prop
```

**`reorder_run`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 78 à 91. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4**: the reordering lemma, for every labelled transition system. If two adjacent
steps that the dependency does not relate commute in every state, every reordering of a finite
execution that keeps the order of the dependent steps is an execution with the same ends. -/
theorem reorder_run {step : σ → α → σ → Prop} {dep : α → α → Prop}
    (hcomm : ∀ s a b s₁ s₂, ¬ dep a b → step s a s₁ → step s₁ b s₂ →
      ∃ s', step s b s' ∧ step s' a s₂)
    {l l' : List α} (hr : Reord dep l l') :
    ∀ {s s' : σ}, LRunOf step s l s' → LRunOf step s l' s' :=
```

Sortie de `#check @Ern.ControlFlow.reorder_run` :

```text
@reorder_run : ∀ {σ α : Type} {step : σ → α → σ → Prop} {dep : α → α → Prop},
  (∀ (s : σ) (a b : α) (s₁ s₂ : σ), ¬dep a b → step s a s₁ → step s₁ b s₂ → ∃ s', step s b s' ∧ step s' a s₂) →
    ∀ {l l' : List α}, Reord dep l l' → ∀ {s s' : σ}, LRunOf step s l s' → LRunOf step s l' s'
```

Axiomes : aucun.


#### A59 — commutation sur l'instance

- Source : B1.4.1.4 ; B1.1.7.
- Attendu : à éprouver ; la classe la plus large prouvée ; inventaire des paires qui ne commutent
  pas.
- Obtenu : **précisé** : prouvé pour une classe déclarée, étroite.
- Nature : instance pour `neutral_commute` et les deux lemmes de neutralité ; générique pour
  `estep_neutral_commute`.

La classe : deux pas d'opération consécutifs, de contextes distincts, qui conservent tous deux
l'état de l'instance et ne créent pas de contexte. Ils commutent à l'égalité : mêmes requêtes,
observations, résultats et configurations. La lecture ordinaire et `readShared` conservent l'état
(`read_neutral`, `readShared_neutral`). Une paire dont un pas change l'état n'est pas dans la
classe, même sur des feuilles disjointes : sa commutation n'est ni prouvée ni réfutée, sauf le cas
ci-dessous. `estep_neutral_commute` est énoncé sur `EStep`, sans la politique de trap.

**`neutral_commute`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 99 à 104. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4**: two steps that keep the enriched state commute, with the same states, stores and
observations. Fragment: every pair of requests and of contexts. -/
theorem neutral_commute {r₁ r₂ : EReq} {c₁ c₂ : Nat} {o₁ : EObs ks K r₁} {o₂ : EObs ks K r₂}
    {st : EState} (h₁ : EvalStep ks L K T D r₁ c₁ o₁ st st)
    (h₂ : EvalStep ks L K T D r₂ c₂ o₂ st st) :
    EvalStep ks L K T D r₂ c₂ o₂ st st ∧ EvalStep ks L K T D r₁ c₁ o₁ st st :=
```

Sortie de `#check @Ern.ControlFlow.neutral_commute` :

```text
@neutral_commute : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {r₁ r₂ : EReq} {c₁ c₂ : Nat} {o₁ : EObs ks K r₁} {o₂ : EObs ks K r₂} {st : EState},
  EvalStep ks L K T D r₁ c₁ o₁ st st →
    EvalStep ks L K T D r₂ c₂ o₂ st st → EvalStep ks L K T D r₂ c₂ o₂ st st ∧ EvalStep ks L K T D r₁ c₁ o₁ st st
```

Axiomes : `propext`, `Quot.sound`.

**`read_neutral`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 118 à 133. Texte source, preuve exclue :

```lean
/-- Spec 1 §66: a successful ordinary read keeps the enriched state. -/
theorem read_neutral {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : EObs ks K (.kernel (.read a ls) w)} {st st' : EState}
    (h : EvalStep ks L K T D (.kernel (.read a ls) w) c o st st') : st' = st :=
```

Sortie de `#check @Ern.ControlFlow.read_neutral` :

```text
@read_neutral : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {a c : Nat}
  {ls : List Nat} {w : KWritten (KernelOp.read a ls)} {o : EObs ks K (EReq.kernel (KernelOp.read a ls) w)}
  {st st' : EState}, EvalStep ks L K T D (EReq.kernel (KernelOp.read a ls) w) c o st st' → st' = st
```

Axiomes : `propext`, `Quot.sound`.

**`readShared_neutral`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 106 à 116. Texte source, preuve exclue :

```lean
/-- C37: a successful `readShared` keeps the enriched state. -/
theorem readShared_neutral {a l c : Nat} {ord : MemOrder} {o : EObs ks K (.readShared a l ord)}
    {st st' : EState} (h : EvalStep ks L K T D (.readShared a l ord) c o st st') : st' = st :=
```

Sortie de `#check @Ern.ControlFlow.readShared_neutral` :

```text
@readShared_neutral : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {a l c : Nat} {ord : MemOrder} {o : EObs ks K (EReq.readShared a l ord)} {st st' : EState},
  EvalStep ks L K T D (EReq.readShared a l ord) c o st st' → st' = st
```

Axiomes : `propext`, `Quot.sound`.

**`estep_neutral_commute`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 147 à 187. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4; B1.1.7**: two consecutive operation steps of distinct contexts that keep the state
of the instance and create no context commute: the same requests, observations, results and
configurations, in the other order. Fragment: every interface, every realization parameters and
result function. -/
theorem estep_neutral_commute {I : OpInterface} {P : RealParams I} {R : ResultFn I}
    {cfg cfg₁ cfg₂ : Config I} {c₁ c₂ : Nat} {r₁ r₂ : I.Req} {o₁ : I.Obs r₁} {o₂ : I.Obs r₂}
    {w₁ w₂ : Nat} (hne : c₁ ≠ c₂)
    (h₁ : EStep P R cfg (.op c₁ r₁ o₁ w₁) cfg₁) (h₂ : EStep P R cfg₁ (.op c₂ r₂ o₂ w₂) cfg₂)
    (hs₁ : cfg₁.st = cfg.st) (hs₂ : cfg₂.st = cfg.st)
    (hch₁ : ∀ th, cfg.thr c₁ = some th → th.child = none)
    (hch₂ : ∀ th, cfg.thr c₂ = some th → th.child = none) :
    ∃ cfg₁', EStep P R cfg (.op c₂ r₂ o₂ w₂) cfg₁' ∧ EStep P R cfg₁' (.op c₁ r₁ o₁ w₁) cfg₂ ∧
      cfg₁'.st = cfg.st :=
```

Sortie de `#check @Ern.ControlFlow.estep_neutral_commute` :

```text
@estep_neutral_commute : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg₁ cfg₂ : Config I}
  {c₁ c₂ : Nat} {r₁ r₂ : I.Req} {o₁ : I.Obs r₁} {o₂ : I.Obs r₂} {w₁ w₂ : Nat},
  c₁ ≠ c₂ →
    EStep P R cfg (StepLabel.op c₁ r₁ o₁ w₁) cfg₁ →
      EStep P R cfg₁ (StepLabel.op c₂ r₂ o₂ w₂) cfg₂ →
        cfg₁.st = cfg.st →
          cfg₂.st = cfg.st →
            (∀ (th : Thread I), cfg.thr c₁ = some th → th.child = none) →
              (∀ (th : Thread I), cfg.thr c₂ = some th → th.child = none) →
                ∃ cfg₁',
                  EStep P R cfg (StepLabel.op c₂ r₂ o₂ w₂) cfg₁' ∧
                    EStep P R cfg₁' (StepLabel.op c₁ r₁ o₁ w₁) cfg₂ ∧ cfg₁'.st = cfg.st
```

Axiomes : `propext`, `Quot.sound`.


Paire qui ne commute pas à l'égalité : deux `derive` de deux contextes, sur des feuilles
disjointes. L'identité que reçoit un contexte est 3 quand sa dérivation est la première de la
trace et 4 sinon ; les résultats et les états finaux dépendent de l'ordre.

**`witness_derive_order`** — `formal/Ern/ControlFlow/ReorderWitnesses.lean`, lignes 55 à 74 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_derive_order` :

```text
witness_derive_order : gOk ty0 WDerive.T WDerive.D bV0 WDerive.prog (WDerive.sched false) TrapPolicy.localStop = true ∧
  gOk ty0 WDerive.T WDerive.D bV0 WDerive.prog (WDerive.sched true) TrapPolicy.localStop = true ∧
    List.take 4 (eprojLabels (WDerive.tr false)) = List.take 4 (eprojLabels (WDerive.tr true)) ∧
      (eprojLabels (WDerive.tr false))[4]? = (eprojLabels (WDerive.tr true))[5]? ∧
        (eprojLabels (WDerive.tr false))[5]? = (eprojLabels (WDerive.tr true))[4]? ∧
          (eprojLabels (WDerive.tr false)).length = 6 ∧
            (eprojLabels (WDerive.tr true)).length = 6 ∧
              (WDerive.fin false).envAt 1 0 = some 3 ∧
                (WDerive.fin false).envAt 2 0 = some 4 ∧
                  (WDerive.fin true).envAt 1 0 = some 4 ∧
                    (WDerive.fin true).envAt 2 0 = some 3 ∧
                      Option.map (fun y => y.origin) (WDerive.fin false).st.fst.fst.A[3]? = some (some 1) ∧
                        Option.map (fun y => y.origin) (WDerive.fin true).st.fst.fst.A[3]? = some (some 2)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


L'inventaire complet est en section 7.

#### A60 — réorganisation d'une exécution

- Source : B1.4.1.4.
- Attendu : à éprouver sur ce fragment ; preuve sur un fragment déclaré, ou obstacle exact ; un
  contre-exemple légitime est rapporté.
- Obtenu : **non prouvé**. De plus l'énoncé, tel qu'écrit, a un **contre-exemple** : l'exécution
  de `witness_cycle_through_store`. L'exécution est prouvée ; son lien avec l'énoncé est un
  argument, donné ci-dessous, qui n'est pas un théorème du code commité.
- Nature : exécution concrète pour le contre-exemple ; argument pour ce qui la relie à l'énoncé.

**Le contre-exemple.** L'exécution de `witness_cycle_through_store` (A65 b) a huit pas
d'opération : les pas 0 à 3 du créateur (deux `derive`, la création du contexte 1, celle du
contexte 2), les pas 4 et 5 du contexte 1 (il lit `x`, il écrit `p`), les pas 6 et 7 du
contexte 2 (il lit `p`, il écrit `x`). Leurs événements sont 1, 2, 3, 5, 7, 8, 9, 10, et `hb` les
ordonne totalement : 1, 2, 3, 5 par `po` ; 5 vers 9 par la création du contexte 2 (`sw`) puis
`po` ; 9 vers 10 par `po` ; 10 vers 7 par `rf` et `sw`, du `release` vers l'`acquire` ; 7 vers 8
par `po`. L'ordre `≺` des pas est donc 0, 1, 2, 3, 6, 7, 4, 5.

L'hypothèse de A60 vaut : toute paire de pas, commutante ou non, est ordonnée par `≺`. Une seule
suite des pas d'opération étend `≺`, celle où le contexte 2 passe avant le contexte 1. Dans une
trace du programme de cet ordre, la lecture de `p` par le contexte 2 précède toute écriture de
`p` : elle rend le contenu initial, 0. Dans l'exécution donnée elle rend 1. Aucune trace du même
programme dont l'ordre étend `≺` n'a donc les mêmes résultats : la conclusion de A60 échoue.

Ce que le code commité établit : l'exécution, `StepPrec 6 5`, l'échec de `OrdAt` au pas 6,
l'observation 1 et les valeurs initiales 0 (`witness_cycle_through_store`) ; la trace du même
programme où le contexte 2 passe le premier, dont toutes les valeurs lues et écrites sont 0
(`witness_store_ordered`).

Ce qu'il n'établit pas :

- **la totalité de `≺` sur les huit pas.** Elle a été vérifiée par `decide +kernel` dans un
  fichier hors dépôt, non commité et hors de l'audit de la section 3 :

  ```lean
  import Ern
  open Ern.ControlFlow Ern.ConcurrencyModel

  example : (List.range 8).map (fun i => GW42.K.ev i) =
      [some 1, some 2, some 3, some 5, some 7, some 8, some 9, some 10] := by decide +kernel

  example : (([1, 2, 3, 5, 9, 10, 7, 8] : List (Fin 11)).zip
      ([2, 3, 5, 9, 10, 7, 8] : List (Fin 11))).all
        (fun p => decide ((GW42.G true 1).toGraph.HB p.1 p.2)) = true := by decide +kernel
  ```

  Chaque exemple est précédé de `set_option maxHeartbeats … in`. Le premier donne l'événement de
  chaque pas ; le second, la chaîne `hb` qui relie les huit événements dans l'ordre dit ;
- **le passage à toute trace du programme.** Dans l'ordre de `≺`, la lecture de `p` est le
  premier pas du contexte 2, après les quatre pas du créateur ; son résultat est le contenu de
  `V`, qu'aucun choix d'observation ne change. C'est un argument, non un théorème.

L'hypothèse de A60 demande qu'une paire non commutante soit ordonnée par `≺` ou par `po` ; elle ne
demande pas que cet ordre soit celui de la trace donnée. La paire (5, 6) est ordonnée par `≺`,
dans le sens inverse de la trace, et ses deux pas ne commutent pas : la réorganisation doit les
échanger, ce que `reorder_run` n'autorise pas. Avec l'hypothèse plus forte « `≺` ordonne toute
paire non commutante dans le sens de la trace », cette exécution sort du domaine ; c'est sur cet
énoncé-là que portent les obstacles suivants. Le contre-exemple n'est pas retiré du domaine de
l'énoncé tel qu'écrit.

**Obstacles à la preuve**, dans l'ordre où elle les rencontre :

1. **La classe de A59 est trop étroite.** `reorder_run` demande que deux pas adjacents non
   dépendants commutent. Seules les paires de pas neutres sont prouvées commutantes ; deux pas qui
   changent l'état sur des feuilles disjointes ne le sont pas, et deux dérivations ne commutent
   pas à l'égalité (`witness_derive_order`). Une relation de dépendance qui tiendrait compte des
   identités fraîches devrait ordonner toute paire de pas créateurs.
2. **Trier le long de `≺`.** Construire la trace réordonnée demande de décider `hb`, clôture
   transitive dans `Prop`. La référence la décide sur un graphe fini donné par listes
   (`instDecidableRelHB`) ; pour un graphe quelconque il faudrait une prémisse de décidabilité, ou
   le choix classique, que les règles de cette phase n'admettent pas directement.
3. **Le niveau du programme.** `estep_neutral_commute` porte sur `EStep`. Une trace du programme
   a aussi des pas de contrôle et une politique de trap, dont la commutation avec les pas
   d'opération des autres contextes n'est pas traitée.
4. **La réindexation de `ρ`.** Aucune opération ne transporte `StepEvents`, `Corresponds` et
   `ValueCorr` le long d'une permutation des pas.

Le même échange de deux pas qui ne commutent pas se voit sur le cas 11 : `witness_trace_order_twin`
est la trace de `witness_trace_order` réordonnée le long de `≺`, même programme, même graphe ; les
deux écritures de la feuille 3 y sont échangées, et la lecture finale ne rend pas le même contenu
(10 et 20). L'hypothèse de A60 n'a pas été vérifiée sur cette exécution.

#### A61 — cycle de regroupement

- Source : B1.4.1.4.
- Attendu : témoin relationnel, hors machine.
- Obtenu : **témoin**.
- Nature : graphe fini donné, hors machine.

**`GroupPrec`** — `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`, lignes 385 à 389. Déclaration entière :

```lean
/-- The order that a grouping of the events induces on the groups (B1.4.1.4; C33): two distinct
groups, an event of the first is before an event of the second in `hb`. -/
def GroupPrec {E U V S : Type} (G : Events.Graph E Nat U V S) (grp : E → Nat) (i j : Nat) :
    Prop :=
  i ≠ j ∧ ∃ a b, grp a = i ∧ grp b = j ∧ G.HB a b
```

Sortie de `#check @Ern.ControlFlow.GroupPrec` :

```text
@GroupPrec : {E U V S : Type} → Graph E Nat U V S → (E → Nat) → Nat → Nat → Prop
```


**`witness_grouping_cycle`** — `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`, lignes 414 à 430 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_grouping_cycle` :

```text
witness_grouping_cycle : GW61.G.toGraph.EventConsistent ∧
  GW61.G.toGraph.FiniteCausalPast ∧
    GW61.grp 0 = GW61.grp 3 ∧
      0 ≠ 3 ∧
        GroupPrec GW61.G.toGraph GW61.grp 0 1 ∧
          GroupPrec GW61.G.toGraph GW61.grp 1 2 ∧
            GroupPrec GW61.G.toGraph GW61.grp 2 0 ∧ Relation.TransGen (GroupPrec GW61.G.toGraph GW61.grp) 0 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A62 — partie causalement close

- Source : B1.4.1.4 ; B1.4.7.
- Attendu : à éprouver ; si l'obstacle est le renommage des identités fraîches, le rapporter avec
  son témoin et s'arrêter là.
- Obtenu : **non prouvé**. L'obstacle est le renommage des identités fraîches.
- Nature : —

Retirer d'une trace les pas hors du passé causal change les identités que reçoivent les pas
créateurs conservés : une identité est la prochaine libre dans l'ordre de la trace. Le témoin est
`witness_derive_order` : la même dérivation reçoit l'identité 3 ou 4 selon qu'une autre la
précède. La partie close, exécutée seule, n'est donc une pré-exécution du programme qu'à un
renommage des identités près, qui n'est pas défini ici. Arrêt sur cet énoncé, comme demandé.

### J2-T07 — couverture

#### A63 — propagation

- Source : B1.4.7 ; C34.1, C34.6.
- Attendu : prouvé, par récurrence bien fondée (`wf_causal`) ; toute prémisse de plus nommée, avec
  un témoin de sa nécessité.
- Obtenu : **précisé** : prouvé, par récurrence bien fondée sur le passé causal, avec sept
  prémisses de plus.
- Nature : instance, effet `storeD`, tout contrat `K` — donc la machine brute —, tout `T`, tout
  graphe ; `propagation` sur une chaîne de pas, `propagation_exec` sur une exécution.

`H-ord` n'est demandé que pour les pas dont l'événement est `e` ou dans son passé causal
(`Relation.TransGen G.PoSwRf d e`), comme l'énoncé l'écrit. `StepOrders` n'est pas une hypothèse :
la preuve ne s'en sert pas. `H-xfer` entre sous la forme `XferPhi`, que `xferPhi_of_typed` déduit
de `XferTyped` quand `Φ` est la validité.

**`propagate_core`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 363 à 446. Texte source, preuve exclue :

```lean
/-- The skeleton of the propagation (B1.4.7; C34.1, C34.6), by well-founded induction on the
causal past (`wf_causal`). `Rd` is the property of the contents of the logical store a step
reads; it is established by `hread` from the steps of the strict causal past. The observation of
a unit comes from its source `rf`, which is in the causal past (C34.1); the contents written come
from the local well-formedness and from the results of the earlier steps of the context, which
`po` puts in the causal past (C28). -/
theorem propagate_core {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
    {steps : List (OpStep ks K)} {Rd : OpStep ks K → Prop}
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hrd : ∀ i x l v, steps[i]? = some x → x.req.units ks = [l] →
      x.req.obsAt x.obs l = some v → ∃ e v', ρ.ev i = some e ∧ G.valR e = some v')
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : ∀ x ∈ steps, ∀ l v, l ∉ x.req.units ks → x.req.obsAt x.obs l = some v → Φ l v)
    (hiw : ∀ w d j x l v, init w = true → G.rf w d → ρ.ev j = some d → steps[j]? = some x →
      x.req.units ks = [l] → G.valW w = some v → Φ l v)
    (hlwf : LocalWF ks Φ steps) {Sset : E → Prop}
    (hS : ∀ d a, Sset d → G.PoSwRf a d → Sset a)
    (hread : ∀ j x d, steps[j]? = some x → ρ.ev j = some d → Sset d →
      (∀ i y a, steps[i]? = some y → ρ.ev i = some a → Relation.TransGen G.PoSwRf a d →
        y.ObsOK Φ ∧ Rd y ∧ y.WrOK Φ) → Rd x)
    (hRd : ∀ x, Rd x → x.ReadOK ks Φ)
    (hRd0 : ∀ i x, steps[i]? = some x → ρ.ev i = none → Rd x) :
    ∀ d, Sset d → ∀ j x, steps[j]? = some x → ρ.ev j = some d →
      x.ObsOK Φ ∧ Rd x ∧ x.WrOK Φ :=
```

Sortie de `#check @Ern.ControlFlow.propagate_core` :

```text
@propagate_core : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E U S : Type} {G : Graph E Nat U Nat S}
  {ρ : StepEvents E} {Φ : Nat → Nat → Prop} {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
  {steps : List (OpStep ks K)} {Rd : OpStep ks K → Prop},
  G.EventConsistent →
    G.FiniteCausalPast →
      Corresponds G σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) ρ →
        UnitLeaf ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) G ρ →
          ValueCorr ks steps G ρ →
            StepCovered ks steps G ρ init →
              (∀ (i : Nat) (x : OpStep ks K) (l v : Nat),
                  steps[i]? = some x →
                    EReq.units ks x.req = [l] →
                      x.req.obsAt x.obs l = some v → ∃ e v', ρ.ev i = some e ∧ G.valR e = some v') →
                (∀ (x : OpStep ks K), x ∈ steps → OneUnit ks x.req) →
                  (∀ (x : OpStep ks K), x ∈ steps → NoCtl x.req) →
                    (∀ (x : OpStep ks K),
                        x ∈ steps → ∀ (l v : Nat), ¬l ∈ EReq.units ks x.req → x.req.obsAt x.obs l = some v → Φ l v) →
                      (∀ (w d : E) (j : Nat) (x : OpStep ks K) (l v : Nat),
                          init w = true →
                            G.rf w d →
                              ρ.ev j = some d →
                                steps[j]? = some x → EReq.units ks x.req = [l] → G.valW w = some v → Φ l v) →
                        LocalWF ks Φ steps →
                          ∀ {Sset : E → Prop},
                            (∀ (d a : E), Sset d → G.PoSwRf a d → Sset a) →
                              (∀ (j : Nat) (x : OpStep ks K) (d : E),
                                  steps[j]? = some x →
                                    ρ.ev j = some d →
                                      Sset d →
                                        (∀ (i : Nat) (y : OpStep ks K) (a : E),
                                            steps[i]? = some y →
                                              ρ.ev i = some a →
                                                Relation.TransGen G.PoSwRf a d →
                                                  OpStep.ObsOK Φ y ∧ Rd y ∧ OpStep.WrOK Φ y) →
                                          Rd x) →
                                (∀ (x : OpStep ks K), Rd x → OpStep.ReadOK ks Φ x) →
                                  (∀ (i : Nat) (x : OpStep ks K), steps[i]? = some x → ρ.ev i = none → Rd x) →
                                    ∀ (d : E),
                                      Sset d →
                                        ∀ (j : Nat) (x : OpStep ks K),
                                          steps[j]? = some x →
                                            ρ.ev j = some d → OpStep.ObsOK Φ x ∧ Rd x ∧ OpStep.WrOK Φ x
```

Axiomes : `propext`, `Quot.sound`.

**`propagation`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 505 à 597. Texte source, preuve exclue :

```lean
/-- **B1.4.7; C34.1, C34.6**: the propagation along the causal past, on a chain of steps of the
enriched instance with the deferred effect of the fragment. Let `e` be an event. If `OrdAt` holds
for the steps whose event is in the causal past of `e`, `e` included, then every value observed,
read in the logical store, moved, or written by one of these steps satisfies `Φ`. Fragment:
every contract of values and every type contracts, hence the raw machine; requests with at most
one unit, none an operation of the reference mutex. -/
theorem propagation {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
    {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L T (storeD ks resid) st₀ steps)
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hoc : ObsCovered ks steps G ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOK ks Φ steps) (hiw : InitWritesOK ks Φ steps G ρ init)
    (hinit : ∀ l v, st₀.2 l = some v → Φ l v)
    (hxf : XferPhi Φ steps) (hres : ResidOK Φ resid steps) (hdom : StoreInDom ks steps)
    (hlwf : LocalWF ks Φ steps) (e : E)
    (hord : ∀ j d, ρ.ev j = some d → (d = e ∨ Relation.TransGen G.PoSwRf d e) →
      OrdAt ks steps G ρ j) :
    ∀ j x d, steps[j]? = some x → ρ.ev j = some d →
      (d = e ∨ Relation.TransGen G.PoSwRf d e) →
      x.ObsOK Φ ∧ (∀ l v, x.ReadsV ks l → x.pre.2 l = some v → Φ l v) ∧ x.WrOK Φ :=
```

Sortie de `#check @Ern.ControlFlow.propagation` :

```text
@propagation : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {E U S : Type}
  {G : Graph E Nat U Nat S} {ρ : StepEvents E} {Φ : Nat → Nat → Prop} {R₀ : CtlOrders} {σ : Nat → RefState}
  {init : E → Bool} {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)},
  Chain L T (storeD ks resid) st₀ steps →
    G.EventConsistent →
      G.FiniteCausalPast →
        Corresponds G σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) ρ →
          UnitLeaf ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) G ρ →
            ValueCorr ks steps G ρ →
              StepCovered ks steps G ρ init →
                ObsCovered ks steps G ρ →
                  (∀ (x : OpStep ks K), x ∈ steps → OneUnit ks x.req) →
                    (∀ (x : OpStep ks K), x ∈ steps → NoCtl x.req) →
                      NonUnitObsOK ks Φ steps →
                        InitWritesOK ks Φ steps G ρ init →
                          (∀ (l v : Nat), st₀.snd l = some v → Φ l v) →
                            XferPhi Φ steps →
                              ResidOK Φ resid steps →
                                StoreInDom ks steps →
                                  LocalWF ks Φ steps →
                                    ∀ (e : E),
                                      (∀ (j : Nat) (d : E),
                                          ρ.ev j = some d →
                                            d = e ∨ Relation.TransGen G.PoSwRf d e → OrdAt ks steps G ρ j) →
                                        ∀ (j : Nat) (x : OpStep ks K) (d : E),
                                          steps[j]? = some x →
                                            ρ.ev j = some d →
                                              d = e ∨ Relation.TransGen G.PoSwRf d e →
                                                OpStep.ObsOK Φ x ∧
                                                  (∀ (l v : Nat), OpStep.ReadsV ks x l → x.pre.snd l = some v → Φ l v) ∧
                                                    OpStep.WrOK Φ x
```

Axiomes : `propext`, `Quot.sound`.

**`propagation_exec`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 599 à 637. Texte source, preuve exclue :

```lean
/-- **B1.4.7; C34.1, C34.6**: the propagation on an execution of the enriched instance with the
deferred effect of the fragment, for a program that is locally well-formed for `Φ`. The raw
machine is the instance on the contract `rawK`. -/
theorem propagation_exec {R₀ : CtlOrders} {init : E → Bool} {resid : Nat → Nat → Nat}
    {P : RealParams (evalInterface ks L K T (storeD ks resid))}
    {R : ResultFn (evalInterface ks L K T (storeD ks resid))} {pol : TrapPolicy}
    {statics : Statics} {V₀ : VStore} {p : Prog (evalInterface ks L K T (storeD ks resid))}
    {tr : List (StepLabel (evalInterface ks L K T (storeD ks resid)) ×
      Config (evalInterface ks L K T (storeD ks resid)))}
    {cfg : Config (evalInterface ks L K T (storeD ks resid))}
    (hex : EExecution P R pol statics V₀ p tr cfg G ρ)
    (hul : UnitLeaf ks L R₀
      (eNamed (evalInit ks L K T (storeD ks resid) statics V₀ p).st
        (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
      (eprojLabels tr) G ρ)
    (hvc : ValueCorr ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ)
    (hcov : StepCovered ks
      (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ init)
    (hoc : ObsCovered ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ)
    (hone : ∀ x ∈ opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr,
      OneUnit ks x.req)
    (hnc : ∀ x ∈ opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr, NoCtl x.req)
    (hnon : NonUnitObsOK ks Φ (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
    (hiw : InitWritesOK ks Φ
      (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ init)
    (hinit : ∀ l v, V₀ l = some v → Φ l v)
    (hxf : XferPhi Φ (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
    (hres : ResidOK Φ resid (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
    (hdom : StoreInDom ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
    (hlwf : LocallyWF Φ P R pol statics V₀ p) (e : E)
    (hord : ∀ j d, ρ.ev j = some d → (d = e ∨ Relation.TransGen G.PoSwRf d e) →
      OrdAt ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ j) :
    ∀ j x d, (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr)[j]? = some x →
      ρ.ev j = some d → (d = e ∨ Relation.TransGen G.PoSwRf d e) →
      x.ObsOK Φ ∧ (∀ l v, x.ReadsV ks l → x.pre.2 l = some v → Φ l v) ∧ x.WrOK Φ :=
```

Sortie de `#check @Ern.ControlFlow.propagation_exec` :

```text
@propagation_exec : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {E U S : Type}
  {G : Graph E Nat U Nat S} {ρ : StepEvents E} {Φ : Nat → Nat → Prop} {R₀ : CtlOrders} {init : E → Bool}
  {resid : Nat → Nat → Nat} {P : RealParams (evalInterface ks L K T (storeD ks resid))}
  {R : ResultFn (evalInterface ks L K T (storeD ks resid))} {pol : TrapPolicy} {statics : Statics} {V₀ : VStore}
  {p : Prog (evalInterface ks L K T (storeD ks resid))}
  {tr : List (StepLabel (evalInterface ks L K T (storeD ks resid)) × Config (evalInterface ks L K T (storeD ks resid)))}
  {cfg : Config (evalInterface ks L K T (storeD ks resid))},
  EExecution P R pol statics V₀ p tr cfg G ρ →
    UnitLeaf ks L R₀
        (eNamed (evalInit ks L K T (storeD ks resid) statics V₀ p).st
          (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr))
        (eprojLabels tr) G ρ →
      ValueCorr ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ →
        StepCovered ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ init →
          ObsCovered ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ →
            (∀ (x : OpStep ks K),
                x ∈ opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr → OneUnit ks x.req) →
              (∀ (x : OpStep ks K),
                  x ∈ opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr → NoCtl x.req) →
                NonUnitObsOK ks Φ (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) →
                  InitWritesOK ks Φ (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ init →
                    (∀ (l v : Nat), V₀ l = some v → Φ l v) →
                      XferPhi Φ (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) →
                        ResidOK Φ resid (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) →
                          StoreInDom ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) →
                            LocallyWF Φ P R pol statics V₀ p →
                              ∀ (e : E),
                                (∀ (j : Nat) (d : E),
                                    ρ.ev j = some d →
                                      d = e ∨ Relation.TransGen G.PoSwRf d e →
                                        OrdAt ks (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr) G ρ
                                          j) →
                                  ∀ (j : Nat) (x : OpStep ks K) (d : E),
                                    (opSteps (evalInit ks L K T (storeD ks resid) statics V₀ p).st tr)[j]? = some x →
                                      ρ.ev j = some d →
                                        d = e ∨ Relation.TransGen G.PoSwRf d e →
                                          OpStep.ObsOK Φ x ∧
                                            (∀ (l v : Nat), OpStep.ReadsV ks x l → x.pre.snd l = some v → Φ l v) ∧
                                              OpStep.WrOK Φ x
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Les prémisses de plus, une par ligne :

| Prémisse | Pourquoi la preuve la demande | Témoin de nécessité |
|---|---|---|
| `NoCtl` | un accès de contrôleur du mutex de référence a un événement qui désigne une unité, et l'instance ne lui donne ni observation ni contenu écrit | pas de témoin |
| `ObsCovered` | la référence va de l'événement au pas ; l'observation d'un pas doit avoir un événement à composante de lecture pour avoir une source `rf` | pas de témoin ; se déduit hors RMW et CAS (`covered_of_unitLeaf`) |
| `NonUnitObsOK` | une feuille `Atomic` de taille nulle n'a pas de source `rf` : la satisfaction de `Φ` par son observation est prise en prémisse, ces feuilles ne sont pas exclues | `witness_zero_size` |
| `InitWritesOK` | seconde moitié de `H-init` ; la référence n'a pas d'application des unités vers les feuilles, la valeur d'une écriture initiale est donc rapportée à la feuille du pas qui la lit | — (c'est `H-init`) |
| `XferPhi` | forme de `H-xfer` pour un `Φ` quelconque | `witness_atomic_transfer` pour la validité |
| `ResidOK` | le contenu résiduel satisfait `Φ` par prémisse ; les exécutions qui en font entrer ne sont pas exclues | partielle (section 4) |
| `StoreInDom` | une moitié de `VInv` : sans elle `V` pourrait rendre un contenu que nul pas n'a fixé | pas de témoin ; suit de `erun_vinv` sur les familles traitées |

`H-lwf` est `LocalWF` dans `propagation` et `LocallyWF` dans `propagation_exec`.

**`steps_po`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 313 à 326. Texte source, preuve exclue :

```lean
/-- K2 of the correspondence on a list of operation steps (C28): `po` relates the events of two
steps of one context, in the order of the trace. -/
theorem steps_po {E U V S : Type} {G : Events.Graph E Nat U V S} {ρ : StepEvents E}
    {σ : Nat → RefState} {steps : List (OpStep ks K)}
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ) {i j : Nat}
    {y x : OpStep ks K} {a d : E} (hy : steps[i]? = some y) (hx : steps[j]? = some x)
    (hij : i < j) (hc : y.ctx = x.ctx) (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) :
    G.po a d :=
```

Sortie de `#check @Ern.ControlFlow.steps_po` :

```text
@steps_po : ∀ {ks : KShared} {K : TyContract} {E U V S : Type} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {σ : Nat → RefState} {steps : List (OpStep ks K)},
  Corresponds G σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) ρ →
    ∀ {i j : Nat} {y x : OpStep ks K} {a d : E},
      steps[i]? = some y → steps[j]? = some x → i < j → y.ctx = x.ctx → ρ.ev i = some a → ρ.ev j = some d → G.po a d
```

Axiomes : `propext`.

**`stepAccess_units`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 301 à 311. Texte source, preuve exclue :

```lean
/-- The classified accesses of a step, on an `Atomic` leaf of nonzero size, are on the unit
leaves of its request (C36–C39). -/
theorem stepAccess_units {R₀ : CtlOrders} {σ : Nat → RefState} {steps : List (OpStep ks K)}
    {i : Nat} {y : OpStep ks K} {a : LeafAccess} (hy : steps[i]? = some y)
    (ha : StepAccess ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) i a)
    (hnc : NoCtl y.req) (hat : AtomicLeaf ks a.leaf) (hnz : ¬ ZeroAtomic ks a.leaf) :
    a.leaf ∈ y.req.units ks :=
```

Sortie de `#check @Ern.ControlFlow.stepAccess_units` :

```text
@stepAccess_units : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {R₀ : CtlOrders} {σ : Nat → RefState}
  {steps : List (OpStep ks K)} {i : Nat} {y : OpStep ks K} {a : LeafAccess},
  steps[i]? = some y →
    StepAccess ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) i a →
      NoCtl y.req → AtomicLeaf ks a.leaf → ¬ZeroAtomic ks a.leaf → a.leaf ∈ EReq.units ks y.req
```

Axiomes : `propext`, `Quot.sound`.

**`erun_prefix`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 143 à 175. Texte source, preuve exclue :

```lean
/-- A run splits before each of its operation steps: the prefix is a run, its operation steps are
the earlier ones, and at its last configuration the context of the step presents its request
(B1.2.5). -/
theorem erun_prefix {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') :
    ∀ j x, (opSteps cfg.st tr)[j]? = some x →
      ∃ tr₁ cfg₁, ERun P R pol cfg tr₁ cfg₁ ∧
        opSteps cfg.st tr₁ = (opSteps cfg.st tr).take j ∧ cfg₁.Fronts x.ctx x.req :=
```

Sortie de `#check @Ern.ControlFlow.erun_prefix` :

```text
@erun_prefix : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))},
  ERun P R pol cfg tr cfg' →
    ∀ (j : Nat) (x : OpStep ks K),
      (opSteps cfg.st tr)[j]? = some x →
        ∃ tr₁ cfg₁,
          ERun P R pol cfg tr₁ cfg₁ ∧ opSteps cfg.st tr₁ = List.take j (opSteps cfg.st tr) ∧ cfg₁.Fronts x.ctx x.req
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`xferPhi_of_typed`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 495 à 503. Texte source, preuve exclue :

```lean
/-- For the validity of a contract, `Φ` passes along the transfers of typed leaves (Spec 1 §63;
B1.4.5). -/
theorem xferPhi_of_typed {K₀ : TyContract} {steps : List (OpStep ks K)}
    (h : ∀ x ∈ steps, XferTyped ks K₀ x.req x.pre.1 x.post.1) :
    XferPhi (fun l v => K₀.Valid (K₀.tyOf l) v) steps :=
```

Sortie de `#check @Ern.ControlFlow.xferPhi_of_typed` :

```text
@xferPhi_of_typed : ∀ {ks : KShared} {K K₀ : TyContract} {steps : List (OpStep ks K)},
  (∀ (x : OpStep ks K), x ∈ steps → XferTyped ks K₀ x.req x.pre.fst x.post.fst) →
    XferPhi (fun l v => K₀.Valid (K₀.tyOf l) v) steps
```

Axiomes : `propext`, `Quot.sound`.


`wf_causal` est cité en section 6.

#### A64 — couverture du domaine typé

- Source : B1.4.1.4 ; B1.1.9 ; S1 §66.3.
- Attendu : à éprouver ; attendu prouvé sans `H-ord`.
- Obtenu : **précisé**. Première phrase : **prouvée sans `H-ord`**. Image d'une pré-exécution
  typée : **prouvée au niveau des chaînes de pas d'opération**. Dernière proposition, sur le
  programme : **non prouvée**.
- Nature : instance, contrat de lecture `domContracts ks K₀`, tout effet différé.

Sous le contrat de lecture de E12, tout contenu qu'une lecture `ok` rend depuis `V` est valide
(`read_contract_ok`). La conclusion de A63 pour la validité vaut alors sans aucune prémisse
d'ordre, pour les pas qui ont un événement (`validity_coverage`). L'argument attendu tient : une
observation a sa source `rf` dans le passé causal, et le contrat garde ce qui sort de `V`.
`XferPhi`, `ResidOK` et `StoreInDom` ne sont plus des prémisses.

**`read_contract_ok`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 641 à 653. Texte source, preuve exclue :

```lean
/-- Spec 1 §66.3: under the read contract of the fragment, every content that a successful read
returns from the logical store is a valid value of the declared type of its leaf. Fragment: every
contract of observations, hence the raw machine. -/
theorem read_contract_ok {K₀ : TyContract} {x : OpStep ks K}
    (h : EvalStep ks L K (domContracts ks K₀) D x.req x.ctx x.obs x.pre x.post) :
    x.ReadOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) :=
```

Sortie de `#check @Ern.ControlFlow.read_contract_ok` :

```text
@read_contract_ok : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {D : DeferredV} {K₀ : TyContract}
  {x : OpStep ks K},
  EvalStep ks L K (domContracts ks K₀) D x.req x.ctx x.obs x.pre x.post →
    OpStep.ReadOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) x
```

Axiomes : `propext`, `Quot.sound`.

**`validity_coverage`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 655 à 681. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4, B1.4.7; Spec 1 §66.3**: coverage without a link between the order of the trace and
`hb`. Under the read contract of the fragment, every value observed, returned by an ordinary read
or written by a step that has an event is valid for its declared type. The contents that an
ordinary read returns are guarded by the contract; the observation of a unit comes from its
source `rf` (C34.1). Fragment: every contract of observations, hence the raw machine; every
deferred effect. -/
theorem validity_coverage {K₀ : TyContract} {R₀ : CtlOrders} {σ : Nat → RefState}
    {init : E → Bool} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L (domContracts ks K₀) D st₀ steps)
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hoc : ObsCovered ks steps G ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps)
    (hiw : InitWritesOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps G ρ init)
    (hlwf : LocalWF ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps) :
    ∀ j x d, steps[j]? = some x → ρ.ev j = some d →
      x.ObsOK (fun l v => K₀.Valid (K₀.tyOf l) v) ∧
      x.ReadOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) ∧
      x.WrOK (fun l v => K₀.Valid (K₀.tyOf l) v) :=
```

Sortie de `#check @Ern.ControlFlow.validity_coverage` :

```text
@validity_coverage : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {D : DeferredV} {E U S : Type}
  {G : Graph E Nat U Nat S} {ρ : StepEvents E} {K₀ : TyContract} {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
  {st₀ : EState} {steps : List (OpStep ks K)},
  Chain L (domContracts ks K₀) D st₀ steps →
    G.EventConsistent →
      G.FiniteCausalPast →
        Corresponds G σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) ρ →
          UnitLeaf ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) G ρ →
            ValueCorr ks steps G ρ →
              StepCovered ks steps G ρ init →
                ObsCovered ks steps G ρ →
                  (∀ (x : OpStep ks K), x ∈ steps → OneUnit ks x.req) →
                    (∀ (x : OpStep ks K), x ∈ steps → NoCtl x.req) →
                      NonUnitObsOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps →
                        InitWritesOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps G ρ init →
                          LocalWF ks (fun l v => K₀.Valid (K₀.tyOf l) v) steps →
                            ∀ (j : Nat) (x : OpStep ks K) (d : E),
                              steps[j]? = some x →
                                ρ.ev j = some d →
                                  OpStep.ObsOK (fun l v => K₀.Valid (K₀.tyOf l) v) x ∧
                                    OpStep.ReadOK ks (fun l v => K₀.Valid (K₀.tyOf l) v) x ∧
                                      OpStep.WrOK (fun l v => K₀.Valid (K₀.tyOf l) v) x
```

Axiomes : `propext`, `Quot.sound`.


Une chaîne de la machine brute dont les observations sont valides est l'image, pas pour pas,
d'une chaîne de la machine typée : mêmes contextes, requêtes et états, même étiquette de la
référence, mêmes valeurs observées et écrites. Sous les prémisses de `validity_coverage`, toute
chaîne brute est une telle image. Une requête brute à observation valide est `reject` exactement
quand elle l'est sur la machine typée.

**`EObs.typed`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 35 à 48. Déclaration entière :

```lean
/-- The typed observation that has the values of an observation of the raw machine, when these
values are valid for the contract `K` (B1.4.7). -/
def EObs.typed (r : EReq) (o : EObs ks (rawK K) r)
    (h : ∀ l v, r.obsAt o l = some v → K.Valid (K.tyOf l) v) : EObs ks K r := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      exact fun l hl hat => ⟨(o l hl hat).1, h l _ (by simp [EReq.obsAt, hl, hat])⟩
    | _ => exact ()
  | readShared a l ord => exact ⟨o.1, h l o.1 (by simp [EReq.obsAt])⟩
  | rmw a l ord f => exact ⟨o.1, h l o.1 (by simp [EReq.obsAt])⟩
  | cas a l su fa e rep => exact ⟨o.1, h l o.1.1 (by simp [EReq.obsAt]), o.2.2.1, o.2.2.2⟩
  | _ => exact ()
```

Sortie de `#check @Ern.ControlFlow.EObs.typed` :

```text
@EObs.typed : {ks : KShared} →
  {K : TyContract} →
    (r : EReq) → (o : EObs ks (rawK K) r) → (∀ (l v : Nat), r.obsAt o l = some v → K.Valid (K.tyOf l) v) → EObs ks K r
```

**`evalStep_typed`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 82 à 92. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: a successful step of the raw machine whose observations are valid for `K` is a
successful step of the typed machine, between the same states, under the typed observation.
Fragment: every type contracts, every deferred effect, every request. -/
theorem evalStep_typed {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat}
    {o : EObs ks (rawK K) r} {st st' : EState}
    (hs : EvalStep ks L (rawK K) T D r c o st st')
    (h : ∀ l v, r.obsAt o l = some v → K.Valid (K.tyOf l) v) :
    EvalStep ks L K T D r c (EObs.typed r o h) st st' :=
```

Sortie de `#check @Ern.ControlFlow.evalStep_typed` :

```text
@evalStep_typed : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : EObs ks (rawK K) r} {st st' : EState},
  EvalStep ks L (rawK K) T D r c o st st' →
    ∀ (h : ∀ (l v : Nat), r.obsAt o l = some v → K.Valid (K.tyOf l) v),
      EvalStep ks L K T D r c (EObs.typed r o h) st st'
```

Axiomes : `propext`, `Quot.sound`.

**`reject_typed`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 94 à 104. Texte source, preuve exclue :

```lean
/-- **B1.4.7; B1.2.4**: a request of the raw machine whose observation is valid for `K` is of
class `reject` exactly when it is of class `reject` on the typed machine, under the typed
observation. -/
theorem reject_typed {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat}
    {o : EObs ks (rawK K) r} {st : EState}
    (h : ∀ l v, r.obsAt o l = some v → K.Valid (K.tyOf l) v) :
    (evalInterface ks L (rawK K) T D).reject r c o st ↔
      (evalInterface ks L K T D).reject r c (EObs.typed r o h) st :=
```

Sortie de `#check @Ern.ControlFlow.reject_typed` :

```text
@reject_typed : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : EObs ks (rawK K) r} {st : EState} (h : ∀ (l v : Nat), r.obsAt o l = some v → K.Valid (K.tyOf l) v),
  (evalInterface ks L (rawK K) T D).reject r c o st ↔ (evalInterface ks L K T D).reject r c (EObs.typed r o h) st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`OpStep.ImageOf`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 108 à 114. Déclaration entière :

```lean
/-- The raw step `x` is the image of the typed step `x'` (B1.4.7): the same context, request and
states, the same label of the reference, the same values observed and written. -/
def OpStep.ImageOf (x' : OpStep ks K) (x : OpStep ks (rawK K)) : Prop :=
  x'.ctx = x.ctx ∧ x'.req = x.req ∧ x'.pre = x.pre ∧ x'.post = x.post ∧
    eLabel x'.req x'.ctx x'.obs = eLabel x.req x.ctx x.obs ∧
    (∀ l, x'.req.obsAt x'.obs l = x.req.obsAt x.obs l) ∧
    ∀ l, x'.req.written x'.obs l = x.req.written x.obs l
```

Sortie de `#check @Ern.ControlFlow.OpStep.ImageOf` :

```text
@OpStep.ImageOf : {ks : KShared} → {K : TyContract} → OpStep ks K → OpStep ks (rawK K) → Prop
```

**`ImageList`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 116 à 121. Déclaration entière :

```lean
/-- The steps of the raw list are, in order, the images of the steps of the typed list. -/
inductive ImageList : List (OpStep ks K) → List (OpStep ks (rawK K)) → Prop where
  | nil : ImageList [] []
  | cons {x' : OpStep ks K} {x : OpStep ks (rawK K)} {xs' : List (OpStep ks K)}
      {xs : List (OpStep ks (rawK K))} :
      x'.ImageOf x → ImageList xs' xs → ImageList (x' :: xs') (x :: xs)
```

Sortie de `#check @Ern.ControlFlow.ImageList` :

```text
@ImageList : {ks : KShared} → {K : TyContract} → List (OpStep ks K) → List (OpStep ks (rawK K)) → Prop
```

**`chain_typed`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 123 à 139. Texte source, preuve exclue :

```lean
/-- **B1.4.7**: a chain of the raw machine whose observations are all valid for `K` is the image
of a chain of the typed machine, step by step. Fragment: every type contracts, every deferred
effect. -/
theorem chain_typed {T : TypeContracts} {D : DeferredV} {st₀ : EState}
    {steps : List (OpStep ks (rawK K))} (hch : Chain L T D st₀ steps)
    (hv : ∀ x ∈ steps, x.ObsOK fun l v => K.Valid (K.tyOf l) v) :
    ∃ steps' : List (OpStep ks K), Chain L T D st₀ steps' ∧
      ImageList steps' steps :=
```

Sortie de `#check @Ern.ControlFlow.chain_typed` :

```text
@chain_typed : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV} {st₀ : EState}
  {steps : List (OpStep ks (rawK K))},
  Chain L T D st₀ steps →
    (∀ (x : OpStep ks (rawK K)), x ∈ steps → OpStep.ObsOK (fun l v => K.Valid (K.tyOf l) v) x) →
      ∃ steps', Chain L T D st₀ steps' ∧ ImageList steps' steps
```

Axiomes : `propext`, `Quot.sound`.

**`raw_chain_image`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 147 à 171. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4, B1.4.7; Spec 1 §66.3; C34.1**: under the read contract of the fragment and the
premises of `validity_coverage`, a chain of the raw machine is the image of a chain of the typed
machine. No premise relates the order of the trace to `hb`. Fragment: requests with at most one
unit, none an operation of the reference mutex; every deferred effect. -/
theorem raw_chain_image {D : DeferredV} {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
    {st₀ : EState} {steps : List (OpStep ks (rawK K))}
    (hch : Chain L (domContracts ks K) D st₀ steps)
    (hcons : G.EventConsistent) (hfin : G.FiniteCausalPast)
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hoc : ObsCovered ks steps G ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hnon : NonUnitObsOK ks (fun l v => K.Valid (K.tyOf l) v) steps)
    (hiw : InitWritesOK ks (fun l v => K.Valid (K.tyOf l) v) steps G ρ init)
    (hlwf : LocalWF ks (fun l v => K.Valid (K.tyOf l) v) steps) :
    ∃ steps' : List (OpStep ks K), Chain L (domContracts ks K) D st₀ steps' ∧
      ImageList steps' steps :=
```

Sortie de `#check @Ern.ControlFlow.raw_chain_image` :

```text
@raw_chain_image : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {E U S : Type} {G : Graph E Nat U Nat S}
  {ρ : StepEvents E} {D : DeferredV} {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool} {st₀ : EState}
  {steps : List (OpStep ks (rawK K))},
  Chain L (domContracts ks K) D st₀ steps →
    G.EventConsistent →
      G.FiniteCausalPast →
        Corresponds G σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) ρ →
          UnitLeaf ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) G ρ →
            ValueCorr ks steps G ρ →
              StepCovered ks steps G ρ init →
                ObsCovered ks steps G ρ →
                  (∀ (x : OpStep ks (rawK K)), x ∈ steps → OneUnit ks x.req) →
                    (∀ (x : OpStep ks (rawK K)), x ∈ steps → NoCtl x.req) →
                      NonUnitObsOK ks (fun l v => K.Valid (K.tyOf l) v) steps →
                        InitWritesOK ks (fun l v => K.Valid (K.tyOf l) v) steps G ρ init →
                          LocalWF ks (fun l v => K.Valid (K.tyOf l) v) steps →
                            ∃ steps', Chain L (domContracts ks K) D st₀ steps' ∧ ImageList steps' steps
```

Axiomes : `propext`, `Quot.sound`.


Non prouvé : « si le programme est sain sur les pré-exécutions typées, l'exécution brute
n'atteint aucune requête `reject` ». Obstacle : les programmes des deux machines ne sont pas du
même type (`Prog` de l'instance sur `rawK K`, `Prog` de l'instance sur `K`), et l'image est
établie sur les chaînes de pas d'opération, non sur les pré-exécutions avec leurs pas de contrôle,
leurs résultats et leurs ordonnancements. Il manque la traduction d'un programme d'une instance
vers l'autre et la simulation qui l'accompagne.

#### A65 — nécessité de `H-ord`

- Source : B1.4.7 ; cas 42.
- Attendu : deux témoins, ou la preuve qu'il n'en existe pas.
- Obtenu : **deux témoins**, sans course, avec leur jumeau.
- Nature : exécutions concrètes.

Le programme : l'unité `x` est celle de la feuille 1, la feuille `p` est la feuille `Synchronized`
3. Le contexte 1 lit `x` en `acquire` et écrit ce qu'il a lu dans `p` ; le contexte 2 lit `p` et
écrit ce qu'il a lu dans `x` en `release`. Chaque contexte ne fait que recopier. Dans la trace, le
contexte 1 passe le premier : il observe une valeur `v` sur `x`, l'écrit dans `p` (pas 5) ; le
contexte 2 la lit (pas 6) et l'écrit dans `x` (pas 7), source `rf` de l'observation.

(b) Avec le contrat de lecture de E12 et `v = 1` : toute écriture initiale et tout contenu initial
valent 0, et une observation vaut 1. Toutes les prémisses de `propagation` pour le prédicat « le
contenu est 0 » tiennent, sauf l'ordre : `OrdAt` échoue au pas 6, qui précède pour `≺` le pas 5
qui fixe ce qu'il lit.

**`witness_cycle_through_store`** — `formal/Ern/ControlFlow/GraphWitnessesOrder.lean`, lignes 296 à 346 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_cycle_through_store` :

```text
witness_cycle_through_store : GWitness tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td) (GW42.sched tyB GW42.Td true 1)
    (GW42.G true 1) GW42.K GW42.init ∧
  StepPremises kAtomic isZero (fun x x_1 => 0) (GW42.steps tyB GW42.Td true 1) ∧
    InitWritesOK kAtomic isZero (GW42.steps tyB GW42.Td true 1) (GW42.G true 1).toGraph GW42.K GW42.init ∧
      (∀ (l v : Nat), bV0 l = some v → isZero l v) ∧
        ((GW42.steps tyB GW42.Td true 1)[4]?.bind fun x => x.req.obsAt x.obs 1) = some 1 ∧
          LastFix kAtomic (GW42.steps tyB GW42.Td true 1) 3 5 6 ∧
            StepPrec (GW42.G true 1).toGraph GW42.K 6 5 ∧
              ¬OrdAt kAtomic (GW42.steps tyB GW42.Td true 1) (GW42.G true 1).toGraph GW42.K 6 ∧
                ¬EPriorWrite (GW42.steps tyB GW42.Td true 1)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


(a) Avec le contrat de lecture trivial et `v = 2`, sur l'instance de domaine d'observation total :
une observation vaut 2, qui n'est pas valide pour `x`. Avec le contrat de E12, l'exécuteur ne suit
pas cet ordonnancement : la lecture de `p` est gardée.

**`witness_invalid_through_store`** — `formal/Ern/ControlFlow/GraphWitnessesOrder.lean`, lignes 348 à 398 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_invalid_through_store` :

```text
witness_invalid_through_store : GWitness ty0 GW42.Tf GW42.D bV0 (GW42.prog ty0 GW42.Tf) (GW42.sched ty0 GW42.Tf true 2)
    (GW42.G true 2) GW42.K GW42.init ∧
  StepPremises kAtomic validB (fun x x_1 => 0) (GW42.steps ty0 GW42.Tf true 2) ∧
    InitWritesOK kAtomic validB (GW42.steps ty0 GW42.Tf true 2) (GW42.G true 2).toGraph GW42.K GW42.init ∧
      (∀ (l v : Nat), bV0 l = some v → validB l v) ∧
        ((GW42.steps ty0 GW42.Tf true 2)[4]?.bind fun x => x.req.obsAt x.obs 1) = some 2 ∧
          ¬validB 1 2 ∧
            LastFix kAtomic (GW42.steps ty0 GW42.Tf true 2) 3 5 6 ∧
              StepPrec (GW42.G true 2).toGraph GW42.K 6 5 ∧
                ¬OrdAt kAtomic (GW42.steps ty0 GW42.Tf true 2) (GW42.G true 2).toGraph GW42.K 6 ∧
                  gOk ty0 GW42.Td GW42.D bV0 (GW42.prog ty0 GW42.Td) (GW42.sched ty0 GW42.Td true 2)
                      TrapPolicy.localStop =
                    false
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Dans les deux cas la valeur circule par la feuille non `Atomic` `p`. **Il n'y a pas de course** :
les deux accès de `p` sont ordonnés par `hb`, la lecture avant l'écriture, par `po`, le `sw` du
`release` vers l'`acquire`, puis `po` ; l'ordre de la trace est l'inverse. La variante sans course
demandée est donc le témoin lui-même. Le graphe n'a pas de cycle `po ∪ sw ∪ rf` : il est cohérent.

Jumeau : même programme, contexte 2 le premier. Toutes les prémisses tiennent, l'ordre compris, et
la conclusion de `propagation` suit : toute valeur observée, lue dans `V` ou écrite est 0.

**`witness_store_ordered`** — `formal/Ern/ControlFlow/GraphWitnessesOrder.lean`, lignes 400 à 482 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_store_ordered` :

```text
witness_store_ordered : GWitness tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td) (GW42.sched tyB GW42.Td false 0)
    (GW42.G false 0) GW42.K GW42.init ∧
  StepPremises kAtomic isZero (fun x x_1 => 0) (GW42.steps tyB GW42.Td false 0) ∧
    InitWritesOK kAtomic isZero (GW42.steps tyB GW42.Td false 0) (GW42.G false 0).toGraph GW42.K GW42.init ∧
      TraceOrdered kAtomic (GW42.steps tyB GW42.Td false 0) (GW42.G false 0).toGraph GW42.K ∧
        EPriorWrite (GW42.steps tyB GW42.Td false 0) ∧
          ∀ (j : Nat) (x : OpStep kAtomic (gK tyB)) (d : Fin 11),
            (GW42.steps tyB GW42.Td false 0)[j]? = some x →
              GW42.K.ev j = some d →
                OpStep.ObsOK isZero x ∧
                  (∀ (l v : Nat), OpStep.ReadsV kAtomic x l → x.pre.snd l = some v → isZero l v) ∧ OpStep.WrOK isZero x
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Deux précisions sur ce qui est établi :

- « programme localement bien formé » n'est établi que le long de chaque trace (`LocalWF`, champ
  `lwf` de `StepPremises`), non sur toutes les pré-exécutions du programme (`LocallyWF`) ;
- l'exécution de (b) est de plus une `SafeConcurrentTrace` sans course :

**`witness_cycle_safe`** — `formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean`, lignes 171 à 209 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_cycle_safe` :

```text
@witness_cycle_safe : ∀ {pm : ProviderMeta},
  SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC) (GW42.G true 1).toGraph GW42.K
      GW42.datC ∧
    CorrQ1 (GW42.G true 1).toGraph (eprojLabels GW42.trC) GW42.K GW42.datC ∧
      CorrQ2 kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC) (GW42.G true 1).toGraph GW42.K GW42.datC ∧
        CorrQ3 GW42.datC ∧
          CorrQ4 kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC) GW42.K ∧
            CtlAtomic kAtomic mutexLayout GW42.σC (eprojLabels GW42.trC) ∧
              ∀ (a b : Fin 11), ¬(GW42.G true 1).toGraph.Race a b
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_store_safe`** — `formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean`, lignes 133 à 169 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_store_safe` :

```text
@witness_store_safe : ∀ {pm : ProviderMeta},
  SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT) (GW42.G false 0).toGraph GW42.K
      GW42.datT ∧
    CorrQ1 (GW42.G false 0).toGraph (eprojLabels GW42.trT) GW42.K GW42.datT ∧
      CorrQ2 kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT) (GW42.G false 0).toGraph GW42.K GW42.datT ∧
        CorrQ3 GW42.datT ∧
          CorrQ4 kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT) GW42.K ∧
            CtlAtomic kAtomic mutexLayout GW42.σT (eprojLabels GW42.trT) ∧
              ∀ (a b : Fin 11), ¬(GW42.G false 0).toGraph.Race a b
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A66 — cas 42 au niveau du programme

- Source : B1.4.7 ; C34.6.
- Attendu : prouvé, instance de A63 ; témoin positif à rapprocher de `witness_cct_safe` ; le
  graphe à cycle est exclu par le conjoint 6 (`cc_verdict`, cité).
- Obtenu : **non prouvé** pour le programme P, A, B, C, D de l'énoncé. Un témoin positif sur un
  autre programme.
- Nature : exécution concrète pour le témoin.

Obstacle. Le programme de l'énoncé transmet la valeur de A à B et de C à D par un `spawn` par
valeur. L'exécuteur de la phase A ne suit pas cette requête (`refStep?` rend `none` sur
`spawnVal`) ; aucune trace de ce programme n'est donc obtenue par calcul, et `H-ord` n'y est pas
prouvé. Ce n'est pas le cas d'arrêt 2 : aucun fichier présent à `T0` n'aurait à être modifié ; il
faudrait un exécuteur dans un fichier nouveau, ou une exécution donnée relationnellement, puis
l'inversion sur toutes les pré-exécutions du programme. Rien de cela n'est fait.

Ce qui est établi, sur le programme à deux contextes de A65, où le contenu passe par une feuille
`Synchronized` et non par un `spawn` par valeur : dans la trace ordonnée, toutes les prémisses de
A63 tiennent et sa conclusion est appliquée — toute observation est la valeur initiale
(`witness_store_ordered`) ; cette exécution est une `SafeConcurrentTrace` sans course
(`witness_store_safe`), à rapprocher de `witness_cct_safe`. `cc_verdict` et `witness_cct_safe`
sont cités en section 6 : le graphe à cycle de la référence est rejeté par le seul conjoint 6.

#### A67 — F-priorWrite

- Source : B1.4.1.4 ; B1.1.9.
- Attendu : (a) témoin (cas 40) ; (b) prouvé pour tout graphe, sur un programme à un contexte.
- Obtenu : (a) **témoin**, pour les deux formes. (b) **précisé** : prouvé pour tout graphe qui
  couvre les accès et n'a pas d'écriture initiale de valeur 1 ; les deux réserves sont
  nécessaires, chacune avec son témoin.
- Nature : exécutions concrètes pour les témoins ; `prior_write_unjustified` est d'instance, pour
  tout graphe.

(a) Une pré-exécution typée, projection d'une exécution cohérente avec `ValueCorr`, qui ne
satisfait pas `EPriorWrite` : elle lit l'écriture initiale (`witness_reads_initial_write`) ; elle
lit une écriture placée après elle dans la trace (`witness_cycle_through_store`, dernier
conjoint).

**`witness_reads_initial_write`** — `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`, lignes 147 à 163 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_reads_initial_write` :

```text
witness_reads_initial_write : GWitness ty0 GW40.T GW40.D bV0 GW40.progA GW40.schedA GW40.GA GW40.KA GW40.initA ∧
  GW40.GA.toGraph.rf 0 2 ∧ GW40.initA 0 = true ∧ ¬EPriorWrite GW40.stepsA
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


(b) Le programme écrit 1, écrit 2, lit ; la trace où la lecture observe 1 satisfait
`EPriorWrite`. Aucun graphe `EventConsistent` n'a la correspondance de la référence et des valeurs
avec elle, quand tout pas qui a une unité a un événement et que nulle écriture initiale n'a la
valeur 1.

**`overwritten_read`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 67 à 77. Texte source, preuve exclue :

```lean
/-- **C34.2, C34.4, C34.5**: in an `EventConsistent` graph, a read of a unit does not read by `rf`
a modification `w₁` when another modification `w₂` of the unit is after `w₁` and before the read
in `hb`. -/
theorem overwritten_read (hc : G.EventConsistent) {w₁ w₂ r : E} {u : U} (h₁ : G.ModOn w₁ u)
    (h₂ : G.ModOn w₂ u) (hb₁ : G.HB w₁ w₂) (hb₂ : G.HB w₂ r) (hrf : G.rf w₁ r) : False :=
```

Sortie de `#check @Ern.ControlFlow.overwritten_read` :

```text
@overwritten_read : ∀ {E U V S : Type} {G : Graph E Nat U V S},
  G.EventConsistent → ∀ {w₁ w₂ r : E} {u : U}, G.ModOn w₁ u → G.ModOn w₂ u → G.HB w₁ w₂ → G.HB w₂ r → G.rf w₁ r → False
```

Axiomes : `propext`.

**`prior_write_unjustified`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 194 à 248. Texte source, preuve exclue :

```lean
/-- **B1.4.1.4; C34**: a trace that the prior writes accept and that no graph justifies. Steps
`i < k < j` of one context access one `Atomic` leaf `l` of nonzero size; `i` writes `v`, `k`
writes on `l`, `j` observes `v`, and `i` is the only step that writes `v` on its unit. Then no
`EventConsistent` graph has the correspondence of the reference and of values with the trace,
when the events cover the accesses and no initial write has the value `v`. -/
theorem prior_write_unjustified {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
    {steps : List (OpStep ks K)} {i k j l v v' : Nat} {yi yk x : OpStep ks K}
    {ak aj : LeafAccess}
    (hi : steps[i]? = some yi) (hk : steps[k]? = some yk) (hj : steps[j]? = some x)
    (hik : i < k) (hkj : k < j) (hci : yi.ctx = yk.ctx) (hck : yk.ctx = x.ctx)
    (huk : yk.req.units ks = [l]) (huj : x.req.units ks = [l])
    (hwk : yk.req.written yk.obs l = some v') (hobs : x.req.obsAt x.obs l = some v)
    (honly : ∀ m z, steps[m]? = some z → z.req.units ks = [l] →
      z.req.written z.obs l = some v → m = i)
    (hat : AtomicLeaf ks l) (hnz : ¬ ZeroAtomic ks l)
    (hak : StepAccess ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) k ak)
    (haj : StepAccess ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) j aj)
    (hlk : ak.leaf = l) (hlj : aj.leaf = l)
    (hcons : G.EventConsistent)
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hoc : ObsCovered ks steps G ρ) (hwc : WriteCovered ks steps G ρ)
    (hone : ∀ x ∈ steps, OneUnit ks x.req) (hnc : ∀ x ∈ steps, NoCtl x.req)
    (hinit : ∀ w, init w = true → G.valW w ≠ some v) : False :=
```

Sortie de `#check @Ern.ControlFlow.prior_write_unjustified` :

```text
@prior_write_unjustified : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E U S : Type} {G : Graph E Nat U Nat S}
  {ρ : StepEvents E} {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool} {steps : List (OpStep ks K)}
  {i k j l v v' : Nat} {yi yk x : OpStep ks K} {ak aj : LeafAccess},
  steps[i]? = some yi →
    steps[k]? = some yk →
      steps[j]? = some x →
        i < k →
          k < j →
            yi.ctx = yk.ctx →
              yk.ctx = x.ctx →
                EReq.units ks yk.req = [l] →
                  EReq.units ks x.req = [l] →
                    yk.req.written yk.obs l = some v' →
                      x.req.obsAt x.obs l = some v →
                        (∀ (m : Nat) (z : OpStep ks K),
                            steps[m]? = some z → EReq.units ks z.req = [l] → z.req.written z.obs l = some v → m = i) →
                          AtomicLeaf ks l →
                            ¬ZeroAtomic ks l →
                              StepAccess ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) k ak →
                                StepAccess ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) j aj →
                                  ak.leaf = l →
                                    aj.leaf = l →
                                      G.EventConsistent →
                                        Corresponds G σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) ρ →
                                          UnitLeaf ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) G ρ →
                                            ValueCorr ks steps G ρ →
                                              StepCovered ks steps G ρ init →
                                                ObsCovered ks steps G ρ →
                                                  WriteCovered ks steps G ρ →
                                                    (∀ (x : OpStep ks K), x ∈ steps → OneUnit ks x.req) →
                                                      (∀ (x : OpStep ks K), x ∈ steps → NoCtl x.req) →
                                                        (∀ (w : E), init w = true → G.valW w ≠ some v) → False
```

Axiomes : `propext`, `Quot.sound`.


**`witness_prior_write_trace`** — `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`, lignes 165 à 173 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_prior_write_trace` :

```text
witness_prior_write_trace : gOk ty0 GW40.T GW40.D bV0 GW40.progB GW40.schedB TrapPolicy.localStop = true ∧
  EPriorWrite GW40.stepsB ∧ (GW40.stepsB[3]?.bind fun x => x.req.obsAt x.obs 1) = some 1
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`prior_write_no_graph`** — `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`, lignes 175 à 242. Texte source, preuve exclue :

```lean
set_option maxHeartbeats 4000000 in
/-- **B1.4.1.4; C34**: no graph justifies the trace of `witness_prior_write_trace`. No
`EventConsistent` graph has the correspondence of the reference and of values with it, when
every step that has a unit has an event and no initial write has the value 1: the write of 2 is
between the write of 1 and the read in `po`. An instance of `prior_write_unjustified`, whose
premises `ObsCovered` and `WriteCovered` follow here from `covered_of_unitLeaf`. The premise on
the initial writes is necessary: `witness_initial_write_justifies`. -/
theorem prior_write_no_graph {E U S : Type} {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E}
    {init : E → Bool} (hcons : G.EventConsistent)
    (hcor : Corresponds G GW40.σB (eprojLabels GW40.trB) ρ)
    (hul : UnitLeaf kAtomic mutexLayout refOrders GW40.σB (eprojLabels GW40.trB) G ρ)
    (hvc : ValueCorr kAtomic GW40.stepsB G ρ) (hcov : StepCovered kAtomic GW40.stepsB G ρ init)
    (hinit : ∀ w, init w = true → G.valW w ≠ some 1) : False :=
```

Sortie de `#check @Ern.ControlFlow.prior_write_no_graph` :

```text
@prior_write_no_graph : ∀ {E U S : Type} {G : Graph E Nat U Nat S} {ρ : StepEvents E} {init : E → Bool},
  G.EventConsistent →
    Corresponds G GW40.σB (eprojLabels GW40.trB) ρ →
      UnitLeaf kAtomic mutexLayout refOrders GW40.σB (eprojLabels GW40.trB) G ρ →
        ValueCorr kAtomic GW40.stepsB G ρ →
          StepCovered kAtomic GW40.stepsB G ρ init → (∀ (w : E), init w = true → G.valW w ≠ some 1) → False
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


« Pour tout graphe » ne tient pas sans ces réserves :

- une écriture de valeur 1 qui n'est l'événement d'aucun pas, placée dernière dans `mo`, justifie
  la lecture (`witness_initial_write_justifies`) ;
- pour un pas qui lit et écrit son unité, un graphe peut lui donner un événement sans composante
  d'écriture : la prémisse `WriteCovered` est alors nécessaire (`witness_write_cover_needed`).
  Hors RMW et CAS elle se déduit (`covered_of_unitLeaf`).

**`witness_initial_write_justifies`** — `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`, lignes 244 à 263 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_initial_write_justifies` :

```text
witness_initial_write_justifies : GWitness ty0 GW40.T GW40.D bV0 GW40.progB GW40.schedB GW40.GI GW40.KI GW40.initI ∧
  GW40.initI 0 = true ∧ GW40.GI.toGraph.valW 0 = some 1 ∧ GW40.GI.toGraph.rf 0 4 ∧ GW40.GI.toGraph.mo 3 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_write_cover_needed`** — `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`, lignes 265 à 312 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_write_cover_needed` :

```text
witness_write_cover_needed : EExecution (noRealFail (gI ty0 GW40.T GW40.D))
    (evalResultB kAtomic mutexLayout (gK ty0) GW40.T GW40.D) TrapPolicy.localStop atomicStatics bV0 GW40.progC
    (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC TrapPolicy.localStop)
    (gFinal ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC TrapPolicy.localStop) GW40.GC.toGraph GW40.KC ∧
  StepOrders kAtomic mutexLayout refOrders (gNamed ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC TrapPolicy.localStop)
      (eprojLabels (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC TrapPolicy.localStop)) GW40.GC.toGraph GW40.KC ∧
    UnitLeaf kAtomic mutexLayout refOrders (gNamed ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC TrapPolicy.localStop)
        (eprojLabels (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC TrapPolicy.localStop)) GW40.GC.toGraph
        GW40.KC ∧
      ValueCorr kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC ∧
        StepCovered kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC GW40.initC ∧
          ObsCovered kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC ∧
            ¬WriteCovered kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC ∧
              EPriorWrite GW40.stepsC ∧
                (∀ (w : Fin 5), GW40.initC w = true → GW40.GC.toGraph.valW w ≠ some 1) ∧
                  ∀ (x : OpStep kAtomic (gK ty0)), x ∈ GW40.stepsC → OneUnit kAtomic x.req ∧ NoCtl x.req
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`covered_of_unitLeaf`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 159 à 192. Texte source, preuve exclue :

```lean
/-- **C27, C31, C38; B1.4.7**: `ObsCovered` and `WriteCovered` follow from `UnitLeaf`, the
coverage and the correspondence of values, for steps whose requests are neither an RMW nor a CAS,
when each step that has a unit has a classified access on its leaf. For an RMW or a CAS the two
premises are independent of these conditions. -/
theorem covered_of_unitLeaf {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool}
    {steps : List (OpStep ks K)}
    (hul : UnitLeaf ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ)
    (hvc : ValueCorr ks steps G ρ) (hcov : StepCovered ks steps G ρ init)
    (hacc : ∀ i x l, steps[i]? = some x → x.req.units ks = [l] →
      ∃ a, StepAccess ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) i a ∧
        a.leaf = l ∧ AtomicLeaf ks l ∧ ¬ ZeroAtomic ks l)
    (hpure : ∀ x ∈ steps, x.req.isUpdate = false) :
    ObsCovered ks steps G ρ ∧ WriteCovered ks steps G ρ :=
```

Sortie de `#check @Ern.ControlFlow.covered_of_unitLeaf` :

```text
@covered_of_unitLeaf : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E U S : Type} {G : Graph E Nat U Nat S}
  {ρ : StepEvents E} {R₀ : CtlOrders} {σ : Nat → RefState} {init : E → Bool} {steps : List (OpStep ks K)},
  UnitLeaf ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) G ρ →
    ValueCorr ks steps G ρ →
      StepCovered ks steps G ρ init →
        (∀ (i : Nat) (x : OpStep ks K) (l : Nat),
            steps[i]? = some x →
              EReq.units ks x.req = [l] →
                ∃ a,
                  StepAccess ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) i a ∧
                    a.leaf = l ∧ AtomicLeaf ks l ∧ ¬ZeroAtomic ks l) →
          (∀ (x : OpStep ks K), x ∈ steps → x.req.isUpdate = false) →
            ObsCovered ks steps G ρ ∧ WriteCovered ks steps G ρ
```

Axiomes : `propext`, `Quot.sound`.


Aucune inclusion entre les deux formulations : (a) donne une exécution hors de `EPriorWrite`,
(b) une trace de `EPriorWrite` sans exécution.

#### A68 — F-all typé

- Source : B1.4.6, B1.4.7 ; C8.
- Attendu : témoin (cas 41) ; jumeau prouvé sain sur toutes les pré-exécutions typées.
- Obtenu : **témoin** (phase A, cité) ; jumeau : **exécutions concrètes seulement**. « Sain sur
  toutes les pré-exécutions typées » est **non prouvé**.
- Nature : exécutions concrètes, les deux politiques.

Le témoin est le programme (c) de `witness_local_typed` (phase A), cité en section 6.

Jumeau : `d := spawn(skip); join(d)`. L'identité que nomme `join` est le résultat du `spawn`,
gardé dans `q_c` depuis sa création. Les trois entrelacements complets sont suivis par
l'exécuteur et les deux contextes finissent. Quand le créateur atteint son `join` avant la fin du
contexte créé, il est devant `join(1)`, légal et non activable : il attend (`LegalWait`), aucune
requête `reject` n'est pendante, et l'exécuteur ne suit pas un pas de plus du créateur.

**`witness_join_kept`** — `formal/Ern/ControlFlow/EvalControlWitnesses.lean`, lignes 158 à 195 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_join_kept` :

```text
witness_join_kept : ∀ (pol : TrapPolicy),
  WKept.interleavings.all (WKept.complete pol) = true ∧
    ∀ (cs : List Nat),
      cs ∈ [[0, 0, 0], [0, 0, 1, 0]] →
        WLocal.ok 0 WKept.D WKept.prog (List.map WKept.mv cs) pol = true ∧
          (WLocal.final 0 WKept.D WKept.prog (List.map WKept.mv cs) pol).Fronts 0 (EReq.join 1) ∧
            (WLocal.final 0 WKept.D WKept.prog (List.map WKept.mv cs) pol).LegalWait 0 ∧
              ¬(WLocal.final 0 WKept.D WKept.prog (List.map WKept.mv cs) pol).PendingReject 0 ∧
                WLocal.ok 0 WKept.D WKept.prog (List.map WKept.mv (cs ++ [0])) pol = false
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Obstacle pour « toutes les pré-exécutions » : il faut un invariant sur toutes les configurations
atteignables du programme sur l'instance enrichie, puis l'inversion de `EStep` à chacune. Le
jalon 1 l'a fait à la main pour ses programmes sur `refInterface` (`LocalSoundness.lean`) ; ce
n'est pas refait ici. Le seul programme traité ainsi dans cette phase est le programme à une
opération de `witness_locally_wf`.

#### A69 — `H-ord` sous `SafeConcurrentTrace`

- Source : C44–C46, C51 ; B1.4.1.4.
- Attendu : à éprouver, à partir des théorèmes de la référence sur C44–C46.
- Obtenu : **prouvé pour une partie, réfuté pour l'autre**. Prouvé pour les paires d'un même
  contexte, les paires en conflit sur une feuille `Confined` et les paires exclusives en conflit
  sur une feuille non `Confined`. Réfuté pour une paire non exclusive sur une feuille
  `Synchronized`.
- Nature : instance pour `ordAt_of_safe` ; exécution concrète pour le contre-exemple.

**`ordAt_of_safe`** — `formal/Ern/ControlFlow/OrderSafe.lean`, lignes 32 à 66. Texte source, preuve exclue :

```lean
/-- **The order of steps for one context, `Confined` leaves and exclusive pairs** (B1.4.1.4,
B1.4.7; C28, C43–C46, C51 items 2(c) and 2(f)). In a `SafeConcurrentTrace` from the initial state
of Spec 1 §47, let step `j` read a content of the logical store and step `k` be the last step
before `j` that fixes it, both with an event. If the two steps are of one context, or form a pair
in conflict on a `Confined` leaf, or an exclusive pair in conflict on a leaf that is not
`Confined`, then `hb` relates the event of `k` to that of `j`. The pair in conflict is the one of
the reference, on the classified accesses of the two steps; that a step which fixes or reads a
content has such an access is a premise here. -/
theorem ordAt_of_safe {E U V S : Type} {pm : ProviderMeta} {R₀ : CtlOrders} {statics : Statics}
    {σ : Nat → RefState} {steps : List (OpStep ks K)} {G : Events.Graph E Nat U V S}
    {ρ : StepEvents E} {dat : AccessData G (steps.map fun x => eLabel x.req x.ctx x.obs) ρ}
    (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hS : SafeConcurrentTrace pm ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ dat)
    (hev : ∀ i x, steps[i]? = some x → ((∃ l, x.Fixes ks l) ∨ ∃ l, x.ReadsV ks l) →
      ∃ e, ρ.ev i = some e)
    {j : Nat}
    (hpair : ∀ x l k y, steps[j]? = some x → x.ReadsV ks l → LastFix ks steps l k j →
      steps[k]? = some y →
      y.ctx = x.ctx ∨
        ∃ ax ay, ConflictPair ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) k j ax ay ∧
          (ConfinedLeaf ks ax.leaf ∨
            (¬ ConfinedLeaf ks ax.leaf ∧
              ExclusivePair ks σ (steps.map fun x => eLabel x.req x.ctx x.obs) k j ax ay))) :
    OrdAt ks steps G ρ j :=
```

Sortie de `#check @Ern.ControlFlow.ordAt_of_safe` :

```text
@ordAt_of_safe : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E U V S : Type} {pm : ProviderMeta}
  {R₀ : CtlOrders} {statics : Statics} {σ : Nat → RefState} {steps : List (OpStep ks K)} {G : Graph E Nat U V S}
  {ρ : StepEvents E} {dat : AccessData G (List.map (fun x => eLabel x.req x.ctx x.obs) steps) ρ},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        Corresponds G σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) ρ →
          SafeConcurrentTrace pm ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) G ρ dat →
            (∀ (i : Nat) (x : OpStep ks K),
                steps[i]? = some x → ((∃ l, OpStep.Fixes ks x l) ∨ ∃ l, OpStep.ReadsV ks x l) → ∃ e, ρ.ev i = some e) →
              ∀ {j : Nat},
                (∀ (x : OpStep ks K) (l k : Nat) (y : OpStep ks K),
                    steps[j]? = some x →
                      OpStep.ReadsV ks x l →
                        LastFix ks steps l k j →
                          steps[k]? = some y →
                            y.ctx = x.ctx ∨
                              ∃ ax ay,
                                ConflictPair ks L R₀ σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) k j ax ay ∧
                                  (ConfinedLeaf ks ax.leaf ∨
                                    ¬ConfinedLeaf ks ax.leaf ∧
                                      ExclusivePair ks σ (List.map (fun x => eLabel x.req x.ctx x.obs) steps) k j ax
                                        ay)) →
                  OrdAt ks steps G ρ j
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Trois réserves sur la partie prouvée :

- la prémisse `hpair` porte le contenu : elle suppose que la paire (dernier pas qui fixe, lecteur)
  est une paire en conflit de la référence, sur les accès classifiés des deux pas. Qu'un pas qui
  fixe ou lit un contenu ait un tel accès n'est pas prouvé en général ; l'entrée d'un contenu
  résiduel, en particulier, fixe un contenu sans écrire la feuille ;
- l'habitation des deux branches inter-contextes n'est montrée par aucune exécution concrète ;
- les prémisses `DDSound` et `StaticsOK` sont celles de `pair_confined` et `pair_exclusive`, cités
  en section 6.

Le contre-exemple : dans l'exécution de `witness_cycle_safe`, les pas 5 et 6 sont en conflit sur
la feuille 3 ; la paire n'est pas exclusive ; `hb` relie l'événement du pas 6 à celui du pas 5,
dans le sens inverse de la trace. `pair_synchronized` de la référence ordonne une telle paire dans
un sens ou dans l'autre ; rien ne fixe lequel.

**`witness_sync_unordered`** — `formal/Ern/ControlFlow/OrderSafe.lean`, lignes 68 à 89 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_sync_unordered` :

```text
witness_sync_unordered : ConflictPair kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC) 5 6
    { leaf := 3, kind := Kind.write, order := none, mode := Mode.observe }
    { leaf := 3, kind := Kind.read, order := none, mode := Mode.observe } ∧
  SyncLeaf kAtomic 3 ∧
    ¬ExclusivePair kAtomic GW42.σC (eprojLabels GW42.trC) 5 6
          { leaf := 3, kind := Kind.write, order := none, mode := Mode.observe }
          { leaf := 3, kind := Kind.read, order := none, mode := Mode.observe } ∧
      LastFix kAtomic (GW42.steps tyB GW42.Td true 1) 3 5 6 ∧
        StepPrec (GW42.G true 1).toGraph GW42.K 6 5 ∧
          ¬OrdAt kAtomic (GW42.steps tyB GW42.Td true 1) (GW42.G true 1).toGraph GW42.K 6
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


A63 et A64 ne supposent pas ce lien.

### J2-T11 — modes d'évaluation et contrôle

#### A70 — résultat de `pin`

- Source : S1 §74 ; B1.4.1.3.
- Attendu : prouvé.
- Obtenu : **prouvé**.
- Nature : instance, tout `pin` réussi de la machine de référence.

**`pin_result`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 179 à 200. Texte source, preuve exclue :

```lean
/-- **Spec 1 §74; B1.4.1.3**: the completed result function returns, for a successful `pin`, the
identity of the pinning obligation its effect creates: absent before the step, and after it the
obligation on the place, with the leaves of its footprint, active. Fragment: every successful
`pin` of the reference machine. -/
theorem pin_result {c p : Nat} {w : Unit} {st st' : RefState} (V : VStore)
    (h : LStep ks L (.kernel c (.pin p)) st st') :
    resultOfB ks K (.kernel (.pin p) w) () st V = .ids [st.1.pins.length] ∧
    st.1.pins[st.1.pins.length]? = none ∧
    st'.1.pins[st.1.pins.length]? = some ⟨p, footprint st.1.P p, true⟩ :=
```

Sortie de `#check @Ern.ControlFlow.pin_result` :

```text
@pin_result : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {c p : Nat} {w : Unit} {st st' : RefState}
  (V : VStore),
  LStep ks L (Label.kernel c (KernelOp.pin p)) st st' →
    resultOfB ks K (EReq.kernel (KernelOp.pin p) w) () st V = Res.ids [st.fst.pins.length] ∧
      st.fst.pins[st.fst.pins.length]? = none ∧
        st'.fst.pins[st.fst.pins.length]? = some { place := p, leaves := footprint st.fst.P p, active := true }
```

Axiomes : `propext`, `Quot.sound`.


#### A71 — choix conditionnel

- Source : B1.4.6 ; B1.4.1.5.
- Attendu : prouvé, générique ; témoin (cas 33).
- Obtenu : **prouvé**, **témoin et jumeau**.
- Nature : générique, toute interface, tous paramètres de réalisation, toute fonction de
  résultat ; exécution concrète pour le témoin.

**`head_ite`** — `formal/Ern/ControlFlow/EvalControl.lean`, lignes 25 à 32. Texte source, preuve exclue :

```lean
/-- The head of a control state that has not trapped and runs a conditional choice is a control
construct (B1.2.5). -/
theorem head_ite {th : Thread I} {b : Env → Bool} {p q : Prog I} (hf : th.focus = .run (.ite b p q))
    (htr : th.trapped = false) : th.head = .ctl :=
```

Sortie de `#check @Ern.ControlFlow.head_ite` :

```text
@head_ite : ∀ {I : OpInterface} {th : Thread I} {b : Env → Bool} {p q : Prog I},
  th.focus = Focus.run (Prog.ite b p q) → th.trapped = false → th.head = Head.ctl
```

Axiomes : aucun.

**`estep_ite`** — `formal/Ern/ControlFlow/EvalControl.lean`, lignes 44 à 78. Texte source, preuve exclue :

```lean
/-- **B1.4.6, B1.4.1.5**: the step of a conditional choice. A context that has not trapped and
runs `ite b p q` has one step with results, a control step: the focus becomes the branch that its
environment selects; the continuation, the environment, the state of the interface (kernel
state, registers, logical store) and the control states of the other contexts are kept. The other
branch is in no control state afterwards: none of its steps takes place. Fragment: every
interface, every realization parameters and result function. -/
theorem estep_ite {cfg cfg' : Config I} {l : StepLabel I} {c : Nat} {th : Thread I}
    {b : Env → Bool} {p q : Prog I} (h : EStep P R cfg l cfg') (hl : l.ctx = c)
    (ht : cfg.thr c = some th) (hf : th.focus = .run (.ite b p q)) (htr : th.trapped = false) :
    l = .ctl c ∧ cfg'.st = cfg.st ∧
    cfg'.thr c = some { th with focus := .run (if b th.env then p else q) } ∧
    ∀ d, d ≠ c → cfg'.thr d = cfg.thr d :=
```

Sortie de `#check @Ern.ControlFlow.estep_ite` :

```text
@estep_ite : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I} {c : Nat}
  {th : Thread I} {b : Env → Bool} {p q : Prog I},
  EStep P R cfg l cfg' →
    l.ctx = c →
      cfg.thr c = some th →
        th.focus = Focus.run (Prog.ite b p q) →
          th.trapped = false →
            l = StepLabel.ctl c ∧
              cfg'.st = cfg.st ∧
                cfg'.thr c =
                    some
                      { focus := Focus.run (if b th.env = true then p else q), kont := th.kont, env := th.env,
                        trapped := th.trapped } ∧
                  ∀ (d : Nat), d ≠ c → cfg'.thr d = cfg.thr d
```

Axiomes : `propext`.


**`witness_unselected_reject`** — `formal/Ern/ControlFlow/EvalControlWitnesses.lean`, lignes 48 à 63 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_unselected_reject` :

```text
witness_unselected_reject : gOk ty0 W33.T W33.D bV0 (W33.prog true) (W33.sched 2) TrapPolicy.localStop = true ∧
  (gFinal ty0 W33.T W33.D bV0 (W33.prog true) (W33.sched 2) TrapPolicy.localStop).Finished 0 ∧
    eprojLabels (gTrace ty0 W33.T W33.D bV0 (W33.prog true) (W33.sched 2) TrapPolicy.localStop) =
        [Label.kernel 0 (KernelOp.read 0 [5])] ∧
      gOk ty0 W33.T W33.D bV0 (W33.prog false) (W33.sched 1) TrapPolicy.localStop = true ∧
        (gFinal ty0 W33.T W33.D bV0 (W33.prog false) (W33.sched 1) TrapPolicy.localStop).PendingReject 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A72 — opération partielle sous contrôle défini

- Source : B1.4.6.
- Attendu : témoin et jumeau (cas 36) ; `ependingReject_no_step` cité.
- Obtenu : **témoin et jumeau**.
- Nature : exécutions concrètes, une par valeur valide de l'indice.

Les valeurs valides de l'indice sont 0 et 1, et ce sont les seules. Avec la garde, l'exécution
finit pour chacune. Sans la garde, pour 1, le contexte est devant une lecture de classe `reject`.
Le contrôle ne transforme pas un `reject` en résultat : une configuration où une requête `reject`
est pendante n'a pas de pas pour ce contexte (`ependingReject_no_step`, cité en section 6).

**`witness_guarded_access`** — `formal/Ern/ControlFlow/EvalControlWitnesses.lean`, lignes 95 à 127 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_guarded_access` :

```text
witness_guarded_access : (∀ (v : Nat), (gK tyB).Valid ((gK tyB).tyOf 1) v ↔ v = 0 ∨ v = 1) ∧
  (∀ (b : Bool),
      gOk tyB W36.T W36.D bV0 W36.guarded (W36.sched 8 (if b = true then 1 else 0)) TrapPolicy.localStop = true ∧
        (gFinal tyB W36.T W36.D bV0 W36.guarded (W36.sched 8 (if b = true then 1 else 0)) TrapPolicy.localStop).Finished
            0 ∧
          (eprojLabels
                (gTrace tyB W36.T W36.D bV0 W36.guarded (W36.sched 8 (if b = true then 1 else 0))
                  TrapPolicy.localStop)).length =
            if b = true then 2 else 3) ∧
    gOk tyB W36.T W36.D bV0 W36.unguarded (W36.sched 7 0) TrapPolicy.localStop = true ∧
      (gFinal tyB W36.T W36.D bV0 W36.unguarded (W36.sched 7 0) TrapPolicy.localStop).Finished 0 ∧
        gOk tyB W36.T W36.D bV0 W36.unguarded (W36.sched 6 1) TrapPolicy.localStop = true ∧
          (gFinal tyB W36.T W36.D bV0 W36.unguarded (W36.sched 6 1) TrapPolicy.localStop).PendingReject 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A73 — dépendance

- Source : B1.4.6 ; B1.4.2.
- Attendu : prouvé sur la machine.
- Obtenu : **prouvé**.
- Nature : générique.

**`head_op`** — `formal/Ern/ControlFlow/EvalControl.lean`, lignes 34 à 42. Texte source, preuve exclue :

```lean
/-- The head of a control state that has not trapped and runs an operation is its request, with
its failure handling (B1.2.5). -/
theorem head_op {th : Thread I} {req : Env → ReqOf I .plain} {wval : Env → Nat} {x : Option Nat}
    {hd : Handler I} (hf : th.focus = .run (.op req wval x hd)) (htr : th.trapped = false) :
    th.head = .req (req th.env).1 (some hd) :=
```

Sortie de `#check @Ern.ControlFlow.head_op` :

```text
@head_op : ∀ {I : OpInterface} {th : Thread I} {req : Env → ReqOf I ReqKind.plain} {wval : Env → Nat} {x : Option Nat}
  {hd : Handler I},
  th.focus = Focus.run (Prog.op req wval x hd) → th.trapped = false → th.head = Head.req (req th.env).val (some hd)
```

Axiomes : aucun.

**`estep_op_dependency`** — `formal/Ern/ControlFlow/EvalControl.lean`, lignes 80 à 130. Texte source, preuve exclue :

```lean
/-- **B1.4.6, B1.4.2**: the dependency on a result. A context that has not trapped and runs an
operation with the binding `x` has two steps with results only. The successful step of its
request binds the result of the step and returns to the continuation: what consumes the result
runs after it. The failure step binds nothing: the environment is kept, and the failure handling
runs or the context traps. Fragment: every interface, every realization parameters and result
function. -/
theorem estep_op_dependency {cfg cfg' : Config I} {l : StepLabel I} {c : Nat} {th : Thread I}
    {req : Env → ReqOf I .plain} {wval : Env → Nat} {x : Option Nat} {hd : Handler I}
    (h : EStep P R cfg l cfg') (hl : l.ctx = c) (ht : cfg.thr c = some th)
    (hf : th.focus = .run (.op req wval x hd)) (htr : th.trapped = false) :
    (∃ o w, l = .op c (req th.env).1 o w ∧ I.step (req th.env).1 c o cfg.st cfg'.st ∧
      cfg'.thr c = some { th with
        focus := .ret, env := Env.bindRes th.env x (R (req th.env).1 c o cfg.st cfg'.st) }) ∨
    (∃ o, l = .fail c (req th.env).1 o ∧ cfg'.st = cfg.st ∧
      ∃ th', cfg'.thr c = some th' ∧ th'.env = th.env ∧ th' = th.failStep hd) :=
```

Sortie de `#check @Ern.ControlFlow.estep_op_dependency` :

```text
@estep_op_dependency : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I}
  {c : Nat} {th : Thread I} {req : Env → ReqOf I ReqKind.plain} {wval : Env → Nat} {x : Option Nat} {hd : Handler I},
  EStep P R cfg l cfg' →
    l.ctx = c →
      cfg.thr c = some th →
        th.focus = Focus.run (Prog.op req wval x hd) →
          th.trapped = false →
            (∃ o w,
                l = StepLabel.op c (req th.env).val o w ∧
                  I.step (req th.env).val c o cfg.st cfg'.st ∧
                    cfg'.thr c =
                      some
                        { focus := Focus.ret, kont := th.kont,
                          env := th.env.bindRes x (R (req th.env).val c o cfg.st cfg'.st), trapped := th.trapped }) ∨
              ∃ o,
                l = StepLabel.fail c (req th.env).val o ∧
                  cfg'.st = cfg.st ∧ ∃ th', cfg'.thr c = some th' ∧ th'.env = th.env ∧ th' = th.failStep hd
```

Axiomes : `propext`.


Ce que vaut une variable non liée : `Env.empty` est `fun _ => 0`, donc 0. Un programme du fragment
peut en dépendre : les requêtes, les conditions et les contenus écrits sont des fonctions
quelconques de l'environnement, et rien dans `Prog` n'interdit de lire une variable qu'aucun pas
n'a liée. Sur `fail`, rien n'est lié : une continuation d'échec qui lit la variable du résultat
lit sa valeur d'avant, 0 si elle n'a jamais été liée. Une composante absente d'un résultat
(`none`) ne lie rien non plus.

#### A74 — issues

- Source : B1.4.6 ; B1.2, B1.3.
- Attendu : cités avec leur énoncé élaboré ; aucun n'est reprouvé.
- Obtenu : **cités**.
- Nature : génériques en la fonction de résultat.

Les théorèmes de la phase A sont énoncés pour toute `R : ResultFn I` ; ils valent donc pour
`evalResultB` sans nouvelle preuve. Ceux du jalon 1 portent sur `KStep`, que `EStep` raffine pas
pour pas (phase A). Par issue :

| Issue | Théorèmes cités (section 6) |
|---|---|
| normal | `EStep.op_state`, `estep_state_result` |
| `fail` | `estep_op_dependency` (cette phase) : rien n'est lié ; `exit_finish_noFail` |
| transfert de contrôle | `estep_ctl`, `estep_ctl_state` |
| attente | `elegalWait_no_step`, `legalWait_no_step`, `legalWait_not_pendingReject` |
| `reject` | `ependingReject_no_step`, `pendingReject_no_step`, `evalClasses` |
| `trap` | `etrapped_no_step`, `etrapped_stays`, `eglobalStop_no_step`, `erun_globalStop`, `elocalStop_step_iff`, `trapped_stays` |
| exhaustivité des situations sans pas | `noStep_cases` |


## 6. Théorèmes cités

Théorèmes de la référence, du jalon 1 et de la phase A que cette phase cite sans les reprouver.
Pour chacun : la sortie de `#check` à la tête de code, et ses axiomes.

### Référence

Récurrence bien fondée sur le passé causal (A63), verdict du graphe à cycle et témoin sûr (A66) :

**`Ern.ConcurrencyModel.Events.Graph.wf_causal`** — référence. Sortie de `#check @Ern.ConcurrencyModel.Events.Graph.wf_causal` :

```text
@Graph.wf_causal : ∀ {E C U V S : Type} (G : Graph E C U V S),
  G.NoThinAirERN → G.FiniteCausalPast → WellFounded (Relation.TransGen G.PoSwRf)
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ConcurrencyModel.Events.Witness.cc_verdict`** — référence. Sortie de `#check @Ern.ConcurrencyModel.Events.Witness.cc_verdict` :

```text
Witness.cc_verdict : Witness.Verdict Witness.CC.toGraph true true true true true false true
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ConcurrencyModel.witness_cct_safe`** — référence. Sortie de `#check @Ern.ConcurrencyModel.witness_cct_safe` :

```text
@witness_cct_safe : ∀ {pm : ProviderMeta},
  SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD ∧
    CorrQ1 sctG.toGraph sctL scK sctD ∧
      CorrQ2 kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD ∧
        CorrQ3 sctD ∧
          CorrQ4 kAtomic mutexLayout refOrders scσ sctL scK ∧
            CtlAtomic kAtomic mutexLayout scσ sctL ∧ ∀ (a b : Fin 16), ¬sctG.toGraph.Race a b
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


`cc_verdict` : les conjoints 1 à 5 et 7 de `EventConsistent` valent sur le graphe `CC`, le
conjoint 6 échoue.

Paires en conflit d'une `SafeConcurrentTrace` (A69) et absence de course (témoins de A52, A65,
A66) :

**`Ern.ConcurrencyModel.pair_confined`** — référence. Sortie de `#check @Ern.ConcurrencyModel.pair_confined` :

```text
@pair_confined : ∀ {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {R : CtlOrders} {statics : Statics}
  {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {E U V S : Type} {G : Graph E Nat U V S} {K : StepEvents E}
  {D : AccessData G lbls K},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        Corresponds G σ lbls K →
          SafeConcurrentTrace pm ks L R σ lbls G K D →
            ∀ {i j : Nat} {x y : LeafAccess},
              ConflictPair ks L R σ lbls i j x y →
                ConfinedLeaf ks x.leaf → ∀ {a d : E}, K.ev i = some a → K.ev j = some d → G.HB a d
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ConcurrencyModel.pair_exclusive`** — référence. Sortie de `#check @Ern.ConcurrencyModel.pair_exclusive` :

```text
@pair_exclusive : ∀ {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {R : CtlOrders} {statics : Statics}
  {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {E U V S : Type} {G : Graph E Nat U V S} {K : StepEvents E}
  {D : AccessData G lbls K},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        Corresponds G σ lbls K →
          SafeConcurrentTrace pm ks L R σ lbls G K D →
            ∀ {i j : Nat} {x y : LeafAccess},
              ConflictPair ks L R σ lbls i j x y →
                ExclusivePair ks σ lbls i j x y →
                  ¬ConfinedLeaf ks x.leaf → ∀ {a d : E}, K.ev i = some a → K.ev j = some d → G.HB a d
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ConcurrencyModel.pair_synchronized`** — référence. Sortie de `#check @Ern.ConcurrencyModel.pair_synchronized` :

```text
@pair_synchronized : ∀ {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {R : CtlOrders}
  {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {E U V S : Type} {G : Graph E Nat U V S} {K : StepEvents E}
  {D : AccessData G lbls K},
  SafeConcurrentTrace pm ks L R σ lbls G K D →
    ∀ {i j : Nat} {x y : LeafAccess},
      ConflictPair ks L R σ lbls i j x y →
        ¬ExclusivePair ks σ lbls i j x y →
          SyncLeaf ks x.leaf → ∀ {a d : E}, K.ev i = some a → K.ev j = some d → G.HB a d ∨ G.HB d a
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ConcurrencyModel.no_race`** — référence. Sortie de `#check @Ern.ConcurrencyModel.no_race` :

```text
@no_race : ∀ {pm : ProviderMeta} {E U V S : Type} {ks : KShared} {L : MutexLayout} {R : CtlOrders} {statics : Statics}
  {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {G : Graph E Nat U V S} {K : StepEvents E}
  {D : AccessData G lbls K},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        Corresponds G σ lbls K →
          SafeConcurrentTrace pm ks L R σ lbls G K D →
            CorrQ1 G lbls K D → CorrQ2 ks L R σ lbls G K D → CorrQ3 D → CtlAtomic ks L σ lbls → ∀ (a d : E), ¬G.Race a d
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Invariant de noyau le long d'un pas (A36) et `po` dans `hb` :

**`Ern.ConcurrencyModel.lstep_kInvCA`** — référence. Sortie de `#check @Ern.ConcurrencyModel.lstep_kInvCA` :

```text
@lstep_kInvCA : ∀ {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : SC × SyncReg × ArenaReg},
  DDSound ks.toK → LStep ks L lbl st st' → KInvCA st.fst → KInvCA st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ConcurrencyModel.hb_of_po`** — référence. Sortie de `#check @Ern.ConcurrencyModel.hb_of_po` :

```text
@hb_of_po : ∀ {E C U V S : Type} {G : Graph E C U V S} {a b : E}, G.po a b → G.HB a b
```

Axiomes : `propext`.


### Jalon 1

Cas 41 sur l'instance de référence (A48, A68) et issues (A74) :

**`Ern.ControlFlow.witness_w10_c`** — `formal/Ern/ControlFlow/LocalSoundness.lean`. Sortie de `#check @Ern.ControlFlow.witness_w10_c` :

```text
witness_w10_c : ∀ (pol : TrapPolicy),
  (W10.final W10.progC (W10.schedC 9) pol).PendingReject 0 ∧
    ¬PriorWrite (W10.trace W10.progC (W10.schedC 9) pol) ∧
      ¬SoundAll (availAll W10.kA mutexLayout) pol W10.statics W10.progC ∧
        PriorWrite (W10.trace W10.progC (W10.schedC 1) pol) ∧ (W10.final W10.progC (W10.schedC 1) pol).LegalWait 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.witness_w10_b`** — `formal/Ern/ControlFlow/LocalSoundness.lean`. Sortie de `#check @Ern.ControlFlow.witness_w10_b` :

```text
witness_w10_b : ∀ (pol : TrapPolicy),
  PriorWrite (W10.trace (W10.progB 5) (W10.schedB 5) pol) ∧
    (W10.final (W10.progB 5) (W10.schedB 5) pol).PendingReject 0 ∧
      ¬SoundPriorWrite (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5) ∧
        ¬SoundAll (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.legalWait_no_step`** — `formal/Ern/ControlFlow/Status.lean`. Sortie de `#check @Ern.ControlFlow.legalWait_no_step` :

```text
@legalWait_no_step : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → cfg.LegalWait l.ctx → False
```

Axiomes : `propext`.

**`Ern.ControlFlow.pendingReject_no_step`** — `formal/Ern/ControlFlow/Status.lean`. Sortie de `#check @Ern.ControlFlow.pendingReject_no_step` :

```text
@pendingReject_no_step : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → cfg.PendingReject l.ctx → False
```

Axiomes : `propext`.

**`Ern.ControlFlow.legalWait_not_pendingReject`** — `formal/Ern/ControlFlow/Status.lean`. Sortie de `#check @Ern.ControlFlow.legalWait_not_pendingReject` :

```text
@legalWait_not_pendingReject : ∀ {I : OpInterface},
  I.Regular → ∀ {cfg : Config I} {c : Nat}, cfg.LegalWait c → ¬cfg.PendingReject c
```

Axiomes : aucun.

**`Ern.ControlFlow.trapped_stays`** — `formal/Ern/ControlFlow/RefExec.lean`. Sortie de `#check @Ern.ControlFlow.trapped_stays` :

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

**`Ern.ControlFlow.noStep_cases`** — `formal/Ern/ControlFlow/Status.lean`. Sortie de `#check @Ern.ControlFlow.noStep_cases` :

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


### Phase A

Énoncé A19 (cité par A41) et énoncé A29 (cité par A39) :

**`Ern.ControlFlow.read_ok_pre`** — `formal/Ern/ControlFlow/EvalSafe.lean`. Sortie de `#check @Ern.ControlFlow.read_ok_pre` :

```text
@read_ok_pre : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {a c : Nat}
  {ls : List Nat} {w : KWritten (KernelOp.read a ls)} {o : EObs ks K (EReq.kernel (KernelOp.read a ls) w)}
  {st st' : EState},
  EvalStep ks L K T D (EReq.kernel (KernelOp.read a ls) w) c o st st' →
    T.readOK st.fst st.snd c a ls ∧ Read3Pre (st.fst.fst.view c) a ls
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ControlFlow.write_ok_pre`** — `formal/Ern/ControlFlow/EvalSafe.lean`. Sortie de `#check @Ern.ControlFlow.write_ok_pre` :

```text
@write_ok_pre : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {a c : Nat}
  {ls : List Nat} {w : KWritten (KernelOp.write a ls)} {o : EObs ks K (EReq.kernel (KernelOp.write a ls) w)}
  {st st' : EState},
  EvalStep ks L K T D (EReq.kernel (KernelOp.write a ls) w) c o st st' →
    T.writeOK st.fst st.snd c a ls w ∧ Write3Pre (st.fst.fst.view c) a ls
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ControlFlow.estep_state_result`** — `formal/Ern/ControlFlow/EvalResults.lean`. Sortie de `#check @Ern.ControlFlow.estep_state_result` :

```text
@estep_state_result : ∀ {I : OpInterface} {P : RealParams I} {R R' : ResultFn I},
  I.StepFunctional →
    ∀ {cfg cfg₁ cfg₂ : Config I} {l : StepLabel I}, EStep P R cfg l cfg₁ → EStep P R' cfg l cfg₂ → cfg₁.st = cfg₂.st
```

Axiomes : `propext`.

**`Ern.ControlFlow.EStep.op_state`** — `formal/Ern/ControlFlow/EvalMachine.lean`. Sortie de `#check @Ern.ControlFlow.EStep.op_state` :

```text
@EStep.op_state : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {c w : Nat} {r : I.Req}
  {o : I.Obs r}, EStep P R cfg (StepLabel.op c r o w) cfg' → I.step r c o cfg.st cfg'.st
```

Axiomes : `propext`.


Issues, pour toute fonction de résultat, donc pour celle de E9 (A72, A74) :

**`Ern.ControlFlow.elegalWait_no_step`** — `formal/Ern/ControlFlow/EvalMachine.lean`. Sortie de `#check @Ern.ControlFlow.elegalWait_no_step` :

```text
@elegalWait_no_step : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P R cfg l cfg' → cfg.LegalWait l.ctx → False
```

Axiomes : `propext`.

**`Ern.ControlFlow.ependingReject_no_step`** — `formal/Ern/ControlFlow/EvalMachine.lean`. Sortie de `#check @Ern.ControlFlow.ependingReject_no_step` :

```text
@ependingReject_no_step : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I}
  {l : StepLabel I}, EStep P R cfg l cfg' → cfg.PendingReject l.ctx → False
```

Axiomes : `propext`.

**`Ern.ControlFlow.etrapped_no_step`** — `formal/Ern/ControlFlow/EvalMachine.lean`. Sortie de `#check @Ern.ControlFlow.etrapped_no_step` :

```text
@etrapped_no_step : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P R cfg l cfg' → cfg.Trapped l.ctx → False
```

Axiomes : `propext`.

**`Ern.ControlFlow.etrapped_stays`** — `formal/Ern/ControlFlow/EvalExec.lean`. Sortie de `#check @Ern.ControlFlow.etrapped_stays` :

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

**`Ern.ControlFlow.eglobalStop_no_step`** — `formal/Ern/ControlFlow/EvalMachine.lean`. Sortie de `#check @Ern.ControlFlow.eglobalStop_no_step` :

```text
@eglobalStop_no_step : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  cfg.SomeTrapped → ¬EStepP P R TrapPolicy.globalStop cfg l cfg'
```

Axiomes : `propext`.

**`Ern.ControlFlow.erun_globalStop`** — `formal/Ern/ControlFlow/EvalClasses.lean`. Sortie de `#check @Ern.ControlFlow.erun_globalStop` :

```text
@erun_globalStop : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I}
  {tr : List (StepLabel I × Config I)},
  ERun P R TrapPolicy.globalStop cfg tr cfg' → cfg.SomeTrapped → tr = [] ∧ cfg' = cfg
```

Axiomes : `propext`.

**`Ern.ControlFlow.elocalStop_step_iff`** — `formal/Ern/ControlFlow/EvalMachine.lean`. Sortie de `#check @Ern.ControlFlow.elocalStop_step_iff` :

```text
@elocalStop_step_iff : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStepP P R TrapPolicy.localStop cfg l cfg' ↔ EStep P R cfg l cfg'
```

Axiomes : `propext`.

**`Ern.ControlFlow.estep_ctl_state`** — `formal/Ern/ControlFlow/EvalMachine.lean`. Sortie de `#check @Ern.ControlFlow.estep_ctl_state` :

```text
@estep_ctl_state : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {l : StepLabel I},
  EStep P R cfg l cfg' → ¬l.IsOp → cfg'.st = cfg.st
```

Axiomes : `propext`.

**`Ern.ControlFlow.estep_ctl`** — `formal/Ern/ControlFlow/EvalMachine.lean`. Sortie de `#check @Ern.ControlFlow.estep_ctl` :

```text
@estep_ctl : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {cfg cfg' : Config I} {c : Nat},
  EStep P R cfg (StepLabel.ctl c) cfg' →
    ∃ th,
      cfg.thr c = some th ∧
        cfg' = cfg.setThr c th.ctlStep ∧ cfg'.st = cfg.st ∧ ∀ (d : Nat), d ≠ c → cfg'.thr d = cfg.thr d
```

Axiomes : `propext`.

**`Ern.ControlFlow.evalClasses`** — `formal/Ern/ControlFlow/EvalInterface.lean`. Sortie de `#check @Ern.ControlFlow.evalClasses` :

```text
evalClasses : ∀ (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV) (r : EReq)
  (c : Nat) (o : EObs ks K r) (st : EState),
  ExactlyOne4 (∃ st', EvalStep ks L K T D r c o st st') (T.Permits r c st.fst st.snd ∧ refFail ks (r.toRef o) c st.fst)
    (¬T.Permits r c st.fst st.snd ∨ refReject ks L (r.toRef o) c (r.toRefObs o) st.fst)
    (T.Permits r c st.fst st.snd ∧ refNotEnabled L (r.toRef o) c st.fst)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.exit_finish_noFail`** — `formal/Ern/ControlFlow/EvalInterface.lean`. Sortie de `#check @Ern.ControlFlow.exit_finish_noFail` :

```text
@exit_finish_noFail : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV}
  (P : RealParams (evalInterface ks L K T D)) (c : Nat) (st : EState),
  (∀ (o : (evalInterface ks L K T D).Obs (EReq.kernel KernelOp.exit ())),
      ¬P.Fail (EReq.kernel KernelOp.exit ()) c o st) ∧
    ∀ (o : (evalInterface ks L K T D).Obs EReq.terminate), ¬P.Fail EReq.terminate c o st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.evalInterface_regular`** — `formal/Ern/ControlFlow/EvalInterface.lean`. Sortie de `#check @Ern.ControlFlow.evalInterface_regular` :

```text
evalInterface_regular : ∀ (ks : KShared) (L : MutexLayout) {K : TyContract},
  K.Inhabited → ∀ (T : TypeContracts) (D : DeferredV), (evalInterface ks L K T D).Regular
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.fronts_unique`** — `formal/Ern/ControlFlow/EvalClasses.lean`. Sortie de `#check @Ern.ControlFlow.fronts_unique` :

```text
@fronts_unique : ∀ {I : OpInterface} {cfg : Config I} {c : Nat} {r r' : I.Req},
  cfg.Fronts c r → cfg.Fronts c r' → r = r'
```

Axiomes : aucun.


Cas 41 sur l'instance enrichie et attente légale d'un `join` (A48, A68) :

**`Ern.ControlFlow.witness_local_typed`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_local_typed` :

```text
witness_local_typed : ∀ (D : DeferredV) (pol : TrapPolicy),
  WLocal.ok 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol = true ∧
    (WLocal.final 0 D (WLocal.progB 0 D 5) (WLocal.sched 0 D 4 5) pol).PendingReject 0 ∧
      WLocal.ok 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol = true ∧
        (WLocal.final 0 D (WLocal.progC 0 D) (WLocal.sched 0 D 7 9) pol).PendingReject 0 ∧
          (¬∃ o, o.val = 5) ∧ ¬∃ o, o.val = 9
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.witness_wait_class`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_wait_class` :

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


### Théorèmes cités par la table du corpus

Théorèmes du jalon 1 et de la phase A que la section 9 nomme pour les cas que cette phase ne
traite pas. Jalon 1 :

**`Ern.ControlFlow.witness_w1`** — `formal/Ern/ControlFlow/WitnessOutcomes.lean`. Sortie de `#check @Ern.ControlFlow.witness_w1` :

```text
witness_w1 : ∀ (pol : TrapPolicy),
  PreExec (availAll kFrames mutexLayout) pol W1.statics (W1.prog 0)
      ((refIExec kFrames mutexLayout).trace (availAll kFrames mutexLayout) pol
        (refInit kFrames mutexLayout W1.statics (W1.prog 0)) (mvs kFrames mutexLayout 0 3))
      (W1.final 0 3 pol) ∧
    (W1.final 0 3 pol).st.fst.I 0 = InitSt.moved ∧
      (W1.final 0 3 pol).PendingReject 0 ∧
        ¬(W1.final 0 3 pol).LegalWait 0 ∧
          ¬(W1.final 0 3 pol).Finished 0 ∧ Config.NoStep (availAll kFrames mutexLayout) pol (W1.final 0 3 pol)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.witness_w1_twin`** — `formal/Ern/ControlFlow/WitnessOutcomes.lean`. Sortie de `#check @Ern.ControlFlow.witness_w1_twin` :

```text
witness_w1_twin : ∀ (pol : TrapPolicy),
  (refIExec kFrames mutexLayout).ok (availAll kFrames mutexLayout) pol
        (refInit kFrames mutexLayout W1.statics (W1.prog 1)) (mvs kFrames mutexLayout 0 4) =
      true ∧
    (W1.final 1 3 pol).front? 0 = some (RefReq.kernel (KernelOp.read 1 [1])) ∧ (W1.final 1 4 pol).Finished 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.witness_w5`** — `formal/Ern/ControlFlow/WitnessOutcomes.lean`. Sortie de `#check @Ern.ControlFlow.witness_w5` :

```text
witness_w5 : ∀ (pol : TrapPolicy),
  W5.steps false 5 pol = [(0, StepTag.ctl), (0, StepTag.op), (0, StepTag.ctl), (0, StepTag.fail), (0, StepTag.ctl)] ∧
    (W5.final false 3 pol).front? 0 = some (RefReq.kernel (KernelOp.alloc 2 2 [(none, 0)])) ∧
      (W5.final false 4 pol).st.fst.I 0 = InitSt.moved ∧
        (W5.final false 4 pol).st.fst.I 1 = InitSt.init ∧
          (W5.final false 4 pol).st.fst.P.length = 3 ∧
            (W5.final false 5 pol).Finished 0 ∧
              W5.steps true 4 pol = [(0, StepTag.ctl), (0, StepTag.op), (0, StepTag.ctl), (0, StepTag.op)] ∧
                (W5.final true 4 pol).st.fst.P.length = 4 ∧ (W5.final true 4 pol).Finished 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.witness_w7`** — `formal/Ern/ControlFlow/WitnessOutcomes.lean`. Sortie de `#check @Ern.ControlFlow.witness_w7` :

```text
witness_w7 : ∀ (pol : TrapPolicy),
  tags ((refIExec kAtomic mutexLayout).trace (availAll kAtomic mutexLayout) pol W7.init [mv kAtomic mutexLayout 0 7]) =
      [(0, StepTag.op)] ∧
    (∀ (st' : SC × SyncReg × ArenaReg),
        LStep kAtomic mutexLayout (Label.cas 0 0 1 MemOrder.acqRel MemOrder.acquire (CasBranch.failure 7)) W7.init.st
            st' →
          st' = W7.init.st) ∧
      (W7.final false pol).Finished 0 ∧
        tags
              ((refIExec kAtomic mutexLayout).trace (availAll kAtomic mutexLayout) pol W7.init
                [mv kAtomic mutexLayout 0 7 true]) =
            [(0, StepTag.op)] ∧
          (W7.final true pol).Finished 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.witness_w8_twin`** — `formal/Ern/ControlFlow/WitnessOutcomes.lean`. Sortie de `#check @Ern.ControlFlow.witness_w8_twin` :

```text
witness_w8_twin : ∀ (pol : TrapPolicy),
  tags (W8.trace (Handler.cont Prog.skip) 7 pol) =
      [(0, StepTag.op), (0, StepTag.ctl), (0, StepTag.op), (0, StepTag.ctl), (0, StepTag.fail), (0, StepTag.ctl),
        (0, StepTag.op)] ∧
    (W8.final (Handler.cont Prog.skip) 7 pol).st.fst.stk 0 = [0] ∧ (W8.final (Handler.cont Prog.skip) 7 pol).Finished 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.soundAll_a`** — `formal/Ern/ControlFlow/LocalSoundness.lean`. Sortie de `#check @Ern.ControlFlow.soundAll_a` :

```text
soundAll_a : ∀ (v : Nat) (P : RealParams (refInterface W10.kA mutexLayout)) (pol : TrapPolicy),
  SoundAll P pol W10.statics (W10.progA v)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Phase A :

**`Ern.ControlFlow.derive_result`** — `formal/Ern/ControlFlow/EvalResults.lean`. Sortie de `#check @Ern.ControlFlow.derive_result` :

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

**`Ern.ControlFlow.witness_cas_contracts`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_cas_contracts` :

```text
witness_cas_contracts : (∃ o, o.val = (1, true)) ∧
  (∃ o, o.val = (0, false)) ∧
    (¬∃ o, o.val = (1, false)) ∧ (∃ o, o.val = (1, true)) ∧ (∃ o, o.val = (0, false)) ∧ ∃ o, o.val = (1, false)
```

Axiomes : `propext`.

**`Ern.ControlFlow.witness_cas_failure`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_cas_failure` :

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

**`Ern.ControlFlow.witness_controller_access`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_controller_access` :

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

**`Ern.ControlFlow.witness_mixed_region`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_mixed_region` :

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

**`Ern.ControlFlow.witness_observe_atomic`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_observe_atomic` :

```text
witness_observe_atomic : ∀ (pm : ProviderMeta) (D : DeferredV) (V : VStore)
  (o : EObs kAtomic wK (EReq.kernel (KernelOp.read 1 [1]) ())),
  (∃ st', EvalStep kAtomic mutexLayout wK wT D (EReq.kernel (KernelOp.read 1 [1]) ()) 0 o ((v1, [], []), V) st') ∧
    (∀ (st' : EState),
        ¬SafeStep pm kAtomic mutexLayout wK wT D (EReq.kernel (KernelOp.read 1 [1]) ()) 0 o ((v1, [], []), V) st') ∧
      ∃ st', SafeStep pm kAtomic mutexLayout wK wT D (EReq.kernel (KernelOp.read 0 [1]) ()) 0 o ((v0, [], []), V) st'
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ControlFlow.witness_region_product`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_region_product` :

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

**`Ern.ControlFlow.witness_rmw_result`** — `formal/Ern/ControlFlow/EvalWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_rmw_result` :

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


## 7. Inventaires

### Entrées et sorties de `VDom` par opération (A35)

Par famille (`domFam`), ce que le théorème établit :

| Famille | Entrées dans `VDom` | Sorties de `VDom` | Théorème |
|---|---|---|---|
| `keeps` | aucune | aucune | `lstep_keeps`, `Keeps.vdom` |
| `loses` | seulement une feuille qui détenait une autorité stockée, déjà `Init` et utilisable : fin de `StoredAccess` | possibles : `Uninit`, inutilisabilité de la place, passage à `StoredAccess` | `lstep_loses`, `Loses.noGain` |
| `writes` | une feuille non `Atomic` écrite | aucune | `lstep_writes`, `writeAcc_write` |
| `other` | non prouvé ; observé : contenu transféré depuis une source `Init` | non prouvé ; observé : `Moved` | exécutions concrètes |

Par opération :

| Opération | Clause | Famille | Entrée | Sortie | Théorème ou témoin |
|---|---|---|---|---|---|
| `derive` | S1 §60 | `keeps` | — | — | `derive_keeps` |
| `split` | S1 §61 | `keeps` | — | — | `split_keeps` |
| `read` (O9) | S1 §66 | `keeps` | — | — | `read_keeps` |
| `pin`, `unpin` | S1 §74, §75 | `keeps` | — | — | `pin_keeps`, `unpin_keeps` |
| `depend` (O5) | S1 §64 | `keeps` | — | — | `depend_keeps` |
| `join` | C8 | `keeps` | — | — | `join_keeps` |
| `readShared` | C37 | `keeps` | — | — | `readShared_keeps` |
| `release` (O3) | S1 §62 | `loses` | fin de `StoredAccess` | — | `release_loses` ; `witness_residual_read` |
| `store` (O8) | S1 §65 | `loses` | — | passage à `StoredAccess` | `store_loses` ; `witness_store_leaf` |
| sortie de cadre | S1 §73 ; C6 | `loses` | fin de `StoredAccess` | inutilisabilité | `exit_loses` ; `witness_dead_place` |
| `endUse` (O12) | S1 §69 | `loses` | fin de `StoredAccess` | `Uninit`, inutilisabilité | `endUse_loses` |
| `free` | S1 §70 | `loses` | fin de `StoredAccess` | inutilisabilité | `free_loses` |
| `terminate` | C7 | `loses` | fin de `StoredAccess` | inutilisabilité | `terminate_loses` |
| `issue` | S1 §77 | `loses` | — | passage à `StoredAccess` de la destination | `issue_loses` |
| `reset` | S1 §78 | `loses` | fin de `StoredAccess` | — | `reset_loses` |
| `unlock` | C17 | `loses` | fin de `StoredAccess` | — | `unlock_loses` |
| `deriveSync`, `acquire` | C15, C16 | `loses` (conserve) | — | — | `deriveSync_keeps`, `acquire_keeps` |
| `newMutex`, `resetLock` | C13, C18 | `loses` (conserve) | — | — | `newMutex_keeps`, `resetLock_keeps` |
| `newArena` | S1 §76 | `loses` (conserve) | — | — | `newArena_keeps` |
| `write` (O10) | S1 §67 | `writes` | écriture | — | `write_set`, `writeAcc_write` |
| `writeShared` (O11), noyau et concurrent | S1 §68 ; C39 | `writes` | écriture | — | `writeShared_set`, `lstep_writeShared` |
| CAS | C39 | `writes` | écriture (succès) ; rien (échec) | — | `lstep_cas_success`, `lstep_cas_failure` |
| `transfer` (O4) | S1 §63 | `other` | destination, depuis une source `Init` | source `Moved` | `transfer_source_moved`, `transfer_step_store` ; `witness_dead_place`, `witness_transfer_typed` |
| `spawn` par valeur | C5 | `other` | comme `transfer` | comme `transfer` | aucun : l'exécuteur ne suit pas cette requête |
| entrée de cadre | S1 §72 | `other` | — (locaux créés `Uninit`) | — | observé dans `witness_dead_place` |
| `alloc` | S1 §71 | `other` | — (la feuille allouée entre par son écriture) | — | `witness_place_root` |
| `spawn` | C4 | `other` | — | — | observé dans les témoins à graphe |

Dans la colonne « Entrée », « fin de `StoredAccess` » dit ce que la famille permet au plus ; le
théorème ne dit pas qu'une telle entrée a lieu. Aucune entrée ni sortie hors de la liste attendue
n'a été trouvée sur les familles traitées. Les lignes `other` sont des observations sur des
exécutions, non des théorèmes ; `transfer_source_moved` et `transfer_step_store` sont des
théorèmes sur le pas de `transfer`, qui ne donnent pas l'inventaire complet de ses entrées.

### Effet de E11 par famille différée

`storeD` applique le même principe aux seize familles : restriction à `VDom(s')` ; conservation
du contenu d'une feuille qui reste ; contenu résiduel pour une feuille qui cesse d'être
`StoredAccess` ; contenu de la source pour une autre feuille entrante qui en a une.

| Famille différée | Effet sur `V` | `VInv` |
|---|---|---|
| `transfer` | la source sort (`Moved`) et perd son contenu ; la destination entrante reçoit le contenu de sa feuille source | réduction exacte (`vinv_iff_entryCovered`) ; échoue sans `H-xfer` (`witness_atomic_transfer`) ; non prouvé sous `H-xfer` |
| `store` (O8) | la cible sort et perd son contenu | `step_vinv` |
| `release` | la feuille détentrice de l'autorité libérée peut entrer, avec le contenu résiduel | `step_vinv` |
| sortie de cadre, `endUse`, `free`, `terminate` | les feuilles qui meurent ou deviennent `Uninit` sortent ; entrée résiduelle possible | `step_vinv` |
| `spawn` par valeur | comme `transfer`, par le premier transfert qui a une source | réduction exacte ; non prouvé ; aucune exécution |
| `issue` | la destination sort si elle était dans le domaine | `step_vinv` |
| `reset`, `unlock` | entrée résiduelle possible | `step_vinv` |
| `deriveSync`, `acquire`, `newMutex`, `resetLock`, `newArena` | domaine et contenus inchangés | `step_vinv` |

### Paires de pas commutantes et non commutantes (A59)

| Paire de pas de contextes distincts | Statut | Théorème ou témoin |
|---|---|---|
| deux pas qui conservent l'état de l'instance et ne créent pas de contexte | commutent à l'égalité des états, magasins, observations et résultats | `neutral_commute`, `estep_neutral_commute` |
| en particulier deux lectures ordinaires, deux `readShared`, une de chaque | commutent | `read_neutral`, `readShared_neutral` |
| deux `derive` sur des feuilles disjointes | ne commutent pas à l'égalité : identités, résultats et états finaux dépendent de l'ordre | `witness_derive_order` |
| deux pas créateurs d'identité (autorités, places, cadres, contextes, obligations d'épinglage) | même obstacle attendu ; non établi au-delà de `derive` | — |
| un pas qui change l'état et un pas neutre | ni prouvé ni réfuté | — |
| deux pas qui changent l'état sur des feuilles disjointes, sans création d'identité | ni prouvé ni réfuté | — |
| deux écritures de la même feuille non `Atomic` | ne commutent pas : `V` garde la dernière de la trace | `witness_trace_order` et son jumeau, qui diffèrent par l'ordre de deux telles écritures et par le contenu lu |

Les registres (`SyncReg`, `ArenaReg`) n'ont pas été examinés.

### Formes d'évaluation de B1.4.8 (J2-T11)

Comment `Prog` exprime chaque forme dans le fragment. Les valeurs locales sont des entiers
naturels ; l'environnement d'un contexte est `Env := Nat → Nat`.

| Forme | Expression dans `Prog` | Conversions de mode | Ce qui n'est pas exprimé |
|---|---|---|---|
| valeurs locales | variables de `Env` ; liées par le champ `bind` d'un `op` ou d'un `spawn` ; un résultat à plusieurs composantes est lié à des variables consécutives (`Env.bindRes`) | une valeur locale devient opérande parce que requêtes, conditions et contenus écrits sont des fonctions de `Env` | valeurs composées ; un résultat n'est pas lié aux locaux d'un `frame` |
| désignations et projections | une désignation est un identifiant d'accès et une liste de feuilles, arguments de la requête, calculés depuis `Env` | aucune : désigner n'est pas un pas | projection de champ, indexation, chemin : pas de structure de place composée dans les requêtes ; le cas 36 choisit entre deux requêtes par un `ite` |
| lecture O9 | `op` de requête `read a ls` ; résultat : une composante par feuille (`readValsB`) | place vers valeur : c'est le pas de lecture, explicite | lecture sous un autre type que le type déclaré (E13 l'étudie par contrat) |
| `readShared` | `op` de requête `readShared a l ord` ; résultat : l'observation | idem | — |
| écriture O10 | `op` de requête `write a ls` avec les contenus par feuille, fonctions de `Env` | valeur vers place : c'est le pas d'écriture | — |
| écriture O11 | `op` de requête `writeShared a ls` (noyau) ou `store a ls ord` (concurrent) | idem | — |
| production en destination | pas de forme propre : une suite de `write` composée par `seq` | — | évaluation en place d'un agrégat ; étapes de construction partielle liées à une destination |
| copie | `read` puis `write` du contenu lié (`witness_copy`) | place vers valeur, puis valeur vers place | contrat de copie d'un type : le fragment n'en a pas |
| O4 | `op` de requête `transfer` | aucune : la requête n'a ni observation ni résultat | la valeur transférée d'une feuille `Atomic` (A40) |
| C5 | `spawn` dont la requête de création est un `spawn` par valeur | — | exprimable dans `Prog`, non exécutable par l'exécuteur de la phase A |
| dérivation, `split` | `op` de requête `derive`, `split` ; résultat : l'identité créée | le résultat est un nom, non un droit | — |
| `store` (O8) | `op` de requête `store` du noyau | — | — |
| `issue` | `op` de requête `issue` | — | exprimable, non exécutable par l'exécuteur |
| résultats administratifs | identités rendues par `derive`, `split`, `pin` (E9), `alloc`, `spawn`, et celles de la phase A | liées par `bind` comme des valeurs locales | — |
| invocation | — | — | non exprimée : `Prog` n'a ni procédure ni appel ; relève de B4 et B6 |
| calcul local | fonctions Lean de `Env` dans les arguments d'une construction ; aucun pas | — | opérateur local partiel : un calcul local est total par construction |
| choix conditionnel | `ite b p q`, `b : Env → Bool` (A71) | valeur locale vers contrôle | condition lue directement dans une place : il faut un pas de lecture avant |
| RMW, CAS | `op` de requête `rmw`, `cas` ; résultats de la phase A | — | — |

`Prog.seq` fixe un ordre entre deux sous-programmes : c'est un dispositif de la formalisation.
Aucun énoncé général de cette phase ne dépend d'un ordre entre évaluations indépendantes :
`estep_ite`, `estep_op_dependency` et `singleOp_fronts` portent sur une construction, et les
énoncés sur les traces sont quantifiés sur la trace. Les témoins sont des programmes séquencés ;
leurs verdicts portent sur ces programmes et sur les ordonnancements donnés.


## 8. Témoins

Chaque témoin établit la non-vacuité d'une conjonction ; aucun ne remplace une preuve générale.
Les témoins sont des exécutions concrètes : programme, ordonnancement, trace suivie par
l'exécuteur de la phase A, et, pour les témoins à graphe, un graphe fini de la référence. Les
conjonctions sont décidées par `decide +kernel` ou prouvées à partir de telles décisions.

### Table

| Témoin | Pour | Ce qu'il établit | Jumeau |
|---|---|---|---|
| `witness_store_init` | `H-init` ; E10 | un état initial avec `VInv`, `VValid` et l'unicité ; le domaine est exactement les feuilles 3, 4, 5 | — |
| `witness_atomic_stored` | A33 | une feuille `Atomic` qui détient une autorité stockée, dans un état atteint | — (contre-exemple) |
| `witness_place_root` | J2-T04, racine détenue par une place | après `alloc`, la feuille propriétaire détient une racine, n'est pas `StoredAccess`, reste dans le domaine ; la feuille allouée entre par son écriture ; le contenu de la feuille du fournisseur est conservé | — |
| `witness_dead_place` | J2-T04, place morte ; A35 | après la sortie du cadre, une feuille `Init` d'une place inutilisable, hors du domaine, sans contenu ; avant, le contenu transféré est lu dans la destination | — |
| `witness_atomic_transfer` | A40 ; `H-xfer` | `transfer` `Atomic` → non `Atomic` accepté ; la destination entre dans `VDom` sans contenu ; deux exécutions de contenus 0 et 1 ont les mêmes magasins | `witness_transfer_typed` |
| `atomic_store_blind`, `step_store_determined` | A40 | l'état enrichi ne garde pas le contenu d'une feuille `Atomic` ; aucun effet différé ne distingue les deux exécutions | — |
| `witness_store_leaf` | cas 23 | `store` (O8) sur une feuille de `VDom` : elle sort du domaine, la lecture rend le nom | rejeté : la cible détient déjà une autorité active (S1 §65.2) |
| `witness_residual_read` | A43, A44 ; cas 10, 34 | un contenu résiduel non valide entre dans `V` ; sa lecture est `reject` par le contrat | contenu résiduel valide : la lecture rend 1 |
| `witness_stored_write` | A45 ; cas 30 | `write` d'une feuille `StoredAccess` : préconditions de la référence tenues, `reject` par le contrat de E12 ; `ok` sous les contrats triviaux, et `VInv` échoue | `write` d'une feuille du domaine |
| `witness_shared_write_stored` | A46 | `store` concurrent d'une feuille `Synchronized` qui détient une autorité : `ok`, `VInv` échoue | `witness_domain_run` |
| `witness_copy` | A47 ; cas 8, 24 | copie par `read` puis `write` : la source garde son contenu, la destination le reçoit | — |
| `witness_name_copy` | A47 ; cas 24 | copie d'un nom : aucune autorité, aucun détenteur ne change | — |
| `witness_stale_name` | A48 ; cas 10, 21 | le nom d'une autorité libérée : `derive` de classe `reject` | sans `release` : `derive` réussit |
| `witness_read_contract` | A42 | même lecture, même état hérité : un pas avec un contenu valide, `reject` avec un contenu non valide | l'un pour l'autre |
| `witness_valid_writes` | `H-wfw` | `EReq.ValidWrites` vaut sur une trace, échoue sur une autre ; un RMW qui conserve la validité, un qui ne la conserve pas | l'un pour l'autre |
| `witness_domain_run` | A36 ; `SharedWriteFree` | une exécution dont tous les pas satisfont `DomStep` ; `erun_vinv` appliqué | `witness_shared_write_stored` |
| `witness_transfer_typed` | `H-xfer` | un `transfer` entre deux feuilles de même classe et de même type satisfait `XferTyped` | `witness_atomic_transfer` |
| `witness_locally_wf` | `H-lwf` | un programme à une opération, `LocallyWF` sur toutes ses pré-exécutions, toute instance, toute fonction de résultat | le programme qui écrit 2 ne l'est pas |
| `witness_two_writers`, `witness_two_writers_same` | A53 ; cas 2 | deux exécutions de même programme, même ordonnancement, même projection ; lectures 1 et 0 | l'une pour l'autre |
| `witness_values_not_carried` | A57 | un graphe qui satisfait `Corresponds`, `StepOrders`, `UnitLeaf` et pas `ValueCorr`, pour une trace qu'un autre graphe justifie | l'autre graphe |
| `witness_crossed_writes`, `witness_crossed_safe` | A52 ; cas 7 | exécution cohérente, `ValueCorr`, `SafeConcurrentTrace`, sans course ; `x = 1` et `y = 1` | — |
| `witness_trace_order` | A55, A54 ; cas 11 | `V` suit la trace ; `H-ord` vaut ; le contenu lu n'est pas celui du pas maximal pour `≺` | `witness_trace_order_twin` |
| `witness_cycle_through_store` | A65 b, A67 a, A60 ; cas 42 | toutes les prémisses de `propagation` sauf l'ordre ; observation 1, valeurs initiales 0 | `witness_store_ordered` |
| `witness_invalid_through_store` | A65 a ; cas 42 | contrat de lecture trivial : observation 2, non valide | `witness_store_ordered` |
| `witness_store_ordered` | A63, A66 | toutes les prémisses de `propagation`, l'ordre compris ; conclusion appliquée | — |
| `witness_cycle_safe`, `witness_store_safe` | A65, A66, A69 | les deux exécutions sont des `SafeConcurrentTrace` sans course | l'une pour l'autre |
| `witness_sync_unordered` | A69 | paire non exclusive sur une feuille `Synchronized`, `hb` dans le sens inverse de la trace, dans une `SafeConcurrentTrace` | — (contre-exemple) |
| `witness_reads_initial_write` | A67 a ; cas 40, 1 | pré-exécution typée, projection d'une exécution, hors de `EPriorWrite` | `witness_prior_write_trace` |
| `witness_prior_write_trace`, `prior_write_no_graph` | A67 b ; cas 40 | trace de `EPriorWrite` qu'aucun graphe ne justifie, sous deux réserves | — |
| `witness_initial_write_justifies` | A67 b | la réserve sur les écritures initiales est nécessaire | — |
| `witness_write_cover_needed` | A67 b | la prémisse `WriteCovered` est nécessaire pour un RMW | — |
| `witness_zero_size` | A56 | feuille `Atomic` de taille nulle : observation 1 ou 0, même graphe | l'une pour l'autre |
| `witness_grouping_cycle` | A61 | graphe cohérent, un pas à deux événements, cycle 0, 1, 2, 0 sur les pas | — |
| `witness_derive_order` | A59, A62 | deux `derive` de deux contextes : identités 3 et 4 selon l'ordre | les deux ordres |
| `witness_unselected_reject` | A71 ; cas 33 | la branche non sélectionnée ne présente aucun pas | l'autre sélection : devant la lecture `reject` |
| `witness_guarded_access` | A72 ; cas 36 | avec la garde, l'exécution finit pour chaque valeur valide de l'indice | sans la garde, pour 1 : requête `reject` pendante |
| `witness_join_kept` | A68 ; cas 41 | `join` d'une identité gardée depuis sa création : trois entrelacements complets ; attente légale, pas de `reject` | programme (c) de `witness_local_typed` (phase A) |

L'habitation des prémisses nommées et des prémisses de plus est en section 4.

Ce que les témoins ne montrent pas : aucune exécution n'a de `spawn` par valeur, d'arène, de mutex
de référence, ni de pas à deux unités ; aucun témoin à graphe n'a de `transfer`.

### Sources

#### `formal/Ern/ControlFlow/StoreWitnessBase.lean`

```lean
import Ern.ControlFlow.StoreEffect

/-!
# Evaluation model: shared material of the witnesses on the logical store

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.5. The design text is not normative; the frozen specifications prevail.

A typed contract with a non-`Atomic` leaf of a restricted type, the enriched instance on the
statics of `kAtomic` for chosen type contracts, deferred effect and initial store, and the
executor of the enriched instance with the completed result function.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The types of the leaves of the witnesses: the `Atomic` leaves 1 and 2 of `kAtomic` and the
leaf 5, which has no discipline, hold the values below 2; the type of every other leaf admits
every value. -/
def bTy (l : Nat) : Nat := if l = 1 ∨ l = 2 ∨ l = 5 then 2 else 0

/-- The typed contract of the witnesses on `kAtomic`, with a strong compare-and-exchange. -/
abbrev bK : TyContract := natContract bTy true

/-- The type contracts of the fragment on the witnesses (`domContracts`). -/
abbrev bT : TypeContracts := domContracts kAtomic bK

/-- The deferred effect of the fragment on the witnesses, for the residual content `n`, the same
for every authority and every leaf. -/
abbrev bD (n : Nat) : DeferredV := storeD kAtomic fun _ _ => n

/-- The enriched instance of the witnesses, for type contracts `T` and a deferred effect `D`. -/
abbrev bI (T : TypeContracts) (D : DeferredV) : OpInterface :=
  evalInterface kAtomic mutexLayout bK T D

/-- The initial logical store of the witnesses: the content 0 for the leaves 3, 4 and 5 of the
statics of `kAtomic`, which are usable, `Init`, not `Atomic` and hold no stored authority. -/
def bV0 : VStore := fun l => if l = 3 ∨ l = 4 ∨ l = 5 then some 0 else none

variable (T : TypeContracts) (D : DeferredV)

/-- An operation with a fixed ordinary request, an optional binding of its result, and the failure
handling `trap`. -/
def brq (r : EReq) (hr : eKind r = .plain := by rfl) (x : Option Nat := none) : Prog (bI T D) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) x .trap

/-- A move of context `c` supplying the value `g l` for the unit `l`. -/
def bmv (c : Nat) (g : Nat → Nat := fun _ => 0) : Move (bI T D) :=
  ⟨c, natPick kAtomic bTy true g false⟩

/-- The initial configuration of a program on the statics of `kAtomic`, with the logical store
`V₀`. -/
def bInit (V₀ : VStore) (p : Prog (bI T D)) : Config (bI T D) :=
  evalInit kAtomic mutexLayout bK T D atomicStatics V₀ p

/-- The executor follows the schedule, with the completed results and no realization failure. -/
def bOk (V₀ : VStore) (p : Prog (bI T D)) (ms : List (Move (bI T D))) (pol : TrapPolicy) : Bool :=
  (evalIExec kAtomic mutexLayout bK T D).eok (noRealFail (bI T D))
    (evalResultB kAtomic mutexLayout bK T D) pol (bInit T D V₀ p) ms

/-- The trace of that run. -/
def bTrace (V₀ : VStore) (p : Prog (bI T D)) (ms : List (Move (bI T D))) (pol : TrapPolicy) :
    List (StepLabel (bI T D) × Config (bI T D)) :=
  (evalIExec kAtomic mutexLayout bK T D).etrace (noRealFail (bI T D))
    (evalResultB kAtomic mutexLayout bK T D) pol (bInit T D V₀ p) ms

/-- The last configuration of that run. -/
def bFinal (V₀ : VStore) (p : Prog (bI T D)) (ms : List (Move (bI T D))) (pol : TrapPolicy) :
    Config (bI T D) :=
  (evalIExec kAtomic mutexLayout bK T D).efinal (noRealFail (bI T D))
    (evalResultB kAtomic mutexLayout bK T D) pol (bInit T D V₀ p) ms

variable {T D}

/-- A schedule the executable check follows gives an enriched pre-execution with the completed
results (B1.1.8, B1.4.1.1). -/
theorem bPreExec {V₀ : VStore} {p : Prog (bI T D)} {ms : List (Move (bI T D))} {pol : TrapPolicy}
    (h : bOk T D V₀ p ms pol = true) :
    EPreExec (noRealFail (bI T D)) (evalResultB kAtomic mutexLayout bK T D) pol atomicStatics
      V₀ p (bTrace T D V₀ p ms pol) (bFinal T D V₀ p ms pol) :=
  IExec.erun_of_ok _ _ _ h

/-- The domain of a store given on the places of the statics of `kAtomic` is `VDom` when it is on
the seven places: no other identity is a usable place. -/
theorem vinv_of_seven {s : SC} {V : VStore} (hP : s.P.length = 7)
    (h : ∀ l, l < 7 → ((V l).isSome = true ↔ VDom kAtomic s l))
    (hV : ∀ l, 7 ≤ l → V l = none) : VInv kAtomic s V := by
  intro l
  by_cases hl : l < 7
  · exact h l hl
  · have hn : V l = none := hV l (Nat.le_of_not_lt hl)
    rw [hn]
    refine ⟨fun h' => Bool.noConfusion h', fun hd => ?_⟩
    have := hd.2.1.lt
    exact absurd (hP ▸ this) hl

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/StoreWitnesses.lean`

```lean
import Ern.ControlFlow.StoreFamilies
import Ern.ControlFlow.StoreWitnessBase

/-!
# Evaluation model: witnesses on the domain of the logical store and on the type contracts

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4, B1.4.3
and B1.4.5. The design text is not normative; the frozen specifications prevail.

Each witness is a concrete execution of the enriched instance on the statics of `kAtomic`,
obtained by the executor: it establishes that a conjunction is inhabited, and replaces no general
statement. The verdict each witness is compared with comes from the clause it cites.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- A state none of whose authorities is derived has the uniqueness of the stored authority of a
leaf: it has no stored authority (Spec 1 §65.1). -/
theorem storedUnique_of_roots {s : SC} (h : ∀ y ∈ s.A, y.origin = none) : StoredUnique s :=
  fun _ _ _ ha _ => by
    obtain ⟨y, hy, _, ho, _⟩ := storedBy_iff.1 ha
    exact absurd (h y (List.mem_of_getElem? hy)) ho

/-- Sequential composition of a list of programs. -/
def bseq {I : OpInterface} : List (Prog I) → Prog I
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (bseq ps)

/-- The schedule of `n` moves of context 0. -/
def bsched (T : TypeContracts) (D : DeferredV) (n : Nat) : List (Move (bI T D)) :=
  List.replicate n (bmv T D 0)

/-- The executor follows `n` moves of context 0. -/
abbrev bRuns (T : TypeContracts) (D : DeferredV) (V₀ : VStore) (p : Prog (bI T D)) (n : Nat)
    (pol : TrapPolicy) : Prop :=
  bOk T D V₀ p (bsched T D n) pol = true

/-- The configuration after `n` moves of context 0. -/
abbrev bAfter (T : TypeContracts) (D : DeferredV) (V₀ : VStore) (p : Prog (bI T D)) (n : Nat)
    (pol : TrapPolicy) : Config (bI T D) :=
  bFinal T D V₀ p (bsched T D n) pol

/-- An initial logical store of the witnesses: the content 1 for the leaves 3, 4 and 5 of the
statics of `kAtomic`. -/
def bV1 : VStore := fun l => if l = 3 ∨ l = 4 ∨ l = 5 then some 1 else none

/-- The trivial type contracts on the witnesses (`fragContracts`). -/
abbrev fT : TypeContracts := fragContracts kAtomic bK

/-! ## The initial state (B1.4.1.4) -/

/-- **Witness: an initial state with the domain invariant, valid contents and the uniqueness**
(B1.4.1.4; Spec 1 §65.2). On the statics of `kAtomic`, the store `bV1` has exactly the leaves 3, 4
and 5 for domain, which are the usable `Init` leaves that are not `Atomic`; its contents are valid
for the declared types; no authority of the initial state is derived. The initial configuration
of every program has this state. -/
theorem witness_store_init :
    VInv kAtomic v0 bV1 ∧ VValid bK bV1 ∧ StoredUnique v0 ∧
    ∀ (T : TypeContracts) (D : DeferredV) (p : Prog (bI T D)),
      (bInit T D bV1 p).st = ((v0, [], []), bV1) := by
  refine ⟨vinv_of_seven rfl (by decide +kernel) fun l hl => ?_, fun l v h => ?_,
    storedUnique_of_roots (by decide +kernel), fun _ _ _ => rfl⟩
  · unfold bV1
    split
    · rename_i h
      rcases h with rfl | rfl | rfl <;> exact absurd hl (by decide)
    · rfl
  · unfold bV1 at h
    split at h
    · rename_i hl
      cases h
      rcases hl with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (by decide : (1 : Nat) < 2)
    · cases h

/-! ## An `Atomic` leaf holding a stored authority (Spec 1 §65.2; C35) -/

namespace WAtomStored

/-- `derive` of an authority over leaf 2, then `store` of it into the `Atomic` leaf 1. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 1) ())]

end WAtomStored

/-- **Witness: an `Atomic` leaf that holds a stored authority** (Spec 1 §65.2; C35; B1.4.1.4). The
reference machine accepts the `store` of a derived authority into the `Atomic` leaf 1 of
`kAtomic`: in the state reached, leaf 1 is a usable `Init` leaf, `Atomic`, and holds an active
derived authority. The classes `Atomic` and `StoredAccess` are not disjoint on the reached
states. -/
theorem witness_atomic_stored (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol ∧ AtomicLeaf kAtomic 1 ∧
    StoredAccess (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.1.1 1 ∧
    isLeaf (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.1.1.P 1 ∧
    (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.1.1.flat.Usable 1 ∧
    (bAfter bT (bD 0) bV1 (WAtomStored.prog bT (bD 0)) 4 pol).st.1.1.I 1 = .init := by
  cases pol <;> decide +kernel

/-! ## A root authority held by a place; provider metadata (Spec 1 §71; B1.4.1.4) -/

namespace WRoot

/-- `alloc` with the provider 4 and the owner 5, a write and a read of the allocated leaf, a read
of the owner leaf and a read of the provider leaf. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.alloc 4 5 [(none, 0)]) ()),
    brq T D (.kernel (.write 1 [7]) fun _ => 9),
    brq T D (.kernel (.read 1 [7]) ()) rfl (some 0),
    brq T D (.kernel (.read 0 [5]) ()) rfl (some 1),
    brq T D (.kernel (.read 0 [4]) ()) rfl (some 2)]

end WRoot

/-- **Witness: a root authority held by a place, and the leaves of a provider** (Spec 1 §71;
B1.4.1.4). After `alloc`, the root authority of the allocated storage is held by the owner leaf
5; it has no origin, so leaf 5 holds no stored authority: it is in the domain, with its ordinary
content, which a read returns. The allocated leaf 7 enters the domain by its write (Spec 1 §59).
The provider leaf 4 is in the domain after `alloc`, with the content it had before, which a read
returns: the logical store keeps the content of a provider leaf across `alloc`. -/
theorem witness_place_root (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol ∧
    OptP ((bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.1.1.A[1]?)
      (fun y => y.active = true ∧ y.origin = none ∧ y.holder = .place 5) False ∧
    ¬ StoredAccess (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.1.1 5 ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.1.1 5 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.2 5 = some 1 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).envAt 0 1 = some 1 ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.1.1 7 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.2 7 = some 9 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).envAt 0 0 = some 9 ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.1.1 4 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.2 4 = some 1 ∧
    (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).envAt 0 2 = some 1 := by
  cases pol <;> decide +kernel

/-! ## Transfer of a content; a dead place (Spec 1 §63, §73; B1.4.5) -/

namespace WDead

/-- In a frame with one local leaf, of identity 7: `transfer` of leaf 5 into the local, a read of
the local, then the frame exit. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [5] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [1] [(none, 0)]) (), rfl⟩) .trap
      (bseq [brq T D (.kernel (.transfer 5 7) ()),
        brq T D (.kernel (.read 2 [7]) ()) rfl (some 0)])]

end WDead

/-- **Witness: the transfer of a content, and an `Init` leaf of an unusable place** (Spec 1 §63,
§73; B1.4.5). After the `transfer` of leaf 5 into the local leaf 7, leaf 7 is in the domain with
the content of leaf 5, which a read returns, and leaf 5 is `Moved` and out of the store. After the
frame exit, leaf 7 is still an `Init` leaf, its place is not usable, it is not in the domain and
the store has no content for it: the usability condition of the domain is not implied by the
others. -/
theorem witness_dead_place (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol ∧
    bRuns bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.1.1 7 ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.2 7 = some 1 ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).envAt 0 0 = some 1 ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.1.1.I 5 = .moved ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 8 pol).st.2 5 = none ∧
    isLeaf (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.1.1.P 7 ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.1.1.I 7 = .init ∧
    ¬ (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.1.1.flat.Usable 7 ∧
    ¬ VDom kAtomic (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.1.1 7 ∧
    (bAfter bT (bD 0) bV1 (WDead.prog bT (bD 0)) 9 pol).st.2 7 = none := by
  cases pol <;> decide +kernel

/-! ## Transfer of an `Atomic` content into a leaf that is not `Atomic` (Spec 1 §63; B1.4.5) -/

/-- A concurrent `store` on `Atomic` leaves does not change the enriched state beyond what its
label says: two stores of the same region with different contents, from the same state, reach
the same state. The enriched state does not record the content of an `Atomic` leaf (B1.4.1.4). -/
theorem atomic_store_blind {ks : KShared} {L : MutexLayout} {K : TyContract}
    {T : TypeContracts} {D : DeferredV} {a c : Nat} {ls : List Nat} {ord : Option MemOrder}
    {w w' : Nat → Nat} {st st₁ st₂ : EState} (ha : ∀ l ∈ ls, AtomicLeaf ks l)
    (h₁ : EvalStep ks L K T D (.store a ls ord w) c () st st₁)
    (h₂ : EvalStep ks L K T D (.store a ls ord w') c () st st₂) : st₁ = st₂ := by
  have e : st₁.1 = st₂.1 := lstep_det h₁.2.1 h₂.2.1
  have key : ∀ (w : Nat → Nat) (s' : RefState),
      updateV (K := K) ks D (.store a ls ord w) c () st.1 s' st.2 = st.2 := by
    intro w s'
    funext l
    show (match (if l ∈ ls then some (w l) else none : Option Nat) with
      | some w => if AtomicLeaf ks l then st.2 l else some w
      | none => st.2 l) = st.2 l
    split
    · rename_i x hx
      split at hx
      · rename_i hm
        simp [ha l hm]
      · cases hx
    · rfl
  exact Prod.ext e (by rw [h₁.2.2, h₂.2.2, key, key])

/-- The store after a step is a function of the request, the context, the observation, the
states before and after and the store before: two steps that agree on these agree on the store,
whatever the deferred effect (B1.4.5). -/
theorem step_store_determined {ks : KShared} {L : MutexLayout} {K : TyContract}
    {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st₁ st₂ : EState} (h₁ : EvalStep ks L K T D r c o st st₁)
    (h₂ : EvalStep ks L K T D r c o st st₂) : st₁.2 = st₂.2 := by
  rw [h₁.2.2, h₂.2.2, lstep_det h₁.2.1 h₂.2.1]

namespace WAtomXfer

/-- A concurrent `store` of the content `v` into the `Atomic` leaf 1, then, in a frame with one
local leaf of identity 7, the `transfer` of leaf 1 into the local, which is not `Atomic`. -/
def prog (T : TypeContracts) (D : DeferredV) (v : Nat) : Prog (bI T D) :=
  bseq [brq T D (.store 0 [1] (some .relaxed) fun _ => v),
    brq T D (.kernel (.derive 0 [1] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [1] [(none, 0)]) (), rfl⟩) .trap
      (brq T D (.kernel (.transfer 1 7) ()))]

end WAtomXfer

/-- **Witness: the reference machine accepts the transfer of an `Atomic` leaf into a leaf that is
not `Atomic`** (Spec 1 §63; B1.4.1.4, B1.4.5). Two executions write the contents 0 and 1 into the
`Atomic` leaf 1, then transfer it into the local leaf 7, which has no discipline. In both, the
transfer is a successful step, after which leaf 7 is in the domain; the store has no content for
it, under the deferred effect of the fragment, and the stores of the two executions agree on the
eight places before and after the transfer. By `atomic_store_blind` the two executions are in the
same enriched state after their first step, and by `step_store_determined` no deferred effect
distinguishes them. -/
theorem witness_atomic_transfer (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 9 pol ∧
    bRuns bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 9 pol ∧
    AtomicLeaf kAtomic 1 ∧ ¬ AtomicLeaf kAtomic 7 ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 8 pol).st.1.1 7 ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 8 pol).st.1.1 7 ∧
    (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 8 pol).st.2 7 = none ∧
    (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 8 pol).st.2 7 = none ∧
    (∀ l, l < 8 → (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 7 pol).st.2 l =
      (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 7 pol).st.2 l) ∧
    ∀ l, l < 8 → (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 0) 8 pol).st.2 l =
      (bAfter bT (bD 0) bV1 (WAtomXfer.prog bT (bD 0) 1) 8 pol).st.2 l := by
  cases pol <;> decide +kernel

/-! ## `store` into a leaf of the domain (Spec 1 §65) -/

namespace WStoreLeaf

/-- Two derived authorities, over the leaves 2 and 4; `store` of the second into leaf 5; a read
of leaf 5; `store` of the first into leaf 5. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()),
    brq T D (.kernel (.derive 0 [4] .modify) ()),
    brq T D (.kernel (.store 2 5) ()),
    brq T D (.kernel (.read 0 [5]) ()) rfl (some 0),
    brq T D (.kernel (.store 1 5) ())]

end WStoreLeaf

/-- **Witness: `store` into a leaf of the domain** (Spec 1 §65; B1.4.1.4). Before the `store`,
leaf 5 is in the domain with the content 1. After it, leaf 5 holds the stored authority 2, is not
in the domain, and the store has no content for it; the read of leaf 5 returns the name 2 of the
authority, not the former content. Rejected twin: the `store` of another authority into leaf 5,
which holds an active authority, is of class `reject` (§65.2), and the execution does not go
on. -/
theorem witness_store_leaf (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 7 pol).st.1.1 5 ∧
    (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 7 pol).st.2 5 = some 1 ∧
    StoredBy (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 8 pol).st.1.1 5 2 ∧
    ¬ VDom kAtomic (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 8 pol).st.1.1 5 ∧
    (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 8 pol).st.2 5 = none ∧
    (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol).envAt 0 0 = some 2 ∧
    (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol).front? 0 =
      some (.kernel (.store 1 5) ()) ∧
    (bI bT (bD 0)).reject (.kernel (.store 1 5) ()) 0 ()
      (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol).st ∧
    ¬ bRuns bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 13 pol := by
  refine ⟨by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> rfl, .inr (.reject ?_),
    by cases pol <;> decide +kernel⟩
  cases pol <;> decide +kernel

/-! ## The read contract as a guard: a residual content (Spec 1 §66.3; B1.4.3, B1.4.5) -/

namespace WResidual

/-- `store` of a derived authority into leaf 5, its `release`, then a read of leaf 5. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 5) ()),
    brq T D (.kernel (.release 1) ()), brq T D (.kernel (.read 0 [5]) ()) rfl (some 0)]

end WResidual

/-- **Witness: the read of a residual content** (Spec 1 §66.3; B1.4.3, B1.4.5). After the
`store` of an authority into leaf 5 and its `release`, leaf 5 is in the domain again, with the
residual content. With the residual content 7, which is not a valid value of the type of leaf 5,
the read of leaf 5 satisfies the preconditions of the reference machine (`Read3Pre`) and is of
class `reject` by its type contract: the content does not enter the environment. Twin: with the
residual content 1, valid, the read is a successful step and returns 1. -/
theorem witness_residual_read (pol : TrapPolicy) :
    bRuns bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol ∧
    VDom kAtomic (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.1.1 5 ∧
    (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.2 5 = some 7 ∧
    ¬ bK.Valid (bK.tyOf 5) 7 ∧
    Read3Pre ((bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.1.1.view 0) 0 [5] ∧
    (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).front? 0 =
      some (.kernel (.read 0 [5]) ()) ∧
    (∀ o, (bI bT (bD 7)).reject (.kernel (.read 0 [5]) ()) 0 o
      (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st) ∧
    ¬ bRuns bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 10 pol ∧
    bRuns bT (bD 1) bV1 (WResidual.prog bT (bD 1)) 10 pol ∧
    (bAfter bT (bD 1) bV1 (WResidual.prog bT (bD 1)) 10 pol).st.2 5 = some 1 ∧
    (bAfter bT (bD 1) bV1 (WResidual.prog bT (bD 1)) 10 pol).envAt 0 0 = some 1 := by
  have hno : ¬ ∀ l ∈ [5],
      VDom kAtomic (bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.1.1 l →
      OptP ((bAfter bT (bD 7) bV1 (WResidual.prog bT (bD 7)) 9 pol).st.2 l)
        (fun v => bK.Valid (bK.tyOf l) v) False := by
    cases pol <;> decide +kernel
  refine ⟨by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> rfl, fun _ => .inl hno, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel⟩

/-! ## An ordinary write of a leaf holding a stored authority (Spec 1 §67.3, §82.3; B1.4.3) -/

namespace WStoredWrite

/-- `store` of a derived authority into leaf 5, then an ordinary write of leaf 5. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 5) ()),
    brq T D (.kernel (.write 0 [5]) fun _ => 1)]

/-- Twin: an ordinary write of leaf 5, in the domain. -/
def twin (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  brq T D (.kernel (.write 0 [5]) fun _ => 0)

end WStoredWrite

/-- **Witness: an ordinary write of a leaf that holds a stored authority** (Spec 1 §67.3, §82.3;
B1.4.3). The write of leaf 5, which holds a stored authority, satisfies the preconditions of the
reference machine (`Write3Pre`) and is of class `reject` by the write contract of the fragment.
With the trivial contracts it is a successful step, after which the store has a content for leaf
5, which is not in the domain: the domain invariant fails. Twin: the write of leaf 5 when it is
in the domain is a successful step under the contract of the fragment. -/
theorem witness_stored_write (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol ∧
    StoredAccess (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st.1.1 5 ∧
    Write3Pre ((bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st.1.1.view 0) 0 [5] ∧
    (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).front? 0 =
      some (.kernel (.write 0 [5]) fun _ => 1) ∧
    (bI bT (bD 0)).reject (.kernel (.write 0 [5]) fun _ => 1) 0 ()
      (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st ∧
    ¬ bRuns bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 7 pol ∧
    bRuns fT (bD 0) bV1 (WStoredWrite.prog fT (bD 0)) 7 pol ∧
    (bAfter fT (bD 0) bV1 (WStoredWrite.prog fT (bD 0)) 7 pol).st.2 5 = some 1 ∧
    ¬ VDom kAtomic (bAfter fT (bD 0) bV1 (WStoredWrite.prog fT (bD 0)) 7 pol).st.1.1 5 ∧
    bRuns bT (bD 0) bV1 (WStoredWrite.twin bT (bD 0)) 1 pol ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WStoredWrite.twin bT (bD 0)) 1 pol).st.1.1 5 ∧
    (bAfter bT (bD 0) bV1 (WStoredWrite.twin bT (bD 0)) 1 pol).st.2 5 = some 0 := by
  have hno : ¬ ((∀ l ∈ [5], bK.Valid (bK.tyOf l) ((fun _ => 1 : Nat → Nat) l)) ∧ ∀ l ∈ [5],
      ¬ StoredAccess (bAfter bT (bD 0) bV1 (WStoredWrite.prog bT (bD 0)) 6 pol).st.1.1 l) := by
    cases pol <;> decide +kernel
  refine ⟨by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> rfl, .inl hno,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel⟩

/-! ## A shared write of a leaf holding a stored authority (Spec 1 §68.3; B1.4.3) -/

namespace WSharedStored

/-- `store` of a derived authority into the `Synchronized` leaf 3, then a concurrent `store` of a
content into leaf 3. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 3) ()),
    brq T D (.store 0 [3] none fun _ => 1)]

end WSharedStored

/-- **Witness: a shared write of a leaf that holds a stored authority** (Spec 1 §68.3; C39;
B1.4.3). Leaf 3 of `kAtomic`, `Synchronized`, holds a stored authority; the concurrent `store`
of a content into it is a successful step under the type contracts of the fragment, which read
O9 and O10 only. After it the store has a content for leaf 3, which still holds its authority
and is not in the domain: the domain invariant fails. The premise `SharedWriteFree` does not
follow from the preconditions of the reference machine. -/
theorem witness_shared_write_stored (pol : TrapPolicy) :
    bRuns bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol ∧ ¬ AtomicLeaf kAtomic 3 ∧
    StoredAccess (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 6 pol).st.1.1 3 ∧
    StoredAccess (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol).st.1.1 3 ∧
    (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol).st.2 3 = some 1 ∧
    ¬ VDom kAtomic (bAfter bT (bD 0) bV1 (WSharedStored.prog bT (bD 0)) 7 pol).st.1.1 3 := by
  cases pol <;> decide +kernel

/-! ## Copy and name (Spec 1 §66, §67; B1.4.5) -/

/-- An initial logical store of the witnesses: the content 1 for leaf 5, the content 0 for the
leaves 3 and 4. -/
def bV2 : VStore := fun l => if l = 5 then some 1 else if l = 3 ∨ l = 4 then some 0 else none

namespace WCopy

/-- A read of leaf 5, then a write of the content read into leaf 4. -/
def prog (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.read 0 [5]) ()) rfl (some 0),
    .op (fun env => ⟨.kernel (.write 0 [4]) fun _ => env 0, rfl⟩) (fun _ => 0) none .trap]

/-- `store` of a derived authority into leaf 5, a read of leaf 5, then a write of the name read
into leaf 4. -/
def nameProg (T : TypeContracts) (D : DeferredV) : Prog (bI T D) :=
  bseq [brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 5) ()),
    brq T D (.kernel (.read 0 [5]) ()) rfl (some 0),
    .op (fun env => ⟨.kernel (.write 0 [4]) fun _ => env 0, rfl⟩) (fun _ => 0) none .trap]

end WCopy

/-- **Witness: a copy** (Spec 1 §66, §67; B1.4.5). A read of leaf 5 followed by a write of the
content read into leaf 4 leaves leaf 5 `Init`, in the domain, with its content, and gives the
same content to leaf 4. -/
theorem witness_copy (pol : TrapPolicy) :
    bRuns bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol ∧
    (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.1.1.I 5 = .init ∧
    VDom kAtomic (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.1.1 5 ∧
    (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.2 5 = some 1 ∧
    VDom kAtomic (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.1.1 4 ∧
    (bAfter bT (bD 0) bV2 (WCopy.prog bT (bD 0)) 4 pol).st.2 4 = some 1 := by
  cases pol <;> decide +kernel

/-- **Witness: the copy of a name** (Spec 1 §66, §67; B1.4.1.4, B1.4.5). The read of leaf 5,
which holds the stored authority 1, returns the name 1; writing it into leaf 4 changes no
authority and no holder: the list of authorities is the one before the read. Leaf 4 is in the
domain with the content 1 and holds no stored authority; leaf 5 still holds its authority. -/
theorem witness_name_copy (pol : TrapPolicy) :
    bRuns bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol ∧
    (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).envAt 0 0 = some 1 ∧
    (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.1.1.A =
      (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 5 pol).st.1.1.A ∧
    StoredBy (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.1.1 5 1 ∧
    VDom kAtomic (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.1.1 4 ∧
    ¬ StoredAccess (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.1.1 4 ∧
    (bAfter bT (bD 0) bV0 (WCopy.nameProg bT (bD 0)) 10 pol).st.2 4 = some 1 := by
  refine ⟨by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> rfl, by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel⟩

/-! ## The name of an authority that has ended (B1.4.3, B1.4.6) -/

namespace WStaleName

/-- `store` of a derived authority into leaf 5, a read of leaf 5, the `release` of the authority
when `rel` holds, then a `derive` from the name read. -/
def prog (T : TypeContracts) (D : DeferredV) (rel : Bool) : Prog (bI T D) :=
  bseq ([brq T D (.kernel (.derive 0 [2] .modify) ()), brq T D (.kernel (.store 1 5) ()),
      brq T D (.kernel (.read 0 [5]) ()) rfl (some 0)] ++
    (if rel then [brq T D (.kernel (.release 1) ())] else []) ++
    [.op (fun env => ⟨.kernel (.derive (env 0) [2] .observe) (), rfl⟩) (fun _ => 0) none .trap])

end WStaleName

/-- **Witness: the name of a stored authority used after the end of the authority** (B1.4.3,
B1.4.6; Spec 1 §60.1). The read of leaf 5 returns the name 1 of the stored authority. After the
`release` of the authority, the `derive` from the name read is of class `reject`: the name is a
natural number, valid for its type, that designates no active authority. Twin: without the
`release`, the same `derive` is a successful step and creates the authority 2. -/
theorem witness_stale_name (pol : TrapPolicy) :
    bRuns bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol ∧
    (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol).envAt 0 0 = some 1 ∧
    (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol).front? 0 =
      some (.kernel (.derive 1 [2] .observe) ()) ∧
    (bI bT (bD 0)).reject (.kernel (.derive 1 [2] .observe) ()) 0 ()
      (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 12 pol).st ∧
    ¬ bRuns bT (bD 0) bV0 (WStaleName.prog bT (bD 0) true) 13 pol ∧
    bRuns bT (bD 0) bV0 (WStaleName.prog bT (bD 0) false) 10 pol ∧
    (bAfter bT (bD 0) bV0 (WStaleName.prog bT (bD 0) false) 10 pol).st.1.1.A.length = 3 := by
  refine ⟨by cases pol <;> decide +kernel, by cases pol <;> decide +kernel,
    by cases pol <;> rfl, .inr ⟨.reject, .reject ?_, rfl⟩, by cases pol <;> decide +kernel,
    by cases pol <;> decide +kernel, by cases pol <;> decide +kernel⟩
  cases pol <;> decide +kernel

/-! ## The class of a read depends on the store (Spec 1 §15.4, §66.3; B1.4.1.3) -/

/-- **Witness: the class of a read depends on the logical store** (Spec 1 §15.4, §66.3;
B1.4.1.3). The same read of leaf 5, in the same inherited state, whose preconditions of the
reference machine hold: with a store whose content for leaf 5 is valid it has a successful step;
with a store whose content for leaf 5 is not valid it is of class `reject` and has no successful
step. Fragment: every deferred effect, every observation. -/
theorem witness_read_contract (D : DeferredV) (o : EObs kAtomic bK (.kernel (.read 0 [5]) ())) :
    Read3Pre (v0.view 0) 0 [5] ∧
    (∃ st', EvalStep kAtomic mutexLayout bK bT D (.kernel (.read 0 [5]) ()) 0 o
      ((v0, [], []), bV1) st') ∧
    (bI bT D).reject (.kernel (.read 0 [5]) ()) 0 o
      ((v0, [], []), fun l => if l = 5 then some 7 else bV1 l) ∧
    ¬ ∃ st', EvalStep kAtomic mutexLayout bK bT D (.kernel (.read 0 [5]) ()) 0 o
      ((v0, [], []), fun l => if l = 5 then some 7 else bV1 l) st' := by
  have hok : ∀ l ∈ [5], VDom kAtomic v0 l →
      OptP (bV1 l) (fun v => bK.Valid (bK.tyOf l) v) False := by decide +kernel
  have hno : ¬ ∀ l ∈ [5], VDom kAtomic v0 l →
      OptP ((fun l => if l = 5 then some 7 else bV1 l : VStore) l)
        (fun v => bK.Valid (bK.tyOf l) v) False := by decide +kernel
  have hno' : ¬ bT.Permits (.kernel (.read 0 [5]) ()) 0 (v0, [], [])
      (fun l => if l = 5 then some 7 else bV1 l) := hno
  exact ⟨by decide +kernel,
    evalStep_exists_iff.2 ⟨hok, _, .kernel ⟨_, .ok (by decide +kernel), rfl⟩⟩, .inl hno,
    (contract_reject hno').2.1⟩

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/GraphWitnessBase.lean`

```lean
import Ern.ControlFlow.EvalSoundness
import Ern.ControlFlow.StoreWitnesses
import Ern.ControlFlow.WitnessGraphs
import Ern.ConcurrencyModel.WitnessSafeCycle

/-!
# Evaluation model: material of the witnesses with an event graph

Material shared by the witnesses that pair a pre-execution of the enriched instance with a
hand-written event graph (B1.1.8, B1.4.1.4, B1.4.7; C26–C34): the executor on the statics of the
atomic witnesses, parametrized by the bounds of the contract of values, and Boolean checks, with
their soundness, of the correspondence of values and of the premises of coverage.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## The executor, parametrized by the contract of values -/

/-- The witness contract of the bounds `ty`. -/
abbrev gK (ty : Nat → Nat) : TyContract := natContract ty true

/-- The enriched instance on the statics of `kAtomic` with the contract of the bounds `ty`. -/
abbrev gI (ty : Nat → Nat) (T : TypeContracts) (D : DeferredV) : OpInterface :=
  evalInterface kAtomic mutexLayout (gK ty) T D

variable (ty : Nat → Nat) (T : TypeContracts) (D : DeferredV)

/-- An operation with a fixed ordinary request, an optional binding of its result, and the failure
handling `trap`. -/
def gop (r : EReq) (hr : eKind r = .plain := by rfl) (x : Option Nat := none) :
    Prog (gI ty T D) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) x .trap

/-- A move of context `c` supplying the value `g l` for the unit `l`. -/
def gmv (c : Nat) (g : Nat → Nat := fun _ => 0) : Move (gI ty T D) :=
  ⟨c, natPick kAtomic ty true g false⟩

/-- The initial configuration of a program, with the logical store `V₀`. -/
def gInit (V₀ : VStore) (p : Prog (gI ty T D)) : Config (gI ty T D) :=
  evalInit kAtomic mutexLayout (gK ty) T D atomicStatics V₀ p

/-- The executor follows the schedule, with the completed results and no realization failure. -/
def gOk (V₀ : VStore) (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D))) (pol : TrapPolicy) :
    Bool :=
  (evalIExec kAtomic mutexLayout (gK ty) T D).eok (noRealFail (gI ty T D))
    (evalResultB kAtomic mutexLayout (gK ty) T D) pol (gInit ty T D V₀ p) ms

/-- The trace of that run. -/
def gTrace (V₀ : VStore) (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D)))
    (pol : TrapPolicy) : List (StepLabel (gI ty T D) × Config (gI ty T D)) :=
  (evalIExec kAtomic mutexLayout (gK ty) T D).etrace (noRealFail (gI ty T D))
    (evalResultB kAtomic mutexLayout (gK ty) T D) pol (gInit ty T D V₀ p) ms

/-- The last configuration of that run. -/
def gFinal (V₀ : VStore) (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D)))
    (pol : TrapPolicy) : Config (gI ty T D) :=
  (evalIExec kAtomic mutexLayout (gK ty) T D).efinal (noRealFail (gI ty T D))
    (evalResultB kAtomic mutexLayout (gK ty) T D) pol (gInit ty T D V₀ p) ms

/-- The operation steps of that run. -/
def gSteps (V₀ : VStore) (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D)))
    (pol : TrapPolicy) : List (OpStep kAtomic (gK ty)) :=
  opSteps (gInit ty T D V₀ p).st (gTrace ty T D V₀ p ms pol)

/-- The named states of that run. -/
def gNamed (V₀ : VStore) (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D)))
    (pol : TrapPolicy) : Nat → RefState :=
  eNamed (gInit ty T D V₀ p).st (gSteps ty T D V₀ p ms pol)

variable {ty T D}

/-- A schedule the executable check follows gives an enriched pre-execution with the completed
results (B1.1.8, B1.4.1.1). -/
theorem gPreExec {V₀ : VStore} {p : Prog (gI ty T D)} {ms : List (Move (gI ty T D))}
    {pol : TrapPolicy} (h : gOk ty T D V₀ p ms pol = true) :
    EPreExec (noRealFail (gI ty T D)) (evalResultB kAtomic mutexLayout (gK ty) T D) pol
      atomicStatics V₀ p (gTrace ty T D V₀ p ms pol) (gFinal ty T D V₀ p ms pol) :=
  IExec.erun_of_ok _ _ _ h

/-! ## Boolean checks (B1.4.7; C27, C31) -/

section Checks

variable {ks : KShared} {K : TyContract} {n : Nat} {U S : Type}

/-- The check of the correspondence of values on a step and the values of its event. -/
def vcStep (ks : KShared) (x : OpStep ks K) (vr vw : Option Nat) : Bool :=
  match x.req.units ks with
  | [l] =>
    (match vr with
      | some v => decide (x.req.obsAt x.obs l = some v)
      | none => true) &&
    (match vw with
      | some v => decide (x.req.written x.obs l = some v)
      | none => true)
  | _ => true

/-- Soundness of `vcStep`. -/
theorem vcStep_sound {x : OpStep ks K} {vr vw : Option Nat} (h : vcStep ks x vr vw = true)
    {l : Nat} (hu : x.req.units ks = [l]) :
    (∀ v, vr = some v → x.req.obsAt x.obs l = some v) ∧
    (∀ v, vw = some v → x.req.written x.obs l = some v) := by
  unfold vcStep at h
  rw [hu] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · subst hv
    exact of_decide_eq_true h1
  · subst hv
    exact of_decide_eq_true h2

/-- The check of `ValueCorr` on the steps of a trace. -/
def valueCorrB (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph (Fin n) Nat U Nat S) (ρ : StepEvents (Fin n)) : Bool :=
  (List.range steps.length).all fun i =>
    match steps[i]?, ρ.ev i with
    | some x, some e => vcStep ks x (G.valR e) (G.valW e)
    | _, _ => true

/-- Soundness of `valueCorrB`. -/
theorem valueCorr_of_check {steps : List (OpStep ks K)} {G : Events.Graph (Fin n) Nat U Nat S}
    {ρ : StepEvents (Fin n)} (h : valueCorrB ks steps G ρ = true) : ValueCorr ks steps G ρ := by
  intro i x e l hx he hu
  have hi : i < steps.length := (List.getElem?_eq_some_iff.1 hx).1
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [hx, he] at this
  exact vcStep_sound this hu

/-- The check of the premise of coverage: every step has an event, and every event that
designates a unit is an initial write or the event of a step. -/
def coveredB (steps : List (OpStep ks K)) (G : Events.Graph (Fin n) Nat U Nat S)
    (ρ : StepEvents (Fin n)) (init : Fin n → Bool) : Bool :=
  ((List.range steps.length).all fun i => (ρ.ev i).isSome) &&
  (List.finRange n).all fun e =>
    (G.unitOf e).isNone || init e ||
      (List.range steps.length).any fun i => decide (ρ.ev i = some e)

/-- Soundness of `coveredB`. -/
theorem covered_of_check {steps : List (OpStep ks K)} {G : Events.Graph (Fin n) Nat U Nat S}
    {ρ : StepEvents (Fin n)} {init : Fin n → Bool} (h : coveredB steps G ρ init = true) :
    StepCovered ks steps G ρ init := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨fun i x hx _ => ?_, fun e u hu => ?_⟩
  · have hi : i < steps.length := (List.getElem?_eq_some_iff.1 hx).1
    exact Option.isSome_iff_exists.1 (List.all_eq_true.1 h1 i (List.mem_range.2 hi))
  · have := List.all_eq_true.1 h2 e (List.mem_finRange e)
    rw [hu] at this
    simp only [Option.isNone_some, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
      List.mem_range, decide_eq_true_eq] at this
    rcases this with h | ⟨i, hi, he⟩
    · exact .inl h
    · exact .inr ⟨i, hi, he⟩

/-- The check that the observation of a unit has an event with a read component, and the write of
a unit an event with a write component. -/
def obsWriteB (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph (Fin n) Nat U Nat S) (ρ : StepEvents (Fin n)) : Bool :=
  (List.range steps.length).all fun i =>
    match steps[i]? with
    | some x =>
      (match x.req.units ks with
        | [l] =>
          ((x.req.obsAt x.obs l).isNone ||
            ((ρ.ev i).bind fun e => G.valR e).isSome) &&
          ((x.req.written x.obs l).isNone ||
            ((ρ.ev i).bind fun e => G.valW e).isSome)
        | _ => true)
    | none => true

/-- Soundness of `obsWriteB`. -/
theorem obsWrite_of_check {steps : List (OpStep ks K)} {G : Events.Graph (Fin n) Nat U Nat S}
    {ρ : StepEvents (Fin n)} (h : obsWriteB ks steps G ρ = true) :
    ObsCovered ks steps G ρ ∧ WriteCovered ks steps G ρ := by
  have key : ∀ (i : Nat) (x : OpStep ks K) (l : Nat), steps[i]? = some x →
      x.req.units ks = [l] →
      ((x.req.obsAt x.obs l).isNone || ((ρ.ev i).bind fun e => G.valR e).isSome) = true ∧
      ((x.req.written x.obs l).isNone || ((ρ.ev i).bind fun e => G.valW e).isSome) = true := by
    intro i x l hx hu
    have hi : i < steps.length := (List.getElem?_eq_some_iff.1 hx).1
    have := List.all_eq_true.1 h i (List.mem_range.2 hi)
    rw [hx] at this
    simp only [hu] at this
    exact Bool.and_eq_true_iff.1 this
  have ex : ∀ {i : Nat} {f : Fin n → Option Nat}, ((ρ.ev i).bind f).isSome = true →
      ∃ e v, ρ.ev i = some e ∧ f e = some v := by
    intro i f hs
    cases he : ρ.ev i with
    | none => rw [he] at hs; cases hs
    | some e =>
      rw [he] at hs
      cases hf : f e with
      | none =>
        have hs' : (f e).isSome = true := hs
        rw [hf] at hs'
        cases hs'
      | some v => exact ⟨e, v, rfl, hf⟩
  refine ⟨fun i x l v hx hu ho => ?_, fun i x l v hx hu hw => ?_⟩
  · have := (key i x l hx hu).1
    rw [ho] at this
    exact ex this
  · have := (key i x l hx hu).2
    rw [hw] at this
    exact ex this

/-- The check that the observation of a unit has an event with a read component. -/
def obsCoveredB (ks : KShared) (steps : List (OpStep ks K))
    (G : Events.Graph (Fin n) Nat U Nat S) (ρ : StepEvents (Fin n)) : Bool :=
  (List.range steps.length).all fun i =>
    match steps[i]? with
    | some x =>
      (match x.req.units ks with
        | [l] => (x.req.obsAt x.obs l).isNone || ((ρ.ev i).bind fun e => G.valR e).isSome
        | _ => true)
    | none => true

/-- Soundness of `obsCoveredB`. -/
theorem obsCovered_of_check {steps : List (OpStep ks K)} {G : Events.Graph (Fin n) Nat U Nat S}
    {ρ : StepEvents (Fin n)} (h : obsCoveredB ks steps G ρ = true) : ObsCovered ks steps G ρ := by
  intro i x l v hx hu ho
  have hi : i < steps.length := (List.getElem?_eq_some_iff.1 hx).1
  have h1 := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [hx] at h1
  simp only [hu] at h1
  rw [ho] at h1
  cases he : ρ.ev i with
  | none => rw [he] at h1; cases h1
  | some e =>
    rw [he] at h1
    cases hf : G.valR e with
    | none =>
      have h2 : (G.valR e).isSome = true := h1
      rw [hf] at h2
      cases h2
    | some v' => exact ⟨e, v', rfl, hf⟩

end Checks

/-! ## Further checks (B1.4.1.4, B1.4.7, B1.1.9) -/

section More

variable {ks : KShared} {K : TyContract} {n : Nat} {U S : Type}

/-- Completeness of `vcStep`. -/
theorem vcStep_complete {x : OpStep ks K} {vr vw : Option Nat}
    (h : ∀ l, x.req.units ks = [l] →
      (∀ v, vr = some v → x.req.obsAt x.obs l = some v) ∧
      (∀ v, vw = some v → x.req.written x.obs l = some v)) : vcStep ks x vr vw = true := by
  unfold vcStep
  split
  · rename_i l hu
    obtain ⟨h1, h2⟩ := h l hu
    refine Bool.and_eq_true_iff.2 ⟨?_, ?_⟩
    · cases vr with
      | none => rfl
      | some v => exact decide_eq_true (h1 v rfl)
    · cases vw with
      | none => rfl
      | some v => exact decide_eq_true (h2 v rfl)
  · rfl

/-- Completeness of `valueCorrB`. -/
theorem valueCorr_check_complete {steps : List (OpStep ks K)}
    {G : Events.Graph (Fin n) Nat U Nat S} {ρ : StepEvents (Fin n)}
    (h : ValueCorr ks steps G ρ) : valueCorrB ks steps G ρ = true := by
  refine List.all_eq_true.2 fun i _ => ?_
  cases hx : steps[i]? with
  | none => rfl
  | some x =>
    cases he : ρ.ev i with
    | none => rfl
    | some e => exact vcStep_complete fun l hu => h i x e l hx he hu

/-- **C31, C34.1; B1.4.7**: an enriched trace carries its observations. Under the correspondence
of values, two graphs give the same value to the read component of the event of a step. -/
theorem valueCorr_read_unique {E E' U' S' : Type} {steps : List (OpStep ks K)}
    {G : Events.Graph E Nat U Nat S} {G' : Events.Graph E' Nat U' Nat S'} {ρ : StepEvents E}
    {ρ' : StepEvents E'} (h : ValueCorr ks steps G ρ) (h' : ValueCorr ks steps G' ρ') {i l : Nat}
    {x : OpStep ks K} {e : E} {e' : E'} {v v' : Nat} (hx : steps[i]? = some x)
    (he : ρ.ev i = some e) (he' : ρ'.ev i = some e') (hu : x.req.units ks = [l])
    (hv : G.valR e = some v) (hv' : G'.valR e' = some v') : v = v' :=
  Option.some.inj (((h i x e l hx he hu).1 v hv).symm.trans ((h' i x e' l hx he' hu).1 v' hv'))

/-- The region of an ordinary read. -/
def EReq.readRegion : EReq → Option (List Nat)
  | .kernel (.read _ ls) _ => some ls
  | _ => none

/-- The request moves contents: a `transfer` or a `spawn` by value. -/
def EReq.isXfer : EReq → Bool
  | .kernel (.transfer _ _) _ => true
  | .spawnVal _ _ _ => true
  | _ => false

/-- A step that reads a content of the logical store is an ordinary read of the leaf, or moves
contents. -/
theorem readsV_cases {x : OpStep ks K} {l : Nat} (h : x.ReadsV ks l) :
    (∃ ls, x.req.readRegion = some ls ∧ l ∈ ls) ∨ x.req.isXfer = true := by
  obtain ⟨-, ⟨a, ls, w, hr, hl⟩ | ⟨l', hs⟩⟩ := h
  · exact .inl ⟨ls, by rw [hr]; rfl, hl⟩
  · refine .inr ?_
    cases hq : x.req with
    | kernel op w =>
      cases op <;> first | rfl | (rw [hq] at hs; cases hs)
    | spawnVal ps ls vs => rfl
    | _ => rw [hq] at hs; cases hs

/-- An ordinary read of a leaf of the domain reads its content in the logical store. -/
theorem readsV_of_region {x : OpStep ks K} {l : Nat} {ls : List Nat}
    (hr : x.req.readRegion = some ls) (hl : l ∈ ls) (hd : VDom ks x.pre.1.1 l) :
    x.ReadsV ks l := by
  refine ⟨hd, .inl ?_⟩
  cases hq : x.req with
  | kernel op w =>
    cases op with
    | read a ls' =>
      rw [hq] at hr
      cases hr
      exact ⟨a, ls, w, rfl, hl⟩
    | _ => rw [hq] at hr; cases hr
  | _ => rw [hq] at hr; cases hr

/-- Step `m` of the list fixes the content of leaf `l`. -/
def fixesAt (ks : KShared) (steps : List (OpStep ks K)) (l m : Nat) : Bool :=
  match steps[m]? with
  | some z => decide (z.Fixes ks l)
  | none => false

/-- `LastFix` from its check. -/
theorem lastFix_of_check {steps : List (OpStep ks K)} {l k j : Nat} (hk : k < j)
    (h1 : fixesAt ks steps l k = true)
    (h2 : ∀ m, m < j → k < m → fixesAt ks steps l m = false) : LastFix ks steps l k j := by
  refine ⟨hk, ?_, fun m z hkm hmj hz hf => ?_⟩
  · unfold fixesAt at h1
    cases hy : steps[k]? with
    | none => rw [hy] at h1; cases h1
    | some y =>
      rw [hy] at h1
      exact ⟨y, rfl, of_decide_eq_true h1⟩
  · have := h2 m hmj hkm
    unfold fixesAt at this
    rw [hz] at this
    exact absurd hf (of_decide_eq_false this)

/-- The last step that fixes the content of a leaf before a step is unique. -/
theorem lastFix_unique {steps : List (OpStep ks K)} {l k k' j : Nat}
    (h : LastFix ks steps l k j) (h' : LastFix ks steps l k' j) : k = k' := by
  obtain ⟨y, hy, hf⟩ := h.2.1
  obtain ⟨y', hy', hf'⟩ := h'.2.1
  rcases Nat.lt_trichotomy k k' with hlt | he | hgt
  · exact absurd hf' (h.2.2 k' y' hlt h'.1 hy')
  · exact he
  · exact absurd hf (h'.2.2 k y hgt h.1 hy)

/-- The leaves on which a request may have an observation. -/
def EReq.obsLeaves : EReq → List Nat
  | .kernel (.read _ ls) _ => ls
  | .readShared _ l _ => [l]
  | .rmw _ l _ _ => [l]
  | .cas _ l _ _ _ _ => [l]
  | _ => []

/-- An observation is on a leaf of `EReq.obsLeaves`. -/
theorem obsAt_mem {r : EReq} {o : EObs ks K r} {l v : Nat} (h : r.obsAt o l = some v) :
    l ∈ r.obsLeaves := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      by_cases hl : l ∈ ls ∧ AtomicLeaf ks l
      · exact hl.1
      · simp [EReq.obsAt, hl] at h
    | _ => cases h
  | readShared a l' ord =>
    by_cases hl : l = l'
    · exact List.mem_singleton.2 hl
    · simp [EReq.obsAt, hl] at h
  | rmw a l' ord f =>
    by_cases hl : l = l'
    · exact List.mem_singleton.2 hl
    · simp [EReq.obsAt, hl] at h
  | cas a l' su fa e rep =>
    by_cases hl : l = l'
    · exact List.mem_singleton.2 hl
    · simp [EReq.obsAt, hl] at h
  | _ => cases h

/-- The check of `EPriorWrite` on the steps of a trace. -/
def priorWriteB (steps : List (OpStep ks K)) : Bool :=
  (List.range steps.length).all fun j =>
    match steps[j]? with
    | some x =>
      x.req.obsLeaves.all fun l =>
        match x.req.obsAt x.obs l with
        | some v =>
          (List.range j).any fun i =>
            match steps[i]? with
            | some y => decide (y.req.written y.obs l = some v)
            | none => false
        | none => true
    | none => true

/-- `priorWriteB` decides `EPriorWrite`. -/
theorem priorWrite_iff {steps : List (OpStep ks K)} :
    priorWriteB steps = true ↔ EPriorWrite steps := by
  constructor
  · intro h j x l v hx ho
    have hj : j < steps.length := (List.getElem?_eq_some_iff.1 hx).1
    have h1 := List.all_eq_true.1 h j (List.mem_range.2 hj)
    rw [hx] at h1
    have h2 := List.all_eq_true.1 h1 l (obsAt_mem ho)
    rw [ho] at h2
    obtain ⟨i, hi, h3⟩ := List.any_eq_true.1 h2
    cases hy : steps[i]? with
    | none => rw [hy] at h3; cases h3
    | some y =>
      rw [hy] at h3
      exact ⟨i, y, List.mem_range.1 hi, hy, of_decide_eq_true h3⟩
  · intro h
    refine List.all_eq_true.2 fun j _ => ?_
    cases hx : steps[j]? with
    | none => rfl
    | some x =>
      refine List.all_eq_true.2 fun l _ => ?_
      cases ho : x.req.obsAt x.obs l with
      | none => rfl
      | some v =>
        obtain ⟨i, y, hij, hy, hw⟩ := h j x l v hx ho
        refine List.any_eq_true.2 ⟨i, List.mem_range.2 hij, ?_⟩
        rw [hy]
        exact decide_eq_true hw

instance : DecidablePred NoCtl := fun r => by
  cases r <;> first | exact isTrue trivial | exact isFalse id

end More

/-- The check of `EReq.WritesOK` for the requests whose written contents do not depend on an
observation. -/
def EReq.writesOKB (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)] : EReq → Bool
  | .kernel (.write _ ls) w => ls.all fun l => decide (Φ l (w l))
  | .kernel (.writeShared _ ls) w => ls.all fun l => decide (Φ l (w l))
  | .store _ region _ w => region.all fun l => decide (Φ l (w l))
  | .rmw _ _ _ _ => false
  | .cas _ l _ _ _ rep => decide (Φ l rep)
  | _ => true

/-- `EReq.WritesOK` from its check. -/
theorem writesOK_of_check {Φ : Nat → Nat → Prop} [∀ l v, Decidable (Φ l v)] {r : EReq}
    (h : r.writesOKB Φ = true) : r.WritesOK Φ := by
  cases r with
  | kernel op w =>
    cases op with
    | write a ls => exact fun l hl => of_decide_eq_true (List.all_eq_true.1 h l hl)
    | writeShared a ls => exact fun l hl => of_decide_eq_true (List.all_eq_true.1 h l hl)
    | _ => exact True.intro
  | store a region ord w => exact fun l hl => of_decide_eq_true (List.all_eq_true.1 h l hl)
  | rmw a l ord f => cases h
  | cas a l su fa e rep => exact (of_decide_eq_true h : Φ l rep)
  | _ => exact True.intro

/-- A request with a read region is an ordinary read of that region. -/
theorem readRegion_eq {r : EReq} {ls : List Nat} (h : r.readRegion = some ls) :
    ∃ a w, r = .kernel (.read a ls) w := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls' => cases h; exact ⟨a, w, rfl⟩
    | _ => cases h
  | _ => cases h

/-! ## Checks of the premises of the propagation (B1.4.7) -/

section Premises

variable {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts}

/-- The leaves that a request may write. -/
def EReq.wrLeaves : EReq → List Nat
  | .kernel (.write _ ls) _ => ls
  | .kernel (.writeShared _ ls) _ => ls
  | .store _ region _ _ => region
  | .rmw _ l _ _ => [l]
  | .cas _ l _ _ _ _ => [l]
  | _ => []

/-- A written leaf is a leaf of `EReq.wrLeaves`. -/
theorem written_mem {r : EReq} {o : EObs ks K r} {l w : Nat} (h : r.written o l = some w) :
    l ∈ r.wrLeaves := by
  cases r with
  | kernel op w' =>
    cases op with
    | write a ls =>
      by_cases hl : l ∈ ls
      · exact hl
      · simp [EReq.written, hl] at h
    | writeShared a ls =>
      by_cases hl : l ∈ ls
      · exact hl
      · simp [EReq.written, hl] at h
    | _ => cases h
  | store a region ord w' =>
    by_cases hl : l ∈ region
    · exact hl
    · simp [EReq.written, hl] at h
  | rmw a l' ord f =>
    by_cases hl : l = l'
    · exact List.mem_singleton.2 hl
    · simp [EReq.written, hl] at h
  | cas a l' su fa e rep =>
    by_cases hl : l = l'
    · exact List.mem_singleton.2 hl
    · simp [EReq.written, hl] at h
  | _ => cases h

/-- The check of `StoreInDom` on a store that has no content from the identity `N` on: the
contents below `N` are in the domain, no state has more than `N` places, the written leaves are
below `N`. -/
def storeDomB (ks : KShared) (N : Nat) (steps : List (OpStep ks K)) : Bool :=
  steps.all fun x =>
    ((List.range N).all fun l => !(x.pre.2 l).isSome || decide (VDom ks x.pre.1.1 l)) &&
      decide (x.post.1.1.P.length ≤ N) && x.req.wrLeaves.all fun l => decide (l < N)

/-- `StoreInDom` from its check, along a chain of the instance with the deferred effect of the
fragment (B1.4.1.4, B1.4.5). -/
theorem storeInDom_of_check {N : Nat} {resid : Nat → Nat → Nat} :
    ∀ {st₀ : EState} {steps : List (OpStep ks K)}, Chain L T (storeD ks resid) st₀ steps →
      (∀ l, N ≤ l → st₀.2 l = none) → storeDomB ks N steps = true → StoreInDom ks steps := by
  intro st₀ steps hch
  induction hch with
  | nil => intro _ _ x hx; cases hx
  | @cons x xs hs _ ih =>
    intro h0 hb
    rw [storeDomB, List.all_cons] at hb
    obtain ⟨hx, hxs⟩ := Bool.and_eq_true_iff.1 hb
    obtain ⟨hx12, hx3⟩ := Bool.and_eq_true_iff.1 hx
    obtain ⟨hx1, hx2⟩ := Bool.and_eq_true_iff.1 hx12
    have hpost : ∀ l, N ≤ l → x.post.2 l = none := by
      intro l hl
      rw [hs.2.2]
      unfold updateV
      cases hdef : x.req.Deferred with
      | true =>
        simp only [↓reduceIte]
        cases hv : storeD ks resid x.req x.ctx x.pre.1 x.post.1 x.pre.2 l with
        | none => rfl
        | some v =>
          have hd : VDom ks x.post.1.1 l := storeD_dom (by rw [hv]; rfl)
          exact absurd (Nat.lt_of_lt_of_le hd.2.1.lt (of_decide_eq_true hx2)) (Nat.not_lt.2 hl)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hw : x.req.written x.obs l with
        | none => exact h0 l hl
        | some w =>
          exact absurd (of_decide_eq_true (List.all_eq_true.1 hx3 l (written_mem hw)))
            (Nat.not_lt.2 hl)
    intro y hy l hsome
    rcases List.mem_cons.1 hy with rfl | hy'
    · by_cases hl : l < N
      · have h1 := List.all_eq_true.1 hx1 l (List.mem_range.2 hl)
        rw [hsome] at h1
        exact of_decide_eq_true h1
      · rw [h0 l (Nat.le_of_not_lt hl)] at hsome
        cases hsome
    · exact ih hpost hxs y hy' l hsome

/-- A request that moves no content has no source leaf. -/
theorem xferSource_none {r : EReq} (h : r.isXfer = false) (s s' : RefState) (l : Nat) :
    xferSource r s s' l = none := by
  cases r with
  | kernel op w => cases op <;> first | rfl | cases h
  | spawnVal ps ls vs => cases h
  | _ => rfl

/-- `XferPhi` for steps that move no content. -/
theorem xferPhi_of_none {Φ : Nat → Nat → Prop} {steps : List (OpStep ks K)}
    (h : ∀ x ∈ steps, x.req.isXfer = false) : XferPhi Φ steps := fun x hx l l' hs => by
  rw [xferSource_none (h x hx)] at hs
  cases hs

/-- `InitWritesOK` when every initial write has one value, which satisfies `Φ` on every leaf. -/
theorem initWrites_of_value {E U S : Type} {Φ : Nat → Nat → Prop} {steps : List (OpStep ks K)}
    {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E} {init : E → Bool} {v₀ : Nat}
    (h : ∀ w, init w = true → G.valW w = some v₀) (hΦ : ∀ l, Φ l v₀) :
    InitWritesOK ks Φ steps G ρ init := fun w _ _ _ l v hw _ _ _ _ hv => by
  cases (h w hw).symm.trans hv
  exact hΦ l

variable {Φ : Nat → Nat → Prop} [∀ l v, Decidable (Φ l v)]

/-- The check of `NonUnitObsOK`. -/
def nonUnitObsB (ks : KShared) (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)]
    (steps : List (OpStep ks K)) : Bool :=
  steps.all fun x => x.req.obsLeaves.all fun l =>
    decide (l ∈ x.req.units ks) ||
      match x.req.obsAt x.obs l with
      | some v => decide (Φ l v)
      | none => true

/-- `NonUnitObsOK` from its check. -/
theorem nonUnitObs_of_check {steps : List (OpStep ks K)} (h : nonUnitObsB ks Φ steps = true) :
    NonUnitObsOK ks Φ steps := by
  intro x hx l v hl ho
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h x hx) l (obsAt_mem ho)
  rw [ho] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
  · exact absurd (of_decide_eq_true h2) hl
  · exact of_decide_eq_true h2

/-- The check of `OpStep.ObsOK`. -/
def obsOKB (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)] (x : OpStep ks K) : Bool :=
  x.req.obsLeaves.all fun l =>
    match x.req.obsAt x.obs l with
    | some v => decide (Φ l v)
    | none => true

/-- Completeness of `obsOKB`. -/
theorem obsOKB_of {x : OpStep ks K} (h : x.ObsOK Φ) : obsOKB Φ x = true := by
  refine List.all_eq_true.2 fun l _ => ?_
  cases ho : x.req.obsAt x.obs l with
  | none => rfl
  | some v => exact decide_eq_true (h l v ho)

/-- The check of `OpStep.ReadOK`. -/
def readOKB (ks : KShared) (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)]
    (x : OpStep ks K) : Bool :=
  match x.req.readRegion with
  | some ls => ls.all fun l =>
      !decide (VDom ks x.pre.1.1 l) ||
        match x.pre.2 l with
        | some v => decide (Φ l v)
        | none => true
  | none => true

/-- Completeness of `readOKB`. -/
theorem readOKB_of {x : OpStep ks K} (h : x.ReadOK ks Φ) : readOKB ks Φ x = true := by
  unfold readOKB
  cases hr : x.req.readRegion with
  | none => rfl
  | some ls =>
    obtain ⟨a, w, hq⟩ := readRegion_eq hr
    refine List.all_eq_true.2 fun l hl => ?_
    by_cases hd : VDom ks x.pre.1.1 l
    · cases hv : x.pre.2 l with
      | none => simp [hd]
      | some v => simp [hd, h a ls w hq l hl hd v hv]
    · simp [hd]

/-- The check of `LocalWF`: the request of a step satisfies `EReq.writesOKB`, or an earlier step
of its context returned a result that does not satisfy `Φ`. -/
def localWFB (ks : KShared) (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)]
    (steps : List (OpStep ks K)) : Bool :=
  (List.range steps.length).all fun j =>
    match steps[j]? with
    | some x =>
      x.req.writesOKB Φ ||
        (List.range j).any fun i =>
          match steps[i]? with
          | some y => decide (y.ctx = x.ctx) && !(obsOKB Φ y && readOKB ks Φ y)
          | none => false
    | none => true

/-- `LocalWF` from its check. -/
theorem localWF_of_check {steps : List (OpStep ks K)} (h : localWFB ks Φ steps = true) :
    LocalWF ks Φ steps := by
  intro j x hx hprev
  have hj : j < steps.length := (List.getElem?_eq_some_iff.1 hx).1
  have h1 := List.all_eq_true.1 h j (List.mem_range.2 hj)
  rw [hx] at h1
  rcases Bool.or_eq_true_iff.1 h1 with h2 | h2
  · exact writesOK_of_check h2
  · obtain ⟨i, hi, h3⟩ := List.any_eq_true.1 h2
    cases hy : steps[i]? with
    | none => rw [hy] at h3; cases h3
    | some y =>
      rw [hy] at h3
      obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h3
      obtain ⟨h6, h7⟩ := hprev i y (List.mem_range.1 hi) hy (of_decide_eq_true h4)
      rw [obsOKB_of h6, readOKB_of h7] at h5
      cases h5

/-- A step that is an ordinary read of a leaf of the domain, from a check on the trace. -/
theorem readsV_of_check {steps : List (OpStep ks K)} {j l : Nat}
    (h : (steps[j]?.map fun x =>
      (x.req.readRegion.map fun ls => decide (l ∈ ls), decide (VDom ks x.pre.1.1 l))) =
        some (some true, true)) :
    ∃ x, steps[j]? = some x ∧ x.ReadsV ks l := by
  cases hx : steps[j]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    have h' := Option.some.inj h
    have h1 : (x.req.readRegion.map fun ls => decide (l ∈ ls)) = some true :=
      congrArg Prod.fst h'
    have h2 : decide (VDom ks x.pre.1.1 l) = true := congrArg Prod.snd h'
    cases hr : x.req.readRegion with
    | none => rw [hr] at h1; cases h1
    | some ls =>
      rw [hr] at h1
      exact ⟨x, rfl, readsV_of_region hr (of_decide_eq_true (Option.some.inj h1))
        (of_decide_eq_true h2)⟩

/-- `OrdAt` fails at a step that reads a content whose last fixing step it precedes in the order
of steps (B1.4.1.4, B1.4.7; C33). -/
theorem not_ordAt_of_rev {E U V S : Type} {steps : List (OpStep ks K)}
    {G : Events.Graph E Nat U V S} {ρ : StepEvents E} {j k l : Nat} {x : OpStep ks K}
    (hx : steps[j]? = some x) (hr : x.ReadsV ks l) (hlast : LastFix ks steps l k j)
    (hrev : StepPrec G ρ j k) (hirr : G.HbIrrefl) : ¬ OrdAt ks steps G ρ j := by
  intro h
  obtain ⟨a, b, ha, hb, hab⟩ := h x l k hx hr hlast
  obtain ⟨b', a', hb', ha', hba⟩ := hrev
  cases hb.symm.trans hb'
  cases ha.symm.trans ha'
  exact hirr a (Relation.TransGen.trans hab hba)

instance (ks : KShared) (r : EReq) : Decidable (OneUnit ks r) := by
  unfold OneUnit; infer_instance

/-- The premises of `propagation` that bear on the steps alone, gathered for the check of a
concrete trace (B1.4.7). -/
structure StepPremises (ks : KShared) (Φ : Nat → Nat → Prop) (resid : Nat → Nat → Nat)
    (steps : List (OpStep ks K)) : Prop where
  one : ∀ x ∈ steps, OneUnit ks x.req
  noCtl : ∀ x ∈ steps, NoCtl x.req
  nonUnit : NonUnitObsOK ks Φ steps
  xfer : XferPhi Φ steps
  resid : ResidOK Φ resid steps
  dom : StoreInDom ks steps
  lwf : LocalWF ks Φ steps

/-- The check of `StepPremises` for steps that move no content. -/
def stepPremisesB (ks : KShared) (Φ : Nat → Nat → Prop) [∀ l v, Decidable (Φ l v)] (N : Nat)
    (steps : List (OpStep ks K)) : Bool :=
  (steps.all fun x => decide (OneUnit ks x.req) && decide (NoCtl x.req) && !x.req.isXfer) &&
    nonUnitObsB ks Φ steps && storeDomB ks N steps && localWFB ks Φ steps

/-- `StepPremises` from its check, along a chain of the instance with the deferred effect of the
fragment, when the residual content satisfies `Φ` on every leaf. -/
theorem stepPremises_of_check {N : Nat} {resid : Nat → Nat → Nat} {st₀ : EState}
    {steps : List (OpStep ks K)} (hch : Chain L T (storeD ks resid) st₀ steps)
    (h0 : ∀ l, N ≤ l → st₀.2 l = none) (hres : ∀ l a, Φ l (resid a l))
    (h : stepPremisesB ks Φ N steps = true) : StepPremises ks Φ resid steps := by
  obtain ⟨h123, h4⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h123
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
  have hx : ∀ x ∈ steps, (OneUnit ks x.req ∧ NoCtl x.req) ∧ x.req.isXfer = false := by
    intro x hx
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h1 x hx)
    obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.1 ha
    refine ⟨⟨of_decide_eq_true hc, of_decide_eq_true hd⟩, ?_⟩
    cases hq : x.req.isXfer with
    | false => rfl
    | true => rw [hq] at hb; cases hb
  exact ⟨fun x h => (hx x h).1.1, fun x h => (hx x h).1.2, nonUnitObs_of_check h2,
    xferPhi_of_none fun x h => (hx x h).2, fun x _ l a _ _ => hres l a,
    storeInDom_of_check hch h0 h3, localWF_of_check h4⟩

/-- The initial store of the witnesses has no content beyond the places of the statics. -/
theorem bV0_none {l : Nat} (h : 7 ≤ l) : bV0 l = none := by
  unfold bV0
  split
  · omega
  · rfl

end Premises

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/GraphWitnesses.lean`

```lean
import Ern.ControlFlow.GraphWitnessBase

/-!
# Evaluation model: concrete executions with an event graph

Concrete executions of the enriched instance, each a program, a schedule, the trace the executor
obtains, a finite hand-written graph and decided conditions (B1.1.8, B1.4.1.4, B1.4.7; C26–C34).
They are not general proofs.

* `witness_two_writers`, `witness_two_writers_same`, `witness_values_not_carried` (C31, C34, C42;
  B1.4.5, B1.4.7): two children write different values on one unit, the creator joins them and
  reads; two executions that differ by the observation of the read and by `mo`; a graph that
  satisfies the conditions of the reference and not the correspondence of values.
* `witness_crossed_writes`, `no_total_order` (B1.4.1.4; C28, C31, C34, C40): two units written in
  crossed orders by two children.
* `witness_trace_order`, `witness_trace_order_twin` (B1.4.1.4, B1.4.5; C51 item 2(d)): the logical
  store returns the content of the last write of the trace, which is not the last one in the
  order of steps.
* `witness_cycle_through_store` (B1.4.7, B1.1.9): a value that no initial write has circulates
  through a leaf of the logical store.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- An execution from the checks of a list graph and a list correspondence (B1.1.8). -/
theorem gExec {n : Nat} {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore}
    {p : Prog (gI ty T D)} {ms : List (Move (gI ty T D))} {G : ListGraph n Nat Nat Nat Nat}
    {evs : List (Fin n)} {starts completes : List (Nat × Fin n)} (creates : List (Nat × Nat))
    (h : gOk ty T D V₀ p ms .localStop = true) (hc : G.toGraph.EventConsistent)
    (h1 : kcheck G (eprojLabels (gTrace ty T D V₀ p ms .localStop)) creates evs starts
      completes = true)
    (h2 : createsOK (gNamed ty T D V₀ p ms .localStop)
      (eprojLabels (gTrace ty T D V₀ p ms .localStop)) creates = true)
    (h3 : ∀ e, roleFromOK (gNamed ty T D V₀ p ms .localStop)
      (eprojLabels (gTrace ty T D V₀ p ms .localStop)) (listK evs starts completes) e
      (G.toGraph.sync? e) = true) :
    EExecution (noRealFail (gI ty T D)) (evalResultB kAtomic mutexLayout (gK ty) T D) .localStop
      atomicStatics V₀ p (gTrace ty T D V₀ p ms .localStop) (gFinal ty T D V₀ p ms .localStop)
      G.toGraph (listK evs starts completes) :=
  ⟨gPreExec h, hc, finitePast_fin _, corresponds_of_check _ _ _ creates _ _ _ h1 h2 h3⟩

/-- The bounds of the contract in which every value is valid. -/
def ty0 : Nat → Nat := fun _ => 0

/-- The bounds of a contract in which the leaves 1 and 3 have the valid values 0 and 1. -/
def tyB : Nat → Nat := fun l => if l = 1 ∨ l = 3 then 2 else 0

/-! ## Two writers of one unit (C31, C34, C42) -/

namespace GW1

/-- The type contracts of the fragment on the bounds `bTy`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK bTy)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- The creator derives two `Observe` authorities on the unit `x` (leaf 1), creates two contexts
that each write `x` with `relaxed` (0, then 1), joins them and reads `x` through the root. -/
def prog : Prog (gI bTy T D) :=
  bseq [gop bTy T D (.kernel (.derive 0 [1] .observe) ()),
    gop bTy T D (.kernel (.derive 0 [1] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (gop bTy T D (.store 1 [1] (some .relaxed) (fun _ => 0))) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (gop bTy T D (.store 2 [1] (some .relaxed) (fun _ => 1))) (some 1),
    .op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap,
    .op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap,
    gop bTy T D (.kernel (.read 0 [1]) ()) (x := some 2)]

/-- The schedule: the creator, context 1, context 2, the creator; the final read observes 1 with
`b`, 0 otherwise. -/
def sched (b : Bool) : List (Move (gI bTy T D)) :=
  (List.replicate 13 0 ++ [1, 1, 2, 2] ++ List.replicate 6 0).map fun c =>
    gmv bTy T D c fun _ => if b then 1 else 0

/-- The trace. -/
abbrev tr (b : Bool) := gTrace bTy T D bV0 prog (sched b) .localStop
/-- The last configuration. -/
abbrev fin (b : Bool) := gFinal bTy T D bV0 prog (sched b) .localStop
/-- The operation steps. -/
abbrev steps (b : Bool) := gSteps bTy T D bV0 prog (sched b) .localStop
/-- The named states. -/
abbrev σ (b : Bool) := gNamed bTy T D bV0 prog (sched b) .localStop

/-- The graph: the initial write of `x` (event 0), the events of the eleven steps, the markers
`start` and `complete` of the two created contexts. With `b` the read reads the write of context
2, which is last in `mo`; otherwise that of context 1, which is last in `mo`. -/
def G (b : Bool) : ListGraph 16 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨11, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0 | 2 => pEv 0 1
    | 3 => lEv 0 2 0 (.spawn 1) | 4 => lEv 1 2 1 (.start 1)
    | 5 => lEv 0 3 0 (.spawn 2) | 6 => lEv 2 3 1 (.start 2)
    | 7 => accEv 1 4 (.atomic 1 .relaxed (.write 0))
    | 8 => pEv 1 5 | 9 => lEv 1 5 1 (.complete 1)
    | 10 => accEv 2 6 (.atomic 1 .relaxed (.write 1))
    | 11 => pEv 2 7 | 12 => lEv 2 7 1 (.complete 2)
    | 13 => lEv 0 8 0 (.join 1) | 14 => lEv 0 9 0 (.join 2)
    | _ => accEv 0 10 (.unit 1 (.read (if b then 1 else 0)))
  uRange := rLeaf
  rf := [(if b then (10, 15) else (7, 15))]
  mo := if b then [(0, 7), (7, 10), (0, 10)] else [(0, 10), (10, 7), (0, 7)]

/-- The correspondence. -/
def K : StepEvents (Fin 16) :=
  listK [1, 2, 3, 5, 7, 8, 10, 11, 13, 14, 15] [(1, 4), (2, 6)] [(1, 9), (2, 12)]

/-- The initial writes. -/
def init (e : Fin 16) : Bool := e.val == 0

end GW1

set_option maxHeartbeats 4000000 in
/-- **Witness: two writers of one unit** (C31, C34, C42; B1.4.7). For each value of `b`: an
execution of the program, whose graph satisfies `StepOrders`, `UnitLeaf`, the correspondence of
values and the premises of coverage; the creator reads 1 with `b` and 0 otherwise. -/
theorem witness_two_writers (b : Bool) :
    EExecution (noRealFail (gI bTy GW1.T GW1.D))
      (evalResultB kAtomic mutexLayout (gK bTy) GW1.T GW1.D) .localStop atomicStatics bV0
      GW1.prog (GW1.tr b) (GW1.fin b) (GW1.G b).toGraph GW1.K ∧
    StepOrders kAtomic mutexLayout refOrders (GW1.σ b) (eprojLabels (GW1.tr b))
      (GW1.G b).toGraph GW1.K ∧
    UnitLeaf kAtomic mutexLayout refOrders (GW1.σ b) (eprojLabels (GW1.tr b))
      (GW1.G b).toGraph GW1.K ∧
    ValueCorr kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K ∧
    StepCovered kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K GW1.init ∧
    ObsCovered kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K ∧
    WriteCovered kAtomic (GW1.steps b) (GW1.G b).toGraph GW1.K ∧
    (GW1.fin b).envAt 0 2 = some (if b then 1 else 0) := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW1.steps b)
    (G := (GW1.G b).toGraph) (ρ := GW1.K) (by cases b <;> decide +kernel)
  exact ⟨gExec [(2, 1), (3, 2)] (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
      (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
      (by cases b <;> decide +kernel),
    stepOrders_of_check (listK_none (by cases b <;> decide +kernel))
      (by cases b <;> decide +kernel),
    unitLeaf_of_check (listK_none (by cases b <;> decide +kernel))
      (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
      (by cases b <;> decide +kernel),
    valueCorr_of_check (by cases b <;> decide +kernel),
    covered_of_check (by cases b <;> decide +kernel), how.1, how.2,
    by cases b <;> decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: the value read is that of the last modification in `mo`** (C31, C34, C42). The two
executions of `witness_two_writers` have the same program, the same schedule of contexts and the
same projection; they differ by the observation of the final read and by `mo`. In both the last
write step of the trace is that of context 2, of value 1; without `b` the read reads the write of
context 1, of value 0, last in `mo`. -/
theorem witness_two_writers_same :
    eprojLabels (GW1.tr true) = eprojLabels (GW1.tr false) ∧
    (GW1.sched true).map (·.ctx) = (GW1.sched false).map (·.ctx) ∧
    ((GW1.steps false)[6]?.bind fun x => x.req.written x.obs 1) = some 1 ∧
    (∀ m, m < (GW1.steps false).length → 6 < m →
      ((GW1.steps false)[m]?.bind fun x => x.req.written x.obs 1) = none) ∧
    (GW1.G false).toGraph.rf 7 15 ∧ (GW1.G false).toGraph.valW 7 = some 0 ∧
    (GW1.G false).toGraph.mo 10 7 ∧ (GW1.G true).toGraph.mo 7 10 ∧
    (GW1.G true).toGraph.rf 10 15 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: the conditions of the reference do not carry the values** (B1.4.5, B1.4.7). For
the trace whose final read observes 1, the graph in which that read reads 0 is an execution and
satisfies `StepOrders` and `UnitLeaf`; it does not satisfy the correspondence of values, which the
other graph satisfies. -/
theorem witness_values_not_carried :
    EExecution (noRealFail (gI bTy GW1.T GW1.D))
      (evalResultB kAtomic mutexLayout (gK bTy) GW1.T GW1.D) .localStop atomicStatics bV0
      GW1.prog (GW1.tr true) (GW1.fin true) (GW1.G false).toGraph GW1.K ∧
    StepOrders kAtomic mutexLayout refOrders (GW1.σ true) (eprojLabels (GW1.tr true))
      (GW1.G false).toGraph GW1.K ∧
    UnitLeaf kAtomic mutexLayout refOrders (GW1.σ true) (eprojLabels (GW1.tr true))
      (GW1.G false).toGraph GW1.K ∧
    ¬ ValueCorr kAtomic (GW1.steps true) (GW1.G false).toGraph GW1.K ∧
    ValueCorr kAtomic (GW1.steps true) (GW1.G true).toGraph GW1.K := by
  refine ⟨gExec [(2, 1), (3, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    fun h => absurd (valueCorr_check_complete h) (by decide +kernel),
    valueCorr_of_check (by decide +kernel)⟩

/-! ## Two units written in crossed orders (B1.4.1.4; C28, C31, C34, C40) -/

namespace GW7

/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- The units `x` (leaf 1) and `y` (leaf 2). Context 1 writes `x = 1` then `y = 2`; context 2
writes `y = 1` then `x = 2`; the writes are `relaxed`; the creator joins both and reads `x`, then
`y`. -/
def prog : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1, 2] .observe) ()),
    gop ty0 T D (.kernel (.derive 0 [1, 2] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (bseq [gop ty0 T D (.store 1 [1] (some .relaxed) (fun _ => 1)),
        gop ty0 T D (.store 1 [2] (some .relaxed) (fun _ => 2))]) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (bseq [gop ty0 T D (.store 2 [2] (some .relaxed) (fun _ => 1)),
        gop ty0 T D (.store 2 [1] (some .relaxed) (fun _ => 2))]) (some 1),
    .op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap,
    .op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap,
    gop ty0 T D (.kernel (.read 0 [1]) ()) (x := some 2),
    gop ty0 T D (.kernel (.read 0 [2]) ()) (x := some 3)]

/-- The schedule: the creator, context 1, context 2, the creator; both reads observe 1. -/
def sched : List (Move (gI ty0 T D)) :=
  (List.replicate 13 0 ++ List.replicate 5 1 ++ List.replicate 5 2 ++ List.replicate 9 0).map
    fun c => gmv ty0 T D c fun _ => 1

/-- The trace. -/
abbrev tr := gTrace ty0 T D bV0 prog sched .localStop
/-- The last configuration. -/
abbrev fin := gFinal ty0 T D bV0 prog sched .localStop
/-- The operation steps. -/
abbrev steps := gSteps ty0 T D bV0 prog sched .localStop
/-- The named states. -/
abbrev σ := gNamed ty0 T D bV0 prog sched .localStop

/-- The graph: the initial writes of `x` and `y` (events 0 and 1), the events of the fourteen
steps, the lifecycle markers. In `mo`, `x`: initial, `x = 2`, `x = 1`; `y`: initial, `y = 2`,
`y = 1`. The reads read `x = 1` and `y = 1`. -/
def G : ListGraph 20 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨14, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => ⟨0, ⟨14, 1⟩, .marks (some (.unit 2 (.write 0))) none⟩
    | 2 => pEv 0 0 | 3 => pEv 0 1
    | 4 => lEv 0 2 0 (.spawn 1) | 5 => lEv 1 2 1 (.start 1)
    | 6 => lEv 0 3 0 (.spawn 2) | 7 => lEv 2 3 1 (.start 2)
    | 8 => accEv 1 4 (.atomic 1 .relaxed (.write 1))
    | 9 => accEv 1 5 (.atomic 2 .relaxed (.write 2))
    | 10 => pEv 1 6 | 11 => lEv 1 6 1 (.complete 1)
    | 12 => accEv 2 7 (.atomic 2 .relaxed (.write 1))
    | 13 => accEv 2 8 (.atomic 1 .relaxed (.write 2))
    | 14 => pEv 2 9 | 15 => lEv 2 9 1 (.complete 2)
    | 16 => lEv 0 10 0 (.join 1) | 17 => lEv 0 11 0 (.join 2)
    | 18 => accEv 0 12 (.unit 1 (.read 1))
    | _ => accEv 0 13 (.unit 2 (.read 1))
  uRange := rLeaf
  rf := [(8, 18), (12, 19)]
  mo := [(0, 13), (13, 8), (0, 8), (1, 9), (9, 12), (1, 12)]

/-- The correspondence. -/
def K : StepEvents (Fin 20) :=
  listK [2, 3, 4, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19] [(1, 5), (2, 7)]
    [(1, 11), (2, 15)]

/-- The initial writes. -/
def init (e : Fin 20) : Bool := e.val == 0 || e.val == 1

end GW7

set_option maxHeartbeats 8000000 in
/-- **Witness: two units written in crossed orders** (B1.4.1.4; C28, C31, C34, C40). The trace
of the program with its graph is an execution; the graph satisfies `StepOrders`, `UnitLeaf`, the
correspondence of values and the premises of coverage; the creator observes `x = 1` and
`y = 1`. -/
theorem witness_crossed_writes :
    EExecution (noRealFail (gI ty0 GW7.T GW7.D))
      (evalResultB kAtomic mutexLayout (gK ty0) GW7.T GW7.D) .localStop atomicStatics bV0
      GW7.prog GW7.tr GW7.fin GW7.G.toGraph GW7.K ∧
    StepOrders kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph GW7.K ∧
    UnitLeaf kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph GW7.K ∧
    ValueCorr kAtomic GW7.steps GW7.G.toGraph GW7.K ∧
    StepCovered kAtomic GW7.steps GW7.G.toGraph GW7.K GW7.init ∧
    ObsCovered kAtomic GW7.steps GW7.G.toGraph GW7.K ∧
    WriteCovered kAtomic GW7.steps GW7.G.toGraph GW7.K ∧
    GW7.fin.envAt 0 2 = some 1 ∧ GW7.fin.envAt 0 3 = some 1 := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW7.steps) (G := GW7.G.toGraph)
    (ρ := GW7.K) (by decide +kernel)
  exact ⟨gExec [(2, 1), (3, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1, how.2,
    by decide +kernel, by decide +kernel⟩

/-- **B1.4.1.4; C28**: no total order of the four writes that is compatible with `po` (`x = 1`
before `y = 2`, `y = 1` before `x = 2`) has `x = 1` and `y = 1` for last writes of their units.
The positions are those of `x = 1`, `y = 2`, `y = 1`, `x = 2` in the order. -/
theorem no_total_order (x1 y2 y1 x2 : Nat) (h1 : x1 < y2) (h2 : y1 < x2) :
    ¬ (x2 < x1 ∧ y2 < y1) := by
  omega

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/GraphWitnessesOrder.lean`

```lean
import Ern.ControlFlow.GraphWitnesses

/-!
# Evaluation model: concrete executions on the order of the trace and the order of steps

Concrete executions of the enriched instance with an event graph (B1.1.8, B1.4.1.4, B1.4.5,
B1.4.7, B1.1.9; C26–C34, C51 item 2(d)). They are not general proofs.

* `witness_trace_order`, `witness_trace_order_twin`: two writes of a `Synchronized` leaf by two
  contexts that a release/acquire pair orders in the graph, the trace in the other order. The
  logical store returns the content of the last write of the trace; the premise `TraceOrdered`
  holds; the content is not that of the last write in the order of steps.
* `witness_cycle_through_store`, `witness_invalid_through_store`: a value that no initial write
  has, valid or not, circulates through a leaf of the logical store whose write and read are in an
  order of the trace that `hb` reverses. `witness_store_ordered`: the twin, on which the
  propagation applies.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## The order of the trace against the order of steps (B1.4.1.4, B1.4.5) -/

namespace GW11

/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- The leaf 3 is `Synchronized`, the unit of leaf 1 is a flag. Context 1 writes 10 in leaf 3,
then the flag with `release`; context 2 reads the flag with `acquire`, then writes 20 in leaf 3;
the creator joins both and reads leaf 3. -/
def prog : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1, 3] .observe) ()),
    gop ty0 T D (.kernel (.derive 0 [1, 3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (bseq [gop ty0 T D (.store 1 [3] none (fun _ => 10)),
        gop ty0 T D (.store 1 [1] (some .release) (fun _ => 1))]) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (bseq [gop ty0 T D (.readShared 2 1 .acquire),
        gop ty0 T D (.store 2 [3] none (fun _ => 20))]) (some 1),
    .op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap,
    .op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap,
    gop ty0 T D (.kernel (.read 0 [3]) ()) (x := some 2)]

/-- The schedule: with `first`, context 2 runs before context 1; otherwise after it. The read of
the flag observes 1. -/
def sched (first : Bool) : List (Move (gI ty0 T D)) :=
  (List.replicate 13 0 ++ List.replicate 5 (if first then 2 else 1) ++
    List.replicate 5 (if first then 1 else 2) ++ List.replicate 6 0).map
    fun c => gmv ty0 T D c fun _ => 1

/-- The trace. -/
abbrev tr (first : Bool) := gTrace ty0 T D bV0 prog (sched first) .localStop
/-- The last configuration. -/
abbrev fin (first : Bool) := gFinal ty0 T D bV0 prog (sched first) .localStop
/-- The operation steps. -/
abbrev steps (first : Bool) := gSteps ty0 T D bV0 prog (sched first) .localStop

/-- The graph, the same for both traces: the initial write of the flag (event 0); context 1
writes leaf 3 (7) and the flag (8); context 2 reads the flag (11), from the write of context 1,
and writes leaf 3 (12); the creator reads leaf 3 (17). -/
def G : ListGraph 18 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨13, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0 | 2 => pEv 0 1
    | 3 => lEv 0 2 0 (.spawn 1) | 4 => lEv 1 2 1 (.start 1)
    | 5 => lEv 0 3 0 (.spawn 2) | 6 => lEv 2 3 1 (.start 2)
    | 7 => accEv 1 4 (.plain (rLeaf 3) .write)
    | 8 => accEv 1 5 (.atomic 1 .release (.write 1))
    | 9 => pEv 1 6 | 10 => lEv 1 6 1 (.complete 1)
    | 11 => accEv 2 7 (.atomic 1 .acquire (.read 1))
    | 12 => accEv 2 8 (.plain (rLeaf 3) .write)
    | 13 => pEv 2 9 | 14 => lEv 2 9 1 (.complete 2)
    | 15 => lEv 0 10 0 (.join 1) | 16 => lEv 0 11 0 (.join 2)
    | _ => accEv 0 12 (.plain (rLeaf 3) .read)
  uRange := rLeaf
  rf := [(8, 11)]
  mo := [(0, 8)]

/-- The correspondence, by trace. -/
def K (first : Bool) : StepEvents (Fin 18) :=
  listK (if first then [1, 2, 3, 5, 11, 12, 13, 7, 8, 9, 15, 16, 17]
    else [1, 2, 3, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17]) [(1, 4), (2, 6)] [(1, 10), (2, 14)]

/-- The initial writes. -/
def init (e : Fin 18) : Bool := e.val == 0

end GW11

set_option maxHeartbeats 8000000 in
/-- **Witness: the logical store follows the order of the trace** (B1.4.1.4, B1.4.5; C51 item
2(d)). In the trace context 2 runs first. The trace and the graph are an execution with the
correspondence of values and the premises of coverage. Steps 5 (context 2, content 20) and 7
(context 1, content 10) fix the content of leaf 3; in the order of steps, step 7 precedes step 5,
which precedes the read, step 12. The read returns 10, the content of step 7, the last of the
trace. The premise `TraceOrdered` holds: the content read is not that of the step that is maximal
in the order of steps among those that fix it before the read. -/
theorem witness_trace_order :
    EExecution (noRealFail (gI ty0 GW11.T GW11.D))
      (evalResultB kAtomic mutexLayout (gK ty0) GW11.T GW11.D) .localStop atomicStatics bV0
      GW11.prog (GW11.tr true) (GW11.fin true) GW11.G.toGraph (GW11.K true) ∧
    ValueCorr kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) ∧
    StepCovered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) GW11.init ∧
    ObsCovered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) ∧
    WriteCovered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) ∧
    (GW11.fin true).envAt 0 2 = some 10 ∧
    fixesAt kAtomic (GW11.steps true) 3 5 = true ∧
    fixesAt kAtomic (GW11.steps true) 3 7 = true ∧
    ((GW11.steps true)[5]?.bind fun x => x.req.written x.obs 3) = some 20 ∧
    ((GW11.steps true)[7]?.bind fun x => x.req.written x.obs 3) = some 10 ∧
    StepPrec GW11.G.toGraph (GW11.K true) 7 5 ∧ StepPrec GW11.G.toGraph (GW11.K true) 5 12 ∧
    TraceOrdered kAtomic (GW11.steps true) GW11.G.toGraph (GW11.K true) := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW11.steps true)
    (G := GW11.G.toGraph) (ρ := GW11.K true) (by decide +kernel)
  have hp12 : StepPrec GW11.G.toGraph (GW11.K true) 7 12 :=
    ⟨7, 17, by decide +kernel, by decide +kernel, by decide +kernel⟩
  refine ⟨gExec [(2, 1), (3, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1, how.2,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨7, 12, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨12, 17, by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  intro j x l k hx hr hlast
  have hlen : (GW11.steps true).length = 13 := by decide +kernel
  have hj : j < 13 := hlen ▸ (List.getElem?_eq_some_iff.1 hx).1
  have hreg : ∀ j, j < 13 →
      ((GW11.steps true)[j]?.map fun x => (x.req.readRegion, x.req.isXfer)) =
        some (if j = 12 then some [3] else none, false) := by decide +kernel
  have hx' := hreg j hj
  rw [hx] at hx'
  have hx'' : (x.req.readRegion, x.req.isXfer) = (if j = 12 then some [3] else none, false) :=
    Option.some.inj hx'
  have h1 : x.req.readRegion = if j = 12 then some [3] else none := congrArg Prod.fst hx''
  have h2 : x.req.isXfer = false := congrArg Prod.snd hx''
  rcases readsV_cases hr with ⟨ls, hls, hl⟩ | hxf
  · by_cases h12 : j = 12
    · subst h12
      rw [h1] at hls
      cases hls
      cases List.mem_singleton.1 hl
      have hk : k = 7 := lastFix_unique hlast
        (lastFix_of_check (by decide) (by decide +kernel) (by decide +kernel))
      subst hk
      exact hp12
    · simp [h1, h12] at hls
  · rw [h2] at hxf
    cases hxf

set_option maxHeartbeats 8000000 in
/-- **Twin of `witness_trace_order`** (B1.4.1.4, B1.4.5): the same program and the same graph,
the trace in the order of the graph: context 1 runs first. Steps 4 (context 1, content 10) and 8
(context 2, content 20) fix the content of leaf 3; step 4 precedes step 8, which precedes the
read, in the order of steps and in the trace. The read returns 20: the two orders agree. -/
theorem witness_trace_order_twin :
    EExecution (noRealFail (gI ty0 GW11.T GW11.D))
      (evalResultB kAtomic mutexLayout (gK ty0) GW11.T GW11.D) .localStop atomicStatics bV0
      GW11.prog (GW11.tr false) (GW11.fin false) GW11.G.toGraph (GW11.K false) ∧
    ValueCorr kAtomic (GW11.steps false) GW11.G.toGraph (GW11.K false) ∧
    StepCovered kAtomic (GW11.steps false) GW11.G.toGraph (GW11.K false) GW11.init ∧
    (GW11.fin false).envAt 0 2 = some 20 ∧
    fixesAt kAtomic (GW11.steps false) 3 4 = true ∧
    fixesAt kAtomic (GW11.steps false) 3 8 = true ∧
    ((GW11.steps false)[8]?.bind fun x => x.req.written x.obs 3) = some 20 ∧
    StepPrec GW11.G.toGraph (GW11.K false) 4 8 ∧ StepPrec GW11.G.toGraph (GW11.K false) 8 12 ∧
    LastFix kAtomic (GW11.steps false) 3 8 12 := by
  exact ⟨gExec [(2, 1), (3, 2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨7, 12, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨12, 17, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    lastFix_of_check (by decide) (by decide +kernel) (by decide +kernel)⟩

/-! ## A value circulates through the logical store (B1.4.7, B1.1.9) -/

/-- The conditions that the witnesses check together on a run of the executor with a list graph
(B1.1.8, B1.4.7; C26–C34): the execution, the conditions `StepOrders` and `UnitLeaf` of the
reference, the correspondence of values and the premises of coverage. -/
structure GWitness {n : Nat} (ty : Nat → Nat) (T : TypeContracts) (D : DeferredV) (V₀ : VStore)
    (p : Prog (gI ty T D)) (ms : List (Move (gI ty T D))) (G : ListGraph n Nat Nat Nat Nat)
    (ρ : StepEvents (Fin n)) (init : Fin n → Bool) : Prop where
  exec : EExecution (noRealFail (gI ty T D)) (evalResultB kAtomic mutexLayout (gK ty) T D)
    .localStop atomicStatics V₀ p (gTrace ty T D V₀ p ms .localStop)
    (gFinal ty T D V₀ p ms .localStop) G.toGraph ρ
  orders : StepOrders kAtomic mutexLayout refOrders (gNamed ty T D V₀ p ms .localStop)
    (eprojLabels (gTrace ty T D V₀ p ms .localStop)) G.toGraph ρ
  unitLeaf : UnitLeaf kAtomic mutexLayout refOrders (gNamed ty T D V₀ p ms .localStop)
    (eprojLabels (gTrace ty T D V₀ p ms .localStop)) G.toGraph ρ
  values : ValueCorr kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ
  covered : StepCovered kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ init
  obs : ObsCovered kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ
  writes : WriteCovered kAtomic (gSteps ty T D V₀ p ms .localStop) G.toGraph ρ

/-- The content is 0. -/
def isZero : Nat → Nat → Prop := fun _ v => v = 0

instance : ∀ l v, Decidable (isZero l v) := fun _ v => inferInstanceAs (Decidable (v = 0))

/-- The content is a valid value of the type of its leaf for the bounds `tyB`: the leaves 1 and 3
have the valid values 0 and 1. -/
def validB : Nat → Nat → Prop := fun l v => (gK tyB).Valid ((gK tyB).tyOf l) v

instance : ∀ l v, Decidable (validB l v) := fun l v => (gK tyB).validDec ((gK tyB).tyOf l) v

/-- 0 is valid on every leaf. -/
theorem validB_zero (l : Nat) : validB l 0 := by
  show tyB l = 0 ∨ 0 < tyB l
  unfold tyB
  split
  · exact .inr (by decide)
  · exact .inl rfl

/-- The observation domain of the contract on the bounds `ty0` is total: the instance on it is
the raw machine of every contract with the same type contracts (B1.4.7). -/
theorem ty0_total (l v : Nat) : (gK ty0).Valid ((gK ty0).tyOf l) v := .inl rfl

namespace GW42

/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := storeD kAtomic fun _ _ => 0
/-- The type contracts of the fragment on the bounds `tyB`: the read contract reads the store. -/
abbrev Td : TypeContracts := domContracts kAtomic (gK tyB)
/-- The type contracts with the trivial read contract, on the bounds `tyB`. -/
abbrev Tf : TypeContracts := fragContracts kAtomic (gK tyB)

section

variable (ty : Nat → Nat) (T : TypeContracts)

/-- The unit `x` is that of leaf 1, the leaf `p` is the `Synchronized` leaf 3. Context 1 reads `x`
with `acquire` and writes what it read in `p`; context 2 reads `p` and writes what it read in `x`
with `release`. Each context only copies what it read. -/
def prog : Prog (gI ty T D) :=
  bseq [gop ty T D (.kernel (.derive 0 [1, 3] .observe) ()),
    gop ty T D (.kernel (.derive 0 [1, 3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (bseq [gop ty T D (.readShared 1 1 .acquire) (x := some 0),
        .op (fun env => ⟨.store 1 [3] none (fun _ => env 0), rfl⟩) (fun _ => 0) none .trap])
      (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (bseq [gop ty T D (.kernel (.read 2 [3]) ()) (x := some 0),
        .op (fun env => ⟨.store 2 [1] (some .release) (fun _ => env 0), rfl⟩) (fun _ => 0) none
          .trap]) (some 1)]

/-- The schedule: the creator, then context 1 before context 2 with `rev`, after it otherwise.
The read of `x` observes `v`. -/
def sched (rev : Bool) (v : Nat) : List (Move (gI ty T D)) :=
  (List.replicate 10 0 ++ List.replicate 4 (if rev then 1 else 2) ++
    List.replicate 4 (if rev then 2 else 1)).map fun c => gmv ty T D c fun _ => v

/-- The operation steps. -/
abbrev steps (rev : Bool) (v : Nat) :=
  gSteps ty T D bV0 (prog ty T) (sched ty T rev v) .localStop

end

/-- The graph: the initial write of `x` (event 0), of value 0. Context 1 reads `x` (acquire) from
the write of context 2 (release), which is its only source, and writes `p`; context 2 reads `p`
and writes `x`. With `rev` the events of context 1 are those of steps 4 and 5; otherwise those of
steps 6 and 7. -/
def G (rev : Bool) (v : Nat) : ListGraph 11 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨8, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0 | 2 => pEv 0 1
    | 3 => lEv 0 2 0 (.spawn 1) | 4 => lEv 1 2 1 (.start 1)
    | 5 => lEv 0 3 0 (.spawn 2) | 6 => lEv 2 3 1 (.start 2)
    | 7 => if rev then accEv 1 4 (.atomic 1 .acquire (.read v))
      else accEv 2 4 (.plain (rLeaf 3) .read)
    | 8 => if rev then accEv 1 5 (.plain (rLeaf 3) .write)
      else accEv 2 5 (.atomic 1 .release (.write v))
    | 9 => if rev then accEv 2 6 (.plain (rLeaf 3) .read)
      else accEv 1 6 (.atomic 1 .acquire (.read v))
    | _ => if rev then accEv 2 7 (.atomic 1 .release (.write v))
      else accEv 1 7 (.plain (rLeaf 3) .write)
  uRange := rLeaf
  rf := [(if rev then (10, 7) else (8, 9))]
  mo := [(0, if rev then 10 else 8)]

/-- The correspondence. -/
def K : StepEvents (Fin 11) := listK [1, 2, 3, 5, 7, 8, 9, 10] [(1, 4), (2, 6)] []

/-- The initial writes. -/
def init (e : Fin 11) : Bool := e.val == 0

end GW42

set_option maxHeartbeats 8000000 in
/-- **Witness: a value that no initial write has, through the logical store** (B1.4.7, B1.1.9;
C34.1, C34.6), with the read contract that reads the store. Context 1 runs first and observes 1
on `x`; it writes 1 in `p` (step 5); context 2 reads it (step 6) and writes it in `x` (step 7),
the source of the observation. The initial write and the initial store have the value 0; each
context only copies. The execution, the conditions of the reference, the correspondence of values
and the premises of coverage hold, with every premise of `propagation` for the predicate `isZero`
other than the order: `OrdAt` fails at step 6, which precedes in the order of steps the step 5
that fixes what it reads. The two accesses of `p` are ordered by `hb`: there is no race. The
observation of step 4 is 1. The trace does not satisfy `EPriorWrite`: the observation reads a
write placed after it in the trace. -/
theorem witness_cycle_through_store :
    GWitness tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td) (GW42.sched tyB GW42.Td true 1)
      (GW42.G true 1) GW42.K GW42.init ∧
    StepPremises kAtomic isZero (fun _ _ => 0) (GW42.steps tyB GW42.Td true 1) ∧
    InitWritesOK kAtomic isZero (GW42.steps tyB GW42.Td true 1) (GW42.G true 1).toGraph GW42.K
      GW42.init ∧
    (∀ l v, bV0 l = some v → isZero l v) ∧
    ((GW42.steps tyB GW42.Td true 1)[4]?.bind fun x => x.req.obsAt x.obs 1) = some 1 ∧
    LastFix kAtomic (GW42.steps tyB GW42.Td true 1) 3 5 6 ∧
    StepPrec (GW42.G true 1).toGraph GW42.K 6 5 ∧
    ¬ OrdAt kAtomic (GW42.steps tyB GW42.Td true 1) (GW42.G true 1).toGraph GW42.K 6 ∧
    ¬ EPriorWrite (GW42.steps tyB GW42.Td true 1) := by
  have hok : gOk tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td) (GW42.sched tyB GW42.Td true 1)
    .localStop = true := by decide +kernel
  have hcons : (GW42.G true 1).toGraph.EventConsistent := by decide +kernel
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW42.steps tyB GW42.Td true 1)
    (G := (GW42.G true 1).toGraph) (ρ := GW42.K) (by decide +kernel)
  have hlast : LastFix kAtomic (GW42.steps tyB GW42.Td true 1) 3 5 6 :=
    lastFix_of_check (by decide) (by decide +kernel) (by decide +kernel)
  have hrev : StepPrec (GW42.G true 1).toGraph GW42.K 6 5 :=
    ⟨9, 8, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hinit : ∀ l v, bV0 l = some v → isZero l v := fun l v h => by
    unfold bV0 at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  obtain ⟨x, hx, hr⟩ := readsV_of_check (ks := kAtomic)
    (steps := GW42.steps tyB GW42.Td true 1) (j := 6) (l := 3) (by decide +kernel)
  exact ⟨⟨gExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1,
      how.2⟩,
    stepPremises_of_check (N := 7) (opSteps_chain (gPreExec hok)) (fun _ h => bV0_none h)
      (fun _ _ => rfl) (by decide +kernel),
    initWrites_of_value (v₀ := 0) (by decide +kernel) (fun _ => rfl), hinit,
    by decide +kernel, hlast, hrev, not_ordAt_of_rev hx hr hlast hrev hcons.2.2.2.2.1,
    fun h => absurd (priorWrite_iff.2 h) (by decide +kernel)⟩

set_option maxHeartbeats 8000000 in
/-- **Witness: a value that is not valid, through the logical store** (B1.4.7, B1.1.9), with the
trivial read contract. The observation domain is total (`ty0_total`); the type contracts are
those of the bounds `tyB`, for which 2 is not valid on `x`. Context 1 observes 2 on `x`, writes it
in `p`; context 2 reads it and writes it in `x`. The initial write and the initial store are
valid; each context only copies. Every premise of `propagation` for the validity `validB` other
than the order holds; `OrdAt` fails at step 6, and the two accesses of `p` are ordered by `hb`.
With the read contract that reads the store, the executor does not follow the schedule. -/
theorem witness_invalid_through_store :
    GWitness ty0 GW42.Tf GW42.D bV0 (GW42.prog ty0 GW42.Tf) (GW42.sched ty0 GW42.Tf true 2)
      (GW42.G true 2) GW42.K GW42.init ∧
    StepPremises kAtomic validB (fun _ _ => 0) (GW42.steps ty0 GW42.Tf true 2) ∧
    InitWritesOK kAtomic validB (GW42.steps ty0 GW42.Tf true 2) (GW42.G true 2).toGraph GW42.K
      GW42.init ∧
    (∀ l v, bV0 l = some v → validB l v) ∧
    ((GW42.steps ty0 GW42.Tf true 2)[4]?.bind fun x => x.req.obsAt x.obs 1) = some 2 ∧
    ¬ validB 1 2 ∧
    LastFix kAtomic (GW42.steps ty0 GW42.Tf true 2) 3 5 6 ∧
    StepPrec (GW42.G true 2).toGraph GW42.K 6 5 ∧
    ¬ OrdAt kAtomic (GW42.steps ty0 GW42.Tf true 2) (GW42.G true 2).toGraph GW42.K 6 ∧
    gOk ty0 GW42.Td GW42.D bV0 (GW42.prog ty0 GW42.Td) (GW42.sched ty0 GW42.Td true 2)
      .localStop = false := by
  have hok : gOk ty0 GW42.Tf GW42.D bV0 (GW42.prog ty0 GW42.Tf) (GW42.sched ty0 GW42.Tf true 2)
    .localStop = true := by decide +kernel
  have hcons : (GW42.G true 2).toGraph.EventConsistent := by decide +kernel
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW42.steps ty0 GW42.Tf true 2)
    (G := (GW42.G true 2).toGraph) (ρ := GW42.K) (by decide +kernel)
  have hlast : LastFix kAtomic (GW42.steps ty0 GW42.Tf true 2) 3 5 6 :=
    lastFix_of_check (by decide) (by decide +kernel) (by decide +kernel)
  have hrev : StepPrec (GW42.G true 2).toGraph GW42.K 6 5 :=
    ⟨9, 8, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have hinit : ∀ l v, bV0 l = some v → validB l v := fun l v h => by
    unfold bV0 at h
    split at h
    · cases h
      exact validB_zero l
    · cases h
  obtain ⟨x, hx, hr⟩ := readsV_of_check (ks := kAtomic)
    (steps := GW42.steps ty0 GW42.Tf true 2) (j := 6) (l := 3) (by decide +kernel)
  exact ⟨⟨gExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1,
      how.2⟩,
    stepPremises_of_check (N := 7) (opSteps_chain (gPreExec hok)) (fun _ h => bV0_none h)
      (fun l _ => validB_zero l) (by decide +kernel),
    initWrites_of_value (v₀ := 0) (by decide +kernel) validB_zero, hinit,
    by decide +kernel, by decide +kernel, hlast, hrev,
    not_ordAt_of_rev hx hr hlast hrev hcons.2.2.2.2.1, by decide +kernel⟩

set_option maxHeartbeats 8000000 in
/-- **Twin of `witness_cycle_through_store`** (B1.4.7; C34.1, C34.6): the same program, context
2 first. It reads 0 in `p` and writes it in `x`; context 1 observes 0 and writes it in `p`. Every
premise of `propagation` for `isZero` holds, the order included (`TraceOrdered`), and its
conclusion follows: every value observed, read in the logical store or written is 0. The trace
satisfies `EPriorWrite`. -/
theorem witness_store_ordered :
    GWitness tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td) (GW42.sched tyB GW42.Td false 0)
      (GW42.G false 0) GW42.K GW42.init ∧
    StepPremises kAtomic isZero (fun _ _ => 0) (GW42.steps tyB GW42.Td false 0) ∧
    InitWritesOK kAtomic isZero (GW42.steps tyB GW42.Td false 0) (GW42.G false 0).toGraph
      GW42.K GW42.init ∧
    TraceOrdered kAtomic (GW42.steps tyB GW42.Td false 0) (GW42.G false 0).toGraph GW42.K ∧
    EPriorWrite (GW42.steps tyB GW42.Td false 0) ∧
    (∀ j x d, (GW42.steps tyB GW42.Td false 0)[j]? = some x → GW42.K.ev j = some d →
      x.ObsOK isZero ∧ (∀ l v, x.ReadsV kAtomic l → x.pre.2 l = some v → isZero l v) ∧
        x.WrOK isZero) := by
  have hok : gOk tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td)
    (GW42.sched tyB GW42.Td false 0) .localStop = true := by decide +kernel
  have hcons : (GW42.G false 0).toGraph.EventConsistent := by decide +kernel
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW42.steps tyB GW42.Td false 0)
    (G := (GW42.G false 0).toGraph) (ρ := GW42.K) (by decide +kernel)
  have hw : GWitness tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td)
      (GW42.sched tyB GW42.Td false 0) (GW42.G false 0) GW42.K GW42.init :=
    ⟨gExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1,
      how.2⟩
  have hch := opSteps_chain (gPreExec hok)
  have hsp : StepPremises kAtomic isZero (fun _ _ => 0) (GW42.steps tyB GW42.Td false 0) :=
    stepPremises_of_check (N := 7) hch (fun _ h => bV0_none h) (fun _ _ => rfl)
      (by decide +kernel)
  have hiw : InitWritesOK kAtomic isZero (GW42.steps tyB GW42.Td false 0)
      (GW42.G false 0).toGraph GW42.K GW42.init :=
    initWrites_of_value (v₀ := 0) (by decide +kernel) (fun _ => rfl)
  have hinit : ∀ l v, bV0 l = some v → isZero l v := fun l v h => by
    unfold bV0 at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  have hto : TraceOrdered kAtomic (GW42.steps tyB GW42.Td false 0) (GW42.G false 0).toGraph
      GW42.K := by
    intro j x l k hx hr hlast
    have hlen : (GW42.steps tyB GW42.Td false 0).length = 8 := by decide +kernel
    have hj : j < 8 := hlen ▸ (List.getElem?_eq_some_iff.1 hx).1
    have hreg : ∀ j, j < 8 →
        ((GW42.steps tyB GW42.Td false 0)[j]?.map fun x => (x.req.readRegion, x.req.isXfer)) =
          some (if j = 4 then some [3] else none, false) := by decide +kernel
    have hx' := hreg j hj
    rw [hx] at hx'
    have hx'' : (x.req.readRegion, x.req.isXfer) = (if j = 4 then some [3] else none, false) :=
      Option.some.inj hx'
    have h1 : x.req.readRegion = if j = 4 then some [3] else none := congrArg Prod.fst hx''
    have h2 : x.req.isXfer = false := congrArg Prod.snd hx''
    rcases readsV_cases hr with ⟨ls, hls, hl⟩ | hxf
    · by_cases h4 : j = 4
      · subst h4
        rw [h1] at hls
        cases hls
        cases List.mem_singleton.1 hl
        obtain ⟨y, hy, hf⟩ := hlast.2.1
        have hno : ∀ k, k < 4 → fixesAt kAtomic (GW42.steps tyB GW42.Td false 0) 3 k = false := by
          decide +kernel
        have := hno k hlast.1
        unfold fixesAt at this
        rw [hy] at this
        exact absurd hf (of_decide_eq_false this)
      · simp [h1, h4] at hls
    · rw [h2] at hxf
      cases hxf
  have hl : (GW42.steps tyB GW42.Td false 0).map (fun x => eLabel x.req x.ctx x.obs) =
      eprojLabels (gTrace tyB GW42.Td GW42.D bV0 (GW42.prog tyB GW42.Td)
        (GW42.sched tyB GW42.Td false 0) .localStop) := opSteps_labels _ _
  have hcor := hw.exec.corresponds
  have hul := hw.unitLeaf
  rw [← hl] at hcor hul
  exact ⟨hw, hsp, hiw, hto, priorWrite_iff.1 (by decide +kernel), fun j x d hj hd =>
    propagation hch hcons hw.exec.finitePast hcor hul hw.values hw.covered hw.obs hsp.one
      hsp.noCtl hsp.nonUnit hiw hinit hsp.xfer hsp.resid hsp.dom hsp.lwf d
      (fun j' _ _ _ => hto j') j x d hj hd (.inl rfl)⟩

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`

```lean
import Ern.ControlFlow.GraphWitnessesOrder

/-!
# Evaluation model: prior writes, a leaf without unit, a grouping of events

Concrete executions of the enriched instance with an event graph, and one relational witness
(B1.1.8, B1.1.9, B1.4.1.4, B1.4.5, B1.4.7; C26–C34, C38). They are not general proofs.

* `witness_reads_initial_write` (B1.4.1.4, B1.1.9): an execution with the correspondence of
  values whose trace does not satisfy `EPriorWrite`: its read reads the initial write.
* `witness_prior_write_trace`, `prior_write_no_graph` (B1.4.1.4, B1.1.9; C34): a trace of one
  context that satisfies `EPriorWrite` and that no graph justifies;
  `witness_initial_write_justifies`, `witness_write_cover_needed`: the two premises of that
  statement that are necessary.
* `witness_zero_size`, `read_obs_determined` (C38; B1.4.5): the observation of an `Atomic` leaf of
  zero size.
* `witness_grouping_cycle` (B1.4.1.4): a consistent graph and a grouping of its events, with one
  group of two events, whose induced order has a cycle.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- An element of a list at an index, with a property that a check establishes. -/
theorem getElem?_pred {α : Type} {l : List α} {i : Nat} {p : α → Bool}
    (h : l[i]?.map p = some true) : ∃ x, l[i]? = some x ∧ p x = true := by
  cases hx : l[i]? with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; exact ⟨x, rfl, Option.some.inj h⟩

/-! ## Prior writes (B1.4.1.4, B1.1.9; C34) -/

namespace GW40

/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := storeD kAtomic fun _ _ => 0
/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)

/-- One context derives an `Observe` authority on the unit `x` (leaf 1) and reads `x`. -/
def progA : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    gop ty0 T D (.readShared 1 1 .relaxed) (x := some 0)]

/-- The schedule; the read observes 0. -/
def schedA : List (Move (gI ty0 T D)) := (List.replicate 4 0).map fun c => gmv ty0 T D c

/-- The operation steps. -/
abbrev stepsA := gSteps ty0 T D bV0 progA schedA .localStop

/-- The graph: the initial write of `x` (event 0), of value 0, which the read (event 2) reads. -/
def GA : ListGraph 3 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨2, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0
    | _ => accEv 0 1 (.atomic 1 .relaxed (.read 0))
  uRange := rLeaf
  rf := [(0, 2)]
  mo := []

/-- The correspondence. -/
def KA : StepEvents (Fin 3) := listK [1, 2] [] []

/-- The initial writes. -/
def initA (e : Fin 3) : Bool := e.val == 0

/-- One context derives an `Observe` authority on the unit `x`, writes 1 then 2 in `x`, and reads
`x`. -/
def progB : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    gop ty0 T D (.store 1 [1] (some .relaxed) (fun _ => 1)),
    gop ty0 T D (.store 1 [1] (some .relaxed) (fun _ => 2)),
    gop ty0 T D (.readShared 1 1 .relaxed) (x := some 0)]

/-- The schedule; the read observes 1. -/
def schedB : List (Move (gI ty0 T D)) :=
  (List.replicate 10 0).map fun c => gmv ty0 T D c fun _ => 1

/-- The trace. -/
abbrev trB := gTrace ty0 T D bV0 progB schedB .localStop
/-- The operation steps. -/
abbrev stepsB := gSteps ty0 T D bV0 progB schedB .localStop
/-- The named states. -/
abbrev σB := gNamed ty0 T D bV0 progB schedB .localStop

/-- A graph for the trace of `progB`: event 0 is a write of 1 in `x` by a context that has no
step, the last modification in `mo`; the read (event 4) reads it. -/
def GI : ListGraph 5 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨7, ⟨4, 0⟩, .marks (some (.unit 1 (.write 1))) none⟩
    | 1 => pEv 0 0
    | 2 => accEv 0 1 (.atomic 1 .relaxed (.write 1))
    | 3 => accEv 0 2 (.atomic 1 .relaxed (.write 2))
    | _ => accEv 0 3 (.atomic 1 .relaxed (.read 1))
  uRange := rLeaf
  rf := [(0, 4)]
  mo := [(2, 3), (3, 0), (2, 0)]

/-- The correspondence. -/
def KI : StepEvents (Fin 5) := listK [1, 2, 3, 4] [] []

/-- The initial writes. -/
def initI (e : Fin 5) : Bool := e.val == 0

/-- One context writes 1 in `x`, replaces the content of `x` by 2 in an RMW, and reads `x`. -/
def progC : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    gop ty0 T D (.store 1 [1] (some .relaxed) (fun _ => 1)),
    gop ty0 T D (.rmw 1 1 .relaxed (fun _ => 2)),
    gop ty0 T D (.readShared 1 1 .relaxed) (x := some 0)]

/-- The schedule; the RMW and the read observe 1. -/
def schedC : List (Move (gI ty0 T D)) :=
  (List.replicate 10 0).map fun c => gmv ty0 T D c fun _ => 1

/-- The operation steps. -/
abbrev stepsC := gSteps ty0 T D bV0 progC schedC .localStop

/-- A graph for the trace of `progC`: the initial write of `x` (event 0), of value 0; the event
of the RMW (event 3) is an access that designates the unit and has a read component only. -/
def GC : ListGraph 5 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨4, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => pEv 0 0
    | 2 => accEv 0 1 (.atomic 1 .relaxed (.write 1))
    | 3 => accEv 0 2 (.unit 1 (.read 1))
    | _ => accEv 0 3 (.atomic 1 .relaxed (.read 1))
  uRange := rLeaf
  rf := [(2, 3), (2, 4)]
  mo := [(0, 2)]

/-- The correspondence. -/
def KC : StepEvents (Fin 5) := listK [1, 2, 3, 4] [] []

/-- The initial writes. -/
def initC (e : Fin 5) : Bool := e.val == 0

end GW40

set_option maxHeartbeats 4000000 in
/-- **Witness: a read of the initial write** (B1.4.1.4, B1.1.9; C31, C34.1). The trace is a typed
pre-execution, the projection of an execution with the correspondence of values; it does not
satisfy `EPriorWrite`: no step writes before the read, which reads the initial write. -/
theorem witness_reads_initial_write :
    GWitness ty0 GW40.T GW40.D bV0 GW40.progA GW40.schedA GW40.GA GW40.KA GW40.initA ∧
    GW40.GA.toGraph.rf 0 2 ∧ GW40.initA 0 = true ∧ ¬ EPriorWrite GW40.stepsA := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW40.stepsA)
    (G := GW40.GA.toGraph) (ρ := GW40.KA) (by decide +kernel)
  exact ⟨⟨gExec [] (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1,
      how.2⟩,
    by decide +kernel, rfl, fun h => absurd (priorWrite_iff.2 h) (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: a trace that the prior writes accept** (B1.4.1.4, B1.1.9). The executor follows
the schedule: the trace is a typed pre-execution. It satisfies `EPriorWrite`: the read observes
1, which step 1 wrote. -/
theorem witness_prior_write_trace :
    gOk ty0 GW40.T GW40.D bV0 GW40.progB GW40.schedB .localStop = true ∧
    EPriorWrite GW40.stepsB ∧
    (GW40.stepsB[3]?.bind fun x => x.req.obsAt x.obs 1) = some 1 :=
  ⟨by decide +kernel, priorWrite_iff.1 (by decide +kernel), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- **B1.4.1.4; C34**: no graph justifies the trace of `witness_prior_write_trace`. No
`EventConsistent` graph has the correspondence of the reference and of values with it, when
every step that has a unit has an event and no initial write has the value 1: the write of 2 is
between the write of 1 and the read in `po`. An instance of `prior_write_unjustified`, whose
premises `ObsCovered` and `WriteCovered` follow here from `covered_of_unitLeaf`. The premise on
the initial writes is necessary: `witness_initial_write_justifies`. -/
theorem prior_write_no_graph {E U S : Type} {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E}
    {init : E → Bool} (hcons : G.EventConsistent)
    (hcor : Corresponds G GW40.σB (eprojLabels GW40.trB) ρ)
    (hul : UnitLeaf kAtomic mutexLayout refOrders GW40.σB (eprojLabels GW40.trB) G ρ)
    (hvc : ValueCorr kAtomic GW40.stepsB G ρ) (hcov : StepCovered kAtomic GW40.stepsB G ρ init)
    (hinit : ∀ w, init w = true → G.valW w ≠ some 1) : False := by
  have hl : GW40.stepsB.map (fun x => eLabel x.req x.ctx x.obs) = eprojLabels GW40.trB :=
    opSteps_labels _ _
  have hlen : GW40.stepsB.length = 4 := by decide +kernel
  obtain ⟨yi, hi, hpi⟩ := getElem?_pred (l := GW40.stepsB) (i := 1)
    (p := fun y => decide (y.ctx = 0)) (by decide +kernel)
  obtain ⟨yk, hk, hpk⟩ := getElem?_pred (l := GW40.stepsB) (i := 2)
    (p := fun y => decide (y.ctx = 0 ∧ y.req.units kAtomic = [1] ∧
      y.req.written y.obs 1 = some 2)) (by decide +kernel)
  obtain ⟨x, hj, hpj⟩ := getElem?_pred (l := GW40.stepsB) (i := 3)
    (p := fun y => decide (y.ctx = 0 ∧ y.req.units kAtomic = [1] ∧
      y.req.obsAt y.obs 1 = some 1)) (by decide +kernel)
  have hci : yi.ctx = 0 := of_decide_eq_true hpi
  obtain ⟨hck, huk, hwk⟩ : yk.ctx = 0 ∧ yk.req.units kAtomic = [1] ∧
    yk.req.written yk.obs 1 = some 2 := of_decide_eq_true hpk
  obtain ⟨hcj, huj, hobs⟩ : x.ctx = 0 ∧ x.req.units kAtomic = [1] ∧
    x.req.obsAt x.obs 1 = some 1 := of_decide_eq_true hpj
  have honly : ∀ m z, GW40.stepsB[m]? = some z → z.req.units kAtomic = [1] →
      z.req.written z.obs 1 = some 1 → m = 1 := by
    have hdec : ∀ m, m < 4 → m ≠ 1 →
        (GW40.stepsB[m]?.bind fun z => z.req.written z.obs 1) ≠ some 1 := by decide +kernel
    intro m z hz _ hw
    refine Decidable.byContradiction fun hne => ?_
    have := hdec m (hlen ▸ (List.getElem?_eq_some_iff.1 hz).1) hne
    rw [hz] at this
    exact this hw
  obtain ⟨ak, hak, hlk⟩ : ∃ a ∈ stepAcc kAtomic mutexLayout refOrders GW40.σB
      (eprojLabels GW40.trB) 2, a.leaf = 1 := by decide +kernel
  obtain ⟨aj, haj, hlj⟩ : ∃ a ∈ stepAcc kAtomic mutexLayout refOrders GW40.σB
      (eprojLabels GW40.trB) 3, a.leaf = 1 := by decide +kernel
  have hak' := stepAccess_of_mem hak
  have haj' := stepAccess_of_mem haj
  have hacc : ∀ i x l, GW40.stepsB[i]? = some x → x.req.units kAtomic = [l] →
      ∃ a, StepAccess kAtomic mutexLayout refOrders GW40.σB (eprojLabels GW40.trB) i a ∧
        a.leaf = l ∧ AtomicLeaf kAtomic l ∧ ¬ ZeroAtomic kAtomic l := by
    have hu : ∀ i, i < 4 → (GW40.stepsB[i]?.map fun x => x.req.units kAtomic) =
        some (if i = 0 then [] else [1]) := by decide +kernel
    have ha : ∀ i, i < 4 → i ≠ 0 → ∃ a ∈ stepAcc kAtomic mutexLayout refOrders GW40.σB
        (eprojLabels GW40.trB) i, a.leaf = 1 := by decide +kernel
    intro i x l hx hxu
    have hi4 : i < 4 := hlen ▸ (List.getElem?_eq_some_iff.1 hx).1
    have h1 := hu i hi4
    rw [hx] at h1
    have h2 : x.req.units kAtomic = if i = 0 then [] else [1] := Option.some.inj h1
    rw [hxu] at h2
    by_cases h0 : i = 0
    · simp [h0] at h2
    · simp [h0] at h2
      subst h2
      obtain ⟨a, ham, hal⟩ := ha i hi4 h0
      exact ⟨a, stepAccess_of_mem ham, hal, by decide +kernel, by decide +kernel⟩
  rw [← hl] at hcor hul hak' haj' hacc
  obtain ⟨hoc, hwc⟩ := covered_of_unitLeaf hul hvc hcov hacc (by decide +kernel)
  exact prior_write_unjustified hi hk hj (by decide) (by decide) (hci.trans hck.symm)
    (hck.trans hcj.symm) huk huj hwk hobs honly (by decide +kernel) (by decide +kernel) hak' haj'
    hlk hlj hcons hcor hul hvc hcov hoc hwc (by decide +kernel) (by decide +kernel) hinit

set_option maxHeartbeats 4000000 in
/-- **Witness: a write that is the event of no step justifies the trace** (B1.4.1.4, B1.1.9;
C31, C34). The trace of `witness_prior_write_trace` with the graph `GW40.GI`: the execution, the
conditions of the reference, the correspondence of values and the premises of coverage hold. The
read reads a write of 1 that is the event of no step, placed last in `mo`: the premise of
`prior_write_no_graph` on the initial writes is necessary. -/
theorem witness_initial_write_justifies :
    GWitness ty0 GW40.T GW40.D bV0 GW40.progB GW40.schedB GW40.GI GW40.KI GW40.initI ∧
    GW40.initI 0 = true ∧ GW40.GI.toGraph.valW 0 = some 1 ∧ GW40.GI.toGraph.rf 0 4 ∧
    GW40.GI.toGraph.mo 3 0 := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW40.stepsB)
    (G := GW40.GI.toGraph) (ρ := GW40.KI) (by decide +kernel)
  exact ⟨⟨gExec [] (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel)
        (by decide +kernel) (by decide +kernel),
      valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel), how.1,
      how.2⟩,
    rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: the event of an RMW without a write component** (B1.4.1.4; C31, C34, C39). The
trace writes 1, replaces it by 2 in an RMW that observes 1, and reads 1; it satisfies
`EPriorWrite`. With the graph `GW40.GC` the execution, `StepOrders`, `UnitLeaf`, the
correspondence of values, the coverage and `ObsCovered` hold, and no initial write has the value
1; the event of the RMW has no write component, and `WriteCovered` fails. The read is justified:
the premise `WriteCovered` of `prior_write_unjustified` is necessary for a step that reads and
writes its unit. -/
theorem witness_write_cover_needed :
    EExecution (noRealFail (gI ty0 GW40.T GW40.D))
      (evalResultB kAtomic mutexLayout (gK ty0) GW40.T GW40.D) .localStop atomicStatics bV0
      GW40.progC (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop)
      (gFinal ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop) GW40.GC.toGraph
      GW40.KC ∧
    StepOrders kAtomic mutexLayout refOrders
      (gNamed ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop)
      (eprojLabels (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop))
      GW40.GC.toGraph GW40.KC ∧
    UnitLeaf kAtomic mutexLayout refOrders
      (gNamed ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop)
      (eprojLabels (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop))
      GW40.GC.toGraph GW40.KC ∧
    ValueCorr kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC ∧
    StepCovered kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC GW40.initC ∧
    ObsCovered kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC ∧
    ¬ WriteCovered kAtomic GW40.stepsC GW40.GC.toGraph GW40.KC ∧
    EPriorWrite GW40.stepsC ∧
    (∀ w, GW40.initC w = true → GW40.GC.toGraph.valW w ≠ some 1) ∧
    (∀ x ∈ GW40.stepsC, OneUnit kAtomic x.req ∧ NoCtl x.req) := by
  refine ⟨gExec [] (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel),
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    valueCorr_of_check (by decide +kernel), covered_of_check (by decide +kernel),
    obsCovered_of_check (by decide +kernel), fun hwc => ?_, priorWrite_iff.1 (by decide +kernel),
    by decide +kernel, by decide +kernel⟩
  obtain ⟨x, hx, hp⟩ := getElem?_pred (l := GW40.stepsC) (i := 2)
    (p := fun y => decide (y.req.units kAtomic = [1] ∧ y.req.written y.obs 1 = some 2))
    (by decide +kernel)
  obtain ⟨hu, hw⟩ : x.req.units kAtomic = [1] ∧ x.req.written x.obs 1 = some 2 :=
    of_decide_eq_true hp
  obtain ⟨e, v', he, hv⟩ := hwc 2 x 1 2 hx hu hw
  have he' : GW40.KC.ev 2 = some 3 := by decide +kernel
  cases he'.symm.trans he
  have : GW40.GC.toGraph.valW 3 = none := by decide +kernel
  rw [this] at hv
  cases hv

/-! ## An `Atomic` leaf of zero size (C38; B1.4.5) -/

/-- **C38; B1.4.5**: on a leaf whose type has a single valid value, the typed observation of an
ordinary read is determined: two observations of the request agree on the leaf. -/
theorem read_obs_determined {ks : KShared} {K : TyContract} {a : Nat} {ls : List Nat} {l : Nat}
    (h1 : ∀ v v', K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) v' → v = v')
    (o o' : EObs ks K (.kernel (.read a ls) ())) :
    EReq.obsAt (.kernel (.read a ls) ()) o l = EReq.obsAt (.kernel (.read a ls) ()) o' l := by
  show (if h : l ∈ ls ∧ AtomicLeaf ks l then some (o l h.1 h.2).1 else none) =
    (if h : l ∈ ls ∧ AtomicLeaf ks l then some (o' l h.1 h.2).1 else none)
  split
  · exact congrArg some (h1 _ _ (o l _ _).2 (o' l _ _).2)
  · rfl

namespace GW56

/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := storeD kAtomic fun _ _ => 0
/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)

/-- The root reads the `Atomic` leaf 6, of zero size. -/
def prog : Prog (gI ty0 T D) := bseq [gop ty0 T D (.kernel (.read 0 [6]) ()) (x := some 0)]

/-- The schedule; the read observes 1 with `b`, 0 otherwise. -/
def sched (b : Bool) : List (Move (gI ty0 T D)) := [gmv ty0 T D 0 fun _ => if b then 1 else 0]

/-- The operation steps. -/
abbrev steps (b : Bool) := gSteps ty0 T D bV0 prog (sched b) .localStop

/-- The graph, the same for both observations: the event of the read, which designates no unit
and carries no value. -/
def G : ListGraph 1 Nat Nat Nat Nat where
  ev _ := pEv 0 0
  uRange := rLeaf
  rf := []
  mo := []

/-- The correspondence. -/
def K : StepEvents (Fin 1) := listK [0] [] []

/-- No initial write. -/
def init (_ : Fin 1) : Bool := false

end GW56

set_option maxHeartbeats 4000000 in
/-- **Witness: an observation that the graph does not constrain** (C38; B1.4.5), on the instance
whose observation domain is total. The read of the `Atomic` leaf of zero size observes 1 with `b`
and 0 otherwise; the leaf has no unit; the same graph, with the same correspondence, gives an
execution with the correspondence of values and the premises of coverage in both cases. -/
theorem witness_zero_size (b : Bool) :
    GWitness ty0 GW56.T GW56.D bV0 GW56.prog (GW56.sched b) GW56.G GW56.K GW56.init ∧
    ((GW56.steps b)[0]?.bind fun x => x.req.obsAt x.obs 6) = some (if b then 1 else 0) ∧
    (∀ x ∈ GW56.steps b, x.req.units kAtomic = []) := by
  have how := obsWrite_of_check (ks := kAtomic) (steps := GW56.steps b)
    (G := GW56.G.toGraph) (ρ := GW56.K) (by cases b <;> decide +kernel)
  exact ⟨⟨gExec [] (by cases b <;> decide +kernel) (by decide +kernel)
        (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
        (by cases b <;> decide +kernel),
      stepOrders_of_check (listK_none (by cases b <;> decide +kernel))
        (by cases b <;> decide +kernel),
      unitLeaf_of_check (listK_none (by cases b <;> decide +kernel))
        (by cases b <;> decide +kernel) (by cases b <;> decide +kernel)
        (by cases b <;> decide +kernel),
      valueCorr_of_check (by cases b <;> decide +kernel),
      covered_of_check (by cases b <;> decide +kernel), how.1, how.2⟩,
    by cases b <;> decide +kernel, by cases b <;> decide +kernel⟩

/-! ## A grouping of events whose induced order has a cycle (B1.4.1.4) -/

/-- The order that a grouping of the events induces on the groups (B1.4.1.4; C33): two distinct
groups, an event of the first is before an event of the second in `hb`. -/
def GroupPrec {E U V S : Type} (G : Events.Graph E Nat U V S) (grp : E → Nat) (i j : Nat) :
    Prop :=
  i ≠ j ∧ ∃ a b, grp a = i ∧ grp b = j ∧ G.HB a b

namespace GW61

/-- The graph: context 0 creates context 1 (event 0) and joins it (event 3); context 1 starts
(event 1) and completes (event 2). -/
def G : ListGraph 4 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => lEv 0 0 0 (.spawn 1)
    | 1 => lEv 1 0 0 (.start 1)
    | 2 => lEv 1 1 0 (.complete 1)
    | _ => lEv 0 1 0 (.join 1)
  uRange := rLeaf
  rf := []
  mo := []

/-- The grouping: the creation and the join are one group, of two events. -/
def grp (e : Fin 4) : Nat :=
  match e.val with
  | 1 => 1
  | 2 => 2
  | _ => 0

end GW61

/-- **Witness: a cycle of grouping** (B1.4.1.4; C32, C33), relational, outside the machine. The
graph is `EventConsistent`. The group 0 holds the two events of the creation and of the join of a
context; the order induced on the groups has the cycle 0, 1, 2, 0. -/
theorem witness_grouping_cycle :
    GW61.G.toGraph.EventConsistent ∧ GW61.G.toGraph.FiniteCausalPast ∧
    GW61.grp 0 = GW61.grp 3 ∧ (0 : Fin 4) ≠ 3 ∧
    GroupPrec GW61.G.toGraph GW61.grp 0 1 ∧ GroupPrec GW61.G.toGraph GW61.grp 1 2 ∧
    GroupPrec GW61.G.toGraph GW61.grp 2 0 ∧
    Relation.TransGen (GroupPrec GW61.G.toGraph GW61.grp) 0 0 := by
  have h01 : GroupPrec GW61.G.toGraph GW61.grp 0 1 :=
    ⟨by decide, 0, 1, rfl, rfl, by decide +kernel⟩
  have h12 : GroupPrec GW61.G.toGraph GW61.grp 1 2 :=
    ⟨by decide, 1, 2, rfl, rfl, by decide +kernel⟩
  have h20 : GroupPrec GW61.G.toGraph GW61.grp 2 0 :=
    ⟨by decide, 2, 3, rfl, rfl, by decide +kernel⟩
  exact ⟨by decide +kernel, finitePast_fin _, rfl, by decide, h01, h12, h20,
    .tail (.tail (.single h01) h12) h20⟩

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/GraphWitnessesSafe.lean`

```lean
import Ern.ControlFlow.GraphWitnesses

/-!
# Evaluation model: the execution with crossed writes as a safe concurrent trace

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4, with the
reference model of Spec 2 (C51, C52). The design text is not normative; the frozen
specifications prevail.

* `eNamed_zero`, `chain_lstep` (B1.1.8; C4): each step of a chain of the enriched instance is a
  labelled step of the reference between its named states.
* `witness_crossed_safe` (B1.4.1.4; C51 item 2, C52; C33): the execution of
  `witness_crossed_writes` is a `SafeConcurrentTrace`; Q1–Q4 and the condition on the controller
  leaves hold, and no pair of events of its graph is in a race.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
open Ern.ConcurrencyModel.Events

/-! ## The reference steps of a chain (B1.1.8; C4) -/

section Chain

variable {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV}

/-- The first named state of a chain is the inherited state it starts from (B1.1.8). -/
theorem eNamed_zero {st : EState} {xs : List (OpStep ks K)} (h : Chain L T D st xs) :
    eNamed st xs 0 = st.1 := by
  cases h with
  | nil => rfl
  | cons _ _ => rfl

/-- **B1.1.8; C4**: each step of a chain of the enriched instance is a labelled step of the
reference, on the projected label, between the named states. -/
theorem chain_lstep {st₀ : EState} {steps : List (OpStep ks K)} (h : Chain L T D st₀ steps) :
    ∀ i lbl, (steps.map fun x => eLabel x.req x.ctx x.obs)[i]? = some lbl →
      LStep ks L lbl (eNamed st₀ steps i) (eNamed st₀ steps (i + 1)) := by
  induction h with
  | nil => intro i lbl hl; cases hl
  | @cons x xs hs hr ih =>
    intro i lbl hl
    cases i with
    | zero =>
      have e : eNamed x.pre (x :: xs) 1 = eNamed x.post xs 0 := rfl
      cases hl
      rw [e, eNamed_zero hr]
      exact hs.2.1
    | succ j => exact ih j lbl hl

end Chain

/-! ## The execution with crossed writes (B1.4.1.4; C51, C52) -/

namespace GW7

/-- The projected labels of the trace (C4, C37, C40; Spec 1 §60). -/
def lbls : List Label :=
  [.kernel 0 (.derive 0 [1, 2] .observe), .kernel 0 (.derive 0 [1, 2] .observe),
   .spawn 0 [1] [], .spawn 0 [2] [],
   .writeShared 1 1 [1] (some .relaxed) .store, .writeShared 1 1 [2] (some .relaxed) .store,
   .terminate 1,
   .writeShared 2 2 [2] (some .relaxed) .store, .writeShared 2 2 [1] (some .relaxed) .store,
   .terminate 2, .join 0 1, .join 0 2, .kernel 0 (.read 0 [1]), .kernel 0 (.read 0 [2])]

set_option maxHeartbeats 4000000 in
/-- The projection of the trace is `lbls`. -/
theorem labels_eq : eprojLabels tr = lbls := by decide +kernel

/-- The three conditions of an encapsulated step, on a step that is not an `alloc` (C22). -/
macro "encap_step" : tactic => `(tactic| (
  refine ⟨by unfold RestrictedStep; decide +kernel, ?_, by decide +kernel⟩
  unfold ControllerRestriction
  rw [actualFootprint_of_not_alloc]
  · decide +kernel
  · intro _ _ _ _ h; cases h))

set_option maxHeartbeats 8000000 in
/-- The trace is an `EncapsulatedTrace` with named states (C51 item 1). -/
theorem encapRun {pm : ProviderMeta} : EncapRun pm kAtomic mutexLayout σ lbls := by
  have hok : gOk ty0 T D bV0 prog sched .localStop = true := by decide +kernel
  have hls : ∀ i lbl, (steps.map fun x => eLabel x.req x.ctx x.obs)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl (σ i) (σ (i + 1)) :=
    chain_lstep (opSteps_chain (gPreExec hok))
  have hmap : (steps.map fun x => eLabel x.req x.ctx x.obs) = lbls :=
    (opSteps_labels _ _).trans labels_eq
  rw [hmap] at hls
  refine encapRun_of_steps fun i hi lbl hlb => ⟨?_, hls i lbl hlb⟩
  match i, hi with
  | 0, _ => cases hlb; encap_step
  | 1, _ => cases hlb; encap_step
  | 2, _ => cases hlb; encap_step
  | 3, _ => cases hlb; encap_step
  | 4, _ => cases hlb; encap_step
  | 5, _ => cases hlb; encap_step
  | 6, _ => cases hlb; encap_step
  | 7, _ => cases hlb; encap_step
  | 8, _ => cases hlb; encap_step
  | 9, _ => cases hlb; encap_step
  | 10, _ => cases hlb; encap_step
  | 11, _ => cases hlb; encap_step
  | 12, _ => cases hlb; encap_step
  | 13, _ => cases hlb; encap_step

/-- The storage identity of an access event (C27, C29, C50): the place of the accessed leaf. -/
def sid (e : Fin 20) : Nat :=
  if e.val = 0 ∨ e.val = 8 ∨ e.val = 13 ∨ e.val = 18 then 1
  else if e.val = 1 ∨ e.val = 9 ∨ e.val = 12 ∨ e.val = 19 then 2 else 0

set_option maxHeartbeats 8000000 in
/-- The storage identities and the initial writes of the execution (C29, C31). -/
def dat : AccessData G.toGraph (eprojLabels tr) K :=
  ⟨sid, init, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := eprojLabels tr) (listK_none (by decide +kernel))
      (by decide +kernel)⟩

end GW7

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 16000000 in
/-- **Witness: the execution with crossed writes is a safe concurrent trace** (B1.4.1.4; C51
item 2, C52; C29–C31, C50; C33). The execution of `witness_crossed_writes` is a
`SafeConcurrentTrace`; Q1–Q4 and the condition on the controller leaves hold, and no pair of
events of its graph is in a race. By `no_total_order`, no total order of its four writes that is
compatible with `po` gives the values that its reads observe. -/
theorem witness_crossed_safe {pm : ProviderMeta} :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr)
      GW7.G.toGraph GW7.K GW7.dat ∧
    CorrQ1 GW7.G.toGraph (eprojLabels GW7.tr) GW7.K GW7.dat ∧
    CorrQ2 kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph GW7.K
      GW7.dat ∧
    CorrQ3 GW7.dat ∧
    CorrQ4 kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.K ∧
    CtlAtomic kAtomic mutexLayout GW7.σ (eprojLabels GW7.tr) ∧
    ∀ a b, ¬ GW7.G.toGraph.Race a b := by
  obtain ⟨hex, hso, hul, -⟩ := witness_crossed_writes
  have hS : SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr)
      GW7.G.toGraph GW7.K GW7.dat :=
    ⟨GW7.labels_eq ▸ GW7.encapRun, hex.consistent, finitePast_fin _, by decide +kernel,
      orderLegal_of_check (by decide +kernel), hso, hul,
      confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide +kernel, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hex.corresponds.lifecycle,
      lockEdge_none (by decide +kernel)⟩
  have hq1 : CorrQ1 GW7.G.toGraph (eprojLabels GW7.tr) GW7.K GW7.dat := by
    unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders GW7.σ (eprojLabels GW7.tr) GW7.G.toGraph
      GW7.K GW7.dat :=
    corrQ2_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hq3 : CorrQ3 GW7.dat := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout GW7.σ (eprojLabels GW7.tr) :=
    ctlAtomic_of_check (by decide +kernel)
  exact ⟨hS, hq1, hq2, hq3, corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl hex.corresponds hS hq1 hq2 hq3 h12⟩

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean`

```lean
import Ern.ControlFlow.GraphWitnessesSafe
import Ern.ControlFlow.GraphWitnessesOrder

/-!
# Evaluation model: the executions through the logical store as safe concurrent traces

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.7, with the reference model of Spec 2 (C51, C52). The design text is not normative; the
frozen specifications prevail.

* `witness_store_safe` (B1.4.7; C51 item 2, C52; C33): the execution of `witness_store_ordered`
  is a `SafeConcurrentTrace`, with Q1–Q4 and the condition on the controller leaves, and no pair
  of its events is in a race.
* `witness_cycle_safe` (B1.4.7, B1.1.9; C51 item 2, C52; C33): so is the execution of
  `witness_cycle_through_store`, in which a value that no initial write has circulates through a
  leaf of the logical store. The conditions of the reference order the two accesses of that
  leaf by `hb`; they do not relate this order to the order of the trace.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
open Ern.ConcurrencyModel.Events

namespace GW42

/-- The trace of the execution in which context 2 runs first. -/
abbrev trT := gTrace tyB Td D bV0 (prog tyB Td) (sched tyB Td false 0) .localStop
/-- Its named states. -/
abbrev σT := gNamed tyB Td D bV0 (prog tyB Td) (sched tyB Td false 0) .localStop

/-- Its projected labels (C4, C37, C40; Spec 1 §60, §66). -/
def lblsT : List Label :=
  [.kernel 0 (.derive 0 [1, 3] .observe), .kernel 0 (.derive 0 [1, 3] .observe),
   .spawn 0 [1] [], .spawn 0 [2] [], .kernel 2 (.read 2 [3]),
   .writeShared 2 2 [1] (some .release) .store, .readShared 1 1 1 .acquire 0,
   .writeShared 1 1 [3] none .store]

set_option maxHeartbeats 4000000 in
/-- The projection of the trace is `lblsT`. -/
theorem labelsT_eq : eprojLabels trT = lblsT := by decide +kernel

set_option maxHeartbeats 8000000 in
/-- The trace is an `EncapsulatedTrace` with named states (C51 item 1). -/
theorem encapRunT {pm : ProviderMeta} : EncapRun pm kAtomic mutexLayout σT lblsT := by
  have hok : gOk tyB Td D bV0 (prog tyB Td) (sched tyB Td false 0) .localStop = true := by
    decide +kernel
  have hls : ∀ i lbl, ((steps tyB Td false 0).map fun x => eLabel x.req x.ctx x.obs)[i]? =
      some lbl → LStep kAtomic mutexLayout lbl (σT i) (σT (i + 1)) :=
    chain_lstep (opSteps_chain (gPreExec hok))
  have hmap : ((steps tyB Td false 0).map fun x => eLabel x.req x.ctx x.obs) = lblsT :=
    (opSteps_labels _ _).trans labelsT_eq
  rw [hmap] at hls
  refine encapRun_of_steps fun i hi lbl hlb => ⟨?_, hls i lbl hlb⟩
  match i, hi with
  | 0, _ => cases hlb; encap_step
  | 1, _ => cases hlb; encap_step
  | 2, _ => cases hlb; encap_step
  | 3, _ => cases hlb; encap_step
  | 4, _ => cases hlb; encap_step
  | 5, _ => cases hlb; encap_step
  | 6, _ => cases hlb; encap_step
  | 7, _ => cases hlb; encap_step

/-- The storage identity of an access event (C27, C29, C50): the place of the accessed leaf. -/
def sidT (e : Fin 11) : Nat :=
  if e.val = 0 ∨ e.val = 8 ∨ e.val = 9 then 1 else if e.val = 7 ∨ e.val = 10 then 3 else 0

set_option maxHeartbeats 8000000 in
/-- The storage identities and the initial writes of the execution (C29, C31). -/
def datT : AccessData (G false 0).toGraph (eprojLabels trT) K :=
  ⟨sidT, init, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := eprojLabels trT) (listK_none (by decide +kernel))
      (by decide +kernel)⟩

/-- The trace of the execution in which context 1 runs first and observes 1. -/
abbrev trC := gTrace tyB Td D bV0 (prog tyB Td) (sched tyB Td true 1) .localStop
/-- Its named states. -/
abbrev σC := gNamed tyB Td D bV0 (prog tyB Td) (sched tyB Td true 1) .localStop

/-- Its projected labels (C4, C37, C40; Spec 1 §60, §66). -/
def lblsC : List Label :=
  [.kernel 0 (.derive 0 [1, 3] .observe), .kernel 0 (.derive 0 [1, 3] .observe),
   .spawn 0 [1] [], .spawn 0 [2] [], .readShared 1 1 1 .acquire 1,
   .writeShared 1 1 [3] none .store, .kernel 2 (.read 2 [3]),
   .writeShared 2 2 [1] (some .release) .store]

set_option maxHeartbeats 4000000 in
/-- The projection of the trace is `lblsC`. -/
theorem labelsC_eq : eprojLabels trC = lblsC := by decide +kernel

set_option maxHeartbeats 8000000 in
/-- The trace is an `EncapsulatedTrace` with named states (C51 item 1). -/
theorem encapRunC {pm : ProviderMeta} : EncapRun pm kAtomic mutexLayout σC lblsC := by
  have hok : gOk tyB Td D bV0 (prog tyB Td) (sched tyB Td true 1) .localStop = true := by
    decide +kernel
  have hls : ∀ i lbl, ((steps tyB Td true 1).map fun x => eLabel x.req x.ctx x.obs)[i]? =
      some lbl → LStep kAtomic mutexLayout lbl (σC i) (σC (i + 1)) :=
    chain_lstep (opSteps_chain (gPreExec hok))
  have hmap : ((steps tyB Td true 1).map fun x => eLabel x.req x.ctx x.obs) = lblsC :=
    (opSteps_labels _ _).trans labelsC_eq
  rw [hmap] at hls
  refine encapRun_of_steps fun i hi lbl hlb => ⟨?_, hls i lbl hlb⟩
  match i, hi with
  | 0, _ => cases hlb; encap_step
  | 1, _ => cases hlb; encap_step
  | 2, _ => cases hlb; encap_step
  | 3, _ => cases hlb; encap_step
  | 4, _ => cases hlb; encap_step
  | 5, _ => cases hlb; encap_step
  | 6, _ => cases hlb; encap_step
  | 7, _ => cases hlb; encap_step

/-- The storage identity of an access event (C27, C29, C50): the place of the accessed leaf. -/
def sidC (e : Fin 11) : Nat :=
  if e.val = 0 ∨ e.val = 7 ∨ e.val = 10 then 1 else if e.val = 8 ∨ e.val = 9 then 3 else 0

set_option maxHeartbeats 8000000 in
/-- The storage identities and the initial writes of the execution (C29, C31). -/
def datC : AccessData (G true 1).toGraph (eprojLabels trC) K :=
  ⟨sidC, init, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := eprojLabels trC) (listK_none (by decide +kernel))
      (by decide +kernel)⟩

end GW42

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 16000000 in
/-- **Witness: the ordered execution through the logical store is a safe concurrent trace**
(B1.4.7; C51 item 2, C52; C29–C31, C50; C33). The execution of `witness_store_ordered` is a
`SafeConcurrentTrace`; Q1–Q4 and the condition on the controller leaves hold, and no pair of
events of its graph is in a race. -/
theorem witness_store_safe {pm : ProviderMeta} :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT)
      (GW42.G false 0).toGraph GW42.K GW42.datT ∧
    CorrQ1 (GW42.G false 0).toGraph (eprojLabels GW42.trT) GW42.K GW42.datT ∧
    CorrQ2 kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT)
      (GW42.G false 0).toGraph GW42.K GW42.datT ∧
    CorrQ3 GW42.datT ∧
    CorrQ4 kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT) GW42.K ∧
    CtlAtomic kAtomic mutexLayout GW42.σT (eprojLabels GW42.trT) ∧
    ∀ a b, ¬ (GW42.G false 0).toGraph.Race a b := by
  obtain ⟨⟨hex, hso, hul, -⟩, -⟩ := witness_store_ordered
  have hS : SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW42.σT
      (eprojLabels GW42.trT) (GW42.G false 0).toGraph GW42.K GW42.datT :=
    ⟨GW42.labelsT_eq ▸ GW42.encapRunT, hex.consistent, finitePast_fin _, by decide +kernel,
      orderLegal_of_check (by decide +kernel), hso, hul,
      confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide +kernel, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hex.corresponds.lifecycle,
      lockEdge_none (by decide +kernel)⟩
  have hq1 : CorrQ1 (GW42.G false 0).toGraph (eprojLabels GW42.trT) GW42.K GW42.datT := by
    unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders GW42.σT (eprojLabels GW42.trT)
      (GW42.G false 0).toGraph GW42.K GW42.datT :=
    corrQ2_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hq3 : CorrQ3 GW42.datT := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout GW42.σT (eprojLabels GW42.trT) :=
    ctlAtomic_of_check (by decide +kernel)
  exact ⟨hS, hq1, hq2, hq3, corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl hex.corresponds hS hq1 hq2 hq3 h12⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 16000000 in
/-- **Witness: the execution with a value that circulates through the logical store is a safe
concurrent trace** (B1.4.7, B1.1.9; C51 item 2, C52; C29–C31, C50; C33). The execution of
`witness_cycle_through_store` is a `SafeConcurrentTrace`; Q1–Q4 and the condition on the
controller leaves hold, and no pair of events of its graph is in a race. The two accesses of the
leaf of the logical store are ordered by `hb`, the read before the write; the trace has the
write before the read, and the read returns the content written. -/
theorem witness_cycle_safe {pm : ProviderMeta} :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC)
      (GW42.G true 1).toGraph GW42.K GW42.datC ∧
    CorrQ1 (GW42.G true 1).toGraph (eprojLabels GW42.trC) GW42.K GW42.datC ∧
    CorrQ2 kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC)
      (GW42.G true 1).toGraph GW42.K GW42.datC ∧
    CorrQ3 GW42.datC ∧
    CorrQ4 kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC) GW42.K ∧
    CtlAtomic kAtomic mutexLayout GW42.σC (eprojLabels GW42.trC) ∧
    ∀ a b, ¬ (GW42.G true 1).toGraph.Race a b := by
  obtain ⟨⟨hex, hso, hul, -⟩, -⟩ := witness_cycle_through_store
  have hS : SafeConcurrentTrace pm kAtomic mutexLayout refOrders GW42.σC
      (eprojLabels GW42.trC) (GW42.G true 1).toGraph GW42.K GW42.datC :=
    ⟨GW42.labelsC_eq ▸ GW42.encapRunC, hex.consistent, finitePast_fin _, by decide +kernel,
      orderLegal_of_check (by decide +kernel), hso, hul,
      confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide +kernel, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, hex.corresponds.lifecycle,
      lockEdge_none (by decide +kernel)⟩
  have hq1 : CorrQ1 (GW42.G true 1).toGraph (eprojLabels GW42.trC) GW42.K GW42.datC := by
    unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC)
      (GW42.G true 1).toGraph GW42.K GW42.datC :=
    corrQ2_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hq3 : CorrQ3 GW42.datC := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout GW42.σC (eprojLabels GW42.trC) :=
    ctlAtomic_of_check (by decide +kernel)
  exact ⟨hS, hq1, hq2, hq3, corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl hex.corresponds hS hq1 hq2 hq3 h12⟩

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/OrderSafe.lean`

```lean
import Ern.ControlFlow.GraphWitnessesSafeStore

/-!
# Evaluation model: the order of steps under a safe concurrent trace

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4 and
B1.4.7, with the theorems of the reference model of Spec 2 on the pairs in conflict (C44–C46,
C51, C52). The design text is not normative; the frozen specifications prevail.

* `ordAt_of_safe` (B1.4.1.4; C44–C46, C51 items 2(c) and 2(f)): in a `SafeConcurrentTrace`, the
  step that fixes a content before a step that reads it precedes it in the order of steps, when
  the two steps are of one context, or form a pair in conflict on a `Confined` leaf, or an
  exclusive pair in conflict on a leaf that is not `Confined`.
* `witness_sync_unordered` (B1.4.1.4; C44, C51 item 2(d), C52): the same does not hold for a
  pair in conflict that is not exclusive, on a `Synchronized` leaf: the reference orders its
  events in one direction or the other.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
open Ern.ConcurrencyModel.Events

variable {ks : KShared} {L : MutexLayout} {K : TyContract}

/-- **The order of steps for one context, `Confined` leaves and exclusive pairs** (B1.4.1.4,
B1.4.7; C28, C43–C46, C51 items 2(c) and 2(f)). In a `SafeConcurrentTrace` from the initial state
of Spec 1 §47, let step `j` read a content of the logical store and step `k` be the last step
before `j` that fixes it, both with an event. If the two steps are of one context, or form a pair
in conflict on a `Confined` leaf, or an exclusive pair in conflict on a leaf that is not
`Confined`, then `hb` relates the event of `k` to that of `j`. The pair in conflict is the one of
the reference, on the classified accesses of the two steps; that a step which fixes or reads a
content has such an access is a premise here. -/
theorem ordAt_of_safe {E U V S : Type} {pm : ProviderMeta} {R₀ : CtlOrders} {statics : Statics}
    {σ : Nat → RefState} {steps : List (OpStep ks K)} {G : Events.Graph E Nat U V S}
    {ρ : StepEvents E} {dat : AccessData G (steps.map fun x => eLabel x.req x.ctx x.obs) ρ}
    (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (steps.map fun x => eLabel x.req x.ctx x.obs) ρ)
    (hS : SafeConcurrentTrace pm ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) G ρ dat)
    (hev : ∀ i x, steps[i]? = some x → ((∃ l, x.Fixes ks l) ∨ ∃ l, x.ReadsV ks l) →
      ∃ e, ρ.ev i = some e)
    {j : Nat}
    (hpair : ∀ x l k y, steps[j]? = some x → x.ReadsV ks l → LastFix ks steps l k j →
      steps[k]? = some y →
      y.ctx = x.ctx ∨
        ∃ ax ay, ConflictPair ks L R₀ σ (steps.map fun x => eLabel x.req x.ctx x.obs) k j ax ay ∧
          (ConfinedLeaf ks ax.leaf ∨
            (¬ ConfinedLeaf ks ax.leaf ∧
              ExclusivePair ks σ (steps.map fun x => eLabel x.req x.ctx x.obs) k j ax ay))) :
    OrdAt ks steps G ρ j := by
  intro x l k hx hr hl
  obtain ⟨hkj, ⟨y, hy, hf⟩, -⟩ := id hl
  obtain ⟨a, ha⟩ := hev k y hy (.inl ⟨l, hf⟩)
  obtain ⟨d, hd⟩ := hev j x hx (.inr ⟨l, hr⟩)
  refine ⟨a, d, ha, hd, ?_⟩
  rcases hpair x l k y hx hr hl hy with hc | ⟨ax, ay, hp, hcf | ⟨hnc, hex⟩⟩
  · exact hb_of_po (steps_po hcor hy hx hkj hc ha hd)
  · exact pair_confined hdd hst h0 hcor hS hp hcf ha hd
  · exact pair_exclusive hdd hst h0 hcor hS hp hex hnc ha hd

set_option maxHeartbeats 4000000 in
/-- **Witness: a pair that is not exclusive, on a `Synchronized` leaf** (B1.4.1.4, B1.4.7; C44,
C51 item 2(d), C52). In the execution of `witness_cycle_safe`, a `SafeConcurrentTrace`, steps 5
and 6 form a pair in conflict on leaf 3, of class `Synchronized`; the pair is not exclusive;
step 5 is the last step before step 6 that fixes the content of that leaf, and `hb` relates the
event of step 6 to that of step 5: `OrdAt` fails at step 6. -/
theorem witness_sync_unordered :
    ConflictPair kAtomic mutexLayout refOrders GW42.σC (eprojLabels GW42.trC) 5 6
      ⟨3, .write, none, .observe⟩ ⟨3, .read, none, .observe⟩ ∧
    SyncLeaf kAtomic 3 ∧
    ¬ ExclusivePair kAtomic GW42.σC (eprojLabels GW42.trC) 5 6
      ⟨3, .write, none, .observe⟩ ⟨3, .read, none, .observe⟩ ∧
    LastFix kAtomic (GW42.steps tyB GW42.Td true 1) 3 5 6 ∧
    StepPrec (GW42.G true 1).toGraph GW42.K 6 5 ∧
    ¬ OrdAt kAtomic (GW42.steps tyB GW42.Td true 1) (GW42.G true 1).toGraph GW42.K 6 := by
  obtain ⟨-, -, -, -, -, hl, hp, hn, -⟩ := witness_cycle_through_store
  rw [GW42.labelsC_eq]
  exact ⟨⟨by decide,
      ⟨by decide, [⟨3, .write, none, .observe⟩], by decide +kernel, by decide⟩,
      ⟨by decide, [⟨3, .read, none, .observe⟩], by decide +kernel, by decide⟩, rfl, by decide,
      .inl trivial, .inl rfl⟩,
    by decide +kernel, by decide +kernel, hl, hp, hn⟩

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/EvalControlWitnesses.lean`

```lean
import Ern.ControlFlow.GraphWitnesses

/-!
# Evaluation model: witnesses of the conditional choice and of a guarded partial operation

Concrete runs of the enriched instance (B1.4.6, B1.4.1.5). They are not general proofs: the
generic statements are `estep_ite` and `ependingReject_no_step`.

* `witness_unselected_reject` (B1.4.6, B1.4.1.5): a program whose branch that is not selected
  holds a request of class `reject` runs to its end; its twin, which selects that branch, reaches
  the request.
* `witness_guarded_access` (B1.4.6): an index is read, then an access is guarded by a local test:
  the run ends for each valid value of the index; without the guard, the access is of class
  `reject` for a valid value.
* `witness_join_kept` (B1.4.6, B1.4.7; C8): the `join` of an identity kept in the environment
  since its creation is taken in each complete interleaving.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-! ## A request of class `reject` in the branch that is not selected (B1.4.6, B1.4.1.5) -/

namespace W33

/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := storeD kAtomic fun _ _ => 0
/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)

/-- A choice between the read of leaf 5 and the read of a leaf that does not exist. -/
def prog (sel : Bool) : Prog (gI ty0 T D) :=
  .ite (fun _ => sel) (gop ty0 T D (.kernel (.read 0 [5]) ()))
    (gop ty0 T D (.kernel (.read 0 [9]) ()))

/-- The schedule: `n` moves of the only context. -/
def sched (n : Nat) : List (Move (gI ty0 T D)) := (List.replicate n 0).map fun c => gmv ty0 T D c

end W33

/-- **Witness: the branch that is not selected** (B1.4.6, B1.4.1.5). The program that selects
the read of leaf 5 runs to its end with that one operation step: the read of the leaf that does
not exist, of class `reject` (Spec 1 §66.1), is in the other branch and no step presents it. Twin:
the program that selects the other branch is in front of that read, of class `reject`. -/
theorem witness_unselected_reject :
    gOk ty0 W33.T W33.D bV0 (W33.prog true) (W33.sched 2) .localStop = true ∧
    (gFinal ty0 W33.T W33.D bV0 (W33.prog true) (W33.sched 2) .localStop).Finished 0 ∧
    eprojLabels (gTrace ty0 W33.T W33.D bV0 (W33.prog true) (W33.sched 2) .localStop) =
      [.kernel 0 (.read 0 [5])] ∧
    gOk ty0 W33.T W33.D bV0 (W33.prog false) (W33.sched 1) .localStop = true ∧
    (gFinal ty0 W33.T W33.D bV0 (W33.prog false) (W33.sched 1) .localStop).PendingReject 0 := by
  refine ⟨by decide +kernel, finished_of_status (by decide +kernel), by decide +kernel,
    by decide +kernel, ⟨.kernel (.read 0 [9]) (), fronts_of_front? (by rfl), fun _ => .inr ?_⟩⟩
  show opStepC kAtomic.toK (.read 0 [9]) 0
    (gFinal ty0 W33.T W33.D bV0 (W33.prog false) (W33.sched 1) .localStop).st.1.1 .reject
  exact ⟨.reject, .reject (by decide +kernel), rfl⟩

/-! ## A partial operation under a defined control (B1.4.6) -/

namespace W36

/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := storeD kAtomic fun _ _ => 0
/-- The type contracts of the fragment on the bounds `tyB`: the valid values of the unit of leaf
1 are 0 and 1. -/
abbrev T : TypeContracts := domContracts kAtomic (gK tyB)

/-- The context derives an authority on the leaves 1 and 3, reads an index `i` in the unit of
leaf 1, then reads the leaf `3 + i` through that authority, when `i = 0`. -/
def guarded : Prog (gI tyB T D) :=
  bseq [gop tyB T D (.kernel (.derive 0 [1, 3] .observe) ()),
    gop tyB T D (.readShared 1 1 .relaxed) (x := some 0),
    .ite (fun env => env 0 == 0)
      (.op (fun env => ⟨.kernel (.read 1 [3 + env 0]) (), rfl⟩) (fun _ => 0) none .trap) .skip]

/-- The same program without the test. -/
def unguarded : Prog (gI tyB T D) :=
  bseq [gop tyB T D (.kernel (.derive 0 [1, 3] .observe) ()),
    gop tyB T D (.readShared 1 1 .relaxed) (x := some 0),
    .op (fun env => ⟨.kernel (.read 1 [3 + env 0]) (), rfl⟩) (fun _ => 0) none .trap]

/-- The schedule: `n` moves of the only context; the read of the index observes `v`. -/
def sched (n v : Nat) : List (Move (gI tyB T D)) :=
  (List.replicate n 0).map fun c => gmv tyB T D c fun _ => v

end W36

/-- **Witness: an access guarded by a local test** (B1.4.6). The valid values of the index are 0
and 1. With the guard, the run ends for each of them: with three operation steps for 0, the last
being the access, with two for 1. Without the guard, the run ends for 0; for 1 the context is in
front of the read of leaf 4 through an authority that does not hold it, of class `reject`
(Spec 1 §66.1). -/
theorem witness_guarded_access :
    (∀ v, (gK tyB).Valid ((gK tyB).tyOf 1) v ↔ v = 0 ∨ v = 1) ∧
    (∀ b : Bool,
      gOk tyB W36.T W36.D bV0 W36.guarded (W36.sched 8 (if b then 1 else 0)) .localStop = true ∧
      (gFinal tyB W36.T W36.D bV0 W36.guarded (W36.sched 8 (if b then 1 else 0))
        .localStop).Finished 0 ∧
      (eprojLabels (gTrace tyB W36.T W36.D bV0 W36.guarded (W36.sched 8 (if b then 1 else 0))
        .localStop)).length = if b then 2 else 3) ∧
    gOk tyB W36.T W36.D bV0 W36.unguarded (W36.sched 7 0) .localStop = true ∧
    (gFinal tyB W36.T W36.D bV0 W36.unguarded (W36.sched 7 0) .localStop).Finished 0 ∧
    gOk tyB W36.T W36.D bV0 W36.unguarded (W36.sched 6 1) .localStop = true ∧
    (gFinal tyB W36.T W36.D bV0 W36.unguarded (W36.sched 6 1) .localStop).PendingReject 0 := by
  refine ⟨fun v => ?_, fun b => ?_, by decide +kernel, finished_of_status (by decide +kernel),
    by decide +kernel, ⟨.kernel (.read 1 [4]) (), fronts_of_front? (by rfl), fun _ => .inr ?_⟩⟩
  · show ((2 : Nat) = 0 ∨ v < 2) ↔ v = 0 ∨ v = 1
    constructor
    · rintro (h | h)
      · exact absurd h (by decide)
      · match v, h with
        | 0, _ => exact .inl rfl
        | 1, _ => exact .inr rfl
        | n + 2, h => exact absurd h (Nat.not_lt.2 (Nat.le_add_left 2 n))
    · rintro (rfl | rfl) <;> exact .inr (by decide)
  · cases b <;>
      exact ⟨by decide +kernel, finished_of_status (by decide +kernel), by decide +kernel⟩
  · show opStepC kAtomic.toK (.read 1 [4]) 0
      (gFinal tyB W36.T W36.D bV0 W36.unguarded (W36.sched 6 1) .localStop).st.1.1 .reject
    exact ⟨.reject, .reject (by decide +kernel), rfl⟩

/-! ## An identity kept in the control state since its creation (B1.4.6; C8) -/

namespace WKept

/-- The deferred effect of the fragment on the contract of the local soundness witnesses. -/
abbrev D : DeferredV := storeD W10.kA fun _ _ => 0

/-- `d := spawn(skip); join(d)`: the identity that `join` names is the result of the `spawn`,
kept in the environment; no value is loaded from a unit. -/
def prog : Prog (WLocal.lI 0 D) :=
  .seq (.spawn (fun _ => ⟨.spawn [] [], rfl⟩) .trap .skip (some 0))
    (.op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap)

/-- A move of context `c`. -/
def mv (c : Nat) : Move (WLocal.lI 0 D) := ⟨c, natPick W10.kA (fun _ => 0) true (fun _ => 0) false⟩

/-- The complete interleavings: the two moves of the created context come after the `spawn`
(the second move of the creator) and before the `join` (its fourth move). -/
def interleavings : List (List (Move (WLocal.lI 0 D))) :=
  [[0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 1, 0]].map fun cs => cs.map mv

/-- The executor follows the schedule and both contexts finish. -/
def complete (pol : TrapPolicy) (ms : List (Move (WLocal.lI 0 D))) : Bool :=
  WLocal.ok 0 D prog ms pol &&
    decide ((WLocal.final 0 D prog ms pol).status? 0 = some .finished) &&
    decide ((WLocal.final 0 D prog ms pol).status? 1 = some .finished)

end WKept

/-- **Witness: `join` of an identity kept since its creation** (B1.4.6, B1.4.7; C7, C8). Twin of
program (c) of `witness_local_typed`, which loads the identity from a unit and reaches a `join`
of class `reject`. Here the identity is the result of the `spawn`. In each of the three complete
interleavings the executor follows the schedule, the `join` is taken and both contexts finish.
When the creator reaches its `join` before the created context has finished, after its third
move alone or after one move of the created context, it is in front of `join(1)`, which is legal
and not enabled: the creator waits (`LegalWait`), no request of class `reject` is pending, and
the executor does not follow a further move of the creator. These are concrete executions, not a
statement on every pre-execution of the program. Fragment: both readings of the scope of a
trap. -/
theorem witness_join_kept (pol : TrapPolicy) :
    WKept.interleavings.all (WKept.complete pol) = true ∧
    (∀ cs ∈ [[0, 0, 0], [0, 0, 1, 0]],
      WLocal.ok 0 WKept.D WKept.prog (cs.map WKept.mv) pol = true ∧
      (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).Fronts 0 (.join 1) ∧
      (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).LegalWait 0 ∧
      ¬ (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).PendingReject 0 ∧
      WLocal.ok 0 WKept.D WKept.prog ((cs ++ [0]).map WKept.mv) pol = false) := by
  refine ⟨by cases pol <;> decide +kernel, fun cs hcs => ?_⟩
  have hw : ∀ cs : List Nat,
      (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).front? 0 = some (.join 1) →
      JoinNotEnabled (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).st.1.1 0 1 →
      (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).Fronts 0 (.join 1) ∧
      (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).LegalWait 0 ∧
      ¬ (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).PendingReject 0 := by
    intro cs hf hn
    have hl : (WLocal.final 0 WKept.D WKept.prog (cs.map WKept.mv) pol).LegalWait 0 :=
      ⟨.join 1, fronts_of_front? hf, fun _ => ⟨trivial, hn⟩⟩
    exact ⟨fronts_of_front? hf, hl, legalWait_not_pendingReject
      (evalInterface_regular _ _ (natContract_inhabited _ _) _ _) hl⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcs
  rcases hcs with rfl | rfl
  · obtain ⟨h₁, h₂, h₃⟩ := hw [0, 0, 0] (by cases pol <;> rfl)
      (by unfold JoinNotEnabled; exact of_decide_eq_true (by cases pol <;> rfl))
    exact ⟨by cases pol <;> decide +kernel, h₁, h₂, h₃, by cases pol <;> decide +kernel⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hw [0, 0, 1, 0] (by cases pol <;> rfl)
      (by unfold JoinNotEnabled; exact of_decide_eq_true (by cases pol <;> rfl))
    exact ⟨by cases pol <;> decide +kernel, h₁, h₂, h₃, by cases pol <;> decide +kernel⟩

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/PremiseWitnesses.lean`

```lean
import Ern.ControlFlow.GraphWitnessesPrior

/-!
# Evaluation model: executions that satisfy the named premises

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4, B1.4.3,
B1.4.5 and B1.4.7. The design text is not normative; the frozen specifications prevail.

* `sharedWriteFree_iff`, the decidability of `DomStep` and of `StepsAll`; `xferTyped_of_check`;
  `validWrites_of_writesOK`, `not_validWrites_of_store`: the premises `SharedWriteFree`,
  `XferTyped` and `EReq.ValidWrites` on a concrete step.
* `opSteps_end`, `chain_vvalid` (Spec 1 §16.4; B1.4.3, B1.4.5): the validity of the contents of
  the logical store along a chain of steps.
* `witness_valid_writes`: an execution whose requests satisfy `EReq.ValidWrites`, and one with a
  request that does not; an RMW whose function keeps validity, and one whose function does not.
* `witness_domain_run` (B1.4.1.4): a run whose steps satisfy `DomStep`, with a shared write of a
  leaf that is not `Atomic`; the premises and the conclusion of `erun_vinv`.
* `witness_transfer_typed` (Spec 1 §63; B1.4.5): a `transfer` between two leaves of the same
  class and of the same declared type; the content moves and stays valid.
* `singleOp_fronts`, `witness_locally_wf` (B1.4.7; B1.1.9): a program that satisfies `LocallyWF`
  over all its pre-executions, and one that does not.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The premises on a concrete step -/

section Checks

variable {ks : KShared} {K : TyContract}

/-- The check of `SharedWriteFree` on the leaves that the request can write. -/
def sharedWriteFreeB (ks : KShared) (r : EReq) (o : EObs ks K r) (s : SC) : Bool :=
  r.wrLeaves.all fun l =>
    (r.written o l).isNone || decide (AtomicLeaf ks l) || !decide (StoredAccess s l)

/-- `SharedWriteFree` is its check (Spec 1 §68.3; B1.4.3). -/
theorem sharedWriteFree_iff {r : EReq} {o : EObs ks K r} {s : SC} :
    SharedWriteFree ks r o s ↔ sharedWriteFreeB ks r o s = true := by
  unfold SharedWriteFree sharedWriteFreeB
  rw [List.all_eq_true]
  constructor
  · intro h l _
    cases hw : r.written o l with
    | none => rfl
    | some v =>
      by_cases ha : AtomicLeaf ks l
      · simp [ha]
      · have := h l (by rw [hw]; exact Option.some_ne_none v) ha
        simp [ha, this]
  · intro h l hw ha hs
    cases hv : r.written o l with
    | none => exact hw hv
    | some v =>
      have := h l (written_mem hv)
      simp [hv, ha, hs] at this

instance (r : EReq) (o : EObs ks K r) (s : SC) : Decidable (SharedWriteFree ks r o s) :=
  decidable_of_iff _ sharedWriteFree_iff.symm

instance {L : MutexLayout} {T : TypeContracts} {D : DeferredV}
    (cfg : Config (evalInterface ks L K T D)) (l : StepLabel (evalInterface ks L K T D)) :
    Decidable (DomStep ks L K T D cfg l) :=
  match l with
  | .op c r o _ =>
    inferInstanceAs
      (Decidable (domFam (eLabel r c o) ≠ .other ∧ SharedWriteFree ks r o cfg.st.1.1))
  | .ctl _ => isTrue trivial
  | .fail _ _ _ => isTrue trivial

/-- `StepsAll` is decidable on a list when its condition is. -/
def stepsAllDec {I : OpInterface} (G : Config I → StepLabel I → Prop)
    [∀ cfg l, Decidable (G cfg l)] :
    ∀ (cfg : Config I) (tr : List (StepLabel I × Config I)), Decidable (StepsAll G cfg tr)
  | _, [] => isTrue trivial
  | cfg, (l, cfg₁) :: tr =>
    @instDecidableAnd _ _ (inferInstanceAs (Decidable (G cfg l))) (stepsAllDec G cfg₁ tr)

instance {I : OpInterface} (G : Config I → StepLabel I → Prop) [∀ cfg l, Decidable (G cfg l)]
    (cfg : Config I) (tr : List (StepLabel I × Config I)) : Decidable (StepsAll G cfg tr) :=
  stepsAllDec G cfg tr

/-- `EReq.ValidWrites` follows from `EReq.WritesOK` for the validity of a contract (Spec 1
§16.4; B1.4.3). -/
theorem validWrites_of_writesOK {K' : TyContract} {r : EReq}
    (h : r.WritesOK fun l v => K'.Valid (K'.tyOf l) v) : r.ValidWrites K' := by
  cases r with
  | kernel op w => cases op <;> first | exact h | trivial
  | _ => first | exact h | trivial

/-- The request is a `writeShared` of kind `store` or annotated (C37, C40). -/
def EReq.isStore : EReq → Bool
  | .store .. => true
  | _ => false

/-- A `store` request that writes a content that is not valid does not satisfy
`EReq.ValidWrites` (Spec 1 §16.4; B1.4.3). -/
theorem not_validWrites_of_store {K' : TyContract} {r : EReq} {o : EObs ks K r} {l v : Nat}
    (hs : r.isStore = true) (hw : r.written o l = some v) (hv : ¬ K'.Valid (K'.tyOf l) v) :
    ¬ r.ValidWrites K' := by
  cases r with
  | store a region ord w =>
    intro h
    have hw' : (if l ∈ region then some (w l) else none) = some v := hw
    split at hw'
    · rename_i hl
      cases hw'
      exact hv (h l hl)
    · cases hw'
  | _ => cases hs

/-- The check of `XferTyped` on a `transfer`; a by-value `spawn` does not pass it. -/
def xferTypedB (ks : KShared) (K' : TyContract) [DecidableEq K'.Ty] : EReq → RefState → Bool
  | .kernel (.transfer src dst) _, s =>
    (footprint s.1.P src).all fun l' => (corr s.1.P src dst l').all fun l =>
      decide (AtomicLeaf ks l' ↔ AtomicLeaf ks l) && decide (K'.tyOf l' = K'.tyOf l)
  | .spawnVal .., _ => false
  | _, _ => true

/-- `XferTyped` from its check (Spec 1 §63; B1.4.5). -/
theorem xferTyped_of_check {K' : TyContract} [DecidableEq K'.Ty] {r : EReq} {s s' : RefState}
    (h : xferTypedB ks K' r s = true) : XferTyped ks K' r s s' := by
  cases r with
  | kernel op w =>
    cases op with
    | transfer src dst =>
      intro l' hl' l hc
      have h1 := List.all_eq_true.1 h l' hl'
      rw [hc] at h1
      have h2 : (decide (AtomicLeaf ks l' ↔ AtomicLeaf ks l) &&
          decide (K'.tyOf l' = K'.tyOf l)) = true := h1
      rw [Bool.and_eq_true] at h2
      exact ⟨of_decide_eq_true h2.1, of_decide_eq_true h2.2⟩
    | _ => trivial
  | spawnVal _ _ _ => cases h
  | _ => trivial

end Checks

/-! ## Validity of the contents along a chain (Spec 1 §16.4; B1.4.3, B1.4.5) -/

section ChainValid

variable {ks : KShared} {K : TyContract} {L : MutexLayout}

/-- The operation steps of a run reach the state of its last configuration (B1.4.1.3). -/
theorem opSteps_end {T : TypeContracts} {D : DeferredV}
    {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)}
    {pol : TrapPolicy} {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') : chainEnd cfg.st (opSteps cfg.st tr) = cfg'.st := by
  induction h with
  | nil => rfl
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    cases l with
    | op c r o w => exact ih
    | ctl c =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      show chainEnd cfg.st (opSteps cfg₁.st tr) = cfg₂.st
      rw [← e]; exact ih
    | fail c r o =>
      have e : cfg₁.st = cfg.st := estep_ctl_state hs.2 id
      show chainEnd cfg.st (opSteps cfg₁.st tr) = cfg₂.st
      rw [← e]; exact ih

/-- **Spec 1 §16.4; B1.4.3, B1.4.5**: along a chain of steps of the enriched instance, with the
deferred effect and the type contracts of the fragment, the contents of the logical store stay
valid, under the premises `EReq.ValidWrites` and `XferTyped` on each step, when every residual
content is valid. Fragment: every request. -/
theorem chain_vvalid {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)}
    (hch : Chain L (domContracts ks K) (storeD ks resid) st₀ steps)
    (hw : ∀ x ∈ steps, x.req.ValidWrites K)
    (hx : ∀ x ∈ steps, XferTyped ks K x.req x.pre.1 x.post.1)
    (hres : ∀ l a, K.Valid (K.tyOf l) (resid a l)) (hv : VValid K st₀.2) :
    VValid K (chainEnd st₀ steps).2 := by
  induction hch with
  | nil => exact hv
  | @cons x xs hs _ ih =>
    exact ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (step_vvalid hs (hw x List.mem_cons_self) (hx x List.mem_cons_self)
        (fun l a _ _ _ => hres l a) hv)

end ChainValid

/-! ## Requests that satisfy `EReq.ValidWrites` (Spec 1 §16.4; B1.4.3) -/

set_option maxHeartbeats 4000000 in
/-- **Witness: `EReq.ValidWrites` holds, and fails** (Spec 1 §16.4; B1.4.3). Every request of
the trace of `witness_store_ordered` satisfies `EReq.ValidWrites` for the bounds `tyB`. The
trace of `witness_invalid_through_store` has a `store` of the content 2 in a leaf whose valid
values are 0 and 1: its request does not satisfy it. On the leaf 1, the function `v ↦ 1 - v` of
an RMW keeps validity; the function `v ↦ v + 1` does not. -/
theorem witness_valid_writes :
    (∀ x ∈ GW42.steps tyB GW42.Td false 0, x.req.ValidWrites (gK tyB)) ∧
    (∃ x ∈ GW42.steps ty0 GW42.Tf true 2, ¬ x.req.ValidWrites (gK tyB)) ∧
    (EReq.rmw 1 1 .relaxed fun v => 1 - v).ValidWrites (gK tyB) ∧
    ¬ (EReq.rmw 1 1 .relaxed fun v => v + 1).ValidWrites (gK tyB) := by
  have h1 : ∀ x ∈ GW42.steps tyB GW42.Td false 0, x.req.writesOKB validB = true := by
    decide +kernel
  refine ⟨fun x hx => validWrites_of_writesOK (writesOK_of_check (h1 x hx)), ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hp⟩ := getElem?_pred (l := GW42.steps ty0 GW42.Tf true 2) (i := 5)
      (p := fun y => decide (y.req.isStore = true ∧ y.req.written y.obs 3 = some 2))
      (by decide +kernel)
    obtain ⟨hs, hw⟩ : x.req.isStore = true ∧ x.req.written x.obs 3 = some 2 :=
      of_decide_eq_true hp
    exact ⟨x, List.mem_of_getElem? hx,
      not_validWrites_of_store hs hw (by decide : ¬ validB 3 2)⟩
  · intro v _
    exact .inr (show 1 - v < 2 by omega)
  · intro h
    have h2 : validB 1 2 := h 1 (.inr (show (1 : Nat) < 2 by decide))
    exact absurd h2 (by decide)

/-! ## A run whose steps keep the domain invariant (B1.4.1.4) -/

namespace WDomRun

/-- The type contracts of the fragment on the bounds `tyB`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK tyB)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- One context derives an authority over the leaf 3, which is `Synchronized`, writes 1 in it by
a `writeShared` of kind `store`, and reads it. -/
def prog : Prog (gI tyB T D) :=
  bseq [gop tyB T D (.kernel (.derive 0 [3] .observe) ()),
    gop tyB T D (.store 1 [3] none (fun _ => 1)),
    gop tyB T D (.kernel (.read 0 [3]) ()) (x := some 0)]

/-- The schedule. -/
def sched : List (Move (gI tyB T D)) := (List.replicate 7 0).map fun c => gmv tyB T D c

/-- The first configuration. -/
abbrev ini := gInit tyB T D bV0 prog
/-- The last configuration. -/
abbrev fin := gFinal tyB T D bV0 prog sched .localStop

end WDomRun

set_option maxHeartbeats 4000000 in
/-- **Witness: a run whose steps satisfy `DomStep`** (B1.4.1.4, B1.4.3; Spec 1 §68.3). The run
has a shared write of the leaf 3, which is not `Atomic` and holds no stored authority. Its steps
satisfy `DomStep`; the first state satisfies the kernel invariant of the reference (C20), the
domain invariant and the uniqueness; by `erun_vinv` the last state satisfies them. The read
returns the content written. -/
theorem witness_domain_run :
    gOk tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched .localStop = true ∧
    StepsAll (DomStep kAtomic mutexLayout (gK tyB) WDomRun.T WDomRun.D) WDomRun.ini
      (gTrace tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched .localStop) ∧
    ¬ AtomicLeaf kAtomic 3 ∧
    ((gSteps tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched .localStop)[1]?.bind
      fun x => x.req.written x.obs 3) = some 1 ∧
    KInvCA WDomRun.ini.st.1.1 ∧ VInv kAtomic WDomRun.ini.st.1.1 WDomRun.ini.st.2 ∧
    StoredUnique WDomRun.ini.st.1.1 ∧
    KInvCA WDomRun.fin.st.1.1 ∧ VInv kAtomic WDomRun.fin.st.1.1 WDomRun.fin.st.2 ∧
    StoredUnique WDomRun.fin.st.1.1 ∧
    WDomRun.fin.st.2 3 = some 1 ∧ WDomRun.fin.envAt 0 0 = some 1 := by
  have hok : gOk tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched .localStop = true := by
    decide +kernel
  have hall : StepsAll (DomStep kAtomic mutexLayout (gK tyB) WDomRun.T WDomRun.D) WDomRun.ini
      (gTrace tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched .localStop) := by
    decide +kernel
  have hk : KInvCA WDomRun.ini.st.1.1 :=
    (init_inv (k := kAtomic.toK) (testKS_dd _ _ _) atomicStatics_ok mutexLayout).1
  have hv : VInv kAtomic WDomRun.ini.st.1.1 WDomRun.ini.st.2 :=
    vinv_of_seven rfl (by decide +kernel) fun _ h => bV0_none h
  have hu : StoredUnique WDomRun.ini.st.1.1 := storedUnique_of_roots (by decide +kernel)
  obtain ⟨hk', hv', hu'⟩ := erun_vinv (testKS_dd _ _ _) (gPreExec hok) hall hk hv hu
  exact ⟨hok, hall, by decide +kernel, by decide +kernel, hk, hv, hu, hk', hv', hu',
    by decide +kernel, by decide +kernel⟩

/-! ## A typed transfer (Spec 1 §63; B1.4.5) -/

/-- The bounds of a contract in which the leaves 5 and 7 have the valid values 0 and 1. -/
def tyX : Nat → Nat := fun l => if l = 5 ∨ l = 7 then 2 else 0

instance (ty : Nat → Nat) : DecidableEq (gK ty).Ty := inferInstanceAs (DecidableEq Nat)

namespace WXfer

/-- The type contracts of the fragment on the bounds `tyX`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK tyX)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- One context derives an authority over the leaf 5, which has no discipline, enters a frame
with one local leaf of identity 7, and transfers the leaf 5 into the local. -/
def prog : Prog (gI tyX T D) :=
  bseq [gop tyX T D (.kernel (.derive 0 [5] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [1] [(none, 0)]) (), rfl⟩) .trap
      (gop tyX T D (.kernel (.transfer 5 7) ()))]

/-- The schedule, which stops after the transfer, before the frame exit. -/
def sched : List (Move (gI tyX T D)) := (List.replicate 5 0).map fun c => gmv tyX T D c

/-- The operation steps. -/
abbrev steps := gSteps tyX T D bV1 prog sched .localStop
/-- The last configuration. -/
abbrev fin := gFinal tyX T D bV1 prog sched .localStop

end WXfer

set_option maxHeartbeats 4000000 in
/-- **Witness: a `transfer` between two leaves of the same class and of the same type** (Spec 1
§63; B1.4.5). The leaves 5 and 7 are not `Atomic` and have the same declared type. Every step of
the run satisfies `XferTyped` and `EReq.ValidWrites`; the leaf 7 receives its content from the
leaf 5. The first store has valid contents; by `chain_vvalid` the last one has; the content 1 of
the leaf 5 is the content of the leaf 7 after the transfer, and the leaf 5 has none. -/
theorem witness_transfer_typed :
    gOk tyX WXfer.T WXfer.D bV1 WXfer.prog WXfer.sched .localStop = true ∧
    (∀ x ∈ WXfer.steps, XferTyped kAtomic (gK tyX) x.req x.pre.1 x.post.1 ∧
      x.req.ValidWrites (gK tyX)) ∧
    (WXfer.steps[2]?.bind fun x => xferSource x.req x.pre.1 x.post.1 7) = some 5 ∧
    ¬ AtomicLeaf kAtomic 5 ∧ ¬ AtomicLeaf kAtomic 7 ∧ tyX 5 = tyX 7 ∧
    VValid (gK tyX) bV1 ∧ VValid (gK tyX) WXfer.fin.st.2 ∧
    WXfer.fin.st.2 7 = some 1 ∧ WXfer.fin.st.2 5 = none := by
  have hok : gOk tyX WXfer.T WXfer.D bV1 WXfer.prog WXfer.sched .localStop = true := by
    decide +kernel
  have hb : ∀ x ∈ WXfer.steps, xferTypedB kAtomic (gK tyX) x.req x.pre.1 = true ∧
      x.req.writesOKB (fun l v => (gK tyX).Valid ((gK tyX).tyOf l) v) = true := by
    decide +kernel
  have hall : ∀ x ∈ WXfer.steps, XferTyped kAtomic (gK tyX) x.req x.pre.1 x.post.1 ∧
      x.req.ValidWrites (gK tyX) := fun x hx =>
    ⟨xferTyped_of_check (hb x hx).1, validWrites_of_writesOK (writesOK_of_check (hb x hx).2)⟩
  have hv0 : VValid (gK tyX) bV1 := by
    intro l v h
    unfold bV1 at h
    split at h
    · rename_i hl
      cases h
      rcases hl with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inl rfl
      · exact .inr (by decide : (1 : Nat) < 2)
    · cases h
  have hch := opSteps_chain (gPreExec hok)
  have hv1 := chain_vvalid hch (fun x hx => (hall x hx).2) (fun x hx => (hall x hx).1)
    (fun l _ => Nat.eq_zero_or_pos _) hv0
  rw [opSteps_end (gPreExec hok)] at hv1
  exact ⟨hok, hall, by decide +kernel, by decide +kernel, by decide +kernel, rfl, hv0, hv1,
    by decide +kernel, by decide +kernel⟩

/-! ## A program that is locally well-formed (B1.4.7; B1.1.9) -/

/-- The control states of a context that runs a program made of one operation, with no
continuation of failure (B1.2.5): before the operation, in the empty environment; after it;
trapped. -/
def SingleOp {I : OpInterface} (p : Prog I) (th : Thread I) : Prop :=
  th = ⟨.run p, [], Env.empty, false⟩ ∨ (th.focus = .ret ∧ th.kont = [] ∧ th.trapped = false) ∨
    th.trapped = true

/-- A step with results from a configuration whose only context runs a program made of one
operation leads to such a configuration (B1.3.8). Fragment: every interface, every realization
parameters, every result function. -/
theorem singleOp_step {I : OpInterface} {P : RealParams I} {R : ResultFn I}
    {f : Env → { r : I.Req // I.kind r = .plain }} {w : Env → Nat} {x : Option Nat} {c₀ : Nat}
    {cfg cfg' : Config I} {l : StepLabel I} {th : Thread I}
    (hk : cfg.threads = [(c₀, th)]) (hs : SingleOp (.op f w x .trap) th)
    (h : EStep P R cfg l cfg') :
    ∃ th', cfg'.threads = [(c₀, th')] ∧ SingleOp (.op f w x .trap) th' := by
  have hget : ∀ {c : Nat} {th' : Thread I}, cfg.thr c = some th' → c = c₀ ∧ th' = th := by
    intro c th' h
    unfold Config.thr at h
    rw [hk] at h
    by_cases hc : c₀ = c
    · simp only [getT, hc, ↓reduceIte, Option.some.injEq] at h
      exact ⟨hc.symm, h.symm⟩
    · simp [getT, hc] at h
  have hset : ∀ t : Thread I, setT c₀ t cfg.threads = [(c₀, t)] := by
    intro t; rw [hk]; simp [setT]
  have hno : ∀ {hd : Head I}, th.head = hd →
      ((th.focus = .ret ∧ th.kont = [] ∧ th.trapped = false) ∨ th.trapped = true) →
      hd = .finished ∨ hd = .trapped := by
    rintro hd rfl (⟨h₁, h₂, h₃⟩ | h₃)
    · exact .inl (by simp [Thread.head, h₁, h₂, h₃])
    · exact .inr (by simp [Thread.head, h₃])
  cases h with
  | ctl hth hh e =>
    obtain ⟨rfl, rfl⟩ := hget hth
    rcases hs with rfl | hs
    · cases hh
    · rcases hno hh hs with h | h <;> cases h
  | op hth hh hstep _ _ e =>
    obtain ⟨rfl, rfl⟩ := hget hth
    rcases hs with rfl | hs
    · refine ⟨_, by rw [e]; unfold Config.afterRes; rw [hset]; rfl, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
    · rcases hno hh hs with h | h <;> cases h
  | fail hth hh hf e =>
    obtain ⟨rfl, rfl⟩ := hget hth
    rcases hs with rfl | hs
    · cases hh
      exact ⟨_, by rw [e]; unfold Config.setThr; rw [hset], .inr (.inr rfl)⟩
    · rcases hno hh hs with h | h <;> cases h

/-- In every run with results of a program made of one operation, the only request a context
presents is the request of the operation in the empty environment (B1.2.5, B1.3.8). Fragment:
every interface, every realization parameters, every result function, both readings of the scope
of a trap. -/
theorem singleOp_fronts {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy}
    {f : Env → { r : I.Req // I.kind r = .plain }} {w : Env → Nat} {x : Option Nat} {c₀ : Nat}
    {st : I.State} {cfg : Config I} {tr : List (StepLabel I × Config I)}
    (h : ERun P R pol (Config.init st c₀ (.op f w x .trap)) tr cfg) {c : Nat} {r : I.Req}
    (hf : cfg.Fronts c r) : r = (f Env.empty).1 := by
  have key : ∀ {cfg₀ cfg : Config I} {tr : List (StepLabel I × Config I)},
      ERun P R pol cfg₀ tr cfg → ∀ th, cfg₀.threads = [(c₀, th)] →
        SingleOp (.op f w x .trap) th →
        ∃ th', cfg.threads = [(c₀, th')] ∧ SingleOp (.op f w x .trap) th' := by
    intro cfg₀ cfg tr h
    induction h with
    | nil => exact fun th e hs => ⟨th, e, hs⟩
    | cons hstep _ ih =>
      intro th e hs
      obtain ⟨th', e', hs'⟩ := singleOp_step e hs hstep.2
      exact ih th' e' hs'
  obtain ⟨th, hk, hs⟩ := key h _ rfl (.inl rfl)
  obtain ⟨th', hd, hth, hh⟩ := hf
  unfold Config.thr at hth
  rw [hk] at hth
  have hc : th' = th := by
    by_cases hc : c₀ = c
    · simp only [getT, hc, ↓reduceIte, Option.some.injEq] at hth
      exact hth.symm
    · simp [getT, hc] at hth
  subst hc
  rcases hs with rfl | ⟨h₁, h₂, h₃⟩ | h₃
  · cases hh; rfl
  · simp [Thread.head, h₁, h₂, h₃] at hh
  · simp [Thread.head, h₃] at hh

/-- The program made of one concurrent `store` of the content `v` on leaf 1 (C39). -/
def storeProg (ks : KShared) (L : MutexLayout) (K : TyContract) (T : TypeContracts)
    (D : DeferredV) (v : Nat) : Prog (evalInterface ks L K T D) :=
  .op (fun _ => ⟨.store 0 [1] (some .relaxed) fun _ => v, rfl⟩) (fun _ => 0) none .trap

/-- **Witness: a program that is locally well-formed, and one that is not** (B1.4.7; B1.1.9).
For the predicate "the content is 0", the program made of one `store` of the content 0 satisfies
`LocallyWF`, on every instance, for every realization parameters, result function and initial
store, over all its pre-executions; its initial configuration presents the request. The program
made of one `store` of the content 2 does not satisfy it. The contents these programs write do
not depend on a result: the premise is not established here for a program that writes what it
read. Fragment: both readings of the scope of a trap. -/
theorem witness_locally_wf {ks : KShared} {L : MutexLayout} {K : TyContract}
    {T : TypeContracts} {D : DeferredV} (P : RealParams (evalInterface ks L K T D))
    (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy) (statics : Statics)
    (V₀ : VStore) :
    LocallyWF isZero P R pol statics V₀ (storeProg ks L K T D 0) ∧
    (evalInit ks L K T D statics V₀ (storeProg ks L K T D 0)).Fronts 0
      (.store 0 [1] (some .relaxed) fun _ => 0) ∧
    ¬ LocallyWF isZero P R pol statics V₀ (storeProg ks L K T D 2) := by
  refine ⟨fun tr cfg h c r hf _ => ?_, ⟨_, some .trap, rfl, rfl⟩, fun h => ?_⟩
  · rw [singleOp_fronts h hf]
    exact fun _ _ => rfl
  · have := h [] _ .nil 0 (.store 0 [1] (some .relaxed) fun _ => 2) ⟨_, some .trap, rfl, rfl⟩
      (fun y hy => absurd hy (by simp [opSteps]))
    exact absurd (this 1 (by simp)) (by decide)

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/ReorderWitnesses.lean`

```lean
import Ern.ControlFlow.GraphWitnessesOrder

/-!
# Evaluation model: two steps that do not commute

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4, with
B1.1.7. The design text is not normative; the frozen specifications prevail.

* `witness_derive_order` (B1.4.1.4; Spec 1 §60; C4): two contexts each derive an authority, over
  disjoint leaves. The two orders of the two steps are executions with the same projected labels
  up to the exchange; the identities of the derived authorities, which are the results of the
  steps, are allocated in the order of the trace, and the two last states differ.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

namespace WDerive

/-- The type contracts of the fragment on the bounds `ty0`. -/
abbrev T : TypeContracts := domContracts kAtomic (gK ty0)
/-- The deferred effect of the fragment, residual content 0. -/
abbrev D : DeferredV := bD 0

/-- The creator derives two authorities over the leaves 1 and 2 and gives one to each of two
contexts. Context 1 derives an authority over the leaf 1, context 2 over the leaf 2; each binds
the identity it receives. -/
def prog : Prog (gI ty0 T D) :=
  bseq [gop ty0 T D (.kernel (.derive 0 [1, 2] .observe) ()),
    gop ty0 T D (.kernel (.derive 0 [1, 2] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap
      (gop ty0 T D (.kernel (.derive 1 [1] .observe) ()) (x := some 0)) (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap
      (gop ty0 T D (.kernel (.derive 2 [2] .observe) ()) (x := some 0)) (some 1)]

/-- The schedule: the creator, then one step of each context; context 2 first when `rev`. -/
def sched (rev : Bool) : List (Move (gI ty0 T D)) :=
  (List.replicate 10 0 ++ [if rev then 2 else 1, if rev then 1 else 2]).map
    fun c => gmv ty0 T D c

/-- The trace. -/
abbrev tr (rev : Bool) := gTrace ty0 T D bV0 prog (sched rev) .localStop
/-- The last configuration. -/
abbrev fin (rev : Bool) := gFinal ty0 T D bV0 prog (sched rev) .localStop

end WDerive

set_option maxHeartbeats 4000000 in
/-- **Witness: two derivations by two contexts do not commute** (B1.4.1.4; Spec 1 §60; C4). The
executor follows both schedules. The two traces have the same first four projected labels and
exchange the last two. The identity that a context receives is 3 when its derivation is first in
the trace and 4 otherwise, and the authority of identity 3 comes from the authority 1 in one
last state and from the authority 2 in the other: the results and the states depend on the order
of two steps on disjoint leaves. -/
theorem witness_derive_order :
    gOk ty0 WDerive.T WDerive.D bV0 WDerive.prog (WDerive.sched false) .localStop = true ∧
    gOk ty0 WDerive.T WDerive.D bV0 WDerive.prog (WDerive.sched true) .localStop = true ∧
    (eprojLabels (WDerive.tr false)).take 4 = (eprojLabels (WDerive.tr true)).take 4 ∧
    (eprojLabels (WDerive.tr false))[4]? = (eprojLabels (WDerive.tr true))[5]? ∧
    (eprojLabels (WDerive.tr false))[5]? = (eprojLabels (WDerive.tr true))[4]? ∧
    (eprojLabels (WDerive.tr false)).length = 6 ∧
    (eprojLabels (WDerive.tr true)).length = 6 ∧
    (WDerive.fin false).envAt 1 0 = some 3 ∧ (WDerive.fin false).envAt 2 0 = some 4 ∧
    (WDerive.fin true).envAt 1 0 = some 4 ∧ (WDerive.fin true).envAt 2 0 = some 3 ∧
    ((WDerive.fin false).st.1.1.A[3]?.map fun y => y.origin) = some (some 1) ∧
    ((WDerive.fin true).st.1.1.A[3]?.map fun y => y.origin) = some (some 2) := by
  decide +kernel

end Ern.ControlFlow
```


## 9. Corpus

Une ligne par cas de l'annexe B du document de conception. La colonne « Source » est celle de
l'annexe. « Cette phase » renvoie à un énoncé ou à un témoin des sections 5 et 8 ; « phase A » et
« jalon 1 » à un théorème présent à `T0`, non rejoué ici. « Sans témoin » dit que le cas
s'exprime dans le fragment et qu'aucun témoin n'en a été construit : la demande n'en construit
pas pour ces cas. Le verdict attendu d'un cas vient de sa clause source.

| Cas | Source | Porté par | Ce qui est porté, ce qui ne l'est pas |
|---|---|---|---|
| 1 | S1 §§15,66 ; C31,C34.1,C37 ; H3 | jalon 1, phase A, cette phase | accès indexé hors bornes après `readShared` : `witness_w10_b` (jalon 1), programme (b) de `witness_local_typed` (phase A) ; jumeau à contrôle de bornes : `soundAll_a` (jalon 1), `witness_guarded_access` (A72) ; l'écriture initiale justifie une observation que `EPriorWrite` omet : `witness_reads_initial_write` (A67 a) |
| 2 | C26,C31,C34,C42,C47 | cette phase, A53 | `witness_two_writers`, `witness_two_writers_same` ; lecture par le créateur après les deux `join` |
| 3 | S1 §§67.1,70 ; P08 | non représentable | `Prog` n'a ni invocation ni ordre d'évaluation d'opérandes ; une désignation n'est pas un pas (section 7). L'écriture d'une place inutilisable est `reject` par `Write3Pre` (`write_ok_pre`, phase A), sans témoin |
| 4 | C31,C34.3,C37,C39 | cette phase pour la moitié RMW ; sans témoin pour `load` + `store` | A51 : l'événement d'un RMW porte l'observation et la valeur écrite. La perte de mise à jour de deux `load` + `store` s'exprime dans le fragment ; aucun témoin |
| 5 | S1 §§42,60,62 ; P01.5 | phase A, cette phase ; sans témoin à boucle | le résultat de `derive` est l'identité créée (`derive_result`, phase A) ; une identité est la prochaine libre dans la trace (`witness_derive_order`) ; un ancien nom ne désigne plus l'autorité libérée (`witness_stale_name`) |
| 6 | C31,C34.1,C37 | cette phase, A50 | chaque observation a sa source `rf` (`rf_transport`) ; aucun témoin de deux lectures de valeurs différentes de la même unité |
| 7 | C28,C31,C34,C40,C42,C44–47,C51 | cette phase, A52 | `witness_crossed_writes`, `no_total_order`, `witness_crossed_safe` |
| 8 | S1 §§8,27,41,63,66 ; P01.2 | cette phase, A47 | la valeur copiée reste dans `Q` et dans la destination (`witness_copy`) ; la source transférée est `Moved` et sans contenu (`witness_dead_place`). La nouvelle lecture d'une source `Moved` est `reject` : `witness_w1` (jalon 1), non rejoué sur l'instance de cette phase |
| 9a | C34.1,C36,C42 ; S1 §66 | phase A | `witness_mixed_region`, `witness_region_product` |
| 9b | C37,C42,C51.2(b) | phase A | `witness_observe_atomic` |
| 10 | S1 §§42,43,62,65,66 | cette phase, A44, A48 | `witness_residual_read` (le contenu résiduel après `release` ; `reject` par le contrat s'il n'est pas valide) ; `witness_stale_name` (le nom lu ne rend pas l'autorité active) |
| 11 | C35,C44,C51.2(d),C26 ; P01.6 | cette phase, A55 | `witness_trace_order` et son jumeau |
| 12 | C22.4,C51.1 | phase A | `witness_controller_access` |
| 13 | C13.5,C22.4,OB-C20/28 | phase A, en partie | `SafeRestr` prend `ProviderMeta` en paramètre (E7, phase A) ; aucun témoin ; les effets réels d'`alloc` sur des métadonnées ne sont pas dans la référence |
| 14 | C39,B1-D01,B1.3.8 ; Spec 7 ouverte | sans témoin | s'exprime (un RMW puis un `ite` vers `trap`) ; la publication avant le trap suit de ce qu'un pas d'opération change l'état à son pas (`EStep.op_state`, phase A) ; aucune exécution à deux contextes construite |
| 15 | S1 §63,C5,C27,C31,C34,C42 | cette phase, A40 | `Atomic` → non `Atomic` : `witness_atomic_transfer` ; `Atomic` → `Atomic` : non représentable, deux événements pour un pas (limite, section 10) |
| 16 | S1 §§45,63.3,69,73 | sans témoin | s'exprime (deux `transfer` vers la même destination) ; verdict de la clause : `reject` (S1 §63.3) ; aucun témoin |
| 17a | S1 §§63.5,75,87 | sans témoin | s'exprime si les statiques déclarent la feuille `Pinned` ; aucun témoin |
| 17b | S1 §§63.5,69.4,73.3,74–75 | sans témoin | A70 donne le résultat de `pin` ; aucun témoin du `reject` des opérations sur une feuille épinglée |
| 18 | S1 §§42,43,60,62,73 | par construction, sans témoin | un `op` dont le résultat n'est pas lié ne fait que le pas de `derive` (`EStep.op_state`, phase A) : aucun `release` implicite |
| 19 | S1 §§41,66.1 ; P04 | jalon 1 | `witness_w1` et son jumeau `witness_w1_twin` |
| 20 | S1 §§40–43,59,66–67,84 | non représentable pour la désignation | pas de projection dans les requêtes (section 7) ; la lecture d'une feuille non `Init` est `reject` par `Read3Pre` (`read_ok_pre`, phase A), sans témoin |
| 21 | S1 §§4,15,21,66 ; P01/P08 | cette phase | `witness_stale_name` : un nom lu, puis invalidé avant l'usage, donne une requête `reject` au point d'usage ; jumeau sans invalidation. `witness_guarded_access` : indice lu, contrôle avant l'accès |
| 22a | S1 §§13,17,40,66,83 | non représentable | la référence n'a pas d'adresses ; une place morte est hors du domaine et sans contenu (`witness_dead_place`) |
| 22b | S1 §§17,37,89 | non représentable | pas d'abstraction de résolution ni de génération dans le fragment |
| 23 | S1 §§62,65 | cette phase | `witness_store_leaf`, avec son jumeau rejeté |
| 24 | S1 §§8,31,37,65–67 ; Spec 4 | cette phase, A47 | `witness_name_copy` : O9 puis O10 d'un nom ne dupliquent aucun droit ; `witness_stale_name` : le nom copié n'est pas une autorité. Le contrat de copie d'un type n'est pas dans le fragment |
| 25 | S1 §63.1–3 | sans témoin | s'exprime ; verdict de la clause : `reject` (S1 §63.3) ; aucun témoin |
| 26 | S1 §§41,59,66–67 ; B1.3.7 | jalon 1, en partie | un pas d'échec laisse l'état inchangé, sans retour arrière : `witness_w5`, `witness_w8_twin` ; la lecture de l'agrégat entier : sans témoin |
| 27 | S1 §§69,73,74–75 | sans témoin | s'exprime ; aucun témoin |
| 28 | S1 §§40,44,63 (fin) | sans témoin | s'exprime ; aucun témoin. `witness_place_root` montre une racine détenue par la feuille propriétaire |
| 29 | C38,C39,C40 ; S1 §§15,68 | cette phase, en partie | lecture ordinaire d'une feuille `Atomic` de taille nulle : A56. `readShared` et `store` concurrent sur une telle feuille sont `reject` dans la référence (`ZeroAtomic`), sans témoin ici ; `store` vide : sans témoin |
| 30 | S1 §§62,65,67,68,82.3 ; P09 | cette phase, A45 | `witness_stored_write` ; pour O11, `witness_shared_write_stored` (A46) |
| 31 | C37,C40,C42 ; P13 | phase A | `witness_observe_atomic` : la lecture ordinaire d'une feuille `Atomic` sous `Observe` seul est hors de l'interface sûre |
| 32 | S1 §§15,69,78,84,86 ; O9.1/3 | cette phase, A49, sans exécution | énoncés sur le contrat de décodage (`reissued_read`) ; aucun témoin à arène : l'exécuteur ne suit ni `newArena`, ni `issue`, ni `reset` |
| 33 | P01.8,P06,P17 ; C27–29 | cette phase, A71 | `estep_ite`, `witness_unselected_reject` |
| 34 | S1 §§15,66,84,86 ; P01.2/8,P17 | cette phase, A44 | un contenu que le contrat ne valide pas n'entre pas dans `Q` : `read_ok_of_valid`, `witness_residual_read`, `witness_read_contract` |
| 35 | CF-T45, S1 §§28,36,37,45,90 ; C19,OB-C07 | non représentable | `Prog` n'a ni invocation ni contrat d'appelable |
| 36 | S1 §§4–7,15,66 ; P18 | cette phase, A72 | `witness_guarded_access` |
| 37 | S1 §§15–16,84,86 ; C31,C34.1,C37 | non représentable | une unité n'a qu'un type dans le fragment (`TyContract.tyOf`) : pas de type écrit distinct du type lu. Limite, sans témoin |
| 38 | C31,C34.1/3,C39 ; P01.7,P20 | phase A ; cette phase, A51 | `witness_rmw_result` ; `rmw_values` |
| 39a | C39,C40 ; CF-T51 | phase A, jalon 1 | échec de CAS : pas réussi, ni `fail` ni écriture (`witness_cas_failure`, `witness_w7`) ; `cas_values` : l'événement d'un échec n'a pas de composante d'écriture. L'ordre d'échec `release` n'est pas dans la ligne de C40 que la référence formalise : sans témoin ici |
| 39b | C39,C40,EX-23 ; P20 | phase A | `witness_cas_contracts` |
| 40 | C26,C31,C34,C37 ; H3,P21 | cette phase, A67 | `witness_reads_initial_write`, `witness_cycle_through_store` ; `prior_write_no_graph` et ses deux réserves |
| 41 | C8,C37,P08,P19,B1.1.9,S1 §89 (modèle de résolution) | phase A, jalon 1 ; cette phase, A48, A68 | `witness_local_typed`, `witness_w10_c` ; jumeau `witness_join_kept`, exécutions concrètes |
| 42 | C28,C32.2,C34.4/5/6 ; Q-Eval-16 | référence ; cette phase, A65, A66 | graphe à cycle rejeté par le conjoint 6 : `cc_verdict` ; `witness_cycle_through_store`, `witness_invalid_through_store`, `witness_store_ordered`, sur un programme à deux contextes sans `spawn` par valeur |

## 10. Limites de l'instance et de la référence

Ce que chaque objet ne porte pas, avec le témoin qui montre le besoin.

### `TypeContracts`

- **Seuls O9.3 et O10.3 sont lus.** `Permits` ne restreint que `read` et `write` du noyau. Une
  écriture partagée (O11, `store` concurrent, RMW, CAS) n'est soumise à aucun contrat de type :
  le `store` concurrent d'une feuille `StoredAccess` est `ok` (`witness_shared_write_stored`), et
  le `store` d'un contenu non valide est `ok` (`witness_valid_writes`). D'où `SharedWriteFree` et
  `H-wfw` en prémisses.
- **Aucun contrat sur `transfer`, `store` (O8), `release`.** Les conditions de type de O4 ne sont
  portées que par la prémisse `H-xfer` (`witness_atomic_transfer`).
- **Un type par feuille.** `TyContract.tyOf` donne un type à chaque feuille ; lire sous un autre
  type que le type déclaré n'est étudié que par le contrat de décodage de E13, sur le contrat de
  lecture seul (cas 37 ; A49).

### La requête `transfer`

- **Ni observation ni résultat.** Le contenu d'une source `Atomic` n'est connu ni de l'état
  enrichi (`atomic_store_blind`) ni de la requête : aucun effet différé ne peut le donner à la
  destination (`step_store_determined`, `witness_atomic_transfer`). Ce qu'elle devrait porter pour
  ce cas : la valeur observée de chaque feuille source `Atomic` dont la destination n'est pas
  `Atomic`, avec son événement de lecture.
- **Le `spawn` par valeur** a la même forme, et l'exécuteur de la phase A ne le suit pas
  (`refStep?` rend `none`) : aucune exécution ne le contient. `xferTypedB` le refuse d'office.

### `StepEvents`

- **Un événement au plus par pas.** Le transfert `Atomic` → `Atomic` (cas 15), une lecture
  ordinaire de deux unités et tout pas composé sont hors des énoncés de J2-T05 (`OneUnit`).
  `witness_grouping_cycle` montre, hors machine, ce qu'un pas à deux événements ajoute : un cycle
  sur les pas.
- **De l'événement vers le pas seulement.** Les conditions de la référence disent quel pas a un
  événement donné ; elles ne disent pas qu'une observation ou une écriture d'un pas a un événement
  de la bonne composante. D'où `H-cov`, `ObsCovered` et `WriteCovered`
  (`witness_write_cover_needed`).
- **Pas d'application des unités vers les feuilles.** Une écriture initiale n'est l'événement
  d'aucun pas ; sa valeur n'est rapportée à une feuille que par le pas qui la lit (`InitWritesOK`).
- **Les valeurs ne sont pas portées** (`witness_values_not_carried`) : `ValueCorr` est une
  condition de plus.
- **Les ordres ne sont pas liés à la trace.** `StepOrders` contraint `po` par contexte ; rien ne
  lie `rf`, `mo` ou `hb` entre contextes à l'ordre de la trace (`witness_cycle_through_store`,
  `witness_trace_order`, `witness_two_writers_same`).
- **Les accès de contrôleur du mutex de référence** ont un événement qui désigne une unité, sans
  observation ni contenu écrit dans l'instance : ils sont exclus par `NoCtl`.

### `VStore`

- **Pas de contenu pour une feuille `Atomic`**, par construction du domaine ; l'état enrichi ne
  le garde pas non plus (`atomic_store_blind`).
- **`V` suit l'ordre de la trace** (`witness_trace_order`). Le contenu lu d'une feuille non
  `Atomic` est celui du dernier pas de la trace qui l'a fixé (`ordinary_source`), que le graphe
  l'ordonne ainsi ou non.
- **Le contenu résiduel est un paramètre** de l'effet différé (`resid`) : ce qu'une feuille rend
  après la fin d'une autorité stockée n'est pas déterminé par l'instance
  (`witness_residual_read`).
- **Le contenu d'une feuille de fournisseur est conservé à travers `alloc`**
  (`witness_place_root`) : observation, sans clause qui le demande ou l'interdise.
- **Une feuille `Init` d'une place morte garde son état d'initialisation** et sort du domaine
  par la seule condition d'utilisabilité (`witness_dead_place`).

### L'exécuteur de la phase A

- Il ne suit pas `spawnVal`, `deriveSync`, `unlock`, `resetLock`, `newArena`, `issue`, `reset`.
  Aucun témoin n'a donc de `spawn` par valeur (A66), d'arène (A49, cas 32) ni de mutex de
  référence. Aucun fichier présent à `T0` n'a été modifié pour y remédier.
- Les témoins « machine brute » s'exécutent sur l'instance du contrat `gK ty0`, dont le domaine
  d'observation est total (`ty0_total`), avec les contrats de type des bornes `tyB` ; ils ne
  passent pas par la définition `rawK`. Les énoncés génériques (`propagation`, `raw_chain_image`)
  portent sur tout contrat, `rawK K` compris.

### Docstrings de `EvalInterface.lean`

Deux docstrings présentes à `T0`, celles de `EReq.Deferred` et de `updateV`, échangent §63 et
§64. Elles ne sont pas corrigées. Dans les fichiers de cette phase, O4 est §63.

### Portée des énoncés

- Les traces sont finies. Aucun énoncé ne porte sur une trace non bornée.
- Le pas d'une lecture ne demande pas de source `rf` : la classe d'une requête est sans graphe par
  construction.
- Les registres (`SyncReg`, `ArenaReg`) ne sont lus par aucun énoncé de cette phase au-delà de ce
  que `lstep_keeps` et `lstep_loses` en disent.

## 11. Constats sur les specs gelées

Passage et exemple. Aucune proposition de rédaction. Chaque constat dit ce que les préconditions
formalisées à `S` acceptent ; aucun ne dit qu'une clause est fausse.

1. **S1 §65 (O8), C35 — une feuille `Atomic` peut détenir une autorité stockée.** §65.2 demande
   que la cible soit une feuille utilisable sous `Modify`, sans autre autorité active, et dit que
   son état `Init` n'interdit pas l'opération ; aucune précondition de §65 ne porte sur la
   discipline de la cible. C35 fait d'une feuille `Atomic` une unité atomique indivisible.
   Exemple : `witness_atomic_stored`, le `store` d'une autorité dérivée dans la feuille `Atomic` 1
   est un pas réussi de la machine de référence.
2. **S1 §63 (O4) — transfert entre feuilles de disciplines différentes.** Les préconditions 1 à 9
   de §63 portent sur la forme, l'initialisation, les autorités, l'épinglage, les dépendances et
   les ancres ; aucune ne porte sur la discipline des feuilles. Exemple :
   `witness_atomic_transfer`, le `transfer` de la feuille `Atomic` 1 vers une feuille locale sans
   discipline est un pas réussi. Si l'interface sûre l'exclut (C42) n'a pas été examiné.
3. **S1 §67.3 et §68.3, §82.3 — écriture d'une feuille qui détient une autorité stockée.** §67.3
   et §68.3 renvoient aux contraintes des types, du stockage et de la discipline ; §82.3 demande
   qu'un `store` d'autorité corresponde à l'écriture d'une référence dans une seule feuille.
   Exemples : `witness_stored_write` (O10, préconditions de la référence tenues, pas réussi sous
   les contrats triviaux) et `witness_shared_write_stored` (O11, pas réussi). Après chacun la
   feuille détient toujours son autorité.
4. **C26, C44, C51 item 2(d) — sens de l'ordre d'une paire non exclusive sous `Synchronized`.**
   C26 dit que l'ordre de la trace est un entrelacement abstrait, qui n'implique pas `hb` entre
   contextes ; C44 laisse l'ordre des conflits non exclusifs sous `Synchronized` au protocole ;
   C51 item 2(d) demande que tout conflit non atomique sous `Synchronized` soit protégé par un
   transfert exclusif ou ordonné par un mécanisme établi. Aucun de ces passages ne demande que cet
   ordre soit celui de la trace. Exemple : `witness_cycle_safe` et `witness_sync_unordered`, une
   `SafeConcurrentTrace` sans course où la lecture précède l'écriture pour `hb` et la suit dans la
   trace.
5. **C38 — lecture ordinaire d'une feuille `Atomic` de taille nulle.** C38 dit `reject` un
   `readShared` ou un `writeShared` concurrent qui vise une telle feuille ; il ne dit rien de la
   lecture ordinaire (O9) de cette feuille. Exemple : `witness_zero_size`, la lecture ordinaire
   est un pas réussi, la feuille n'a pas d'unité, et l'observation n'est contrainte par aucun
   événement.

## 12. Constats

### Ceux qui bloquent une hypothèse de B1.4

1. **`H-ord` ne suit pas de `SafeConcurrentTrace`, et sans lui une valeur sans origine circule
   par `V`.** (A65 b, A69.) `witness_cycle_through_store` : exécution cohérente, de passé causal
   fini, avec la correspondance de la référence et celle des valeurs ; `witness_cycle_safe` : elle
   est une `SafeConcurrentTrace` sans course ; une observation vaut 1, toutes les valeurs
   initiales valent 0, chaque contexte recopie. `witness_sync_unordered` : la paire fautive est
   non exclusive, sur une feuille `Synchronized`. B1.4.1.4 prévoit qu'une trace et le graphe
   divergent pour deux écritures sous `Synchronized` ; ici la divergence porte sur une écriture et
   une lecture, et elle fait entrer dans une unité une valeur que rien n'a produite.
2. **A60 tel qu'écrit a un contre-exemple.** (A60.) La même exécution : ses huit pas sont
   totalement ordonnés par `≺`, et aucune trace du même programme dans cet ordre n'a les mêmes
   résultats. L'exécution est prouvée ; la totalité de l'ordre est vérifiée hors dépôt, et le
   passage à toute trace du programme est un argument (section 5, A60). Le lemme de
   réorganisation candidat de B1.4.1.4 demande donc, pour ce fragment, que `≺` ordonne les paires
   non commutantes dans le sens de la trace donnée. Avec cette hypothèse l'exécution ci-dessus
   sort du domaine du lemme ; elle reste une exécution au sens de B1.4.7 et une
   `SafeConcurrentTrace`.
3. **`H-ord` tel qu'écrit ne donne pas la source ordinaire maximale.** (A54.)
   `witness_trace_order` : `H-ord` vaut et le contenu lu n'est pas celui du pas maximal pour `≺`.
   La maximalité demande `href` et `hcmp`, que rien dans la correspondance de la référence ne
   donne.
4. **Les classes `Atomic` et `StoredAccess` ne sont pas disjointes.** (A33.) B1.4.1.4 laisse
   ouverte la compatibilité de `StoredAccess_S` avec `Atomic` ; elle est tranchée négativement sur
   la machine de référence (`witness_atomic_stored`). Le domaine candidat reste défini ; ce sont
   les trois classes qui ne partitionnent pas.
5. **`VInv` n'est pas préservé par une écriture partagée `ok`.** (A36, A46.) La prémisse
   `SharedWriteFree` est nécessaire (`witness_shared_write_stored`) et ni les préconditions de la
   référence ni `TypeContracts` ne la donnent.
6. **« Pour tout graphe » de A67 (b) demande deux réserves.** Une écriture initiale de la valeur
   lue justifie la trace (`witness_initial_write_justifies`) ; l'événement d'un RMW peut n'avoir
   pas de composante d'écriture (`witness_write_cover_needed`). La seconde réserve vient de ce que
   la correspondance de la référence ne va que de l'événement vers le pas.
7. **La commutation à l'égalité échoue pour les pas créateurs d'identité.** (A59, A62.)
   `witness_derive_order`. La représentabilité par réorganisation et la partie causalement close
   demandent une équivalence à renommage près des identités fraîches, qui n'est pas définie ici.

### Limites non bloquantes

1. Cinq familles de pas hors des invariants génériques de A34 à A36 : entrée de cadre, `alloc`,
   `spawn`, `spawn` par valeur, `transfer`. Restriction des preuves, non du modèle ; aucune n'est
   montrée fautive sous `H-xfer`.
2. Le niveau du programme : `H-lwf` sur toutes les pré-exécutions n'est habitée que par un
   programme à une opération ; A66, le jumeau de A68 et la seconde phrase de A64 ne sont pas
   prouvés.
3. `H-xfer` est nécessaire (`witness_atomic_transfer`) ; la demande la prévoit.
4. Les feuilles `Atomic` de taille nulle entrent par la prémisse `NonUnitObsOK`
   (`witness_zero_size`) ; la demande la prévoit.
5. Le contenu résiduel entre par prémisse (`ResidOK`, validité du contenu résiduel dans A43).
6. `ObsCovered` n'est pas déduit pour un RMW ou un CAS ; `NoCtl` exclut les opérations du mutex de
   référence.
7. A69, partie prouvée : la prémisse `hpair` n'est pas déduite, et les branches inter-contextes
   de `ordAt_of_safe` ne sont appliquées à aucune exécution concrète.
8. A59 : la classe prouvée ne contient que des paires de pas neutres ; `estep_neutral_commute` ne
   traite pas la politique de trap.
9. A49 et le cas 32 : aucun témoin à arène. A66 : aucune exécution à `spawn` par valeur.
10. Un pas a au plus un événement : cas 15 (`Atomic` → `Atomic`) et pas composés non traités.
11. Trois déclarations portent, en plus de `maxHeartbeats`, deux options `synthInstance`
    (section 2) : écart à la règle sur les options, signalé.
12. Les deux docstrings de `EvalInterface.lean` qui échangent §63 et §64 ne sont pas corrigées.

## 13. Ce que la phase n'établit pas

- La soundness d'ERN, ni celle du fragment : aucun énoncé ne dit qu'un programme accepté
  n'engendre que des exécutions sûres.
- Qu'une exécution satisfait `H-ord`, pour quelque classe de programmes que ce soit. `H-ord` est
  prouvé sur des traces données, et sous `SafeConcurrentTrace` pour les seules paires de
  `ordAt_of_safe`, dont une prémisse porte le contenu.
- La représentabilité : A60 et A62 ne sont pas prouvés. A60 tel qu'écrit a un contre-exemple,
  dont le lien avec l'énoncé est un argument, non un théorème du code commité (section 5).
- La couverture au niveau du programme : A66 pour le programme du cas 42 ; la seconde phrase de
  A64 ; le jumeau de A68 sur toutes les pré-exécutions.
- La préservation de `VInv`, de l'unicité et de `VValid` par l'entrée de cadre, `alloc`, `spawn`,
  le `spawn` par valeur et `transfer`, autrement que sur des exécutions concrètes ou par les
  réductions exactes.
- Que `OpStep.Fixes` ou `OpStep.ReadsV` donne un accès classifié de la référence (prémisse
  `hpair` de A69).
- Quoi que ce soit sur les arènes au-delà des énoncés de contrat de A49, sur le `spawn` par
  valeur au-delà de E11, sur le mutex de référence, sur les pas à plusieurs événements, sur les
  traces non bornées.
- La commutation de deux pas dont l'un change l'état, hors du contre-exemple des deux `derive`.
- Que les contre-exemples sont minimaux, ou qu'il n'en existe pas d'autres : un témoin établit
  une conjonction sur une exécution.
- Rien de B1.5 à B1.8. Aucune question ouverte de B1.4 n'est tranchée : les verdicts ci-dessus
  sont des résultats sur une formalisation exploratoire, à la disposition de qui décide.

## Annexe A — Autres déclarations

Déclarations des modules de cette phase qui ne sont pas montrées plus haut : texte source et
sortie de `#check` pour les modules de théorie ; sortie de `#check` pour les théorèmes des modules
de témoins, dont le source complet est en section 8.

### `StoreDomain.lean`

**`storedName_isSome`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 52 à 60. Texte source, preuve exclue :

```lean
/-- A leaf of class `StoredAccess` has a name, and the name designates a stored authority of the
leaf. -/
theorem storedName_isSome {s : SC} {l : Nat} :
    (storedName s l).isSome = true ↔ StoredAccess s l :=
```

Sortie de `#check @Ern.ControlFlow.storedName_isSome` :

```text
@storedName_isSome : ∀ {s : SC} {l : Nat}, (storedName s l).isSome = true ↔ StoredAccess s l
```

Axiomes : `propext`, `Quot.sound`.

**`storedName_spec`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 62 à 66. Texte source, preuve exclue :

```lean
/-- The name of a leaf designates an authority stored in the leaf. -/
theorem storedName_spec {s : SC} {l a : Nat} (h : storedName s l = some a) : StoredBy s l a :=
```

Sortie de `#check @Ern.ControlFlow.storedName_spec` :

```text
@storedName_spec : ∀ {s : SC} {l a : Nat}, storedName s l = some a → StoredBy s l a
```

Axiomes : `propext`.

**`readValsB_eq_of_not_stored`** — `formal/Ern/ControlFlow/StoreDomain.lean`, lignes 147 à 156. Texte source, preuve exclue :

```lean
/-- On a region none of whose leaves is `StoredAccess`, the components of the completed read are
those of `readVals` (B1.4.1.4). -/
theorem readValsB_eq_of_not_stored {s : SC} (V : VStore) (ls : List Nat)
    (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v })
    (h : ∀ l ∈ ls, ¬ StoredAccess s l) : readValsB ks K s V ls o = readVals ks K V ls o :=
```

Sortie de `#check @Ern.ControlFlow.readValsB_eq_of_not_stored` :

```text
@readValsB_eq_of_not_stored : ∀ {ks : KShared} {K : TyContract} {s : SC} (V : VStore) (ls : List Nat)
  (o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v // K.Valid (K.tyOf l) v }),
  (∀ (l : Nat), l ∈ ls → ¬StoredAccess s l) → readValsB ks K s V ls o = readVals ks K V ls o
```

Axiomes : `propext`, `Quot.sound`.

### `StoreFamilies.lean`

**`storedBy_iff`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 28 à 35. Texte source, preuve exclue :

```lean
/-- Unfolding of `StoredBy`. -/
theorem storedBy_iff {s : SC} {l a : Nat} : StoredBy s l a ↔
    ∃ y : Authority, s.A[a]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧
      y.holder = .place l :=
```

Sortie de `#check @Ern.ControlFlow.storedBy_iff` :

```text
@storedBy_iff : ∀ {s : SC} {l a : Nat},
  StoredBy s l a ↔ ∃ y, s.A[a]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ y.holder = Holder.place l
```

Axiomes : `propext`.

**`storedAccess_iff`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 37 à 43. Texte source, preuve exclue :

```lean
/-- Unfolding of `StoredAccess`. -/
theorem storedAccess_iff {s : SC} {l : Nat} : StoredAccess s l ↔
    ∃ (a : Nat) (y : Authority), s.A[a]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧
      y.holder = .place l :=
```

Sortie de `#check @Ern.ControlFlow.storedAccess_iff` :

```text
@storedAccess_iff : ∀ {s : SC} {l : Nat},
  StoredAccess s l ↔ ∃ a y, s.A[a]? = some y ∧ y.active = true ∧ y.origin ≠ none ∧ y.holder = Holder.place l
```

Axiomes : `propext`, `Quot.sound`.

**`storedAccess_of_A`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 49 à 52. Texte source, preuve exclue :

```lean
/-- Stored authorities are read on the list of authorities only. -/
theorem storedAccess_of_A {s s' : SC} (h : s'.A = s.A) (l : Nat) :
    StoredAccess s' l ↔ StoredAccess s l :=
```

Sortie de `#check @Ern.ControlFlow.storedAccess_of_A` :

```text
@storedAccess_of_A : ∀ {s s' : SC}, s'.A = s.A → ∀ (l : Nat), StoredAccess s' l ↔ StoredAccess s l
```

Axiomes : `propext`, `Quot.sound`.

**`storedAccess_append`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 54 à 68. Texte source, preuve exclue :

```lean
/-- Authorities appended with a frame for holder change no stored authority (Spec 1 §60, §61:
a derived authority is held by the current frame). -/
theorem storedAccess_append {s s' : SC} {news : List Authority} (h : s'.A = s.A ++ news)
    (hn : ∀ y ∈ news, ∀ p, y.holder ≠ .place p) (l : Nat) :
    StoredAccess s' l ↔ StoredAccess s l :=
```

Sortie de `#check @Ern.ControlFlow.storedAccess_append` :

```text
@storedAccess_append : ∀ {s s' : SC} {news : List Authority},
  s'.A = s.A ++ news →
    (∀ (y : Authority), y ∈ news → ∀ (p : Nat), y.holder ≠ Holder.place p) →
      ∀ (l : Nat), StoredAccess s' l ↔ StoredAccess s l
```

Axiomes : `propext`, `Quot.sound`.

**`storedUnique_of_A`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 70 à 75. Texte source, preuve exclue :

```lean
/-- Uniqueness is read on the list of authorities only. -/
theorem storedUnique_of_A {s s' : SC} (h : s'.A = s.A) (hu : StoredUnique s) : StoredUnique s' :=
```

Sortie de `#check @Ern.ControlFlow.storedUnique_of_A` :

```text
@storedUnique_of_A : ∀ {s s' : SC}, s'.A = s.A → StoredUnique s → StoredUnique s'
```

Axiomes : `propext`.

**`storedUnique_append`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 77 à 90. Texte source, preuve exclue :

```lean
/-- Authorities appended with a frame for holder keep the uniqueness. -/
theorem storedUnique_append {s s' : SC} {news : List Authority} (h : s'.A = s.A ++ news)
    (hn : ∀ y ∈ news, ∀ p, y.holder ≠ .place p) (hu : StoredUnique s) :
    StoredUnique s' :=
```

Sortie de `#check @Ern.ControlFlow.storedUnique_append` :

```text
@storedUnique_append : ∀ {s s' : SC} {news : List Authority},
  s'.A = s.A ++ news →
    (∀ (y : Authority), y ∈ news → ∀ (p : Nat), y.holder ≠ Holder.place p) → StoredUnique s → StoredUnique s'
```

Axiomes : `propext`.

**`usable_anti`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 94 à 102. Texte source, preuve exclue :

```lean
/-- Usability reads the places, the death markers and the membership of the live frames
(Spec 1 §40): it is kept from a state to one with the same places, at least its living places
and at least its frames. -/
theorem usable_anti {t t' : S3} (hP : t'.P = t.P)
    (hd : ∀ q, t'.dead q = false → t.dead q = false)
    (hF : ∀ f, f ∈ t'.F → f ∈ t.F) {q : Nat} (h : t'.Usable q) : t.Usable q :=
```

Sortie de `#check @Ern.ControlFlow.usable_anti` :

```text
@usable_anti : ∀ {t t' : S3},
  t'.P = t.P →
    (∀ (q : Nat), t'.dead q = false → t.dead q = false) →
      (∀ (f : Nat), f ∈ t'.F → f ∈ t.F) → ∀ {q : Nat}, t'.Usable q → t.Usable q
```

Axiomes : `propext`.

**`Ground`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 104 à 109. Déclaration entière :

```lean
/-- `Ground s s'`: the state `s'` has the places of `s`, no living place and no live frame that
`s` has not (Spec 1 §40). -/
structure Ground (s s' : SC) : Prop where
  P : s'.P = s.P
  dead : ∀ q, s'.dead q = false → s.dead q = false
  frames : ∀ f, f ∈ s'.frames → f ∈ s.frames
```

Sortie de `#check @Ern.ControlFlow.Ground` :

```text
Ground : SC → SC → Prop
```

**`Ground.usable`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 111 à 114. Texte source, preuve exclue :

```lean
/-- A place usable after is usable before (Spec 1 §40). -/
theorem Ground.usable {s s' : SC} (h : Ground s s') {q : Nat} (hu : s'.flat.Usable q) :
    s.flat.Usable q :=
```

Sortie de `#check @Ern.ControlFlow.Ground.usable` :

```text
@Ground.usable : ∀ {s s' : SC}, Ground s s' → ∀ {q : Nat}, s'.flat.Usable q → s.flat.Usable q
```

Axiomes : `propext`.

**`Ground.refl`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 116 à 117. Texte source, preuve exclue :

```lean
/-- A state is on its own ground. -/
theorem Ground.refl (s : SC) : Ground s s :=
```

Sortie de `#check @Ern.ControlFlow.Ground.refl` :

```text
Ground.refl : ∀ (s : SC), Ground s s
```

Axiomes : `propext`.

**`ground_set`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 119 à 124. Texte source, preuve exclue :

```lean
/-- Writing back, into `s`, kernel components with the places and the death markers of `s` keeps
the ground both ways (C2: the contexts are not written back). -/
theorem ground_set {s : SC} {t : S3} (hP : t.P = s.P) (hd : t.dead = s.dead) :
    Ground s (s.set t) ∧ Ground (s.set t) s :=
```

Sortie de `#check @Ern.ControlFlow.ground_set` :

```text
@ground_set : ∀ {s : SC} {t : S3}, t.P = s.P → t.dead = s.dead → Ground s (s.set t) ∧ Ground (s.set t) s
```

Axiomes : `propext`.

**`ground_set_anti`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 126 à 130. Texte source, preuve exclue :

```lean
/-- Writing back kernel components with the places of `s` and no living place that `s` has not
keeps the ground (C2). -/
theorem ground_set_anti {s : SC} {t : S3} (hP : t.P = s.P)
    (hd : ∀ q, t.dead q = false → s.dead q = false) : Ground s (s.set t) :=
```

Sortie de `#check @Ern.ControlFlow.ground_set_anti` :

```text
@ground_set_anti : ∀ {s : SC} {t : S3},
  t.P = s.P → (∀ (q : Nat), t.dead q = false → s.dead q = false) → Ground s (s.set t)
```

Axiomes : `propext`.

**`Ground.trans`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 132 à 135. Texte source, preuve exclue :

```lean
/-- Grounds compose. -/
theorem Ground.trans {s s₁ s₂ : SC} (h : Ground s s₁) (h' : Ground s₁ s₂) :
    Ground s s₂ :=
```

Sortie de `#check @Ern.ControlFlow.Ground.trans` :

```text
@Ground.trans : ∀ {s s₁ s₂ : SC}, Ground s s₁ → Ground s₁ s₂ → Ground s s₂
```

Axiomes : `propext`.

**`vdom_iff_of`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 137 à 145. Texte source, preuve exclue :

```lean
/-- On a ground kept both ways, a leaf with the same initialization state and the same stored
authorities is in the domain after exactly when it is before (B1.4.1.4). -/
theorem vdom_iff_of {s s' : SC} {l : Nat} (h : Ground s s') (h' : Ground s' s)
    (hI : s'.I l = s.I l) (hA : StoredAccess s' l ↔ StoredAccess s l) :
    VDom ks s' l ↔ VDom ks s l :=
```

Sortie de `#check @Ern.ControlFlow.vdom_iff_of` :

```text
@vdom_iff_of : ∀ {ks : KShared} {s s' : SC} {l : Nat},
  Ground s s' → Ground s' s → s'.I l = s.I l → (StoredAccess s' l ↔ StoredAccess s l) → (VDom ks s' l ↔ VDom ks s l)
```

Axiomes : `propext`.

**`noGain_of_ground`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 147 à 152. Texte source, preuve exclue :

```lean
/-- A step on a kept ground that makes `Init` no leaf other than leaves holding a stored
authority brings no leaf into the domain through the places, the usability or the initialization
(Spec 1 §59; B1.4.5). -/
theorem noGain_of_ground {s s' : SC} (h : Ground s s')
    (hI : ∀ l, s'.I l = .init → ¬ StoredAccess s' l → s.I l = .init) : NoGain ks s s' :=
```

Sortie de `#check @Ern.ControlFlow.noGain_of_ground` :

```text
@noGain_of_ground : ∀ {ks : KShared} {s s' : SC},
  Ground s s' → (∀ (l : Nat), s'.I l = InitSt.init → ¬StoredAccess s' l → s.I l = InitSt.init) → NoGain ks s s'
```

Axiomes : `propext`.

**`vinv_of_same_dom`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 156 à 163. Texte source, preuve exclue :

```lean
/-- A request that is not deferred, writes no leaf and whose step keeps the domain preserves the
domain invariant (B1.4.1.4). -/
theorem vinv_of_same_dom {D : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hw : ∀ l, r.written o l = none)
    (hd : ∀ l, VDom ks st'.1.1 l ↔ VDom ks st.1.1 l) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 :=
```

Sortie de `#check @Ern.ControlFlow.vinv_of_same_dom` :

```text
@vinv_of_same_dom : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K T D r c o st st' →
    r.Deferred = false →
      (∀ (l : Nat), r.written o l = none) →
        (∀ (l : Nat), VDom ks st'.fst.fst l ↔ VDom ks st.fst.fst l) →
          VInv ks st.fst.fst st.snd → VInv ks st'.fst.fst st'.snd
```

Axiomes : `propext`, `Quot.sound`.

**`vinv_of_noGain`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 165 à 172. Texte source, preuve exclue :

```lean
/-- A deferred request whose step brings no leaf into the domain through the places, the
usability or the initialization preserves the domain invariant under the deferred effect of the
fragment (B1.4.5). -/
theorem vinv_of_noGain {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState} (h : EvalStep ks L K T (storeD ks resid) r c o st st')
    (hr : r.Deferred = true) (hg : NoGain ks st.1.1 st'.1.1) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 :=
```

Sortie de `#check @Ern.ControlFlow.vinv_of_noGain` :

```text
@vinv_of_noGain : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {resid : Nat → Nat → Nat}
  {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState},
  EvalStep ks L K T (storeD ks resid) r c o st st' →
    r.Deferred = true → NoGain ks st.fst.fst st'.fst.fst → VInv ks st.fst.fst st.snd → VInv ks st'.fst.fst st'.snd
```

Axiomes : `propext`, `Quot.sound`.

**`viewStep_ok`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 176 à 183. Texte source, preuve exclue :

```lean
/-- An `ok` operation run on the view of `c` writes back its `ok` result (C2). -/
theorem viewStep_ok {R : S3 → Outcome3 S3 → Prop} {c : Nat} {s s' : SC}
    (h : ViewStep R c s (.ok s')) : ∃ t, R (s.view c) (.ok t) ∧ s' = s.set t :=
```

Sortie de `#check @Ern.ControlFlow.viewStep_ok` :

```text
@viewStep_ok : ∀ {R : S3 → Outcome3 S3 → Prop} {c : Nat} {s s' : SC},
  ViewStep R c s (Outcome3.ok s') → ∃ t, R (s.view c) (Outcome3.ok t) ∧ s' = s.set t
```

Axiomes : `propext`, `Quot.sound`.

**`Deact`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 187 à 193. Déclaration entière :

```lean
/-- `Deact A A'`: the list `A'` has, at each identity, an authority of the list `A` with the same
holder, active only if it was, derived only if it was (Spec 1 §62, §69, §70, §73: the effects
that release authorities). -/
def Deact (A A' : List Authority) : Prop :=
  ∀ (b : Nat) (y' : Authority), A'[b]? = some y' → ∃ y : Authority, A[b]? = some y ∧
    y.holder = y'.holder ∧
    (y'.active = true → y.active = true) ∧ (y'.origin ≠ none → y.origin ≠ none)
```

Sortie de `#check @Ern.ControlFlow.Deact` :

```text
Deact : List Authority → List Authority → Prop
```

**`Deact.refl`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 195 à 197. Texte source, preuve exclue :

```lean
/-- A list is a deactivation of itself. -/
theorem Deact.refl (A : List Authority) : Deact A A :=
```

Sortie de `#check @Ern.ControlFlow.Deact.refl` :

```text
Deact.refl : ∀ (A : List Authority), Deact A A
```

Axiomes : `propext`.

**`Deact.trans`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 199 à 204. Texte source, preuve exclue :

```lean
/-- Deactivations compose. -/
theorem Deact.trans {A A' A'' : List Authority} (h : Deact A A') (h' : Deact A' A'') :
    Deact A A'' :=
```

Sortie de `#check @Ern.ControlFlow.Deact.trans` :

```text
@Deact.trans : ∀ {A A' A'' : List Authority}, Deact A A' → Deact A' A'' → Deact A A''
```

Axiomes : `propext`.

**`deact_map`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 206 à 219. Texte source, preuve exclue :

```lean
/-- Mapping a function that keeps the holder and neither activates nor makes derived is a
deactivation. -/
theorem deact_map {A : List Authority} {f : Authority → Authority}
    (hf : ∀ y, (f y).holder = y.holder ∧ ((f y).active = true → y.active = true) ∧
      ((f y).origin ≠ none → y.origin ≠ none)) : Deact A (A.map f) :=
```

Sortie de `#check @Ern.ControlFlow.deact_map` :

```text
@deact_map : ∀ {A : List Authority} {f : Authority → Authority},
  (∀ (y : Authority),
      (f y).holder = y.holder ∧ ((f y).active = true → y.active = true) ∧ ((f y).origin ≠ none → y.origin ≠ none)) →
    Deact A (List.map f A)
```

Axiomes : `propext`.

**`deact_release`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 221 à 235. Texte source, preuve exclue :

```lean
/-- Releasing one authority is a deactivation (Spec 1 §62 `ok` effect). -/
theorem deact_release (t : S3) (a : Nat) : Deact t.A (releaseEff t a).A :=
```

Sortie de `#check @Ern.ControlFlow.deact_release` :

```text
deact_release : ∀ (t : S3) (a : Nat), Deact t.A (releaseEff t a).A
```

Axiomes : `propext`.

**`releaseEff_ground`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 237 à 241. Texte source, preuve exclue :

```lean
/-- `release` keeps the places, the death markers and the initialization states (Spec 1 §62). -/
theorem releaseEff_ground (t : S3) (a : Nat) :
    (releaseEff t a).P = t.P ∧ (releaseEff t a).dead = t.dead ∧ (releaseEff t a).I = t.I :=
```

Sortie de `#check @Ern.ControlFlow.releaseEff_ground` :

```text
releaseEff_ground : ∀ (t : S3) (a : Nat),
  (releaseEff t a).P = t.P ∧ (releaseEff t a).dead = t.dead ∧ (releaseEff t a).I = t.I
```

Axiomes : `propext`.

**`storedBy_of_deact`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 243 à 248. Texte source, preuve exclue :

```lean
/-- A stored authority after a deactivation was stored before. -/
theorem storedBy_of_deact {s s' : SC} (h : Deact s.A s'.A) {l b : Nat} (hb : StoredBy s' l b) :
    StoredBy s l b :=
```

Sortie de `#check @Ern.ControlFlow.storedBy_of_deact` :

```text
@storedBy_of_deact : ∀ {s s' : SC}, Deact s.A s'.A → ∀ {l b : Nat}, StoredBy s' l b → StoredBy s l b
```

Axiomes : `propext`.

**`storedUnique_of_deact`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 250 à 253. Texte source, preuve exclue :

```lean
/-- A deactivation keeps the uniqueness. -/
theorem storedUnique_of_deact {s s' : SC} (h : Deact s.A s'.A) (hu : StoredUnique s) :
    StoredUnique s' :=
```

Sortie de `#check @Ern.ControlFlow.storedUnique_of_deact` :

```text
@storedUnique_of_deact : ∀ {s s' : SC}, Deact s.A s'.A → StoredUnique s → StoredUnique s'
```

Axiomes : `propext`.

**`Keeps.refl`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 273 à 275. Texte source, preuve exclue :

```lean
/-- A state keeps itself. -/
theorem Keeps.refl (s : SC) : Keeps s s :=
```

Sortie de `#check @Ern.ControlFlow.Keeps.refl` :

```text
Keeps.refl : ∀ (s : SC), Keeps s s
```

Axiomes : `propext`.

**`Keeps.vdom`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 277 à 279. Texte source, preuve exclue :

```lean
/-- A step that keeps the ingredients keeps the domain (B1.4.1.4). -/
theorem Keeps.vdom {s s' : SC} (h : Keeps s s') (l : Nat) : VDom ks s' l ↔ VDom ks s l :=
```

Sortie de `#check @Ern.ControlFlow.Keeps.vdom` :

```text
@Keeps.vdom : ∀ {ks : KShared} {s s' : SC}, Keeps s s' → ∀ (l : Nat), VDom ks s' l ↔ VDom ks s l
```

Axiomes : `propext`.

**`Keeps.loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 281 à 283. Texte source, preuve exclue :

```lean
/-- A step that keeps the ingredients loses at most. -/
theorem Keeps.loses {s s' : SC} (h : Keeps s s') : Loses s s' :=
```

Sortie de `#check @Ern.ControlFlow.Keeps.loses` :

```text
@Keeps.loses : ∀ {s s' : SC}, Keeps s s' → Loses s s'
```

Axiomes : `propext`.

**`Loses.noGain`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 285 à 288. Texte source, preuve exclue :

```lean
/-- A step that loses at most brings no leaf into the domain through the places, the usability
or the initialization (Spec 1 §59; B1.4.5). -/
theorem Loses.noGain {s s' : SC} (h : Loses s s') : NoGain ks s s' :=
```

Sortie de `#check @Ern.ControlFlow.Loses.noGain` :

```text
@Loses.noGain : ∀ {ks : KShared} {s s' : SC}, Loses s s' → NoGain ks s s'
```

Axiomes : `propext`.

**`Keeps.then`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 290 à 293. Texte source, preuve exclue :

```lean
/-- Keeping then losing is losing. -/
theorem Keeps.then {s s₁ s₂ : SC} (h : Keeps s s₁) (h' : Loses s₁ s₂) : Loses s s₂ :=
```

Sortie de `#check @Ern.ControlFlow.Keeps.then` :

```text
@Keeps.then : ∀ {s s₁ s₂ : SC}, Keeps s s₁ → Loses s₁ s₂ → Loses s s₂
```

Axiomes : `propext`.

**`set_same`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 297 à 302. Texte source, preuve exclue :

```lean
/-- Kernel components with the places, the death markers, the initialization states and the
authorities of `s`, written back. -/
theorem set_same {s : SC} {t : S3} (hP : t.P = s.P) (hd : t.dead = s.dead) (hI : t.I = s.I)
    (hA : t.A = s.A) : Keeps s (s.set t) :=
```

Sortie de `#check @Ern.ControlFlow.set_same` :

```text
@set_same : ∀ {s : SC} {t : S3}, t.P = s.P → t.dead = s.dead → t.I = s.I → t.A = s.A → Keeps s (s.set t)
```

Axiomes : `propext`, `Quot.sound`.

**`set_append`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 304 à 310. Texte source, preuve exclue :

```lean
/-- The same with authorities appended that are held by frames (Spec 1 §60, §61). -/
theorem set_append {s : SC} {t : S3} {news : List Authority} (hP : t.P = s.P)
    (hd : t.dead = s.dead) (hI : t.I = s.I) (hA : t.A = s.A ++ news)
    (hn : ∀ y ∈ news, ∀ p, y.holder ≠ .place p) : Keeps s (s.set t) :=
```

Sortie de `#check @Ern.ControlFlow.set_append` :

```text
@set_append : ∀ {s : SC} {t : S3} {news : List Authority},
  t.P = s.P →
    t.dead = s.dead →
      t.I = s.I →
        t.A = s.A ++ news → (∀ (y : Authority), y ∈ news → ∀ (p : Nat), y.holder ≠ Holder.place p) → Keeps s (s.set t)
```

Axiomes : `propext`, `Quot.sound`.

**`set_deact`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 312 à 317. Texte source, preuve exclue :

```lean
/-- Kernel components with the places of `s`, no living place that `s` has not, no leaf `Init`
that is not in `s`, and a deactivation of its authorities, written back. -/
theorem set_deact {s : SC} {t : S3} (hP : t.P = s.P)
    (hd : ∀ q, t.dead q = false → s.dead q = false)
    (hI : ∀ l, t.I l = .init → s.I l = .init) (hA : Deact s.A t.A) : Loses s (s.set t) :=
```

Sortie de `#check @Ern.ControlFlow.set_deact` :

```text
@set_deact : ∀ {s : SC} {t : S3},
  t.P = s.P →
    (∀ (q : Nat), t.dead q = false → s.dead q = false) →
      (∀ (l : Nat), t.I l = InitSt.init → s.I l = InitSt.init) → Deact s.A t.A → Loses s (s.set t)
```

Axiomes : `propext`.

**`derive_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 325 à 334. Texte source, preuve exclue :

```lean
/-- `derive` (Spec 1 §60): the created authority is held by a frame. -/
theorem derive_keeps {src : Nat} {region : List Nat} {m : Mode}
    (h : opStepC ks.toK (.derive src region m) c s (.ok s')) : Keeps s s' :=
```

Sortie de `#check @Ern.ControlFlow.derive_keeps` :

```text
@derive_keeps : ∀ {ks : KShared} {c : Nat} {s s' : SC} {src : Nat} {region : List Nat} {m : Mode},
  opStepC ks.toK (KernelOp.derive src region m) c s (Outcome3.ok s') → Keeps s s'
```

Axiomes : `propext`, `Quot.sound`.

**`split_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 336 à 346. Texte source, preuve exclue :

```lean
/-- `split` (Spec 1 §61): the created authorities are held by a frame. -/
theorem split_keeps {src : Nat} {rs : List (List Nat)}
    (h : opStepC ks.toK (.split src rs) c s (.ok s')) : Keeps s s' :=
```

Sortie de `#check @Ern.ControlFlow.split_keeps` :

```text
@split_keeps : ∀ {ks : KShared} {c : Nat} {s s' : SC} {src : Nat} {rs : List (List Nat)},
  opStepC ks.toK (KernelOp.split src rs) c s (Outcome3.ok s') → Keeps s s'
```

Axiomes : `propext`, `Quot.sound`.

**`read_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 348 à 354. Texte source, preuve exclue :

```lean
/-- `read` (Spec 1 §66): the state is kept. -/
theorem read_keeps {a : Nat} {ls : List Nat} (h : opStepC ks.toK (.read a ls) c s (.ok s')) :
    Keeps s s' :=
```

Sortie de `#check @Ern.ControlFlow.read_keeps` :

```text
@read_keeps : ∀ {ks : KShared} {c : Nat} {s s' : SC} {a : Nat} {ls : List Nat},
  opStepC ks.toK (KernelOp.read a ls) c s (Outcome3.ok s') → Keeps s s'
```

Axiomes : `propext`, `Quot.sound`.

**`pin_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 356 à 361. Texte source, preuve exclue :

```lean
/-- `pin` (Spec 1 §74): only the pinning obligations change. -/
theorem pin_keeps {p : Nat} (h : opStepC ks.toK (.pin p) c s (.ok s')) : Keeps s s' :=
```

Sortie de `#check @Ern.ControlFlow.pin_keeps` :

```text
@pin_keeps : ∀ {ks : KShared} {c : Nat} {s s' : SC} {p : Nat},
  opStepC ks.toK (KernelOp.pin p) c s (Outcome3.ok s') → Keeps s s'
```

Axiomes : `propext`, `Quot.sound`.

**`unpin_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 363 à 368. Texte source, preuve exclue :

```lean
/-- `unpin` (Spec 1 §75): only the pinning obligations change. -/
theorem unpin_keeps {o : Nat} (h : opStepC ks.toK (.unpin o) c s (.ok s')) : Keeps s s' :=
```

Sortie de `#check @Ern.ControlFlow.unpin_keeps` :

```text
@unpin_keeps : ∀ {ks : KShared} {c : Nat} {s s' : SC} {o : Nat},
  opStepC ks.toK (KernelOp.unpin o) c s (Outcome3.ok s') → Keeps s s'
```

Axiomes : `propext`, `Quot.sound`.

**`depend_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 370 à 375. Texte source, preuve exclue :

```lean
/-- `depend` (Spec 1 §64): only the anchors change. -/
theorem depend_keeps {q x : Nat} (h : opStepC ks.toK (.depend q x) c s (.ok s')) :
    Keeps s s' :=
```

Sortie de `#check @Ern.ControlFlow.depend_keeps` :

```text
@depend_keeps : ∀ {ks : KShared} {c : Nat} {s s' : SC} {q x : Nat},
  opStepC ks.toK (KernelOp.depend q x) c s (Outcome3.ok s') → Keeps s s'
```

Axiomes : `propext`, `Quot.sound`.

**`release_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 377 à 385. Texte source, preuve exclue :

```lean
/-- `release` (Spec 1 §62): a deactivation; the places, the death markers and the initialization
states are kept. -/
theorem release_loses {a : Nat} (h : opStepC ks.toK (.release a) c s (.ok s')) : Loses s s' :=
```

Sortie de `#check @Ern.ControlFlow.release_loses` :

```text
@release_loses : ∀ {ks : KShared} {c : Nat} {s s' : SC} {a : Nat},
  opStepC ks.toK (KernelOp.release a) c s (Outcome3.ok s') → Loses s s'
```

Axiomes : `propext`, `Quot.sound`.

**`storeEff_facts`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 387 à 394. Texte source, preuve exclue :

```lean
/-- Unfolding of the effect of `store` on a known authority (Spec 1 §65 `ok` effect). -/
theorem storeEff_facts {t : S3} {a p : Nat} {y : Authority} (hy : t.A[a]? = some y) :
    (storeEff t a p).P = t.P ∧ (storeEff t a p).dead = t.dead ∧
    (storeEff t a p).I = (fun l => if l = p then .init else t.I l) ∧
    (storeEff t a p).A = t.A.set a { y with holder := .place p } :=
```

Sortie de `#check @Ern.ControlFlow.storeEff_facts` :

```text
@storeEff_facts : ∀ {t : S3} {a p : Nat} {y : Authority},
  t.A[a]? = some y →
    (storeEff t a p).P = t.P ∧
      (storeEff t a p).dead = t.dead ∧
        ((storeEff t a p).I = fun l => if l = p then InitSt.init else t.I l) ∧
          (storeEff t a p).A =
            t.A.set a
              { mode := y.mode, origin := y.origin, footprint := y.footprint, holder := Holder.place p,
                active := y.active }
```

Axiomes : `propext`.

**`deact_cleanup`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 456 à 461. Texte source, preuve exclue :

```lean
/-- The release of the authorities whose holder died is a deactivation (Spec 1 §69, §70). -/
theorem deact_cleanup (t : S3) : Deact t.A (cleanup t).A :=
```

Sortie de `#check @Ern.ControlFlow.deact_cleanup` :

```text
deact_cleanup : ∀ (t : S3), Deact t.A (cleanup t).A
```

Axiomes : `propext`, `Quot.sound`.

**`endUse_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 463 à 479. Texte source, preuve exclue :

```lean
/-- `endUse` (Spec 1 §69): leaves become `Uninit`, storage dies, authorities are released. -/
theorem endUse_loses {p : Nat} (h : opStepC ks.toK (.endUse p) c s (.ok s')) : Loses s s' :=
```

Sortie de `#check @Ern.ControlFlow.endUse_loses` :

```text
@endUse_loses : ∀ {ks : KShared} {c : Nat} {s s' : SC} {p : Nat},
  opStepC ks.toK (KernelOp.endUse p) c s (Outcome3.ok s') → Loses s s'
```

Axiomes : `propext`, `Quot.sound`.

**`free_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 481 à 493. Texte source, preuve exclue :

```lean
/-- `free` (Spec 1 §70): storage dies, authorities are released. -/
theorem free_loses {p auth : Nat} (h : opStepC ks.toK (.free p auth) c s (.ok s')) :
    Loses s s' :=
```

Sortie de `#check @Ern.ControlFlow.free_loses` :

```text
@free_loses : ∀ {ks : KShared} {c : Nat} {s s' : SC} {p auth : Nat},
  opStepC ks.toK (KernelOp.free p auth) c s (Outcome3.ok s') → Loses s s'
```

Axiomes : `propext`, `Quot.sound`.

**`exitG_facts`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 495 à 507. Texte source, preuve exclue :

```lean
/-- An authority after a frame exit (Spec 1 §73 `ok` effect): the same holder, active only if it
was, derived only if it was. -/
theorem exitG_facts (v : S3) (F₀ : Frames) (a : Nat) (y : Authority) :
    (exitG v F₀ a y).holder = y.holder ∧
      ((exitG v F₀ a y).active = true → y.active = true) ∧
      ((exitG v F₀ a y).origin ≠ none → y.origin ≠ none) :=
```

Sortie de `#check @Ern.ControlFlow.exitG_facts` :

```text
exitG_facts : ∀ (v : S3) (F₀ : Frames) (a : Nat) (y : Authority),
  (exitG v F₀ a y).holder = y.holder ∧
    ((exitG v F₀ a y).active = true → y.active = true) ∧ ((exitG v F₀ a y).origin ≠ none → y.origin ≠ none)
```

Axiomes : `propext`, `Quot.sound`.

**`deact_exit`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 509 à 520. Texte source, preuve exclue :

```lean
/-- The authorities after a frame exit are a deactivation (Spec 1 §73 `ok` effect). -/
theorem deact_exit (v : S3) (F₀ : Frames) : Deact v.A (mapI (exitG v F₀) 0 v.A) :=
```

Sortie de `#check @Ern.ControlFlow.deact_exit` :

```text
deact_exit : ∀ (v : S3) (F₀ : Frames), Deact v.A (mapI (exitG v F₀) 0 v.A)
```

Axiomes : `propext`, `Quot.sound`.

**`exit_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 522 à 532. Texte source, preuve exclue :

```lean
/-- `exitFrame` (Spec 1 §73; C6): the frame is popped, authorities are released or reanchored;
the places, the death markers and the initialization states are kept. The frames are globally
unique (C3). -/
theorem exit_loses (hnd : s.frames.Nodup) (h : opStepC ks.toK .exit c s (.ok s')) :
    Loses s s' :=
```

Sortie de `#check @Ern.ControlFlow.exit_loses` :

```text
@exit_loses : ∀ {ks : KShared} {c : Nat} {s s' : SC},
  s.frames.Nodup → opStepC ks.toK KernelOp.exit c s (Outcome3.ok s') → Loses s s'
```

Axiomes : `propext`, `Quot.sound`.

**`leaf_usable_of`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 538 à 544. Texte source, preuve exclue :

```lean
/-- A leaf of a usable place is a usable leaf, on well-formed states (Spec 1 §40, §49.2; C2). -/
theorem leaf_usable_of {s : SC} {c l : Nat} (hwf : WF3 s.flat) (hcl : s.Live c)
    (h : LeafOfUsable (s.view c) l) : isLeaf s.P l ∧ s.flat.Usable l :=
```

Sortie de `#check @Ern.ControlFlow.leaf_usable_of` :

```text
@leaf_usable_of : ∀ {s : SC} {c l : Nat},
  WF3 s.flat → s.Live c → LeafOfUsable (s.view c) l → isLeaf s.P l ∧ s.flat.Usable l
```

Axiomes : `propext`, `Quot.sound`.

**`writeAcc_write`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 546 à 564. Texte source, preuve exclue :

```lean
/-- The effect of a write, written back, is the condition `WriteAcc`, for a request that writes
the leaves of the region, when these are usable leaves and those that are not `Atomic` hold no
stored authority (Spec 1 §67, §68 `ok` effects; B1.4.1.4). -/
theorem writeAcc_write {r : EReq} {o : EObs ks K r} {s : SC} {c : Nat} {ls : List Nat}
    (hw : ∀ l, r.written o l ≠ none ↔ l ∈ ls)
    (hu : ∀ l ∈ ls, isLeaf s.P l ∧ s.flat.Usable l)
    (hs : ∀ l ∈ ls, ¬ AtomicLeaf ks l → ¬ StoredAccess s l) :
    WriteAcc ks r o s (s.set (write3Eff (s.view c) ls)) :=
```

Sortie de `#check @Ern.ControlFlow.writeAcc_write` :

```text
@writeAcc_write : ∀ {ks : KShared} {K : TyContract} {r : EReq} {o : EObs ks K r} {s : SC} {c : Nat} {ls : List Nat},
  (∀ (l : Nat), r.written o l ≠ none ↔ l ∈ ls) →
    (∀ (l : Nat), l ∈ ls → isLeaf s.P l ∧ s.flat.Usable l) →
      (∀ (l : Nat), l ∈ ls → ¬AtomicLeaf ks l → ¬StoredAccess s l) → WriteAcc ks r o s (s.set (write3Eff (s.view c) ls))
```

Axiomes : `propext`, `Quot.sound`.

**`write_unique`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 566 à 569. Texte source, preuve exclue :

```lean
/-- A write keeps the uniqueness: the authorities are unchanged. -/
theorem write_unique {s : SC} {c : Nat} {ls : List Nat} (hu : StoredUnique s) :
    StoredUnique (s.set (write3Eff (s.view c) ls)) :=
```

Sortie de `#check @Ern.ControlFlow.write_unique` :

```text
@write_unique : ∀ {s : SC} {c : Nat} {ls : List Nat}, StoredUnique s → StoredUnique (s.set (write3Eff (s.view c) ls))
```

Axiomes : `propext`, `Quot.sound`.

**`write_set`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 575 à 581. Texte source, preuve exclue :

```lean
/-- The arrival state of an `ok` ordinary write (Spec 1 §67). -/
theorem write_set {a : Nat} {ls : List Nat} (h : opStepC ks.toK (.write a ls) c s (.ok s')) :
    s' = s.set (write3Eff (s.view c) ls) ∧ ∀ l ∈ ls, LeafOfUsable (s.view c) l :=
```

Sortie de `#check @Ern.ControlFlow.write_set` :

```text
@write_set : ∀ {ks : KShared} {c : Nat} {s s' : SC} {a : Nat} {ls : List Nat},
  opStepC ks.toK (KernelOp.write a ls) c s (Outcome3.ok s') →
    s' = s.set (write3Eff (s.view c) ls) ∧ ∀ (l : Nat), l ∈ ls → LeafOfUsable (s.view c) l
```

Axiomes : `propext`, `Quot.sound`.

**`writeShared_set`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 583 à 591. Texte source, preuve exclue :

```lean
/-- The arrival state of an `ok` `writeShared` (Spec 1 §68). -/
theorem writeShared_set {a : Nat} {ls : List Nat}
    (h : opStepC ks.toK (.writeShared a ls) c s (.ok s')) :
    s' = s.set (write3Eff (s.view c) ls) ∧ ∀ l ∈ ls, LeafOfUsable (s.view c) l :=
```

Sortie de `#check @Ern.ControlFlow.writeShared_set` :

```text
@writeShared_set : ∀ {ks : KShared} {c : Nat} {s s' : SC} {a : Nat} {ls : List Nat},
  opStepC ks.toK (KernelOp.writeShared a ls) c s (Outcome3.ok s') →
    s' = s.set (write3Eff (s.view c) ls) ∧ ∀ (l : Nat), l ∈ ls → LeafOfUsable (s.view c) l
```

Axiomes : `propext`, `Quot.sound`.

**`releaseEff_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 597 à 602. Texte source, preuve exclue :

```lean
/-- The effect of `release` on the view of a context, written back, loses at most (Spec 1 §62;
C17 effect). -/
theorem releaseEff_loses (s : SC) (c a : Nat) : Loses s (s.set (releaseEff (s.view c) a)) :=
```

Sortie de `#check @Ern.ControlFlow.releaseEff_loses` :

```text
releaseEff_loses : ∀ (s : SC) (c a : Nat), Loses s (s.set (releaseEff (s.view c) a))
```

Axiomes : `propext`, `Quot.sound`.

**`deriveSyncEff_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 604 à 608. Texte source, preuve exclue :

```lean
/-- The effect of `deriveSync` keeps the ingredients of the domain: the created authority is held
by a frame (C15 effect). -/
theorem deriveSyncEff_keeps (s : SC) (c g : Nat) : Keeps s (deriveSyncEff s c g) :=
```

Sortie de `#check @Ern.ControlFlow.deriveSyncEff_keeps` :

```text
deriveSyncEff_keeps : ∀ (s : SC) (c g : Nat), Keeps s (deriveSyncEff s c g)
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_kernel`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 614 à 618. Texte source, preuve exclue :

```lean
/-- The inherited operation of a kernel step (C2). -/
theorem lstep_kernel {c : Nat} {op : KernelOp} (h : LStep ks L (.kernel c op) st st') :
    opStepC ks.toK op c st.1 (.ok st'.1) :=
```

Sortie de `#check @Ern.ControlFlow.lstep_kernel` :

```text
@lstep_kernel : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c : Nat} {op : KernelOp},
  LStep ks L (Label.kernel c op) st st' → opStepC ks.toK op c st.fst (Outcome3.ok st'.fst)
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_writeShared`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 620 à 625. Texte source, preuve exclue :

```lean
/-- A concurrent `writeShared` step is an O11 step of the same context (C39). -/
theorem lstep_writeShared {c a : Nat} {region : List Nat} {ord : Option MemOrder}
    {kind : WriteKind} (h : LStep ks L (.writeShared c a region ord kind) st st') :
    opStepC ks.toK (.writeShared a region) c st.1 (.ok st'.1) :=
```

Sortie de `#check @Ern.ControlFlow.lstep_writeShared` :

```text
@lstep_writeShared : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c a : Nat} {region : List Nat}
  {ord : Option MemOrder} {kind : WriteKind},
  LStep ks L (Label.writeShared c a region ord kind) st st' →
    opStepC ks.toK (KernelOp.writeShared a region) c st.fst (Outcome3.ok st'.fst)
```

Axiomes : `propext`, `Quot.sound`.

**`join_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 627 à 631. Texte source, preuve exclue :

```lean
/-- `join` keeps the state (C8). -/
theorem join_keeps {c d : Nat} (h : LStep ks L (.join c d) st st') : Keeps st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.join_keeps` :

```text
@join_keeps : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c d : Nat},
  LStep ks L (Label.join c d) st st' → Keeps st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`readShared_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 633 à 637. Texte source, preuve exclue :

```lean
/-- `readShared` keeps the state (C37). -/
theorem readShared_keeps {c a l v : Nat} {ord : MemOrder}
    (h : LStep ks L (.readShared c a l ord v) st st') : Keeps st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.readShared_keeps` :

```text
@readShared_keeps : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c a l v : Nat} {ord : MemOrder},
  LStep ks L (Label.readShared c a l ord v) st st' → Keeps st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`terminate_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 639 à 654. Texte source, preuve exclue :

```lean
/-- `terminate` (C7; Spec 1 §73 effect): the initial frame is popped, authorities are released
or reanchored. The frames are globally unique (C3). -/
theorem terminate_loses {c : Nat} (hnd : st.1.frames.Nodup)
    (h : LStep ks L (.terminate c) st st') : Loses st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.terminate_loses` :

```text
@terminate_loses : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c : Nat},
  st.fst.frames.Nodup → LStep ks L (Label.terminate c) st st' → Loses st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`deriveSync_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 656 à 663. Texte source, preuve exclue :

```lean
/-- `deriveSync` (C15). -/
theorem deriveSync_keeps {c g : Nat} (h : LStep ks L (.deriveSync c g) st st') :
    Keeps st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.deriveSync_keeps` :

```text
@deriveSync_keeps : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c g : Nat},
  LStep ks L (Label.deriveSync c g) st st' → Keeps st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`newMutex_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 665 à 671. Texte source, preuve exclue :

```lean
/-- `newMutex` keeps the kernel state (C13 effect). -/
theorem newMutex_keeps {c g : Nat} (h : LStep ks L (.newMutex c g) st st') :
    Keeps st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.newMutex_keeps` :

```text
@newMutex_keeps : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c g : Nat},
  LStep ks L (Label.newMutex c g) st st' → Keeps st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`acquire_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 673 à 678. Texte source, preuve exclue :

```lean
/-- `acquire` (C16): the effect of `deriveSync`. -/
theorem acquire_keeps {c i : Nat} (h : LStep ks L (.acquire c i) st st') : Keeps st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.acquire_keeps` :

```text
@acquire_keeps : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c i : Nat},
  LStep ks L (Label.acquire c i) st st' → Keeps st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`unlock_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 680 à 685. Texte source, preuve exclue :

```lean
/-- `unlock` (C17): the effect of `release` on the recorded grant. -/
theorem unlock_loses {c i : Nat} (h : LStep ks L (.unlock c i) st st') : Loses st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.unlock_loses` :

```text
@unlock_loses : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c i : Nat},
  LStep ks L (Label.unlock c i) st st' → Loses st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`resetLock_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 687 à 693. Texte source, preuve exclue :

```lean
/-- `resetLock` keeps the kernel state (C18 effect). -/
theorem resetLock_keeps {c i : Nat} (h : LStep ks L (.resetLock c i) st st') :
    Keeps st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.resetLock_keeps` :

```text
@resetLock_keeps : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c i : Nat},
  LStep ks L (Label.resetLock c i) st st' → Keeps st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`newArena_keeps`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 695 à 703. Texte source, preuve exclue :

```lean
/-- `newArena` keeps the kernel state (Spec 1 §76 `ok` effect). -/
theorem newArena_keeps {c sto i : Nat} (h : LStep ks L (.newArena c sto i) st st') :
    Keeps st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.newArena_keeps` :

```text
@newArena_keeps : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c sto i : Nat},
  LStep ks L (Label.newArena c sto i) st st' → Keeps st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`issue_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 705 à 712. Texte source, preuve exclue :

```lean
/-- `issue` (Spec 1 §77): `split` of the internal authority, then `store` of the block into the
destination, which becomes `Init` and holds the block. -/
theorem issue_loses {c i dst : Nat} {region : List Nat}
    (h : LStep ks L (.issue c i region dst) st st') : Loses st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.issue_loses` :

```text
@issue_loses : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c i dst : Nat} {region : List Nat},
  LStep ks L (Label.issue c i region dst) st st' → Loses st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`reset_loses`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 714 à 740. Texte source, preuve exclue :

```lean
/-- `reset` (Spec 1 §78): `derive` of the internal authority, then `release` of the derived
authority. -/
theorem reset_loses {c i : Nat} (h : LStep ks L (.reset c i) st st') : Loses st.1 st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.reset_loses` :

```text
@reset_loses : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {c i : Nat},
  LStep ks L (Label.reset c i) st st' → Loses st.fst st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`ite_some_ne_none`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 876 à 879. Texte source, preuve exclue :

```lean
/-- A conditional with a content is not `none` exactly on its condition. -/
theorem ite_some_ne_none {p : Prop} [Decidable p] {x : Nat} :
    (if p then some x else none) ≠ none ↔ p :=
```

Sortie de `#check @Ern.ControlFlow.ite_some_ne_none` :

```text
@ite_some_ne_none : ∀ {p : Prop} [inst : Decidable p] {x : Nat}, (if p then some x else none) ≠ none ↔ p
```

Axiomes : `propext`.

**`vinv_of_write`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 887 à 899. Texte source, preuve exclue :

```lean
/-- A write that is not deferred preserves the domain invariant, when its step is the O11 effect
on the region it writes, the leaves of the region belong to usable places of a well-formed state,
and those that are not `Atomic` hold no stored authority. -/
theorem vinv_of_write {D : DeferredV} {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    {ls : List Nat} (h : EvalStep ks L K T D r c o st st') (hr : r.Deferred = false)
    (hs : st'.1.1 = st.1.1.set (write3Eff (st.1.1.view c) ls))
    (hl : ∀ l ∈ ls, LeafOfUsable (st.1.1.view c) l) (hcl : st.1.1.Live c)
    (hw : ∀ l, r.written o l ≠ none ↔ l ∈ ls) (hwf : WF3 st.1.1.flat)
    (hfree : ∀ l ∈ ls, ¬ AtomicLeaf ks l → ¬ StoredAccess st.1.1 l) (hv : VInv ks st.1.1 st.2) :
    VInv ks st'.1.1 st'.2 :=
```

Sortie de `#check @Ern.ControlFlow.vinv_of_write` :

```text
@vinv_of_write : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : EObs ks K r} {st st' : EState} {ls : List Nat},
  EvalStep ks L K T D r c o st st' →
    r.Deferred = false →
      st'.fst.fst = st.fst.fst.set (write3Eff (st.fst.fst.view c) ls) →
        (∀ (l : Nat), l ∈ ls → LeafOfUsable (st.fst.fst.view c) l) →
          st.fst.fst.Live c →
            (∀ (l : Nat), r.written o l ≠ none ↔ l ∈ ls) →
              WF3 st.fst.fst.flat →
                (∀ (l : Nat), l ∈ ls → ¬AtomicLeaf ks l → ¬StoredAccess st.fst.fst l) →
                  VInv ks st.fst.fst st.snd → VInv ks st'.fst.fst st'.snd
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_cas_failure`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 901 à 908. Texte source, preuve exclue :

```lean
/-- The inherited step of the failure branch of a compare-and-exchange keeps the state (C39). -/
theorem lstep_cas_failure {c a l v : Nat} {succ fail : MemOrder} {st st' : RefState}
    (h : LStep ks L (.cas c a l succ fail (.failure v)) st st') : st'.1 = st.1 :=
```

Sortie de `#check @Ern.ControlFlow.lstep_cas_failure` :

```text
@lstep_cas_failure : ∀ {ks : KShared} {L : MutexLayout} {c a l v : Nat} {succ fail : MemOrder} {st st' : RefState},
  LStep ks L (Label.cas c a l succ fail (CasBranch.failure v)) st st' → st'.fst = st.fst
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_cas_success`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 910 à 919. Texte source, preuve exclue :

```lean
/-- The inherited step of the success branch of a compare-and-exchange is an O11 step on the
leaf (C39). -/
theorem lstep_cas_success {c a l v : Nat} {succ fail : MemOrder} {st st' : RefState}
    (h : LStep ks L (.cas c a l succ fail (.success v)) st st') :
    opStepC ks.toK (.writeShared a [l]) c st.1 (.ok st'.1) :=
```

Sortie de `#check @Ern.ControlFlow.lstep_cas_success` :

```text
@lstep_cas_success : ∀ {ks : KShared} {L : MutexLayout} {c a l v : Nat} {succ fail : MemOrder} {st st' : RefState},
  LStep ks L (Label.cas c a l succ fail (CasBranch.success v)) st st' →
    opStepC ks.toK (KernelOp.writeShared a [l]) c st.fst (Outcome3.ok st'.fst)
```

Axiomes : `propext`, `Quot.sound`.

**`erun_inv`** — `formal/Ern/ControlFlow/StoreFamilies.lean`, lignes 1020 à 1030. Texte source, preuve exclue :

```lean
/-- A property of the state of the interface that every step of a class keeps holds at the end of
a run whose steps are in the class. Fragment: every interface, every result function, both
readings of the scope of a trap. -/
theorem erun_inv {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy}
    {Inv : I.State → Prop} {G : Config I → StepLabel I → Prop}
    (hstep : ∀ cfg l cfg', EStep P R cfg l cfg' → G cfg l → Inv cfg.st → Inv cfg'.st)
    {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)} (h : ERun P R pol cfg tr cfg')
    (hg : StepsAll G cfg tr) (h0 : Inv cfg.st) : Inv cfg'.st :=
```

Sortie de `#check @Ern.ControlFlow.erun_inv` :

```text
@erun_inv : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy} {Inv : I.State → Prop}
  {G : Config I → StepLabel I → Prop},
  (∀ (cfg : Config I) (l : StepLabel I) (cfg' : Config I), EStep P R cfg l cfg' → G cfg l → Inv cfg.st → Inv cfg'.st) →
    ∀ {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)},
      ERun P R pol cfg tr cfg' → StepsAll G cfg tr → Inv cfg.st → Inv cfg'.st
```

Axiomes : `propext`.

### `StoreRead.lean`

**`evalResultB_read`** — `formal/Ern/ControlFlow/StoreRead.lean`, lignes 30 à 34. Texte source, preuve exclue :

```lean
/-- The completed result of an ordinary read is the list `readValsB` (B1.4.1.3). -/
theorem evalResultB_read (a c : Nat) (ls : List Nat) (w : KWritten (.read a ls))
    (o : EObs ks K (.kernel (.read a ls) w)) (st st' : EState) :
    evalResultB ks L K T D (.kernel (.read a ls) w) c o st st' =
      .vals (readValsB ks K st.1.1 st.2 ls o) :=
```

Sortie de `#check @Ern.ControlFlow.evalResultB_read` :

```text
@evalResultB_read : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} (a c : Nat)
  (ls : List Nat) (w : KWritten (KernelOp.read a ls)) (o : EObs ks K (EReq.kernel (KernelOp.read a ls) w))
  (st st' : EState),
  evalResultB ks L K T D (EReq.kernel (KernelOp.read a ls) w) c o st st' =
    Res.vals (readValsB ks K st.fst.fst st.snd ls o)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `ValueCorr.lean`

**`opSteps_labels`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 54 à 65. Texte source, preuve exclue :

```lean
/-- The labels of the operation steps are the projection of the trace (B1.4.1.3). -/
theorem opSteps_labels (st : EState)
    (tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))) :
    (opSteps st tr).map (fun x => eLabel x.req x.ctx x.obs) = eprojLabels tr :=
```

Sortie de `#check @Ern.ControlFlow.opSteps_labels` :

```text
@opSteps_labels : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} (st : EState)
  (tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))),
  List.map (fun x => eLabel x.req x.ctx x.obs) (opSteps st tr) = eprojLabels tr
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`opSteps_chain`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 76 à 96. Texte source, preuve exclue :

```lean
/-- **B1.4.1.3**: the operation steps of a run with results form a chain from the state of its
first configuration. Fragment: every run, every result function, both readings of the scope of a
trap. -/
theorem opSteps_chain {P : RealParams (evalInterface ks L K T D)}
    {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T D)}
    {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg') : Chain L T D cfg.st (opSteps cfg.st tr) :=
```

Sortie de `#check @Ern.ControlFlow.opSteps_chain` :

```text
@opSteps_chain : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))},
  ERun P R pol cfg tr cfg' → Chain L T D cfg.st (opSteps cfg.st tr)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`chainEnd`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 98 à 101. Déclaration entière :

```lean
/-- The state a chain reaches. -/
def chainEnd (st : EState) : List (OpStep ks K) → EState
  | [] => st
  | x :: xs => chainEnd x.post xs
```

Sortie de `#check @Ern.ControlFlow.chainEnd` :

```text
@chainEnd : {ks : KShared} → {K : TyContract} → EState → List (OpStep ks K) → EState
```

**`Chain.split`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 103 à 116. Texte source, preuve exclue :

```lean
/-- A chain splits at each of its steps: the step starts in the state its prefix reaches. -/
theorem Chain.split {st : EState} {xs ys : List (OpStep ks K)} {x : OpStep ks K}
    (h : Chain L T D st (xs ++ x :: ys)) :
    x.pre = chainEnd st xs ∧ Chain L T D st xs ∧
      EvalStep ks L K T D x.req x.ctx x.obs x.pre x.post ∧ Chain L T D x.post ys :=
```

Sortie de `#check @Ern.ControlFlow.Chain.split` :

```text
@Chain.split : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {st : EState}
  {xs ys : List (OpStep ks K)} {x : OpStep ks K},
  Chain L T D st (xs ++ x :: ys) →
    x.pre = chainEnd st xs ∧
      Chain L T D st xs ∧ EvalStep ks L K T D x.req x.ctx x.obs x.pre x.post ∧ Chain L T D x.post ys
```

Axiomes : `propext`, `Quot.sound`.

**`readOn_of_valR`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 222 à 242. Texte source, preuve exclue :

```lean
/-- An event with a value read reads a unit (C31, C34.1). -/
theorem readOn_of_valR {e : E} {v : Nat} (h : G.valR e = some v) : ∃ u, G.ReadOn e u :=
```

Sortie de `#check @Ern.ControlFlow.readOn_of_valR` :

```text
@readOn_of_valR : ∀ {E U S : Type} {G : Graph E Nat U Nat S} {e : E} {v : Nat}, G.valR e = some v → ∃ u, G.ReadOn e u
```

Axiomes : `propext`.

**`not_writes_of_valW`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 244 à 264. Texte source, preuve exclue :

```lean
/-- An event that designates a unit and has no value written has no write component (C31). -/
theorem not_writes_of_valW {e : E} {u : U} (hu : G.unitOf e = some u) (h : G.valW e = none) :
    ¬ G.Writes e :=
```

Sortie de `#check @Ern.ControlFlow.not_writes_of_valW` :

```text
@not_writes_of_valW : ∀ {E U S : Type} {G : Graph E Nat U Nat S} {e : E} {u : U},
  G.unitOf e = some u → G.valW e = none → ¬G.Writes e
```

Axiomes : `propext`.

**`getElem?_split`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 356 à 361. Texte source, preuve exclue :

```lean
/-- An element of a list splits it at its index. -/
theorem getElem?_split {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    ∃ a b, l = a ++ x :: b ∧ a.length = i :=
```

Sortie de `#check @Ern.ControlFlow.getElem?_split` :

```text
@getElem?_split : ∀ {α : Type} {l : List α} {i : Nat} {x : α}, l[i]? = some x → ∃ a b, l = a ++ x :: b ∧ a.length = i
```

Axiomes : `propext`.

**`getElem?_append_cons`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 363 à 374. Texte source, preuve exclue :

```lean
/-- The element of index `a.length + n + 1` of `a ++ y :: r` is the element of index `n` of
`r`. -/
theorem getElem?_append_cons {α : Type} (a : List α) (y : α) (r : List α) (n : Nat) :
    (a ++ y :: r)[a.length + n + 1]? = r[n]? :=
```

Sortie de `#check @Ern.ControlFlow.getElem?_append_cons` :

```text
@getElem?_append_cons : ∀ {α : Type} (a : List α) (y : α) (r : List α) (n : Nat),
  (a ++ y :: r)[a.length + n + 1]? = r[n]?
```

Axiomes : `propext`.

**`getElem?_split_two`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 376 à 391. Texte source, preuve exclue :

```lean
/-- Two elements of a list split it in three. -/
theorem getElem?_split_two {α : Type} {l : List α} {k j : Nat} {y x : α} (hk : l[k]? = some y)
    (hj : l[j]? = some x) (hkj : k < j) :
    ∃ a mid b, l = a ++ y :: (mid ++ x :: b) ∧ a.length = k ∧
      ∀ z ∈ mid, ∃ m, k < m ∧ m < j ∧ l[m]? = some z :=
```

Sortie de `#check @Ern.ControlFlow.getElem?_split_two` :

```text
@getElem?_split_two : ∀ {α : Type} {l : List α} {k j : Nat} {y x : α},
  l[k]? = some y →
    l[j]? = some x →
      k < j →
        ∃ a mid b,
          l = a ++ y :: (mid ++ x :: b) ∧ a.length = k ∧ ∀ (z : α), z ∈ mid → ∃ m, k < m ∧ m < j ∧ l[m]? = some z
```

Axiomes : `propext`.

**`step_not_fixes`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 393 à 403. Texte source, preuve exclue :

```lean
/-- A step that does not fix the content of a leaf that is in the domain after it found the leaf
in the domain and keeps its content (B1.4.5). -/
theorem step_not_fixes {resid : Nat → Nat → Nat} {x : OpStep ks K}
    (h : EvalStep ks L K T (storeD ks resid) x.req x.ctx x.obs x.pre x.post) {l : Nat}
    (hn : ¬ x.Fixes ks l) (hd' : VDom ks x.post.1.1 l) :
    VDom ks x.pre.1.1 l ∧ x.post.2 l = x.pre.2 l :=
```

Sortie de `#check @Ern.ControlFlow.step_not_fixes` :

```text
@step_not_fixes : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {resid : Nat → Nat → Nat}
  {x : OpStep ks K},
  EvalStep ks L K T (storeD ks resid) x.req x.ctx x.obs x.pre x.post →
    ∀ {l : Nat}, ¬OpStep.Fixes ks x l → VDom ks x.post.fst.fst l → VDom ks x.pre.fst.fst l ∧ x.post.snd l = x.pre.snd l
```

Axiomes : `propext`, `Quot.sound`.

**`chain_kept`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 405 à 416. Texte source, preuve exclue :

```lean
/-- Along a chain none of whose steps fixes the content of a leaf that is in the domain at its
end, the leaf is in the domain at its start and its content is unchanged (B1.4.5). -/
theorem chain_kept {resid : Nat → Nat → Nat} {st : EState} {xs : List (OpStep ks K)}
    (h : Chain L T (storeD ks resid) st xs) {l : Nat} (hn : ∀ z ∈ xs, ¬ z.Fixes ks l)
    (hd : VDom ks (chainEnd st xs).1.1 l) :
    VDom ks st.1.1 l ∧ (chainEnd st xs).2 l = st.2 l :=
```

Sortie de `#check @Ern.ControlFlow.chain_kept` :

```text
@chain_kept : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {resid : Nat → Nat → Nat}
  {st : EState} {xs : List (OpStep ks K)},
  Chain L T (storeD ks resid) st xs →
    ∀ {l : Nat},
      (∀ (z : OpStep ks K), z ∈ xs → ¬OpStep.Fixes ks z l) →
        VDom ks (chainEnd st xs).fst.fst l → VDom ks st.fst.fst l ∧ (chainEnd st xs).snd l = st.snd l
```

Axiomes : `propext`, `Quot.sound`.

**`Chain.step_at`** — `formal/Ern/ControlFlow/ValueCorr.lean`, lignes 418 à 423. Texte source, preuve exclue :

```lean
/-- The step of index `i` of a chain is a step of the instance. -/
theorem Chain.step_at {st : EState} {xs : List (OpStep ks K)} (h : Chain L T D st xs) {i : Nat}
    {x : OpStep ks K} (hx : xs[i]? = some x) :
    EvalStep ks L K T D x.req x.ctx x.obs x.pre x.post :=
```

Sortie de `#check @Ern.ControlFlow.Chain.step_at` :

```text
@Chain.step_at : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {st : EState}
  {xs : List (OpStep ks K)},
  Chain L T D st xs →
    ∀ {i : Nat} {x : OpStep ks K}, xs[i]? = some x → EvalStep ks L K T D x.req x.ctx x.obs x.pre x.post
```

Axiomes : `propext`, `Quot.sound`.

### `Propagation.lean`

**`written_phi`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 60 à 95. Texte source, preuve exclue :

```lean
/-- Every content that the step of a request writes satisfies `Φ`, when the request satisfies
`EReq.WritesOK` and the observations of the step satisfy `Φ` (C39; B1.4.7). -/
theorem written_phi {Φ : Nat → Nat → Prop} {r : EReq} {o : EObs ks K r} (hw : r.WritesOK Φ)
    (ho : ∀ l v, r.obsAt o l = some v → Φ l v) (l w : Nat) (h : r.written o l = some w) :
    Φ l w :=
```

Sortie de `#check @Ern.ControlFlow.written_phi` :

```text
@written_phi : ∀ {ks : KShared} {K : TyContract} {Φ : Nat → Nat → Prop} {r : EReq} {o : EObs ks K r},
  EReq.WritesOK Φ r → (∀ (l v : Nat), r.obsAt o l = some v → Φ l v) → ∀ (l w : Nat), r.written o l = some w → Φ l w
```

Axiomes : `propext`, `Quot.sound`.

**`deferred_written`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 97 à 105. Texte source, preuve exclue :

```lean
/-- A deferred request writes no content by itself (B1.4.5). -/
theorem deferred_written {r : EReq} (o : EObs ks K r) (hr : r.Deferred = true) (l : Nat) :
    r.written o l = none :=
```

Sortie de `#check @Ern.ControlFlow.deferred_written` :

```text
@deferred_written : ∀ {ks : KShared} {K : TyContract} {r : EReq} (o : EObs ks K r),
  r.Deferred = true → ∀ (l : Nat), r.written o l = none
```

Axiomes : `propext`, `Quot.sound`.

**`mem_unitLeaves`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 208 à 211. Texte source, preuve exclue :

```lean
/-- A leaf of a region that is `Atomic` of nonzero size is one of its unit leaves. -/
theorem mem_unitLeaves {ls : List Nat} {l : Nat} (hl : l ∈ ls) (hat : AtomicLeaf ks l)
    (hnz : ¬ ZeroAtomic ks l) : l ∈ unitLeaves ks ls :=
```

Sortie de `#check @Ern.ControlFlow.mem_unitLeaves` :

```text
@mem_unitLeaves : ∀ {ks : KShared} {ls : List Nat} {l : Nat},
  l ∈ ls → AtomicLeaf ks l → ¬ZeroAtomic ks l → l ∈ unitLeaves ks ls
```

Axiomes : `propext`, `Quot.sound`.

**`classify_units`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 213 à 279. Texte source, preuve exclue :

```lean
/-- The classified accesses of the label of a request, on an `Atomic` leaf of nonzero size, are
on the unit leaves of the request, for a request that is not an operation of the reference mutex
(C36–C39). -/
theorem classify_units {R₀ : CtlOrders} {st : RefState} {r : EReq} {c : Nat} {o : EObs ks K r}
    {acc : List LeafAccess} {a : LeafAccess}
    (hc : classify ks L R₀ st (eLabel r c o) = some acc) (ha : a ∈ acc) (hnc : NoCtl r)
    (hat : AtomicLeaf ks a.leaf) (hnz : ¬ ZeroAtomic ks a.leaf) : a.leaf ∈ r.units ks :=
```

Sortie de `#check @Ern.ControlFlow.classify_units` :

```text
@classify_units : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {R₀ : CtlOrders} {st : RefState} {r : EReq}
  {c : Nat} {o : EObs ks K r} {acc : List LeafAccess} {a : LeafAccess},
  classify ks L R₀ st (eLabel r c o) = some acc →
    a ∈ acc → NoCtl r → AtomicLeaf ks a.leaf → ¬ZeroAtomic ks a.leaf → a.leaf ∈ EReq.units ks r
```

Axiomes : `propext`, `Quot.sound`.

**`units_eq_of_mem`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 281 à 291. Texte source, preuve exclue :

```lean
/-- A request with at most one unit leaf, one of which is `l`, has exactly `l`. -/
theorem units_eq_of_mem {r : EReq} {l : Nat} (h1 : OneUnit ks r) (hm : l ∈ r.units ks) :
    r.units ks = [l] :=
```

Sortie de `#check @Ern.ControlFlow.units_eq_of_mem` :

```text
@units_eq_of_mem : ∀ {ks : KShared} {r : EReq} {l : Nat}, OneUnit ks r → l ∈ EReq.units ks r → EReq.units ks r = [l]
```

Axiomes : `propext`, `Quot.sound`.

**`labels_getElem`** — `formal/Ern/ControlFlow/Propagation.lean`, lignes 293 à 299. Texte source, preuve exclue :

```lean
/-- The label of index `i` of the labels of a list of operation steps. -/
theorem labels_getElem {steps : List (OpStep ks K)} {i : Nat} {y : OpStep ks K}
    (hy : steps[i]? = some y) :
    ∃ h : i < (steps.map fun x => eLabel x.req x.ctx x.obs).length,
      (steps.map fun x => eLabel x.req x.ctx x.obs)[i] = eLabel y.req y.ctx y.obs :=
```

Sortie de `#check @Ern.ControlFlow.labels_getElem` :

```text
@labels_getElem : ∀ {ks : KShared} {K : TyContract} {steps : List (OpStep ks K)} {i : Nat} {y : OpStep ks K},
  steps[i]? = some y → ∃ h, (List.map (fun x => eLabel x.req x.ctx x.obs) steps)[i] = eLabel y.req y.ctx y.obs
```

Axiomes : `propext`.

### `Reorder.lean`

**`Reord.refl`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 46 à 49. Texte source, preuve exclue :

```lean
/-- A list is a reordering of itself. -/
theorem Reord.refl (dep : α → α → Prop) : ∀ l : List α, Reord dep l l
```

Sortie de `#check @Ern.ControlFlow.Reord.refl` :

```text
@Reord.refl : ∀ {α : Type} (dep : α → α → Prop) (l : List α), Reord dep l l
```

Axiomes : aucun.

**`Reord.swap`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 51 à 59. Texte source, preuve exclue :

```lean
/-- The exchange of two adjacent independent steps is a reordering. -/
theorem Reord.swap {dep : α → α → Prop} (xs : List α) {a b : α} (ys : List α)
    (h : ¬ dep a b) : Reord dep (xs ++ a :: b :: ys) (xs ++ b :: a :: ys) :=
```

Sortie de `#check @Ern.ControlFlow.Reord.swap` :

```text
@Reord.swap : ∀ {α : Type} {dep : α → α → Prop} (xs : List α) {a b : α} (ys : List α),
  ¬dep a b → Reord dep (xs ++ a :: b :: ys) (xs ++ b :: a :: ys)
```

Axiomes : `propext`.

**`run_pull`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 61 à 76. Texte source, preuve exclue :

```lean
/-- A step that depends on none of the steps before it moves to the front of an execution. -/
theorem run_pull {step : σ → α → σ → Prop} {dep : α → α → Prop}
    (hcomm : ∀ s a b s₁ s₂, ¬ dep a b → step s a s₁ → step s₁ b s₂ →
      ∃ s', step s b s' ∧ step s' a s₂) :
    ∀ (xs : List α) {ys : List α} {a : α} {s s' : σ}, (∀ x ∈ xs, ¬ dep x a) →
      LRunOf step s (xs ++ a :: ys) s' → ∃ s₁, step s a s₁ ∧ LRunOf step s₁ (xs ++ ys) s'
```

Sortie de `#check @Ern.ControlFlow.run_pull` :

```text
@run_pull : ∀ {σ α : Type} {step : σ → α → σ → Prop} {dep : α → α → Prop},
  (∀ (s : σ) (a b : α) (s₁ s₂ : σ), ¬dep a b → step s a s₁ → step s₁ b s₂ → ∃ s', step s b s' ∧ step s' a s₂) →
    ∀ (xs : List α) {ys : List α} {a : α} {s s' : σ},
      (∀ (x : α), x ∈ xs → ¬dep x a) →
        LRunOf step s (xs ++ a :: ys) s' → ∃ s₁, step s a s₁ ∧ LRunOf step s₁ (xs ++ ys) s'
```

Axiomes : aucun.

**`setT_comm`** — `formal/Ern/ControlFlow/Reorder.lean`, lignes 135 à 145. Texte source, preuve exclue :

```lean
/-- The tables of control states with two distinct contexts replaced, in either order. -/
theorem setT_comm {I : OpInterface} {c d : Nat} (hne : c ≠ d) (t u : Thread I) :
    ∀ l : List (Nat × Thread I), setT c t (setT d u l) = setT d u (setT c t l)
```

Sortie de `#check @Ern.ControlFlow.setT_comm` :

```text
@setT_comm : ∀ {I : OpInterface} {c d : Nat},
  c ≠ d → ∀ (t u : Thread I) (l : List (Nat × Thread I)), setT c t (setT d u l) = setT d u (setT c t l)
```

Axiomes : `propext`.

### `EvalSoundness.lean`

**`writes_of_valW`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 95 à 106. Texte source, preuve exclue :

```lean
/-- An event with a value written writes (C31). -/
theorem writes_of_valW {e : E} {v : Nat} (h : G.valW e = some v) : G.Writes e :=
```

Sortie de `#check @Ern.ControlFlow.writes_of_valW` :

```text
@writes_of_valW : ∀ {E U S : Type} {G : Graph E Nat U Nat S} {e : E} {v : Nat}, G.valW e = some v → G.Writes e
```

Axiomes : `propext`.

**`EReq.isUpdate`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 108 à 112. Déclaration entière :

```lean
/-- The request reads and writes one unit in one step: an RMW or a CAS (C39). -/
def EReq.isUpdate : EReq → Bool
  | .rmw _ _ _ _ => true
  | .cas _ _ _ _ _ _ => true
  | _ => false
```

Sortie de `#check @Ern.ControlFlow.EReq.isUpdate` :

```text
EReq.isUpdate : EReq → Bool
```

**`obs_or_written_none`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 114 à 125. Texte source, preuve exclue :

```lean
/-- A request that is neither an RMW nor a CAS does not both observe and write a leaf. -/
theorem obs_or_written_none {r : EReq} (o : EObs ks K r) (h : r.isUpdate = false) (l : Nat) :
    r.obsAt o l = none ∨ r.written o l = none :=
```

Sortie de `#check @Ern.ControlFlow.obs_or_written_none` :

```text
@obs_or_written_none : ∀ {ks : KShared} {K : TyContract} {r : EReq} (o : EObs ks K r),
  r.isUpdate = false → ∀ (l : Nat), r.obsAt o l = none ∨ r.written o l = none
```

Axiomes : `propext`, `Quot.sound`.

**`unit_event_components`** — `formal/Ern/ControlFlow/EvalSoundness.lean`, lignes 127 à 157. Texte source, preuve exclue :

```lean
/-- The event of a step that designates a unit has a read or a write component (C31). Under the
correspondence of values, it has a read component when the step writes nothing on the leaf, and a
write component when the step observes nothing on it. -/
theorem unit_event_components {x : OpStep ks K} {e : E} {l : Nat} {u : U}
    (hv : (∀ v, G.valR e = some v → x.req.obsAt x.obs l = some v) ∧
      (∀ v, G.valW e = some v → x.req.written x.obs l = some v))
    (hu : G.unitOf e = some u) :
    (x.req.written x.obs l = none → ∃ v', G.valR e = some v') ∧
    (x.req.obsAt x.obs l = none → ∃ v', G.valW e = some v') :=
```

Sortie de `#check @Ern.ControlFlow.unit_event_components` :

```text
@unit_event_components : ∀ {ks : KShared} {K : TyContract} {E U S : Type} {G : Graph E Nat U Nat S} {x : OpStep ks K}
  {e : E} {l : Nat} {u : U},
  ((∀ (v : Nat), G.valR e = some v → x.req.obsAt x.obs l = some v) ∧
      ∀ (v : Nat), G.valW e = some v → x.req.written x.obs l = some v) →
    G.unitOf e = some u →
      (x.req.written x.obs l = none → ∃ v', G.valR e = some v') ∧
        (x.req.obsAt x.obs l = none → ∃ v', G.valW e = some v')
```

Axiomes : `propext`, `Quot.sound`.

### `RawImage.lean`

**`eLabel_typed`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 55 à 59. Texte source, preuve exclue :

```lean
/-- The typed observation projects onto the same label of the reference (B1.4.1.3). -/
theorem eLabel_typed (c : Nat) : eLabel r c (EObs.typed r o h) = eLabel r c o :=
```

Sortie de `#check @Ern.ControlFlow.eLabel_typed` :

```text
@eLabel_typed : ∀ {ks : KShared} {K : TyContract} {r : EReq} {o : EObs ks (rawK K) r}
  {h : ∀ (l v : Nat), r.obsAt o l = some v → K.Valid (K.tyOf l) v} (c : Nat),
  eLabel r c (EObs.typed r o h) = eLabel r c o
```

Axiomes : `propext`, `Quot.sound`.

**`obsAt_typed`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 61 à 65. Texte source, preuve exclue :

```lean
/-- The typed observation has the same components. -/
theorem obsAt_typed (l : Nat) : r.obsAt (EObs.typed r o h) l = r.obsAt o l :=
```

Sortie de `#check @Ern.ControlFlow.obsAt_typed` :

```text
@obsAt_typed : ∀ {ks : KShared} {K : TyContract} {r : EReq} {o : EObs ks (rawK K) r}
  {h : ∀ (l v : Nat), r.obsAt o l = some v → K.Valid (K.tyOf l) v} (l : Nat), r.obsAt (EObs.typed r o h) l = r.obsAt o l
```

Axiomes : `propext`, `Quot.sound`.

**`written_typed`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 67 à 71. Texte source, preuve exclue :

```lean
/-- The step writes the same contents under the typed observation (C39). -/
theorem written_typed (l : Nat) : r.written (EObs.typed r o h) l = r.written o l :=
```

Sortie de `#check @Ern.ControlFlow.written_typed` :

```text
@written_typed : ∀ {ks : KShared} {K : TyContract} {r : EReq} {o : EObs ks (rawK K) r}
  {h : ∀ (l v : Nat), r.obsAt o l = some v → K.Valid (K.tyOf l) v} (l : Nat),
  r.written (EObs.typed r o h) l = r.written o l
```

Axiomes : `propext`, `Quot.sound`.

**`updateV_typed`** — `formal/Ern/ControlFlow/RawImage.lean`, lignes 73 à 78. Texte source, preuve exclue :

```lean
/-- The update of the logical store is the same under the typed observation (B1.4.5). -/
theorem updateV_typed (D : DeferredV) (c : Nat) (s s' : RefState) (V : VStore) :
    updateV ks D r c (EObs.typed r o h) s s' V = updateV ks D r c o s s' V :=
```

Sortie de `#check @Ern.ControlFlow.updateV_typed` :

```text
@updateV_typed : ∀ {ks : KShared} {K : TyContract} {r : EReq} {o : EObs ks (rawK K) r}
  {h : ∀ (l v : Nat), r.obsAt o l = some v → K.Valid (K.tyOf l) v} (D : DeferredV) (c : Nat) (s s' : RefState)
  (V : VStore), updateV ks D r c (EObs.typed r o h) s s' V = updateV ks D r c o s s' V
```

Axiomes : `propext`, `Quot.sound`.

### `StoreWitnessBase.lean` (théorèmes ; source complet en section 8)

**`bPreExec`** — `formal/Ern/ControlFlow/StoreWitnessBase.lean`, lignes 78 à 84 ; source en section 8. Sortie de `#check @Ern.ControlFlow.bPreExec` :

```text
@bPreExec : ∀ {T : TypeContracts} {D : DeferredV} {V₀ : VStore} {p : Prog (bI T D)} {ms : List (Move (bI T D))}
  {pol : TrapPolicy},
  bOk T D V₀ p ms pol = true →
    EPreExec (noRealFail (bI T D)) (evalResultB kAtomic mutexLayout bK T D) pol atomicStatics V₀ p
      (bTrace T D V₀ p ms pol) (bFinal T D V₀ p ms pol)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`vinv_of_seven`** — `formal/Ern/ControlFlow/StoreWitnessBase.lean`, lignes 86 à 98 ; source en section 8. Sortie de `#check @Ern.ControlFlow.vinv_of_seven` :

```text
@vinv_of_seven : ∀ {s : SC} {V : VStore},
  s.P.length = 7 →
    (∀ (l : Nat), l < 7 → ((V l).isSome = true ↔ VDom kAtomic s l)) →
      (∀ (l : Nat), 7 ≤ l → V l = none) → VInv kAtomic s V
```

Axiomes : `propext`.

### `StoreWitnesses.lean` (théorèmes ; source complet en section 8)

**`storedUnique_of_roots`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 21 à 26 ; source en section 8. Sortie de `#check @Ern.ControlFlow.storedUnique_of_roots` :

```text
@storedUnique_of_roots : ∀ {s : SC}, (∀ (y : Authority), y ∈ s.A → y.origin = none) → StoredUnique s
```

Axiomes : `propext`.

**`witness_store_init`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 57 à 81 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_store_init` :

```text
witness_store_init : VInv kAtomic v0 bV1 ∧
  VValid bK bV1 ∧
    StoredUnique v0 ∧
      ∀ (T : TypeContracts) (D : DeferredV) (p : Prog (bI T D)), (bInit T D bV1 p).st = ((v0, [], []), bV1)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_place_root`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 121 à 141 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_place_root` :

```text
witness_place_root : ∀ (pol : TrapPolicy),
  bRuns bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol ∧
    OptP (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.fst.fst.A[1]?
        (fun y => y.active = true ∧ y.origin = none ∧ y.holder = Holder.place 5) False ∧
      ¬StoredAccess (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.fst.fst 5 ∧
        VDom kAtomic (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.fst.fst 5 ∧
          (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.snd 5 = some 1 ∧
            (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).envAt 0 1 = some 1 ∧
              VDom kAtomic (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.fst.fst 7 ∧
                (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.snd 7 = some 9 ∧
                  (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).envAt 0 0 = some 9 ∧
                    VDom kAtomic (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.fst.fst 4 ∧
                      (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).st.snd 4 = some 1 ∧
                        (bAfter bT (bD 0) bV1 (WRoot.prog bT (bD 0)) 13 pol).envAt 0 2 = some 1
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_store_leaf`** — `formal/Ern/ControlFlow/StoreWitnesses.lean`, lignes 263 à 287 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_store_leaf` :

```text
witness_store_leaf : ∀ (pol : TrapPolicy),
  bRuns bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol ∧
    VDom kAtomic (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 7 pol).st.fst.fst 5 ∧
      (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 7 pol).st.snd 5 = some 1 ∧
        StoredBy (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 8 pol).st.fst.fst 5 2 ∧
          ¬VDom kAtomic (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 8 pol).st.fst.fst 5 ∧
            (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 8 pol).st.snd 5 = none ∧
              (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol).envAt 0 0 = some 2 ∧
                (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol).front? 0 =
                    some (EReq.kernel (KernelOp.store 1 5) ()) ∧
                  (bI bT (bD 0)).reject (EReq.kernel (KernelOp.store 1 5) ()) 0 ()
                      (bAfter bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 12 pol).st ∧
                    ¬bRuns bT (bD 0) bV1 (WStoreLeaf.prog bT (bD 0)) 13 pol
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `GraphWitnessBase.lean` (théorèmes ; source complet en section 8)

**`gPreExec`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 80 à 86 ; source en section 8. Sortie de `#check @Ern.ControlFlow.gPreExec` :

```text
@gPreExec : ∀ {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore} {p : Prog (gI ty T D)}
  {ms : List (Move (gI ty T D))} {pol : TrapPolicy},
  gOk ty T D V₀ p ms pol = true →
    EPreExec (noRealFail (gI ty T D)) (evalResultB kAtomic mutexLayout (gK ty) T D) pol atomicStatics V₀ p
      (gTrace ty T D V₀ p ms pol) (gFinal ty T D V₀ p ms pol)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`vcStep_sound`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 106 à 118 ; source en section 8. Sortie de `#check @Ern.ControlFlow.vcStep_sound` :

```text
@vcStep_sound : ∀ {ks : KShared} {K : TyContract} {x : OpStep ks K} {vr vw : Option Nat},
  vcStep ks x vr vw = true →
    ∀ {l : Nat},
      EReq.units ks x.req = [l] →
        (∀ (v : Nat), vr = some v → x.req.obsAt x.obs l = some v) ∧
          ∀ (v : Nat), vw = some v → x.req.written x.obs l = some v
```

Axiomes : `propext`, `Quot.sound`.

**`valueCorr_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 128 à 135 ; source en section 8. Sortie de `#check @Ern.ControlFlow.valueCorr_of_check` :

```text
@valueCorr_of_check : ∀ {ks : KShared} {K : TyContract} {n : Nat} {U S : Type} {steps : List (OpStep ks K)}
  {G : Graph (Fin n) Nat U Nat S} {ρ : StepEvents (Fin n)}, valueCorrB ks steps G ρ = true → ValueCorr ks steps G ρ
```

Axiomes : `propext`, `Quot.sound`.

**`covered_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 146 à 160 ; source en section 8. Sortie de `#check @Ern.ControlFlow.covered_of_check` :

```text
@covered_of_check : ∀ {ks : KShared} {K : TyContract} {n : Nat} {U S : Type} {steps : List (OpStep ks K)}
  {G : Graph (Fin n) Nat U Nat S} {ρ : StepEvents (Fin n)} {init : Fin n → Bool},
  coveredB steps G ρ init = true → StepCovered ks steps G ρ init
```

Axiomes : `propext`, `Quot.sound`.

**`obsWrite_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 178 à 211 ; source en section 8. Sortie de `#check @Ern.ControlFlow.obsWrite_of_check` :

```text
@obsWrite_of_check : ∀ {ks : KShared} {K : TyContract} {n : Nat} {U S : Type} {steps : List (OpStep ks K)}
  {G : Graph (Fin n) Nat U Nat S} {ρ : StepEvents (Fin n)},
  obsWriteB ks steps G ρ = true → ObsCovered ks steps G ρ ∧ WriteCovered ks steps G ρ
```

Axiomes : `propext`, `Quot.sound`.

**`obsCovered_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 224 à 242 ; source en section 8. Sortie de `#check @Ern.ControlFlow.obsCovered_of_check` :

```text
@obsCovered_of_check : ∀ {ks : KShared} {K : TyContract} {n : Nat} {U S : Type} {steps : List (OpStep ks K)}
  {G : Graph (Fin n) Nat U Nat S} {ρ : StepEvents (Fin n)}, obsCoveredB ks steps G ρ = true → ObsCovered ks steps G ρ
```

Axiomes : `propext`, `Quot.sound`.

**`vcStep_complete`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 252 à 268 ; source en section 8. Sortie de `#check @Ern.ControlFlow.vcStep_complete` :

```text
@vcStep_complete : ∀ {ks : KShared} {K : TyContract} {x : OpStep ks K} {vr vw : Option Nat},
  (∀ (l : Nat),
      EReq.units ks x.req = [l] →
        (∀ (v : Nat), vr = some v → x.req.obsAt x.obs l = some v) ∧
          ∀ (v : Nat), vw = some v → x.req.written x.obs l = some v) →
    vcStep ks x vr vw = true
```

Axiomes : `propext`, `Quot.sound`.

**`valueCorr_check_complete`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 270 à 280 ; source en section 8. Sortie de `#check @Ern.ControlFlow.valueCorr_check_complete` :

```text
@valueCorr_check_complete : ∀ {ks : KShared} {K : TyContract} {n : Nat} {U S : Type} {steps : List (OpStep ks K)}
  {G : Graph (Fin n) Nat U Nat S} {ρ : StepEvents (Fin n)}, ValueCorr ks steps G ρ → valueCorrB ks steps G ρ = true
```

Axiomes : `propext`, `Quot.sound`.

**`readsV_cases`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 303 à 314 ; source en section 8. Sortie de `#check @Ern.ControlFlow.readsV_cases` :

```text
@readsV_cases : ∀ {ks : KShared} {K : TyContract} {x : OpStep ks K} {l : Nat},
  OpStep.ReadsV ks x l → (∃ ls, x.req.readRegion = some ls ∧ l ∈ ls) ∨ x.req.isXfer = true
```

Axiomes : `propext`, `Quot.sound`.

**`readsV_of_region`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 316 à 329 ; source en section 8. Sortie de `#check @Ern.ControlFlow.readsV_of_region` :

```text
@readsV_of_region : ∀ {ks : KShared} {K : TyContract} {x : OpStep ks K} {l : Nat} {ls : List Nat},
  x.req.readRegion = some ls → l ∈ ls → VDom ks x.pre.fst.fst l → OpStep.ReadsV ks x l
```

Axiomes : `propext`, `Quot.sound`.

**`lastFix_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 337 à 351 ; source en section 8. Sortie de `#check @Ern.ControlFlow.lastFix_of_check` :

```text
@lastFix_of_check : ∀ {ks : KShared} {K : TyContract} {steps : List (OpStep ks K)} {l k j : Nat},
  k < j →
    fixesAt ks steps l k = true → (∀ (m : Nat), m < j → k < m → fixesAt ks steps l m = false) → LastFix ks steps l k j
```

Axiomes : `propext`, `Quot.sound`.

**`obsAt_mem`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 371 à 394 ; source en section 8. Sortie de `#check @Ern.ControlFlow.obsAt_mem` :

```text
@obsAt_mem : ∀ {ks : KShared} {K : TyContract} {r : EReq} {o : EObs ks K r} {l v : Nat},
  r.obsAt o l = some v → l ∈ r.obsLeaves
```

Axiomes : `propext`, `Quot.sound`.

**`priorWrite_iff`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 411 à 442 ; source en section 8. Sortie de `#check @Ern.ControlFlow.priorWrite_iff` :

```text
@priorWrite_iff : ∀ {ks : KShared} {K : TyContract} {steps : List (OpStep ks K)},
  priorWriteB steps = true ↔ EPriorWrite steps
```

Axiomes : `propext`, `Quot.sound`.

**`writesOK_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 456 à 468 ; source en section 8. Sortie de `#check @Ern.ControlFlow.writesOK_of_check` :

```text
@writesOK_of_check : ∀ {Φ : Nat → Nat → Prop} [inst : (l v : Nat) → Decidable (Φ l v)] {r : EReq},
  EReq.writesOKB Φ r = true → EReq.WritesOK Φ r
```

Axiomes : `propext`, `Quot.sound`.

**`readRegion_eq`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 470 à 478 ; source en section 8. Sortie de `#check @Ern.ControlFlow.readRegion_eq` :

```text
@readRegion_eq : ∀ {r : EReq} {ls : List Nat}, r.readRegion = some ls → ∃ a w, r = EReq.kernel (KernelOp.read a ls) w
```

Axiomes : `propext`.

**`written_mem`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 495 à 522 ; source en section 8. Sortie de `#check @Ern.ControlFlow.written_mem` :

```text
@written_mem : ∀ {ks : KShared} {K : TyContract} {r : EReq} {o : EObs ks K r} {l w : Nat},
  r.written o l = some w → l ∈ r.wrLeaves
```

Axiomes : `propext`, `Quot.sound`.

**`storeInDom_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 532 à 573 ; source en section 8. Sortie de `#check @Ern.ControlFlow.storeInDom_of_check` :

```text
@storeInDom_of_check : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {N : Nat}
  {resid : Nat → Nat → Nat} {st₀ : EState} {steps : List (OpStep ks K)},
  Chain L T (storeD ks resid) st₀ steps →
    (∀ (l : Nat), N ≤ l → st₀.snd l = none) → storeDomB ks N steps = true → StoreInDom ks steps
```

Axiomes : `propext`, `Quot.sound`.

**`xferSource_none`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 575 à 581 ; source en section 8. Sortie de `#check @Ern.ControlFlow.xferSource_none` :

```text
@xferSource_none : ∀ {r : EReq}, r.isXfer = false → ∀ (s s' : RefState) (l : Nat), xferSource r s s' l = none
```

Axiomes : `propext`, `Quot.sound`.

**`xferPhi_of_none`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 583 à 587 ; source en section 8. Sortie de `#check @Ern.ControlFlow.xferPhi_of_none` :

```text
@xferPhi_of_none : ∀ {ks : KShared} {K : TyContract} {Φ : Nat → Nat → Prop} {steps : List (OpStep ks K)},
  (∀ (x : OpStep ks K), x ∈ steps → x.req.isXfer = false) → XferPhi Φ steps
```

Axiomes : `propext`, `Quot.sound`.

**`initWrites_of_value`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 589 à 595 ; source en section 8. Sortie de `#check @Ern.ControlFlow.initWrites_of_value` :

```text
@initWrites_of_value : ∀ {ks : KShared} {K : TyContract} {E U S : Type} {Φ : Nat → Nat → Prop}
  {steps : List (OpStep ks K)} {G : Graph E Nat U Nat S} {ρ : StepEvents E} {init : E → Bool} {v₀ : Nat},
  (∀ (w : E), init w = true → G.valW w = some v₀) → (∀ (l : Nat), Φ l v₀) → InitWritesOK ks Φ steps G ρ init
```

Axiomes : `propext`, `Quot.sound`.

**`nonUnitObs_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 608 à 616 ; source en section 8. Sortie de `#check @Ern.ControlFlow.nonUnitObs_of_check` :

```text
@nonUnitObs_of_check : ∀ {ks : KShared} {K : TyContract} {Φ : Nat → Nat → Prop} [inst : (l v : Nat) → Decidable (Φ l v)]
  {steps : List (OpStep ks K)}, nonUnitObsB ks Φ steps = true → NonUnitObsOK ks Φ steps
```

Axiomes : `propext`, `Quot.sound`.

**`obsOKB_of`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 625 à 630 ; source en section 8. Sortie de `#check @Ern.ControlFlow.obsOKB_of` :

```text
@obsOKB_of : ∀ {ks : KShared} {K : TyContract} {Φ : Nat → Nat → Prop} [inst : (l v : Nat) → Decidable (Φ l v)]
  {x : OpStep ks K}, OpStep.ObsOK Φ x → obsOKB Φ x = true
```

Axiomes : `propext`, `Quot.sound`.

**`readOKB_of`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 643 à 655 ; source en section 8. Sortie de `#check @Ern.ControlFlow.readOKB_of` :

```text
@readOKB_of : ∀ {ks : KShared} {K : TyContract} {Φ : Nat → Nat → Prop} [inst : (l v : Nat) → Decidable (Φ l v)]
  {x : OpStep ks K}, OpStep.ReadOK ks Φ x → readOKB ks Φ x = true
```

Axiomes : `propext`, `Quot.sound`.

**`localWF_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 671 à 688 ; source en section 8. Sortie de `#check @Ern.ControlFlow.localWF_of_check` :

```text
@localWF_of_check : ∀ {ks : KShared} {K : TyContract} {Φ : Nat → Nat → Prop} [inst : (l v : Nat) → Decidable (Φ l v)]
  {steps : List (OpStep ks K)}, localWFB ks Φ steps = true → LocalWF ks Φ steps
```

Axiomes : `propext`, `Quot.sound`.

**`readsV_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 690 à 709 ; source en section 8. Sortie de `#check @Ern.ControlFlow.readsV_of_check` :

```text
@readsV_of_check : ∀ {ks : KShared} {K : TyContract} {steps : List (OpStep ks K)} {j l : Nat},
  Option.map (fun x => (Option.map (fun ls => decide (l ∈ ls)) x.req.readRegion, decide (VDom ks x.pre.fst.fst l)))
        steps[j]? =
      some (some true, true) →
    ∃ x, steps[j]? = some x ∧ OpStep.ReadsV ks x l
```

Axiomes : `propext`, `Quot.sound`.

**`not_ordAt_of_rev`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 711 à 725 ; source en section 8. Sortie de `#check @Ern.ControlFlow.not_ordAt_of_rev` :

```text
@not_ordAt_of_rev : ∀ {ks : KShared} {K : TyContract} {E U V S : Type} {steps : List (OpStep ks K)}
  {G : Graph E Nat U V S} {ρ : StepEvents E} {j k l : Nat} {x : OpStep ks K},
  steps[j]? = some x →
    OpStep.ReadsV ks x l → LastFix ks steps l k j → StepPrec G ρ j k → G.HbIrrefl → ¬OrdAt ks steps G ρ j
```

Axiomes : `propext`, `Quot.sound`.

**`stepPremises_of_check`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 745 à 764 ; source en section 8. Sortie de `#check @Ern.ControlFlow.stepPremises_of_check` :

```text
@stepPremises_of_check : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {Φ : Nat → Nat → Prop}
  [inst : (l v : Nat) → Decidable (Φ l v)] {N : Nat} {resid : Nat → Nat → Nat} {st₀ : EState}
  {steps : List (OpStep ks K)},
  Chain L T (storeD ks resid) st₀ steps →
    (∀ (l : Nat), N ≤ l → st₀.snd l = none) →
      (∀ (l a : Nat), Φ l (resid a l)) → stepPremisesB ks Φ N steps = true → StepPremises ks Φ resid steps
```

Axiomes : `propext`, `Quot.sound`.

**`bV0_none`** — `formal/Ern/ControlFlow/GraphWitnessBase.lean`, lignes 766 à 771 ; source en section 8. Sortie de `#check @Ern.ControlFlow.bV0_none` :

```text
@bV0_none : ∀ {l : Nat}, 7 ≤ l → bV0 l = none
```

Axiomes : `propext`, `Quot.sound`.

### `GraphWitnesses.lean` (théorèmes ; source complet en section 8)

**`gExec`** — `formal/Ern/ControlFlow/GraphWitnesses.lean`, lignes 33 à 48 ; source en section 8. Sortie de `#check @Ern.ControlFlow.gExec` :

```text
@gExec : ∀ {n : Nat} {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore} {p : Prog (gI ty T D)}
  {ms : List (Move (gI ty T D))} {G : ListGraph n Nat Nat Nat Nat} {evs : List (Fin n)}
  {starts completes : List (Nat × Fin n)} (creates : List (Nat × Nat)),
  gOk ty T D V₀ p ms TrapPolicy.localStop = true →
    G.toGraph.EventConsistent →
      kcheck G (eprojLabels (gTrace ty T D V₀ p ms TrapPolicy.localStop)) creates evs starts completes = true →
        createsOK (gNamed ty T D V₀ p ms TrapPolicy.localStop)
              (eprojLabels (gTrace ty T D V₀ p ms TrapPolicy.localStop)) creates =
            true →
          (∀ (e : Fin n),
              roleFromOK (gNamed ty T D V₀ p ms TrapPolicy.localStop)
                  (eprojLabels (gTrace ty T D V₀ p ms TrapPolicy.localStop)) (listK evs starts completes) e
                  (G.toGraph.sync? e) =
                true) →
            EExecution (noRealFail (gI ty T D)) (evalResultB kAtomic mutexLayout (gK ty) T D) TrapPolicy.localStop
              atomicStatics V₀ p (gTrace ty T D V₀ p ms TrapPolicy.localStop)
              (gFinal ty T D V₀ p ms TrapPolicy.localStop) G.toGraph (listK evs starts completes)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `GraphWitnessesOrder.lean` (théorèmes ; source complet en section 8)

**`validB_zero`** — `formal/Ern/ControlFlow/GraphWitnessesOrder.lean`, lignes 214 à 220 ; source en section 8. Sortie de `#check @Ern.ControlFlow.validB_zero` :

```text
validB_zero : ∀ (l : Nat), validB l 0
```

Axiomes : aucun.

**`ty0_total`** — `formal/Ern/ControlFlow/GraphWitnessesOrder.lean`, lignes 222 à 224 ; source en section 8. Sortie de `#check @Ern.ControlFlow.ty0_total` :

```text
ty0_total : ∀ (l v : Nat), (gK ty0).Valid ((gK ty0).tyOf l) v
```

Axiomes : aucun.

### `GraphWitnessesPrior.lean` (théorèmes ; source complet en section 8)

**`getElem?_pred`** — `formal/Ern/ControlFlow/GraphWitnessesPrior.lean`, lignes 31 à 36 ; source en section 8. Sortie de `#check @Ern.ControlFlow.getElem?_pred` :

```text
@getElem?_pred : ∀ {α : Type} {l : List α} {i : Nat} {p : α → Bool},
  Option.map p l[i]? = some true → ∃ x, l[i]? = some x ∧ p x = true
```

Axiomes : `propext`.

### `GraphWitnessesSafe.lean` (théorèmes ; source complet en section 8)

**`eNamed_zero`** — `formal/Ern/ControlFlow/GraphWitnessesSafe.lean`, lignes 32 à 37 ; source en section 8. Sortie de `#check @Ern.ControlFlow.eNamed_zero` :

```text
@eNamed_zero : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV} {st : EState}
  {xs : List (OpStep ks K)}, Chain L T D st xs → eNamed st xs 0 = st.fst
```

Axiomes : `propext`, `Quot.sound`.

**`chain_lstep`** — `formal/Ern/ControlFlow/GraphWitnessesSafe.lean`, lignes 39 à 54 ; source en section 8. Sortie de `#check @Ern.ControlFlow.chain_lstep` :

```text
@chain_lstep : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV} {st₀ : EState}
  {steps : List (OpStep ks K)},
  Chain L T D st₀ steps →
    ∀ (i : Nat) (lbl : Label),
      (List.map (fun x => eLabel x.req x.ctx x.obs) steps)[i]? = some lbl →
        LStep ks L lbl (eNamed st₀ steps i) (eNamed st₀ steps (i + 1))
```

Axiomes : `propext`, `Quot.sound`.

**`GW7.labels_eq`** — `formal/Ern/ControlFlow/GraphWitnessesSafe.lean`, lignes 71 à 73 ; source en section 8. Sortie de `#check @Ern.ControlFlow.GW7.labels_eq` :

```text
GW7.labels_eq : eprojLabels GW7.tr = GW7.lbls
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`GW7.encapRun`** — `formal/Ern/ControlFlow/GraphWitnessesSafe.lean`, lignes 83 à 108 ; source en section 8. Sortie de `#check @Ern.ControlFlow.GW7.encapRun` :

```text
@GW7.encapRun : ∀ {pm : ProviderMeta}, EncapRun pm kAtomic mutexLayout GW7.σ GW7.lbls
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `GraphWitnessesSafeStore.lean` (théorèmes ; source complet en section 8)

**`GW42.labelsT_eq`** — `formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean`, lignes 45 à 47 ; source en section 8. Sortie de `#check @Ern.ControlFlow.GW42.labelsT_eq` :

```text
GW42.labelsT_eq : eprojLabels GW42.trT = GW42.lblsT
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`GW42.encapRunT`** — `formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean`, lignes 49 à 69 ; source en section 8. Sortie de `#check @Ern.ControlFlow.GW42.encapRunT` :

```text
@GW42.encapRunT : ∀ {pm : ProviderMeta}, EncapRun pm kAtomic mutexLayout GW42.σT GW42.lblsT
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`GW42.labelsC_eq`** — `formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean`, lignes 94 à 96 ; source en section 8. Sortie de `#check @Ern.ControlFlow.GW42.labelsC_eq` :

```text
GW42.labelsC_eq : eprojLabels GW42.trC = GW42.lblsC
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`GW42.encapRunC`** — `formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean`, lignes 98 à 118 ; source en section 8. Sortie de `#check @Ern.ControlFlow.GW42.encapRunC` :

```text
@GW42.encapRunC : ∀ {pm : ProviderMeta}, EncapRun pm kAtomic mutexLayout GW42.σC GW42.lblsC
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `PremiseWitnesses.lean` (théorèmes ; source complet en section 8)

**`sharedWriteFree_iff`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 45 à 77 ; source en section 8. Sortie de `#check @Ern.ControlFlow.sharedWriteFree_iff` :

```text
@sharedWriteFree_iff : ∀ {ks : KShared} {K : TyContract} {r : EReq} {o : EObs ks K r} {s : SC},
  SharedWriteFree ks r o s ↔ sharedWriteFreeB ks r o s = true
```

Axiomes : `propext`, `Quot.sound`.

**`validWrites_of_writesOK`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 91 à 97 ; source en section 8. Sortie de `#check @Ern.ControlFlow.validWrites_of_writesOK` :

```text
@validWrites_of_writesOK : ∀ {K' : TyContract} {r : EReq},
  EReq.WritesOK (fun l v => K'.Valid (K'.tyOf l) v) r → EReq.ValidWrites K' r
```

Axiomes : `propext`.

**`not_validWrites_of_store`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 104 à 118 ; source en section 8. Sortie de `#check @Ern.ControlFlow.not_validWrites_of_store` :

```text
@not_validWrites_of_store : ∀ {ks : KShared} {K K' : TyContract} {r : EReq} {o : EObs ks K r} {l v : Nat},
  r.isStore = true → r.written o l = some v → ¬K'.Valid (K'.tyOf l) v → ¬EReq.ValidWrites K' r
```

Axiomes : `propext`, `Quot.sound`.

**`xferTyped_of_check`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 128 à 144 ; source en section 8. Sortie de `#check @Ern.ControlFlow.xferTyped_of_check` :

```text
@xferTyped_of_check : ∀ {ks : KShared} {K' : TyContract} [inst : DecidableEq K'.Ty] {r : EReq} {s s' : RefState},
  xferTypedB ks K' r s = true → XferTyped ks K' r s s'
```

Axiomes : `propext`, `Quot.sound`.

**`opSteps_end`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 154 à 172 ; source en section 8. Sortie de `#check @Ern.ControlFlow.opSteps_end` :

```text
@opSteps_end : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (evalInterface ks L K T D)} {R : ResultFn (evalInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (evalInterface ks L K T D)}
  {tr : List (StepLabel (evalInterface ks L K T D) × Config (evalInterface ks L K T D))},
  ERun P R pol cfg tr cfg' → chainEnd cfg.st (opSteps cfg.st tr) = cfg'.st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_valid_writes`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 196 à 221 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_valid_writes` :

```text
witness_valid_writes : (∀ (x : OpStep kAtomic (gK tyB)),
    x ∈ GW42.steps tyB GW42.Td false 0 → EReq.ValidWrites (gK tyB) x.req) ∧
  (∃ x, x ∈ GW42.steps ty0 GW42.Tf true 2 ∧ ¬EReq.ValidWrites (gK tyB) x.req) ∧
    EReq.ValidWrites (gK tyB) (EReq.rmw 1 1 MemOrder.relaxed fun v => 1 - v) ∧
      ¬EReq.ValidWrites (gK tyB) (EReq.rmw 1 1 MemOrder.relaxed fun v => v + 1)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_domain_run`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 249 à 279 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_domain_run` :

```text
witness_domain_run : gOk tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched TrapPolicy.localStop = true ∧
  StepsAll (DomStep kAtomic mutexLayout (gK tyB) WDomRun.T WDomRun.D) WDomRun.ini
      (gTrace tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched TrapPolicy.localStop) ∧
    ¬AtomicLeaf kAtomic 3 ∧
      ((gSteps tyB WDomRun.T WDomRun.D bV0 WDomRun.prog WDomRun.sched TrapPolicy.localStop)[1]?.bind fun x =>
            x.req.written x.obs 3) =
          some 1 ∧
        KInvCA WDomRun.ini.st.fst.fst ∧
          VInv kAtomic WDomRun.ini.st.fst.fst WDomRun.ini.st.snd ∧
            StoredUnique WDomRun.ini.st.fst.fst ∧
              KInvCA WDomRun.fin.st.fst.fst ∧
                VInv kAtomic WDomRun.fin.st.fst.fst WDomRun.fin.st.snd ∧
                  StoredUnique WDomRun.fin.st.fst.fst ∧ WDomRun.fin.st.snd 3 = some 1 ∧ WDomRun.fin.envAt 0 0 = some 1
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_transfer_typed`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 312 à 350 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_transfer_typed` :

```text
witness_transfer_typed : gOk tyX WXfer.T WXfer.D bV1 WXfer.prog WXfer.sched TrapPolicy.localStop = true ∧
  (∀ (x : OpStep kAtomic (gK tyX)),
      x ∈ WXfer.steps → XferTyped kAtomic (gK tyX) x.req x.pre.fst x.post.fst ∧ EReq.ValidWrites (gK tyX) x.req) ∧
    (WXfer.steps[2]?.bind fun x => xferSource x.req x.pre.fst x.post.fst 7) = some 5 ∧
      ¬AtomicLeaf kAtomic 5 ∧
        ¬AtomicLeaf kAtomic 7 ∧
          tyX 5 = tyX 7 ∧
            VValid (gK tyX) bV1 ∧
              VValid (gK tyX) WXfer.fin.st.snd ∧ WXfer.fin.st.snd 7 = some 1 ∧ WXfer.fin.st.snd 5 = none
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`singleOp_step`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 361 à 402 ; source en section 8. Sortie de `#check @Ern.ControlFlow.singleOp_step` :

```text
@singleOp_step : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {f : Env → { r // I.kind r = ReqKind.plain }}
  {w : Env → Nat} {x : Option Nat} {c₀ : Nat} {cfg cfg' : Config I} {l : StepLabel I} {th : Thread I},
  cfg.threads = [(c₀, th)] →
    SingleOp (Prog.op f w x Handler.trap) th →
      EStep P R cfg l cfg' → ∃ th', cfg'.threads = [(c₀, th')] ∧ SingleOp (Prog.op f w x Handler.trap) th'
```

Axiomes : `propext`.

**`singleOp_fronts`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 404 à 437 ; source en section 8. Sortie de `#check @Ern.ControlFlow.singleOp_fronts` :

```text
@singleOp_fronts : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy}
  {f : Env → { r // I.kind r = ReqKind.plain }} {w : Env → Nat} {x : Option Nat} {c₀ : Nat} {st : I.State}
  {cfg : Config I} {tr : List (StepLabel I × Config I)},
  ERun P R pol (Config.init st c₀ (Prog.op f w x Handler.trap)) tr cfg →
    ∀ {c : Nat} {r : I.Req}, cfg.Fronts c r → r = (f Env.empty).val
```

Axiomes : `propext`.

**`witness_locally_wf`** — `formal/Ern/ControlFlow/PremiseWitnesses.lean`, lignes 444 à 464 ; source en section 8. Sortie de `#check @Ern.ControlFlow.witness_locally_wf` :

```text
@witness_locally_wf : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  (P : RealParams (evalInterface ks L K T D)) (R : ResultFn (evalInterface ks L K T D)) (pol : TrapPolicy)
  (statics : Statics) (V₀ : VStore),
  LocallyWF isZero P R pol statics V₀ (storeProg ks L K T D 0) ∧
    (evalInit ks L K T D statics V₀ (storeProg ks L K T D 0)).Fronts 0
        (EReq.store 0 [1] (some MemOrder.relaxed) fun x => 0) ∧
      ¬LocallyWF isZero P R pol statics V₀ (storeProg ks L K T D 2)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

## Annexe B — Passages implémentés

Identifiants cités dans les docstrings de chaque module de cette phase, relevés par un script.

| Module | Spec 1 | Spec 2 | Documents de conception |
|---|---|---|---|
| `StoreDomain.lean` | §15.4 §42 §65 §66 §74 §84 | C35 | B1.4.1.3 B1.4.1.4 B1.4.3 |
| `StoreEffect.lean` | §15.4 §16.4 §59 §63 §66.3 §67.3 §78 §82.3 §86 | C5 | B1.4.1.4 B1.4.3 B1.4.5 |
| `StoreFamilies.lean` | §40 §49.2 §59 §60 §61 §62 §64 §65 §65.2 §66 §67 §68 §68.3 §69 §70 §73 §74 §75 §76 §77 §78 | C2 C3 C6 C7 C8 C13 C15 C16 C17 C18 C20 C37 C39 | B1.4.1.4 B1.4.3 B1.4.5 |
| `StoreRead.lean` | §65.2 §66 §66.3 §67.3 | — | B1.4.1.3 B1.4.1.4 B1.4.1.5 B1.4.3 |
| `StoreValid.lean` | §15.4 §16.4 §63 §66 §66.3 §67 §67.3 §78 §84 §86 | C5 | B1.4.1.4 B1.4.3 B1.4.5 |
| `ValueCorr.lean` | — | C26 C27 C29 C31 C33 C34.1 C34.2 C34.3 C35 C36 C37 C38 C39 C50 | B1.4.1.3 B1.4.1.4 B1.4.5 B1.4.7 |
| `Propagation.lean` | §62 §63 §65 §66.3 | C5 C13 C18 C26 C27 C28 C31 C34 C34.1 C34.6 C36 C38 C39 C48 | B1.1.8 B1.1.9 B1.2.5 B1.4.1.4 B1.4.5 B1.4.7 |
| `Reorder.lean` | §66 | C37 | B1.1.7 B1.4.1.4 |
| `EvalControl.lean` | — | — | B1.2.5 B1.4.1.5 B1.4.2 B1.4.6 |
| `EvalSoundness.lean` | — | C26 C27 C31 C34 C34.2 C34.4 C34.5 C38 C39 | B1.1.9 B1.4.1.4 B1.4.7 |
| `RawImage.lean` | §66.3 | C34.1 C39 | B1.2.4 B1.4.1.3 B1.4.1.4 B1.4.5 B1.4.7 |
| `StoreWitnessBase.lean` | — | — | B1.1.8 B1.4.1.1 B1.4.1.4 B1.4.5 |
| `StoreWitnesses.lean` | §15.4 §59 §60.1 §63 §65 §65.1 §65.2 §66 §66.3 §67 §67.3 §68.3 §71 §73 §82.3 | C35 C39 | B1.4.1.3 B1.4.1.4 B1.4.3 B1.4.5 B1.4.6 |
| `GraphWitnessBase.lean` | — | C26 C27 C31 C33 C34 C34.1 | B1.1.8 B1.1.9 B1.4.1.1 B1.4.1.4 B1.4.5 B1.4.7 |
| `GraphWitnesses.lean` | — | C26 C28 C31 C34 C40 C42 C51 | B1.1.8 B1.1.9 B1.4.1.4 B1.4.5 B1.4.7 |
| `GraphWitnessesOrder.lean` | — | C26 C34 C34.1 C34.6 C51 | B1.1.8 B1.1.9 B1.4.1.4 B1.4.5 B1.4.7 |
| `GraphWitnessesPrior.lean` | — | C26 C31 C32 C33 C34 C34.1 C38 C39 | B1.1.8 B1.1.9 B1.4.1.4 B1.4.5 B1.4.7 |
| `GraphWitnessesSafe.lean` | §60 | C4 C22 C27 C29 C31 C33 C37 C40 C50 C51 C52 | B1.1.8 B1.4.1.4 |
| `GraphWitnessesSafeStore.lean` | §60 §66 | C4 C27 C29 C31 C33 C37 C40 C50 C51 C52 | B1.1.9 B1.4.1.4 B1.4.7 |
| `EvalControlWitnesses.lean` | §66.1 | C7 C8 | B1.4.1.5 B1.4.6 B1.4.7 |
| `PremiseWitnesses.lean` | §16.4 §63 §68.3 | C20 C37 C39 C40 | B1.1.9 B1.2.5 B1.3.8 B1.4.1.3 B1.4.1.4 B1.4.3 B1.4.5 B1.4.7 |
| `ReorderWitnesses.lean` | §60 | C4 | B1.1.7 B1.4.1.4 |
| `OrderSafe.lean` | §47 | C28 C43 C44 C46 C51 C52 | B1.4.1.4 B1.4.7 |
