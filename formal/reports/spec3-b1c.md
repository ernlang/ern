# Spec 3, bloc B1 — complément : représentation passive sous `transfer`, cohérence de `V` avec déplacement, acceptation concurrente

Complément exploratoire, en une seule livraison. Rien ici n'est normatif : les specs gelées de
`specs/` prévalent, et les documents de conception sont des hypothèses mises à l'épreuve. Ce
travail ne prouve pas la soundness d'ERN. Il dit, énoncé par énoncé, ce qui est prouvé, sous
quelles prémisses, ce qui est réfuté et ce qui reste ouvert.

| Élément | Valeur |
|---|---|
| Branche | `formal/spec3-b1`, locale, poursuivie depuis `T1`, jamais mergée ; aucun push, aucune PR, aucune étiquette |
| Base de confiance `S` | `main` à `436141f84bf418cf7c130e614abd7ac333d8e680`, et elle seule |
| `T1` (pointe contrôlée par la tâche 0) | `a5240156298bdaeb1e0f429ee391aec5498ff114` |
| Tête de code | `41efbf81797f0c4b31d9bdfa7cadd17d61a4fe2b` |
| Demande | `brief-spec3-b1-complement.md`, SHA-256 `19478b7feee577ee8821a418cce8ac6afb420ddbd5b1abc7946090fc4939fc8b` |
| Documents joints, non commités | `ERN_Spec_3_B1_Amendement_C1_D20.md` (SHA-256 `384e7f59578fc4c2d37ddfc898ef53eb5d10d6315be78c39ae8d23ef46b3d0d8`) ; `ERN_Spec_3_Control_Flow_B1.4_Working_Draft_v0.6.md` (SHA-256 `42815926f15734af03ffce8e37cfd42b1afbec15ada8a75edd62170b4a626a28`) ; `ERN_Spec_3_Control_Flow_B1.5-B1.8_Working_Draft_v0.2.md` (SHA-256 `11a679b26f2dbaa238689cd37dc5ed6ef18afbeeb387b425f27f2c6a2eb4c95c`) ; `ERN_Spec_3_Control_Flow_B1.1-B1.3_Consolidated_v2.md` (SHA-256 `85d3478d260f679528ff725cb9df3caac4d25cba0f17db955256880ca66151f2`) |

Les numéros E29 à E37 et A120 à A147 sont ceux de la demande ; A75 à A119 sont ceux de la
livraison précédente (`formal/reports/spec3-b1.md`). Les identifiants `B1.x` et `P..` sont ceux
des documents de conception. Les noms Lean sont donnés sans le préfixe `Ern.ControlFlow`. « La
référence » désigne la formalisation de la Spec 2 v0.1 à `S`. « Le témoin central » est
l'exécution `OW42` de la livraison précédente (cas 42) ; « le témoin de transfert » est
l'exécution `XW` posée ici pour A135.

## Résumé

Dix-huit modules sont ajoutés sous `formal/Ern/ControlFlow/` (5 640 lignes, 335
déclarations nommées) ; aucun fichier présent à `T1` n'est modifié, hors dix-huit lignes `import`
ajoutées à `formal/Ern.lean`. La comparaison exacte contre `S` rend le code 0 : toute déclaration
de la base est identique, aucune constante externe ne diffère, aucun axiome ne sort de l'ensemble
admis. `Classical.choice` entre par quatorze origines : les treize de la phase B et une nouvelle,
`Ern.ConcurrencyModel.loss_marker_modify`, théorème de la base (section 3).

Aucun cas d'arrêt n'a joué. Une hypothèse de la demande est réfutée (A147), une hypothèse de
travail aussi (section 5, assemblage), et trois verdicts sont plus étroits que l'attendu (A127,
A140, A141).

| Verdict obtenu | Énoncés |
|---|---|
| Prouvé tel qu'écrit | A120, A122, A134 (aucun habitant avec un effet de contenu : A147), A138, A139, A142, A146 |
| À éprouver, prouvé | A121 (famille par famille, hors `spawn` par valeur), A126 |
| Prouvé, prémisses ou portée dites en section 5 | A123 (`StoredUnique` inutile), A124 (`DomReqO`, `SharedWriteFreeO`, invariant du noyau), A129 (`VCovered` inutile ; conclusion sur les événements des deux pas), A132 (prémisse `ValidityOnce` ajoutée ; O8 et `issue` par la prémisse `VEffectCorr.realized`) |
| Témoin et jumeau attendus, construits | A135, A136, A143, A144, A145 |
| Éprouvé, deux issues | A127 : `Modify` prouvée sur une `EncapsulatedTrace` depuis l'état initial ; depuis `TransferPreC` et l'état seuls, non prouvée, obstacle dit, aucun état contre-exemple construit. A133 : l'ancien jeu de prémisses entraîne le nouveau sur les traces sans invalidation ni début de validité ; le nouveau n'entraîne pas l'ancien. A141 : `compat` tient en tout état ; `ends`, demandée de tout état, est réfutée sur un état que nulle exécution n'atteint, et tient depuis les états de l'invariant du noyau |
| Constat | A125 (table ; ligne `transfer` prouvée), A128 (table du marqueur), A130 (sur toutes les paires rencontrées le marqueur est un pas ultérieur ; aucun cas de coïncidence rencontré, aucun exclu en général), A131 |
| Partiel | A137 : la capacité seule (`store_cap`, `issue_cap`) ; A140 : `Ready` est établi depuis les faits, avec deux prémisses gardées pour la lecture ordinaire — son contrat de lecture et l'existence d'une observation admissible — dont la première n'a aucun état d'analyse stable dès qu'une feuille de la région est dans le domaine de `V` |
| Réfuté | A147 : le témoin de A135 n'est pas accepté avec `Ready` après ses créations ; devant sa lecture, il ne l'est par aucun jugement dont le rely contient les changements de `V` seul |

État des trois vides que la demande met à l'épreuve (détail en section 14) :

1. **La cohérence de `V` ne couvre aucun déplacement de valeur.** Fermée au niveau des prémisses
   de graphe : `vcoherence_ext` (A132) admet un `transfer`, et le témoin de transfert l'habite
   avec trois contextes et un contenu lu qui vient de la source (A135) ; son jumeau montre que
   `EffectHandoff` est nécessaire (A136). Non jointe à l'acceptation : `accepted_vcoherence_ext`
   (A134) n'a aucun habitant avec un effet de contenu.
2. **Aucun programme à plusieurs contextes n'est accepté avec `Ready`.** Fermée pour des corps
   qui n'accèdent qu'à des feuilles observées : le témoin central est accepté avec `rdy := True`
   et un rely non total (A143), puis composé (A145). Non fermée pour un corps qui lit un contenu
   de `V` : sous le rely lu des droits, aucune telle lecture n'est `Ready` dans un état
   d'analyse stable (`not_opPrem_read_store`).
3. **`StoredRepr` et `StoredUnique` ne sont pas établis sous `transfer`.** Fermée (A122 à A124),
   hors `spawn` par valeur, sous `HXfer`, dont un témoin montre la nécessité.

La chaîne entière — accepté, donc sûr, donc `V` cohérent — n'a donc toujours aucun habitant avec
un effet de contenu : appliquée au témoin central, elle conclut sur zéro paire
(`ACS.witness_central_vcoherent`). Les maillons manquants sont listés un par un en section 5,
assemblage.

La section 4 liste les prémisses candidates de la demande et celles posées en plus : `ValidityOnce`,
le fait `quiet`, l'invariant du noyau comme conjoint des états d'analyse et clause de la
garantie. Ce que le travail n'établit pas est en section 14 ; les constats qui touchent une
hypothèse des documents joints sont en section 13.


## 1. Tâche 0

Contrôlée le 2026-12-11, avant toute écriture. Aucun écart.

| Contrôle de la demande | Attendu | Relevé |
|---|---|---|
| `git ls-remote origin main` | `436141f84bf418cf7c130e614abd7ac333d8e680` | identique |
| Pointe de `formal/spec3-b1` | `a524015` | `a5240156298bdaeb1e0f429ee391aec5498ff114` : c'est `T1` |
| Arbre de la tête de code précédente `64d7145…` | `a27535493492474090424ac536e7cd5a9ed5bf4e` | identique |
| `64d7145…` ancêtre de la pointe | oui | `git merge-base --is-ancestor` rend 0 |
| `git diff --name-status 64d7145… T1` | le seul rapport ajouté | `A	formal/reports/spec3-b1.md` |
| SHA-256 du rapport précédent à `T1` | `afc7c7d6…de98` | `afc7c7d654ec356cbea031b2e444b65efb4c0c41afd8baef1eeb1c389a89de98` |
| `git status --porcelain` | vide | vide |
| `git switch formal/spec3-b1` | même pointe, aucune branche créée | même pointe, aucune branche créée |
| `lake build` | succès, 215 jobs, aucun avertissement | `Build completed successfully (215 jobs).`, 0 avertissement |
| SHA-256 du script de comparaison | `428bff4b952d53f2ef990d7d1eb506afa1ad10ae238ec7e5d9168fd99fdb4490` | identique |
| Comparaison exacte, `S` contre `T1` | code 0 ; N 6 793 ; M, Mt, A, R vides ; U 15 017 ; externes à 0 ; 2 148 avec `Classical.choice` ; treize origines | code 0 ; N 6 793 (3 501 hors auxiliaires) ; M, Mt, A, R à 0 ; U 15 017 (9 701 hors auxiliaires), dont 0 identique aux noms liés près seulement ; 0 module déplacé ; externes 0, 0, 0 ; axiomes hors ensemble 0, porteuses directes 0, divergences 0 ; 2 148 ; les treize origines de la phase B |
| SHA-256 de la sortie de cette comparaison | celui de la livraison précédente, `d53ca86b…d167` | `d53ca86b9b13714d88939314e214c88116acc6783fe511a47e7dd0dc631bd167`, identique |

La base a été construite à part, dans un arbre de travail détaché à `S`, hors dépôt ; il est
retiré à la fin du travail.


## 2. État Git et build

| Élément | Valeur |
|---|---|
| Tête de code | `41efbf81797f0c4b31d9bdfa7cadd17d61a4fe2b` |
| Arbre de la tête de code | `7f84126cf2146e9a5e26e158c3290ff5d68b9dee` |
| Correctif, hors dépôt | `~/Downloads/spec3-b1c.patch`, 4 450 958 octets, SHA-256 `099f4b393157c844f9cbde3094632b47726e4630272add3513cd213962b84045` ; produit par `git diff --binary 436141f84bf418cf7c130e614abd7ac333d8e680 41efbf81797f0c4b31d9bdfa7cadd17d61a4fe2b` |
| Vérification du correctif | appliqué par `git apply --index` dans un arbre de travail détaché à `S`, hors dépôt, il rend par `git write-tree` l'arbre `7f84126cf2146e9a5e26e158c3290ff5d68b9dee`, celui de la tête de code |
| Sortie de la comparaison exacte, hors dépôt | `~/Downloads/spec3-b1c.exactdiff.tsv`, 800 188 octets, SHA-256 `9bad7308148ac0c0390a6339b6b97a6e1d23ab670f838ba3732dc17cd56b5083`, produite sur la tête de code |
| `git status --porcelain` à la tête de code, au moment de la comparaison | vide |
| `lake build` à la tête de code, arbre propre | `Build completed successfully (233 jobs).`, 0 ligne contenant « warning » sur toute la sortie. À `T1` : 215 tâches, 0 avertissement |
| `grep` d'`AGENTS.md` | aucune sortie |
| `grep -rn 'noncomputable' formal/Ern/ControlFlow/` | aucune sortie |
| Commits depuis `T1` | 17, `feat(control-flow): …` ou `docs(control-flow): …`, en anglais, sans `Co-Authored-By` |
| Rapport | ce fichier, commité après la tête de code ; il n'entre pas dans le correctif. Le SHA du commit qui le porte ne peut pas figurer dans le fichier ; il est donné à la remise, et tout commit de rapport antérieur à une révision serait listé ici : il n'y en a pas |

Le rapport est le seul fichier ajouté après la tête de code. Les documents joints, la demande, le
script de comparaison, le correctif et la sortie de la comparaison ne sont pas commités.

### Commits de `T1` à la tête de code

```text
7b6548e09a2656536b8cf9fd32a3a8c8ac9de674 feat(control-flow): add the invariant on the holder leaves and the passive representation under a transfer
6cb292637225851ef9c4519af0e6a01380d2ddfb feat(control-flow): add the witnesses of the passive representation under a transfer
35d7570c7326280a08dc10066e194bee61cb2410 feat(control-flow): add the effects of content of the unclassified steps and the ordered handoff at a leaf
957ec0629076139cc3c077ff1b5a9a6ebed542d1 feat(control-flow): add the coherence of the logical store with the moves of content
270bc0157cf97da29cb61991936318fcf7a90be2 feat(control-flow): add the end of validity of a storage and the witnesses of a transfer between two contexts
578876a72be034c95f68ea894a72087c773f4e4a feat(control-flow): add the facts on the state of the reference, the guarantee of a context and the derived readiness
84ba7a8cf65db86eee7ee835982e49cfd1a25c3f feat(control-flow): add the acceptance of a configuration from the states of an invariant
22b4bf1e17f97402782ee936b24477f412c00437 feat(control-flow): add the acceptance of the central witness on the safe instance with the rely read from the rights
44561bb645ec1399a4b04ce2527ac3663e644c1c feat(control-flow): add the runs of the central witness on the safe instance, the limits of the end condition and a rejected twin
a11fbe4c2f8886ab97695dd1a3e89c33a3c1f017 feat(control-flow): add the premise of no uncovered effect at the request point and the statement that consumes it along a run
c7dec6f778055ee1c5c55e9dcba32216beac43f7 feat(control-flow): add the composition on the central witness from its acceptance
13a105abc048ebe00160c4c4f2bc9f3bd83906d8 feat(control-flow): add the assembly of the acceptance with the coherence of the moves of content
9b388e190664d27ab5d8783658de0616131503d0 docs(control-flow): reword the statement on the domains of the judgments
9b7abbd4b5e08a1aa302ad12071149eee0401123 feat(control-flow): add the limit of the rely on the logical store and the two rejections of the transfer witness
2b6aeaf34613c90f883c738e21cdf1647d68256d feat(control-flow): add the statement that the state without contents is reached by no run and correct the description of the transfer witness
2aca774ed036cd64baca3d285f10c41a45c31586 feat(control-flow): add the witness of a stored authority transferred by a second context
41efbf81797f0c4b31d9bdfa7cadd17d61a4fe2b docs(control-flow): state the capability of the storing context in the state of the step
```

### Les trois `git diff` de l'audit

`git diff --name-status 436141f84bf418cf7c130e614abd7ac333d8e680 41efbf81797f0c4b31d9bdfa7cadd17d61a4fe2b` : une ligne
`M	formal/Ern.lean`, et des lignes `A` sous `formal/Ern/ControlFlow/` et `formal/reports/`
seulement.

```text
M	formal/Ern.lean
A	formal/Ern/ControlFlow/Accept.lean
A	formal/Ern/ControlFlow/AcceptCentralChecks.lean
A	formal/Ern/ControlFlow/AcceptCentralCompose.lean
A	formal/Ern/ControlFlow/AcceptCentralSafe.lean
A	formal/Ern/ControlFlow/AcceptFacts.lean
A	formal/Ern/ControlFlow/AcceptGuar.lean
A	formal/Ern/ControlFlow/AcceptInv.lean
A	formal/Ern/ControlFlow/AcceptLocal.lean
A	formal/Ern/ControlFlow/AcceptNoUncovered.lean
A	formal/Ern/ControlFlow/AcceptReady.lean
A	formal/Ern/ControlFlow/AcceptRules.lean
A	formal/Ern/ControlFlow/AcceptSafe.lean
A	formal/Ern/ControlFlow/AcceptStoreLimit.lean
A	formal/Ern/ControlFlow/AcceptTransferWitness.lean
A	formal/Ern/ControlFlow/AcceptWitnessCentral.lean
A	formal/Ern/ControlFlow/AcceptWitnesses.lean
A	formal/Ern/ControlFlow/Behavior.lean
A	formal/Ern/ControlFlow/Boot.lean
A	formal/Ern/ControlFlow/BootWitnesses.lean
A	formal/Ern/ControlFlow/Counterexamples.lean
A	formal/Ern/ControlFlow/EvalAtomic.lean
A	formal/Ern/ControlFlow/EvalClasses.lean
A	formal/Ern/ControlFlow/EvalControl.lean
A	formal/Ern/ControlFlow/EvalControlWitnesses.lean
A	formal/Ern/ControlFlow/EvalExec.lean
A	formal/Ern/ControlFlow/EvalExecutor.lean
A	formal/Ern/ControlFlow/EvalInterface.lean
A	formal/Ern/ControlFlow/EvalMachine.lean
A	formal/Ern/ControlFlow/EvalOrder.lean
A	formal/Ern/ControlFlow/EvalOrderObs.lean
A	formal/Ern/ControlFlow/EvalOrderWitnesses.lean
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
A	formal/Ern/ControlFlow/IdRenaming.lean
A	formal/Ern/ControlFlow/IdRenamingWitnesses.lean
A	formal/Ern/ControlFlow/Interface.lean
A	formal/Ern/ControlFlow/LocalSoundness.lean
A	formal/Ern/ControlFlow/Machine.lean
A	formal/Ern/ControlFlow/ObsCompare.lean
A	formal/Ern/ControlFlow/ObsDomain.lean
A	formal/Ern/ControlFlow/ObsExec.lean
A	formal/Ern/ControlFlow/ObsExecutor.lean
A	formal/Ern/ControlFlow/ObsImage.lean
A	formal/Ern/ControlFlow/ObsInterface.lean
A	formal/Ern/ControlFlow/ObsProgImage.lean
A	formal/Ern/ControlFlow/ObsResults.lean
A	formal/Ern/ControlFlow/ObsStoreDomain.lean
A	formal/Ern/ControlFlow/ObsStoreFresh.lean
A	formal/Ern/ControlFlow/ObsStoreHolder.lean
A	formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean
A	formal/Ern/ControlFlow/ObsStoreObserved.lean
A	formal/Ern/ControlFlow/ObsStoreRepr.lean
A	formal/Ern/ControlFlow/ObsStoreValid.lean
A	formal/Ern/ControlFlow/ObsStoreWitnesses.lean
A	formal/Ern/ControlFlow/ObsStoreWitnessesDomain.lean
A	formal/Ern/ControlFlow/ObsValidity.lean
A	formal/Ern/ControlFlow/ObsWitnessBase.lean
A	formal/Ern/ControlFlow/ObsWitnessCentral.lean
A	formal/Ern/ControlFlow/ObsWitnessMixed.lean
A	formal/Ern/ControlFlow/ObsWitnessSafe.lean
A	formal/Ern/ControlFlow/ObsWitnessSync.lean
A	formal/Ern/ControlFlow/OrderSafe.lean
A	formal/Ern/ControlFlow/Policy.lean
A	formal/Ern/ControlFlow/PremiseWitnesses.lean
A	formal/Ern/ControlFlow/ProgImage.lean
A	formal/Ern/ControlFlow/Propagation.lean
A	formal/Ern/ControlFlow/RawImage.lean
A	formal/Ern/ControlFlow/RefExec.lean
A	formal/Ern/ControlFlow/RefExecutor.lean
A	formal/Ern/ControlFlow/Reference.lean
A	formal/Ern/ControlFlow/ReferenceFrames.lean
A	formal/Ern/ControlFlow/Reorder.lean
A	formal/Ern/ControlFlow/ReorderWitnesses.lean
A	formal/Ern/ControlFlow/SafeCoherence.lean
A	formal/Ern/ControlFlow/SafeCompose.lean
A	formal/Ern/ControlFlow/SafeComposeWitnesses.lean
A	formal/Ern/ControlFlow/SafeInstance.lean
A	formal/Ern/ControlFlow/SafeTransport.lean
A	formal/Ern/ControlFlow/SafeTransportWitnesses.lean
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
A	formal/Ern/ControlFlow/SyncSource.lean
A	formal/Ern/ControlFlow/SyncSourceOrder.lean
A	formal/Ern/ControlFlow/Syntax.lean
A	formal/Ern/ControlFlow/VCoherence.lean
A	formal/Ern/ControlFlow/VCoherenceExt.lean
A	formal/Ern/ControlFlow/VCoherenceWitnesses.lean
A	formal/Ern/ControlFlow/VEffects.lean
A	formal/Ern/ControlFlow/VEffectsCheck.lean
A	formal/Ern/ControlFlow/VTransferWitness.lean
A	formal/Ern/ControlFlow/VTransferWitnessOrder.lean
A	formal/Ern/ControlFlow/VValidity.lean
A	formal/Ern/ControlFlow/ValueCorr.lean
A	formal/Ern/ControlFlow/WitnessBase.lean
A	formal/Ern/ControlFlow/WitnessGraphs.lean
A	formal/Ern/ControlFlow/WitnessOutcomes.lean
A	formal/Ern/ControlFlow/WitnessParallel.lean
A	formal/reports/spec3-b1.md
A	formal/reports/spec3-m1.md
A	formal/reports/spec3-m2a.md
A	formal/reports/spec3-m2b.md
```

`git diff --name-status a5240156298bdaeb1e0f429ee391aec5498ff114 41efbf81797f0c4b31d9bdfa7cadd17d61a4fe2b` : une ligne
`M	formal/Ern.lean` et dix-huit lignes `A`.

```text
M	formal/Ern.lean
A	formal/Ern/ControlFlow/AcceptCentralChecks.lean
A	formal/Ern/ControlFlow/AcceptCentralCompose.lean
A	formal/Ern/ControlFlow/AcceptCentralSafe.lean
A	formal/Ern/ControlFlow/AcceptFacts.lean
A	formal/Ern/ControlFlow/AcceptGuar.lean
A	formal/Ern/ControlFlow/AcceptInv.lean
A	formal/Ern/ControlFlow/AcceptNoUncovered.lean
A	formal/Ern/ControlFlow/AcceptReady.lean
A	formal/Ern/ControlFlow/AcceptStoreLimit.lean
A	formal/Ern/ControlFlow/AcceptTransferWitness.lean
A	formal/Ern/ControlFlow/ObsStoreHolder.lean
A	formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean
A	formal/Ern/ControlFlow/VCoherenceExt.lean
A	formal/Ern/ControlFlow/VEffects.lean
A	formal/Ern/ControlFlow/VEffectsCheck.lean
A	formal/Ern/ControlFlow/VTransferWitness.lean
A	formal/Ern/ControlFlow/VTransferWitnessOrder.lean
A	formal/Ern/ControlFlow/VValidity.lean
```

`git diff a5240156298bdaeb1e0f429ee391aec5498ff114 41efbf81797f0c4b31d9bdfa7cadd17d61a4fe2b -- formal/Ern.lean`, lignes
modifiées : dix-huit lignes `import` ajoutées, aucune autre.

```text
+import Ern.ControlFlow.ObsStoreHolder
+import Ern.ControlFlow.ObsStoreHolderWitnesses
+import Ern.ControlFlow.VEffects
+import Ern.ControlFlow.VCoherenceExt
+import Ern.ControlFlow.VValidity
+import Ern.ControlFlow.VEffectsCheck
+import Ern.ControlFlow.VTransferWitness
+import Ern.ControlFlow.VTransferWitnessOrder
+import Ern.ControlFlow.AcceptFacts
+import Ern.ControlFlow.AcceptGuar
+import Ern.ControlFlow.AcceptReady
+import Ern.ControlFlow.AcceptInv
+import Ern.ControlFlow.AcceptCentralSafe
+import Ern.ControlFlow.AcceptCentralChecks
+import Ern.ControlFlow.AcceptNoUncovered
+import Ern.ControlFlow.AcceptCentralCompose
+import Ern.ControlFlow.AcceptTransferWitness
+import Ern.ControlFlow.AcceptStoreLimit
```

### Emplois de `set_option … in`

Aucun `set_option` ne porte sur un fichier, hors `set_option autoImplicit false` en tête de
chaque module, comme dans la base. Les 26 emplois ci-dessous portent chacun sur une
déclaration. Tous sont dans des modules de témoins : des calculs clos par `decide +kernel` ou
par réduction sur une exécution concrète. Aucun théorème général n'en emploie.

| Module | Déclaration | Options |
|---|---|---|
| `ObsStoreHolderWitnesses` | `witness_transfer_stored_applied` | `maxHeartbeats 4000000` |
| `ObsStoreHolderWitnesses` | `witness_transfer_stored_contexts` | `maxHeartbeats 4000000` |
| `ObsStoreHolderWitnesses` | `witness_transfer_needs_hxfer` | `maxHeartbeats 4000000` |
| `VTransferWitness` | `XW.ok` | `maxHeartbeats 4000000` |
| `VTransferWitness` | `XW.labels_eq` | `maxHeartbeats 4000000` |
| `VTransferWitness` | `XW.encapRun` | `maxHeartbeats 16000000` |
| `VTransferWitness` | `XW.dat` | `maxHeartbeats 8000000` |
| `VTransferWitnessOrder` | `XW.cons` | `maxHeartbeats 4000000` |
| `VTransferWitnessOrder` | `XW.exec` | `maxHeartbeats 8000000` |
| `VTransferWitnessOrder` | `XW.safe` | `synthInstance.maxSize 4096` ; `synthInstance.maxHeartbeats 400000` ; `maxHeartbeats 32000000` |
| `VTransferWitnessOrder` | `XW.ctl` | `maxHeartbeats 4000000` |
| `VTransferWitnessOrder` | `XW.bound` | `maxHeartbeats 4000000` |
| `VTransferWitnessOrder` | `XW.effectCorr` | `maxHeartbeats 16000000` |
| `VTransferWitnessOrder` | `XW.validityOnce` | `maxHeartbeats 16000000` |
| `VTransferWitnessOrder` | `XW.validityCorr` | `maxHeartbeats 16000000` |
| `VTransferWitnessOrder` | `XW.effectHandoff` | `maxHeartbeats 32000000` |
| `VTransferWitnessOrder` | `XW.mv_facts` | `maxHeartbeats 4000000` |
| `VTransferWitnessOrder` | `XW.rd_reads` | `maxHeartbeats 4000000` |
| `VTransferWitnessOrder` | `XW.wr_fixes` | `maxHeartbeats 4000000` |
| `VTransferWitnessOrder` | `XW.loc_reads` | `maxHeartbeats 4000000` |
| `VTransferWitnessOrder` | `XW.exit_ends` | `maxHeartbeats 4000000` |
| `VTransferWitnessOrder` | `XW.lastFix` | `maxHeartbeats 4000000` |
| `VTransferWitnessOrder` | `witness_transfer_unordered` | `maxHeartbeats 8000000` |
| `AcceptCentralCompose` | `ACS.witness_central_composed` | `synthInstance.maxSize 4096` |


## 3. Audit

### Comparaison exacte `S` contre la tête de code

Script de la demande, inchangé (SHA-256
`428bff4b952d53f2ef990d7d1eb506afa1ad10ae238ec7e5d9168fd99fdb4490`), lancé depuis `formal/` à la
tête de code, arbre propre et build fait, contre la base construite à part : code de sortie 0.
Lignes de synthèse, telles quelles :

```text
constants: base 80989, head 88650; declarations Ern.*: base 15017, head 22678
N: 7661 (not auxiliary: 3986)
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
N, M, A depending on Classical.choice: 2539
origins (U declarations carrying Classical.choice, used directly by N, M, A): 14 (not auxiliary: 14)
```

Lecture des compteurs, au-delà du code de sortie :

- M, Mt, A et R sont à 0 : toute déclaration de la base est U (15 017, dont 9 701 hors
  auxiliaires) ;
- U identiques aux noms liés ou aux annotations de liaison près seulement : 0 — les 15 017 sont
  strictement identiques ;
- déclarations dont le module a changé : 0 ;
- constantes externes : modifiées 0, présentes dans la seule tête 0, dans la seule base 0 ;
- N : 7 661 déclarations nouvelles depuis `S`, jalons 1 et 2 et formalisation de B1 compris, dont
  3 986 hors auxiliaires ; à `T1` elles étaient 6 793 (3 501). 868 sont dans les dix-huit
  modules de ce travail, dont 485 hors auxiliaires ;
- aucune déclaration N n'a d'axiome hors de `{propext, Quot.sound, Classical.choice}` ; aucune
  n'emploie directement une constante externe porteuse ; les deux calculs d'axiomes coïncident.

Aucun auxiliaire engendré à la demande n'a changé de module d'attribution entre `T1` et la tête
de code : la liste des N de `T1` est incluse, ligne pour ligne, dans celle de la tête
(6 793 lignes sur 6 793).

### Origines de `Classical.choice`

2 539 déclarations N dépendent de `Classical.choice`, toutes par héritage d'une déclaration de la
base ; 391 sont dans les dix-huit modules de ce travail. Les origines employées directement
sont quatorze, aucune auxiliaire :

```text
origin	Ern.ConcurrencyModel.acquire_classes	Ern.ConcurrencyModel.Outcomes
origin	Ern.ConcurrencyModel.loss_marker_modify	Ern.ConcurrencyModel.LossMarker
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

Treize sont celles de la phase B. **Une est nouvelle : `Ern.ConcurrencyModel.loss_marker_modify`**
(module `Ern.ConcurrencyModel.LossMarker`), théorème de la base, classe U. Il est employé
directement par un seul théorème nouveau, `effect_marker` (A128), qui en est l'application aux
effets de contenu. La demande admet une origine nouvelle si elle est une constante de la base ;
c'est le cas.

Aucune preuve nouvelle n'emploie `Classical.choice` par une constante externe : les raisonnements
par l'absurde passent par `Decidable.byContradiction` sur des propositions décidables, jamais par
`Classical.byContradiction`, `by_contra` ni `Exists.choose`.

### `#print axioms` des théorèmes nouveaux depuis `T1`

Sortie de `#print axioms` pour chacun des 227 théorèmes des dix-huit modules, relevée à la
tête de code par un fichier temporaire hors dépôt qui importe `Ern`. « aucun » : le théorème ne
dépend d'aucun axiome.

| Module | Théorème | Axiomes |
|---|---|---|
| `ObsStoreHolder` | `boot_holderInit` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `transfer_corr_inj` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `transfer_disjoint` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `store_target` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `endUse_init_fwd` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `lstep_init_fwd` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `lstep_target_init` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `lstep_holderInit` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `holderInit_of_append` | `propext` |
| `ObsStoreHolder` | `push_holderInit` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `fresh_holderInit` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `transfer_storedBy` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `transfer_storedBy_fwd` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `transfer_holderInit` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `transfer_storedUnique` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `transfer_vdomO_back` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `transfer_source_vdomO` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `step_storedRepr_transfer` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `storedBy_holder` | `propext` |
| `ObsStoreHolder` | `transfer_stored_follows` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `stored_follows_source` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `step_storedInv` | `propext`, `Quot.sound` |
| `ObsStoreHolder` | `ochain_storedInv` | `propext`, `Quot.sound` |
| `VEffects` | `vMode_modify` | `propext`, `Quot.sound` |
| `VEffects` | `invalidatesV_iff` | `propext`, `Quot.sound` |
| `VEffects` | `isTransfer_iff` | `propext` |
| `VEffects` | `classify_realized` | `propext`, `Quot.sound` |
| `VEffects` | `noAccess_realized` | `propext`, `Quot.sound` |
| `VEffects` | `ctxAt_olabels` | `propext` |
| `VEffects` | `transfer_step` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_usable_after` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_source_out` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_fixesV` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_readsVO` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_invalidatesV` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_reads_invalidates` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_vMode` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_effect_leaf` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_content` | `propext`, `Quot.sound` |
| `VEffects` | `accFix_store` | `propext`, `Quot.sound` |
| `VEffects` | `accFix_writeShared` | `propext`, `Quot.sound` |
| `VEffects` | `cap_of_hasRightFree` | `propext`, `Quot.sound` |
| `VEffects` | `encap_rights` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_cap` | `propext`, `Quot.sound` |
| `VEffects` | `store_cap` | `propext`, `Quot.sound` |
| `VEffects` | `endUse_cap` | `propext`, `Quot.sound` |
| `VEffects` | `issue_cap` | `propext`, `Quot.sound` |
| `VEffects` | `vconflict_incompat` | `propext`, `Quot.sound` |
| `VEffects` | `incompat_of_present` | aucun |
| `VEffects` | `effect_marker` | `propext`, `Classical.choice`, `Quot.sound` |
| `VEffects` | `effect_pair_hb` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_early_hb` | `propext`, `Quot.sound` |
| `VEffects` | `transfer_late_hb` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `vClass_classified` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `vClass_realized` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `vClass_logical` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `VConflictAt.touches` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `classified_access` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `unclassified_facts` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `vpair_ext_hb` | `propext`, `Classical.choice`, `Quot.sound` |
| `VCoherenceExt` | `vcoherent_of_pairs` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `vcoherence_ext` | `propext`, `Classical.choice`, `Quot.sound` |
| `VCoherenceExt` | `ochain_stay` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `lastFix_stays` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `vread_content_transfer` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `vaccessed_new` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `not_vaccessed_of_realized` | `propext`, `Quot.sound` |
| `VCoherenceExt` | `accepted_vcoherence_ext` | `propext`, `Classical.choice`, `Quot.sound` |
| `VValidity` | `classified_end_hb` | `propext`, `Quot.sound` |
| `VValidity` | `classified_end_lt` | `propext`, `Quot.sound` |
| `VEffectsCheck` | `readsB_of_reads` | `propext`, `Quot.sound` |
| `VEffectsCheck` | `touchesB_of_touches` | `propext`, `Quot.sound` |
| `VEffectsCheck` | `vconflictB_of` | `propext`, `Quot.sound` |
| `VEffectsCheck` | `fixesV_supp` | `propext`, `Quot.sound` |
| `VEffectsCheck` | `touch_lt` | `propext`, `Quot.sound` |
| `VEffectsCheck` | `validityCorr_of_check` | `propext`, `Quot.sound` |
| `VEffectsCheck` | `veffectCorr_of_check` | `propext`, `Quot.sound` |
| `VEffectsCheck` | `effectHandoff_of_check` | `propext`, `Quot.sound` |
| `VEffectsCheck` | `validityOnce_of_check` | `propext`, `Quot.sound` |
| `VEffectsCheck` | `readOf_eq` | `propext` |
| `VEffectsCheck` | `transferOf_eq` | `propext` |
| `AcceptFacts` | `SState.den_cons` | `propext`, `Quot.sound` |
| `AcceptFacts` | `RelyOf.of_guar` | aucun |
| `AcceptFacts` | `GuarOf.of_same` | `propext`, `Quot.sound` |
| `AcceptFacts` | `GuarOf.of_eq` | `propext`, `Quot.sound` |
| `AcceptFacts` | `usable_of_eff` | `propext`, `Quot.sound` |
| `AcceptFacts` | `leafOfUsable_of_eff` | `propext`, `Quot.sound` |
| `AcceptFacts` | `depsValid_of_usable` | `propext`, `Quot.sound` |
| `AcceptFacts` | `allows_eff_le` | `propext`, `Quot.sound` |
| `AcceptFacts` | `Held.get` | `propext` |
| `AcceptFacts` | `Held.intro` | `propext` |
| `AcceptFacts` | `Held.exerFree` | `propext`, `Quot.sound` |
| `AcceptFacts` | `Held.outside` | `propext`, `Quot.sound` |
| `AcceptFacts` | `Held.guar` | `propext`, `Quot.sound` |
| `AcceptFacts` | `exer_guar` | `propext`, `Quot.sound` |
| `AcceptFacts` | `init_guar` | `propext`, `Quot.sound` |
| `AcceptFacts` | `SState.inv_rely` | `propext`, `Quot.sound` |
| `AcceptFacts` | `SState.stable_obs` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptFacts` | `SState.den_env` | `propext`, `Quot.sound` |
| `AcceptFacts` | `SFact.Supported.mono` | `propext` |
| `AcceptGuar` | `lstep_read` | `propext`, `Quot.sound` |
| `AcceptGuar` | `lstep_readShared` | `propext`, `Quot.sound` |
| `AcceptGuar` | `lstep_store` | `propext`, `Quot.sound` |
| `AcceptGuar` | `guar_read` | `propext`, `Quot.sound` |
| `AcceptGuar` | `guar_readShared` | `propext`, `Quot.sound` |
| `AcceptGuar` | `guar_store` | `propext`, `Quot.sound` |
| `AcceptGuar` | `guar_write` | `propext`, `Quot.sound` |
| `AcceptGuar` | `guar_sharedWrite` | `propext`, `Quot.sound` |
| `AcceptGuar` | `guar_terminate` | `propext`, `Quot.sound` |
| `AcceptGuar` | `guar_cas` | `propext`, `Quot.sound` |
| `AcceptReady` | `Held.exerFree_observe` | `propext`, `Quot.sound` |
| `AcceptReady` | `Held.exercisable` | `propext`, `Quot.sound` |
| `AcceptReady` | `view_usable_deps` | `propext`, `Quot.sound` |
| `AcceptReady` | `read3Pre_of_facts` | `propext`, `Quot.sound` |
| `AcceptReady` | `writeSharedPre_of_facts` | `propext`, `Quot.sound` |
| `AcceptReady` | `controllerRestriction_quiet` | `propext`, `Quot.sound` |
| `AcceptReady` | `ready_read` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptReady` | `ready_readShared` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptReady` | `ready_store` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptReady` | `ready_read_facts` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptReady` | `ready_readShared_facts` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptReady` | `ready_store_facts` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptInv` | `OpPrem.under` | aucun |
| `AcceptInv` | `Derives.under` | aucun |
| `AcceptInv` | `domHyp_under` | aucun |
| `AcceptInv` | `acceptedInv_true` | aucun |
| `AcceptInv` | `AcceptedInv.accepted` | aucun |
| `AcceptInv` | `acceptedInv_sound` | `propext` |
| `AcceptInv` | `acceptedInv_transport` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptInv` | `acceptedInv_safeSteps` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptInv` | `acceptedInv_safeConcurrentTrace` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptInv` | `relyOf_compat` | aucun |
| `AcceptInv` | `relyOf_ends` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptInv` | `kInvCA_pres` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptStoreLimit` | `GuarOf.of_store` | `propext`, `Quot.sound` |
| `AcceptStoreLimit` | `RelyOf.of_store` | `propext`, `Quot.sound` |
| `AcceptStoreLimit` | `not_vinvO_none` | `propext` |
| `AcceptStoreLimit` | `not_ready_read_store` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptStoreLimit` | `not_opPrem_read_store` | `propext`, `Classical.choice`, `Quot.sound` |
| `ObsStoreHolderWitnesses` | `ochain_take` | `propext`, `Quot.sound` |
| `ObsStoreHolderWitnesses` | `OWS.run_chain` | `propext`, `Classical.choice`, `Quot.sound` |
| `ObsStoreHolderWitnesses` | `OWS.ini_kInvCA` | `propext`, `Classical.choice`, `Quot.sound` |
| `ObsStoreHolderWitnesses` | `OWS.ini_storedInv` | `propext`, `Classical.choice`, `Quot.sound` |
| `ObsStoreHolderWitnesses` | `witness_transfer_stored_applied` | `propext`, `Classical.choice`, `Quot.sound` |
| `ObsStoreHolderWitnesses` | `witness_transfer_stored_contexts` | `propext`, `Classical.choice`, `Quot.sound` |
| `ObsStoreHolderWitnesses` | `witness_transfer_needs_hxfer` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitness` | `XW.ok` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitness` | `XW.labels_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitness` | `XW.chain` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitness` | `XW.encapRun` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.len` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.stepAt_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.cons` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.exec` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.corr` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.safe` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.ctl` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.bound` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.effectCorr` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.validityOnce` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.validityCorr` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.effectHandoff` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.mv_req` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.mv_facts` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.mv_reads` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.rd_reads` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.wr_fixes` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.loc_reads` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.exit_ends` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.lastFix` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `XW.evs` | `propext` |
| `VTransferWitnessOrder` | `witness_transfer_read` | `propext`, `Classical.choice`, `Quot.sound` |
| `VTransferWitnessOrder` | `witness_transfer_unordered` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `orun_kInvCA` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `readOKO_of_observed` | `propext`, `Quot.sound` |
| `AcceptCentralSafe` | `domHyp_of_recs` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `IExec.erun_append` | `propext`, `Quot.sound` |
| `AcceptCentralSafe` | `IExec.etrace_append` | `propext`, `Quot.sound` |
| `AcceptCentralSafe` | `erun_end_unique` | `propext` |
| `AcceptCentralSafe` | `ACS.sup_A₁` | `propext` |
| `AcceptCentralSafe` | `ACS.sup_B₁` | `propext` |
| `AcceptCentralSafe` | `ACS.sup_A₂` | `propext` |
| `AcceptCentralSafe` | `ACS.sup_B₂` | `propext` |
| `AcceptCentralSafe` | `ACS.ref_A₁` | `propext` |
| `AcceptCentralSafe` | `ACS.ref_A₂` | `propext` |
| `AcceptCentralSafe` | `ACS.body₁_image` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `ACS.body₂_image` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `ACS.body₁_derives` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `ACS.body₂_derives` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `ACS.kinvA` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `ACS.facts₁` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `ACS.facts₂` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `ACS.witness_central_acceptedInv` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `ACS.witness_central_accepted_under` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralSafe` | `ACS.rely_not_total` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `obsStep?_getD` | `propext`, `Quot.sound` |
| `AcceptCentralChecks` | `safe_terminate_quiet` | `propext`, `Quot.sound` |
| `AcceptCentralChecks` | `acceptedInv_mid_recs` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `acceptedInv_transport_recs` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `ACS.rest_ok` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `ACS.rest_recs` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `ACS.rest_endsSafe` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `ACS.witness_central_runs` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `ACS.witness_unstable_exer` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `ACS.sD_no_guar` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `ACS.witness_ends_all_states` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `ACS.facts_sS` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `ACS.witness_end_breaks_fact` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralChecks` | `ACS.witness_twin_rejected` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptNoUncovered` | `noUncovered_of_ruleForm` | `propext`, `Quot.sound` |
| `AcceptNoUncovered` | `noUncoveredAt_of_ruleForm` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptNoUncovered` | `noUncoveredAt_store_iff` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptNoUncovered` | `orun_observedFree` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptNoUncovered` | `ACS.cfgA_no_stored` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptNoUncovered` | `ACS.witness_noUncovered` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralCompose` | `ow_acceptedInv_compose` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralCompose` | `ACS.labelsP_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralCompose` | `ACS.creations_safeSteps` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralCompose` | `ACS.sched_split` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralCompose` | `ACS.tr_split` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralCompose` | `ACS.central_exec` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralCompose` | `ACS.central_ctl` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptCentralCompose` | `ACS.witness_central_composed` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptTransferWitness` | `ow_acceptedInv_vcoherence_ext` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptTransferWitness` | `ACS.witness_central_vcoherent` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptTransferWitness` | `XA.witness_transfer_not_accepted` | `propext`, `Classical.choice`, `Quot.sound` |
| `AcceptTransferWitness` | `XA.witness_transfer_read_not_ready` | `propext`, `Classical.choice`, `Quot.sound` |


## 4. Prémisses nommées et définitions E29 à E37

Pour chaque définition : le texte source, la signature élaborée (`#check`, tous paramètres et
instances visibles), la décision de représentation, le témoin d'habitation et, s'il existe, celui
de la nécessité. Les prémisses reprises de la livraison précédente (`VCovered`, `VFrame`, `HXfer`,
`SharedWriteFreeO`, `ConcurrentWF`, `StoredUnique`, `NoReuse`, `SafeSteps`, `EndsSafe`, `DomHyp`,
`NoUncoveredObservedEffect`, les neuf champs gardés de `SafeConcurrentTrace`, `CtlAtomic`,
`DDSound`, `StaticsOK`, `Corresponds`) sont employées telles quelles ; aucune n'est modifiée.

### Tableau de synthèse

| Prémisse ou définition | Statut après ce travail | Habitation non triviale | Nécessité |
|---|---|---|---|
| `HolderInit` (E29) | **prouvée** le long de toute chaîne depuis l'état initial, hors `spawn` par valeur (A121, A124) : elle cesse d'être une prémisse pour ces chaînes ; elle reste une hypothèse des énoncés à un pas (A122, A123) | `witness_transfer_stored_contexts` : deux contextes, la feuille 5 détient l'autorité 1 avant le `transfer` du contexte 1 | aucun témoin : la prémisse est un invariant depuis l'amorçage, aucun état atteint ne la viole |
| `VEffectCorr` (E31) | prémisse | `witness_transfer_read` (trois contextes) ; champs exercés : `cov`, `fix`, `read`, `validity`. Les champs `realized` et `logical` ne portent sur aucun pas de ce témoin | aucun témoin |
| `ValidityOnce` | **prémisse posée en plus** (A131, A132) | `witness_transfer_read` : le champ `ends` porte sur la sortie de cadre du pas 5 ; le champ `birth` ne porte sur aucun pas | aucun témoin |
| `EffectHandoff` (E32) | prémisse | `witness_transfer_read` : quatre paires de contextes distincts | **`witness_transfer_unordered`** (A136) |
| `ValidityCorr` (E33) | prémisse, posée parce que A131 la demande ; elle n'entre pas dans A132 | `witness_transfer_read` : lecture de la feuille 7 (pas 4) et fin de validité (pas 5), dans une exécution à trois contextes | aucun témoin : dans un même contexte `po` donne déjà l'ordre |
| Faits de E34, fait `quiet` | définitions ; `quiet` est **un fait posé en plus** | les états d'analyse `ACS.A₁`, `ACS.A₂` du témoin central | `ACS.witness_unstable_exer` : un fait hors de la condition de stabilité est instable |
| `GuarOf`, `RelyOf` (E35) | définitions ; la clause `wf` est **posée en plus** | `ACS.witness_central_acceptedInv` ; le rely n'est pas total (`ACS.rely_not_total`) | — |
| Invariant commun de E36 | `AcceptedInv`, avec l'invariant du noyau `KInvCA` comme instance | `ACS.witness_central_acceptedInv` : trois contextes, `entry` et `pres` établies | `ACS.witness_ends_all_states` : sans l'invariant, `ends` échoue (sur un état non atteint) |
| `NoUncoveredAt` (E37) | **prouvée** pour les formes des règles d'instance (`noUncoveredAt_of_ruleForm`) : elle ne contraint aucune d'elles | `ACS.witness_noUncovered` : les quatre points de requête du témoin central | `witness_obs_sync_store` (livraison précédente) montre la nécessité de `NoUncoveredObservedEffect` ; `noUncoveredAt_store_iff` dit quand la prémisse au point de requête tient pour un O8 |

Critère de non-vacuité de la demande (une exécution d'au moins deux contextes, la prémisse
portant sur un pas ou une paire réels) : rempli pour chaque ligne par le témoin cité. Deux
réserves, dites ici une fois : les champs `realized` et `logical` de `VEffectCorr` et le champ
`birth` de `ValidityOnce` ne sont exercés par aucun témoin : l'exécution sur laquelle ces deux
prémisses sont établies ne contient ni O8, ni `issue`, ni fin d'usage, ni début de validité avec
contenu. Ils sont donc habités sans être éprouvés. Les effets de cette exécution, mesurés par
évaluation, sont en section 7.

### E29 — `HolderInit`

**`HolderInit`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 37 à 41. Déclaration entière :

```lean
/-- `HolderInit` (B1.4.3, P09; Spec 1 §65.2, §65 `ok` effect, §77.2): the place that holds an
active derived authority is a leaf of the place structure, and this leaf is `Init`. Usability is
not part of it. -/
def HolderInit (s : SC) : Prop :=
  ∀ l a, StoredBy s l a → (l < s.P.length ∧ isLeaf s.P l) ∧ s.I l = .init
```

Sortie de `#check @Ern.ControlFlow.HolderInit` :

```text
HolderInit : SC → Prop
```


Décision de représentation : la définition ajoute au contenu de la demande que la feuille
détentrice est une feuille de la structure de places (`l < s.P.length ∧ isLeaf s.P l`). La preuve
de A123 la demande : un `transfer` déplace toute partie de la source, et Spec 1 §63.3 ne parle
que de feuilles ; sans cette clause, une « feuille » détentrice hors structure n'a pas de
correspondante. L'utilisabilité n'est pas ajoutée : aucune preuve ne la demande.

Les quatre invariants de la couche passive sont réunis sous un nom, pour A124 :

**`StoredInv`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 564 à 569. Déclaration entière :

```lean
/-- The four invariants of the logical store and of the stored authorities (B1.4.1.4; B1.4.3,
P09): the domain invariant, the passive representation, the uniqueness of the stored authority
of a leaf, and `HolderInit`. -/
def StoredInv (rep : Nat → Nat) (ks : KShared) (st : EState) : Prop :=
  VInvO ks st.1.1 st.2 ∧ StoredRepr rep ks st.1.1 st.2 ∧ StoredUnique st.1.1 ∧
    HolderInit st.1.1
```

Sortie de `#check @Ern.ControlFlow.StoredInv` :

```text
StoredInv : (Nat → Nat) → KShared → EState → Prop
```


### E30 — effets de contenu, classes et modes

Les effets restent ceux de `VCoherence` (`ObsRec.FixesV`, `ObsRec.ReadsVO`,
`ObsRec.InvalidatesV`, `xferSource`), non modifiés. Ajouts :

**`ObsRec.vMode`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 39 à 42. Déclaration entière :

```lean
/-- The mode a step employs on a leaf of the store (B1.4.1.4; C43): `Modify` when it fixes or
invalidates it, `Observe` when it only reads its content. -/
def ObsRec.vMode (ks : KShared) (x : ObsRec ks K) (l : Nat) : Mode :=
  if x.FixesV ks l ∨ x.InvalidatesV ks l then .modify else .observe
```

Sortie de `#check @Ern.ControlFlow.ObsRec.vMode` :

```text
@ObsRec.vMode : {K : TyContract} → (ks : KShared) → ObsRec ks K → Nat → Mode
```

**`ObsRec.EndsValidityV`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 52 à 55. Déclaration entière :

```lean
/-- The step ends the validity of the storage of the leaf `l` (C27): the leaf is in the domain
of the store before it and its place is not usable after it. -/
def ObsRec.EndsValidityV (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  VDomO ks x.pre.1.1 l ∧ ¬ x.post.1.1.flat.Usable l
```

Sortie de `#check @Ern.ControlFlow.ObsRec.EndsValidityV` :

```text
@ObsRec.EndsValidityV : {K : TyContract} → (ks : KShared) → ObsRec ks K → Nat → Prop
```

**`ObsRec.LeavesV`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 57 à 60. Déclaration entière :

```lean
/-- The leaf `l` leaves the domain of the store by the step and its place stays usable (C27;
Spec 1 §63, §69): it is `Moved` or not initialized, and no validity ends. -/
def ObsRec.LeavesV (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  x.InvalidatesV ks l ∧ x.post.1.1.flat.Usable l
```

Sortie de `#check @Ern.ControlFlow.ObsRec.LeavesV` :

```text
@ObsRec.LeavesV : {K : TyContract} → (ks : KShared) → ObsRec ks K → Nat → Prop
```

**`ObsRec.BeginsValidityV`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 62 à 65. Déclaration entière :

```lean
/-- The step begins the validity of the storage of the leaf `l` with a content (C27): the leaf
is in the domain of the store after it and its place is not usable before it. -/
def ObsRec.BeginsValidityV (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  VDomO ks x.post.1.1 l ∧ ¬ x.pre.1.1.flat.Usable l
```

Sortie de `#check @Ern.ControlFlow.ObsRec.BeginsValidityV` :

```text
@ObsRec.BeginsValidityV : {K : TyContract} → (ks : KShared) → ObsRec ks K → Nat → Prop
```

**`ObsRec.Touches`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 67 à 70. Déclaration entière :

```lean
/-- The step has an effect of content on the leaf `l` (B1.4.1.4): it fixes it, reads it or
invalidates it. -/
def ObsRec.Touches (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  x.FixesV ks l ∨ x.ReadsVO ks l ∨ x.InvalidatesV ks l
```

Sortie de `#check @Ern.ControlFlow.ObsRec.Touches` :

```text
@ObsRec.Touches : {K : TyContract} → (ks : KShared) → ObsRec ks K → Nat → Prop
```

**`EReq.Realized`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 94 à 102. Déclaration entière :

```lean
/-- The requests whose effect of content is that of the realization of an operation that the
reference classifies as no access (C36–C39, C48; `classify_unclassified`): the transfer, the
storage of an authority, `issue` and the by-value context creation. -/
def EReq.Realized : EReq → Bool
  | .kernel (.transfer _ _) _ => true
  | .kernel (.store _ _) _ => true
  | .issue .. => true
  | .spawnVal .. => true
  | _ => false
```

Sortie de `#check @Ern.ControlFlow.EReq.Realized` :

```text
EReq.Realized : EReq → Bool
```

**`EReq.IsTransfer`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 104 à 107. Déclaration entière :

```lean
/-- The transfers (Spec 1 §63). -/
def EReq.IsTransfer : EReq → Bool
  | .kernel (.transfer _ _) _ => true
  | _ => false
```

Sortie de `#check @Ern.ControlFlow.EReq.IsTransfer` :

```text
EReq.IsTransfer : EReq → Bool
```

**`VClass`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 116 à 124. Déclaration entière :

```lean
/-- The classes of an effect of content (B1.4.1.4; C27, C36): carried by a classified access;
effect of the realization of an operation that has no classified access; beginning or end of the
validity of the storage; purely logical. -/
inductive VClass where
  | classified
  | realized
  | validity
  | logical
deriving DecidableEq, Repr
```

Sortie de `#check @Ern.ControlFlow.VClass` :

```text
VClass : Type
```

**`ObsRec.vClass`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 126 à 131. Déclaration entière :

```lean
/-- The class of the effect of a step on a leaf (B1.4.1.4; C27, C36). -/
def ObsRec.vClass (ks : KShared) (x : ObsRec ks K) (l : Nat) : VClass :=
  if x.EndsValidityV ks l ∨ x.BeginsValidityV ks l then .validity
  else if x.req.Realized then .realized
  else if x.InvalidatesV ks l then .logical
  else .classified
```

Sortie de `#check @Ern.ControlFlow.ObsRec.vClass` :

```text
@ObsRec.vClass : {K : TyContract} → (ks : KShared) → ObsRec ks K → Nat → VClass
```

**`NoAccessOn`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 133 à 136. Déclaration entière :

```lean
/-- Step `i` has no classified access to the leaf `l` (C36, C38, C39). -/
def NoAccessOn (ks : KShared) (L : MutexLayout) (Rc : CtlOrders) (σ : Nat → RefState)
    (lbls : List Label) (i l : Nat) : Prop :=
  ∀ ax, StepAccess ks L Rc σ lbls i ax → ax.leaf ≠ l
```

Sortie de `#check @Ern.ControlFlow.NoAccessOn` :

```text
NoAccessOn : KShared → MutexLayout → CtlOrders → (Nat → RefState) → List Label → Nat → Nat → Prop
```


Décisions de représentation :

- la **classe** est une fonction du pas et de la feuille, par priorité : (c) validité si le pas
  termine ou commence la validité du stockage de la feuille ; sinon (b) si la requête est de
  `EReq.Realized` ; sinon (d) logique si le pas invalide la feuille ; sinon (a). La classe (a)
  est donc la valeur par défaut : elle n'a de sens que sous `ObsRec.Touches`. La demande parle
  de « la classe de chaque effet » ; un pas qui lit et invalide la même feuille (un `transfer`
  sur sa source) reçoit ici une seule classe pour la feuille ;
- la **séparation de l'invalidation** est `EndsValidityV` (la place n'est plus utilisable après
  le pas) contre `LeavesV` (elle le reste) ; `invalidatesV_iff` dit qu'une invalidation est l'une
  ou l'autre. La fin d'usage (Spec 1 §69) est du second côté : la précision demandée pour A131
  est tenue par cette séparation ;
- `BeginsValidityV` n'est pas dans la demande : elle est posée pour dire qu'aucun théorème
  n'utilise L1 (section 5, A131) et pour le champ `birth` de `ValidityOnce` ;
- le **mode employé** est `Modify` dès que le pas fixe ou invalide, `Observe` sinon ;
- `NoAccessOn` dit qu'un pas n'a aucun accès classé à la feuille ; c'est la forme sous laquelle
  « un membre au moins n'a pas d'accès classé » est écrit dans E32.

### E31 — `VEffectCorr`, et la prémisse `ValidityOnce` posée en plus

**`VEffectCorr`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 34 à 62. Déclaration entière :

```lean
/-- Named premise `VEffectCorr` (B1.4.1.4; C27–C29, C36, C43, C50): the correspondence of the
effects of content, by class.

* `cov`: every step with an effect has an event (`VCovered`).
* `fix`, `read`: an effect of the class of the classified accesses has the corresponding
  classified access of the reference; it is `VAccessed` restricted to that class.
* `realized`: a step of `EReq.Realized` other than a transfer has, on a leaf on which it has an
  effect, the capability `Modify`, and it fixes or invalidates the leaf. For a transfer both are
  theorems (`transfer_cap`, `transfer_vMode`) and the premise asks nothing.
* `logical`: a step that takes a leaf out of the domain with no end of validity, and that is not
  of `EReq.Realized`, has the capability `Modify` on the leaf and no classified access to it.
* `validity`: a step that ends the validity of the storage of a leaf has no classified access to
  the leaf.

No field relates two steps, and none mentions `hb`. -/
structure VEffectCorr {E : Type} (ks : KShared) (L : MutexLayout) (Rc : CtlOrders)
    (σ : Nat → RefState) (steps : List (ObsRec ks K)) (ρ : StepEvents E) : Prop where
  cov : VCovered ks steps ρ
  fix : ∀ i x l, steps[i]? = some x → x.FixesV ks l → x.vClass ks l = .classified →
    AccFix ks L Rc σ (olabels steps) i l
  read : ∀ i x l, steps[i]? = some x → x.ReadsVO ks l → x.vClass ks l = .classified →
    AccRead ks L Rc σ (olabels steps) i l
  realized : ∀ i x l, steps[i]? = some x → x.Touches ks l → x.vClass ks l = .realized →
    x.req.IsTransfer = false →
    cap (σ i).1 (σ i).2.1 x.ctx l = some .modify ∧ (x.FixesV ks l ∨ x.InvalidatesV ks l)
  logical : ∀ i x l, steps[i]? = some x → x.vClass ks l = .logical →
    cap (σ i).1 (σ i).2.1 x.ctx l = some .modify ∧ NoAccessOn ks L Rc σ (olabels steps) i l
  validity : ∀ i x l, steps[i]? = some x → x.EndsValidityV ks l →
    NoAccessOn ks L Rc σ (olabels steps) i l
```

Sortie de `#check @Ern.ControlFlow.VEffectCorr` :

```text
@VEffectCorr : {K : TyContract} →
  {E : Type} → (ks : KShared) → MutexLayout → CtlOrders → (Nat → RefState) → List (ObsRec ks K) → StepEvents E → Prop
```


Lecture par classe : (a) `fix` et `read` sont `VAccessed` restreinte aux effets de classe (a) ;
(b) pour un `transfer` la prémisse ne demande rien, la capacité et le mode étant des théorèmes
(`transfer_cap`, `transfer_vMode`) ; pour les autres requêtes de `EReq.Realized` le champ
`realized` demande la capacité `Modify` et que l'effet soit une fixation ou une invalidation —
c'est ce que A137 n'établit pas ; (c) `validity` demande l'absence d'accès classé ; ce que la
correspondance des événements de validité demande est dans `ValidityCorr`, à part ; (d) `logical`
demande la capacité `Modify` et l'absence d'accès classé. Aucun champ ne relie deux pas ni ne
mentionne `hb` : aucun ordre entre contextes ne découle de cette prémisse.

Écart à la demande : pour (d), « le représentant logique et sa relation au contenu » n'est pas
représenté par un objet ; la prémisse dit seulement que le pas a la capacité et n'a pas d'accès.

**`ValidityOnce`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 64 à 74. Déclaration entière :

```lean
/-- Named premise `ValidityOnce` (C27, C47; Spec 1 §40), on the states of the steps only.

* `ends`: no step has an effect on a leaf after the step that ends the validity of its storage.
* `birth`: the steps that have an effect on a leaf whose storage a step begins with a content
  are steps of the context of that step. It restricts the fragment: a storage that begins with
  a content and that another context then uses is outside it. -/
structure ValidityOnce (ks : KShared) (steps : List (ObsRec ks K)) : Prop where
  ends : ∀ (i j : Nat) (x y : ObsRec ks K) (l : Nat), i < j → steps[i]? = some x →
    steps[j]? = some y → x.EndsValidityV ks l → ¬ y.Touches ks l
  birth : ∀ (i j : Nat) (x y : ObsRec ks K) (l : Nat), steps[i]? = some x →
    steps[j]? = some y → x.BeginsValidityV ks l → y.Touches ks l → x.ctx = y.ctx
```

Sortie de `#check @Ern.ControlFlow.ValidityOnce` :

```text
@ValidityOnce : {K : TyContract} → (ks : KShared) → List (ObsRec ks K) → Prop
```


`ValidityOnce` n'est pas dans la demande. Elle porte sur les états des pas seulement, sans
événement ni `hb`. `ends` dit qu'aucun pas n'a d'effet sur une feuille après la fin de validité
de son stockage : c'est un fait de machine attendu (une place qui n'est plus utilisable ne le
redevient pas), non prouvé ici en général. `birth` restreint le fragment : un stockage qui
commence avec un contenu et qu'un autre contexte emploie ensuite est hors du fragment. Elle ne
coïncide avec aucune conclusion d'ordre : elle exclut des paires, elle n'en ordonne pas.

### E32 — `EffectHandoff`

**`EffHandoff`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 459 à 468. Déclaration entière :

```lean
/-- The ordered handoff of the steps `i` and `j` at the leaf `l` and the mode `m` (C45, C46), on
the model of `PairHandoff` and with no access: for the events `a` of step `i` and `d` of step
`j`, there is a first step `r`, `i ≤ r < j`, at the end of which the capability on `l` of the
context of step `i` is compatible with `m` under the `Modify` criterion of C43; step `r` has an
event `b`; and `hb(b, d)`. The existence of the marker is part of the obligation (C46). -/
def EffHandoff {E U V S : Type} (σ : Nat → RefState) (lbls : List Label)
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (i j l : Nat) (m : Mode) : Prop :=
  ∀ a d, ρ.ev i = some a → ρ.ev j = some d →
    ∃ r, r < j ∧ FirstCompatible IncompatModify σ i (ctxAt lbls i) l m r ∧
      ∃ b, ρ.ev r = some b ∧ G.HB b d
```

Sortie de `#check @Ern.ControlFlow.EffHandoff` :

```text
@EffHandoff : {E U V S : Type} →
  (Nat → RefState) → List Label → Graph E Nat U V S → StepEvents E → Nat → Nat → Nat → Mode → Prop
```

**`EffectHandoff`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 470 à 484. Déclaration entière :

```lean
/-- Named premise `EffectHandoff` (C43, C45, C46; B1.4.1.4), of the form of `HandoffOrdered`
(C51 item 2(f)), which it neither modifies nor replaces for the pairs of classified accesses:
every pair `i < j` of steps of distinct contexts in conflict on a leaf `l`, one member of which
has no classified access to `l`, and such that the capability on `l` of the context of `i` in
the state of `i` is incompatible with the mode `j` employs, has its handoff ordered. The premise
bears on the loss marker, not on the two steps: the marker is the step `i` only when `i` itself
makes the capability compatible. -/
def EffectHandoff {E U V S : Type} (ks : KShared) (L : MutexLayout) (Rc : CtlOrders)
    (σ : Nat → RefState) (steps : List (ObsRec ks K)) (G : Events.Graph E Nat U V S)
    (ρ : StepEvents E) : Prop :=
  ∀ i j x y l, i < j → steps[i]? = some x → steps[j]? = some y → x.ctx ≠ y.ctx →
    VConflictAt ks x y l →
    (NoAccessOn ks L Rc σ (olabels steps) i l ∨ NoAccessOn ks L Rc σ (olabels steps) j l) →
    IncompatModify (cap (σ i).1 (σ i).2.1 x.ctx l) (y.vMode ks l) →
    EffHandoff σ (olabels steps) G ρ i j l (y.vMode ks l)
```

Sortie de `#check @Ern.ControlFlow.EffectHandoff` :

```text
@EffectHandoff : {K : TyContract} →
  {E U V S : Type} →
    (ks : KShared) →
      MutexLayout → CtlOrders → (Nat → RefState) → List (ObsRec ks K) → Graph E Nat U V S → StepEvents E → Prop
```


Forme : celle de `PairHandoff` et de `HandoffOrdered` (C51 item 2(f)), sans accès : la capacité
est lue par `cap` dans l'état du pas précoce, le mode est celui que le pas tardif emploie.
`HandoffOrdered` n'est ni modifiée ni remplacée : pour une paire de deux accès classés, la
prémisse ne demande rien.

**Ce sur quoi elle porte.** Sur le marqueur de perte de capacité du contexte du pas précoce, et
sur l'événement du pas tardif : `hb(b, d)` où `b` est l'événement du marqueur `r`. Elle ne porte
pas sur la paire `(a, d)` à ordonner, sauf si `r = i`. Dans ce cas `b = a` et la prémisse est la
conclusion. Le constat de A130 (section 5) : sur les quatre paires du témoin, le marqueur est un
pas strictement ultérieur ; aucun cas de coïncidence n'a été rencontré ; aucun n'est exclu en
général, la référence ne classant ni `transfer`, ni O8, ni `issue` parmi les étiquettes inertes.
L'existence du marqueur fait partie de l'obligation (C46).

### E33 — `ValidityCorr`

**`ValidityCorr`** — `formal/Ern/ControlFlow/VValidity.lean`, lignes 36 à 49. Déclaration entière :

```lean
/-- **`ValidityCorr`** (C27, C29, C47, C51; exported obligation `OB-C20`), a named premise, for
the storage identities `sid` of the events and the storage identity `ι` of each leaf:

* `access`: the event of a step that reads or fixes the leaf `l` by a classified access is an
  access event whose storage identity is that of `l`;
* `ends`: the event of a step that ends the validity of the storage of `l` is the end-validity
  event of that identity. -/
structure ValidityCorr {E U V S : Type} (ks : KShared) (steps : List (ObsRec ks K))
    (G : Events.Graph E Nat U V S) (ρ : StepEvents E) (sid : E → S) (ι : Nat → S) : Prop where
  access : ∀ (i : Nat) (x : ObsRec ks K) (l : Nat) (a : E), steps[i]? = some x →
    (x.FixesV ks l ∨ x.ReadsVO ks l) → x.vClass ks l = .classified → ρ.ev i = some a →
    G.IsAcc a ∧ sid a = ι l
  ends : ∀ (i : Nat) (x : ObsRec ks K) (l : Nat) (a : E), steps[i]? = some x →
    x.EndsValidityV ks l → ρ.ev i = some a → G.EndOf a (ι l)
```

Sortie de `#check @Ern.ControlFlow.ValidityCorr` :

```text
@ValidityCorr : {K : TyContract} →
  {E U V S : Type} → (ks : KShared) → List (ObsRec ks K) → Graph E Nat U V S → StepEvents E → (E → S) → (Nat → S) → Prop
```


Posée parce que A131 la demande pour employer `LifetimeOrdered`. Elle porte sur des événements
de validité et d'accès, non sur un ordre : c'est une correspondance. Elle n'entre dans aucune
prémisse de `vcoherence_ext`. Limite : `StepEvents` donne un événement par pas ; une sortie de
cadre qui termine plusieurs stockages, ou un accès classé à des feuilles de plusieurs stockages,
n'a pas d'événement qui la satisfasse (section 11).

### E34 — faits d'analyse sur l'état de la référence

**`RFact`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 31 à 47. Déclaration entière :

```lean
/-- A fact on the state of the reference (B1.7, P31, P33):

* `held a c`: the authority `a` is active and held by the current frame of the context `c`
  (Spec 1 §43, base case; C2);
* `exer a m l`: the effective mode of `a` on the leaf `l` permits `m` (Spec 1 §43);
* `anchors l`: the anchors of every place that contains `l` are valid (Spec 1 §44, §66.3);
* `init l`: the leaf `l` is `Init` (Spec 1 §66.1);
* `usable l`: the leaf `l` belongs to a usable place (Spec 1 §66.1);
* `quiet`: the registry of synchronization entries is empty (C12), so that no authority is the
  `guarded` authority of a live entry (C22.6) and no leaf is a controller (C22.4). -/
inductive RFact where
  | held (a c : Nat)
  | exer (a : Nat) (m : Mode) (l : Nat)
  | anchors (l : Nat)
  | init (l : Nat)
  | usable (l : Nat)
  | quiet
```

Sortie de `#check @Ern.ControlFlow.RFact` :

```text
RFact : Type
```

**`Held`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 49 à 53. Déclaration entière :

```lean
/-- The authority `a` is active and held by the current frame of the context `c`, which has one
(Spec 1 §43, base case; C2). -/
def Held (s : SC) (a c : Nat) : Prop :=
  s.stk c ≠ [] ∧
    OptP (s.A[a]?) (fun y => y.active = true ∧ y.holder = .frame ((s.stk c).headD 0)) False
```

Sortie de `#check @Ern.ControlFlow.Held` :

```text
Held : SC → Nat → Nat → Prop
```

**`RFact.den`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 57 à 64. Déclaration entière :

```lean
/-- What a fact on the state of the reference denotes (B1.7, P31). -/
def RFact.den : RFact → RefState → Prop
  | .held a c, s => Held s.1 a c
  | .exer a m l, s => Allows (effective s.1.flat a l) m
  | .anchors l, s => DepsValid s.1.flat l
  | .init l, s => s.1.I l = .init
  | .usable l, s => LeafOfUsable s.1.flat l
  | .quiet, s => s.2.1 = []
```

Sortie de `#check @Ern.ControlFlow.RFact.den` :

```text
RFact.den : RFact → RefState → Prop
```

**`SFact`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 72 à 76. Déclaration entière :

```lean
/-- The facts of an analysis state (B1.7, P31): a fact of `Fact`, or a fact on the state of the
reference. -/
inductive SFact (K : TyContract) where
  | base (f : Fact K)
  | ref (r : RFact)
```

Sortie de `#check @Ern.ControlFlow.SFact` :

```text
SFact : TyContract → Type
```

**`SFact.den`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 80 à 83. Déclaration entière :

```lean
/-- What a fact denotes: a predicate on the environment and the state. -/
def SFact.den : SFact K → Env → EState → Prop
  | .base f, e, s => f.den e s
  | .ref r, _, s => r.den s.1
```

Sortie de `#check @Ern.ControlFlow.SFact.den` :

```text
@SFact.den : {K : TyContract} → SFact K → Env → EState → Prop
```

**`SState`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 85 à 86. Déclaration entière :

```lean
/-- A finite analysis state: a list of facts. -/
abbrev SState (K : TyContract) : Type := List (SFact K)
```

Sortie de `#check @Ern.ControlFlow.SState` :

```text
SState : TyContract → Type
```

**`SState.den`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 88 à 89. Déclaration entière :

```lean
/-- What a finite analysis state denotes: every fact holds. -/
def SState.den (A : SState K) : Env → EState → Prop := fun e s => ∀ f ∈ A, f.den e s
```

Sortie de `#check @Ern.ControlFlow.SState.den` :

```text
@SState.den : {K : TyContract} → SState K → Env → EState → Prop
```

**`SState.inv`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 91 à 94. Déclaration entière :

```lean
/-- What a finite analysis state denotes on the states of the kernel invariant (C20): every fact
holds and the state satisfies the invariant. The invariant is not a fact of the vocabulary: it is
not decided on a state. -/
def SState.inv (A : SState K) : Env → EState → Prop := fun e s => KInvCA s.1.1 ∧ A.den e s
```

Sortie de `#check @Ern.ControlFlow.SState.inv` :

```text
@SState.inv : {K : TyContract} → SState K → Env → EState → Prop
```

**`SFact.Supported`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 259 à 274. Déclaration entière :

```lean
/-- A fact bears on what the context `c` holds (B1.7, P33): the exact condition under which it is
kept by the rely of `c`.

* a fact of `Fact` reads the environment only;
* `held a c'` is a fact of the context itself;
* `exer a m l` is on an authority that the analysis state says `c` holds;
* `init l`, `usable l` and `anchors l` are on a leaf on which such an authority has a present
  effective mode, by a fact of the analysis state;
* `quiet` has no condition. -/
def SFact.Supported (c : Nat) (A : SState K) : SFact K → Prop
  | .base f => f.isLocal = true
  | .ref (.held _ c') => c' = c
  | .ref (.exer a _ _) => .ref (.held a c) ∈ A
  | .ref (.anchors l) | .ref (.init l) | .ref (.usable l) =>
    ∃ a m, .ref (.held a c) ∈ A ∧ .ref (.exer a m l) ∈ A
  | .ref .quiet => True
```

Sortie de `#check @Ern.ControlFlow.SFact.Supported` :

```text
@SFact.Supported : {K : TyContract} → Nat → SState K → SFact K → Prop
```


Décisions de représentation :

- le vocabulaire `RFact` est nouveau et prolonge `Fact` par la somme `SFact`, sans modifier
  `Fact`. Un état d'analyse est une liste finie de faits ;
- chaque fait de `RFact` se décide sur un état donné (instance `Decidable (f.den s)`) ;
- « le mode effectif est `m` et l'autorité est exerçable sur `l` » est le seul fait `exer a m l`,
  lu comme : le mode effectif de `a` sur `l` permet `m`. L'exerçabilité au sens de Spec 1 §43 en
  découle pour une autorité que le contexte tient par son cadre courant (`Held.exercisable`) ;
- **fait posé en plus : `quiet`**, le registre des entrées de synchronisation est vide. Il n'est
  pas un fait sur `S_C` : il lit le registre de la Spec 2. Les trois règles de `Ready` le
  demandent, pour que nulle autorité ne soit la `guarded` d'une entrée vivante (C22.6) et nulle
  feuille un contrôleur (C22.4). Il restreint le fragment : un programme qui crée un mutex est
  hors de ces règles ;
- `usable` et `anchors` sont dans le vocabulaire mais aucun état d'analyse des témoins ne les
  contient : ils découlent de l'invariant du noyau et de `exer` dans chaque état
  (`leafOfUsable_of_eff`, `depsValid_of_usable`). Ce sont des prémisses qui cessent d'en être ;
- **l'invariant du noyau `KInvCA` (C20) n'est pas un fait** : il ne se décide pas sur un état.
  `SState.inv` le pose comme conjoint de la dénotation. C'est un état d'analyse au sens du
  jugement, non une énumération d'états : il vaut de tout état atteint (`orun_kInvCA`).

### E35 — `GuarOf` et `RelyOf`

**`GuarOf`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 103 à 127. Déclaration entière :

```lean
/-- **The guarantee of the context `d`** (B1.7, P33): what a step of `d` may change in the state,
read from its rights.

* `wf`: it keeps the kernel invariant (C20);
* `reg`: it leaves the registries as they are;
* `stacks`: it leaves the local stack of every other context as it is (C2, C3);
* `auth`: it neither ends nor changes the own mode, the holder or the footprint of an authority
  held by a frame that is not one of its own (Spec 1 §42, §43);
* `eff`: it does not lower the effective mode of such an authority (Spec 1 §43; C45);
* `init`: a leaf that is `Init` stays so, unless an authority attributable to `d` has the
  effective mode `Modify` on it (Spec 1 §43; C43).

It reads neither a graph, nor a schedule, nor a property of a trace. -/
structure GuarOf (d : Nat) (s s' : EState) : Prop where
  wf : KInvCA s.1.1 → KInvCA s'.1.1
  reg : s'.1.2 = s.1.2
  stacks : ∀ c, c ≠ d → s'.1.1.stk c = s.1.1.stk c
  auth : ∀ (u : Nat) (y : Authority) (g : Nat), s.1.1.A[u]? = some y → y.holder = .frame g →
    g ∉ s.1.1.stk d → ∃ y', s'.1.1.A[u]? = some y' ∧ y'.active = y.active ∧ y'.mode = y.mode ∧
      y'.holder = y.holder ∧ y'.footprint = y.footprint
  eff : ∀ (u : Nat) (y : Authority) (g : Nat) (m : Mode) (l : Nat), s.1.1.A[u]? = some y →
    y.holder = .frame g → g ∉ s.1.1.stk d → Allows (effective s.1.1.flat u l) m →
    Allows (effective s'.1.1.flat u l) m
  init : ∀ l, s.1.1.I l = .init → s'.1.1.I l = .init ∨
    ∃ a, UnrestrictedAttr s.1.1 d a .modify ∧ effective s.1.1.flat a l = some .modify
```

Sortie de `#check @Ern.ControlFlow.GuarOf` :

```text
GuarOf : Nat → EState → EState → Prop
```

**`RelyOf`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 129 à 131. Déclaration entière :

```lean
/-- **The rely of the context `c`** (B1.7, P33): what `c` supposes of the other contexts, the
guarantee of one of them. -/
def RelyOf (c : Nat) (s s' : EState) : Prop := ∃ d, d ≠ c ∧ GuarOf d s s'
```

Sortie de `#check @Ern.ControlFlow.RelyOf` :

```text
RelyOf : Nat → EState → EState → Prop
```


Décisions de représentation :

- « une autorité qu'il ne détient pas et qui n'en dérive pas » est lu littéralement comme : une
  autorité tenue par un cadre qui n'est pas dans la pile du contexte. La dérivation n'a pas de
  clause propre : une autorité dérivée d'une autorité du contexte et tenue par un cadre d'un
  autre contexte est protégée par `auth` et `eff` ;
- **clause posée en plus : `wf`**, la transition garde l'invariant du noyau. Sans elle le rely ne
  transporte pas l'invariant, et aucun fait n'est stable (A141) ;
- `reg` : la garantie laisse les registres de la Spec 2 tels quels. Elle exclut donc de la
  garantie tout pas qui crée ou prend un mutex : c'est la même restriction de fragment que
  `quiet` ;
- **aucune clause ne lit le magasin logique `V`**. C'est conforme à la demande et au vocabulaire
  « sur `S_C` » ; c'est aussi la cause de l'échec de A147 (section 5, assemblage ; section 13) ;
- `RelyOf c` est la garantie d'un autre contexte : `∃ d ≠ c, GuarOf d`. Ni l'une ni l'autre ne
  mentionne un graphe, un ordonnancement ou `SafeConcurrentTrace`.

### E36 — acceptation depuis les états d'un invariant

**`Judgment.under`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 37 à 46. Déclaration entière :

```lean
/-- **A judgment read from the states of an invariant** (B1.7, P33): from a state of the
invariant, a transition of the rely, or of the guarantee, keeps the invariant and is one of the
judgment. The domain, the formation contract and the protocol premises are those of the
judgment. -/
def Judgment.under (J : Judgment I Ob) (Inv : I.State → Prop) : Judgment I Ob where
  rely := fun s s' => Inv s → Inv s' ∧ J.rely s s'
  guar := fun s s' => Inv s → Inv s' ∧ J.guar s s'
  dom := J.dom
  wf := J.wf
  proto := J.proto
```

Sortie de `#check @Ern.ControlFlow.Judgment.under` :

```text
@Judgment.under : {I : OpInterface} → {Ob : Type} → Judgment I Ob → (I.State → Prop) → Judgment I Ob
```

**`AcceptedInv`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 100 à 117. Déclaration entière :

```lean
/-- **Acceptance of a configuration from the states of an invariant** (B1.7, P31, P33). As
`Accepted`, except that `compat` and `ends` are asked from the states of the invariant `Inv`
only. `entry`: the invariant holds in the state of the configuration. `pres`: every successful
step of every context keeps it, context ends included. The invariant is a parameter: nothing
relates it to what the acceptance concludes. -/
structure AcceptedInv (Js : Nat → Judgment I Ob) (R : ResultFn I) (rdy : Prop) (S : Nat → Prop)
    (PC : Nat → Ob → Prop) (k₀ : Nat → List (Kont I)) (Post : Nat → APred I)
    (Inv : I.State → Prop) (cfg : Config I) : Prop where
  cont : ∀ c, k₀ c = [] ∨ k₀ c = [.finish]
  body : ∀ c th, cfg.thr c = some th → S c ∧ (th.trapped = true ∨ Ended th ∨
    ∃ (A : APred I) (p : Prog I) (O : List Ob) (env : Env), th = ⟨.run p, k₀ c, env, false⟩ ∧
      Derives (Js c) R c rdy A p (Post c) O ∧ A env cfg.st ∧ ∀ ob ∈ O, PC c ob)
  compat : ∀ c d, S c → S d → d ≠ c → ∀ s s', Inv s → (Js d).guar s s' → (Js c).rely s s'
  ends : ∀ c d, S c → S d → d ≠ c → ∀ (o : I.Obs I.finishReq) s s', Inv s →
    I.step I.finishReq d o s s' → (Js c).rely s s'
  entry : Inv cfg.st
  pres : ∀ (c : Nat) (r : I.Req) (o : I.Obs r) (s s' : I.State), Inv s → I.step r c o s s' →
    Inv s'
```

Sortie de `#check @Ern.ControlFlow.AcceptedInv` :

```text
@AcceptedInv : {I : OpInterface} →
  {Ob : Type} →
    (Nat → Judgment I Ob) →
      ResultFn I →
        Prop →
          (Nat → Prop) →
            (Nat → Ob → Prop) → (Nat → List (Kont I)) → (Nat → APred I) → (I.State → Prop) → Config I → Prop
```


`AcceptedInv` est à côté de `Accepted`, non modifiée. `compat` et `ends` ne sont demandées que
depuis les états de `Inv` ; `entry` et `pres` sont les deux obligations sur `Inv`. L'invariant
est un paramètre : rien ne le relie à la conclusion de sûreté. Avec `Inv := True` la structure
redonne `Accepted` (`acceptedInv_true`). `Judgment.under` est le jugement relativisé par lequel
une acceptation depuis un invariant est une acceptation au sens livré (`AcceptedInv.accepted`).

Limite de la variante, à dire ici : le champ `body` dérive les corps pour les jugements bruts,
dont le rely n'est pas relativisé. La stabilité d'un état d'analyse y est donc demandée sous le
rely entier, non sous le rely restreint aux états de `Inv` ; l'invariant conditionne `compat` et
`ends` seulement. C'est ce qui fait que la variante, telle que posée, n'aide pas une lecture d'un
contenu de `V` (section 5, assemblage).

### E37 — `NoUncoveredAt`

**`NoUncoveredAt`** — `formal/Ern/ControlFlow/AcceptNoUncovered.lean`, lignes 33 à 42. Déclaration entière :

```lean
/-- **Named premise at the request point** (B1.4.1.4; B1.7, P34): in every state of the analysis
state `A`, and for every successor by the request of context `c`, the request has no uncovered
effect on an observed leaf (`NoUncoveredObservedEffect`). The formation contract of the judgment
reads the request only; this premise reads the pair of the analysis state and the request. It
restricts the fragment; it is not a rejection rule. -/
def NoUncoveredAt (c : Nat) (A : APred (safeInterface pm ks L K T D))
    (req : Env → ReqOf (safeInterface pm ks L K T D) .plain) : Prop :=
  ∀ e s, A e s → ∀ (o : OObs ks K (req e).1) (s' : EState),
    SafeObsStep pm ks L K T D (req e).1 c o s s' →
    NoUncoveredObservedEffect ks (req e).1 s.1 s'.1
```

Sortie de `#check @Ern.ControlFlow.NoUncoveredAt` :

```text
NoUncoveredAt : (pm : ProviderMeta) →
  (ks : KShared) →
    [inst : DecidablePred ks.SharedMutable] →
      (L : MutexLayout) →
        (K : TyContract) →
          (T : TypeContracts) →
            (D : DeferredV) →
              Nat →
                APred (safeInterface pm ks L K T D) → (Env → ReqOf (safeInterface pm ks L K T D) ReqKind.plain) → Prop
```

**`EReq.ruleForm`** — `formal/Ern/ControlFlow/AcceptNoUncovered.lean`, lignes 46 à 56. Déclaration entière :

```lean
/-- The forms of the requests of the instance rules (B1.7, P34): ordinary read, ordinary write,
write of a shared region, `readShared`, `store`, RMW and compare-and-exchange. -/
def EReq.ruleForm : EReq → Bool
  | .kernel (.read ..) _ => true
  | .kernel (.write ..) _ => true
  | .kernel (.writeShared ..) _ => true
  | .readShared .. => true
  | .store .. => true
  | .rmw .. => true
  | .cas .. => true
  | _ => false
```

Sortie de `#check @Ern.ControlFlow.EReq.ruleForm` :

```text
EReq.ruleForm : EReq → Bool
```


Posée sur le couple de l'état d'analyse et de la requête, à côté de `Judgment.wf`, qui ne lit pas
l'état. `EReq.ruleForm` liste sept formes, non six : lecture ordinaire, écriture ordinaire,
écriture d'une région partagée, `readShared`, `store`, RMW et comparaison-échange — ce sont les
formes des règles d'instance livrées (`rule_observe`, `rule_write`, `rule_sharedStore`,
`rule_observe_shared`, `rule_store`, `rule_rmw`, `rule_cas`) ; la demande en compte six.

### Outils de vérification décidable, lot 12

`ObsRec.ReadsVO` n'est pas décidable. Pour décharger les prémisses sur une exécution concrète
sans calculer la conclusion, le module `VEffectsCheck` pose des approximations décidables
(`ObsRec.ReadsB`, `ObsRec.TouchesB`, `VConflictB`), une borne sur les feuilles touchées
(`TouchBound`) et quatre vérifications (`VEffectCheck`, `EffectHandoffCheck`,
`ValidityOnceCheck`, `ValidityCorrCheck`), chacune avec le théorème qui en tire la prémisse
(`veffectCorr_of_check`, `effectHandoff_of_check`, `validityOnce_of_check`,
`validityCorr_of_check`). Leurs signatures sont en annexe.


## 5. Énoncés A120 à A147

Pour chaque énoncé : source, verdict attendu, verdict obtenu, puis l'énoncé Lean (texte source,
preuve exclue, et sortie de `#check`). Trois natures sont distinguées :

- **preuve générique** : un théorème sur toute instance, tout état ou toute chaîne ;
- **résultat d'instance** : un théorème sur l'instance à feuilles observées ou l'instance sûre,
  avec des paramètres fixés (`obsContracts`, `obsD`, `safeJudg`) ;
- **exécution concrète** : un témoin, dont les prémisses sont calculées sur une exécution et dont
  les conclusions sont obtenues par application des théorèmes.

Les déclarations non reproduites ici le sont en annexe ; le source complet des témoins est en
section 9.

### Lot 11 — représentation passive sous `transfer`

Modules : `ObsStoreHolder` (théorie), `ObsStoreHolderWitnesses` (témoins).

#### A120 — la correspondance d'un `transfer` est injective, source et destination sont disjointes

Source : S1 §63. Attendu : à éprouver, attendu vrai. **Obtenu : prouvé.** Preuves génériques.

L'injectivité vaut sur un état bien formé (`ConcurrentWF`, C20) : la preuve est celle de la
référence sur les parties de la source (`SyncInitAux.corr_inj`). La disjonction ne demande aucune
bonne formation : les feuilles de la source sont `Init`, celles de la destination ne le sont pas
(S1 §63.3).

**`transfer_corr_inj`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 51 à 61. Texte source, preuve exclue :

```lean
/-- **Spec 1 §63.2**: the correspondence of a transfer whose precondition holds is injective on
the leaves of the source. The proof is that of the reference on the parts of the source, on a
well-formed state (C20). -/
theorem transfer_corr_inj {s : SC} {c src dst : Nat} (hwf : ConcurrentWF s)
    (hp : TransferPreC ks.toK s c src dst) {l₁ l₂ l' : Nat} (h₁ : l₁ ∈ footprint s.P src)
    (h₂ : l₂ ∈ footprint s.P src) (e₁ : corr s.P src dst l₁ = some l')
    (e₂ : corr s.P src dst l₂ = some l') : l₁ = l₂ :=
```

Sortie de `#check @Ern.ControlFlow.transfer_corr_inj` :

```text
@transfer_corr_inj : ∀ {ks : KShared} {s : SC} {c src dst : Nat},
  ConcurrentWF s →
    TransferPreC ks.toK s c src dst →
      ∀ {l₁ l₂ l' : Nat},
        l₁ ∈ footprint s.P src →
          l₂ ∈ footprint s.P src → corr s.P src dst l₁ = some l' → corr s.P src dst l₂ = some l' → l₁ = l₂
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_disjoint`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 63 à 68. Texte source, preuve exclue :

```lean
/-- **Spec 1 §63.3**: no leaf is both a leaf of the source and a leaf of the destination of a
transfer whose precondition holds: the leaves of the source are `Init`, those of the destination
are not. No well-formedness is needed. -/
theorem transfer_disjoint {s : SC} {c src dst l : Nat} (hp : TransferPreC ks.toK s c src dst)
    (h₁ : l ∈ footprint s.P src) : l ∉ footprint s.P dst :=
```

Sortie de `#check @Ern.ControlFlow.transfer_disjoint` :

```text
@transfer_disjoint : ∀ {ks : KShared} {s : SC} {c src dst l : Nat},
  TransferPreC ks.toK s c src dst → l ∈ footprint s.P src → ¬l ∈ footprint s.P dst
```

Axiomes : `propext`, `Quot.sound`.


#### A121 — `HolderInit`, à l'état initial et famille par famille

Source : S1 §65 ; B1.4.3, P09. Attendu : à éprouver, famille par famille. **Obtenu : prouvé pour
toutes les familles sauf le `spawn` par valeur, non traité.** Preuves génériques ; la table est
en section 7.

**`boot_holderInit`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 43 à 47. Texte source, preuve exclue :

```lean
/-- Spec 1 §47: the initial state has no derived authority, hence `HolderInit` holds in it. -/
theorem boot_holderInit (statics : Statics) : HolderInit (bootSC statics) :=
```

Sortie de `#check @Ern.ControlFlow.boot_holderInit` :

```text
boot_holderInit : ∀ (statics : Statics), HolderInit (bootSC statics)
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_holderInit`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 202 à 236. Texte source, preuve exclue :

```lean
/-- **`HolderInit` is preserved by the families that `domFam` treats** (B1.4.3, P09; Spec 1
§60–§62, §64–§70, §73–§78; C7, C13–C18): every label but the frame entry, the allocation, the
context creations and the transfer. The places are kept; a leaf that holds a stored authority
after the step held it before and keeps its initialization state, or is the leaf in which the
step stores an authority, which is `Init`. On states whose frames are globally unique (C3). -/
theorem lstep_holderInit {st st' : RefState} {lbl : Label} (hnd : st.1.frames.Nodup)
    (h : LStep ks L lbl st st') (hf : domFam lbl ≠ .other) (hh : HolderInit st.1) :
    HolderInit st'.1 :=
```

Sortie de `#check @Ern.ControlFlow.lstep_holderInit` :

```text
@lstep_holderInit : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {lbl : Label},
  st.fst.frames.Nodup → LStep ks L lbl st st' → domFam lbl ≠ DomFam.other → HolderInit st.fst → HolderInit st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`fresh_holderInit`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 266 à 300. Texte source, preuve exclue :

```lean
/-- **`HolderInit` is preserved by the frame entry, the allocation and the context creation
without transmitted value** (B1.4.3, P09; Spec 1 §71, §72; C4): they give no authority to a leaf,
and the places they add are new. No well-formedness is needed. -/
theorem fresh_holderInit {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r}
    {st st' : EState} (h : ObsStep ks L K T D r c o st st')
    (hr : (∃ ps ls w, r = .kernel (.enter ps ls) w) ∨
      (∃ pr ow ls w, r = .kernel (.alloc pr ow ls) w) ∨ ∃ ps ls, r = .spawn ps ls)
    (hh : HolderInit st.1.1) : HolderInit st'.1.1 :=
```

Sortie de `#check @Ern.ControlFlow.fresh_holderInit` :

```text
@fresh_holderInit : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : OObs ks K r} {st st' : EState},
  ObsStep ks L K T D r c o st st' →
    ((∃ ps ls w, r = EReq.kernel (KernelOp.enter ps ls) w) ∨
        (∃ pr ow ls w, r = EReq.kernel (KernelOp.alloc pr ow ls) w) ∨ ∃ ps ls, r = EReq.spawn ps ls) →
      HolderInit st.fst.fst → HolderInit st'.fst.fst
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_holderInit`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 377 à 400. Texte source, preuve exclue :

```lean
/-- **`HolderInit` is preserved by an `ok` transfer** (B1.4.3, P09; Spec 1 §63 `ok` effect): the
leaf that receives a stored authority is a leaf of the destination, which is `Init` after the
step. On a well-formed state (C20). -/
theorem transfer_holderInit {s s' : SC} {c src dst : Nat} (hwf : ConcurrentWF s)
    (h : opStepC ks.toK (.transfer src dst) c s (.ok s')) (hh : HolderInit s) :
    HolderInit s' :=
```

Sortie de `#check @Ern.ControlFlow.transfer_holderInit` :

```text
@transfer_holderInit : ∀ {ks : KShared} {s s' : SC} {c src dst : Nat},
  ConcurrentWF s → opStepC ks.toK (KernelOp.transfer src dst) c s (Outcome3.ok s') → HolderInit s → HolderInit s'
```

Axiomes : `propext`, `Quot.sound`.


#### A122 — `StoredUnique` est préservé par un `transfer` réussi

Source : S1 §63, §65.2. Attendu : prouvé, sous A120 et les invariants nommés. **Obtenu : prouvé
tel qu'écrit**, sous `ConcurrentWF` et `HolderInit`. Preuve générique.

**`transfer_storedUnique`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 402 à 420. Texte source, preuve exclue :

```lean
/-- **The uniqueness of the stored authority of a leaf is preserved by an `ok` transfer** (Spec 1
§63 `ok` effect, §63.2, §63.3, §65.2). Two authorities that a leaf of the destination holds after
the step were held by one leaf of the source, since the correspondence is injective; the
destination held none before, since none of its leaves is `Init`. Under `HolderInit`, on a
well-formed state (C20). -/
theorem transfer_storedUnique {s s' : SC} {c src dst : Nat} (hwf : ConcurrentWF s)
    (h : opStepC ks.toK (.transfer src dst) c s (.ok s')) (hh : HolderInit s)
    (hu : StoredUnique s) : StoredUnique s' :=
```

Sortie de `#check @Ern.ControlFlow.transfer_storedUnique` :

```text
@transfer_storedUnique : ∀ {ks : KShared} {s s' : SC} {c src dst : Nat},
  ConcurrentWF s →
    opStepC ks.toK (KernelOp.transfer src dst) c s (Outcome3.ok s') → HolderInit s → StoredUnique s → StoredUnique s'
```

Axiomes : `propext`, `Quot.sound`.


#### A123 — `StoredRepr` est préservé par un `transfer` réussi

Source : S1 §63, §65, §82.3 ; B1.4.3, P09. Attendu : prouvé, sous `HXfer`, `ConcurrentWF`,
`StoredUnique`, `HolderInit`. **Obtenu : prouvé, sous `HXfer`, `ConcurrentWF` et `HolderInit` ;
`StoredUnique` n'est pas employée**, et l'énoncé vaut pour tout contrat de type, non pour
`obsContracts` seulement. Résultat d'instance (effet différé `obsD`, toute représentation `rep`).

**`step_storedRepr_transfer`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 456 à 491. Texte source, preuve exclue :

```lean
/-- **The passive representation is preserved by an `ok` transfer** (B1.4.3, P09; Spec 1 §63
`ok` effect, §65, §82.3), under the deferred effect `obsD`, the premise `HXfer` and the invariant
`HolderInit`. A leaf of the destination that holds a stored authority after the step received it
from the leaf of the source that corresponds to it, with its content, which was its
representation; any other leaf that holds one held it before and keeps its content. Neither the
uniqueness of the stored authority of a leaf nor a type contract is needed. Fragment: every type
contract, every representation `rep`; well-formed states (C20). -/
theorem step_storedRepr_transfer {K' : TyContract} {rep : Nat → Nat} {c src dst : Nat}
    {w : KWritten (.transfer src dst)} {o : OObs ks K (.kernel (.transfer src dst) w)}
    {st st' : EState}
    (h : ObsStep ks L K T (obsD ks rep) (.kernel (.transfer src dst) w) c o st st')
    (hwf : ConcurrentWF st.1.1) (hx : HXfer ks K' st.1.1.P src dst) (hh : HolderInit st.1.1)
    (hrep : StoredRepr rep ks st.1.1 st.2) : StoredRepr rep ks st'.1.1 st'.2 :=
```

Sortie de `#check @Ern.ControlFlow.step_storedRepr_transfer` :

```text
@step_storedRepr_transfer : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {K' : TyContract}
  {rep : Nat → Nat} {c src dst : Nat} {w : KWritten (KernelOp.transfer src dst)}
  {o : OObs ks K (EReq.kernel (KernelOp.transfer src dst) w)} {st st' : EState},
  ObsStep ks L K T (obsD ks rep) (EReq.kernel (KernelOp.transfer src dst) w) c o st st' →
    ConcurrentWF st.fst.fst →
      HXfer ks K' st.fst.fst.P src dst →
        HolderInit st.fst.fst → StoredRepr rep ks st.fst.fst st.snd → StoredRepr rep ks st'.fst.fst st'.snd
```

Axiomes : `propext`, `Quot.sound`.


La seconde phrase de l'énoncé — une autorité stockée suit sa feuille — est prouvée à part, sous
les mêmes prémisses : après le pas, la destination correspondante détient l'autorité, son contenu
est `rep a` dès qu'elle est dans le domaine, et la source ne la détient plus et est hors du
domaine.

**`stored_follows_source`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 537 à 560. Texte source, preuve exclue :

```lean
/-- **A stored authority follows the content of its leaf** (B1.4.3, P09; Spec 1 §63 `ok` effect,
§65, §82.3), read on the request of a step: when the step moves the content of the leaf `l₀`
into the leaf `l` (`xferSource`) and `l₀` holds the stored authority `a`, then after the step
`l` holds `a` with the content `rep a` if it is in the domain, and `l₀` neither holds `a` nor is
in the domain. The by-value context creation is excluded by `DomReqO`. -/
theorem stored_follows_source {K' : TyContract} {rep : Nat → Nat} {r : EReq} {c : Nat}
    {o : OObs ks K r} {st st' : EState} (h : ObsStep ks L K T (obsD ks rep) r c o st st')
    (hwf : ConcurrentWF st.1.1) (hx : DomReqO ks K' r st.1.1) (hh : HolderInit st.1.1)
    (hrep : StoredRepr rep ks st.1.1 st.2) {l₀ l a : Nat} (hb : StoredBy st.1.1 l₀ a)
    (hs : xferSource r st.1 st'.1 l = some l₀) :
    StoredBy st'.1.1 l a ∧ (VDomO ks st'.1.1 l → st'.2 l = some (rep a)) ∧
      ¬ StoredBy st'.1.1 l₀ a ∧ ¬ VDomO ks st'.1.1 l₀ :=
```

Sortie de `#check @Ern.ControlFlow.stored_follows_source` :

```text
@stored_follows_source : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {K' : TyContract}
  {rep : Nat → Nat} {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState},
  ObsStep ks L K T (obsD ks rep) r c o st st' →
    ConcurrentWF st.fst.fst →
      DomReqO ks K' r st.fst.fst →
        HolderInit st.fst.fst →
          StoredRepr rep ks st.fst.fst st.snd →
            ∀ {l₀ l a : Nat},
              StoredBy st.fst.fst l₀ a →
                xferSource r st.fst st'.fst l = some l₀ →
                  StoredBy st'.fst.fst l a ∧
                    (VDomO ks st'.fst.fst l → st'.snd l = some (rep a)) ∧
                      ¬StoredBy st'.fst.fst l₀ a ∧ ¬VDomO ks st'.fst.fst l₀
```

Axiomes : `propext`, `Quot.sound`.


#### A124 — les quatre invariants le long d'une chaîne

Source : B1.4.3, P09. Attendu : prouvé. **Obtenu : prouvé, sous les prémisses de requête de la
livraison précédente**, `DomReqO` (qui est `HXfer` pour un `transfer`) et `SharedWriteFreeO`, et
l'invariant du noyau à l'état de départ, que `lstep_kInvCA` transporte sous `DDSound`. Résultat
d'instance (`obsContracts`, `obsD`). L'énoncé est posé sur une chaîne de pas (`OChain`) ; une
exécution en donne une par `obsRecs_chain`.

La part déjà établie est citée : `step_storedInv` emploie `step_vinvO_all` pour l'invariant du
domaine, lequel emploie `transfer_entryCovered` pour un `transfer` ; `orun_vinvO` est l'analogue
sur une exécution pour `VInvO` seul. Les trois sont en section 6.

**`step_storedInv`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 571 à 604. Texte source, preuve exclue :

```lean
/-- **Every step of the instance preserves the four invariants** (B1.4.1.4; B1.4.3, P09), for
every request but the by-value context creation, under `DomReqO` (`HXfer` for a transfer) and
`SharedWriteFreeO`. The domain invariant is `step_vinvO_all`, which uses
`transfer_entryCovered` for a transfer. Fragment: the contracts `obsContracts`, the deferred
effect `obsD` of every representation; well-formed states (C20). -/
theorem step_storedInv {K' : TyContract} {rep : Nat → Nat} {r : EReq} {c : Nat}
    {o : OObs ks K r} {st st' : EState}
    (h : ObsStep ks L K (obsContracts ks K') (obsD ks rep) r c o st st')
    (hwf : ConcurrentWF st.1.1) (hx : DomReqO ks K' r st.1.1)
    (hfree : SharedWriteFreeO r st.1.1) (hinv : StoredInv rep ks st) : StoredInv rep ks st' :=
```

Sortie de `#check @Ern.ControlFlow.step_storedInv` :

```text
@step_storedInv : ∀ {ks : KShared} {L : MutexLayout} {K K' : TyContract} {rep : Nat → Nat} {r : EReq} {c : Nat}
  {o : OObs ks K r} {st st' : EState},
  ObsStep ks L K (obsContracts ks K') (obsD ks rep) r c o st st' →
    ConcurrentWF st.fst.fst →
      DomReqO ks K' r st.fst.fst → SharedWriteFreeO r st.fst.fst → StoredInv rep ks st → StoredInv rep ks st'
```

Axiomes : `propext`, `Quot.sound`.

**`ochain_storedInv`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 606 à 629. Texte source, preuve exclue :

```lean
/-- **Along a chain of steps of the instance, the four invariants are preserved** (B1.4.3, P09;
B1.4.1.4). From a state that satisfies the kernel invariant of the reference (C20) and the four
invariants, along a chain of successful steps of every family but the by-value context creation
whose requests satisfy `DomReqO` and `SharedWriteFreeO` in the state they start from: the kernel
invariant and the four invariants hold before and after every step. The kernel invariant is that
of `lstep_kInvCA`, under its hypothesis on `DeclaredDisjoint`. Fragment: the contracts
`obsContracts`, the deferred effect `obsD` of every representation. -/
theorem ochain_storedInv {K' : TyContract} {rep : Nat → Nat} (hdd : DDSound ks.toK)
    {st : EState} {steps : List (ObsRec ks K)}
    (hch : OChain L (obsContracts ks K') (obsD ks rep) st steps)
    (hreq : ∀ x ∈ steps, DomReqO ks K' x.req x.pre.1.1 ∧ SharedWriteFreeO x.req x.pre.1.1)
    (hk : KInvCA st.1.1) (hinv : StoredInv rep ks st) :
    ∀ x ∈ steps, (KInvCA x.pre.1.1 ∧ StoredInv rep ks x.pre) ∧
      KInvCA x.post.1.1 ∧ StoredInv rep ks x.post :=
```

Sortie de `#check @Ern.ControlFlow.ochain_storedInv` :

```text
@ochain_storedInv : ∀ {ks : KShared} {L : MutexLayout} {K K' : TyContract} {rep : Nat → Nat},
  DDSound ks.toK →
    ∀ {st : EState} {steps : List (ObsRec ks K)},
      OChain L (obsContracts ks K') (obsD ks rep) st steps →
        (∀ (x : ObsRec ks K), x ∈ steps → DomReqO ks K' x.req x.pre.fst.fst ∧ SharedWriteFreeO x.req x.pre.fst.fst) →
          KInvCA st.fst.fst →
            StoredInv rep ks st →
              ∀ (x : ObsRec ks K),
                x ∈ steps →
                  (KInvCA x.pre.fst.fst ∧ StoredInv rep ks x.pre) ∧ KInvCA x.post.fst.fst ∧ StoredInv rep ks x.post
```

Axiomes : `propext`, `Quot.sound`.


#### Témoins du lot 11

| Témoin | Nature | Ce qu'il établit |
|---|---|---|
| `witness_transfer_stored_applied` | exécution concrète, un contexte | l'exécution de `witness_obs_transfer_stored` devient une instance de A123 et A124 : seules les prémisses (`DomReqO`, `SharedWriteFreeO`, la source du transfert, la détention avant) sont calculées ; les quatre invariants avant et après, la détention et le contenu après viennent de `ochain_storedInv` et `stored_follows_source` |
| `witness_transfer_stored_contexts` | exécution concrète, deux contextes | le contexte 0 stocke l'autorité 1 dans la feuille 5 et crée le contexte 1 ; le contexte 1 transfère la feuille 5 vers une feuille locale. Mêmes conclusions, par les mêmes théorèmes ; `HolderInit` porte sur une feuille détentrice réelle dans une exécution à deux contextes |
| `witness_transfer_needs_hxfer` | exécution concrète, un contexte ; état atteint depuis l'amorçage | **nécessité de `HXfer`** : transfert d'une feuille `Atomic`, observée, qui détient une autorité, vers une feuille locale non observée. Avant le pas l'état est bien formé et les quatre invariants tiennent ; `HXfer` échoue ; après le pas `StoredRepr` échoue |

Pour les deux autres prémisses gardées de A123, **aucun pas de `transfer` où elle manque n'a été
trouvé, et aucun ne peut l'être depuis l'amorçage** : `ConcurrentWF` et `HolderInit` sont des
invariants de toute chaîne depuis l'état initial (`lstep_kInvCA`, `ochain_storedInv`). Un état
construit à la main, non atteint, où une feuille non `Init` de la destination détiendrait une
autorité n'a pas été formalisé.

**`witness_transfer_stored_applied`** — `formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean`, lignes 98 à 132 ; source en section 9. Sortie de `#check @Ern.ControlFlow.witness_transfer_stored_applied` :

```text
witness_transfer_stored_applied : OWS.runs OWS.T (OWS.progX OWS.T) 11 ∧
  ∃ x,
    (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4]? = some x ∧
      xferSource x.req x.pre.fst x.post.fst 7 = some 5 ∧
        StoredBy x.pre.fst.fst 5 1 ∧
          StoredInv id kAtomic x.pre ∧
            StoredInv id kAtomic x.post ∧
              StoredBy x.post.fst.fst 7 1 ∧
                x.post.snd 7 = some 1 ∧ ¬StoredBy x.post.fst.fst 5 1 ∧ ¬VDomO kAtomic x.post.fst.fst 5
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_transfer_stored_contexts`** — `formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean`, lignes 134 à 176 ; source en section 9. Sortie de `#check @Ern.ControlFlow.witness_transfer_stored_contexts` :

```text
witness_transfer_stored_contexts : owOk ty0 OWS.T OWS.D OW42.V0 (OWS.progZ OWS.T) (OWS.schZ OWS.T)
      TrapPolicy.localStop =
    true ∧
  (∃ y, (OWS.stepsZ OWS.T)[1]? = some y ∧ y.ctx = 0 ∧ StoredBy y.post.fst.fst 5 1 ∧ StoredInv id kAtomic y.post) ∧
    ∃ x,
      (OWS.stepsZ OWS.T)[5]? = some x ∧
        x.ctx = 1 ∧
          xferSource x.req x.pre.fst x.post.fst 7 = some 5 ∧
            StoredBy x.pre.fst.fst 5 1 ∧
              StoredInv id kAtomic x.pre ∧
                StoredInv id kAtomic x.post ∧
                  StoredBy x.post.fst.fst 7 1 ∧
                    x.post.snd 7 = some 1 ∧ ¬StoredBy x.post.fst.fst 5 1 ∧ ¬VDomO kAtomic x.post.fst.fst 5
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`witness_transfer_needs_hxfer`** — `formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean`, lignes 178 à 222 ; source en section 9. Sortie de `#check @Ern.ControlFlow.witness_transfer_needs_hxfer` :

```text
witness_transfer_needs_hxfer : OWS.runs OWS.T (OWS.progY OWS.T 1) 11 ∧
  ∃ x,
    (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4]? = some x ∧
      ObsStep kAtomic mutexLayout (rawK (gK ty0)) OWS.T OWS.D x.req x.ctx x.obs x.pre x.post ∧
        xferSource x.req x.pre.fst x.post.fst 7 = some 1 ∧
          ConcurrentWF x.pre.fst.fst ∧
            StoredInv id kAtomic x.pre ∧
              ¬DomReqO kAtomic (gK ty0) x.req x.pre.fst.fst ∧
                StoredBy x.post.fst.fst 7 1 ∧
                  VDomO kAtomic x.post.fst.fst 7 ∧
                    x.post.snd 7 = none ∧ ¬StoredRepr id kAtomic x.post.fst.fst x.post.snd
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.



### Lot 12 — cohérence de `V` avec déplacement

Modules : `VEffects`, `VCoherenceExt`, `VValidity`, `VEffectsCheck` (théorie) ;
`VTransferWitness`, `VTransferWitnessOrder` (témoins).

#### A125 — inventaire des effets par famille

Source : C27 ; S1 §63. Attendu : table et lemmes. **Obtenu : la ligne `transfer` est prouvée en
entier ; les autres lignes renvoient aux lemmes de la livraison précédente, et celles qui n'ont
pas de lemme propre sont dites.** La table est en section 7. Preuves génériques pour `transfer`.

Pour `transfer` : il ne fixe que des feuilles de la destination, ne lit et n'invalide que des
feuilles de la source, invalide celles qu'il lit, ne termine aucune validité (la place de la
source reste utilisable), emploie `Modify` pour chaque effet, n'a aucun accès classé, et le
contenu fixé est celui de la source avant le pas.

**`transfer_fixesV`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 201 à 222. Texte source, preuve exclue :

```lean
/-- **A transfer fixes leaves of its destination only** (Spec 1 §63 `ok` effect; B1.4.1.4). On
a well-formed state (C20). -/
theorem transfer_fixesV (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) (hwf : ConcurrentWF x.pre.1.1)
    (hf : x.FixesV ks l) : l ∈ footprint x.pre.1.1.P dst :=
```

Sortie de `#check @Ern.ControlFlow.transfer_fixesV` :

```text
@transfer_fixesV : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {x : ObsRec ks K} {src dst l : Nat} {w : KWritten (KernelOp.transfer src dst)},
  ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post →
    x.req = EReq.kernel (KernelOp.transfer src dst) w →
      ConcurrentWF x.pre.fst.fst → ObsRec.FixesV ks x l → l ∈ footprint x.pre.fst.fst.P dst
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_readsVO`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 224 à 231. Texte source, preuve exclue :

```lean
/-- **A transfer reads leaves of its source only** (Spec 1 §63 `ok` effect; B1.4.1.4). -/
theorem transfer_readsVO (hr : x.req = .kernel (.transfer src dst) w) (h : x.ReadsVO ks l) :
    l ∈ footprint x.pre.1.1.P src :=
```

Sortie de `#check @Ern.ControlFlow.transfer_readsVO` :

```text
@transfer_readsVO : ∀ {ks : KShared} {K : TyContract} {x : ObsRec ks K} {src dst l : Nat}
  {w : KWritten (KernelOp.transfer src dst)},
  x.req = EReq.kernel (KernelOp.transfer src dst) w → ObsRec.ReadsVO ks x l → l ∈ footprint x.pre.fst.fst.P src
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_invalidatesV`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 233 à 251. Texte source, preuve exclue :

```lean
/-- **A transfer invalidates leaves of its source only, and ends no validity** (Spec 1 §63 `ok`
effect, §63.14; C27): the leaf it takes out of the domain is a leaf of the source, whose place
stays usable. On a well-formed state (C20). -/
theorem transfer_invalidatesV (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) (hwf : ConcurrentWF x.pre.1.1)
    (hi : x.InvalidatesV ks l) :
    l ∈ footprint x.pre.1.1.P src ∧ x.LeavesV ks l ∧ ¬ x.EndsValidityV ks l :=
```

Sortie de `#check @Ern.ControlFlow.transfer_invalidatesV` :

```text
@transfer_invalidatesV : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {x : ObsRec ks K} {src dst l : Nat} {w : KWritten (KernelOp.transfer src dst)},
  ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post →
    x.req = EReq.kernel (KernelOp.transfer src dst) w →
      ConcurrentWF x.pre.fst.fst →
        ObsRec.InvalidatesV ks x l →
          l ∈ footprint x.pre.fst.fst.P src ∧ ObsRec.LeavesV ks x l ∧ ¬ObsRec.EndsValidityV ks x l
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_reads_invalidates`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 253 à 258. Texte source, preuve exclue :

```lean
/-- **A transfer invalidates the leaves it reads** (Spec 1 §63 `ok` effect): a leaf of the
source that is in the domain leaves it. -/
theorem transfer_reads_invalidates (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) (h : x.ReadsVO ks l) : x.InvalidatesV ks l :=
```

Sortie de `#check @Ern.ControlFlow.transfer_reads_invalidates` :

```text
@transfer_reads_invalidates : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {x : ObsRec ks K} {src dst l : Nat} {w : KWritten (KernelOp.transfer src dst)},
  ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post →
    x.req = EReq.kernel (KernelOp.transfer src dst) w → ObsRec.ReadsVO ks x l → ObsRec.InvalidatesV ks x l
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_vMode`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 260 à 269. Texte source, preuve exclue :

```lean
/-- Every effect of a transfer on a leaf of the store employs `Modify` (B1.4.1.4; C43). -/
theorem transfer_vMode (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w)
    (h : x.FixesV ks l ∨ x.ReadsVO ks l ∨ x.InvalidatesV ks l) : x.vMode ks l = .modify :=
```

Sortie de `#check @Ern.ControlFlow.transfer_vMode` :

```text
@transfer_vMode : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {x : ObsRec ks K} {src dst l : Nat} {w : KWritten (KernelOp.transfer src dst)},
  ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post →
    x.req = EReq.kernel (KernelOp.transfer src dst) w →
      ObsRec.FixesV ks x l ∨ ObsRec.ReadsVO ks x l ∨ ObsRec.InvalidatesV ks x l → ObsRec.vMode ks x l = Mode.modify
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_content`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 284 à 310. Texte source, preuve exclue :

```lean
/-- **The content a transfer fixes is the content of the source before the step** (Spec 1 §63
`ok` effect; B1.4.5), under the deferred effect `obsD`: a leaf that is in the domain of the
store after the transfer and that has the source `l₀` has the content `l₀` had before the step.
On a well-formed state (C20). -/
theorem transfer_content {rep : Nat → Nat} {x : ObsRec ks K} {src dst l l₀ : Nat}
    {w : KWritten (.transfer src dst)}
    (hs : ObsStep ks L K T (obsD ks rep) x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) (hwf : ConcurrentWF x.pre.1.1)
    (hx : xferSource x.req x.pre.1 x.post.1 l = some l₀) (hpo : VDomO ks x.post.1.1 l) :
    x.post.2 l = x.pre.2 l₀ :=
```

Sortie de `#check @Ern.ControlFlow.transfer_content` :

```text
@transfer_content : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {rep : Nat → Nat}
  {x : ObsRec ks K} {src dst l l₀ : Nat} {w : KWritten (KernelOp.transfer src dst)},
  ObsStep ks L K T (obsD ks rep) x.req x.ctx x.obs x.pre x.post →
    x.req = EReq.kernel (KernelOp.transfer src dst) w →
      ConcurrentWF x.pre.fst.fst →
        xferSource x.req x.pre.fst x.post.fst l = some l₀ → VDomO ks x.post.fst.fst l → x.post.snd l = x.pre.snd l₀
```

Axiomes : `propext`, `Quot.sound`.

**`classify_realized`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 138 à 146. Texte source, preuve exclue :

```lean
/-- **C36–C39, C48**: the label of a request of `EReq.Realized` has no classified access. -/
theorem classify_realized (Rc : CtlOrders) (st : RefState) {r : EReq} (c : Nat)
    (o : EObs ks K r) (h : r.Realized = true) :
    classify ks L Rc st (eLabel r c o) = some [] :=
```

Sortie de `#check @Ern.ControlFlow.classify_realized` :

```text
@classify_realized : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} (Rc : CtlOrders) (st : RefState) {r : EReq}
  (c : Nat) (o : EObs ks K r), r.Realized = true → classify ks L Rc st (eLabel r c o) = some []
```

Axiomes : `propext`, `Quot.sound`.


#### A126 — un `writeShared` hérité ou un `store` concurrent qui fixe a un accès classé

Source : C36 ; S1 §68. Attendu : à éprouver. **Obtenu : prouvé**, avec une condition pour le
`writeShared` hérité. Preuves génériques.

- `store` concurrent d'une région qui contient une feuille non `Atomic` : accès classé en
  écriture, non atomique, de mode `Observe` (`accFix_store`) ;
- `writeShared` hérité : même conclusion **sous l'acceptation de discipline d'un `store` sans
  annotation** (`WriteDisciplineOK ks ls none .store`). Sans elle la référence ne donne au pas
  aucune classification : c'est C51 item 2(e) qui l'exclut, non ce lemme.

Leurs conflits s'ordonnent par `vpair_hb` de la livraison précédente : `pair_confined` si l'unité
est `Confined`, `pair_exclusive` sinon, par `pair_exhaustive`. **`vpair_fix_hb` les couvre déjà** :
elle prend `AccFix` et `AccRead` en hypothèses, et ces deux lemmes les fournissent.

**`accFix_store`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 314 à 324. Texte source, preuve exclue :

```lean
/-- **C36, C39; Spec 1 §68**: a concurrent `store` of a region that holds the leaf `l`, which is
not `Atomic`, has a classified access that writes `l` and is not atomic, in mode `Observe`. -/
theorem accFix_store {Rc : CtlOrders} {σ : Nat → RefState} {steps : List (ObsRec ks K)}
    {i : Nat} {y : ObsRec ks K} {a l : Nat} {ls : List Nat} {ord : Option MemOrder}
    {w : Nat → Nat} (hy : steps[i]? = some y) (hr : y.req = .store a ls ord w) (hl : l ∈ ls)
    (hna : ¬ AtomicLeaf ks l) : AccFix ks L Rc σ (olabels steps) i l :=
```

Sortie de `#check @Ern.ControlFlow.accFix_store` :

```text
@accFix_store : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {Rc : CtlOrders} {σ : Nat → RefState}
  {steps : List (ObsRec ks K)} {i : Nat} {y : ObsRec ks K} {a l : Nat} {ls : List Nat} {ord : Option MemOrder}
  {w : Nat → Nat},
  steps[i]? = some y → y.req = EReq.store a ls ord w → l ∈ ls → ¬AtomicLeaf ks l → AccFix ks L Rc σ (olabels steps) i l
```

Axiomes : `propext`, `Quot.sound`.

**`accFix_writeShared`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 326 à 344. Texte source, preuve exclue :

```lean
/-- **C36, C51 item 2(e); Spec 1 §68**: an inherited `writeShared` of a region that holds the
leaf `l`, which is not `Atomic`, and that satisfies the discipline acceptance of a store
without annotation, has a classified access that writes `l` and is not atomic. Without that
acceptance the reference gives the step no classification. -/
theorem accFix_writeShared {Rc : CtlOrders} {σ : Nat → RefState} {steps : List (ObsRec ks K)}
    {i : Nat} {y : ObsRec ks K} {a l : Nat} {ls : List Nat} {w : KWritten (.writeShared a ls)}
    (hy : steps[i]? = some y) (hr : y.req = .kernel (.writeShared a ls) w) (hl : l ∈ ls)
    (hna : ¬ AtomicLeaf ks l) (hok : WriteDisciplineOK ks ls none .store) :
    AccFix ks L Rc σ (olabels steps) i l :=
```

Sortie de `#check @Ern.ControlFlow.accFix_writeShared` :

```text
@accFix_writeShared : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {Rc : CtlOrders} {σ : Nat → RefState}
  {steps : List (ObsRec ks K)} {i : Nat} {y : ObsRec ks K} {a l : Nat} {ls : List Nat}
  {w : KWritten (KernelOp.writeShared a ls)},
  steps[i]? = some y →
    y.req = EReq.kernel (KernelOp.writeShared a ls) w →
      l ∈ ls → ¬AtomicLeaf ks l → WriteDisciplineOK ks ls none WriteKind.store → AccFix ks L Rc σ (olabels steps) i l
```

Axiomes : `propext`, `Quot.sound`.


#### A127 — la capacité du contexte d'un `transfer`

Source : S1 §63 ; C43. Attendu : à éprouver ; si elle est fausse, l'état. **Obtenu : deux
issues.**

- **Sur une `EncapsulatedTrace` depuis l'état initial : prouvé, valeur exacte `some .modify`**,
  sur chaque feuille de la source et chaque feuille de la destination (`transfer_cap`). Preuve
  générique. La route : la restriction C22.6 lit les droits hors garde (`RightsReadFree`), d'où
  un droit attribuable sans garde, d'où la capacité (`cap_covers_of`).
- **Depuis `TransferPreC` et l'état seuls, comme la demande l'écrit : non prouvé.** Obstacle
  exact : la précondition de S1 §63 demande un droit (`HasRight`), qui peut être fondé sur une
  autorité gardée par une entrée de synchronisation ; `cap` n'attribue pas une telle autorité
  (`CapAttr` exige l'absence de garde). Aucun état où la capacité manque n'a été construit sur
  la machine brute ; aucun n'est atteint par une trace encapsulée, par le théorème.

**`transfer_cap`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 379 à 399. Texte source, preuve exclue :

```lean
/-- **The capability of the context of a transfer on the leaves of its source and of its
destination is `Modify`** (Spec 1 §63.4; C22.6, C43), on an `EncapsulatedTrace` from the
initial state of Spec 1 §47. The rights are those the restriction C22.6 reads guard-free; the
precondition of Spec 1 §63 alone gives a right that may be grounded in a guarded authority,
which `cap` does not attribute. -/
theorem transfer_cap (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps)) {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) {src dst l : Nat} {w : KWritten (.transfer src dst)}
    (hr : x.req = .kernel (.transfer src dst) w)
    (hl : l ∈ footprint x.pre.1.1.P src ∨ l ∈ footprint x.pre.1.1.P dst) :
    cap x.pre.1.1 x.pre.1.2.1 x.ctx l = some .modify :=
```

Sortie de `#check @Ern.ControlFlow.transfer_cap` :

```text
@transfer_cap : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {pm : ProviderMeta} {statics : Statics} {st₀ : EState} {steps : List (ObsRec ks K)},
  DDSound ks.toK →
    StaticsOK statics →
      st₀.fst = (SC.ofS3 (S3.init statics), [], []) →
        OChain L T D st₀ steps →
          EncapRun pm ks L (oNamed st₀ steps) (olabels steps) →
            ∀ {i : Nat} {x : ObsRec ks K},
              steps[i]? = some x →
                ∀ {src dst l : Nat} {w : KWritten (KernelOp.transfer src dst)},
                  x.req = EReq.kernel (KernelOp.transfer src dst) w →
                    l ∈ footprint x.pre.fst.fst.P src ∨ l ∈ footprint x.pre.fst.fst.P dst →
                      cap x.pre.fst.fst x.pre.fst.snd.fst x.ctx l = some Mode.modify
```

Axiomes : `propext`, `Quot.sound`.


#### A128 — marqueur de perte

Source : C45, C46. Attendu : prouvé ; table. **Obtenu : l'incompatibilité est prouvée depuis la
capacité du seul membre précoce ; l'existence et l'unicité du marqueur sont `loss_marker_modify`,
sous une hypothèse sur le membre tardif qui manque dans un coin.** Preuves génériques. La table
« le marqueur est-il le pas ? » est en section 7.

**`vconflict_incompat`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 486 à 500. Texte source, preuve exclue :

```lean
/-- **The incompatibility of a pair in conflict** (C43; B1.4.1.4): when the capability of the
context of the early step covers the mode it employs, it is incompatible, under the `Modify`
criterion, with the mode the late step employs. Only the capability of the early member is
used. -/
theorem vconflict_incompat {x y : ObsRec ks K} {l : Nat} {v : Option Mode}
    (hc : VConflictAt ks x y l) (hx : Allows v (x.vMode ks l)) :
    IncompatModify v (y.vMode ks l) :=
```

Sortie de `#check @Ern.ControlFlow.vconflict_incompat` :

```text
@vconflict_incompat : ∀ {ks : KShared} {K : TyContract} {x y : ObsRec ks K} {l : Nat} {v : Option Mode},
  VConflictAt ks x y l → Allows v (ObsRec.vMode ks x l) → IncompatModify v (ObsRec.vMode ks y l)
```

Axiomes : `propext`, `Quot.sound`.

**`incompat_of_present`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 502 à 507. Texte source, preuve exclue :

```lean
/-- A present capability is incompatible with `Modify` (C43). -/
theorem incompat_of_present {v : Option Mode} {m : Mode} (hv : v ≠ none) (hm : m = .modify) :
    IncompatModify v m :=
```

Sortie de `#check @Ern.ControlFlow.incompat_of_present` :

```text
@incompat_of_present : ∀ {v : Option Mode} {m : Mode}, v ≠ none → m = Mode.modify → IncompatModify v m
```

Axiomes : aucun.

**`effect_marker`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 515 à 531. Texte source, preuve exclue :

```lean
/-- **The loss marker of a pair in conflict** (C45, L2; C46): on an `EncapsulatedTrace` from the
initial state of Spec 1 §47, for steps `i < j` of distinct contexts, when the capability of the
context of `j` covers the mode `j` employs on `l` and the capability of the context of `i` is
incompatible with it, there is a first step at the end of which the latter is compatible; it is
unique, it is at or after `i` and before `j`, and it is a step of the context of `i`. It is
`loss_marker_modify`. -/
theorem effect_marker (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hrun : EncapRun pm ks L σ (olabels steps)) {i j l : Nat} {x y : ObsRec ks K} (hij : i < j)
    (hy : steps[j]? = some y) (hctx : x.ctx ≠ y.ctx)
    (hm : Allows (cap (σ j).1 (σ j).2.1 y.ctx l) (y.vMode ks l))
    (hi : IncompatModify (cap (σ i).1 (σ i).2.1 x.ctx l) (y.vMode ks l)) :
    ∃ r, FirstCompatible IncompatModify σ i x.ctx l (y.vMode ks l) r ∧
      (∀ r', FirstCompatible IncompatModify σ i x.ctx l (y.vMode ks l) r' → r' = r) ∧ r < j ∧
      ∃ hr : r < (olabels steps).length, (olabels steps)[r].requester = x.ctx :=
```

Sortie de `#check @Ern.ControlFlow.effect_marker` :

```text
@effect_marker : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {pm : ProviderMeta} {statics : Statics}
  {σ : Nat → RefState} {steps : List (ObsRec ks K)},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        EncapRun pm ks L σ (olabels steps) →
          ∀ {i j l : Nat} {x y : ObsRec ks K},
            i < j →
              steps[j]? = some y →
                x.ctx ≠ y.ctx →
                  Allows (cap (σ j).fst (σ j).snd.fst y.ctx l) (ObsRec.vMode ks y l) →
                    IncompatModify (cap (σ i).fst (σ i).snd.fst x.ctx l) (ObsRec.vMode ks y l) →
                      ∃ r,
                        FirstCompatible IncompatModify σ i x.ctx l (ObsRec.vMode ks y l) r ∧
                          (∀ (r' : Nat), FirstCompatible IncompatModify σ i x.ctx l (ObsRec.vMode ks y l) r' → r' = r) ∧
                            r < j ∧ ∃ hr, (olabels steps)[r].requester = x.ctx
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


`effect_marker` demande que la capacité du contexte du pas tardif couvre le mode que ce pas
emploie (`Allows`). Elle est fournie par A127 pour un `transfer`, par `cap_of_access` pour un
accès classé dont le mode est celui de l'effet. **Coin non couvert** : un `store` concurrent ou
un `writeShared` hérité qui fixe une feuille emploie `Modify` au sens de E30, alors que son accès
classé est de mode `Observe` (A126) ; `cap_of_access` ne donne alors que `Observe`, et
l'existence du marqueur n'est pas prouvée par cette route quand ce pas est le membre tardif.
Cela ne touche pas A129 ni A132 : l'existence du marqueur y est une partie de la prémisse
`EffectHandoff` (C46), non un théorème employé.

#### A129 — ordre d'une paire non classée

Source : C44–C46 ; B1.4.1.4. Attendu : prouvé sous ces prémisses. **Obtenu : prouvé.** Preuves
génériques. Deux précisions : la conclusion est `G.HB a d` pour les événements des deux pas,
donnés en hypothèses — `StepPrec` en est la forme existentielle, et `VCovered` n'est donc pas
employée ; l'incompatibilité de la capacité du contexte précoce avec le mode du pas tardif est
une hypothèse de l'énoncé général, parce qu'elle est la condition sous laquelle `EffectHandoff`
parle.

Le marqueur de la prémisse est un pas du contexte de `i` (`local_loss`), `rank_drop_modify`
donne le rang, et `hb_of_marker` compose. Aucune réflexivité de `po` ou de `hb` n'est employée.

**`effect_pair_hb`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 533 à 558. Texte source, preuve exclue :

```lean
/-- **The order of a pair one member of which has no classified access** (C44–C46; B1.4.1.4).
On an `EncapsulatedTrace` from the initial state of Spec 1 §47, under the correspondence and
the premise `EffectHandoff`: two steps `i < j` of distinct contexts in conflict on a leaf, one
of which has no classified access to it, and such that the capability of the context of `i` is
incompatible with the mode `j` employs, have their events ordered by `hb`. The marker of the
premise is a step of the context of `i` by `local_loss`, and `hb_of_marker` composes. Neither
the reflexivity of `po` nor that of `hb` is used. -/
theorem effect_pair_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : σ 0 = (SC.ofS3 (S3.init statics), [], []))
    (hcor : Corresponds G σ (olabels steps) ρ) (hrun : EncapRun pm ks L σ (olabels steps))
    (heh : EffectHandoff ks L Rc σ steps G ρ) {i j l : Nat} {x y : ObsRec ks K} (hij : i < j)
    (hx : steps[i]? = some x) (hy : steps[j]? = some y) (hctx : x.ctx ≠ y.ctx)
    (hc : VConflictAt ks x y l)
    (hna : NoAccessOn ks L Rc σ (olabels steps) i l ∨ NoAccessOn ks L Rc σ (olabels steps) j l)
    (hinc : IncompatModify (cap (σ i).1 (σ i).2.1 x.ctx l) (y.vMode ks l)) {a d : E}
    (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.HB a d :=
```

Sortie de `#check @Ern.ControlFlow.effect_pair_hb` :

```text
@effect_pair_hb : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E U V S : Type} {pm : ProviderMeta}
  {Rc : CtlOrders} {statics : Statics} {σ : Nat → RefState} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        Corresponds G σ (olabels steps) ρ →
          EncapRun pm ks L σ (olabels steps) →
            EffectHandoff ks L Rc σ steps G ρ →
              ∀ {i j l : Nat} {x y : ObsRec ks K},
                i < j →
                  steps[i]? = some x →
                    steps[j]? = some y →
                      x.ctx ≠ y.ctx →
                        VConflictAt ks x y l →
                          NoAccessOn ks L Rc σ (olabels steps) i l ∨ NoAccessOn ks L Rc σ (olabels steps) j l →
                            IncompatModify (cap (σ i).fst (σ i).snd.fst x.ctx l) (ObsRec.vMode ks y l) →
                              ∀ {a d : E}, ρ.ev i = some a → ρ.ev j = some d → G.HB a d
```

Axiomes : `propext`, `Quot.sound`.


Les trois positions, pour un `transfer`, sans hypothèse d'incompatibilité : elle suit de A127.

- membre précoce non classé, et les deux non classés : `transfer_early_hb`, quel que soit le pas
  tardif ;
- membre tardif non classé, membre précoce à accès classé : `transfer_late_hb`.

**`transfer_early_hb`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 568 à 596. Texte source, preuve exclue :

```lean
/-- **The early member is a transfer** (C44–C46; Spec 1 §63; B1.4.1.4): a transfer and a later
step of another context in conflict with it on a leaf have their events ordered by `hb`,
whatever the later step: a classified access, a transfer or an invalidation. -/
theorem transfer_early_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hcor : Corresponds G (oNamed st₀ steps) (olabels steps) ρ)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps))
    (heh : EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ) {i j l : Nat}
    {x y : ObsRec ks K} (hij : i < j) (hx : steps[i]? = some x) (hy : steps[j]? = some y)
    (hctx : x.ctx ≠ y.ctx) (hc : VConflictAt ks x y l) {src dst : Nat}
    {w : KWritten (.transfer src dst)} (hr : x.req = .kernel (.transfer src dst) w) {a d : E}
    (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.HB a d :=
```

Sortie de `#check @Ern.ControlFlow.transfer_early_hb` :

```text
@transfer_early_hb : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {E U V S : Type} {pm : ProviderMeta} {Rc : CtlOrders} {statics : Statics} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {st₀ : EState} {steps : List (ObsRec ks K)},
  DDSound ks.toK →
    StaticsOK statics →
      st₀.fst = (SC.ofS3 (S3.init statics), [], []) →
        OChain L T D st₀ steps →
          Corresponds G (oNamed st₀ steps) (olabels steps) ρ →
            EncapRun pm ks L (oNamed st₀ steps) (olabels steps) →
              EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ →
                ∀ {i j l : Nat} {x y : ObsRec ks K},
                  i < j →
                    steps[i]? = some x →
                      steps[j]? = some y →
                        x.ctx ≠ y.ctx →
                          VConflictAt ks x y l →
                            ∀ {src dst : Nat} {w : KWritten (KernelOp.transfer src dst)},
                              x.req = EReq.kernel (KernelOp.transfer src dst) w →
                                ∀ {a d : E}, ρ.ev i = some a → ρ.ev j = some d → G.HB a d
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_late_hb`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 598 à 626. Texte source, preuve exclue :

```lean
/-- **The late member is a transfer** (C44–C46; Spec 1 §63; B1.4.1.4): a step with a classified
access to a leaf and a later transfer of another context in conflict with it on that leaf have
their events ordered by `hb`. The transfer employs `Modify`, and the capability of the context
of the early step is present: it covers the access (`cap_of_access`), in whatever mode. -/
theorem transfer_late_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hcor : Corresponds G (oNamed st₀ steps) (olabels steps) ρ)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps))
    (heh : EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ) {i j l : Nat}
    {x y : ObsRec ks K} (hij : i < j) (hx : steps[i]? = some x) (hy : steps[j]? = some y)
    (hctx : x.ctx ≠ y.ctx) (hc : VConflictAt ks x y l) {src dst : Nat}
    {w : KWritten (.transfer src dst)} (hr : y.req = .kernel (.transfer src dst) w)
    {ax : LeafAccess} (hax : StepAccess ks L Rc (oNamed st₀ steps) (olabels steps) i ax)
    (hl : ax.leaf = l) {a d : E} (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.HB a d :=
```

Sortie de `#check @Ern.ControlFlow.transfer_late_hb` :

```text
@transfer_late_hb : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {E U V S : Type} {pm : ProviderMeta} {Rc : CtlOrders} {statics : Statics} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {st₀ : EState} {steps : List (ObsRec ks K)},
  DDSound ks.toK →
    StaticsOK statics →
      st₀.fst = (SC.ofS3 (S3.init statics), [], []) →
        OChain L T D st₀ steps →
          Corresponds G (oNamed st₀ steps) (olabels steps) ρ →
            EncapRun pm ks L (oNamed st₀ steps) (olabels steps) →
              EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ →
                ∀ {i j l : Nat} {x y : ObsRec ks K},
                  i < j →
                    steps[i]? = some x →
                      steps[j]? = some y →
                        x.ctx ≠ y.ctx →
                          VConflictAt ks x y l →
                            ∀ {src dst : Nat} {w : KWritten (KernelOp.transfer src dst)},
                              y.req = EReq.kernel (KernelOp.transfer src dst) w →
                                ∀ {ax : LeafAccess},
                                  StepAccess ks L Rc (oNamed st₀ steps) (olabels steps) i ax →
                                    ax.leaf = l → ∀ {a d : E}, ρ.ev i = some a → ρ.ev j = some d → G.HB a d
```

Axiomes : `propext`, `Quot.sound`.


Pour un effet non classé qui n'est pas un `transfer`, la capacité vient de la prémisse
`VEffectCorr` (`unclassified_facts`), et l'ordre de toute paire en conflit est `vpair_ext_hb`.

**`unclassified_facts`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 150 à 183. Texte source, preuve exclue :

```lean
/-- A step with an effect that is not of the class of the classified accesses, and that does not
begin a validity (C27, C36, C43): it has no classified access to the leaf, it employs `Modify`,
and, unless it ends the validity of the storage, the capability of its context on the leaf is
`Modify`. On an `EncapsulatedTrace` from the initial state of Spec 1 §47. -/
theorem unclassified_facts (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps))
    (hec : VEffectCorr ks L Rc (oNamed st₀ steps) steps ρ) {n l : Nat} {z : ObsRec ks K}
    (hz : steps[n]? = some z) (ht : z.Touches ks l) (hb : ¬ z.BeginsValidityV ks l)
    (hc : z.vClass ks l ≠ .classified) :
    NoAccessOn ks L Rc (oNamed st₀ steps) (olabels steps) n l ∧ z.vMode ks l = .modify ∧
      (¬ z.EndsValidityV ks l →
        cap (oNamed st₀ steps n).1 (oNamed st₀ steps n).2.1 z.ctx l = some .modify) :=
```

Sortie de `#check @Ern.ControlFlow.unclassified_facts` :

```text
@unclassified_facts : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {E : Type}
  {pm : ProviderMeta} {Rc : CtlOrders} {statics : Statics} {ρ : StepEvents E} {st₀ : EState}
  {steps : List (ObsRec ks K)},
  DDSound ks.toK →
    StaticsOK statics →
      st₀.fst = (SC.ofS3 (S3.init statics), [], []) →
        OChain L T D st₀ steps →
          EncapRun pm ks L (oNamed st₀ steps) (olabels steps) →
            VEffectCorr ks L Rc (oNamed st₀ steps) steps ρ →
              ∀ {n l : Nat} {z : ObsRec ks K},
                steps[n]? = some z →
                  ObsRec.Touches ks z l →
                    ¬ObsRec.BeginsValidityV ks z l →
                      ObsRec.vClass ks z l ≠ VClass.classified →
                        NoAccessOn ks L Rc (oNamed st₀ steps) (olabels steps) n l ∧
                          ObsRec.vMode ks z l = Mode.modify ∧
                            (¬ObsRec.EndsValidityV ks z l →
                              cap (oNamed st₀ steps n).fst (oNamed st₀ steps n).snd.fst z.ctx l = some Mode.modify)
```

Axiomes : `propext`, `Quot.sound`.

**`vpair_ext_hb`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 185 à 238. Texte source, preuve exclue :

```lean
/-- **Two steps in conflict have their events ordered by `hb` in the order of the trace**
(B1.4.1.4; C44–C47, C51 items 2(c) and 2(f)). On a chain of steps from the initial state of
Spec 1 §47 that is a `SafeConcurrentTrace`, under `VEffectCorr`, `EffectHandoff` and
`ValidityOnce`. Two steps of one context are ordered by `po`. Two classified accesses are
ordered by the reference (`vpair_hb`). A pair one member of which has no classified access is
ordered by its loss marker (`effect_pair_hb`): the capability of the context of the early step
is `Modify` when that step has no classified access, and it is present, and the late step
employs `Modify`, when it has one. A step that begins a validity is of the context of the other
step, and no step follows the end of a validity. No premise relates the events of the two
steps. -/
theorem vpair_ext_hb (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hcor : Corresponds G (oNamed st₀ steps) (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc (oNamed st₀ steps) (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L (oNamed st₀ steps) (olabels steps))
    (hec : VEffectCorr ks L Rc (oNamed st₀ steps) steps ρ)
    (heh : EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ) (hvo : ValidityOnce ks steps)
    {i j l : Nat} {x y : ObsRec ks K} (hij : i < j) (hx : steps[i]? = some x)
    (hy : steps[j]? = some y) (hc : VConflictAt ks x y l) {a d : E} (ha : ρ.ev i = some a)
    (hd : ρ.ev j = some d) : G.HB a d :=
```

Sortie de `#check @Ern.ControlFlow.vpair_ext_hb` :

```text
@vpair_ext_hb : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {E U V S : Type}
  {pm : ProviderMeta} {Rc : CtlOrders} {statics : Statics} {G : Graph E Nat U V S} {ρ : StepEvents E} {st₀ : EState}
  {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ},
  DDSound ks.toK →
    StaticsOK statics →
      st₀.fst = (SC.ofS3 (S3.init statics), [], []) →
        OChain L T D st₀ steps →
          Corresponds G (oNamed st₀ steps) (olabels steps) ρ →
            SafeConcurrentTrace pm ks L Rc (oNamed st₀ steps) (olabels steps) G ρ dat →
              CtlAtomic ks L (oNamed st₀ steps) (olabels steps) →
                VEffectCorr ks L Rc (oNamed st₀ steps) steps ρ →
                  EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ →
                    ValidityOnce ks steps →
                      ∀ {i j l : Nat} {x y : ObsRec ks K},
                        i < j →
                          steps[i]? = some x →
                            steps[j]? = some y →
                              VConflictAt ks x y l → ∀ {a d : E}, ρ.ev i = some a → ρ.ev j = some d → G.HB a d
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A130 — portée réelle de `EffectHandoff`

Source : B1.4.1.4. Attendu : constat, avec un exemple de chaque cas rencontré. **Obtenu : un seul
cas a été rencontré, celui où la prémisse est strictement plus faible que l'ordre de la paire.**

Sur le témoin de transfert, quatre paires sont dans le champ de la prémisse ; pour chacune le
marqueur est un pas strictement ultérieur au pas précoce (mesure par évaluation, section 7) :
la restitution de l'autorité par le contexte 2 (pas 13) pour la paire du `transfert` (pas 12) et
de la lecture (pas 16) ; la création du contexte 2 (pas 11) pour les trois paires dont le membre
précoce est un pas du contexte 0. La prémisse y porte sur `hb(b, d)` avec `b ≠ a` ; l'ordre
`hb(a, d)` de la paire en est déduit par `po` puis transitivité.

**Aucun cas de coïncidence n'a été rencontré, et aucun n'est exclu en général.** La référence ne
range ni `transfer`, ni O8, ni `issue` parmi les étiquettes inertes de `Label.Inert` : rien ne
prouve qu'un tel pas ne peut pas être son propre marqueur, et aucun lemme de ce travail ne
l'établit. Là où le marqueur serait le pas lui-même, la prémisse serait la conclusion et ne
prouverait rien de plus que `InvOrdered` ; cela vaudrait par construction pour un `spawn` par
valeur, qui cède l'autorité par le pas même, mais il est hors du fragment.

#### A131 — invalidations qui terminent une validité

Source : C27, C47, C51. Attendu : à éprouver. **Obtenu, point par point :**

- **Fin de validité tardive, effet antérieur d'un autre contexte.** L'ordre vient de
  `EffectHandoff`, dans `vpair_ext_hb`, sans `ValidityCorr` : la fin de validité est un effet
  sans accès classé, de mode `Modify`.
- **Sous `ValidityCorr` : `LifetimeOrdered` (L2) ordonne un accès classé avant la fin de validité
  de son stockage** (`classified_end_hb`) ; les rangs des deux pas ne sont pas comparés.
- **Un accès du même contexte après la fin de validité est exclu** (`classified_end_lt`), par L2,
  `po` et l'irréflexivité de `hb`. **Pour deux contextes distincts, non établi** : aucun lemme
  de la référence ne dit que `hb` respecte l'ordre de la trace entre deux contextes, et aucun
  n'est posé ici.
- **Un effet non classé après la fin de validité** est exclu par l'état, non par un ordre : c'est
  le champ `ends` de la prémisse `ValidityOnce`. `NoReuse` n'est pas ce qui l'exclut : elle porte
  sur les identités de contexte.
- **L1 n'est pas employée** : aucun pas à accès classé ne commence une validité ; une entrée de
  cadre crée des places non initialisées.
- **`endUse` contre fin effective.** La fin d'usage (S1 §69) laisse la place utilisable : elle
  est `LeavesV`, de classe logique, et n'est pas un événement de validité. La fin effective de
  validité du stockage (sortie de cadre, fin de contexte, `free`) est `EndsValidityV`. La
  capacité du contexte d'une fin d'usage est `Modify` (`endUse_cap`).

**`classified_end_hb`** — `formal/Ern/ControlFlow/VValidity.lean`, lignes 56 à 66. Texte source, preuve exclue :

```lean
/-- **A classified access precedes the end of the validity of its storage** (C51, L2; C47).
Under `ValidityCorr`, `LifetimeOrdered` orders for `hb` the event of a step that reads or fixes
the leaf `l` by a classified access before the event of a step that ends the validity of the
storage of `l`. The ranks of the two steps are not compared. -/
theorem classified_end_hb (hvc : ValidityCorr ks steps G ρ dat.sid ι)
    (hlt : LifetimeOrdered G dat) {i j l : Nat} {x y : ObsRec ks K} (hx : steps[i]? = some x)
    (hy : steps[j]? = some y) (h : x.FixesV ks l ∨ x.ReadsVO ks l)
    (hcl : x.vClass ks l = .classified) (he : y.EndsValidityV ks l) {a d : E}
    (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : G.HB a d :=
```

Sortie de `#check @Ern.ControlFlow.classified_end_hb` :

```text
@classified_end_hb : ∀ {ks : KShared} {K : TyContract} {E U V S : Type} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ} {ι : Nat → S},
  ValidityCorr ks steps G ρ dat.sid ι →
    LifetimeOrdered G dat →
      ∀ {i j l : Nat} {x y : ObsRec ks K},
        steps[i]? = some x →
          steps[j]? = some y →
            ObsRec.FixesV ks x l ∨ ObsRec.ReadsVO ks x l →
              ObsRec.vClass ks x l = VClass.classified →
                ObsRec.EndsValidityV ks y l → ∀ {a d : E}, ρ.ev i = some a → ρ.ev j = some d → G.HB a d
```

Axiomes : `propext`, `Quot.sound`.

**`classified_end_lt`** — `formal/Ern/ControlFlow/VValidity.lean`, lignes 68 à 84. Texte source, preuve exclue :

```lean
/-- **No classified access of the context after the end of validity** (C51, L2; C26 item 3).
Under `ValidityCorr` and `LifetimeOrdered`, when `hb` is irreflexive, a step with a classified
access to the leaf `l` and a step of the same context that ends the validity of the storage of
`l`, both with an event, are in this order in the trace. -/
theorem classified_end_lt {σ : Nat → RefState} (hcor : Corresponds G σ (olabels steps) ρ)
    (hirr : G.HbIrrefl) (hvc : ValidityCorr ks steps G ρ dat.sid ι)
    (hlt : LifetimeOrdered G dat) {i j l : Nat} {x y : ObsRec ks K} (hx : steps[i]? = some x)
    (hy : steps[j]? = some y) (h : x.FixesV ks l ∨ x.ReadsVO ks l)
    (hcl : x.vClass ks l = .classified) (he : y.EndsValidityV ks l) (hctx : x.ctx = y.ctx)
    {a d : E} (ha : ρ.ev i = some a) (hd : ρ.ev j = some d) : i < j :=
```

Sortie de `#check @Ern.ControlFlow.classified_end_lt` :

```text
@classified_end_lt : ∀ {ks : KShared} {K : TyContract} {E U V S : Type} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ} {ι : Nat → S} {σ : Nat → RefState},
  Corresponds G σ (olabels steps) ρ →
    G.HbIrrefl →
      ValidityCorr ks steps G ρ dat.sid ι →
        LifetimeOrdered G dat →
          ∀ {i j l : Nat} {x y : ObsRec ks K},
            steps[i]? = some x →
              steps[j]? = some y →
                ObsRec.FixesV ks x l ∨ ObsRec.ReadsVO ks x l →
                  ObsRec.vClass ks x l = VClass.classified →
                    ObsRec.EndsValidityV ks y l → x.ctx = y.ctx → ∀ {a d : E}, ρ.ev i = some a → ρ.ev j = some d → i < j
```

Axiomes : `propext`, `Quot.sound`.

**`endUse_cap`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 417 à 430. Texte source, preuve exclue :

```lean
/-- **The capability of the context of the end of use of a place on its leaves is `Modify`**
(Spec 1 §69; C22.6, C43), on an `EncapsulatedTrace` from the initial state of Spec 1 §47. -/
theorem endUse_cap (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps)) {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) {p l : Nat} {w : KWritten (.endUse p)}
    (hr : x.req = .kernel (.endUse p) w) (hl : l ∈ footprint x.pre.1.1.P p) :
    cap x.pre.1.1 x.pre.1.2.1 x.ctx l = some .modify :=
```

Sortie de `#check @Ern.ControlFlow.endUse_cap` :

```text
@endUse_cap : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {pm : ProviderMeta} {statics : Statics} {st₀ : EState} {steps : List (ObsRec ks K)},
  DDSound ks.toK →
    StaticsOK statics →
      st₀.fst = (SC.ofS3 (S3.init statics), [], []) →
        OChain L T D st₀ steps →
          EncapRun pm ks L (oNamed st₀ steps) (olabels steps) →
            ∀ {i : Nat} {x : ObsRec ks K},
              steps[i]? = some x →
                ∀ {p l : Nat} {w : KWritten (KernelOp.endUse p)},
                  x.req = EReq.kernel (KernelOp.endUse p) w →
                    l ∈ footprint x.pre.fst.fst.P p → cap x.pre.fst.fst x.pre.fst.snd.fst x.ctx l = some Mode.modify
```

Axiomes : `propext`, `Quot.sound`.


#### A132 — cohérence étendue

Source : B1.4.1.4. Attendu : prouvé sous ces prémisses. **Obtenu : prouvé, avec la prémisse
`ValidityOnce` posée en plus.** Preuve générique sur l'instance à feuilles observées.

Les quatre énoncés de `VCoherent` — dont les trois résultats de `VCoherence` — sont rétablis
sous `VEffectCorr`, `EffectHandoff`, `ValidityOnce` et `VFrame`, à la place de `VAccessed` et de
`InvOrdered`. Aucune prémisse ne relie les événements des deux pas d'une paire.

**`vcoherence_ext`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 281 à 296. Texte source, preuve exclue :

```lean
/-- **The coherence of the logical store with the moves of content** (B1.4.1.4; C33, C43–C47,
C51). On a chain of steps from the initial state of Spec 1 §47 that is a `SafeConcurrentTrace`
and satisfies the condition on the controller leaves, under the named premises `VEffectCorr`,
`EffectHandoff`, `ValidityOnce` and `VFrame`, the four statements of `VCoherent` hold. The
premises `VAccessed` and `InvOrdered` are not used: a step that fixes a leaf may be a transfer,
and no order of an invalidation is a premise. -/
theorem vcoherence_ext (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hcor : Corresponds G (oNamed st₀ steps) (olabels steps) ρ)
    (hS : SafeConcurrentTrace pm ks L Rc (oNamed st₀ steps) (olabels steps) G ρ dat)
    (h12 : CtlAtomic ks L (oNamed st₀ steps) (olabels steps))
    (hec : VEffectCorr ks L Rc (oNamed st₀ steps) steps ρ)
    (heh : EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ) (hvo : ValidityOnce ks steps)
    (hfr : VFrame ks steps) : VCoherent ks st₀ steps G ρ :=
```

Sortie de `#check @Ern.ControlFlow.vcoherence_ext` :

```text
@vcoherence_ext : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {E U V S : Type} {pm : ProviderMeta} {Rc : CtlOrders} {statics : Statics} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {st₀ : EState} {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ},
  DDSound ks.toK →
    StaticsOK statics →
      st₀.fst = (SC.ofS3 (S3.init statics), [], []) →
        OChain L T D st₀ steps →
          Corresponds G (oNamed st₀ steps) (olabels steps) ρ →
            SafeConcurrentTrace pm ks L Rc (oNamed st₀ steps) (olabels steps) G ρ dat →
              CtlAtomic ks L (oNamed st₀ steps) (olabels steps) →
                VEffectCorr ks L Rc (oNamed st₀ steps) steps ρ →
                  EffectHandoff ks L Rc (oNamed st₀ steps) steps G ρ →
                    ValidityOnce ks steps → VFrame ks steps → VCoherent ks st₀ steps G ρ
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


La preuve passe par un énoncé intermédiaire qui sépare l'ordre des paires de ses conséquences :
les deux jeux de prémisses sont deux chemins vers le même ordre.

**`vcoherent_of_pairs`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 240 à 279. Texte source, preuve exclue :

```lean
/-- **The four statements on the logical store from the order of the pairs in conflict**
(B1.4.1.4; C33, C34.5). When every pair of steps in conflict has its events ordered by `hb` in
the order of the trace, under the coverage `VCovered` and the law `VFrame` of the store, the
four statements of `VCoherent` hold. The premises `VAccessed` and `InvOrdered` on one side,
`VEffectCorr`, `EffectHandoff` and `ValidityOnce` on the other, are two ways to that order. -/
theorem vcoherent_of_pairs (hirr : G.HbIrrefl) (hcov : VCovered ks steps ρ)
    (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps)
    (hp : ∀ i j x y l, i < j → steps[i]? = some x → steps[j]? = some y → VConflictAt ks x y l →
      ∀ a d, ρ.ev i = some a → ρ.ev j = some d → G.HB a d) :
    VCoherent ks st₀ steps G ρ :=
```

Sortie de `#check @Ern.ControlFlow.vcoherent_of_pairs` :

```text
@vcoherent_of_pairs : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {E U V S : Type} {G : Graph E Nat U V S} {ρ : StepEvents E} {st₀ : EState} {steps : List (ObsRec ks K)},
  G.HbIrrefl →
    VCovered ks steps ρ →
      OChain L T D st₀ steps →
        VFrame ks steps →
          (∀ (i j : Nat) (x y : ObsRec ks K) (l : Nat),
              i < j →
                steps[i]? = some x →
                  steps[j]? = some y →
                    VConflictAt ks x y l → ∀ (a d : E), ρ.ev i = some a → ρ.ev j = some d → G.HB a d) →
            VCoherent ks st₀ steps G ρ
```

Axiomes : `propext`, `Quot.sound`.


Pour un dernier fixateur qui est un `transfer`, le contenu lu est celui de la source avant ce
pas :

**`vread_content_transfer`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 353 à 368. Texte source, preuve exclue :

```lean
/-- **The content read after a transfer is the content of the source before it** (Spec 1 §63
`ok` effect; B1.4.1.4, B1.4.5). Under the deferred effect `obsD`: when the last step that fixes
the leaf `l` before a step that reads it is a transfer whose source of `l` is `l₀`, the content
read is the content of `l₀` before the transfer. On a well-formed state (C20). -/
theorem vread_content_transfer {rep : Nat → Nat}
    (hch : OChain L T (obsD ks rep) st₀ steps) {j k l₀ : Nat} {x y : ObsRec ks K}
    (hx : steps[j]? = some x) (hr : x.ReadsVO ks l) (hk : LastFixV ks steps l k j)
    (hy : steps[k]? = some y) (hwf : ConcurrentWF y.pre.1.1) {src dst : Nat}
    {w : KWritten (.transfer src dst)} (hreq : y.req = .kernel (.transfer src dst) w)
    (hsrc : xferSource y.req y.pre.1 y.post.1 l = some l₀) : x.pre.2 l = y.pre.2 l₀ :=
```

Sortie de `#check @Ern.ControlFlow.vread_content_transfer` :

```text
@vread_content_transfer : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {st₀ : EState}
  {steps : List (ObsRec ks K)} {l : Nat} {rep : Nat → Nat},
  OChain L T (obsD ks rep) st₀ steps →
    ∀ {j k l₀ : Nat} {x y : ObsRec ks K},
      steps[j]? = some x →
        ObsRec.ReadsVO ks x l →
          LastFixV ks steps l k j →
            steps[k]? = some y →
              ConcurrentWF y.pre.fst.fst →
                ∀ {src dst : Nat} {w : KWritten (KernelOp.transfer src dst)},
                  y.req = EReq.kernel (KernelOp.transfer src dst) w →
                    xferSource y.req y.pre.fst y.post.fst l = some l₀ → x.pre.snd l = y.pre.snd l₀
```

Axiomes : `propext`, `Quot.sound`.


Aucune invalidation intermédiaire n'est ignorée : entre le dernier fixateur et le lecteur, aucun
pas n'invalide la feuille.

**`lastFix_stays`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 340 à 351. Texte source, preuve exclue :

```lean
/-- **No invalidation between the last step that fixes a leaf and a step that reads it**
(B1.4.1.4; C27): the leaf is in the domain after the last step that fixes it before the reader,
and no step between the two invalidates it. A leaf that an intermediate step invalidates is
read only after a later step fixes it, and that step is then the last. -/
theorem lastFix_stays (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps) {j k : Nat}
    {x y : ObsRec ks K} (hx : steps[j]? = some x) (hr : x.ReadsVO ks l)
    (hk : LastFixV ks steps l k j) (hy : steps[k]? = some y) :
    VDomO ks y.post.1.1 l ∧
      ∀ m w, k < m → m < j → steps[m]? = some w → ¬ w.InvalidatesV ks l :=
```

Sortie de `#check @Ern.ControlFlow.lastFix_stays` :

```text
@lastFix_stays : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {st₀ : EState}
  {steps : List (ObsRec ks K)} {l : Nat},
  OChain L T D st₀ steps →
    VFrame ks steps →
      ∀ {j k : Nat} {x y : ObsRec ks K},
        steps[j]? = some x →
          ObsRec.ReadsVO ks x l →
            LastFixV ks steps l k j →
              steps[k]? = some y →
                VDomO ks y.post.fst.fst l ∧
                  ∀ (m : Nat) (w : ObsRec ks K), k < m → m < j → steps[m]? = some w → ¬ObsRec.InvalidatesV ks w l
```

Axiomes : `propext`, `Quot.sound`.


Portée : pour un O8 et un `issue`, le champ `realized` de `VEffectCorr` reste une prémisse
(A137) ; le `spawn` par valeur est hors du fragment. Les fins de validité sont traitées par
`ValidityOnce` et `EffectHandoff` ; `ValidityCorr` n'entre pas dans l'énoncé.

#### A133 — rapport entre les deux jeux de prémisses

Source : B1.4.1.4. Attendu : à éprouver. **Obtenu : l'ancien entraîne le nouveau sur les traces
sans invalidation ni début de validité ; le nouveau n'entraîne pas l'ancien.** Preuves
génériques.

- `vaccessed_new` : sous `VAccessed` et `VCovered`, sur une trace où aucun pas n'invalide et
  aucun ne commence une validité, les trois prémisses nouvelles tiennent, pour tout graphe,
  `EffectHandoff` ne portant alors sur aucune paire. `InvOrdered` n'est pas employée. **Hors de
  ces traces, l'implication n'est ni prouvée ni réfutée** : l'ancien jeu ne dit rien de la
  capacité d'un pas qui invalide.
- `not_vaccessed_of_realized` : dès qu'un pas de `EReq.Realized` fixe ou lit une feuille,
  `VAccessed` est fausse. Le témoin de transfert satisfait le nouveau jeu et contient un tel
  pas : c'est le contre-exemple du sens réciproque.

**`vaccessed_new`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 379 à 413. Texte source, preuve exclue :

```lean
/-- **`VAccessed` gives the three premises on the traces with no invalidation and no beginning
of validity** (B1.4.1.4). There every effect has a classified access, no step of
`EReq.Realized` has an effect, and no pair has a member with no classified access:
`EffectHandoff` holds of every graph, with no pair. -/
theorem vaccessed_new (hacc : VAccessed ks L Rc σ steps) (hcov : VCovered ks steps ρ)
    (hni : ∀ x ∈ steps, ∀ l, ¬ x.InvalidatesV ks l)
    (hnb : ∀ x ∈ steps, ∀ l, ¬ x.BeginsValidityV ks l) :
    VEffectCorr ks L Rc σ steps ρ ∧ EffectHandoff ks L Rc σ steps G ρ ∧
      ValidityOnce ks steps :=
```

Sortie de `#check @Ern.ControlFlow.vaccessed_new` :

```text
@vaccessed_new : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E U V S : Type} {Rc : CtlOrders}
  {σ : Nat → RefState} {G : Graph E Nat U V S} {ρ : StepEvents E} {steps : List (ObsRec ks K)},
  VAccessed ks L Rc σ steps →
    VCovered ks steps ρ →
      (∀ (x : ObsRec ks K), x ∈ steps → ∀ (l : Nat), ¬ObsRec.InvalidatesV ks x l) →
        (∀ (x : ObsRec ks K), x ∈ steps → ∀ (l : Nat), ¬ObsRec.BeginsValidityV ks x l) →
          VEffectCorr ks L Rc σ steps ρ ∧ EffectHandoff ks L Rc σ steps G ρ ∧ ValidityOnce ks steps
```

Axiomes : `propext`, `Quot.sound`.

**`not_vaccessed_of_realized`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 415 à 426. Texte source, preuve exclue :

```lean
/-- **`VAccessed` fails as soon as a step of `EReq.Realized` fixes or reads a leaf** (B1.4.1.4;
C36): such a step has no classified access. The premises `VEffectCorr`, `EffectHandoff` and
`ValidityOnce` do not give `VAccessed`. -/
theorem not_vaccessed_of_realized {i l : Nat} {x : ObsRec ks K} (hx : steps[i]? = some x)
    (hR : x.req.Realized = true) (h : x.FixesV ks l ∨ x.ReadsVO ks l) :
    ¬ VAccessed ks L Rc σ steps :=
```

Sortie de `#check @Ern.ControlFlow.not_vaccessed_of_realized` :

```text
@not_vaccessed_of_realized : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {Rc : CtlOrders} {σ : Nat → RefState}
  {steps : List (ObsRec ks K)} {i l : Nat} {x : ObsRec ks K},
  steps[i]? = some x → x.req.Realized = true → ObsRec.FixesV ks x l ∨ ObsRec.ReadsVO ks x l → ¬VAccessed ks L Rc σ steps
```

Axiomes : `propext`, `Quot.sound`.


#### A134 — composition

Source : B1.8, P36. Attendu : prouvé. **Obtenu : prouvé tel qu'écrit.** Preuve générique.
L'acceptation ne donne que l'hypothèse de composition ; toute autre prémisse est une prémisse de
l'exécution et de son graphe. **Cet énoncé n'a aucun habitant avec un effet de contenu** (A147).

**`accepted_vcoherence_ext`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 439 à 497. Texte source, preuve exclue :

```lean
/-- **The coherence of the logical store with the moves of content, from an accepted
configuration** (B1.8, P36, P37; B1.4.1.4; C51). An execution of the instance reaches, after a
prefix whose operation steps satisfy the hypothesis of composition, a configuration accepted
with `Ready`, and its rest satisfies the two hypotheses of `accepted_transport`. Under the nine
named premises of the composition, the condition on the controller leaves, and the named
premises `VEffectCorr`, `EffectHandoff`, `ValidityOnce` and `VFrame`, the four statements of
`VCoherent` hold of its operation steps. The acceptance gives the hypothesis of composition and
nothing else. -/
theorem accepted_vcoherence_ext {E U W : Type} {Rc : CtlOrders} {PC : Nat → Ob → Prop}
    (hr : rdy) {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics}
    {V₀ : VStore} {p : Prog (obsInterface ks L K T D)}
    {tr tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    {cfg : Config (obsInterface ks L K T D)} {G : Events.Graph E Nat U Nat W} {ρ : StepEvents E}
    {steps : List (ObsRec ks K)}
    (hx : OExecution P (obsResult ks L K T D) pol statics V₀ p tr cfg G ρ)
    (hsteps : steps = obsRecs (obsInit ks L K T D statics V₀ p).st tr)
    (htr : tr = tr₁ ++ tr₂)
    (hpre : SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr₁))
    (hmid : ∀ m, ERun P (obsResult ks L K T D) pol (obsInit ks L K T D statics V₀ p) tr₁ m →
      Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts
        (m.image (safeMap pm ks L K T D)) ∧
      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂))
    {A : AccessData G (olabels steps) ρ} (hOrderLegal : G.OrderLegal)
    (hStepOrders : StepOrders ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hUnitLeaf : UnitLeaf ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hConfinedExcl : ConfinedExcl ks
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps))
    (hConfinedHandoff : ConfinedHandoff ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hSynchronized : SyncOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hHandoff : HandoffOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ)
    (hLifetime : LifetimeOrdered G A) (hLockOrder : LockEdge G (olabels steps) ρ)
    (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h12 : CtlAtomic ks L (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps))
    (hec : VEffectCorr ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) steps ρ)
    (heh : EffectHandoff ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) steps G ρ)
    (hvo : ValidityOnce ks steps) (hfr : VFrame ks steps) :
    VCoherent ks (obsInit ks L K T D statics V₀ p).st steps G ρ :=
```

Sortie de `#check @Ern.ControlFlow.accepted_vcoherence_ext` :

```text
@accepted_vcoherence_ext : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {pm : ProviderMeta} [inst : DecidablePred ks.SharedMutable] {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {E U W : Type} {Rc : CtlOrders} {PC : Nat → Ob → Prop},
  rdy →
    ∀ {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics} {V₀ : VStore}
      {p : Prog (obsInterface ks L K T D)}
      {tr tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
      {cfg : Config (obsInterface ks L K T D)} {G : Graph E Nat U Nat W} {ρ : StepEvents E}
      {steps : List (ObsRec ks K)},
      OExecution P (obsResult ks L K T D) pol statics V₀ p tr cfg G ρ →
        steps = obsRecs (obsInit ks L K T D statics V₀ p).st tr →
          tr = tr₁ ++ tr₂ →
            SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr₁) →
              (∀ (m : Config (obsInterface ks L K T D)),
                  ERun P (obsResult ks L K T D) pol (obsInit ks L K T D statics V₀ p) tr₁ m →
                    Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts (Config.image (safeMap pm ks L K T D) m) ∧
                      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂)) →
                ∀ {A : AccessData G (olabels steps) ρ},
                  G.OrderLegal →
                    StepOrders ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ →
                      UnitLeaf ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ →
                        ConfinedExcl ks (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) →
                          ConfinedHandoff ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G
                              ρ →
                            SyncOrdered ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G
                                ρ →
                              HandoffOrdered ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps)
                                  G ρ →
                                LifetimeOrdered G A →
                                  LockEdge G (olabels steps) ρ →
                                    DDSound ks.toK →
                                      StaticsOK statics →
                                        CtlAtomic ks L (oNamed (obsInit ks L K T D statics V₀ p).st steps)
                                            (olabels steps) →
                                          VEffectCorr ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) steps
                                              ρ →
                                            EffectHandoff ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps)
                                                steps G ρ →
                                              ValidityOnce ks steps →
                                                VFrame ks steps →
                                                  VCoherent ks (obsInit ks L K T D statics V₀ p).st steps G ρ
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A135 — témoin non vide

Source : B1.4.1.4. Attendu : construit. **Obtenu : construit**, avec trois contextes au lieu de
deux : le contexte 0 crée le lecteur (contexte 1) et le déplaceur (contexte 2). Exécution
concrète, 17 pas, graphe de 20 événements.

Le contexte 2 transfère la feuille 4 vers la feuille 5, non observée, puis restitue son
autorité ; le contexte 1 lit la feuille 5. Dans le graphe, la lecture `acquire` du contexte 1
lit depuis l'écriture `release` du contexte 2. Les prémisses de A132 sont établies par des
vérifications décidables (`veffectCorr_of_check`, `effectHandoff_of_check`,
`validityOnce_of_check`, `vframe_obsD`), et **la conclusion `VCoherent` vient de
`vcoherence_ext`**, non d'un calcul. `hb` relie l'événement du `transfert` (pas 12) à celui de la
lecture (pas 16) ; le contenu lu est celui de la source avant le transfert, 9, par
`vread_content_transfer`.

Variante demandée, sur la même exécution : le membre tardif est le `transfert` du contexte 2
(pas 12), le membre précoce l'écriture O10 de la feuille 4 par le contexte 0 (pas 0) ; `hb` les
relie. Troisième constat, pour A131 : `hb` relie la lecture de la feuille 7 (pas 4) à la sortie
de cadre qui termine la validité de son stockage (pas 5), par `classified_end_hb`.

**`witness_transfer_read`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 178 à 241 ; source en section 9. Sortie de `#check @Ern.ControlFlow.witness_transfer_read` :

```text
@witness_transfer_read : ∀ {pm : ProviderMeta},
  OExecution (noRealFail (owI ty0 XW.T XW.D)) (obsResult kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)
      TrapPolicy.localStop atomicStatics OW42.V0 XW.prog XW.tr XW.fin (XW.G false).toGraph XW.K ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders XW.σ (olabels XW.steps) (XW.G false).toGraph XW.K
        (XW.dat false) ∧
      VEffectCorr kAtomic mutexLayout refOrders XW.σ XW.steps XW.K ∧
        EffectHandoff kAtomic mutexLayout refOrders XW.σ XW.steps (XW.G false).toGraph XW.K ∧
          ValidityOnce kAtomic XW.steps ∧
            ValidityCorr kAtomic XW.steps (XW.G false).toGraph XW.K (XW.dat false).sid id ∧
              VCoherent kAtomic XW.st₀ XW.steps (XW.G false).toGraph XW.K ∧
                (∃ y x,
                    XW.steps[12]? = some y ∧
                      XW.steps[16]? = some x ∧
                        y.ctx = 2 ∧
                          x.ctx = 1 ∧
                            y.req.IsTransfer = true ∧
                              ObsRec.FixesV kAtomic y 5 ∧
                                ObsRec.ReadsVO kAtomic x 5 ∧
                                  StepPrec (XW.G false).toGraph XW.K 12 16 ∧
                                    x.pre.snd 5 = y.pre.snd 4 ∧ y.pre.snd 4 = some 9) ∧
                  (∃ w y,
                      XW.steps[0]? = some w ∧
                        XW.steps[12]? = some y ∧
                          w.ctx = 0 ∧
                            y.ctx = 2 ∧
                              w.req.Realized = false ∧
                                ObsRec.FixesV kAtomic w 4 ∧
                                  ObsRec.ReadsVO kAtomic y 4 ∧ StepPrec (XW.G false).toGraph XW.K 0 12) ∧
                    ∃ x y,
                      XW.steps[4]? = some x ∧
                        XW.steps[5]? = some y ∧
                          ObsRec.ReadsVO kAtomic x 7 ∧
                            ObsRec.EndsValidityV kAtomic y 7 ∧ StepPrec (XW.G false).toGraph XW.K 4 5 ∧ 4 < 5
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A136 — jumeau

Source : C46 ; B1.4.1.4. Attendu : construit si représentable. **Obtenu : construit.** Exécution
concrète : la même, avec un graphe où la lecture `acquire` du contexte 1 lit depuis l'écriture
initiale, de même valeur. La cession choisie est la restitution par `release` : `Corresponds`
n'en force pas l'ordre.

L'exécution est une `SafeConcurrentTrace` ; `CtlAtomic`, `VEffectCorr`, `ValidityOnce`,
`ValidityCorr` et `VFrame` tiennent ; `EffectHandoff` échoue ; `hb` ne relie pas l'événement du
`transfert` à celui de la lecture ; `VCoherent` échoue. **`EffectHandoff` ne suit donc d'aucune
autre prémisse de `vcoherence_ext` : elle est nécessaire.**

**`witness_transfer_unordered`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 243 à 280 ; source en section 9. Sortie de `#check @Ern.ControlFlow.witness_transfer_unordered` :

```text
@witness_transfer_unordered : ∀ {pm : ProviderMeta},
  OExecution (noRealFail (owI ty0 XW.T XW.D)) (obsResult kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)
      TrapPolicy.localStop atomicStatics OW42.V0 XW.prog XW.tr XW.fin (XW.G true).toGraph XW.K ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders XW.σ (olabels XW.steps) (XW.G true).toGraph XW.K
        (XW.dat true) ∧
      CtlAtomic kAtomic mutexLayout XW.σ (olabels XW.steps) ∧
        VEffectCorr kAtomic mutexLayout refOrders XW.σ XW.steps XW.K ∧
          ValidityOnce kAtomic XW.steps ∧
            ValidityCorr kAtomic XW.steps (XW.G true).toGraph XW.K (XW.dat true).sid id ∧
              VFrame kAtomic XW.steps ∧
                ¬EffectHandoff kAtomic mutexLayout refOrders XW.σ XW.steps (XW.G true).toGraph XW.K ∧
                  ¬StepPrec (XW.G true).toGraph XW.K 12 16 ∧ ¬VCoherent kAtomic XW.st₀ XW.steps (XW.G true).toGraph XW.K
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A137 — stockage d'autorité O8 et `issue`

Source : C27 ; S1 §65. Attendu : seulement si la même preuve passe. **Obtenu : partiel.** La
capacité passe par la même preuve (`store_cap`, sur la cible, dans l'état du pas ;
`issue_cap`, sur la destination), et A128 et A129 s'y appliquent par les énoncés génériques
`effect_marker` et `effect_pair_hb`. **Obstacle, en une phrase :** il n'est pas établi qu'un O8
ou un `issue` n'invalide aucune feuille et ne touche que sa destination, de sorte que le champ
`realized` de `VEffectCorr` reste une prémisse pour eux. Aucun témoin.

**`store_cap`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 401 à 415. Texte source, preuve exclue :

```lean
/-- **The capability of the context of the storage of an authority on its target is `Modify`
in the state of the step** (Spec 1 §65.3; C22.6, C43), on an `EncapsulatedTrace` from the
initial state of Spec 1 §47. -/
theorem store_cap (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps)) {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) {a p l : Nat} {w : KWritten (.store a p)}
    (hr : x.req = .kernel (.store a p) w) (hl : l ∈ footprint x.pre.1.1.P p) :
    cap x.pre.1.1 x.pre.1.2.1 x.ctx l = some .modify :=
```

Sortie de `#check @Ern.ControlFlow.store_cap` :

```text
@store_cap : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {pm : ProviderMeta}
  {statics : Statics} {st₀ : EState} {steps : List (ObsRec ks K)},
  DDSound ks.toK →
    StaticsOK statics →
      st₀.fst = (SC.ofS3 (S3.init statics), [], []) →
        OChain L T D st₀ steps →
          EncapRun pm ks L (oNamed st₀ steps) (olabels steps) →
            ∀ {i : Nat} {x : ObsRec ks K},
              steps[i]? = some x →
                ∀ {a p l : Nat} {w : KWritten (KernelOp.store a p)},
                  x.req = EReq.kernel (KernelOp.store a p) w →
                    l ∈ footprint x.pre.fst.fst.P p → cap x.pre.fst.fst x.pre.fst.snd.fst x.ctx l = some Mode.modify
```

Axiomes : `propext`, `Quot.sound`.

**`issue_cap`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 432 à 453. Texte source, preuve exclue :

```lean
/-- **The capability of the context of `issue` on its destination is `Modify`** (Spec 1 §77;
C22.6, C43), on an `EncapsulatedTrace` from the initial state of Spec 1 §47. -/
theorem issue_cap (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps)) {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) {a dst l : Nat} {region : List Nat}
    (hr : x.req = .issue a region dst) (hl : l ∈ footprint x.pre.1.1.P dst) :
    cap x.pre.1.1 x.pre.1.2.1 x.ctx l = some .modify :=
```

Sortie de `#check @Ern.ControlFlow.issue_cap` :

```text
@issue_cap : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {pm : ProviderMeta}
  {statics : Statics} {st₀ : EState} {steps : List (ObsRec ks K)},
  DDSound ks.toK →
    StaticsOK statics →
      st₀.fst = (SC.ofS3 (S3.init statics), [], []) →
        OChain L T D st₀ steps →
          EncapRun pm ks L (oNamed st₀ steps) (olabels steps) →
            ∀ {i : Nat} {x : ObsRec ks K},
              steps[i]? = some x →
                ∀ {a dst l : Nat} {region : List Nat},
                  x.req = EReq.issue a region dst →
                    l ∈ footprint x.pre.fst.fst.P dst → cap x.pre.fst.fst x.pre.fst.snd.fst x.ctx l = some Mode.modify
```

Axiomes : `propext`, `Quot.sound`.



### Lot 13 — acceptation concurrente

Modules : `AcceptFacts`, `AcceptGuar`, `AcceptReady`, `AcceptInv`, `AcceptStoreLimit` (théorie) ;
`AcceptCentralSafe`, `AcceptCentralChecks`, `AcceptNoUncovered`, `AcceptCentralCompose`
(témoins). Tout le lot est posé sur l'instance sûre `safeInterface`, avec `safeJudg`, le domaine
typé `resDom`, et `rdy := True`. Aucun énoncé d'acceptation n'est posé avec `rdy := False`.

#### A138 — stabilité des faits

Source : B1.7, P33. Attendu : prouvé, conditions listées. **Obtenu : prouvé**, depuis les états
de l'invariant du noyau. Preuves génériques. La condition exacte par fait est `SFact.Supported`
(section 4) ; la table est en section 7.

**`Held.guar`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 227 à 234. Texte source, preuve exclue :

```lean
/-- **Stability of `held`** (B1.7, P33): a step within the guarantee of another context keeps
what the context holds, from a state of the kernel invariant. -/
theorem Held.guar {s s' : EState} {a c d : Nat} (hk : KInvCA s.1.1) (hg : GuarOf d s s')
    (hdc : d ≠ c) (h : Held s.1.1 a c) : Held s'.1.1 a c :=
```

Sortie de `#check @Ern.ControlFlow.Held.guar` :

```text
@Held.guar : ∀ {s s' : EState} {a c d : Nat},
  KInvCA s.fst.fst → GuarOf d s s' → d ≠ c → Held s.fst.fst a c → Held s'.fst.fst a c
```

Axiomes : `propext`, `Quot.sound`.

**`exer_guar`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 236 à 242. Texte source, preuve exclue :

```lean
/-- **Stability of `exer`** (B1.7, P33): a step within the guarantee of another context does not
lower the effective mode of an authority that the context holds. -/
theorem exer_guar {s s' : EState} {a c d : Nat} {m : Mode} {l : Nat} (hk : KInvCA s.1.1)
    (hg : GuarOf d s s') (hdc : d ≠ c) (h : Held s.1.1 a c)
    (he : Allows (effective s.1.1.flat a l) m) : Allows (effective s'.1.1.flat a l) m :=
```

Sortie de `#check @Ern.ControlFlow.exer_guar` :

```text
@exer_guar : ∀ {s s' : EState} {a c d : Nat} {m : Mode} {l : Nat},
  KInvCA s.fst.fst →
    GuarOf d s s' →
      d ≠ c → Held s.fst.fst a c → Allows (effective s.fst.fst.flat a l) m → Allows (effective s'.fst.fst.flat a l) m
```

Axiomes : `propext`, `Quot.sound`.

**`init_guar`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 244 à 257. Texte source, preuve exclue :

```lean
/-- **Stability of `init`** (B1.7, P33; C45, L2): a leaf on which an authority held by the
context has a present effective mode is not de-initialized by a step within the guarantee of
another context: no authority attributable to that other context has the effective mode `Modify`
on it (`attr_compat`). -/
theorem init_guar {s s' : EState} {a c d : Nat} {m : Mode} {l : Nat} (hk : KInvCA s.1.1)
    (hg : GuarOf d s s') (hdc : d ≠ c) (h : Held s.1.1 a c)
    (he : Allows (effective s.1.1.flat a l) m) (hi : s.1.1.I l = .init) :
    s'.1.1.I l = .init :=
```

Sortie de `#check @Ern.ControlFlow.init_guar` :

```text
@init_guar : ∀ {s s' : EState} {a c d : Nat} {m : Mode} {l : Nat},
  KInvCA s.fst.fst →
    GuarOf d s s' →
      d ≠ c →
        Held s.fst.fst a c →
          Allows (effective s.fst.fst.flat a l) m → s.fst.fst.I l = InitSt.init → s'.fst.fst.I l = InitSt.init
```

Axiomes : `propext`, `Quot.sound`.

**`SState.inv_rely`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 276 à 312. Texte source, preuve exclue :

```lean
/-- **Stability under the rely** (B1.7, P33): an analysis state whose facts bear on what the
context `c` holds, read on the states of the kernel invariant, is kept by every transition of the
rely of `c`. The usability of a leaf and the validity of its anchors are not transported: they
follow from the invariant in the successor (`leafOfUsable_of_eff`, `depsValid_of_usable`). -/
theorem SState.inv_rely {c : Nat} {A : SState K} (hsup : ∀ f ∈ A, f.Supported c A) {e : Env}
    {s s' : EState} (h : A.inv e s) (hr : RelyOf c s s') : A.inv e s' :=
```

Sortie de `#check @Ern.ControlFlow.SState.inv_rely` :

```text
@SState.inv_rely : ∀ {K : TyContract} {c : Nat} {A : SState K},
  (∀ (f : SFact K), f ∈ A → SFact.Supported c A f) → ∀ {e : Env} {s s' : EState}, A.inv e s → RelyOf c s s' → A.inv e s'
```

Axiomes : `propext`, `Quot.sound`.

**`SState.stable_obs`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 314 à 321. Texte source, preuve exclue :

```lean
/-- **Stability on the instance with observed leaves** (B1.7, P33). The type contract of the
facts need not be that of the instance. -/
theorem SState.stable_obs {ks : KShared} {L : MutexLayout} {K' : TyContract} {T : TypeContracts}
    {D : DeferredV} {Φ : Nat → Nat → Prop} {guar : EState → EState → Prop}
    {dom : (r : EReq) → OObs ks K' r → EState → Prop} {c : Nat} {A : SState K}
    (hsup : ∀ f ∈ A, f.Supported c A) :
    Stable (obsJudg ks L K' T D Φ (RelyOf c) guar dom) A.inv :=
```

Sortie de `#check @Ern.ControlFlow.SState.stable_obs` :

```text
@SState.stable_obs : ∀ {K : TyContract} {ks : KShared} {L : MutexLayout} {K' : TyContract} {T : TypeContracts}
  {D : DeferredV} {Φ : Nat → Nat → Prop} {guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K' r → EState → Prop} {c : Nat} {A : SState K},
  (∀ (f : SFact K), f ∈ A → SFact.Supported c A f) → Stable (obsJudg ks L K' T D Φ (RelyOf c) guar dom) A.inv
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Fait instable, avec son contre-exemple : un fait sur une autorité qu'un autre contexte tient.
Depuis l'état qui suit les créations du témoin central — état atteint — la fin du contexte 2 est
un pas réussi de l'instance sûre, dans le rely du contexte 1, et rompt « le contexte 2 tient
l'autorité 2 » et « le mode effectif de l'autorité 2 permet `Observe` sur la feuille 3 ».

**`ACS.witness_unstable_exer`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 160 à 184 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.witness_unstable_exer` :

```text
ACS.witness_unstable_exer : ∀ (pm : ProviderMeta),
  (ACS.I pm).step EReq.terminate 2 ((), ()) AWC.cfgA.st ACS.sE ∧
    RelyOf 1 AWC.cfgA.st ACS.sE ∧
      (RFact.held 2 2).den AWC.cfgA.st.fst ∧
        ¬(RFact.held 2 2).den ACS.sE.fst ∧
          (RFact.exer 2 Mode.observe 3).den AWC.cfgA.st.fst ∧
            ¬(RFact.exer 2 Mode.observe 3).den ACS.sE.fst ∧
              ¬Stable (ACS.JO 1) (SState.inv [SFact.ref (RFact.exer 2 Mode.observe 3)]) ∧ ACS.A₁.inv Env.empty ACS.sE
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A139 — garantie

Source : B1.7, P33 ; S1 §66, §68 ; C37 pour `readShared`, C7 pour la fin de contexte. Attendu :
prouvé pour ces quatre formes. **Obtenu : prouvé pour les quatre, et pour les autres formes des
règles d'instance.** Preuves génériques, posées sur le pas de la référence que contient un pas
réussi de l'instance sûre.

- lecture ordinaire (S1 §66), `readShared` (C37) : le pas ne change rien ; il est dans la
  garantie de tout contexte ;
- `store` (C39 ; S1 §68) : les feuilles écrites deviennent `Init`, rien d'autre ne change ;
- fin de contexte (C7) : depuis un état de l'invariant du noyau, le pas est dans la garantie du
  contexte qui se termine. Une autorité tenue par un cadre d'un autre contexte survit à la sortie
  du cadre initial (S1 §73, §49.8).

**`guar_read`** — `formal/Ern/ControlFlow/AcceptGuar.lean`, lignes 66 à 71. Texte source, preuve exclue :

```lean
/-- **Guarantee of the ordinary read** (B1.7, P33; Spec 1 §66): a successful ordinary read of the
context `c` is within `GuarOf c`, and within the guarantee of every context: it changes
nothing. -/
theorem guar_read {c d a : Nat} {ls : List Nat} {s s' : EState}
    (h : LStep ks L (.kernel c (.read a ls)) s.1 s'.1) : GuarOf d s s' :=
```

Sortie de `#check @Ern.ControlFlow.guar_read` :

```text
@guar_read : ∀ {ks : KShared} {L : MutexLayout} {c d a : Nat} {ls : List Nat} {s s' : EState},
  LStep ks L (Label.kernel c (KernelOp.read a ls)) s.fst s'.fst → GuarOf d s s'
```

Axiomes : `propext`, `Quot.sound`.

**`guar_readShared`** — `formal/Ern/ControlFlow/AcceptGuar.lean`, lignes 73 à 77. Texte source, preuve exclue :

```lean
/-- **Guarantee of `readShared`** (B1.7, P33; C37): a successful `readShared` of the context `c`
is within `GuarOf c`, and within the guarantee of every context: it changes nothing. -/
theorem guar_readShared {c d a l v : Nat} {ord : MemOrder} {s s' : EState}
    (h : LStep ks L (.readShared c a l ord v) s.1 s'.1) : GuarOf d s s' :=
```

Sortie de `#check @Ern.ControlFlow.guar_readShared` :

```text
@guar_readShared : ∀ {ks : KShared} {L : MutexLayout} {c d a l v : Nat} {ord : MemOrder} {s s' : EState},
  LStep ks L (Label.readShared c a l ord v) s.fst s'.fst → GuarOf d s s'
```

Axiomes : `propext`, `Quot.sound`.

**`guar_store`** — `formal/Ern/ControlFlow/AcceptGuar.lean`, lignes 79 à 92. Texte source, preuve exclue :

```lean
/-- **Guarantee of the concurrent `writeShared`** (B1.7, P33; C39): a successful `store` or RMW
of the context `c` is within `GuarOf c`, and within the guarantee of every context: the written
leaves become `Init`, nothing else changes. Under `DDSound` (Spec 1 §80), for the kernel
invariant. -/
theorem guar_store (hdd : DDSound ks.toK) {c d a : Nat} {ls : List Nat} {ord : Option MemOrder}
    {kind : WriteKind} {s s' : EState}
    (h : LStep ks L (.writeShared c a ls ord kind) s.1 s'.1) : GuarOf d s s' :=
```

Sortie de `#check @Ern.ControlFlow.guar_store` :

```text
@guar_store : ∀ {ks : KShared} {L : MutexLayout},
  DDSound ks.toK →
    ∀ {c d a : Nat} {ls : List Nat} {ord : Option MemOrder} {kind : WriteKind} {s s' : EState},
      LStep ks L (Label.writeShared c a ls ord kind) s.fst s'.fst → GuarOf d s s'
```

Axiomes : `propext`, `Quot.sound`.

**`guar_terminate`** — `formal/Ern/ControlFlow/AcceptGuar.lean`, lignes 138 à 199. Texte source, preuve exclue :

```lean
/-- **Guarantee of the context end** (B1.7, P33; C7): from a state of the kernel invariant (C20),
a successful `terminate` of the context `d` is within `GuarOf d`. An authority held by a frame
that is not a frame of `d` survives the exit of the initial frame of `d` (Spec 1 §73, `Survives`;
§49.8); re-anchoring only shortens the origin chains, so its effective mode does not decrease
(`eff_keep_sub`). Under `DDSound` (Spec 1 §80). -/
theorem guar_terminate (hdd : DDSound ks.toK) {d : Nat} {s s' : EState}
    (h : LStep ks L (.terminate d) s.1 s'.1) (hk : KInvCA s.1.1) : GuarOf d s s' :=
```

Sortie de `#check @Ern.ControlFlow.guar_terminate` :

```text
@guar_terminate : ∀ {ks : KShared} {L : MutexLayout},
  DDSound ks.toK →
    ∀ {d : Nat} {s s' : EState}, LStep ks L (Label.terminate d) s.fst s'.fst → KInvCA s.fst.fst → GuarOf d s s'
```

Axiomes : `propext`, `Quot.sound`.


Autres formes, une ligne chacune : écriture ordinaire, établi (`guar_write`) ; écriture d'une
région partagée héritée, établi (`guar_sharedWrite`) ; RMW, établi par `guar_store`, dont
l'étiquette couvre les deux sortes d'écriture ; comparaison-échange, établi (`guar_cas`).

**`guar_write`** — `formal/Ern/ControlFlow/AcceptGuar.lean`, lignes 94 à 114. Texte source, preuve exclue :

```lean
/-- **Guarantee of the ordinary write** (B1.7, P33; Spec 1 §67): a successful ordinary write is
within the guarantee of every context: the written leaves become `Init`, nothing else changes.
Under `DDSound` (Spec 1 §80), for the kernel invariant. -/
theorem guar_write (hdd : DDSound ks.toK) {c d a : Nat} {ls : List Nat} {s s' : EState}
    (h : LStep ks L (.kernel c (.write a ls)) s.1 s'.1) : GuarOf d s s' :=
```

Sortie de `#check @Ern.ControlFlow.guar_write` :

```text
@guar_write : ∀ {ks : KShared} {L : MutexLayout},
  DDSound ks.toK →
    ∀ {c d a : Nat} {ls : List Nat} {s s' : EState},
      LStep ks L (Label.kernel c (KernelOp.write a ls)) s.fst s'.fst → GuarOf d s s'
```

Axiomes : `propext`, `Quot.sound`.

**`guar_sharedWrite`** — `formal/Ern/ControlFlow/AcceptGuar.lean`, lignes 116 à 136. Texte source, preuve exclue :

```lean
/-- **Guarantee of the shared write** (B1.7, P33; Spec 1 §68): a successful inherited
`writeShared` is within the guarantee of every context: the written leaves become `Init`, nothing
else changes. Under `DDSound` (Spec 1 §80), for the kernel invariant. -/
theorem guar_sharedWrite (hdd : DDSound ks.toK) {c d a : Nat} {ls : List Nat} {s s' : EState}
    (h : LStep ks L (.kernel c (.writeShared a ls)) s.1 s'.1) : GuarOf d s s' :=
```

Sortie de `#check @Ern.ControlFlow.guar_sharedWrite` :

```text
@guar_sharedWrite : ∀ {ks : KShared} {L : MutexLayout},
  DDSound ks.toK →
    ∀ {c d a : Nat} {ls : List Nat} {s s' : EState},
      LStep ks L (Label.kernel c (KernelOp.writeShared a ls)) s.fst s'.fst → GuarOf d s s'
```

Axiomes : `propext`, `Quot.sound`.

**`guar_cas`** — `formal/Ern/ControlFlow/AcceptGuar.lean`, lignes 201 à 223. Texte source, preuve exclue :

```lean
/-- **Guarantee of the compare-and-exchange** (B1.7, P33; C39): a successful compare-and-exchange
is within the guarantee of every context: on success it has the O11 effect on its unit, on
failure it changes nothing. Under `DDSound` (Spec 1 §80), for the kernel invariant. -/
theorem guar_cas (hdd : DDSound ks.toK) {c d a l : Nat} {su fa : MemOrder} {br : CasBranch}
    {s s' : EState} (h : LStep ks L (.cas c a l su fa br) s.1 s'.1) : GuarOf d s s' :=
```

Sortie de `#check @Ern.ControlFlow.guar_cas` :

```text
@guar_cas : ∀ {ks : KShared} {L : MutexLayout},
  DDSound ks.toK →
    ∀ {c d a l : Nat} {su fa : MemOrder} {br : CasBranch} {s s' : EState},
      LStep ks L (Label.cas c a l su fa br) s.fst s'.fst → GuarOf d s s'
```

Axiomes : `propext`, `Quot.sound`.


#### A140 — `Ready` dérivé

Source : B1.7, P31. Attendu : prouvé ; liste des faits par forme. **Obtenu : partiel.** `Ready`
est établi depuis les faits pour les trois formes, mais deux prémisses restent sur l'état
d'analyse, et l'une d'elles ne peut pas être tenue par un état d'analyse stable pour une lecture
d'un contenu de `V`. Résultats d'instance.

Faits par forme (détail en section 7) : `held a c`, `quiet`, et par feuille de la région
`exer a Observe l` — plus `init l` pour les deux lectures, non pour le `store`, qui ne lit aucun
contenu. Conditions statiques, qui ne lisent aucun état : la feuille d'une lecture ordinaire
n'est pas `Atomic` (C42) ; l'unité d'un `readShared` est `SharedMutable`, de discipline `Atomic`
de taille non nulle, avec un ordre de chargement (C37, C40) ; la région d'un `store` suit la
table de C35–C40.

Prémisses gardées :

- **pour les trois formes : une observation admissible existe** (`hdom`). Avec le domaine typé
  elle est déchargée sur le témoin central ; elle n'est pas dérivée des faits ;
- **pour la lecture ordinaire : le contrat de la lecture** (`hT`, S1 §66.3). Pour une région de
  feuilles observées il ne demande rien (`readOKO_of_observed`). Pour une région dont une
  feuille est dans le domaine de `V`, il demande un contenu présent et valide, et **aucun état
  d'analyse stable sous le rely lu des droits ne le fournit** (`not_ready_read_store`,
  assemblage). A140 ne vaut donc, comme `Ready` dérivé, que pour les régions de feuilles
  observées.

**`ready_read`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 97 à 122. Texte source, preuve exclue :

```lean
/-- **`Ready` of an ordinary read, established** (B1.7, P31; Spec 1 §66; C22, C42). In every
state of the analysis state: the kernel invariant, the authority held by the context, a present
effective mode and `Init` on each leaf of the region, no synchronization entry. Conditions that
no state enters: no leaf of the region is `Atomic` (C42). The contract of the read (Spec 1
§66.3) is a premise on the analysis state, and so is an admissible observation. -/
theorem ready_read {a : Env → Nat} {ls : Env → List Nat}
    (hk : ∀ e s, A e s → KInvCA s.1.1) (hheld : ∀ e s, A e s → Held s.1.1 (a e) c)
    (hexer : ∀ e s, A e s → ∀ l ∈ ls e, Allows (effective s.1.1.flat (a e) l) .observe)
    (hinit : ∀ e s, A e s → ∀ l ∈ ls e, s.1.1.I l = .init)
    (hquiet : ∀ e s, A e s → s.1.2.1 = []) (hna : ∀ e, ∀ l ∈ ls e, ¬ AtomicLeaf ks l)
    (hT : ∀ e s, A e s → T.readOK s.1 s.2 c (a e) (ls e))
    (hdom : ∀ e s, A e s → ∃ o, dom (.kernel (.read (a e) (ls e)) ()) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls) :=
```

Sortie de `#check @Ern.ControlFlow.ready_read` :

```text
@ready_read : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {A : Env → EState → Prop} {a : Env → Nat}
  {ls : Env → List Nat},
  (∀ (e : Env) (s : EState), A e s → KInvCA s.fst.fst) →
    (∀ (e : Env) (s : EState), A e s → Held s.fst.fst (a e) c) →
      (∀ (e : Env) (s : EState),
          A e s → ∀ (l : Nat), l ∈ ls e → Allows (effective s.fst.fst.flat (a e) l) Mode.observe) →
        (∀ (e : Env) (s : EState), A e s → ∀ (l : Nat), l ∈ ls e → s.fst.fst.I l = InitSt.init) →
          (∀ (e : Env) (s : EState), A e s → s.fst.snd.fst = []) →
            (∀ (e : Env) (l : Nat), l ∈ ls e → ¬AtomicLeaf ks l) →
              (∀ (e : Env) (s : EState), A e s → T.readOK s.fst s.snd c (a e) (ls e)) →
                (∀ (e : Env) (s : EState), A e s → ∃ o, dom (EReq.kernel (KernelOp.read (a e) (ls e)) ()) o s) →
                  Ready (safeJudg pm ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ready_readShared`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 124 à 153. Texte source, preuve exclue :

```lean
/-- **`Ready` of a `readShared`, established** (B1.7, P31; C37; C22). In every state of the
analysis state: the kernel invariant, the authority held by the context, a present effective mode
and `Init` on the unit, no synchronization entry. Conditions that no state enters: the unit is
`SharedMutable`, its discipline is `Atomic` of non-zero size, and the order is one of a load
(C37.3, C37.4, C40). An admissible observation is a premise. -/
theorem ready_readShared {a l : Env → Nat} {ord : Env → MemOrder}
    (hk : ∀ e s, A e s → KInvCA s.1.1) (hheld : ∀ e s, A e s → Held s.1.1 (a e) c)
    (hexer : ∀ e s, A e s → Allows (effective s.1.1.flat (a e) (l e)) .observe)
    (hinit : ∀ e s, A e s → s.1.1.I (l e) = .init) (hquiet : ∀ e s, A e s → s.1.2.1 = [])
    (hsh : ∀ e, ks.SharedMutable (l e))
    (hat : ∀ e, ∃ sz al, ks.SharedDiscipline (l e) = some (.atomic sz al))
    (hnz : ∀ e, ¬ ZeroAtomic ks (l e)) (hord : ∀ e, LoadOrderOK (ord e))
    (hdom : ∀ e s, A e s → ∃ o, dom (.readShared (a e) (l e) (ord e)) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c A (sharedReq ks L K T D a l ord) :=
```

Sortie de `#check @Ern.ControlFlow.ready_readShared` :

```text
@ready_readShared : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {A : Env → EState → Prop} {a l : Env → Nat}
  {ord : Env → MemOrder},
  (∀ (e : Env) (s : EState), A e s → KInvCA s.fst.fst) →
    (∀ (e : Env) (s : EState), A e s → Held s.fst.fst (a e) c) →
      (∀ (e : Env) (s : EState), A e s → Allows (effective s.fst.fst.flat (a e) (l e)) Mode.observe) →
        (∀ (e : Env) (s : EState), A e s → s.fst.fst.I (l e) = InitSt.init) →
          (∀ (e : Env) (s : EState), A e s → s.fst.snd.fst = []) →
            (∀ (e : Env), ks.SharedMutable (l e)) →
              (∀ (e : Env), ∃ sz al, ks.SharedDiscipline (l e) = some (Discipline.atomic sz al)) →
                (∀ (e : Env), ¬ZeroAtomic ks (l e)) →
                  (∀ (e : Env), LoadOrderOK (ord e)) →
                    (∀ (e : Env) (s : EState), A e s → ∃ o, dom (EReq.readShared (a e) (l e) (ord e)) o s) →
                      Ready (safeJudg pm ks L K T D Φ rely guar dom) c A (sharedReq ks L K T D a l ord)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ready_store`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 155 à 182. Texte source, preuve exclue :

```lean
/-- **`Ready` of a `store`, established** (B1.7, P31; C39; Spec 1 §68; C22). In every state of
the analysis state: the kernel invariant, the authority held by the context, a present effective
mode on each leaf of the region, no synchronization entry. Conditions that no state enters: the
leaves of the region are `SharedMutable` and the region and its order follow the table of
C35–C40. An admissible observation is a premise. -/
theorem ready_store {a : Env → Nat} {ls : Env → List Nat} {ord : Env → Option MemOrder}
    {w : Env → Nat → Nat}
    (hk : ∀ e s, A e s → KInvCA s.1.1) (hheld : ∀ e s, A e s → Held s.1.1 (a e) c)
    (hexer : ∀ e s, A e s → ∀ l ∈ ls e, Allows (effective s.1.1.flat (a e) l) .observe)
    (hquiet : ∀ e s, A e s → s.1.2.1 = []) (hsh : ∀ e, ∀ l ∈ ls e, ks.SharedMutable l)
    (hdis : ∀ e, WriteDisciplineOK ks (ls e) (ord e) .store)
    (hdom : ∀ e s, A e s → ∃ o, dom (.store (a e) (ls e) (ord e) (w e)) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c A (storeReq ks L K T D a ls ord w) :=
```

Sortie de `#check @Ern.ControlFlow.ready_store` :

```text
@ready_store : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {A : Env → EState → Prop} {a : Env → Nat}
  {ls : Env → List Nat} {ord : Env → Option MemOrder} {w : Env → Nat → Nat},
  (∀ (e : Env) (s : EState), A e s → KInvCA s.fst.fst) →
    (∀ (e : Env) (s : EState), A e s → Held s.fst.fst (a e) c) →
      (∀ (e : Env) (s : EState),
          A e s → ∀ (l : Nat), l ∈ ls e → Allows (effective s.fst.fst.flat (a e) l) Mode.observe) →
        (∀ (e : Env) (s : EState), A e s → s.fst.snd.fst = []) →
          (∀ (e : Env) (l : Nat), l ∈ ls e → ks.SharedMutable l) →
            (∀ (e : Env), WriteDisciplineOK ks (ls e) (ord e) WriteKind.store) →
              (∀ (e : Env) (s : EState), A e s → ∃ o, dom (EReq.store (a e) (ls e) (ord e) (w e)) o s) →
                Ready (safeJudg pm ks L K T D Φ rely guar dom) c A (storeReq ks L K T D a ls ord w)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ready_read_facts`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 188 à 199. Texte source, preuve exclue :

```lean
/-- **The facts that make an ordinary read `Ready`** (B1.7, P31): `held a c`, `quiet`, and for
each leaf of the region `exer a Observe l` and `init l`. -/
theorem ready_read_facts {fs : SState K'} {a : Nat} {ls : List Nat}
    (hh : SFact.ref (.held a c) ∈ fs) (hq : SFact.ref .quiet ∈ fs)
    (hl : ∀ l ∈ ls, SFact.ref (.exer a .observe l) ∈ fs ∧ SFact.ref (.init l) ∈ fs)
    (hna : ∀ l ∈ ls, ¬ AtomicLeaf ks l)
    (hT : ∀ e s, fs.inv e s → T.readOK s.1 s.2 c a ls)
    (hdom : ∀ e s, fs.inv e s → ∃ o, dom (.kernel (.read a ls) ()) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c fs.inv
      (readReq ks L K T D (fun _ => a) (fun _ => ls)) :=
```

Sortie de `#check @Ern.ControlFlow.ready_read_facts` :

```text
@ready_read_facts : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {K' : TyContract} {fs : SState K'} {a : Nat}
  {ls : List Nat},
  SFact.ref (RFact.held a c) ∈ fs →
    SFact.ref RFact.quiet ∈ fs →
      (∀ (l : Nat), l ∈ ls → SFact.ref (RFact.exer a Mode.observe l) ∈ fs ∧ SFact.ref (RFact.init l) ∈ fs) →
        (∀ (l : Nat), l ∈ ls → ¬AtomicLeaf ks l) →
          (∀ (e : Env) (s : EState), fs.inv e s → T.readOK s.fst s.snd c a ls) →
            (∀ (e : Env) (s : EState), fs.inv e s → ∃ o, dom (EReq.kernel (KernelOp.read a ls) ()) o s) →
              Ready (safeJudg pm ks L K T D Φ rely guar dom) c fs.inv (readReq ks L K T D (fun x => a) fun x => ls)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ready_readShared_facts`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 201 à 213. Texte source, preuve exclue :

```lean
/-- **The facts that make a `readShared` `Ready`** (B1.7, P31): `held a c`, `quiet`,
`exer a Observe l` and `init l`. -/
theorem ready_readShared_facts {fs : SState K'} {a l : Nat} {ord : MemOrder}
    (hh : SFact.ref (.held a c) ∈ fs) (hq : SFact.ref .quiet ∈ fs)
    (he : SFact.ref (.exer a .observe l) ∈ fs) (hi : SFact.ref (.init l) ∈ fs)
    (hsh : ks.SharedMutable l) (hat : ∃ sz al, ks.SharedDiscipline l = some (.atomic sz al))
    (hnz : ¬ ZeroAtomic ks l) (hord : LoadOrderOK ord)
    (hdom : ∀ e s, fs.inv e s → ∃ o, dom (.readShared a l ord) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c fs.inv
      (sharedReq ks L K T D (fun _ => a) (fun _ => l) (fun _ => ord)) :=
```

Sortie de `#check @Ern.ControlFlow.ready_readShared_facts` :

```text
@ready_readShared_facts : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {K' : TyContract} {fs : SState K'} {a l : Nat}
  {ord : MemOrder},
  SFact.ref (RFact.held a c) ∈ fs →
    SFact.ref RFact.quiet ∈ fs →
      SFact.ref (RFact.exer a Mode.observe l) ∈ fs →
        SFact.ref (RFact.init l) ∈ fs →
          ks.SharedMutable l →
            (∃ sz al, ks.SharedDiscipline l = some (Discipline.atomic sz al)) →
              ¬ZeroAtomic ks l →
                LoadOrderOK ord →
                  (∀ (e : Env) (s : EState), fs.inv e s → ∃ o, dom (EReq.readShared a l ord) o s) →
                    Ready (safeJudg pm ks L K T D Φ rely guar dom) c fs.inv
                      (sharedReq ks L K T D (fun x => a) (fun x => l) fun x => ord)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ready_store_facts`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 215 à 226. Texte source, preuve exclue :

```lean
/-- **The facts that make a `store` `Ready`** (B1.7, P31): `held a c`, `quiet`, and for each
leaf of the region `exer a Observe l`. No fact on initialization: a `store` reads no content. -/
theorem ready_store_facts {fs : SState K'} {a : Nat} {ls : List Nat} {ord : Option MemOrder}
    {w : Env → Nat → Nat}
    (hh : SFact.ref (.held a c) ∈ fs) (hq : SFact.ref .quiet ∈ fs)
    (hl : ∀ l ∈ ls, SFact.ref (.exer a .observe l) ∈ fs)
    (hsh : ∀ l ∈ ls, ks.SharedMutable l) (hdis : WriteDisciplineOK ks ls ord .store)
    (hdom : ∀ e s, fs.inv e s → ∃ o, dom (.store a ls ord (w e)) o s) :
    Ready (safeJudg pm ks L K T D Φ rely guar dom) c fs.inv
      (storeReq ks L K T D (fun _ => a) (fun _ => ls) (fun _ => ord) w) :=
```

Sortie de `#check @Ern.ControlFlow.ready_store_facts` :

```text
@ready_store_facts : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {K' : TyContract} {fs : SState K'} {a : Nat}
  {ls : List Nat} {ord : Option MemOrder} {w : Env → Nat → Nat},
  SFact.ref (RFact.held a c) ∈ fs →
    SFact.ref RFact.quiet ∈ fs →
      (∀ (l : Nat), l ∈ ls → SFact.ref (RFact.exer a Mode.observe l) ∈ fs) →
        (∀ (l : Nat), l ∈ ls → ks.SharedMutable l) →
          WriteDisciplineOK ks ls ord WriteKind.store →
            (∀ (e : Env) (s : EState), fs.inv e s → ∃ o, dom (EReq.store a ls ord (w e)) o s) →
              Ready (safeJudg pm ks L K T D Φ rely guar dom) c fs.inv
                (storeReq ks L K T D (fun x => a) (fun x => ls) (fun x => ord) w)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A141 — `Accepted` tel que livré

Source : B1.7, P33. Attendu : à éprouver. **Obtenu : `compat` tient ; `ends`, demandée de tout
état, est réfutée ; depuis les états de l'invariant du noyau elle tient.**

- `compat` tient en tout état, par définition du rely (`relyOf_compat`). Preuve générique.
- `ends` : **contre-exemple, sur un état que nulle exécution n'atteint.** Dans l'état `ACS.sD`,
  une autorité active est tenue par un cadre d'aucun contexte ; la fin du contexte 2 y est un pas
  réussi de l'instance sûre et termine cette autorité ; la transition n'est dans la garantie
  d'aucun contexte. L'état viole l'invariant du noyau (S1 §49.8) : il n'est atteint par aucune
  exécution depuis l'amorçage (`orun_kInvCA`).
- Seconde forme du même obstacle, autre état non atteint : dans `ACS.sS` les contextes 1 et 2
  ont le même cadre (contre C3) ; la fin du contexte 2 rompt un fait du contexte 1. Tout rely
  qui contient cette transition rend instables les faits lus sans l'invariant, et rien n'est
  dérivé d'eux.
- Depuis les états de l'invariant du noyau, `ends` tient (`relyOf_ends`). Preuve générique.

Distinction demandée : ce sont deux contre-exemples, non des obstacles de preuve, et tous deux
sur des états non atteints. `Accepted` tel que livré échoue pour les jugements à rely lu des
droits ; il tient pour les mêmes jugements relativisés à l'invariant
(`ACS.witness_central_accepted_under`).

**`relyOf_compat`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 249 à 253. Texte source, preuve exclue :

```lean
/-- **`compat` holds for the guarantee and the rely read from the rights** (B1.7, P33): the
guarantee of a context is within the rely of every other context, in every state. -/
theorem relyOf_compat (c d : Nat) (hdc : d ≠ c) (s s' : EState) (h : GuarOf d s s') :
    RelyOf c s s' :=
```

Sortie de `#check @Ern.ControlFlow.relyOf_compat` :

```text
relyOf_compat : ∀ (c d : Nat), d ≠ c → ∀ (s s' : EState), GuarOf d s s' → RelyOf c s s'
```

Axiomes : aucun.

**`relyOf_ends`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 255 à 262. Texte source, preuve exclue :

```lean
/-- **`ends` holds from the states of the kernel invariant** (B1.7, P33; C7, C20): the context
end of a context is within the rely of every other context. Under `DDSound` (Spec 1 §80). -/
theorem relyOf_ends (hdd : DDSound ks.toK) (c d : Nat) (hdc : d ≠ c)
    (o : (safeInterface pm ks L K T D).Obs (safeInterface pm ks L K T D).finishReq)
    (s s' : EState) (hk : KInvCA s.1.1)
    (h : (safeInterface pm ks L K T D).step (safeInterface pm ks L K T D).finishReq d o s s') :
    RelyOf c s s' :=
```

Sortie de `#check @Ern.ControlFlow.relyOf_ends` :

```text
@relyOf_ends : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV},
  DDSound ks.toK →
    ∀ (c d : Nat),
      d ≠ c →
        ∀ (o : (safeInterface pm ks L K T D).Obs (safeInterface pm ks L K T D).finishReq) (s s' : EState),
          KInvCA s.fst.fst →
            (safeInterface pm ks L K T D).step (safeInterface pm ks L K T D).finishReq d o s s' → RelyOf c s s'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`kInvCA_pres`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 264 à 268. Texte source, preuve exclue :

```lean
/-- **Every step of the safe instance keeps the kernel invariant** (C20; Spec 1 §80). -/
theorem kInvCA_pres (hdd : DDSound ks.toK) (c : Nat) (r : EReq) (o : OObs ks K r)
    (s s' : EState) (hk : KInvCA s.1.1)
    (h : (safeInterface pm ks L K T D).step r c o s s') : KInvCA s'.1.1 :=
```

Sortie de `#check @Ern.ControlFlow.kInvCA_pres` :

```text
@kInvCA_pres : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV},
  DDSound ks.toK →
    ∀ (c : Nat) (r : EReq) (o : OObs ks K r) (s s' : EState),
      KInvCA s.fst.fst → (safeInterface pm ks L K T D).step r c o s s' → KInvCA s'.fst.fst
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`ACS.witness_ends_all_states`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 212 à 231 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.witness_ends_all_states` :

```text
ACS.witness_ends_all_states : ∀ (pm : ProviderMeta),
  (ACS.I pm).step EReq.terminate 2 ((), ()) ACS.sD ACS.sD' ∧
    (∀ (c : Nat), ¬RelyOf c ACS.sD ACS.sD') ∧
      ¬KInvCA ACS.sD.fst.fst ∧
        ¬∀ (c d : Nat),
            c = 0 ∨ c = 1 ∨ c = 2 →
              d = 0 ∨ d = 1 ∨ d = 2 →
                d ≠ c →
                  ∀ (o : (ACS.I pm).Obs (ACS.I pm).finishReq) (s s' : EState),
                    (ACS.I pm).step (ACS.I pm).finishReq d o s s' → (ACS.J pm c).rely s s'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.witness_end_breaks_fact`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 255 à 278 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.witness_end_breaks_fact` :

```text
ACS.witness_end_breaks_fact : ∀ (pm : ProviderMeta),
  (∀ (e : Env), ACS.A₁.den e ACS.sS) ∧
    (ACS.I pm).step EReq.terminate 2 ((), ()) ACS.sS ACS.sS' ∧
      ¬(RFact.held 1 1).den ACS.sS'.fst ∧
        ¬KInvCA ACS.sS.fst.fst ∧
          ∀ (Jd : Judgment (ACS.I pm) Nat),
            Jd.rely ACS.sS ACS.sS' →
              ¬Stable Jd ACS.A₁.den ∧
                ∀ (rdy : Prop) (p : Prog (ACS.I pm)) (Post : APred (ACS.I pm)) (O : List Nat),
                  ¬Derives Jd (ACS.R pm) 1 rdy ACS.A₁.den p Post O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A142 — la variante à invariant et ses quatre analogues

Source : B1.7, P33 ; B1.8, P36. Attendu : prouvé si la variante est posée. **Obtenu : prouvé tel
qu'écrit.** Preuves génériques. Les anciens énoncés ne changent pas : chaque analogue est obtenu
par la réduction `AcceptedInv.accepted` puis l'ancien théorème. La variante reste une hypothèse
éprouvée ; sa limite est dite en section 4, E36.

**`acceptedInv_true`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 122 à 129. Texte source, preuve exclue :

```lean
/-- **With the invariant `True`, the acceptance from the states of an invariant is `Accepted`**
(B1.7, P31, P33). -/
theorem acceptedInv_true {cfg : Config I} :
    AcceptedInv Js R rdy S PC ks Posts (fun _ => True) cfg ↔ Accepted Js R rdy S PC ks Posts cfg :=
```

Sortie de `#check @Ern.ControlFlow.acceptedInv_true` :

```text
@acceptedInv_true : ∀ {I : OpInterface} {Ob : Type} {R : ResultFn I} {rdy : Prop} {Js : Nat → Judgment I Ob}
  {S : Nat → Prop} {PC : Nat → Ob → Prop} {ks : Nat → List (Kont I)} {Posts : Nat → APred I} {cfg : Config I},
  AcceptedInv Js R rdy S PC ks Posts (fun x => True) cfg ↔ Accepted Js R rdy S PC ks Posts cfg
```

Axiomes : aucun.

**`AcceptedInv.accepted`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 131 à 145. Texte source, preuve exclue :

```lean
/-- **An acceptance from the states of an invariant is an acceptance** (B1.7, P31, P33): of the
same configuration, for the judgments read from the states of the invariant, the invariant being
added to the exit states. -/
theorem AcceptedInv.accepted {cfg : Config I}
    (h : AcceptedInv Js R rdy S PC ks Posts Inv cfg) :
    Accepted (fun c => (Js c).under Inv) R rdy S PC ks (fun c e s => Posts c e s ∧ Inv s) cfg where
```

Sortie de `#check @Ern.ControlFlow.AcceptedInv.accepted` :

```text
@AcceptedInv.accepted : ∀ {I : OpInterface} {Ob : Type} {R : ResultFn I} {rdy : Prop} {Inv : I.State → Prop}
  {Js : Nat → Judgment I Ob} {S : Nat → Prop} {PC : Nat → Ob → Prop} {ks : Nat → List (Kont I)} {Posts : Nat → APred I}
  {cfg : Config I},
  AcceptedInv Js R rdy S PC ks Posts Inv cfg →
    Accepted (fun c => (Js c).under Inv) R rdy S PC ks (fun c e s => Posts c e s ∧ Inv s) cfg
```

Axiomes : aucun.

**`acceptedInv_sound`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 147 à 156. Texte source, preuve exclue :

```lean
/-- **Correction of the acceptance from the states of an invariant** (B1.7, P31, P33): the
statement of `accepted_sound`. From an accepted configuration, at the end of every run whose
observations are admissible, no context is in front of a request of class `reject` for every
observation, except possibly a context that has completed its body and is in front of its
context end. -/
theorem acceptedInv_sound {P : RealParams I} (hr : rdy) {pol : TrapPolicy} {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} (hacc : AcceptedInv Js R rdy S PC ks Posts Inv cfg)
    (hrun : ERun P R pol cfg tr cfg') (hdom : DomHyp Js cfg.st tr) (c : Nat)
    (hrej : cfg'.PendingReject c) : ∃ th, cfg'.thr c = some th ∧ Ended th :=
```

Sortie de `#check @Ern.ControlFlow.acceptedInv_sound` :

```text
@acceptedInv_sound : ∀ {I : OpInterface} {Ob : Type} {R : ResultFn I} {rdy : Prop} {Inv : I.State → Prop}
  {Js : Nat → Judgment I Ob} {S : Nat → Prop} {PC : Nat → Ob → Prop} {ks : Nat → List (Kont I)} {Posts : Nat → APred I}
  {P : RealParams I},
  rdy →
    ∀ {pol : TrapPolicy} {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)},
      AcceptedInv Js R rdy S PC ks Posts Inv cfg →
        ERun P R pol cfg tr cfg' →
          DomHyp Js cfg.st tr → ∀ (c : Nat), cfg'.PendingReject c → ∃ th, cfg'.thr c = some th ∧ Ended th
```

Axiomes : `propext`.

**`acceptedInv_transport`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 170 à 186. Texte source, preuve exclue :

```lean
/-- **From a configuration accepted from the states of an invariant, a run of the instance is a
run of the safe instance** (B1.8, P36; B1.7, P31, P33): the statement of `accepted_transport`. -/
theorem acceptedInv_transport {PC : Nat → Ob → Prop} (hr : rdy)
    {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hacc : AcceptedInv Js (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv
      (cfg.image (safeMap pm ks L K T D)))
    (hrun : ERun P (obsResult ks L K T D) pol cfg tr cfg')
    (hdom : DomHyp Js cfg.st (safeTrace pm tr)) (hend : EndsSafe pm ks L (obsRecs cfg.st tr)) :
    ERun (RealParams.safe pm P) (safeResult pm ks L K T D) pol
        (cfg.image (safeMap pm ks L K T D)) (safeTrace pm tr)
        (cfg'.image (safeMap pm ks L K T D)) ∧
      SafeSteps pm ks L (obsRecs cfg.st tr) ∧
      ∀ c, (cfg'.image (safeMap pm ks L K T D)).PendingReject c →
        ∃ th, (cfg'.image (safeMap pm ks L K T D)).thr c = some th ∧ Ended th :=
```

Sortie de `#check @Ern.ControlFlow.acceptedInv_transport` :

```text
@acceptedInv_transport : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {Inv : EState → Prop} {PC : Nat → Ob → Prop},
  rdy →
    ∀ {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {cfg cfg' : Config (obsInterface ks L K T D)}
      {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))},
      AcceptedInv Js (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv (Config.image (safeMap pm ks L K T D) cfg) →
        ERun P (obsResult ks L K T D) pol cfg tr cfg' →
          DomHyp Js cfg.st (safeTrace pm tr) →
            EndsSafe pm ks L (obsRecs cfg.st tr) →
              ERun (RealParams.safe pm P) (safeResult pm ks L K T D) pol (Config.image (safeMap pm ks L K T D) cfg)
                  (safeTrace pm tr) (Config.image (safeMap pm ks L K T D) cfg') ∧
                SafeSteps pm ks L (obsRecs cfg.st tr) ∧
                  ∀ (c : Nat),
                    (Config.image (safeMap pm ks L K T D) cfg').PendingReject c →
                      ∃ th, (Config.image (safeMap pm ks L K T D) cfg').thr c = some th ∧ Ended th
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`acceptedInv_safeSteps`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 188 à 202. Texte source, preuve exclue :

```lean
/-- **The hypothesis of composition from a configuration accepted from the states of an
invariant** (B1.8, P36, P37): the statement of `accepted_safeSteps`. -/
theorem acceptedInv_safeSteps {PC : Nat → Ob → Prop} (hr : rdy)
    {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hrun : ERun P (obsResult ks L K T D) pol cfg (tr₁ ++ tr₂) cfg')
    (hpre : SafeSteps pm ks L (obsRecs cfg.st tr₁))
    (hmid : ∀ m, ERun P (obsResult ks L K T D) pol cfg tr₁ m →
      AcceptedInv Js (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv
        (m.image (safeMap pm ks L K T D)) ∧
      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂)) :
    SafeSteps pm ks L (obsRecs cfg.st (tr₁ ++ tr₂)) :=
```

Sortie de `#check @Ern.ControlFlow.acceptedInv_safeSteps` :

```text
@acceptedInv_safeSteps : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {Inv : EState → Prop} {PC : Nat → Ob → Prop},
  rdy →
    ∀ {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {cfg cfg' : Config (obsInterface ks L K T D)}
      {tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))},
      ERun P (obsResult ks L K T D) pol cfg (tr₁ ++ tr₂) cfg' →
        SafeSteps pm ks L (obsRecs cfg.st tr₁) →
          (∀ (m : Config (obsInterface ks L K T D)),
              ERun P (obsResult ks L K T D) pol cfg tr₁ m →
                AcceptedInv Js (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv
                    (Config.image (safeMap pm ks L K T D) m) ∧
                  DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂)) →
            SafeSteps pm ks L (obsRecs cfg.st (tr₁ ++ tr₂))
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`acceptedInv_safeConcurrentTrace`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 204 à 245. Texte source, preuve exclue :

```lean
/-- **Composition from a configuration accepted from the states of an invariant** (B1.8, P36,
P37; C51): the statement of `accepted_safeConcurrentTrace`, with its nine named premises on the
execution and its event graph. -/
theorem acceptedInv_safeConcurrentTrace {E U W : Type} {Rc : CtlOrders} {PC : Nat → Ob → Prop}
    (hr : rdy) {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics}
    {V₀ : VStore} {p : Prog (obsInterface ks L K T D)}
    {tr tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    {cfg : Config (obsInterface ks L K T D)} {G : Events.Graph E Nat U Nat W} {ρ : StepEvents E}
    (hx : OExecution P (obsResult ks L K T D) pol statics V₀ p tr cfg G ρ)
    (htr : tr = tr₁ ++ tr₂)
    (hpre : SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr₁))
    (hmid : ∀ m, ERun P (obsResult ks L K T D) pol (obsInit ks L K T D statics V₀ p) tr₁ m →
      AcceptedInv Js (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv
        (m.image (safeMap pm ks L K T D)) ∧
      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂))
    {A : AccessData G (oprojLabels tr) ρ} (hOrderLegal : G.OrderLegal)
    (hStepOrders : StepOrders ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hUnitLeaf : UnitLeaf ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hConfinedExcl : ConfinedExcl ks
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr))
    (hConfinedHandoff : ConfinedHandoff ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hSynchronized : SyncOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hHandoff : HandoffOrdered ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ)
    (hLifetime : LifetimeOrdered G A) (hLockOrder : LockEdge G (oprojLabels tr) ρ) :
    SafeConcurrentTrace pm ks L Rc
      (oNamed (obsInit ks L K T D statics V₀ p).st
        (obsRecs (obsInit ks L K T D statics V₀ p).st tr)) (oprojLabels tr) G ρ A :=
```

Sortie de `#check @Ern.ControlFlow.acceptedInv_safeConcurrentTrace` :

```text
@acceptedInv_safeConcurrentTrace : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {Inv : EState → Prop} {E U W : Type} {Rc : CtlOrders} {PC : Nat → Ob → Prop},
  rdy →
    ∀ {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics} {V₀ : VStore}
      {p : Prog (obsInterface ks L K T D)}
      {tr tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
      {cfg : Config (obsInterface ks L K T D)} {G : Graph E Nat U Nat W} {ρ : StepEvents E},
      OExecution P (obsResult ks L K T D) pol statics V₀ p tr cfg G ρ →
        tr = tr₁ ++ tr₂ →
          SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr₁) →
            (∀ (m : Config (obsInterface ks L K T D)),
                ERun P (obsResult ks L K T D) pol (obsInit ks L K T D statics V₀ p) tr₁ m →
                  AcceptedInv Js (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv
                      (Config.image (safeMap pm ks L K T D) m) ∧
                    DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂)) →
              ∀ {A : AccessData G (oprojLabels tr) ρ},
                G.OrderLegal →
                  StepOrders ks L Rc
                      (oNamed (obsInit ks L K T D statics V₀ p).st (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                      (oprojLabels tr) G ρ →
                    UnitLeaf ks L Rc
                        (oNamed (obsInit ks L K T D statics V₀ p).st (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                        (oprojLabels tr) G ρ →
                      ConfinedExcl ks
                          (oNamed (obsInit ks L K T D statics V₀ p).st
                            (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                          (oprojLabels tr) →
                        ConfinedHandoff ks L Rc
                            (oNamed (obsInit ks L K T D statics V₀ p).st
                              (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                            (oprojLabels tr) G ρ →
                          SyncOrdered ks L Rc
                              (oNamed (obsInit ks L K T D statics V₀ p).st
                                (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                              (oprojLabels tr) G ρ →
                            HandoffOrdered ks L Rc
                                (oNamed (obsInit ks L K T D statics V₀ p).st
                                  (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                                (oprojLabels tr) G ρ →
                              LifetimeOrdered G A →
                                LockEdge G (oprojLabels tr) ρ →
                                  SafeConcurrentTrace pm ks L Rc
                                    (oNamed (obsInit ks L K T D statics V₀ p).st
                                      (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                                    (oprojLabels tr) G ρ A
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A143 — témoin central accepté

Source : B1.7, P31–P33 ; annexe B de B1.4, cas 42. Attendu : construit. **Obtenu : construit,
par la variante.** Exécution concrète pour l'entrée ; les dérivations sont des preuves sur tout
état des états d'analyse.

La configuration qui suit les créations du témoin central, reposée sur l'instance sûre, est
acceptée avec `rdy := True` depuis les états de l'invariant du noyau :

- les jugements `ACS.J` ont la garantie `GuarOf c`, le rely `RelyOf c`, le domaine typé ;
- les états d'analyse `ACS.A₁`, `ACS.B₁`, `ACS.A₂`, `ACS.B₂` sont faits de faits de E34, plus la
  validité de la valeur lue ; aucun n'est une égalité à un état global ni une énumération de
  l'ordonnancement ;
- `Ready` est établi, non supposé, par `ready_readShared_facts`, `ready_store_facts` et
  `ready_read_facts` (`ACS.body₁_derives`, `ACS.body₂_derives`) ;
- le rely n'est pas total (`ACS.rely_not_total`) ;
- l'acceptation ne dépend pas de la valeur observée : les exécutions des deux corps avec la
  valeur 0 et avec la valeur 1 sont toutes deux des exécutions de l'instance sûre
  (`ACS.witness_central_runs`).

Ce que l'énoncé ne dit pas : la prémisse de protocole de la feuille 3 est fournie en hypothèse
pour les contextes 1 et 2 (`PC 1 3`, `PC 2 3`) ; le jugement ne dérive ni les créations ni les
fins de contexte. La lecture ordinaire du contexte 2 porte sur la feuille 3, `Synchronized`,
donc observée : son contrat de lecture ne demande rien.

**`ACS.witness_central_acceptedInv`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 383 à 428 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.witness_central_acceptedInv` :

```text
ACS.witness_central_acceptedInv : ∀ (pm : ProviderMeta) (PC : Nat → Nat → Prop),
  PC 1 3 →
    PC 2 3 →
      AcceptedInv (ACS.J pm) (ACS.R pm) True (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC (fun x => [Kont.finish])
        (fun x x_1 x_2 => True) (fun s => KInvCA s.fst.fst) (Config.image (ACS.sm pm) AWC.cfgA)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.witness_central_accepted_under`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 430 à 437 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.witness_central_accepted_under` :

```text
ACS.witness_central_accepted_under : ∀ (pm : ProviderMeta) (PC : Nat → Nat → Prop),
  PC 1 3 →
    PC 2 3 →
      Accepted (fun c => (ACS.J pm c).under fun s => KInvCA s.fst.fst) (ACS.R pm) True (fun c => c = 0 ∨ c = 1 ∨ c = 2)
        PC (fun x => [Kont.finish]) (fun x x_1 s => True ∧ KInvCA s.fst.fst) (Config.image (ACS.sm pm) AWC.cfgA)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.rely_not_total`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 439 à 447 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.rely_not_total` :

```text
ACS.rely_not_total : ¬RelyOf 1 AWC.cfgA.st OW42.st₀ ∧ ¬RelyOf 2 AWC.cfgA.st OW42.st₀
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.witness_central_runs`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 129 à 151 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.witness_central_runs` :

```text
ACS.witness_central_runs : ∀ (pm : ProviderMeta) (PC : Nat → Nat → Prop),
  PC 1 3 →
    PC 2 3 →
      ∀ {v : Nat},
        v = 0 ∨ v = 1 →
          AWC.restOk v = true ∧
            EndsSafe pm kAtomic mutexLayout (obsRecs AWC.cfgA.st (AWC.restTr v)) ∧
              DomHyp (ACS.J pm) AWC.cfgA.st (safeTrace pm (AWC.restTr v)) ∧
                ERun (RealParams.safe pm (noRealFail AWC.I)) (ACS.R pm) TrapPolicy.localStop
                    (Config.image (ACS.sm pm) AWC.cfgA) (safeTrace pm (AWC.restTr v))
                    (Config.image (ACS.sm pm) (ACS.fin v)) ∧
                  SafeSteps pm kAtomic mutexLayout (obsRecs AWC.cfgA.st (AWC.restTr v)) ∧
                    ∀ (c : Nat),
                      (Config.image (ACS.sm pm) (ACS.fin v)).PendingReject c →
                        ∃ th, (Config.image (ACS.sm pm) (ACS.fin v)).thr c = some th ∧ Ended th
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.body₁_derives`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 257 à 300 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.body₁_derives` :

```text
ACS.body₁_derives : ∀ (pm : ProviderMeta),
  Derives (ACS.J pm 1) (ACS.R pm) 1 True ACS.A₁.inv (Prog.image (ACS.sm pm) AWC.body₁) (fun x x_1 => True) [3]
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.body₂_derives`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 302 à 351 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.body₂_derives` :

```text
ACS.body₂_derives : ∀ (pm : ProviderMeta),
  Derives (ACS.J pm 2) (ACS.R pm) 2 True ACS.A₂.inv (Prog.image (ACS.sm pm) AWC.body₂) (fun x x_1 => True) [3]
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A144 — jumeau rejeté

Source : B1.7, P31 ; S1 §66. Attendu : construit. **Obtenu : construit.** Exécution concrète.

Le corps du contexte 2 lit la feuille 3 par l'autorité 1, que tient le contexte 1. Après les
créations et un pas de contrôle, le contexte 2 est devant cette lecture ; l'autorité 1 n'est pas
exerçable dans sa vue (S1 §43), la lecture est `reject` pour toute observation (S1 §66.2), dans
l'instance et dans l'instance sûre : un rejet est pendant. La configuration qui suit les
créations n'est acceptée avec `Ready` depuis les états d'aucun invariant, pour les jugements du
témoin central. Verdict tiré de la clause source ; jumeau accepté :
`ACS.witness_central_acceptedInv`.

**`ACS.witness_twin_rejected`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 309 à 353 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.witness_twin_rejected` :

```text
ACS.witness_twin_rejected : ∀ (pm : ProviderMeta),
  owOk tyB OW42.T OW42.D OW42.V0 ACS.progT AWC.creations TrapPolicy.localStop = true ∧
    AWC.X.eok (noRealFail AWC.I) AWC.R TrapPolicy.localStop ACS.cfgT₀ ACS.mvT = true ∧
      ACS.cfgT.Fronts 2 (EReq.kernel (KernelOp.read 1 [3]) ()) ∧
        ¬(ACS.cfgT.st.fst.fst.view 2).ExercisableAt 1 Mode.observe ∧
          ACS.cfgT.PendingReject 2 ∧
            (Config.image (ACS.sm pm) ACS.cfgT).PendingReject 2 ∧
              ∀ (PC : Nat → Nat → Prop) (Posts : Nat → APred (ACS.I pm)) (Inv : EState → Prop),
                ¬AcceptedInv (ACS.J pm) (ACS.R pm) True (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC (fun x => [Kont.finish])
                    Posts Inv (Config.image (ACS.sm pm) ACS.cfgT₀)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A145 — composition réelle

Source : B1.8, P36, P37. Attendu : construit. **Obtenu : construit.** Exécution concrète :
l'exécution du témoin central qui observe 0, et son graphe.

`SafeSteps` puis `SafeConcurrentTrace` sont obtenus par `acceptedInv_safeSteps` et
`acceptedInv_safeConcurrentTrace`, depuis l'acceptation de A143, et l'absence de course par
`no_race` (C52). `witness_central_zero` n'est pas cité. Chaque prémisse restante est déchargée
sur ce graphe ; la liste, avec ce qui décharge chacune, est en section 7.

Où sont consommées les deux obligations de protocole :

- **`SyncOrdered`** (C51 item 2(d)) est l'une des neuf prémisses de
  `acceptedInv_safeConcurrentTrace` ; elle devient le champ correspondant de
  `SafeConcurrentTrace`. Elle est **vérifiée sur le graphe, non déduite** de l'acceptation :
  l'échange `release`/`acquire` sur l'unité de la feuille 1 ordonne l'écriture et la lecture de
  la feuille 3.
- **`PC`** est consommée par le seul champ `body` de l'acceptation, qui demande `PC c ob` pour
  chaque obligation enregistrée par la dérivation. **Aucune conclusion de la composition ne
  l'emploie** : elle est enregistrée, non exploitée. La composition est conditionnelle à
  `SyncOrdered`, et rien ne relie `PC` à `SyncOrdered`.

**`ow_acceptedInv_compose`** — `formal/Ern/ControlFlow/AcceptCentralCompose.lean`, lignes 34 à 102. Texte source, preuve exclue :

```lean
/-- **Composition from an accepted configuration, on a run of the witness base** (B1.8, P36,
P37; C51). The run is a creation prefix, which satisfies the hypothesis of composition, followed
by a run from the configuration `m₀`, accepted from the states of an invariant, whose recorded
steps observe valid values and whose context ends satisfy the restrictions. Then the steps of
the whole run satisfy the hypothesis of composition (`acceptedInv_safeSteps`) and, under the
nine named premises on the graph, the execution is a `SafeConcurrentTrace`
(`acceptedInv_safeConcurrentTrace`). -/
theorem ow_acceptedInv_compose {E U S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
    {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E} {Φ Ψ : Nat → Nat → Prop}
    {rely guar : Nat → EState → EState → Prop} {rdy : Prop} {Sc : Nat → Prop}
    {PC : Nat → Nat → Prop}
    {k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D))}
    {Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D)}
    {Inv : EState → Prop} {ms₁ : List (Move (owI ty T D))}
    {tr₂ : List (StepLabel (owI ty T D) × Config (owI ty T D))} {m₀ : Config (owI ty T D)}
    (hr : rdy)
    (hx : OExecution (noRealFail (owI ty T D))
      (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol atomicStatics V₀ p
      (owTrace ty T D V₀ p ms pol) cfg G ρ)
    (htr : owTrace ty T D V₀ p ms pol = owTrace ty T D V₀ p ms₁ pol ++ tr₂)
    (hm₀ : ERun (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      (owInit ty T D V₀ p) (owTrace ty T D V₀ p ms₁ pol) m₀)
    (hpre : SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms₁ pol))
    (hacc : AcceptedInv
      (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
        (resDom kAtomic Φ))
      (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀ Posts Inv
      (m₀.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D)))
    (hrecs : ∀ x ∈ obsRecs m₀.st tr₂, x.ObsOK Φ ∧ x.ReadOKO kAtomic Φ)
    (hend : EndsSafe pm kAtomic mutexLayout (obsRecs m₀.st tr₂))
    {A : AccessData G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ} (h₁ : G.OrderLegal)
    (h₂ : StepOrders kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₃ : UnitLeaf kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₄ : ConfinedExcl kAtomic (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)))
    (h₅ : ConfinedHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₆ : SyncOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₇ : HandoffOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₈ : LifetimeOrdered G A) (h₉ : LockEdge G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ) :
    SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms pol) ∧
    SafeConcurrentTrace pm kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ A :=
```

Sortie de `#check @Ern.ControlFlow.ow_acceptedInv_compose` :

```text
@ow_acceptedInv_compose : ∀ {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore} {p : Prog (owI ty T D)}
  {ms : List (Move (owI ty T D))} {pol : TrapPolicy} {cfg : Config (owI ty T D)} {E U S : Type} {pm : ProviderMeta}
  {Rc : CtlOrders} {G : Graph E Nat U Nat S} {ρ : StepEvents E} {Φ Ψ : Nat → Nat → Prop}
  {rely guar : Nat → EState → EState → Prop} {rdy : Prop} {Sc : Nat → Prop} {PC : Nat → Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D))}
  {Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D)} {Inv : EState → Prop}
  {ms₁ : List (Move (owI ty T D))} {tr₂ : List (StepLabel (owI ty T D) × Config (owI ty T D))}
  {m₀ : Config (owI ty T D)},
  rdy →
    OExecution (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol atomicStatics V₀ p
        (owTrace ty T D V₀ p ms pol) cfg G ρ →
      owTrace ty T D V₀ p ms pol = owTrace ty T D V₀ p ms₁ pol ++ tr₂ →
        ERun (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol (owInit ty T D V₀ p)
            (owTrace ty T D V₀ p ms₁ pol) m₀ →
          SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms₁ pol) →
            AcceptedInv
                (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c) (resDom kAtomic Φ))
                (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀ Posts Inv
                (Config.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D) m₀) →
              (∀ (x : ObsRec kAtomic (rawK (gK ty))), x ∈ obsRecs m₀.st tr₂ → x.ObsOK Φ ∧ ObsRec.ReadOKO kAtomic Φ x) →
                EndsSafe pm kAtomic mutexLayout (obsRecs m₀.st tr₂) →
                  ∀ {A : AccessData G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ},
                    G.OrderLegal →
                      StepOrders kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                          (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ →
                        UnitLeaf kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                            (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ →
                          ConfinedExcl kAtomic (owNamed ty T D V₀ p ms pol) (oprojLabels (owTrace ty T D V₀ p ms pol)) →
                            ConfinedHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                                (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ →
                              SyncOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                                  (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ →
                                HandoffOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                                    (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ →
                                  LifetimeOrdered G A →
                                    LockEdge G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ →
                                      SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms pol) ∧
                                        SafeConcurrentTrace pm kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                                          (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ A
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`ACS.creations_safeSteps`** — `formal/Ern/ControlFlow/AcceptCentralCompose.lean`, lignes 119 à 145 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.creations_safeSteps` :

```text
@ACS.creations_safeSteps : ∀ {pm : ProviderMeta},
  SafeSteps pm kAtomic mutexLayout (owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations TrapPolicy.localStop)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.central_exec`** — `formal/Ern/ControlFlow/AcceptCentralCompose.lean`, lignes 160 à 169 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.central_exec` :

```text
ACS.central_exec : OExecution (noRealFail (owI tyB OW42.T OW42.D))
  (obsResult kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D) TrapPolicy.localStop atomicStatics OW42.V0 OW42.prog
  (OW42.tr 0) (OW42.fin 0) (GW42.G true 0).toGraph GW42.K
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.central_ctl`** — `formal/Ern/ControlFlow/AcceptCentralCompose.lean`, lignes 171 à 173 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.central_ctl` :

```text
ACS.central_ctl : CtlAtomic kAtomic mutexLayout (OW42.σ 0) (oprojLabels (OW42.tr 0))
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.witness_central_composed`** — `formal/Ern/ControlFlow/AcceptCentralCompose.lean`, lignes 175 à 221 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.witness_central_composed` :

```text
@ACS.witness_central_composed : ∀ {pm : ProviderMeta} (PC : Nat → Nat → Prop),
  PC 1 3 →
    PC 2 3 →
      SafeSteps pm kAtomic mutexLayout
          (owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations TrapPolicy.localStop) ∧
        SafeSteps pm kAtomic mutexLayout (OW42.steps 0) ∧
          SafeConcurrentTrace pm kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
              (GW42.G true 0).toGraph GW42.K OW42.dat0 ∧
            ∀ (a b : Fin 11), ¬(GW42.G true 0).toGraph.Race a b
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### A146 — `NoUncoveredAt`

Source : B1.4.1.4 ; B1.7, P34. Attendu : prouvé sur le témoin ; lemme général pour les six
formes. **Obtenu : prouvé.** Le lemme général couvre les sept formes de `EReq.ruleForm`.

- **Elle tient pour toute requête de ces formes, depuis tout état d'analyse**
  (`noUncoveredAt_of_ruleForm`) : aucune n'est un O8, un `transfert`, un `issue` ni une création
  par valeur. La prémisse ne contraint donc aucune des formes des règles ; pour ces formes elle
  cesse d'être une prémisse.
- Pour un O8, elle tient exactement quand la cible n'est pas observée, ou quand la requête ne
  réussit depuis aucun état de l'état d'analyse (`noUncoveredAt_store_iff`).
- **Ce qui la consomme** : `orun_observedFree`, énoncé de chaîne posé ici, dont chaque pas est
  `step_observedFree`. Il porte jusqu'au dernier état la propriété qu'aucune feuille observée ne
  détient d'autorité dérivée active.
- **Sur le témoin** (`ACS.witness_noUncovered`) : les quatre points de requête la satisfont ;
  chaque pas des deux corps, pour la valeur 0 comme pour la valeur 1, est d'une forme des règles
  et d'une famille que `domFam` traite ; `orun_observedFree` conclut sur le dernier état.
- **Préfixe de création** : hors du fragment de l'énoncé. Ses deux `derive` sont de la famille
  `keeps`, ses deux créations de contexte d'aucune famille traitée. La propriété est lue
  directement sur l'état qui suit les créations, où aucune place ne détient d'autorité.

Précision : sur le témoin, `NoUncoveredObservedEffect` de chaque pas vient de la forme de sa
requête (`noUncovered_of_ruleForm`). Aucun théorème général ne tire, d'une acceptation et de
`NoUncoveredAt` aux points de requête, la propriété de chaque pas d'une exécution : il faudrait
que l'état de chaque pas soit dans l'état d'analyse du point, ce que la correction livrée ne
dit pas sous cette forme.

**`noUncovered_of_ruleForm`** — `formal/Ern/ControlFlow/AcceptNoUncovered.lean`, lignes 58 à 71. Texte source, preuve exclue :

```lean
/-- A request of a form of the instance rules has no uncovered effect on an observed leaf
(B1.4.1.4): none is an O8 `store`, a transfer, an `issue` or a by-value context creation. -/
theorem noUncovered_of_ruleForm {ks : KShared} {r : EReq} (h : r.ruleForm = true)
    (s s' : RefState) : NoUncoveredObservedEffect ks r s s' :=
```

Sortie de `#check @Ern.ControlFlow.noUncovered_of_ruleForm` :

```text
@noUncovered_of_ruleForm : ∀ {ks : KShared} {r : EReq},
  r.ruleForm = true → ∀ (s s' : RefState), NoUncoveredObservedEffect ks r s s'
```

Axiomes : `propext`, `Quot.sound`.

**`noUncoveredAt_of_ruleForm`** — `formal/Ern/ControlFlow/AcceptNoUncovered.lean`, lignes 79 à 83. Texte source, preuve exclue :

```lean
/-- **`NoUncoveredAt` holds for the requests of the forms of the instance rules** (B1.4.1.4;
B1.7, P34), from every analysis state: the premise constrains none of them. -/
theorem noUncoveredAt_of_ruleForm {req : Env → ReqOf (safeInterface pm ks L K T D) .plain}
    (h : ∀ e, (req e).1.ruleForm = true) : NoUncoveredAt pm ks L K T D c A req :=
```

Sortie de `#check @Ern.ControlFlow.noUncoveredAt_of_ruleForm` :

```text
@noUncoveredAt_of_ruleForm : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {c : Nat}
  {A : APred (safeInterface pm ks L K T D)} {req : Env → ReqOf (safeInterface pm ks L K T D) ReqKind.plain},
  (∀ (e : Env), EReq.ruleForm (req e).val = true) → NoUncoveredAt pm ks L K T D c A req
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`noUncoveredAt_store_iff`** — `formal/Ern/ControlFlow/AcceptNoUncovered.lean`, lignes 85 à 95. Texte source, preuve exclue :

```lean
/-- **`NoUncoveredAt` for the O8 `store`** (B1.4.1.4; Spec 1 §65): it holds exactly when the
target is not an observed leaf, or no state of the analysis state has a successor by the
request. On an observed target it holds only where the request never succeeds. -/
theorem noUncoveredAt_store_iff {a p : Nat} :
    NoUncoveredAt pm ks L K T D c A (fun _ => ⟨.kernel (.store a p) (), rfl⟩) ↔
      (¬ Observed ks p ∨ ∀ e s, A e s →
        ∀ (o : OObs ks K (.kernel (.store a p) ())) (s' : EState),
          ¬ SafeObsStep pm ks L K T D (.kernel (.store a p) ()) c o s s') :=
```

Sortie de `#check @Ern.ControlFlow.noUncoveredAt_store_iff` :

```text
@noUncoveredAt_store_iff : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {c : Nat}
  {A : APred (safeInterface pm ks L K T D)} {a p : Nat},
  (NoUncoveredAt pm ks L K T D c A fun x => ⟨EReq.kernel (KernelOp.store a p) (), ⋯⟩) ↔
    ¬Observed ks p ∨
      ∀ (e : Env) (s : (safeInterface pm ks L K T D).State),
        A e s →
          ∀ (o : OObs ks K (EReq.kernel (KernelOp.store a p) ())) (s' : EState),
            ¬SafeObsStep pm ks L K T D (EReq.kernel (KernelOp.store a p) ()) c o s s'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`orun_observedFree`** — `formal/Ern/ControlFlow/AcceptNoUncovered.lean`, lignes 103 à 132. Texte source, preuve exclue :

```lean
/-- **The statement that consumes the premise along a run** (B1.4.1.4; C36; Spec 1 §65, §77):
when every operation step of a run of the instance is of a family that `domFam` treats and has no
uncovered effect on an observed leaf, the property that no observed leaf holds an active derived
authority is kept from the first state to the last. Each step is `step_observedFree`. Fragment:
no frame entry, allocation, context creation or transfer. -/
theorem orun_observedFree {P : RealParams (obsInterface ks L K T D)}
    {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg')
    (hs : ∀ x ∈ obsRecs cfg.st tr, domFam (eLabel x.req x.ctx x.obs.1) ≠ .other ∧
      NoUncoveredObservedEffect ks x.req x.pre.1 x.post.1)
    (hf : ∀ l, Observed ks l → ¬ StoredAccess cfg.st.1.1 l) :
    ∀ l, Observed ks l → ¬ StoredAccess cfg'.st.1.1 l :=
```

Sortie de `#check @Ern.ControlFlow.orun_observedFree` :

```text
@orun_observedFree : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (obsInterface ks L K T D)} {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (obsInterface ks L K T D)}
  {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))},
  ERun P R pol cfg tr cfg' →
    (∀ (x : ObsRec ks K),
        x ∈ obsRecs cfg.st tr →
          domFam (eLabel x.req x.ctx x.obs.fst) ≠ DomFam.other ∧
            NoUncoveredObservedEffect ks x.req x.pre.fst x.post.fst) →
      (∀ (l : Nat), Observed ks l → ¬StoredAccess cfg.st.fst.fst l) →
        ∀ (l : Nat), Observed ks l → ¬StoredAccess cfg'.st.fst.fst l
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**`ACS.witness_noUncovered`** — `formal/Ern/ControlFlow/AcceptNoUncovered.lean`, lignes 154 à 195 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.witness_noUncovered` :

```text
ACS.witness_noUncovered : ∀ (pm : ProviderMeta) {v : Nat},
  v = 0 ∨ v = 1 →
    (NoUncoveredAt pm kAtomic mutexLayout ACS.K₀ OW42.T OW42.D 1 ACS.A₁.inv fun x =>
        ⟨EReq.readShared 1 1 MemOrder.acquire, ⋯⟩) ∧
      (NoUncoveredAt pm kAtomic mutexLayout ACS.K₀ OW42.T OW42.D 1 ACS.B₁.inv fun env =>
          ⟨EReq.store 1 [3] none fun x => env 0, ⋯⟩) ∧
        (NoUncoveredAt pm kAtomic mutexLayout ACS.K₀ OW42.T OW42.D 2 ACS.A₂.inv fun x =>
            ⟨EReq.kernel (KernelOp.read 2 [3]) (), ⋯⟩) ∧
          (NoUncoveredAt pm kAtomic mutexLayout ACS.K₀ OW42.T OW42.D 2 ACS.B₂.inv fun env =>
              ⟨EReq.store 2 [1] (some MemOrder.release) fun x => env 0, ⋯⟩) ∧
            (∀ (x : ObsRec kAtomic (rawK (gK tyB))),
                x ∈ obsRecs AWC.cfgA.st (AWC.restTr v) →
                  x.req.ruleForm = true ∧
                    domFam (eLabel x.req x.ctx x.obs.fst) ≠ DomFam.other ∧
                      NoUncoveredObservedEffect kAtomic x.req x.pre.fst x.post.fst) ∧
              List.map (fun x => domFam (eLabel x.req x.ctx x.obs.fst))
                    (owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations TrapPolicy.localStop) =
                  [DomFam.keeps, DomFam.keeps, DomFam.other, DomFam.other] ∧
                (∀ (l : Nat), Observed kAtomic l → ¬StoredAccess AWC.cfgA.st.fst.fst l) ∧
                  ∀ (l : Nat), Observed kAtomic l → ¬StoredAccess (ACS.fin v).st.fst.fst l
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.



### Assemblage — A147

Module : `AcceptTransferWitness`, le seul qui importe à la fois des modules des lots 11 et 12 et
des modules du lot 13. Le lemme de limite `AcceptStoreLimit` est dans le lot 13 : il n'importe
rien des lots 11 et 12.

Source : B1.8, P36. Attendu : à éprouver ; à défaut, les maillons qui manquent, un par un.
**Obtenu : réfuté. Le témoin de A135 n'est pas accepté avec `Ready`, et la chaîne entière n'a
aucun habitant avec un effet de contenu.** Quatre résultats, puis les maillons.

#### 1. Après ses créations, le programme du témoin de transfert n'est accepté par aucun jugement

Exécution concrète, depuis l'amorçage. Sous l'ordonnancement où le lecteur (contexte 1) avance
le premier, il est, après sa lecture `acquire`, devant la lecture de la feuille 5 par l'autorité
3. Le contexte 2 n'a encore ni transféré la feuille 4 vers la feuille 5, ni restitué l'autorité
4, dérivée de l'autorité 3 : la feuille 5 n'est pas `Init` (S1 §66.1) et le mode effectif de
l'autorité 3 sur elle est absent (S1 §66.2). La lecture est `reject` pour toute observation :
un rejet est pendant. `acceptedInv_transport` exclurait ce rejet ; donc la configuration qui suit
les créations n'est acceptée avec `Ready` par aucune famille de jugements à domaine typé, quels
que soient le rely, la garantie, l'invariant, les états de sortie et les prémisses de protocole.

Ce résultat tient au programme, non au jugement : le lecteur lit la feuille 5 sans condition, et
l'exécution de A135 est sûre **par son ordonnancement**, que la prémisse de graphe
`EffectHandoff` exprime et que le jugement ne donne pas. Jumeaux : la même exécution sous
l'ordonnancement de A135 est une `SafeConcurrentTrace` (`witness_transfer_read`) ; une
configuration à deux corps acceptée avec `Ready` est `ACS.witness_central_acceptedInv`.

Hypothèse de travail réfutée en chemin, à rapporter : « l'autorité 3 n'est pas exerçable avant
la restitution ». Elle est fausse, par mesure hors théorème livré : dans la configuration du
rejet, `decide` rejette comme fausse la négation de l'exerçabilité de l'autorité 3 en `Observe`
dans la vue du contexte 1, et une évaluation le long de l'exécution du contexte 2 la donne
exerçable dans les deux modes à chaque pas ; ce qui manque avant la restitution est son
mode effectif sur les feuilles 4 et 5 (absent tant que l'autorité 4 dérivée est active, S1 §43),
et l'initialisation de la feuille 5 avant le `transfert`. L'énoncé livré dit ces deux faits, non
l'exerçabilité.

**`XA.witness_transfer_not_accepted`** — `formal/Ern/ControlFlow/AcceptTransferWitness.lean`, lignes 194 à 253 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XA.witness_transfer_not_accepted` :

```text
XA.witness_transfer_not_accepted : ∀ (pm : ProviderMeta),
  owOk ty0 XW.T XW.D OW42.V0 XW.prog XA.creations TrapPolicy.localStop = true ∧
    XA.X.eok (noRealFail (owI ty0 XW.T XW.D)) XA.R TrapPolicy.localStop XA.cfg₀ XA.mvs = true ∧
      XA.cfg₁.Fronts 1 (EReq.kernel (KernelOp.read 3 [5]) ()) ∧
        XA.cfg₁.st.fst.fst.I 5 ≠ InitSt.init ∧
          effective (XA.cfg₁.st.fst.fst.view 1) 3 5 = none ∧
            ¬Read3Pre (XA.cfg₁.st.fst.fst.view 1) 3 [5] ∧
              XA.cfg₁.PendingReject 1 ∧
                ∀ (rely guar : Nat → EState → EState → Prop) (Sc : Nat → Prop) (PC : Nat → Nat → Prop)
                  (k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)))
                  (Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D))
                  (Inv : EState → Prop),
                  ¬AcceptedInv
                      (fun c =>
                        safeJudg pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D XA.Φ (rely c) (guar c)
                          (resDom kAtomic XA.Φ))
                      (safeResult pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) True Sc PC k₀ Posts Inv
                      (Config.image (safeMap pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) XA.cfg₀)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### 2. Devant la lecture, dans l'exécution même du témoin, aucun jugement à rely lu des droits n'accepte

Le premier résultat laisse ouverte la question : une fois le transfert et la restitution faits,
la lecture restante est-elle dérivable ? Non, sous E35 telle que spécifiée.

**Lemme général** (preuve générique, lot 13). La garantie `GuarOf` n'a aucune clause sur le
magasin logique ; elle contient donc tout changement de `V` seul, et le rely aussi
(`GuarOf.of_store`, `RelyOf.of_store`). Sous un tel rely, un état d'analyse stable qui contient
un état où une feuille de la région est dans le domaine de `V` contient aussi le même état avec
un magasin sans contenu ; le contrat de lecture de `obsContracts` (S1 §66.3) y échoue, la requête
y est `reject`, et `Ready` est faux. Les prémisses de la règle de la lecture ne tiennent donc pas
avec `Ready`.

**`GuarOf.of_store`** — `formal/Ern/ControlFlow/AcceptStoreLimit.lean`, lignes 33 à 36. Texte source, preuve exclue :

```lean
/-- The guarantee of a context contains every change of the logical store alone (B1.7, P33): no
clause of `GuarOf` reads the store. -/
theorem GuarOf.of_store (d : Nat) (s : EState) (V' : VStore) : GuarOf d s (s.1, V') :=
```

Sortie de `#check @Ern.ControlFlow.GuarOf.of_store` :

```text
GuarOf.of_store : ∀ (d : Nat) (s : EState) (V' : VStore), GuarOf d s (s.fst, V')
```

Axiomes : `propext`, `Quot.sound`.

**`RelyOf.of_store`** — `formal/Ern/ControlFlow/AcceptStoreLimit.lean`, lignes 38 à 40. Texte source, preuve exclue :

```lean
/-- The rely of a context contains every change of the logical store alone (B1.7, P33). -/
theorem RelyOf.of_store (c : Nat) (s : EState) (V' : VStore) : RelyOf c s (s.1, V') :=
```

Sortie de `#check @Ern.ControlFlow.RelyOf.of_store` :

```text
RelyOf.of_store : ∀ (c : Nat) (s : EState) (V' : VStore), RelyOf c s (s.fst, V')
```

Axiomes : `propext`, `Quot.sound`.

**`not_ready_read_store`** — `formal/Ern/ControlFlow/AcceptStoreLimit.lean`, lignes 55 à 72. Texte source, preuve exclue :

```lean
/-- **No ordinary read of a content of the logical store is `Ready` in a stable analysis state,
under a rely that keeps no content of the store** (B1.7, P31, P33; Spec 1 §66.3). The contracts
are those of the instance: the contract of the read asks a content for every leaf of the region
that is in the domain of the store. If the rely contains the loss of the contents of the store,
a stable analysis state that holds in a state where a leaf of the region is in the domain holds
in the state without contents too; there the contract fails and the request is of class `reject`
for every observation. The rely read from the rights is such a rely (`RelyOf.of_store`). The
state without contents is reached by no run that keeps the invariant of the domain
(`not_vinvO_none`): the obstacle is in the stability, which quantifies over the transitions of
the rely. -/
theorem not_ready_read_store {e : Env} {s : EState} {l : Nat}
    (hst : Stable (safeJudg pm ks L K (obsContracts ks K') D Φ rely guar dom) A) (hA : A e s)
    (hl : l ∈ ls e) (hd : VDomO ks s.1.1 l) (hrel : rely s (s.1, fun _ => none)) :
    ¬ Ready (safeJudg pm ks L K (obsContracts ks K') D Φ rely guar dom) c A
      (readReq ks L K (obsContracts ks K') D a ls) :=
```

Sortie de `#check @Ern.ControlFlow.not_ready_read_store` :

```text
@not_ready_read_store : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K K' : TyContract} {D : DeferredV} {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {A : Env → EState → Prop} {a : Env → Nat}
  {ls : Env → List Nat} {e : Env} {s : EState} {l : Nat},
  Stable (safeJudg pm ks L K (obsContracts ks K') D Φ rely guar dom) A →
    A e s →
      l ∈ ls e →
        VDomO ks s.fst.fst l →
          rely s (s.fst, fun x => none) →
            ¬Ready (safeJudg pm ks L K (obsContracts ks K') D Φ rely guar dom) c A
                (readReq ks L K (obsContracts ks K') D a ls)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`not_opPrem_read_store`** — `formal/Ern/ControlFlow/AcceptStoreLimit.lean`, lignes 74 à 81. Texte source, preuve exclue :

```lean
/-- **The premises of the rule of such a read do not hold with `Ready`** (B1.7, P31, P33). -/
theorem not_opPrem_read_store {e : Env} {s : EState} {l : Nat} {x : Option Nat}
    {Post : Env → EState → Prop} {O : List Nat} (hA : A e s) (hl : l ∈ ls e)
    (hd : VDomO ks s.1.1 l) (hrel : rely s (s.1, fun _ => none)) :
    ¬ OpPrem (safeJudg pm ks L K (obsContracts ks K') D Φ rely guar dom)
      (safeResult pm ks L K (obsContracts ks K') D) c True A
      (readReq ks L K (obsContracts ks K') D a ls) x Post O :=
```

Sortie de `#check @Ern.ControlFlow.not_opPrem_read_store` :

```text
@not_opPrem_read_store : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K K' : TyContract} {D : DeferredV} {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {A : Env → EState → Prop} {a : Env → Nat}
  {ls : Env → List Nat} {e : Env} {s : EState} {l : Nat} {x : Option Nat} {Post : Env → EState → Prop} {O : List Nat},
  A e s →
    l ∈ ls e →
      VDomO ks s.fst.fst l →
        rely s (s.fst, fun x => none) →
          ¬OpPrem (safeJudg pm ks L K (obsContracts ks K') D Φ rely guar dom)
              (safeResult pm ks L K (obsContracts ks K') D) c True A (readReq ks L K (obsContracts ks K') D a ls) x Post
              O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


**Sur le témoin** (exécution concrète, depuis l'amorçage). Dans la configuration `XA.cfgR` —
après les créations, l'exécution entière du contexte 2 et la lecture `acquire` du contexte 1 —
le contexte 1 est devant la lecture de la feuille 5 ; les préconditions de la lecture tiennent
sur sa vue ; la feuille 5 est dans le domaine de `V` avec le contenu 9 ; le pas suivant du
témoin est cette lecture, qui réussit. Pourtant la configuration n'est acceptée avec `Ready` par
aucune famille de jugements sur l'instance sûre dont le rely du contexte 1 contient les
changements de `V` seul, quels que soient la borne, la garantie, le domaine, l'invariant, les
états de sortie et les prémisses de protocole.

**`XA.witness_transfer_read_not_ready`** — `formal/Ern/ControlFlow/AcceptTransferWitness.lean`, lignes 265 à 320 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XA.witness_transfer_read_not_ready` :

```text
XA.witness_transfer_read_not_ready : ∀ (pm : ProviderMeta),
  XW.sched = XA.toRead ++ [owMv ty0 XW.T XW.D 1] ∧
    owOk ty0 XW.T XW.D OW42.V0 XW.prog XW.sched TrapPolicy.localStop = true ∧
      owOk ty0 XW.T XW.D OW42.V0 XW.prog XA.toRead TrapPolicy.localStop = true ∧
        XA.cfgR.Fronts 1 (EReq.kernel (KernelOp.read 3 [5]) ()) ∧
          Read3Pre (XA.cfgR.st.fst.fst.view 1) 3 [5] ∧
            VDomO kAtomic XA.cfgR.st.fst.fst 5 ∧
              XA.cfgR.st.snd 5 = some 9 ∧
                (¬VInvO kAtomic XA.cfgR.st.fst.fst fun x => none) ∧
                  (∀ (c : Nat) (s : EState) (V' : VStore), RelyOf c s (s.fst, V')) ∧
                    ∀ (Ψ : Nat → Nat → Prop) (rely guar : Nat → EState → EState → Prop)
                      (dom : Nat → (r : EReq) → OObs kAtomic (rawK (gK ty0)) r → EState → Prop) (Sc : Nat → Prop)
                      (PC : Nat → Nat → Prop)
                      (k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)))
                      (Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D))
                      (Inv : EState → Prop),
                      (∀ (s : EState) (V' : VStore), rely 1 s (s.fst, V')) →
                        ¬AcceptedInv
                            (fun c =>
                              safeJudg pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D Ψ (rely c) (guar c) (dom c))
                            (safeResult pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) True Sc PC k₀ Posts Inv
                            (Config.image (safeMap pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) XA.cfgR)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Quatre choses à dire sur ce résultat, pour qu'il ne soit pas lu au-delà de ce qu'il établit.

- **Atteignabilité.** La configuration `XA.cfgR` est atteinte depuis l'amorçage. L'état du
  contre-exemple de stabilité — le même état de référence avec un magasin sans contenu — ne
  l'est pas : il viole l'invariant du domaine `VInvO` (`not_vinvO_none`), que `orun_vinvO` établit
  le long des exécutions de son fragment. L'obstacle est donc dans la stabilité sur les
  transitions du rely, non dans une exécution : c'est le même phénomène que A141.
- **Portée.** L'énoncé quantifie sur les rely qui contiennent les changements de `V` seul. Un
  rely relativisé à un invariant qui lit le magasin — par exemple `Judgment.under` avec `VInvO` —
  échappe à l'hypothèse. **Rien n'est établi pour lui : il n'a pas été tenté, il n'est pas
  montré impossible.** Ce qui est établi est que ni `GuarOf.wf`, ni `SState.inv`, ni
  l'invariant `KInvCA` de A143 ne transportent la couverture du magasin ou la validité d'un
  contenu, et que la variante E36, dont le champ `body` dérive pour les jugements bruts, ne
  relativise pas la stabilité.
- **Généralité.** Le lemme ne dépend ni du programme ni du nombre de contextes : le rely lu des
  droits ne sait pas quels contextes existent. Il vaut pour toute lecture ordinaire dont une
  feuille est dans le domaine de `V`.
- **Verdicts qu'il déplace.** A140 pour la lecture ordinaire ne vaut, comme `Ready` dérivé, que
  pour les régions de feuilles observées. Le deuxième vide de la demande n'est fermé que pour
  des corps sur des feuilles observées. Jumeau accepté : la lecture de la feuille 3, observée,
  par le contexte 2 du témoin central (`ACS.body₂_derives`).

**`not_vinvO_none`** — `formal/Ern/ControlFlow/AcceptStoreLimit.lean`, lignes 42 à 46. Texte source, preuve exclue :

```lean
/-- The state without contents does not satisfy the invariant of the domain when a leaf is in
the domain of the store (B1.4.1.4): it is the last state of no run that `orun_vinvO` keeps. -/
theorem not_vinvO_none {ks : KShared} {s : SC} {l : Nat} (hd : VDomO ks s l) :
    ¬ VInvO ks s fun _ => none :=
```

Sortie de `#check @Ern.ControlFlow.not_vinvO_none` :

```text
@not_vinvO_none : ∀ {ks : KShared} {s : SC} {l : Nat}, VDomO ks s l → ¬VInvO ks s fun x => none
```

Axiomes : `propext`.


#### 3. La chaîne s'applique au témoin central, et conclut sur zéro paire

L'extension construite par A132 et A134 est appliquée, comme demandé, à la seule configuration
acceptée : celle du témoin central. `ow_acceptedInv_vcoherence_ext` est la chaîne sur la base
des témoins — acceptation depuis un invariant, composition, puis `accepted_vcoherence_ext`.

**`ow_acceptedInv_vcoherence_ext`** — `formal/Ern/ControlFlow/AcceptTransferWitness.lean`, lignes 38 à 120. Texte source, preuve exclue :

```lean
/-- **The coherence of the logical store with the moves of content, from a configuration
accepted from the states of an invariant, on a run of the witness base** (B1.8, P36, P37;
B1.4.1.4; C51). The hypotheses of `ow_acceptedInv_compose`, the condition on the controller
leaves and the named premises `VEffectCorr`, `EffectHandoff`, `ValidityOnce` and `VFrame` give
the four statements of `VCoherent`, by `accepted_vcoherence_ext` applied to the judgments read
from the states of the invariant. -/
theorem ow_acceptedInv_vcoherence_ext {E U S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
    {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E} {Φ Ψ : Nat → Nat → Prop}
    {rely guar : Nat → EState → EState → Prop} {rdy : Prop} {Sc : Nat → Prop}
    {PC : Nat → Nat → Prop}
    {k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D))}
    {Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D)}
    {Inv : EState → Prop} {ms₁ : List (Move (owI ty T D))}
    {tr₂ : List (StepLabel (owI ty T D) × Config (owI ty T D))} {m₀ : Config (owI ty T D)}
    (hr : rdy)
    (hx : OExecution (noRealFail (owI ty T D))
      (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol atomicStatics V₀ p
      (owTrace ty T D V₀ p ms pol) cfg G ρ)
    (htr : owTrace ty T D V₀ p ms pol = owTrace ty T D V₀ p ms₁ pol ++ tr₂)
    (hm₀ : ERun (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      (owInit ty T D V₀ p) (owTrace ty T D V₀ p ms₁ pol) m₀)
    (hpre : SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms₁ pol))
    (hacc : AcceptedInv
      (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
        (resDom kAtomic Φ))
      (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀ Posts Inv
      (m₀.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D)))
    (hrecs : ∀ x ∈ obsRecs m₀.st tr₂, x.ObsOK Φ ∧ x.ReadOKO kAtomic Φ)
    (hend : EndsSafe pm kAtomic mutexLayout (obsRecs m₀.st tr₂))
    {A : AccessData G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ} (h₁ : G.OrderLegal)
    (h₂ : StepOrders kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₃ : UnitLeaf kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₄ : ConfinedExcl kAtomic (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)))
    (h₅ : ConfinedHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₆ : SyncOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₇ : HandoffOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₈ : LifetimeOrdered G A) (h₉ : LockEdge G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ)
    (h12 : CtlAtomic kAtomic mutexLayout (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)))
    (hec : VEffectCorr kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (owSteps ty T D V₀ p ms pol) ρ)
    (heh : EffectHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (owSteps ty T D V₀ p ms pol) G ρ)
    (hvo : ValidityOnce kAtomic (owSteps ty T D V₀ p ms pol))
    (hfr : VFrame kAtomic (owSteps ty T D V₀ p ms pol)) :
    VCoherent kAtomic (owInit ty T D V₀ p).st (owSteps ty T D V₀ p ms pol) G ρ :=
```

Sortie de `#check @Ern.ControlFlow.ow_acceptedInv_vcoherence_ext` :

```text
@ow_acceptedInv_vcoherence_ext : ∀ {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore}
  {p : Prog (owI ty T D)} {ms : List (Move (owI ty T D))} {pol : TrapPolicy} {cfg : Config (owI ty T D)} {E U S : Type}
  {pm : ProviderMeta} {Rc : CtlOrders} {G : Graph E Nat U Nat S} {ρ : StepEvents E} {Φ Ψ : Nat → Nat → Prop}
  {rely guar : Nat → EState → EState → Prop} {rdy : Prop} {Sc : Nat → Prop} {PC : Nat → Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D))}
  {Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D)} {Inv : EState → Prop}
  {ms₁ : List (Move (owI ty T D))} {tr₂ : List (StepLabel (owI ty T D) × Config (owI ty T D))}
  {m₀ : Config (owI ty T D)},
  rdy →
    OExecution (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol atomicStatics V₀ p
        (owTrace ty T D V₀ p ms pol) cfg G ρ →
      owTrace ty T D V₀ p ms pol = owTrace ty T D V₀ p ms₁ pol ++ tr₂ →
        ERun (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol (owInit ty T D V₀ p)
            (owTrace ty T D V₀ p ms₁ pol) m₀ →
          SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms₁ pol) →
            AcceptedInv
                (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c) (resDom kAtomic Φ))
                (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀ Posts Inv
                (Config.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D) m₀) →
              (∀ (x : ObsRec kAtomic (rawK (gK ty))), x ∈ obsRecs m₀.st tr₂ → x.ObsOK Φ ∧ ObsRec.ReadOKO kAtomic Φ x) →
                EndsSafe pm kAtomic mutexLayout (obsRecs m₀.st tr₂) →
                  ∀ {A : AccessData G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ},
                    G.OrderLegal →
                      StepOrders kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                          (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ →
                        UnitLeaf kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                            (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ →
                          ConfinedExcl kAtomic (owNamed ty T D V₀ p ms pol) (oprojLabels (owTrace ty T D V₀ p ms pol)) →
                            ConfinedHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                                (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ →
                              SyncOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                                  (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ →
                                HandoffOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                                    (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ →
                                  LifetimeOrdered G A →
                                    LockEdge G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ →
                                      CtlAtomic kAtomic mutexLayout (owNamed ty T D V₀ p ms pol)
                                          (oprojLabels (owTrace ty T D V₀ p ms pol)) →
                                        VEffectCorr kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                                            (owSteps ty T D V₀ p ms pol) ρ →
                                          EffectHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
                                              (owSteps ty T D V₀ p ms pol) G ρ →
                                            ValidityOnce kAtomic (owSteps ty T D V₀ p ms pol) →
                                              VFrame kAtomic (owSteps ty T D V₀ p ms pol) →
                                                VCoherent kAtomic (owInit ty T D V₀ p).st (owSteps ty T D V₀ p ms pol) G
                                                  ρ
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


Sur le témoin central, toutes ses prémisses tiennent et `VCoherent` est conclu
(`ACS.witness_central_vcoherent`). **Mais aucun pas du témoin central ne fixe, ne lit ni
n'invalide une feuille non observée** : l'énoncé le dit lui-même, par son cinquième conjoint.
Les prémisses sur le contenu ne portent sur aucun pas, et les quatre énoncés de `VCoherent` sur
aucune paire. **Ce n'est pas un habitant non trivial de la chaîne.**

**`ACS.witness_central_vcoherent`** — `formal/Ern/ControlFlow/AcceptTransferWitness.lean`, lignes 126 à 160 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.witness_central_vcoherent` :

```text
@ACS.witness_central_vcoherent : ∀ {pm : ProviderMeta} (PC : Nat → Nat → Prop),
  PC 1 3 →
    PC 2 3 →
      VEffectCorr kAtomic mutexLayout refOrders (OW42.σ 0) (OW42.steps 0) GW42.K ∧
        EffectHandoff kAtomic mutexLayout refOrders (OW42.σ 0) (OW42.steps 0) (GW42.G true 0).toGraph GW42.K ∧
          ValidityOnce kAtomic (OW42.steps 0) ∧
            VFrame kAtomic (OW42.steps 0) ∧
              (∀ (x : ObsRec kAtomic (rawK (gK tyB))), x ∈ OW42.steps 0 → ∀ (l : Nat), ¬ObsRec.TouchesB kAtomic x l) ∧
                VCoherent kAtomic OW42.st₀ (OW42.steps 0) (GW42.G true 0).toGraph GW42.K
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


#### 4. Bilan d'habitation

| Énoncé | Habitant avec un effet de contenu |
|---|---|
| `vcoherence_ext` (A132) : sûr, donc `V` cohérent | oui : `witness_transfer_read` |
| `acceptedInv_safeConcurrentTrace` (A142, A145) : accepté, donc sûr | sans objet : le témoin central n'a pas d'effet de contenu |
| `accepted_vcoherence_ext` (A134) et `ow_acceptedInv_vcoherence_ext` : accepté, donc `V` cohérent | **non** |

#### Les maillons qui manquent, un par un

1. **L'ordre entre la cession et la lecture n'est pas donné par le jugement.** Prouvé par le
   résultat 1 : le programme de A135 a un ordonnancement qui mène à un rejet. Un habitant de la
   chaîne demande un programme dont tout ordonnancement est sûr, ou un jugement qui tire l'ordre
   d'un protocole ; `PC` est enregistrée et non exploitée (A145).
2. **Aucun fait ni aucune clause de garantie ne porte sur le contenu de `V`.** Prouvé par le
   résultat 2 : sous le rely de E35, aucune lecture d'un contenu de `V` n'est `Ready`. Il manque
   un fait de disponibilité du contenu d'une feuille, et une garantie sous laquelle il est
   stable. L'extension par un invariant qui lit le magasin n'a pas été tentée.
3. **Les maillons du déplaceur n'ont pas été tentés.** Pour le `transfert` et la restitution du
   contexte 2 : la garantie (le pas est-il dans `GuarOf` ?), `Ready`, et `NoUncoveredAt`, qui
   n'est établie que pour les formes des règles. `Ready` d'un `transfert` demande des faits hors
   du vocabulaire de E34 : la destination n'est pas `Init`, la forme des places de la source et
   de la destination, `HXfer`. Ce sont des obstacles non tentés, non des réfutations.
4. **Le préfixe de création et les fins de contexte** restent des prémisses, comme la demande le
   fixe.


## 6. Théorèmes cités

Énoncé élaboré et axiomes de chaque théorème de la référence, des jalons 1 et 2 et de la
formalisation de B1 que ce travail emploie ou cite. Aucun n'est modifié : la comparaison exacte
les donne tous U, ou N déjà présents à `T1` et inchangés.

### Référence (Spec 2 v0.1 à `S`)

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

**`Ern.ConcurrencyModel.pair_exhaustive`** — référence. Sortie de `#check @Ern.ConcurrencyModel.pair_exhaustive` :

```text
@pair_exhaustive : ∀ {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {R : CtlOrders} {statics : Statics}
  {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {E U V S : Type} {G : Graph E Nat U V S} {K : StepEvents E}
  {D : AccessData G lbls K},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        SafeConcurrentTrace pm ks L R σ lbls G K D →
          CtlAtomic ks L σ lbls →
            ∀ {i j : Nat} {x y : LeafAccess},
              ConflictPair ks L R σ lbls i j x y →
                ¬ExclusivePair ks σ lbls i j x y → SyncLeaf ks x.leaf ∨ ConfinedLeaf ks x.leaf
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ConcurrencyModel.hb_of_marker`** — référence. Sortie de `#check @Ern.ConcurrencyModel.hb_of_marker` :

```text
@hb_of_marker : ∀ {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {E U V S : Type} {G : Graph E Nat U V S}
  {K : StepEvents E},
  Corresponds G σ lbls K →
    ∀ {i r j : Nat},
      i ≤ r →
        r < j →
          j < lbls.length →
            (∃ hr, lbls[r].requester = ctxAt lbls i) →
              ∀ {a b d : E}, K.ev i = some a → K.ev r = some b → G.HB b d → G.HB a d
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ConcurrencyModel.loss_marker_modify`** — référence. Sortie de `#check @Ern.ConcurrencyModel.loss_marker_modify` :

```text
@loss_marker_modify : ∀ {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {statics : Statics}
  {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        EncapRun pm ks L σ lbls →
          ∀ {i j c c' l : Nat} {m : Mode},
            i < j →
              j ≤ lbls.length →
                c ≠ c' →
                  Allows (cap (σ j).fst (σ j).snd.fst c l) m →
                    IncompatModify (cap (σ i).fst (σ i).snd.fst c' l) m →
                      ∃ r,
                        FirstCompatible IncompatModify σ i c' l m r ∧
                          (∀ (r' : Nat), FirstCompatible IncompatModify σ i c' l m r' → r' = r) ∧
                            r < j ∧ ∃ hr, lbls[r].requester = c'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ConcurrencyModel.local_loss`** — référence. Sortie de `#check @Ern.ConcurrencyModel.local_loss` :

```text
@local_loss : ∀ {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {statics : Statics} {lbls : List Label}
  {st st' : SC × SyncReg × ArenaReg} {lbl : Label},
  DDSound ks.toK →
    StaticsOK statics →
      EncapsulatedTrace pm ks L (SC.ofS3 (S3.init statics), [], []) lbls st →
        EncapStep pm ks L st lbl st' →
          LStep ks L lbl st st' →
            ∀ (c l : Nat),
              capRank (cap st'.fst st'.snd.fst c l) < capRank (cap st.fst st.snd.fst c l) → lbl.requester = c
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ConcurrencyModel.rank_drop_modify`** — référence. Sortie de `#check @Ern.ConcurrencyModel.rank_drop_modify` :

```text
@rank_drop_modify : ∀ {v v' : Option Mode} {m : Mode},
  IncompatModify v m → ¬IncompatModify v' m → capRank v' < capRank v
```

Axiomes : `propext`.

**`Ern.ConcurrencyModel.cap_of_access`** — référence. Sortie de `#check @Ern.ConcurrencyModel.cap_of_access` :

```text
@cap_of_access : ∀ {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {R : CtlOrders} {statics : Statics}
  {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        EncapRun pm ks L σ lbls →
          ∀ {i : Nat} {x : LeafAccess},
            StepAccess ks L R σ lbls i x → Allows (cap (σ i).fst (σ i).snd.fst (ctxAt lbls i) x.leaf) x.mode
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ConcurrencyModel.cap_covers_of`** — référence. Sortie de `#check @Ern.ConcurrencyModel.cap_covers_of` :

```text
@cap_covers_of : ∀ {s : SC} {reg : SyncReg} {c a l : Nat} {m : Mode},
  FramesC s → ExerFree s reg c a m → Allows (effective s.flat a l) m → Allows (cap s reg c l) m
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ConcurrencyModel.lstep_kInvCA`** — référence. Sortie de `#check @Ern.ConcurrencyModel.lstep_kInvCA` :

```text
@lstep_kInvCA : ∀ {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : SC × SyncReg × ArenaReg},
  DDSound ks.toK → LStep ks L lbl st st' → KInvCA st.fst → KInvCA st'.fst
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ConcurrencyModel.init_inv`** — référence. Sortie de `#check @Ern.ConcurrencyModel.init_inv` :

```text
@init_inv : ∀ {k : K} {statics : Statics},
  DDSound k →
    StaticsOK statics →
      ∀ (L : MutexLayout), KInvCA (SC.ofS3 (S3.init statics)) ∧ LibInv L (SC.ofS3 (S3.init statics), [], [])
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ConcurrencyModel.SyncInitAux.corr_inj`** — référence. Sortie de `#check @Ern.ConcurrencyModel.SyncInitAux.corr_inj` :

```text
@SyncInitAux.corr_inj : ∀ {t : S3},
  WF3 t →
    ∀ {src dst : Nat},
      dst < t.P.length →
        ∀ (n r q : Nat),
          r < n →
            q < n →
              ∀ {x : Nat},
                corr t.P src dst r = some x → corr t.P src dst q = some x → partOf t.P r src → partOf t.P q src → r = q
```

Axiomes : `propext`, `Quot.sound`.


### Jalons 1 et 2 et formalisation de B1 (présents à `T1`)

**`Ern.ControlFlow.classify_unclassified`** — `formal/Ern/ControlFlow/VCoherence.lean`. Sortie de `#check @Ern.ControlFlow.classify_unclassified` :

```text
@classify_unclassified : ∀ {ks : KShared} {L : MutexLayout} (Rc : CtlOrders) (st : RefState) (c : Nat),
  (∀ (src dst : Nat), classify ks L Rc st (Label.kernel c (KernelOp.transfer src dst)) = some []) ∧
    (∀ (a p : Nat), classify ks L Rc st (Label.kernel c (KernelOp.store a p)) = some []) ∧
      (∀ (i : Nat) (m : List Nat) (dst : Nat), classify ks L Rc st (Label.issue c i m dst) = some []) ∧
        ∀ (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)),
          classify ks L Rc st (Label.spawnVal c ps ls vs) = some []
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ControlFlow.accepted_sound`** — `formal/Ern/ControlFlow/Accept.lean`. Sortie de `#check @Ern.ControlFlow.accepted_sound` :

```text
@accepted_sound : ∀ {I : OpInterface} {Ob : Type} {R : ResultFn I} {rdy : Prop} {P : RealParams I}
  {Js : Nat → Judgment I Ob} {S : Nat → Prop} {ks : Nat → List (Kont I)} {Posts : Nat → APred I} {PC : Nat → Ob → Prop},
  rdy →
    ∀ {pol : TrapPolicy} {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)},
      Accepted Js R rdy S PC ks Posts cfg →
        ERun P R pol cfg tr cfg' →
          DomHyp Js cfg.st tr → ∀ (c : Nat), cfg'.PendingReject c → ∃ th, cfg'.thr c = some th ∧ Ended th
```

Axiomes : `propext`.

**`Ern.ControlFlow.accepted_safe_sound`** — `formal/Ern/ControlFlow/SafeTransport.lean`. Sortie de `#check @Ern.ControlFlow.accepted_safe_sound` :

```text
@accepted_safe_sound : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {PC : Nat → Ob → Prop},
  rdy →
    ∀ {P : RealParams (safeInterface pm ks L K T D)} {pol : TrapPolicy}
      {cfg cfg' : Config (safeInterface pm ks L K T D)}
      {tr : List (StepLabel (safeInterface pm ks L K T D) × Config (safeInterface pm ks L K T D))},
      Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts cfg →
        ERun P (safeResult pm ks L K T D) pol cfg tr cfg' →
          DomHyp Js cfg.st tr → ∀ (c : Nat), cfg'.PendingReject c → ∃ th, cfg'.thr c = some th ∧ Ended th
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.accepted_transport`** — `formal/Ern/ControlFlow/SafeTransport.lean`. Sortie de `#check @Ern.ControlFlow.accepted_transport` :

```text
@accepted_transport : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {PC : Nat → Ob → Prop},
  rdy →
    ∀ {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {cfg cfg' : Config (obsInterface ks L K T D)}
      {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))},
      Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts (Config.image (safeMap pm ks L K T D) cfg) →
        ERun P (obsResult ks L K T D) pol cfg tr cfg' →
          DomHyp Js cfg.st (safeTrace pm tr) →
            EndsSafe pm ks L (obsRecs cfg.st tr) →
              ERun (RealParams.safe pm P) (safeResult pm ks L K T D) pol (Config.image (safeMap pm ks L K T D) cfg)
                  (safeTrace pm tr) (Config.image (safeMap pm ks L K T D) cfg') ∧
                SafeSteps pm ks L (obsRecs cfg.st tr) ∧
                  ∀ (c : Nat),
                    (Config.image (safeMap pm ks L K T D) cfg').PendingReject c →
                      ∃ th, (Config.image (safeMap pm ks L K T D) cfg').thr c = some th ∧ Ended th
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.accepted_safeSteps`** — `formal/Ern/ControlFlow/SafeTransport.lean`. Sortie de `#check @Ern.ControlFlow.accepted_safeSteps` :

```text
@accepted_safeSteps : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {PC : Nat → Ob → Prop},
  rdy →
    ∀ {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {cfg cfg' : Config (obsInterface ks L K T D)}
      {tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))},
      ERun P (obsResult ks L K T D) pol cfg (tr₁ ++ tr₂) cfg' →
        SafeSteps pm ks L (obsRecs cfg.st tr₁) →
          (∀ (m : Config (obsInterface ks L K T D)),
              ERun P (obsResult ks L K T D) pol cfg tr₁ m →
                Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts (Config.image (safeMap pm ks L K T D) m) ∧
                  DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂)) →
            SafeSteps pm ks L (obsRecs cfg.st (tr₁ ++ tr₂))
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.accepted_safeConcurrentTrace`** — `formal/Ern/ControlFlow/SafeTransport.lean`. Sortie de `#check @Ern.ControlFlow.accepted_safeConcurrentTrace` :

```text
@accepted_safeConcurrentTrace : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {E U W : Type} {Rc : CtlOrders} {PC : Nat → Ob → Prop},
  rdy →
    ∀ {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics} {V₀ : VStore}
      {p : Prog (obsInterface ks L K T D)}
      {tr tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
      {cfg : Config (obsInterface ks L K T D)} {G : Graph E Nat U Nat W} {ρ : StepEvents E},
      OExecution P (obsResult ks L K T D) pol statics V₀ p tr cfg G ρ →
        tr = tr₁ ++ tr₂ →
          SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr₁) →
            (∀ (m : Config (obsInterface ks L K T D)),
                ERun P (obsResult ks L K T D) pol (obsInit ks L K T D statics V₀ p) tr₁ m →
                  Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts (Config.image (safeMap pm ks L K T D) m) ∧
                    DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂)) →
              ∀ {A : AccessData G (oprojLabels tr) ρ},
                G.OrderLegal →
                  StepOrders ks L Rc
                      (oNamed (obsInit ks L K T D statics V₀ p).st (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                      (oprojLabels tr) G ρ →
                    UnitLeaf ks L Rc
                        (oNamed (obsInit ks L K T D statics V₀ p).st (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                        (oprojLabels tr) G ρ →
                      ConfinedExcl ks
                          (oNamed (obsInit ks L K T D statics V₀ p).st
                            (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                          (oprojLabels tr) →
                        ConfinedHandoff ks L Rc
                            (oNamed (obsInit ks L K T D statics V₀ p).st
                              (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                            (oprojLabels tr) G ρ →
                          SyncOrdered ks L Rc
                              (oNamed (obsInit ks L K T D statics V₀ p).st
                                (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                              (oprojLabels tr) G ρ →
                            HandoffOrdered ks L Rc
                                (oNamed (obsInit ks L K T D statics V₀ p).st
                                  (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                                (oprojLabels tr) G ρ →
                              LifetimeOrdered G A →
                                LockEdge G (oprojLabels tr) ρ →
                                  SafeConcurrentTrace pm ks L Rc
                                    (oNamed (obsInit ks L K T D statics V₀ p).st
                                      (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                                    (oprojLabels tr) G ρ A
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.accepted_vcoherence`** — `formal/Ern/ControlFlow/SafeCoherence.lean`. Sortie de `#check @Ern.ControlFlow.accepted_vcoherence` :

```text
@accepted_vcoherence : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {pm : ProviderMeta} [inst : DecidablePred ks.SharedMutable] {Ob : Type}
  {Js : Nat → Judgment (safeInterface pm ks L K T D) Ob} {rdy : Prop} {S : Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {E U W : Type} {Rc : CtlOrders} {PC : Nat → Ob → Prop},
  rdy →
    ∀ {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics} {V₀ : VStore}
      {p : Prog (obsInterface ks L K T D)}
      {tr tr₁ tr₂ : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
      {cfg : Config (obsInterface ks L K T D)} {G : Graph E Nat U Nat W} {ρ : StepEvents E}
      {steps : List (ObsRec ks K)},
      OExecution P (obsResult ks L K T D) pol statics V₀ p tr cfg G ρ →
        steps = obsRecs (obsInit ks L K T D statics V₀ p).st tr →
          tr = tr₁ ++ tr₂ →
            SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr₁) →
              (∀ (m : Config (obsInterface ks L K T D)),
                  ERun P (obsResult ks L K T D) pol (obsInit ks L K T D statics V₀ p) tr₁ m →
                    Accepted Js (safeResult pm ks L K T D) rdy S PC k₀ Posts (Config.image (safeMap pm ks L K T D) m) ∧
                      DomHyp Js m.st (safeTrace pm tr₂) ∧ EndsSafe pm ks L (obsRecs m.st tr₂)) →
                ∀ {A : AccessData G (olabels steps) ρ},
                  G.OrderLegal →
                    StepOrders ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ →
                      UnitLeaf ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G ρ →
                        ConfinedExcl ks (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) →
                          ConfinedHandoff ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G
                              ρ →
                            SyncOrdered ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps) G
                                ρ →
                              HandoffOrdered ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps) (olabels steps)
                                  G ρ →
                                LifetimeOrdered G A →
                                  LockEdge G (olabels steps) ρ →
                                    DDSound ks.toK →
                                      StaticsOK statics →
                                        CtlAtomic ks L (oNamed (obsInit ks L K T D statics V₀ p).st steps)
                                            (olabels steps) →
                                          VCovered ks steps ρ →
                                            VAccessed ks L Rc (oNamed (obsInit ks L K T D statics V₀ p).st steps)
                                                steps →
                                              InvOrdered ks steps G ρ →
                                                VFrame ks steps →
                                                  VCoherent ks (obsInit ks L K T D statics V₀ p).st steps G ρ
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.vfix_read_hb`** — `formal/Ern/ControlFlow/VCoherence.lean`. Sortie de `#check @Ern.ControlFlow.vfix_read_hb` :

```text
@vfix_read_hb : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E U V S : Type} {pm : ProviderMeta}
  {Rc : CtlOrders} {statics : Statics} {σ : Nat → RefState} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        Corresponds G σ (olabels steps) ρ →
          SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat →
            CtlAtomic ks L σ (olabels steps) →
              VCovered ks steps ρ →
                VAccessed ks L Rc σ steps →
                  ∀ {k j l : Nat} {y x : ObsRec ks K},
                    k < j →
                      steps[k]? = some y →
                        steps[j]? = some x → ObsRec.FixesV ks y l → ObsRec.ReadsVO ks x l → StepPrec G ρ k j
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.vconflict_order`** — `formal/Ern/ControlFlow/VCoherence.lean`. Sortie de `#check @Ern.ControlFlow.vconflict_order` :

```text
@vconflict_order : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E U V S : Type} {pm : ProviderMeta}
  {Rc : CtlOrders} {statics : Statics} {σ : Nat → RefState} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        Corresponds G σ (olabels steps) ρ →
          SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat →
            CtlAtomic ks L σ (olabels steps) →
              VAccessed ks L Rc σ steps →
                InvOrdered ks steps G ρ → ∀ {i j : Nat}, VConflict ks steps i j → StepPrec G ρ i j → i < j
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.vread_content_fix`** — `formal/Ern/ControlFlow/VCoherence.lean`. Sortie de `#check @Ern.ControlFlow.vread_content_fix` :

```text
@vread_content_fix : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {E U V S : Type} {pm : ProviderMeta} {Rc : CtlOrders} {statics : Statics} {σ : Nat → RefState} {G : Graph E Nat U V S}
  {ρ : StepEvents E} {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ} {st₀ : EState} {l : Nat},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        Corresponds G σ (olabels steps) ρ →
          SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat →
            CtlAtomic ks L σ (olabels steps) →
              VCovered ks steps ρ →
                VAccessed ks L Rc σ steps →
                  OChain L T D st₀ steps →
                    VFrame ks steps →
                      ∀ {j k : Nat} {x y : ObsRec ks K},
                        steps[j]? = some x →
                          ObsRec.ReadsVO ks x l →
                            LastFixV ks steps l k j →
                              steps[k]? = some y → x.pre.snd l = y.post.snd l ∧ MaxFixer ks steps G ρ l j k
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.vpair_fix_hb`** — `formal/Ern/ControlFlow/VCoherence.lean`. Sortie de `#check @Ern.ControlFlow.vpair_fix_hb` :

```text
@vpair_fix_hb : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E U V S : Type} {pm : ProviderMeta}
  {Rc : CtlOrders} {statics : Statics} {σ : Nat → RefState} {G : Graph E Nat U V S} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)} {dat : AccessData G (olabels steps) ρ},
  DDSound ks.toK →
    StaticsOK statics →
      σ 0 = (SC.ofS3 (S3.init statics), [], []) →
        Corresponds G σ (olabels steps) ρ →
          SafeConcurrentTrace pm ks L Rc σ (olabels steps) G ρ dat →
            CtlAtomic ks L σ (olabels steps) →
              ∀ {k j l : Nat} {y x : ObsRec ks K},
                k < j →
                  steps[k]? = some y →
                    steps[j]? = some x →
                      ¬Observed ks l →
                        y.ctx = x.ctx ∨ AccFix ks L Rc σ (olabels steps) k l ∧ AccRead ks L Rc σ (olabels steps) j l →
                          ∀ {a d : E}, ρ.ev k = some a → ρ.ev j = some d → G.HB a d
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.transfer_entryCovered`** — `formal/Ern/ControlFlow/ObsStoreDomain.lean`. Sortie de `#check @Ern.ControlFlow.transfer_entryCovered` :

```text
@transfer_entryCovered : ∀ {ks : KShared} {K' : TyContract} {s s' : SC} {x x' : SyncReg × ArenaReg} {V : VStore}
  {c src dst : Nat} {w : KWritten (KernelOp.transfer src dst)},
  ConcurrentWF s →
    opStepC ks.toK (KernelOp.transfer src dst) c s (Outcome3.ok s') →
      HXfer ks K' s.P src dst →
        VInvO ks s V → EntryCoveredO ks (EReq.kernel (KernelOp.transfer src dst) w) (s, x) (s', x') V
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ControlFlow.orun_vinvO`** — `formal/Ern/ControlFlow/ObsStoreDomain.lean`. Sortie de `#check @Ern.ControlFlow.orun_vinvO` :

```text
@orun_vinvO : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {K' : TyContract}
  {rep : Nat → Nat} {P : RealParams (obsInterface ks L K T (obsD ks rep))}
  {R : ResultFn (obsInterface ks L K T (obsD ks rep))} {pol : TrapPolicy}
  {cfg cfg' : Config (obsInterface ks L K T (obsD ks rep))}
  {tr : List (StepLabel (obsInterface ks L K T (obsD ks rep)) × Config (obsInterface ks L K T (obsD ks rep)))},
  DDSound ks.toK →
    ERun P R pol cfg tr cfg' →
      StepsAll (DomStepO ks L K T (obsD ks rep) K') cfg tr →
        KInvCA cfg.st.fst.fst →
          VInvO ks cfg.st.fst.fst cfg.st.snd → KInvCA cfg'.st.fst.fst ∧ VInvO ks cfg'.st.fst.fst cfg'.st.snd
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.step_vinvO_all`** — `formal/Ern/ControlFlow/ObsStoreDomain.lean`. Sortie de `#check @Ern.ControlFlow.step_vinvO_all` :

```text
@step_vinvO_all : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {K' : TyContract}
  {rep : Nat → Nat} {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState},
  ObsStep ks L K T (obsD ks rep) r c o st st' →
    ConcurrentWF st.fst.fst → DomReqO ks K' r st.fst.fst → VInvO ks st.fst.fst st.snd → VInvO ks st'.fst.fst st'.snd
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ControlFlow.step_observedFree`** — `formal/Ern/ControlFlow/ObsStoreObserved.lean`. Sortie de `#check @Ern.ControlFlow.step_observedFree` :

```text
@step_observedFree : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {r : EReq}
  {c : Nat} {o : OObs ks K r} {st st' : EState},
  ObsStep ks L K T D r c o st st' →
    domFam (eLabel r c o.fst) ≠ DomFam.other →
      NoUncoveredObservedEffect ks r st.fst st'.fst →
        (∀ (l : Nat), Observed ks l → ¬StoredAccess st.fst.fst l) →
          ∀ (l : Nat), Observed ks l → ¬StoredAccess st'.fst.fst l
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ControlFlow.safe_not_reject`** — `formal/Ern/ControlFlow/AcceptSafe.lean`. Sortie de `#check @Ern.ControlFlow.safe_not_reject` :

```text
@safe_not_reject : ∀ {pm : ProviderMeta} {ks : KShared} [DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState},
  SafeObsStep pm ks L K T D r c o st st' → ∀ (o' : OObs ks K r), ¬SafeReject pm ks L K T D r c o' st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.ow_safeSteps`** — `formal/Ern/ControlFlow/SafeComposeWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.ow_safeSteps` :

```text
@ow_safeSteps : ∀ {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore} {p : Prog (owI ty T D)}
  {ms : List (Move (owI ty T D))} {pol : TrapPolicy} {cfg : Config (owI ty T D)} {pm : ProviderMeta},
  ERun (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol (owInit ty T D V₀ p)
      (owTrace ty T D V₀ p ms pol) cfg →
    EncapRun pm kAtomic mutexLayout (owNamed ty T D V₀ p ms pol) (oprojLabels (owTrace ty T D V₀ p ms pol)) →
      OrdinaryAtomicOK kAtomic (owNamed ty T D V₀ p ms pol) (oprojLabels (owTrace ty T D V₀ p ms pol)) →
        InheritedLegal kAtomic (oprojLabels (owTrace ty T D V₀ p ms pol)) →
          SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms pol)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.safeConcurrentTrace_of_exec`** — `formal/Ern/ControlFlow/SafeCompose.lean`. Sortie de `#check @Ern.ControlFlow.safeConcurrentTrace_of_exec` :

```text
@safeConcurrentTrace_of_exec : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {E U S : Type} {pm : ProviderMeta} {Rc : CtlOrders} {P : RealParams (obsInterface ks L K T D)}
  {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy} {statics : Statics} {V₀ : VStore}
  {p : Prog (obsInterface ks L K T D)}
  {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
  {cfg : Config (obsInterface ks L K T D)} {G : Graph E Nat U Nat S} {ρ : StepEvents E},
  OExecution P R pol statics V₀ p tr cfg G ρ →
    SafeSteps pm ks L (obsRecs (obsInit ks L K T D statics V₀ p).st tr) →
      ∀ {A : AccessData G (oprojLabels tr) ρ},
        G.OrderLegal →
          StepOrders ks L Rc
              (oNamed (obsInit ks L K T D statics V₀ p).st (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
              (oprojLabels tr) G ρ →
            UnitLeaf ks L Rc
                (oNamed (obsInit ks L K T D statics V₀ p).st (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                (oprojLabels tr) G ρ →
              ConfinedExcl ks
                  (oNamed (obsInit ks L K T D statics V₀ p).st (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                  (oprojLabels tr) →
                ConfinedHandoff ks L Rc
                    (oNamed (obsInit ks L K T D statics V₀ p).st (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                    (oprojLabels tr) G ρ →
                  SyncOrdered ks L Rc
                      (oNamed (obsInit ks L K T D statics V₀ p).st (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                      (oprojLabels tr) G ρ →
                    HandoffOrdered ks L Rc
                        (oNamed (obsInit ks L K T D statics V₀ p).st (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                        (oprojLabels tr) G ρ →
                      LifetimeOrdered G A →
                        LockEdge G (oprojLabels tr) ρ →
                          SafeConcurrentTrace pm ks L Rc
                            (oNamed (obsInit ks L K T D statics V₀ p).st
                              (obsRecs (obsInit ks L K T D statics V₀ p).st tr))
                            (oprojLabels tr) G ρ A
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.vframe_obsD`** — `formal/Ern/ControlFlow/VCoherence.lean`. Sortie de `#check @Ern.ControlFlow.vframe_obsD` :

```text
@vframe_obsD : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {rep : Nat → Nat} {st : EState}
  {steps : List (ObsRec ks K)}, OChain L T (obsD ks rep) st steps → VFrame ks steps
```

Axiomes : `propext`, `Quot.sound`.

**`Ern.ControlFlow.pending_safe`** — `formal/Ern/ControlFlow/SafeTransport.lean`. Sortie de `#check @Ern.ControlFlow.pending_safe` :

```text
@pending_safe : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} (cfg : Config (obsInterface ks L K T D)) (c : Nat),
  (∀ (r : (safeInterface pm ks L K T D).Req), (Config.image (safeMap pm ks L K T D) cfg).Fronts c r ↔ cfg.Fronts c r) ∧
    ((Config.image (safeMap pm ks L K T D) cfg).Finished c ↔ cfg.Finished c) ∧
      ((Config.image (safeMap pm ks L K T D) cfg).Trapped c ↔ cfg.Trapped c) ∧
        (cfg.PendingReject c → (Config.image (safeMap pm ks L K T D) cfg).PendingReject c) ∧
          ((Config.image (safeMap pm ks L K T D) cfg).LegalWait c ↔ cfg.LegalWait c)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.OpPrem.safe`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`. Sortie de `#check @Ern.ControlFlow.OpPrem.safe` :

```text
@OpPrem.safe : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop}
  {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat} {rdy : Prop} {A Post : Env → EState → Prop}
  {req : Env → { r // eKind r = ReqKind.plain }} {x : Option Nat} {O : List Nat},
  OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c False A req x Post O →
    (rdy → Ready (safeJudg pm ks L K T D Φ rely guar dom) c A req) →
      OpPrem (safeJudg pm ks L K T D Φ rely guar dom) (safeResult pm ks L K T D) c rdy A req x Post O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.rule_observe`** — `formal/Ern/ControlFlow/AcceptRules.lean`. Sortie de `#check @Ern.ControlFlow.rule_observe` :

```text
@rule_observe : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop} {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat}
  {rdy : Prop} {A Post : APred (obsInterface ks L K T D)} {x : Option Nat} {O : List Nat} {a : Env → Nat}
  {ls : Env → List Nat},
  Stable (obsJudg ks L K T D Φ rely guar dom) A →
    (rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls)) →
      Guar (obsJudg ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls) →
        (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → ∀ (l : Nat), l ∈ ls e → SyncLeaf ks l → l ∈ O) →
          (∀ (e : Env) (s : (obsInterface ks L K T D).State),
              A e s →
                ∀ (o : OObs ks K (EReq.kernel (KernelOp.read (a e) (ls e)) ())),
                  dom (EReq.kernel (KernelOp.read (a e) (ls e)) ()) o s →
                    ∀ (s' : RefState),
                      LStep ks L (Label.kernel c (KernelOp.read (a e) (ls e))) s.fst s' →
                        Post (e.bindRes x (Res.vals (readValsO ks K s.snd (ls e) o.fst o.snd))) (s', s.snd)) →
            OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A (readReq ks L K T D a ls) x Post
              O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.rule_observe_shared`** — `formal/Ern/ControlFlow/AcceptRules.lean`. Sortie de `#check @Ern.ControlFlow.rule_observe_shared` :

```text
@rule_observe_shared : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop} {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat}
  {rdy : Prop} {A Post : APred (obsInterface ks L K T D)} {x : Option Nat} {O : List Nat} {a l : Env → Nat}
  {ord : Env → MemOrder},
  Stable (obsJudg ks L K T D Φ rely guar dom) A →
    (rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (sharedReq ks L K T D a l ord)) →
      Guar (obsJudg ks L K T D Φ rely guar dom) c A (sharedReq ks L K T D a l ord) →
        (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → SyncLeaf ks (l e) → l e ∈ O) →
          (∀ (e : Env) (s : (obsInterface ks L K T D).State),
              A e s →
                ∀ (v : { v // K.Valid (K.tyOf (l e)) v }),
                  dom (EReq.readShared (a e) (l e) (ord e)) (v, ()) s →
                    ∀ (s' : RefState),
                      LStep ks L (Label.readShared c (a e) (l e) (ord e) v.val) s.fst s' →
                        Post (e.bindRes x (Res.vals [some v.val])) (s', s.snd)) →
            OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A (sharedReq ks L K T D a l ord) x
              Post O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.rule_store`** — `formal/Ern/ControlFlow/AcceptRules.lean`. Sortie de `#check @Ern.ControlFlow.rule_store` :

```text
@rule_store : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop} {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat}
  {rdy : Prop} {A Post : APred (obsInterface ks L K T D)} {x : Option Nat} {O : List Nat} {a : Env → Nat}
  {ls : Env → List Nat} {ord : Env → Option MemOrder} {w : Env → Nat → Nat},
  Stable (obsJudg ks L K T D Φ rely guar dom) A →
    (rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (storeReq ks L K T D a ls ord w)) →
      Guar (obsJudg ks L K T D Φ rely guar dom) c A (storeReq ks L K T D a ls ord w) →
        (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → ∀ (l : Nat), l ∈ ls e → Φ l (w e l)) →
          (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → ∀ (l : Nat), l ∈ ls e → SyncLeaf ks l → l ∈ O) →
            (∀ (e : Env) (s : (obsInterface ks L K T D).State),
                A e s →
                  ∀ (s' : RefState),
                    LStep ks L (Label.writeShared c (a e) (ls e) (ord e) WriteKind.store) s.fst s' →
                      Post e (s', storeSet ks (ls e) (w e) s.snd)) →
              OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A
                (storeReq ks L K T D a ls ord w) x Post O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.rule_readV`** — `formal/Ern/ControlFlow/AcceptRules.lean`. Sortie de `#check @Ern.ControlFlow.rule_readV` :

```text
@rule_readV : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop} {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat}
  {rdy : Prop} {A Post : APred (obsInterface ks L K T D)} {x : Option Nat} {O : List Nat} {a : Env → Nat}
  {ls : Env → List Nat},
  Stable (obsJudg ks L K T D Φ rely guar dom) A →
    (rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls)) →
      Guar (obsJudg ks L K T D Φ rely guar dom) c A (readReq ks L K T D a ls) →
        (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → ∀ (l : Nat), l ∈ ls e → ¬Observed ks l) →
          (∀ (e : Env) (s : (obsInterface ks L K T D).State),
              A e s →
                ∀ (s' : RefState),
                  LStep ks L (Label.kernel c (KernelOp.read (a e) (ls e))) s.fst s' →
                    Post (e.bindRes x (Res.vals (List.map s.snd (ls e)))) (s', s.snd)) →
            OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A (readReq ks L K T D a ls) x Post
              O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.rule_write`** — `formal/Ern/ControlFlow/AcceptRules.lean`. Sortie de `#check @Ern.ControlFlow.rule_write` :

```text
@rule_write : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop} {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat}
  {rdy : Prop} {A Post : APred (obsInterface ks L K T D)} {x : Option Nat} {O : List Nat} {a : Env → Nat}
  {ls : Env → List Nat} {w : Env → Nat → Nat},
  Stable (obsJudg ks L K T D Φ rely guar dom) A →
    (rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (writeReq ks L K T D a ls w)) →
      Guar (obsJudg ks L K T D Φ rely guar dom) c A (writeReq ks L K T D a ls w) →
        (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → ∀ (l : Nat), l ∈ ls e → Φ l (w e l)) →
          (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → ∀ (l : Nat), l ∈ ls e → SyncLeaf ks l → l ∈ O) →
            (∀ (e : Env) (s : (obsInterface ks L K T D).State),
                A e s →
                  ∀ (s' : RefState),
                    LStep ks L (Label.kernel c (KernelOp.write (a e) (ls e))) s.fst s' →
                      Post e (s', storeSet ks (ls e) (w e) s.snd)) →
              OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A (writeReq ks L K T D a ls w) x
                Post O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.rule_sharedStore`** — `formal/Ern/ControlFlow/AcceptRules.lean`. Sortie de `#check @Ern.ControlFlow.rule_sharedStore` :

```text
@rule_sharedStore : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop} {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat}
  {rdy : Prop} {A Post : APred (obsInterface ks L K T D)} {x : Option Nat} {O : List Nat} {a : Env → Nat}
  {ls : Env → List Nat} {w : Env → Nat → Nat},
  Stable (obsJudg ks L K T D Φ rely guar dom) A →
    (rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (wsReq ks L K T D a ls w)) →
      Guar (obsJudg ks L K T D Φ rely guar dom) c A (wsReq ks L K T D a ls w) →
        (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → ∀ (l : Nat), l ∈ ls e → Φ l (w e l)) →
          (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → ∀ (l : Nat), l ∈ ls e → SyncLeaf ks l → l ∈ O) →
            (∀ (e : Env) (s : (obsInterface ks L K T D).State),
                A e s →
                  ∀ (s' : RefState),
                    LStep ks L (Label.kernel c (KernelOp.writeShared (a e) (ls e))) s.fst s' →
                      Post e (s', storeSet ks (ls e) (w e) s.snd)) →
              OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A (wsReq ks L K T D a ls w) x
                Post O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.rule_rmw`** — `formal/Ern/ControlFlow/AcceptRules.lean`. Sortie de `#check @Ern.ControlFlow.rule_rmw` :

```text
@rule_rmw : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop} {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat}
  {rdy : Prop} {A Post : APred (obsInterface ks L K T D)} {x : Option Nat} {O : List Nat} {a l : Env → Nat}
  {ord : Env → MemOrder} {f : Env → Nat → Nat},
  Stable (obsJudg ks L K T D Φ rely guar dom) A →
    (rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (rmwReq ks L K T D a l ord f)) →
      Guar (obsJudg ks L K T D Φ rely guar dom) c A (rmwReq ks L K T D a l ord f) →
        (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → ∀ (v : Nat), Φ (l e) v → Φ (l e) (f e v)) →
          (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → SyncLeaf ks (l e) → l e ∈ O) →
            (∀ (e : Env) (s : (obsInterface ks L K T D).State),
                A e s →
                  ∀ (v : { v // K.Valid (K.tyOf (l e)) v }),
                    dom (EReq.rmw (a e) (l e) (ord e) (f e)) (v, ()) s →
                      ∀ (s' : RefState),
                        LStep ks L (Label.writeShared c (a e) [l e] (some (ord e)) (WriteKind.rmw v.val)) s.fst s' →
                          Post (e.bindRes x (Res.vals [some v.val, some (f e v.val)]))
                            (s', storeSet ks [l e] (fun x => f e v.val) s.snd)) →
              OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A (rmwReq ks L K T D a l ord f) x
                Post O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.rule_cas`** — `formal/Ern/ControlFlow/AcceptRules.lean`. Sortie de `#check @Ern.ControlFlow.rule_cas` :

```text
@rule_cas : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ : Nat → Nat → Prop} {rely guar : EState → EState → Prop} {dom : (r : EReq) → OObs ks K r → EState → Prop} {c : Nat}
  {rdy : Prop} {A Post : APred (obsInterface ks L K T D)} {x : Option Nat} {O : List Nat} {a l : Env → Nat}
  {su fa : Env → MemOrder} {ex rep : Env → Nat},
  Stable (obsJudg ks L K T D Φ rely guar dom) A →
    (rdy → Ready (obsJudg ks L K T D Φ rely guar dom) c A (casReq ks L K T D a l su fa ex rep)) →
      Guar (obsJudg ks L K T D Φ rely guar dom) c A (casReq ks L K T D a l su fa ex rep) →
        (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → Φ (l e) (rep e)) →
          (∀ (e : Env) (s : (obsInterface ks L K T D).State), A e s → SyncLeaf ks (l e) → l e ∈ O) →
            (∀ (e : Env) (s : (obsInterface ks L K T D).State),
                A e s →
                  ∀ (p : EObs ks K (EReq.cas (a e) (l e) (su e) (fa e) (ex e) (rep e))),
                    p.val.snd = true →
                      dom (EReq.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)) (p, ()) s →
                        ∀ (s' : RefState),
                          LStep ks L (eLabel (EReq.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)) c p) s.fst s' →
                            Post (e.bindRes x (Res.valStatus p.val.fst true))
                              (s', storeSet ks [l e] (fun x => rep e) s.snd)) →
              (∀ (e : Env) (s : (obsInterface ks L K T D).State),
                  A e s →
                    ∀ (p : EObs ks K (EReq.cas (a e) (l e) (su e) (fa e) (ex e) (rep e))),
                      p.val.snd = false →
                        dom (EReq.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)) (p, ()) s →
                          ∀ (s' : RefState),
                            LStep ks L (eLabel (EReq.cas (a e) (l e) (su e) (fa e) (ex e) (rep e)) c p) s.fst s' →
                              Post (e.bindRes x (Res.valStatus p.val.fst false)) (s', s.snd)) →
                OpPrem (obsJudg ks L K T D Φ rely guar dom) (obsResult ks L K T D) c rdy A
                  (casReq ks L K T D a l su fa ex rep) x Post O
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.witness_obs_transfer_stored`** — `formal/Ern/ControlFlow/ObsStoreWitnessesDomain.lean`. Sortie de `#check @Ern.ControlFlow.witness_obs_transfer_stored` :

```text
witness_obs_transfer_stored : OWS.runs OWS.T (OWS.progX OWS.T) 11 ∧
  (OWS.steps OWS.T (OWS.progX OWS.T) 11).length = 5 ∧
    (∃ x,
        (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4]? = some x ∧
          HXferReq kAtomic (gK ty0) x.req x.pre.fst x.post.fst ∧
            xferSource x.req x.pre.fst x.post.fst 7 = some 5 ∧
              StoredBy x.pre.fst.fst 5 1 ∧ x.pre.snd 5 = some 1 ∧ StoredRepr id kAtomic x.pre.fst.fst x.pre.snd) ∧
      StoredBy (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.fst.fst 7 1 ∧
        VDomO kAtomic (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.fst.fst 7 ∧
          (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.snd 7 = some 1 ∧
            ¬StoredAccess (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.fst.fst 5 ∧
              (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.snd 5 = none ∧
                StoredRepr id kAtomic (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.fst.fst
                  (OWS.fin OWS.T (OWS.progX OWS.T) 11).st.snd
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.witness_obs_sync_store`** — `formal/Ern/ControlFlow/ObsStoreWitnesses.lean`. Sortie de `#check @Ern.ControlFlow.witness_obs_sync_store` :

```text
witness_obs_sync_store : SyncLeaf kAtomic 3 ∧
  OWS.runs OWS.T (OWS.progE OWS.T) 7 0 ∧
    (∃ x,
        (OWS.steps OWS.T (OWS.progE OWS.T) 7 0)[1]? = some x ∧
          StoredBy x.post.fst.fst 3 1 ∧ ¬NoUncoveredObservedEffect kAtomic x.req x.pre.fst x.post.fst) ∧
      (∀ {E U V S : Type} (G : Graph E Nat U V S) (ρ : StepEvents E) (j v : Nat),
          Justified kAtomic (OWS.ini OWS.T (OWS.progE OWS.T)).st (OWS.steps OWS.T (OWS.progE OWS.T) 7 0) G ρ OW42.init0
              j 3 v →
            v = 0) ∧
        (∀ {E U V S : Type} (G : Graph E Nat U V S) (ρ : StepEvents E),
            Justified kAtomic (OWS.ini OWS.T (OWS.progE OWS.T)).st (OWS.steps OWS.T (OWS.progE OWS.T) 7 0) G ρ
              OW42.init0 2 3 0) ∧
          id 1 ≠ OW42.init0 3 ∧
            (OWS.fin OWS.T (OWS.progE OWS.T) 7 0).envAt 0 0 = some 0 ∧
              StoredAccess (OWS.fin OWS.T (OWS.progE OWS.T) 7 0).st.fst.fst 3 ∧
                ¬VDomO kAtomic (OWS.fin OWS.T (OWS.progE OWS.T) 7 0).st.fst.fst 3 ∧
                  (OWS.fin OWS.T (OWS.progE OWS.T) 7 0).st.snd 3 = none
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.AWC.witness_central_accepted`** — `formal/Ern/ControlFlow/AcceptWitnessCentral.lean`. Sortie de `#check @Ern.ControlFlow.AWC.witness_central_accepted` :

```text
AWC.witness_central_accepted : ∀ (PC : Nat → Nat → Prop),
  PC 1 3 →
    PC 2 3 →
      Accepted (fun x => AWC.J fun x x_1 => True) AWC.R False (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC
        (fun x => [Kont.finish]) (fun x x_1 x_2 => True) AWC.cfgA
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.witness_central_zero`** — `formal/Ern/ControlFlow/ObsWitnessCentral.lean`. Sortie de `#check @Ern.ControlFlow.witness_central_zero` :

```text
@witness_central_zero : ∀ {pm : ProviderMeta},
  OExecution (noRealFail (owI tyB OW42.T OW42.D)) (obsResult kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D)
      TrapPolicy.localStop atomicStatics OW42.V0 OW42.prog (OW42.tr 0) (OW42.fin 0) (GW42.G true 0).toGraph GW42.K ∧
    TypedObs (gK tyB) (OW42.steps 0) ∧
      (∃ x, (OW42.steps 0)[6]? = some x ∧ x.ctx = 2 ∧ x.req.syncAt x.obs.snd 3 = some 0) ∧
        SafeConcurrentTrace pm kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
            (GW42.G true 0).toGraph GW42.K OW42.dat0 ∧
          CorrQ1 (GW42.G true 0).toGraph (oprojLabels (OW42.tr 0)) GW42.K OW42.dat0 ∧
            CorrQ2 kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0)) (GW42.G true 0).toGraph GW42.K
                OW42.dat0 ∧
              CorrQ3 OW42.dat0 ∧
                CorrQ4 kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0)) GW42.K ∧
                  CtlAtomic kAtomic mutexLayout (OW42.σ 0) (oprojLabels (OW42.tr 0)) ∧
                    (∀ (a b : Fin 11), ¬(GW42.G true 0).toGraph.Race a b) ∧
                      ValueCorr kAtomic (List.map ObsRec.toE (OW42.steps 0)) (GW42.G true 0).toGraph GW42.K ∧
                        SyncCorr kAtomic OW42.st₀ (OW42.steps 0) (GW42.G true 0).toGraph GW42.K OW42.init0 ∧
                          List.map Move.ctx (OW42.sched 0) = List.map Move.ctx (OW42.sched 1) ∧
                            List.map ObsRec.ctx (OW42.steps 0) = List.map ObsRec.ctx (OW42.steps 1)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`Ern.ControlFlow.witness_central_one`** — `formal/Ern/ControlFlow/ObsWitnessCentral.lean`. Sortie de `#check @Ern.ControlFlow.witness_central_one` :

```text
@witness_central_one : ∀ {pm : ProviderMeta},
  OExecution (noRealFail (owI tyB OW42.T OW42.D)) (obsResult kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D)
      TrapPolicy.localStop atomicStatics OW42.V0 OW42.prog (OW42.tr 1) (OW42.fin 1) (GW42.G true 1).toGraph GW42.K ∧
    TypedObs (gK tyB) (OW42.steps 1) ∧
      (∃ x, (OW42.steps 1)[6]? = some x ∧ x.ctx = 2 ∧ x.req.syncAt x.obs.snd 3 = some 1) ∧
        (∀ (i : Nat), OW42.σ 1 i = GW42.σC i) ∧
          SafeConcurrentTrace pm kAtomic mutexLayout refOrders (OW42.σ 1) (oprojLabels (OW42.tr 1))
              (GW42.G true 1).toGraph GW42.K OW42.dat1 ∧
            (∀ (a b : Fin 11), ¬(GW42.G true 1).toGraph.Race a b) ∧
              ValueCorr kAtomic (List.map ObsRec.toE (OW42.steps 1)) (GW42.G true 1).toGraph GW42.K ∧
                ¬SyncCorr kAtomic OW42.st₀ (OW42.steps 1) (GW42.G true 1).toGraph GW42.K OW42.init0 ∧
                  ∀ (v : Nat),
                    Justified kAtomic OW42.st₀ (OW42.steps 1) (GW42.G true 1).toGraph GW42.K OW42.init0 6 3 v ↔ v = 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.


### A114 à A116 et A119 : ce que le nouvel énoncé étend, ce que l'ancien garde

| Ancien énoncé | Ce que le nouveau étend | Ce que l'ancien garde |
|---|---|---|
| A114, `vfix_read_hb` : le fixateur précède le lecteur, sous `VAccessed` | premier énoncé de `VCoherent` par `vcoherence_ext` : le fixateur peut être un `transfert`, un pas sans accès classé ; l'ordre vient du marqueur de perte (`EffectHandoff`), non d'une prémisse sur la paire | sa portée et ses prémisses, inchangées. Sur les traces sans invalidation ni début de validité, ses prémisses entraînent les nouvelles (`vaccessed_new`) ; il ne demande ni `EffectHandoff` ni `ValidityOnce`. Il reste le seul énoncé pour une trace où `VAccessed` tient et où `VEffectCorr` ne serait pas établie |
| A115, `vconflict_order` : un conflit ordonné par `hb` est dans l'ordre de la trace, sous `VAccessed` et `InvOrdered` | deuxième énoncé de `VCoherent` par `vcoherence_ext`, sans `InvOrdered` : l'ordre d'une paire dont un membre invalide n'est plus supposé | sa portée ; il reste applicable là où `InvOrdered` est donnée directement, y compris hors du fragment de `ValidityOnce` (un stockage qui commence avec un contenu qu'un autre contexte emploie) |
| A116, `vread_content_fix` : le contenu lu est celui du dernier fixateur | troisième énoncé de `VCoherent` par `vcoherence_ext` ; `vread_content_transfer` ajoute que, pour un dernier fixateur qui est un `transfert`, ce contenu est celui de la source avant le pas ; `lastFix_stays` exclut une invalidation intermédiaire | sa portée, inchangée |
| A119 (a) : `accepted_safe_sound`, soit `accepted_sound` sur l'instance sûre — aucun rejet pendant hors fin de contexte | `acceptedInv_sound` : même conclusion depuis une acceptation dont `compat` et `ends` ne valent que depuis un invariant. La livraison précédente n'habitait (a) avec `Ready` que par une configuration à un contexte (`AW.witness_accepted_solo`), et le témoin central n'était accepté que sans `Ready` (`AWC.witness_central_accepted`) ; il l'est maintenant avec `Ready` (A143) | son énoncé, inchangé ; l'analogue en est un corollaire par `AcceptedInv.accepted` et `domHyp_under` |
| A119 (b) : `accepted_transport` — toute exécution typée sous `DomHyp` et `EndsSafe` est une exécution de l'instance sûre | `acceptedInv_transport`, de même ; **habité à trois contextes** par `ACS.witness_central_runs`, pour les valeurs observées 0 et 1 | son énoncé, inchangé ; l'analogue en est un corollaire |
| A119 (c) : `accepted_safeSteps`, `accepted_safeConcurrentTrace` | `acceptedInv_safeSteps`, `acceptedInv_safeConcurrentTrace`, de même ; **habités** par le témoin central avec `Ready` (`ACS.witness_central_composed`, A145), les neuf prémisses de graphe déchargées par calcul | leurs énoncés, inchangés ; les analogues en sont des corollaires |
| A119 (d) : `accepted_vcoherence` — sous (c) et les prémisses de A114 à A116, `VCoherent` | `accepted_vcoherence_ext` : mêmes hypothèses d'acceptation et de composition, prémisses de contenu de A132 ; `ow_acceptedInv_vcoherence_ext` l'enchaîne depuis la variante | son énoncé, inchangé. **Ni l'ancien ni le nouveau n'a d'habitant avec un effet de contenu** : l'ancien n'avait que la chaîne vide ; le nouveau s'applique au témoin central et conclut sur zéro paire (A147) |


## 7. Inventaires

### Effets, classes et fin de validité par famille (A125)

« Établi » renvoie à un lemme ; « lu sur la définition » dit qu'aucun lemme par requête n'est
posé et que la ligne se lit sur `ObsRec.vClass` et sur l'effet de la référence.

| Famille | Effets sur une feuille non observée | Classe | Fin de validité | Lemmes | Ce qui n'a pas de lemme |
|---|---|---|---|---|---|
| lecture ordinaire O9 | lit les feuilles de la région qui sont dans le domaine | (a) | — | `accRead_read` (livraison précédente) ; `lstep_keeps` | — |
| `derive`, `split`, `pin`, `unpin`, `depend`, `join`, `readShared` | aucun attendu | — | — | `lstep_keeps` : les ingrédients du domaine sont gardés | « aucun effet » au sens de `FixesV` n'est pas un lemme |
| écriture ordinaire O10 | fixe les feuilles de la région | (a) | — | `accFix_write` (livraison précédente) ; `lstep_writes` | — |
| `writeShared` hérité O11 | fixe les feuilles non observées de la région | (a), sous l'acceptation de discipline | — | `accFix_writeShared` | hors acceptation de discipline, la référence ne classe pas le pas |
| `store` concurrent | fixe les feuilles non `Atomic` non observées de la région | (a) | — | `accFix_store` | — |
| RMW, comparaison-échange | aucun attendu : leur unité est `Atomic`, donc observée | — | — | — | lu sur la définition |
| **`transfer` O4** | **fixe les feuilles de la destination ; lit et invalide les feuilles de la source qui sont dans le domaine** | **(b)** | **non : la place de la source reste utilisable** | `transfer_fixesV`, `transfer_readsVO`, `transfer_invalidatesV`, `transfer_reads_invalidates`, `transfer_vMode`, `transfer_content`, `classify_realized`, `transfer_cap` | — |
| stockage d'autorité O8 | fixe la cible | (b) | — | `store_target`, `store_cap`, `classify_realized` | qu'il n'invalide aucune feuille et ne touche que sa cible |
| `issue` | fixe la destination | (b) | — | `lstep_target_init`, `issue_cap`, `classify_realized` | idem |
| `spawn` par valeur | — | (b) | — | — | non traité |
| fin d'usage | invalide les feuilles de la place | (d) : `LeavesV` | non : la place reste utilisable | `endUse_cap`, `endUse_init_fwd` | la classe est lue sur la définition |
| `release`, `reset`, `deriveSync`, `newMutex`, `acquire`, `unlock`, `resetLock`, `newArena` | aucune feuille n'entre dans le domaine ; une invalidation est possible | (d) ou (c) selon que la place reste utilisable | selon le pas | `lstep_loses`, `lstep_noEntry` | la classe et la fin de validité par requête |
| sortie de cadre, fin de contexte, `free` | invalide les feuilles des places qui cessent d'être utilisables | (c) | oui | `lstep_loses`, `lstep_noEntry` | la classe par requête ; témoin : pas 5 du témoin de transfert |
| entrée de cadre, allocation, création de contexte | aucun effet de contenu attendu : places nouvelles non initialisées | — | début de validité sans contenu | `fresh_holderInit` (pour `HolderInit` seulement) | les effets ; aucun théorème n'emploie L1 |

Effets mesurés sur le témoin de transfert (évaluation hors dépôt des prédicats décidables, sur
les feuilles de rang inférieur à 9 ; ce n'est pas un théorème) :

| Pas | Contexte | Requête | Feuille | Fixe | Lit | Invalide | Classe |
|---|---|---|---|---|---|---|---|
| 0 | 0 | écriture O10 | 4 | oui | | | (a) |
| 3 | 0 | `transfer 5 7` | 5 | | oui | oui, sans fin de validité | (b) |
| 3 | 0 | `transfer 5 7` | 7 | oui | | | (b) |
| 4 | 0 | lecture O9 | 7 | | oui | | (a) |
| 5 | 0 | sortie de cadre | 7 | | | oui, fin de validité | (c) |
| 12 | 2 | `transfer 4 5` | 4 | | oui | oui, sans fin de validité | (b) |
| 12 | 2 | `transfer 4 5` | 5 | oui | | | (b) |
| 16 | 1 | lecture O9 | 5 | | oui | | (a) |

Aucun effet de classe (d), aucun début de validité avec contenu. Le témoin central n'a aucun
effet de contenu : c'est un conjoint de `ACS.witness_central_vcoherent`.

### « Le marqueur est-il le pas ? » par effet (A128, A130)

| Effet du membre précoce | Le pas peut-il être son propre marqueur ? | Fondement |
|---|---|---|
| accès classé d'une lecture O9, d'une écriture O10, d'un `writeShared`, d'un `readShared`, d'un `store`, d'un RMW, d'une comparaison-échange | **non**, sur une trace encapsulée depuis l'état initial ; lu sur la référence, **non énoncé ici** | ces étiquettes sont inertes (`Label.Inert`) ; un pas inerte garde les autorités, les places, les contextes et les registres (`inert_effect`), donc toute capacité (`cap_same`) : c'est la preuve de `local_loss_inert`, non son énoncé. Or le marqueur est un pas à la fin duquel la capacité du contexte précoce a baissé. **Aucun théorème de cette livraison n'énonce que le marqueur diffère du pas** |
| `transfer` (b) | **non exclu, non rencontré** | l'étiquette n'est pas inerte ; aucun lemme n'établit que le pas garde la capacité de son contexte |
| stockage d'autorité O8, `issue` (b) | **non exclu, non rencontré** | idem ; aucun témoin |
| `spawn` par valeur (b) | oui par construction : le pas cède l'autorité | hors du fragment ; la cession par création est ordonnée par K3 |
| fin d'usage (d) | non exclu, non rencontré | l'étiquette n'est pas inerte |
| fin de validité (c) | sans objet | `ValidityOnce.ends` : aucun pas ne touche la feuille après, donc aucune paire dont ce pas est le membre précoce |

Paires du témoin de transfert dans le champ de `EffectHandoff`, et leur marqueur (évaluation
hors dépôt de `FirstCompatible` ; la prémisse elle-même est établie par
`effectHandoff_of_check`) :

| Pas précoce | Pas tardif | Feuille | Mode employé par le pas tardif | Marqueur | Le marqueur est-il le pas ? |
|---|---|---|---|---|---|
| 0, écriture O10, contexte 0 | 12, `transfer`, contexte 2 | 4 | `Modify` | 11, création du contexte 2 | non |
| 3, `transfer`, contexte 0 | 12, `transfer`, contexte 2 | 5 | `Modify` | 11, création du contexte 2 | non |
| 3, `transfer`, contexte 0 | 16, lecture O9, contexte 1 | 5 | `Observe` | 11, création du contexte 2 | non |
| 12, `transfer`, contexte 2 | 16, lecture O9, contexte 1 | 5 | `Observe` | 13, restitution de l'autorité 4 | non |

Les trois premières paires ont pour marqueur une création de contexte, que K3 ordonne par
ailleurs ; la quatrième est la seule dont le marqueur est une cession que `Corresponds` ne force
pas, et c'est elle que le jumeau A136 désordonne.

### `HolderInit` par famille (A121)

| Famille | Préservé ? | Lemme | Hypothèse |
|---|---|---|---|
| état initial | vrai | `boot_holderInit` | aucune : pas d'autorité dérivée (S1 §47) |
| familles `keeps`, `loses`, `writes` de `domFam` : tout sauf entrée de cadre, allocation, créations de contexte, `transfer` | oui | `lstep_holderInit` | cadres globalement uniques (C3) |
| stockage d'autorité O8, `issue` (dans `loses`) | oui : la cible est une feuille, `Init` après le pas | `lstep_target_init`, `store_target`, dans `lstep_holderInit` | idem |
| fin d'usage (dans `loses`) | oui : les autorités tenues dans la place sont restituées | `endUse_init_fwd`, `lstep_init_fwd` | idem |
| entrée de cadre, allocation, création de contexte sans valeur | oui : places nouvelles, aucune autorité donnée à une feuille | `fresh_holderInit` (`push_holderInit`, `holderInit_of_append`) | aucune |
| `transfer` | oui | `transfer_holderInit` | état bien formé (C20) |
| `spawn` par valeur | non traité | — | — |

### Faits de E34 et condition de stabilité (A138)

| Fait | Dénotation | Condition de stabilité sous `RelyOf c` (`SFact.Supported`) | Lemme |
|---|---|---|---|
| fait de `Fact` | celle de la livraison précédente | le fait ne lit que l'environnement (`isLocal`) | `SState.inv_rely` |
| `held a c'` | `a` est active et tenue par le cadre courant de `c'` | `c' = c` | `Held.guar` |
| `exer a m l` | le mode effectif de `a` sur `l` permet `m` | `held a c` est dans l'état d'analyse | `exer_guar` |
| `init l` | `l` est `Init` | `held a c` et `exer a m l` sont dans l'état d'analyse, pour un `a` et un `m` | `init_guar` |
| `usable l`, `anchors l` | `l` appartient à une place utilisable ; les ancres des places qui la contiennent sont valides | comme `init l` ; non transportés : rétablis dans le successeur depuis l'invariant | `leafOfUsable_of_eff`, `depsValid_of_usable` |
| `quiet` | le registre des entrées de synchronisation est vide | aucune : la garantie laisse les registres tels quels | clause `reg` de `GuarOf` |

Toutes ces stabilités valent depuis un état de l'invariant du noyau. Fait instable :
`exer 2 Observe 3` dans un état d'analyse du contexte 1 (`ACS.witness_unstable_exer`).

### Formes de requête, garantie et `Ready` (A139, A140)

| Forme | Garantie | Clause source | `Ready` depuis les faits | Faits | Prémisses gardées |
|---|---|---|---|---|---|
| lecture ordinaire | `guar_read` | S1 §66 | `ready_read_facts` | `held a c`, `quiet`, et par feuille `exer a Observe l`, `init l` | contrat de lecture ; une observation admissible |
| `readShared` | `guar_readShared` | C37 | `ready_readShared_facts` | `held a c`, `quiet`, `exer a Observe l`, `init l` | une observation admissible |
| `store` | `guar_store` | C39 ; S1 §68 | `ready_store_facts` | `held a c`, `quiet`, et par feuille `exer a Observe l` | une observation admissible |
| fin de contexte | `guar_terminate`, depuis l'invariant | C7 | non dérivée par le jugement | — | `EndsSafe` reste une prémisse |
| écriture ordinaire | `guar_write` | S1 §67 | non posé | — | — |
| `writeShared` hérité | `guar_sharedWrite` | S1 §68 | non posé | — | — |
| RMW | `guar_store` | C39 | non posé | — | — |
| comparaison-échange | `guar_cas` | C39 | non posé | — | — |
| `transfer`, restitution, O8, `issue` | non tenté | — | non tenté | — | — |

### Prémisses de A145 et ce qui décharge chacune sur le témoin central

| Prémisse | Ce qui la décharge |
|---|---|
| l'exécution et son graphe (`OExecution`, d'où `Corresponds`) | `ACS.central_exec` : `owExec`, avec l'ordonnancement et la cohérence des événements calculés |
| découpage de la trace en préfixe de création et exécution des corps | `ACS.tr_split`, `ACS.sched_split` |
| préfixe de création légal (`SafeSteps` de ses quatre pas) | `ACS.creations_safeSteps` : vérifié pas à pas ; le jugement ne dérive aucune création |
| la configuration après les créations est atteinte par le préfixe | `owPreExec`, depuis `AWC.creations_ok` |
| acceptation avec `Ready` | `ACS.witness_central_acceptedInv` (A143) |
| `DomHyp` | `domHyp_of_recs`, depuis `ACS.rest_recs` : les pas enregistrés observent des valeurs valides et lisent des contenus valides |
| `EndsSafe` | `ACS.rest_endsSafe` : l'exécution des corps n'a aucune fin de contexte |
| `OrderLegal` | `orderLegal_of_check`, calcul sur le graphe |
| `StepOrders` | `stepOrders_of_check`, calcul sur le graphe |
| `UnitLeaf` | `unitLeaf_of_check`, calcul sur le graphe |
| `ConfinedExcl` | `confinedExcl_of_check`, calcul sur la trace |
| `ConfinedHandoff` | `confinedHandoff_of_check`, calcul sur le graphe |
| **`SyncOrdered`** | `syncOrdered_of_check`, **calcul sur le graphe** ; non déduite de l'acceptation |
| `HandoffOrdered` | `handoffOrdered_of_check`, calcul sur le graphe |
| `LifetimeOrdered` | calcul sur le graphe, trois conjoints |
| `LockEdge` | `lockEdge_none` : aucun pas de verrou |
| pour C52 (`no_race`) : `DDSound`, `StaticsOK`, état initial | `testKS_dd`, `atomicStatics_ok`, par définition |
| pour C52 : `CorrQ1`, `CorrQ2`, `CorrQ3` | calcul sur le graphe (`corrQ2_of_check`) |
| pour C52 : `CtlAtomic` | `ACS.central_ctl`, par `ctlAtomic_of_check` |
| `PC 1 3`, `PC 2 3` | hypothèses de l'énoncé ; consommées par le champ `body` de l'acceptation seulement |


## 8. Indépendance des lots

Par la fermeture transitive des lignes `import` des dix-huit modules. Règle de la demande : les
lots 11 et 12 n'importent aucun module du lot 13, et le lot 13 aucun module des lots 11 et 12,
directement ou transitivement ; seul l'assemblage importe les deux. **Violations : aucune.**

| Lot | Module | Lignes `import` |
|---|---|---|
| 11 | `ObsStoreHolder` | `Ern.ControlFlow.ObsStoreRepr`, `Ern.ControlFlow.ObsStoreFresh`, `Ern.ControlFlow.Boot` |
| 11 | `ObsStoreHolderWitnesses` | `Ern.ControlFlow.ObsStoreHolder`, `Ern.ControlFlow.ObsStoreWitnessesDomain`, `Ern.ControlFlow.VCoherence` |
| 12 | `VEffects` | `Ern.ControlFlow.VCoherence`, `Ern.ControlFlow.ObsStoreHolder` |
| 12 | `VCoherenceExt` | `Ern.ControlFlow.SafeCoherence`, `Ern.ControlFlow.VEffects` |
| 12 | `VValidity` | `Ern.ControlFlow.VCoherenceExt` |
| 12 | `VEffectsCheck` | `Ern.ControlFlow.VValidity`, `Ern.ConcurrencyModel.WitnessSafeExec` |
| 12 | `VTransferWitness` | `Ern.ControlFlow.VEffectsCheck`, `Ern.ControlFlow.ObsWitnessCentral` |
| 12 | `VTransferWitnessOrder` | `Ern.ControlFlow.VTransferWitness` |
| 13 | `AcceptFacts` | `Ern.ControlFlow.AcceptSafe`, `Ern.ConcurrencyModel.LocalLoss` |
| 13 | `AcceptGuar` | `Ern.ControlFlow.AcceptFacts` |
| 13 | `AcceptReady` | `Ern.ControlFlow.AcceptGuar` |
| 13 | `AcceptInv` | `Ern.ControlFlow.SafeTransport`, `Ern.ControlFlow.AcceptReady` |
| 13 | `AcceptStoreLimit` | `Ern.ControlFlow.AcceptReady` |
| 13 | `AcceptCentralSafe` | `Ern.ControlFlow.AcceptInv`, `Ern.ControlFlow.AcceptWitnessCentral`, `Ern.ControlFlow.SafeTransportWitnesses` |
| 13 | `AcceptCentralChecks` | `Ern.ControlFlow.AcceptCentralSafe` |
| 13 | `AcceptNoUncovered` | `Ern.ControlFlow.AcceptCentralChecks`, `Ern.ControlFlow.ObsStoreObserved` |
| 13 | `AcceptCentralCompose` | `Ern.ControlFlow.AcceptCentralChecks`, `Ern.ControlFlow.SafeComposeWitnesses` |
| assemblage | `AcceptTransferWitness` | `Ern.ControlFlow.AcceptCentralCompose`, `Ern.ControlFlow.AcceptStoreLimit`, `Ern.ControlFlow.VTransferWitnessOrder` |

| Lot | Lots dont il importe un module, transitivement | Modules nouveaux importés, transitivement |
|---|---|---|
| 11 | — | — |
| 12 | 11 | `ObsStoreHolder` |
| 13 | — | — |
| assemblage | 11, 12, 13 | `AcceptCentralChecks`, `AcceptCentralCompose`, `AcceptCentralSafe`, `AcceptFacts`, `AcceptGuar`, `AcceptInv`, `AcceptReady`, `AcceptStoreLimit`, `ObsStoreHolder`, `VCoherenceExt`, `VEffects`, `VEffectsCheck`, `VTransferWitness`, `VTransferWitnessOrder`, `VValidity` |

Le lot 12 importe le lot 11 (`VEffects` importe `ObsStoreHolder`, pour la bonne formation sous
`transfer`) : la demande ne l'interdit pas. Le module `AcceptStoreLimit`, qui porte le lemme de
limite de A147, est dans le lot 13 : il n'importe que `AcceptReady`.


## 9. Témoins

Pour chaque module de témoins : ce que le témoin exécute, les théorèmes génériques qu'il
applique, puis sa source complète. Les énoncés élaborés et les axiomes de chaque théorème de
témoin sont dans les sections 5 et 15. Chaque témoin part de l'état initial de S1 §47 ; les
états construits à la main sont dits tels, avec le fait qu'aucune exécution ne les atteint.

### Lot 11 — `ObsStoreHolderWitnesses`

Trois exécutions sur l'instance à feuilles observées, base `OWS`.

| Témoin | Exécution | Contextes | Théorèmes appliqués | Ce qui est calculé |
|---|---|---|---|---|
| `witness_transfer_stored_applied` | celle de `witness_obs_transfer_stored` : O8 dans la feuille 5, puis `transfer 5 7` | 1 | `ochain_storedInv`, `stored_follows_source` | la réussite de l'exécution, `DomReqO` et `SharedWriteFreeO` de chaque requête, la source du transfert, la feuille détentrice avant le pas, le domaine après |
| `witness_transfer_stored_contexts` | le contexte 0 stocke l'autorité 1 dans la feuille 5 et crée le contexte 1 ; **le contexte 1 transfère** la feuille 5 vers la feuille 7 de son cadre | 2 | `ochain_storedInv`, `stored_follows_source` | idem |
| `witness_transfer_needs_hxfer` | la feuille `Atomic` 1, observée, détient l'autorité 1 ; son `transfer` vers la feuille locale 7 réussit | 1 | `ochain_storedInv` sur le préfixe, jusqu'à l'état du pas | la réussite du pas, l'échec de `DomReqO`, l'absence de contenu en 7 |

Le deuxième est l'habitant non trivial des hypothèses du lot 11 : `HolderInit`, `StoredRepr` et
`StoredUnique` y portent sur une feuille détentrice réelle, dans une exécution de deux
contextes, et le pas qui la déplace est celui du second contexte. Le troisième est le témoin de
nécessité de `HXfer` (A123).

#### `formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean`

```lean
import Ern.ControlFlow.ObsStoreHolder
import Ern.ControlFlow.ObsStoreWitnessesDomain
import Ern.ControlFlow.VCoherence

/-!
# Witnesses of the passive representation under a transfer

Exploratory formalization of the design text of the evaluation model, section B1.4.3 (P09), with
Spec 1 §63 and §65. The design text is not normative; the frozen specifications prevail.

Executable witnesses on the statics of `kAtomic`:

* `witness_transfer_stored_applied`: on the run of `witness_obs_transfer_stored`, the four
  invariants hold before and after the transfer by `ochain_storedInv`, and the stored authority
  follows its leaf by `stored_follows_source`: the conclusions are obtained from the theorems,
  not computed on the last state;
* `witness_transfer_stored_contexts`: the same transfer by a second context, which receives the
  authority over the leaf that holds the stored authority; the four invariants hold before and
  after the steps of both contexts by `ochain_storedInv`;
* `witness_transfer_needs_hxfer`: a transfer from an observed leaf that holds a stored authority
  into a leaf that is not observed. The premise `HXfer` fails, every other premise of
  `step_storedRepr_transfer` holds, and the passive representation fails after the step.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- A prefix of a chain of steps is a chain of steps from the same state. -/
theorem ochain_take {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts}
    {D : DeferredV} {st : EState} {xs : List (ObsRec ks K)} (h : OChain L T D st xs) :
    ∀ n, OChain L T D st (xs.take n) := by
  induction h with
  | nil => intro n; rw [List.take_nil]; exact .nil
  | @cons y ys hs _ ih =>
    intro n
    cases n with
    | zero => exact .nil
    | succ m => exact .cons hs (ih m)

namespace OWS

/-- The operation steps of a run the executor follows form a chain from the first state. -/
theorem run_chain {p : Prog (owI ty0 T D)} {n : Nat} (hok : runs T p n) :
    OChain mutexLayout T D (ini T p).st (steps T p n) :=
  obsRecs_chain (owPreExec hok)

/-- The first state satisfies the kernel invariant of the reference (C20). -/
theorem ini_kInvCA (p : Prog (owI ty0 T D)) : KInvCA (ini T p).st.1.1 :=
  (init_inv (k := kAtomic.toK) (testKS_dd _ _ _) atomicStatics_ok mutexLayout).1

/-- The first state satisfies the four invariants: it has no derived authority (Spec 1 §47). -/
theorem ini_storedInv (p : Prog (owI ty0 T D)) : StoredInv id kAtomic (ini T p).st := by
  have hno : ∀ l a, ¬ StoredBy (bootSC atomicStatics) l a := fun l a hs => by
    obtain ⟨y, hy, -, ho, -⟩ := storedBy_iff.1 hs
    exact ho (boot_no_derived atomicStatics hy)
  exact ⟨v0_vinvO, fun l a hs _ => absurd hs (hno l a), fun l a _ ha _ => absurd ha (hno l a),
    boot_holderInit atomicStatics⟩

/-- `derive` of the authority 1 over leaf 2 and O8 `store` of it into the leaf `src`; `derive`
of the authority 2 over `src`; in a frame that receives the authority 2, with one local leaf of
identity 7, `transfer` of `src` into the local. -/
def progY (T : TypeContracts) (src : Nat) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 src) ()),
    owOp ty0 T D (.kernel (.derive 0 [src] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [2] [(none, 0)]) (), rfl⟩) .trap
      (owOp ty0 T D (.kernel (.transfer src 7) ()))]

/-- The body of a created context: in a frame that receives the authority 2, with one local leaf
of identity 7, `transfer` of leaf 5 into the local. -/
def bodyZ (T : TypeContracts) : Prog (owI ty0 T D) :=
  .frame (fun _ => ⟨.kernel (.enter [2] [(none, 0)]) (), rfl⟩) .trap
    (owOp ty0 T D (.kernel (.transfer 5 7) ()))

/-- `derive` of the authority 1 over leaf 2 and O8 `store` of it into leaf 5; `derive` of the
authority 2 over leaf 5; creation of context 1, which receives the authority 2 and runs
`bodyZ`. -/
def progZ (T : TypeContracts) : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.derive 0 [2] .modify) ()),
    owOp ty0 T D (.kernel (.store 1 5) ()),
    owOp ty0 T D (.kernel (.derive 0 [5] .modify) ()),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap (bodyZ T) (some 0)]

/-- Ten moves of context 0, then two moves of context 1. -/
def schZ (T : TypeContracts) : List (Move (owI ty0 T D)) :=
  (List.replicate 10 0 ++ List.replicate 2 1).map fun c =>
    owMv ty0 T D c (fun _ => 1) (fun _ => 1)

/-- The operation steps of the run of `progZ`. -/
abbrev stepsZ (T : TypeContracts) : List (ObsRec kAtomic (rawK (gK ty0))) :=
  owSteps ty0 T D OW42.V0 (progZ T) (schZ T) .localStop

end OWS

set_option maxHeartbeats 4000000 in
/-- **Witness: the transfer of a leaf that holds a stored authority, by the theorems** (Spec 1
§63; B1.4.3, P09). It is the run of `witness_obs_transfer_stored`. Its requests satisfy `DomReqO`
and `SharedWriteFreeO`, so the four invariants hold before and after the transfer
(`ochain_storedInv`), from the first state. The transfer moves the content of leaf 5 into leaf 7
and leaf 5 holds the stored authority 1: after the step, leaf 7 holds it with the content
`rep 1`, and leaf 5 neither holds it nor is in the domain (`stored_follows_source`). Only the
premises are computed on the run. -/
theorem witness_transfer_stored_applied :
    OWS.runs OWS.T (OWS.progX OWS.T) 11 ∧
    ∃ x, (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4]? = some x ∧
      xferSource x.req x.pre.1 x.post.1 7 = some 5 ∧ StoredBy x.pre.1.1 5 1 ∧
      StoredInv id kAtomic x.pre ∧ StoredInv id kAtomic x.post ∧
      StoredBy x.post.1.1 7 1 ∧ x.post.2 7 = some 1 ∧ ¬ StoredBy x.post.1.1 5 1 ∧
      ¬ VDomO kAtomic x.post.1.1 5 := by
  have hok : OWS.runs OWS.T (OWS.progX OWS.T) 11 := by decide +kernel
  have hch := OWS.run_chain hok
  have hreq : ∀ x ∈ OWS.steps OWS.T (OWS.progX OWS.T) 11,
      DomReqO kAtomic (gK ty0) x.req x.pre.1.1 ∧ SharedWriteFreeO x.req x.pre.1.1 := by
    decide +kernel
  have hx : (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4]? =
      some (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hm := List.mem_of_getElem? hx
  obtain ⟨⟨hk, hpre⟩, -, hpost⟩ := ochain_storedInv (testKS_dd _ _ _) hch hreq
    (OWS.ini_kInvCA _) (OWS.ini_storedInv _) _ hm
  have hs : xferSource (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4].req
      (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4].pre.1
      (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4].post.1 7 = some 5 := by decide +kernel
  have hb : StoredBy (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4].pre.1.1 5 1 := by decide +kernel
  have hd : VDomO kAtomic (OWS.steps OWS.T (OWS.progX OWS.T) 11)[4].post.1.1 7 := by
    decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := stored_follows_source (hch.step_at hx) hk.1.1 (hreq _ hm).1
    hpre.2.2.2 hpre.2.1 hb hs
  exact ⟨hok, _, hx, hs, hb, hpre, hpost, h1, h2 hd, h3, h4⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: a context stores an authority into a leaf, another context transfers the leaf**
(Spec 1 §63, §65; B1.4.3, P09; C4). Context 0 stores the authority 1 into leaf 5 and creates
context 1 with the authority over leaf 5; context 1 transfers leaf 5 into a local leaf. The
requests of the six steps satisfy `DomReqO` and `SharedWriteFreeO`, so the four invariants hold
before and after each of them (`ochain_storedInv`), from the first state. Before the transfer of
context 1, leaf 5 holds the stored authority 1: `HolderInit` bears on it. After it, leaf 7 holds
the stored authority with the content `rep 1`, and leaf 5 neither holds it nor is in the domain
(`stored_follows_source`). Only the premises are computed on the run. -/
theorem witness_transfer_stored_contexts :
    owOk ty0 OWS.T OWS.D OW42.V0 (OWS.progZ OWS.T) (OWS.schZ OWS.T) .localStop = true ∧
    (∃ y, (OWS.stepsZ OWS.T)[1]? = some y ∧ y.ctx = 0 ∧ StoredBy y.post.1.1 5 1 ∧
      StoredInv id kAtomic y.post) ∧
    ∃ x, (OWS.stepsZ OWS.T)[5]? = some x ∧ x.ctx = 1 ∧
      xferSource x.req x.pre.1 x.post.1 7 = some 5 ∧ StoredBy x.pre.1.1 5 1 ∧
      StoredInv id kAtomic x.pre ∧ StoredInv id kAtomic x.post ∧
      StoredBy x.post.1.1 7 1 ∧ x.post.2 7 = some 1 ∧ ¬ StoredBy x.post.1.1 5 1 ∧
      ¬ VDomO kAtomic x.post.1.1 5 := by
  have hok :
      owOk ty0 OWS.T OWS.D OW42.V0 (OWS.progZ OWS.T) (OWS.schZ OWS.T) .localStop = true := by
    decide +kernel
  have hch : OChain mutexLayout OWS.T OWS.D (OWS.ini OWS.T (OWS.progZ OWS.T)).st
      (OWS.stepsZ OWS.T) := obsRecs_chain (owPreExec hok)
  have hreq : ∀ x ∈ OWS.stepsZ OWS.T,
      DomReqO kAtomic (gK ty0) x.req x.pre.1.1 ∧ SharedWriteFreeO x.req x.pre.1.1 := by
    decide +kernel
  have hinv := ochain_storedInv (testKS_dd _ _ _) hch hreq (OWS.ini_kInvCA _)
    (OWS.ini_storedInv _)
  have hy : (OWS.stepsZ OWS.T)[1]? = some (OWS.stepsZ OWS.T)[1] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hx : (OWS.stepsZ OWS.T)[5]? = some (OWS.stepsZ OWS.T)[5] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hm := List.mem_of_getElem? hx
  obtain ⟨⟨hk, hpre⟩, -, hpost⟩ := hinv _ hm
  have hs : xferSource (OWS.stepsZ OWS.T)[5].req (OWS.stepsZ OWS.T)[5].pre.1
      (OWS.stepsZ OWS.T)[5].post.1 7 = some 5 := by decide +kernel
  have hb : StoredBy (OWS.stepsZ OWS.T)[5].pre.1.1 5 1 := by decide +kernel
  have hd : VDomO kAtomic (OWS.stepsZ OWS.T)[5].post.1.1 7 := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := stored_follows_source (hch.step_at hx) hk.1.1 (hreq _ hm).1
    hpre.2.2.2 hpre.2.1 hb hs
  exact ⟨hok, ⟨_, hy, by decide +kernel, by decide +kernel,
      (hinv _ (List.mem_of_getElem? hy)).2.2⟩,
    _, hx, by decide +kernel, hs, hb, hpre, hpost, h1, h2 hd, h3, h4⟩

set_option maxHeartbeats 4000000 in
/-- **Witness: the premise `HXfer` is needed for the passive representation under a transfer**
(Spec 1 §63; B1.4.3, P09; B1.4.5). The `Atomic` leaf 1 holds the stored authority 1; it is
observed, so it is not in the domain of the store. Its `transfer` into the local leaf 7, which is
not observed, is a successful step from a state reached from the initial state. Before it, the
state is well formed, the four invariants hold, and `HXfer` fails. After it, leaf 7 holds the
stored authority 1 and is in the domain, and the store has no content for it: the passive
representation fails. -/
theorem witness_transfer_needs_hxfer :
    OWS.runs OWS.T (OWS.progY OWS.T 1) 11 ∧
    ∃ x, (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4]? = some x ∧
      ObsStep kAtomic mutexLayout (rawK (gK ty0)) OWS.T OWS.D x.req x.ctx x.obs x.pre x.post ∧
      xferSource x.req x.pre.1 x.post.1 7 = some 1 ∧ ConcurrentWF x.pre.1.1 ∧
      StoredInv id kAtomic x.pre ∧ ¬ DomReqO kAtomic (gK ty0) x.req x.pre.1.1 ∧
      StoredBy x.post.1.1 7 1 ∧ VDomO kAtomic x.post.1.1 7 ∧ x.post.2 7 = none ∧
      ¬ StoredRepr id kAtomic x.post.1.1 x.post.2 := by
  have hok : OWS.runs OWS.T (OWS.progY OWS.T 1) 11 := by decide +kernel
  have hch := OWS.run_chain hok
  have hx : (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4]? =
      some (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have hreq : ∀ x ∈ (OWS.steps OWS.T (OWS.progY OWS.T 1) 11).take 4,
      DomReqO kAtomic (gK ty0) x.req x.pre.1.1 ∧ SharedWriteFreeO x.req x.pre.1.1 := by
    decide +kernel
  have hb : StoredBy (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4].post.1.1 7 1 := by
    decide +kernel
  have hd : VDomO kAtomic (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4].post.1.1 7 := by
    decide +kernel
  have hv : (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4].post.2 7 = none := by decide +kernel
  have h3 : (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[3]? =
      some (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[3] :=
    List.getElem?_eq_getElem (by decide +kernel)
  have h3m : (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[3] ∈
      (OWS.steps OWS.T (OWS.progY OWS.T 1) 11).take 4 :=
    List.mem_of_getElem? (l := (OWS.steps OWS.T (OWS.progY OWS.T 1) 11).take 4) (i := 3)
      (by rw [List.getElem?_take]; simp only [Nat.lt_succ_self, ↓reduceIte]; exact h3)
  obtain ⟨-, hk, hpre⟩ := ochain_storedInv (testKS_dd _ _ _) (ochain_take hch 4) hreq
    (OWS.ini_kInvCA _) (OWS.ini_storedInv _) _ h3m
  have e : (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4].pre =
      (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[3].post := hch.adjacent 3 _ _ h3 hx
  refine ⟨hok, _, hx, hch.step_at hx, by decide +kernel, e ▸ hk.1.1, e ▸ hpre,
    by decide +kernel, hb, hd, hv, fun hrep => ?_⟩
  have := hrep 7 1 hb hd
  rw [hv] at this
  cases this

end Ern.ControlFlow
```


### Lot 12 — `VTransferWitness`, `VTransferWitnessOrder`

Une exécution de trois contextes, base `XW`, dix-sept pas, et deux graphes sur les mêmes
événements, qui ne diffèrent que par l'arête `rf` de la lecture `acquire` du contexte 1.

- Contexte 0 : écrit 9 dans la feuille `Confined` 4 (pas 0) ; dans un cadre, vide la feuille 5
  par un `transfer` vers la feuille locale 7 (pas 3), lit la feuille 7 (pas 4), sort du cadre
  (pas 5) ; dérive les autorités ; crée les contextes 1 (pas 10) et 2 (pas 11).
- Contexte 2 : `transfer 4 5` (pas 12), restitue son autorité 4 (pas 13), écrit l'unité `Atomic`
  de la feuille 1 en `release` (pas 14).
- Contexte 1 : lit cette unité en `acquire` (pas 15), puis lit la feuille 5 (pas 16).

L'autorité 3 couvre les feuilles 4 et 5 en `Modify` et va au contexte 1 ; l'autorité 4 en est
dérivée et va au contexte 2.

| Témoin | Graphe | Théorèmes appliqués | Ce qui est calculé |
|---|---|---|---|
| `witness_transfer_read` | la lecture `acquire` lit l'écriture `release` du contexte 2 | `vcoherence_ext` ; `vread_content_transfer` ; `classified_end_hb`, `classified_end_lt` ; `encap_rights` ; `vframe_obsD` ; par `XW.safe` les vérificateurs de `SafeConcurrentTrace` ; par `XW.effectCorr`, `XW.validityOnce`, `XW.validityCorr`, `XW.effectHandoff` les vérificateurs de `VEffectsCheck` | l'exécution, la cohérence des événements, les prémisses nommées par leurs vérificateurs, les effets des pas 0, 4, 5, 12 et 16, le dernier fixateur |
| `witness_transfer_unordered` | la lecture `acquire` lit l'écriture initiale, de même valeur | `noAccess_realized` ; la contraposée de `vcoherence_ext` n'est pas employée : `¬ VCoherent` vient de `¬ StepPrec 12 16`, calculé sur le graphe | les mêmes, plus l'absence de `hb` entre les événements 15 et 19 |

Les prémisses d'ordre sont établies par calcul sur le graphe (`effectHandoff_of_check`,
`validityCorr_of_check`), non supposées. `EffectHandoff` y porte sur quatre paires réelles
(section 7).

#### `formal/Ern/ControlFlow/VTransferWitness.lean`

```lean
import Ern.ControlFlow.VEffectsCheck
import Ern.ControlFlow.ObsWitnessCentral

/-!
# A transfer between two contexts: program, schedule, graphs

One execution of three contexts on the raw instance (B1.4.1.4; C44–C46, C51; Spec 1 §63), and
two event graphs for it.

Context 0 writes 9 in the `Confined` leaf 4, empties the leaf 5 by a transfer into a local of a
frame that it reads and leaves, derives the authorities, and creates the contexts 1 and 2.
Context 2 transfers the leaf 4 into the leaf 5, releases its authority, and writes the `Atomic`
unit of leaf 1 with `release`. Context 1 reads that unit with `acquire`, then reads the leaf 5.

In the graph `XW.G false` the `acquire` read of context 1 reads from the `release` write of
context 2: `hb` relates the release of the authority to the read of the leaf 5. In the graph
`XW.G true` it reads from the initial write, of the same value: no `hb` relates context 2 to
context 1.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

namespace XW

/-- The deferred effect of the instance, with the identity as passive representation. -/
abbrev D : DeferredV := obsD kAtomic id
/-- The type contracts of the instance, on the bounds in which every value is valid. -/
abbrev T : TypeContracts := obsContracts kAtomic (gK ty0)

/-- The body of context 1: it reads the unit of leaf 1 with `acquire`, then the leaf 5. -/
def reader : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.readShared 5 1 .acquire) (x := some 0),
    owOp ty0 T D (.kernel (.read 3 [5]) ()) (x := some 1)]

/-- The body of context 2: it transfers the leaf 4 into the leaf 5, releases its authority, and
writes the unit of leaf 1 with `release`. -/
def mover : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.transfer 4 5) ()),
    owOp ty0 T D (.kernel (.release 4) ()),
    owOp ty0 T D (.store 6 [1] (some .release) (fun _ => 0))]

/-- The program. The authority 3 covers the leaves 4 and 5 in `Modify` and is given to context
1; the authority 4 is derived from it and given to context 2: the authority 3 has an effective
mode on the leaves 4 and 5 only once context 2 has released the authority 4 (Spec 1 §43). -/
def prog : Prog (owI ty0 T D) :=
  bseq [owOp ty0 T D (.kernel (.write 0 [4]) (fun _ => 9)),
    owOp ty0 T D (.kernel (.derive 0 [5] .modify) ()),
    .frame (fun _ => ⟨.kernel (.enter [1] [(none, 0)]) (), rfl⟩) .trap
      (bseq [owOp ty0 T D (.kernel (.transfer 5 7) ()),
        owOp ty0 T D (.kernel (.read 2 [7]) ())]),
    owOp ty0 T D (.kernel (.derive 0 [4, 5] .modify) ()),
    owOp ty0 T D (.kernel (.derive 3 [4, 5] .modify) ()),
    owOp ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    owOp ty0 T D (.kernel (.derive 0 [1] .observe) ()),
    .spawn (fun _ => ⟨.spawn [3, 5] [], rfl⟩) .trap reader (some 0),
    .spawn (fun _ => ⟨.spawn [4, 6] [], rfl⟩) .trap mover (some 1)]

/-- The schedule: the creator, then context 2, then context 1. -/
def sched : List (Move (owI ty0 T D)) :=
  (List.replicate 30 0 ++ List.replicate 7 2 ++ List.replicate 4 1).map fun c =>
    owMv ty0 T D c (fun _ => 0) (fun _ => 0)

/-- The trace. -/
abbrev tr := owTrace ty0 T D OW42.V0 prog sched .localStop
/-- The operation steps. -/
abbrev steps := owSteps ty0 T D OW42.V0 prog sched .localStop
/-- The named states. -/
abbrev σ := owNamed ty0 T D OW42.V0 prog sched .localStop
/-- The initial state. -/
abbrev st₀ : EState := (owInit ty0 T D OW42.V0 prog).st
/-- The last configuration of the run. -/
abbrev fin := owFinal ty0 T D OW42.V0 prog sched .localStop

/-- The labels of the steps (Spec 1 §60, §62, §63, §66, §67, §72, §73; C4, C37, C39). -/
def lbls : List Label :=
  [.kernel 0 (.write 0 [4]), .kernel 0 (.derive 0 [5] .modify),
   .kernel 0 (.enter [1] [(none, 0)]), .kernel 0 (.transfer 5 7), .kernel 0 (.read 2 [7]),
   .kernel 0 .exit, .kernel 0 (.derive 0 [4, 5] .modify), .kernel 0 (.derive 3 [4, 5] .modify),
   .kernel 0 (.derive 0 [1] .observe), .kernel 0 (.derive 0 [1] .observe),
   .spawn 0 [3, 5] [], .spawn 0 [4, 6] [], .kernel 2 (.transfer 4 5), .kernel 2 (.release 4),
   .writeShared 2 6 [1] (some .release) .store, .readShared 1 5 1 .acquire 0,
   .kernel 1 (.read 3 [5])]

/-- The graphs. Event 0 is the initial write of the unit of leaf 1. The events of the steps of
context 0 are 1 to 11 and 13; event 6, of the frame exit, ends the validity of the storage of
the leaf 7. Events 12 and 14 are the starts of contexts 1 and 2. Events 15 to 17 are those of
context 2: the transfer, the release of the authority, the `release` write. Events 18 and 19
are those of context 1: the `acquire` read and the read of the leaf 5. With `twin` the `acquire`
read reads from the initial write; otherwise from the write of context 2. -/
def G (twin : Bool) : ListGraph 20 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨17, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => accEv 0 0 (.plain (rLeaf 4) .write)
    | 2 => pEv 0 1 | 3 => pEv 0 2 | 4 => pEv 0 3
    | 5 => accEv 0 4 (.plain (rLeaf 7) .read)
    | 6 => valEv 0 5 false 7
    | 7 => pEv 0 6 | 8 => pEv 0 7 | 9 => pEv 0 8 | 10 => pEv 0 9
    | 11 => lEv 0 10 0 (.spawn 1) | 12 => lEv 1 10 1 (.start 1)
    | 13 => lEv 0 11 0 (.spawn 2) | 14 => lEv 2 11 1 (.start 2)
    | 15 => pEv 2 12 | 16 => pEv 2 13
    | 17 => accEv 2 14 (.atomic 1 .release (.write 0))
    | 18 => accEv 1 15 (.atomic 1 .acquire (.read 0))
    | _ => accEv 1 16 (.plain (rLeaf 5) .read)
  uRange := rLeaf
  rf := [(if twin then 0 else 17, 18)]
  mo := [(0, 17)]

/-- The correspondence: one event for each step, and the starts of the created contexts. -/
def K : StepEvents (Fin 20) :=
  listK [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19] [(1, 12), (2, 14)] []

/-- The initial writes. -/
def init (e : Fin 20) : Bool := e.val == 0

/-- The storage identity of an access event (C27, C29, C50): the place of the accessed leaf. -/
def sid (e : Fin 20) : Nat :=
  if e.val = 0 ∨ e.val = 17 ∨ e.val = 18 then 1 else if e.val = 1 then 4
  else if e.val = 5 then 7 else if e.val = 19 then 5 else 0

set_option maxHeartbeats 4000000 in
/-- The executor follows the schedule. -/
theorem ok : owOk ty0 T D OW42.V0 prog sched .localStop = true := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- The labels of the steps of the trace are `lbls`. -/
theorem labels_eq : olabels steps = lbls := by decide +kernel

/-- The steps of the trace form a chain from the initial state. -/
theorem chain : OChain mutexLayout T D st₀ steps := obsRecs_chain (owPreExec ok)

set_option maxHeartbeats 16000000 in
/-- The trace is an `EncapsulatedTrace` with named states (C51 item 1). -/
theorem encapRun {pm : ProviderMeta} : EncapRun pm kAtomic mutexLayout σ lbls := by
  have hls : ∀ i lbl, (steps.map fun x => eLabel x.req x.ctx x.obs.1)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl (σ i) (σ (i + 1)) := ochain_lstep chain
  have hmap : (steps.map fun x => eLabel x.req x.ctx x.obs.1) = lbls := labels_eq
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
  | 14, _ => cases hlb; encap_step
  | 15, _ => cases hlb; encap_step
  | 16, _ => cases hlb; encap_step

set_option maxHeartbeats 8000000 in
/-- The storage identities and the initial writes of the execution, for each graph (C29, C31). -/
def dat (twin : Bool) : AccessData (G twin).toGraph (olabels steps) K :=
  ⟨sid, init, by cases twin <;> decide +kernel, by cases twin <;> decide +kernel,
    initOrigin_of_check (lbls := olabels steps) (listK_none (by decide +kernel))
      (by cases twin <;> decide +kernel)⟩

end XW

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`

```lean
import Ern.ControlFlow.VTransferWitness

/-!
# A transfer between two contexts: the order and the content read

Witnesses of the design text of the evaluation model, section B1.4.1.4, on the execution and
the two graphs of `VTransferWitness` (C33, C43–C47, C51; Spec 1 §63). They establish that a
conjunction of premises is inhabited; they replace no general proof.

* `witness_transfer_read`: with the graph in which the handoff is ordered, the execution is a
  `SafeConcurrentTrace` and satisfies `VEffectCorr`, `EffectHandoff`, `ValidityOnce` and
  `ValidityCorr`; the logical store is coherent with the graph; `hb` relates the event of the
  transfer of context 2 to the event of the read of context 1, which reads the content of the
  source of the transfer; `hb` relates the event of the write of context 0 to the event of the
  transfer that moves its content; `hb` relates the event of the read of the local to the event
  of the frame exit that ends the validity of its storage.
* `witness_transfer_unordered`: with the graph in which the `acquire` read reads from the
  initial write, the same execution is a `SafeConcurrentTrace` and satisfies `VEffectCorr`,
  `ValidityOnce` and `ValidityCorr`; `EffectHandoff` does not hold, `hb` does not relate the
  event of the transfer to the event of the read, and the logical store is not coherent with
  the graph.

Each conclusion on `hb` and on the content is obtained by applying the general results to the
premises; the premises are obtained from their checks.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

namespace XW

/-- The trace has seventeen operation steps. -/
theorem len : steps.length = 17 := by decide +kernel

/-- The step of rank `i`. -/
abbrev stepAt (i : Nat) (h : i < 17 := by decide) : ObsRec kAtomic (rawK (gK ty0)) :=
  steps[i]'(len ▸ h)

/-- The step of rank `i` is `stepAt i`. -/
theorem stepAt_eq (i : Nat) (h : i < 17) : steps[i]? = some (stepAt i h) :=
  List.getElem?_eq_getElem (len ▸ h)

set_option maxHeartbeats 4000000 in
/-- The graphs are consistent (C33). -/
theorem cons (twin : Bool) : (G twin).toGraph.EventConsistent := by
  cases twin <;> decide +kernel

set_option maxHeartbeats 8000000 in
/-- The run with each graph is an execution of the raw instance (B1.1.8; B1.8, P35). -/
theorem exec (twin : Bool) :
    OExecution (noRealFail (owI ty0 T D)) (obsResult kAtomic mutexLayout (rawK (gK ty0)) T D)
      .localStop atomicStatics OW42.V0 prog tr fin (G twin).toGraph K :=
  owExec [(10, 1), (11, 2)] ok (cons twin) (by cases twin <;> decide +kernel)
    (by decide +kernel) (by cases twin <;> decide +kernel)

/-- The correspondence, on the labels of the steps. -/
theorem corr (twin : Bool) : Corresponds (G twin).toGraph σ (olabels steps) K := by
  have h := (exec twin).corresponds
  rw [← obsRecs_labels] at h
  exact h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 32000000 in
/-- The execution is a `SafeConcurrentTrace` with each graph (C51): no pair of classified
accesses is in conflict between two contexts but on the `Atomic` unit, and the reference reads no
effect of a transfer. -/
theorem safe {pm : ProviderMeta} (twin : Bool) :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders σ (olabels steps) (G twin).toGraph K
      (dat twin) := by
  have hso : StepOrders kAtomic mutexLayout refOrders σ (olabels steps) (G twin).toGraph K :=
    stepOrders_of_check (listK_none (by decide +kernel)) (by cases twin <;> decide +kernel)
  have hul : UnitLeaf kAtomic mutexLayout refOrders σ (olabels steps) (G twin).toGraph K :=
    unitLeaf_of_check (listK_none (by decide +kernel)) (by cases twin <;> decide +kernel)
      (by cases twin <;> decide +kernel) (by cases twin <;> decide +kernel)
  exact ⟨labels_eq ▸ encapRun, cons twin, finitePast_fin _, by cases twin <;> decide +kernel,
    orderLegal_of_check (by cases twin <;> decide +kernel), hso, hul,
    confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel),
    confinedHandoff_of_check (by cases twin <;> decide +kernel),
    syncOrdered_of_check (by cases twin <;> decide +kernel),
    by decide +kernel, handoffOrdered_of_check (by cases twin <;> decide +kernel),
    ⟨by cases twin <;> decide +kernel, by cases twin <;> decide +kernel,
      by cases twin <;> decide +kernel⟩, (corr twin).lifecycle,
    lockEdge_none (by decide +kernel)⟩

set_option maxHeartbeats 4000000 in
/-- The condition on the controller leaves (C22). -/
theorem ctl : CtlAtomic kAtomic mutexLayout σ (olabels steps) :=
  ctlAtomic_of_check (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- The leaves of the effects of the steps are below 9. -/
theorem bound : TouchBound kAtomic steps 9 := by decide +kernel

set_option maxHeartbeats 16000000 in
/-- `VEffectCorr` holds of the execution, from its check. -/
theorem effectCorr : VEffectCorr kAtomic mutexLayout refOrders σ steps K :=
  veffectCorr_of_check bound (by decide +kernel)

set_option maxHeartbeats 16000000 in
/-- `ValidityOnce` holds of the execution, from its check. -/
theorem validityOnce : ValidityOnce kAtomic steps :=
  validityOnce_of_check bound (by decide +kernel)

set_option maxHeartbeats 16000000 in
/-- `ValidityCorr` holds of the execution with each graph, from its check: the storage identity
of a leaf is its place. -/
theorem validityCorr (twin : Bool) :
    ValidityCorr kAtomic steps (G twin).toGraph K (dat twin).sid id :=
  validityCorr_of_check bound (by cases twin <;> decide +kernel)

set_option maxHeartbeats 32000000 in
/-- `EffectHandoff` holds with the graph in which the handoff is ordered, from its check. -/
theorem effectHandoff :
    EffectHandoff kAtomic mutexLayout refOrders σ steps (G false).toGraph K :=
  effectHandoff_of_check bound (by decide +kernel)

/-! ## The steps of the witness -/

/-- Step 12: context 2 transfers the leaf 4 into the leaf 5. -/
theorem mv_req : ∃ w, (stepAt 12).req = .kernel (.transfer 4 5) w :=
  transferOf_eq (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- The transfer fixes the leaf 5, from the source 4, whose content is 9. -/
theorem mv_facts : (stepAt 12).ctx = 2 ∧ (stepAt 12).FixesV kAtomic 5 ∧
    xferSource (stepAt 12).req (stepAt 12).pre.1 (stepAt 12).post.1 5 = some 4 ∧
    VDomO kAtomic (stepAt 12).pre.1.1 4 ∧ (stepAt 12).pre.2 4 = some 9 ∧
    (stepAt 12).req.Realized = true := by
  decide +kernel

/-- The transfer reads the leaf 4. -/
theorem mv_reads : (stepAt 12).ReadsVO kAtomic 4 :=
  ⟨mv_facts.2.2.2.1, .inr ⟨5, mv_facts.2.2.1⟩⟩

set_option maxHeartbeats 4000000 in
/-- Step 16: context 1 reads the leaf 5. -/
theorem rd_reads : (stepAt 16).ctx = 1 ∧ (stepAt 16).ReadsVO kAtomic 5 := by
  obtain ⟨w, hw⟩ := readOf_eq (r := (stepAt 16).req) (a := 3) (ls := [5]) (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, .inl ⟨3, [5], w, hw, List.mem_singleton.2 rfl⟩⟩

set_option maxHeartbeats 4000000 in
/-- Step 0: context 0 writes the leaf 4. -/
theorem wr_fixes : (stepAt 0).ctx = 0 ∧ (stepAt 0).FixesV kAtomic 4 ∧
    (stepAt 0).req.Realized = false := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- Step 4: context 0 reads the local of its frame, the leaf 7, by a classified access. -/
theorem loc_reads : (stepAt 4).ReadsVO kAtomic 7 ∧ (stepAt 4).vClass kAtomic 7 = .classified := by
  obtain ⟨w, hw⟩ := readOf_eq (r := (stepAt 4).req) (a := 2) (ls := [7]) (by decide +kernel)
  exact ⟨⟨by decide +kernel, .inl ⟨2, [7], w, hw, List.mem_singleton.2 rfl⟩⟩, by decide +kernel⟩

set_option maxHeartbeats 4000000 in
/-- Step 5: the frame exit ends the validity of the storage of the leaf 7. -/
theorem exit_ends : (stepAt 5).EndsValidityV kAtomic 7 ∧ (stepAt 5).ctx = (stepAt 4).ctx := by
  decide +kernel

set_option maxHeartbeats 4000000 in
/-- No step between the transfer and the read fixes the leaf 5. -/
theorem lastFix : LastFixV kAtomic steps 5 12 16 := by
  have h : ∀ m (hm : m < steps.length), 12 < m → m < 16 → ¬ steps[m].FixesV kAtomic 5 := by
    decide +kernel
  refine ⟨by decide, ⟨_, stepAt_eq 12 (by decide), mv_facts.2.1⟩, fun m w h1 h2 hw => ?_⟩
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 hw
  exact h m hm h1 h2

/-- The events of the steps of the witness. -/
theorem evs : K.ev 0 = some 1 ∧ K.ev 4 = some 5 ∧ K.ev 5 = some 6 ∧ K.ev 12 = some 15 ∧
    K.ev 16 = some 19 := by
  decide +kernel

end XW

/-- **Witness: a transfer by one context, then a read of the destination by another**
(B1.4.1.4; C33, C43–C47, C51; Spec 1 §63). Context 2 transfers the leaf 4 into the leaf 5, which
is not observed, then releases its authority; context 1 reads the leaf 5. With the graph in
which the `acquire` read of context 1 reads from the `release` write of context 2:

* the run is an execution and a `SafeConcurrentTrace`, and the premises `VEffectCorr`,
  `EffectHandoff`, `ValidityOnce` and `ValidityCorr` hold of it;
* the logical store is coherent with the graph (`vcoherence_ext`);
* `hb` relates the event of the transfer to the event of the read, and the read reads the
  content of the source before the transfer, which is 9;
* `hb` relates the event of the write of the leaf 4 by context 0 to the event of the transfer of
  context 2, which reads the leaf 4;
* `hb` relates the event of the read of the leaf 7 to the event of the frame exit that ends the
  validity of its storage (`classified_end_hb`), and the read is the earlier step. -/
theorem witness_transfer_read {pm : ProviderMeta} :
    OExecution (noRealFail (owI ty0 XW.T XW.D))
      (obsResult kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) .localStop atomicStatics
      OW42.V0 XW.prog XW.tr XW.fin (XW.G false).toGraph XW.K ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders XW.σ (olabels XW.steps)
      (XW.G false).toGraph XW.K (XW.dat false) ∧
    VEffectCorr kAtomic mutexLayout refOrders XW.σ XW.steps XW.K ∧
    EffectHandoff kAtomic mutexLayout refOrders XW.σ XW.steps (XW.G false).toGraph XW.K ∧
    ValidityOnce kAtomic XW.steps ∧
    ValidityCorr kAtomic XW.steps (XW.G false).toGraph XW.K (XW.dat false).sid id ∧
    VCoherent kAtomic XW.st₀ XW.steps (XW.G false).toGraph XW.K ∧
    (∃ y x, XW.steps[12]? = some y ∧ XW.steps[16]? = some x ∧ y.ctx = 2 ∧ x.ctx = 1 ∧
      y.req.IsTransfer = true ∧ y.FixesV kAtomic 5 ∧ x.ReadsVO kAtomic 5 ∧
      StepPrec (XW.G false).toGraph XW.K 12 16 ∧ x.pre.2 5 = y.pre.2 4 ∧
      y.pre.2 4 = some 9) ∧
    (∃ w y, XW.steps[0]? = some w ∧ XW.steps[12]? = some y ∧ w.ctx = 0 ∧ y.ctx = 2 ∧
      w.req.Realized = false ∧ w.FixesV kAtomic 4 ∧ y.ReadsVO kAtomic 4 ∧
      StepPrec (XW.G false).toGraph XW.K 0 12) ∧
    (∃ x y, XW.steps[4]? = some x ∧ XW.steps[5]? = some y ∧ x.ReadsVO kAtomic 7 ∧
      y.EndsValidityV kAtomic 7 ∧ StepPrec (XW.G false).toGraph XW.K 4 5 ∧ 4 < 5) := by
  have hS := XW.safe (pm := pm) false
  have hcor := XW.corr false
  have hvc := XW.validityCorr false
  have hcoh : VCoherent kAtomic XW.st₀ XW.steps (XW.G false).toGraph XW.K :=
    vcoherence_ext (testKS_dd _ _ _) atomicStatics_ok rfl XW.chain hcor hS XW.ctl
      XW.effectCorr XW.effectHandoff XW.validityOnce (vframe_obsD XW.chain)
  have h12 := XW.stepAt_eq 12 (by decide)
  have h16 := XW.stepAt_eq 16 (by decide)
  have h0 := XW.stepAt_eq 0 (by decide)
  have h4 := XW.stepAt_eq 4 (by decide)
  have h5 := XW.stepAt_eq 5 (by decide)
  obtain ⟨w, hreq⟩ := XW.mv_req
  have hwf : ConcurrentWF (XW.stepAt 12).pre.1.1 :=
    (encap_rights (pm := pm) (testKS_dd _ _ _) atomicStatics_ok rfl XW.chain
      (XW.labels_eq ▸ XW.encapRun) h12).2.1.1.1
  have hcontent : (XW.stepAt 16).pre.2 5 = (XW.stepAt 12).pre.2 4 :=
    vread_content_transfer XW.chain h16 XW.rd_reads.2 XW.lastFix h12 hwf hreq XW.mv_facts.2.2.1
  have hend : (XW.G false).toGraph.HB 5 6 :=
    classified_end_hb hvc hS.lifetime h4 h5 (.inr XW.loc_reads.1) XW.loc_reads.2
      XW.exit_ends.1 XW.evs.2.1 XW.evs.2.2.1
  refine ⟨XW.exec false, hS, XW.effectCorr, XW.effectHandoff, XW.validityOnce, hvc, hcoh,
    ⟨_, _, h12, h16, XW.mv_facts.1, XW.rd_reads.1, by rw [hreq]; rfl, XW.mv_facts.2.1,
      XW.rd_reads.2, hcoh.1 12 16 5 _ _ (by decide) h12 h16 XW.mv_facts.2.1 XW.rd_reads.2,
      hcontent, XW.mv_facts.2.2.2.2.1⟩,
    ⟨_, _, h0, h12, XW.wr_fixes.1, XW.mv_facts.1, XW.wr_fixes.2.2, XW.wr_fixes.2.1,
      XW.mv_reads, hcoh.1 0 12 4 _ _ (by decide) h0 h12 XW.wr_fixes.2.1 XW.mv_reads⟩,
    ⟨_, _, h4, h5, XW.loc_reads.1, XW.exit_ends.1, ⟨5, 6, XW.evs.2.1, XW.evs.2.2.1, hend⟩,
      classified_end_lt hcor hS.consistent.2.2.2.2.1 hvc hS.lifetime h4 h5
        (.inr XW.loc_reads.1) XW.loc_reads.2 XW.exit_ends.1 XW.exit_ends.2.symm XW.evs.2.1
        XW.evs.2.2.1⟩⟩

set_option maxHeartbeats 8000000 in
/-- **Witness: the same execution with a handoff that the graph does not order** (B1.4.1.4;
C33, C44–C46, C51). With the graph in which the `acquire` read of context 1 reads from the
initial write, of the same value, the run is an execution and a `SafeConcurrentTrace`, and
`VEffectCorr`, `ValidityOnce` and `ValidityCorr` hold of it. `EffectHandoff` does not hold: the
release of the authority of context 2 does not precede the read of context 1 for `hb`. `hb`
does not relate the event of the transfer to the event of the read, and the logical store is
not coherent with the graph: `EffectHandoff` follows from no other premise of
`vcoherence_ext`. -/
theorem witness_transfer_unordered {pm : ProviderMeta} :
    OExecution (noRealFail (owI ty0 XW.T XW.D))
      (obsResult kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) .localStop atomicStatics
      OW42.V0 XW.prog XW.tr XW.fin (XW.G true).toGraph XW.K ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders XW.σ (olabels XW.steps)
      (XW.G true).toGraph XW.K (XW.dat true) ∧
    CtlAtomic kAtomic mutexLayout XW.σ (olabels XW.steps) ∧
    VEffectCorr kAtomic mutexLayout refOrders XW.σ XW.steps XW.K ∧
    ValidityOnce kAtomic XW.steps ∧
    ValidityCorr kAtomic XW.steps (XW.G true).toGraph XW.K (XW.dat true).sid id ∧
    VFrame kAtomic XW.steps ∧
    ¬ EffectHandoff kAtomic mutexLayout refOrders XW.σ XW.steps (XW.G true).toGraph XW.K ∧
    ¬ StepPrec (XW.G true).toGraph XW.K 12 16 ∧
    ¬ VCoherent kAtomic XW.st₀ XW.steps (XW.G true).toGraph XW.K := by
  have h12 := XW.stepAt_eq 12 (by decide)
  have h16 := XW.stepAt_eq 16 (by decide)
  have hnp : ¬ StepPrec (XW.G true).toGraph XW.K 12 16 := by
    rintro ⟨a, b, ha, hb, h⟩
    obtain rfl := Option.some.inj (XW.evs.2.2.2.1.symm.trans ha)
    obtain rfl := Option.some.inj (XW.evs.2.2.2.2.symm.trans hb)
    exact absurd h (by decide +kernel)
  refine ⟨XW.exec true, XW.safe true, XW.ctl, XW.effectCorr, XW.validityOnce,
    XW.validityCorr true, vframe_obsD XW.chain, fun heh => ?_, hnp, fun hcoh =>
      hnp (hcoh.1 12 16 5 _ _ (by decide) h12 h16 XW.mv_facts.2.1 XW.rd_reads.2)⟩
  have hx := heh 12 16 _ _ 5 (by decide) h12 h16
    (by rw [XW.mv_facts.1, XW.rd_reads.1]; decide)
    (.inl ⟨.inl XW.mv_facts.2.1, .inl XW.rd_reads.2⟩)
    (.inl (noAccess_realized h12 XW.mv_facts.2.2.2.2.2 5)) (by decide +kernel)
  exact absurd hx (by decide +kernel)

end Ern.ControlFlow
```


### Lot 13 — `AcceptCentralSafe`, `AcceptCentralChecks`, `AcceptNoUncovered`, `AcceptCentralCompose`

Le témoin central de la livraison précédente (base `AWC`, exécution `OW42`), reposé sur
l'instance sûre. Trois contextes : le contexte 0 crée les contextes 1 et 2 ; le contexte 1 fait
`readShared 1 1 acquire` puis `store 1 [3]` de la valeur lue ; le contexte 2 fait `read 2 [3]`
puis `store 2 [1]` en `release`.

| Témoin | Ce qu'il exécute ou construit | Théorèmes appliqués |
|---|---|---|
| `ACS.body₁_derives`, `ACS.body₂_derives` | les dérivations des deux corps | `rule_observe_shared`, `rule_store`, `rule_observe`, `OpPrem.safe` ; `ready_readShared_facts`, `ready_store_facts`, `ready_read_facts` ; `guar_readShared`, `guar_store`, `guar_read` ; `SState.stable_obs` |
| `ACS.witness_central_acceptedInv` | l'acceptation de la configuration qui suit les créations | les deux dérivations ; `relyOf_compat`, `relyOf_ends`, `kInvCA_pres` ; `orun_kInvCA` pour l'invariant à l'entrée |
| `ACS.witness_central_accepted_under` | la même, comme `Accepted` | `AcceptedInv.accepted` |
| `ACS.rely_not_total` | une transition hors du rely | `SState.inv_rely` |
| `ACS.witness_central_runs` | l'exécution des deux corps pour les valeurs 0 et 1 | `acceptedInv_transport_recs`, soit `acceptedInv_transport` avec `domHyp_of_recs` |
| `ACS.witness_unstable_exer` | la fin du contexte 2 depuis l'état atteint | `guar_terminate` |
| `ACS.witness_ends_all_states` | **état construit à la main `ACS.sD`** ; l'énoncé conclut qu'il viole l'invariant du noyau, donc qu'aucune exécution ne l'atteint (`orun_kInvCA`, non appliqué dans la preuve) | `safe_terminate_quiet` |
| `ACS.witness_end_breaks_fact` | **état construit à la main `ACS.sS`** ; idem | `safe_terminate_quiet`, `Derives.not_of_unstable` |
| `ACS.witness_twin_rejected` | le jumeau où le contexte 2 lit par l'autorité 1 : les créations, puis un pas de contrôle | `acceptedInv_transport_recs`, `pending_safe` |
| `ACS.witness_noUncovered` | les quatre points de requête et chaque pas des corps | `noUncoveredAt_of_ruleForm`, `noUncovered_of_ruleForm`, `orun_observedFree` |
| `ACS.witness_central_composed` | l'exécution qui observe 0 et son graphe | `ow_acceptedInv_compose` (d'où `acceptedInv_safeSteps`, `acceptedInv_safeConcurrentTrace`) ; `no_race` ; les vérificateurs de graphe de la livraison précédente |

#### `formal/Ern/ControlFlow/AcceptCentralSafe.lean`

```lean
import Ern.ControlFlow.AcceptInv
import Ern.ControlFlow.AcceptWitnessCentral
import Ern.ControlFlow.SafeTransportWitnesses

/-!
# The central witness, accepted on the safe instance

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P33,
P34) and section B1.8 (P36). The design text is not normative; the frozen specifications prevail.

* `orun_kInvCA`, `domHyp_of_recs`, `IExec.etrace_append`, `erun_end_unique`: what a run gives.
* `ACS.A₁`, `ACS.B₁`, `ACS.A₂`, `ACS.B₂`: the analysis states of the two bodies, made of facts on
  the state of the reference and of one fact on the environment.
* `ACS.body₁_derives`, `ACS.body₂_derives`: each body has a derivation with `Ready`, under the
  rely read from the rights.
* `ACS.witness_central_acceptedInv`: the configuration after the creations is accepted from the
  states of the kernel invariant (C20), with `Ready`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## What a run gives -/

section Runs

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- The kernel invariant holds along every run of the instance with observed leaves (C20), under
`DDSound` (Spec 1 §80). -/
theorem orun_kInvCA {P : RealParams (obsInterface ks L K T D)}
    {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hdd : DDSound ks.toK) (h : ERun P R pol cfg tr cfg') (hk : KInvCA cfg.st.1.1) :
    KInvCA cfg'.st.1.1 := by
  induction h with
  | nil => exact hk
  | @cons cfg cfg₁ cfg₂ l tr hs _ ih =>
    refine ih ?_
    cases l with
    | ctl c => rw [estep_ctl_state hs.2 id]; exact hk
    | fail c r o => rw [estep_ctl_state hs.2 id]; exact hk
    | op c r o w =>
      have he : ObsStep ks L K T D r c o cfg.st cfg₁.st := hs.2.op_state
      exact lstep_kInvCA hdd he.2.1 hk

/-- The leaves of the region of an ordinary read are all observed leaves. -/
def readObservedB (ks : KShared) : EReq → Bool
  | .kernel (.read _ ls) _ => ls.all fun l => decide (Observed ks l)
  | _ => true

/-- An ordinary read of observed leaves reads no content of the logical store. -/
theorem readOKO_of_observed {Φ : Nat → Nat → Prop} {x : ObsRec ks K}
    (h : readObservedB ks x.req = true) : x.ReadOKO ks Φ := by
  intro a ls w he l hl hv
  rw [he] at h
  exact absurd (of_decide_eq_true (List.all_eq_true.1 h l hl)) hv.2.2.2

/-- **The hypothesis on the observations, from the recorded steps** (B1.7, P31; B1.4.7): when
the admissible observations are the results valid for the bounds, a run whose recorded steps
observe valid values and read valid contents satisfies `DomHyp`. -/
theorem domHyp_of_recs [DecidablePred ks.toK.SharedMutable] {pm : ProviderMeta}
    {Φ Ψ : Nat → Nat → Prop}
    {rely guar : Nat → EState → EState → Prop} :
    ∀ (st : EState)
      (tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))),
      (∀ x ∈ obsRecs st tr, x.ObsOK Φ ∧ x.ReadOKO ks Φ) →
      DomHyp (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) st
        (safeTrace pm tr)
  | _, [], _ => trivial
  | st, (l, cfg) :: tr, h => by
    cases l with
    | op c r o w =>
      refine ⟨fun d r' o' w' he _ => ?_, domHyp_of_recs cfg.st tr fun x hx =>
        h x (List.mem_cons_of_mem _ hx)⟩
      cases he
      exact (resDom_iff ⟨c, r, o, st, cfg.st⟩).2 (h _ (List.mem_cons_self ..))
    | ctl c => exact ⟨fun d r' o' w' he _ => (by cases he), domHyp_of_recs cfg.st tr h⟩
    | fail c r o => exact ⟨fun d r' o' w' he _ => (by cases he), domHyp_of_recs cfg.st tr h⟩

end Runs

section Executor

variable {I : OpInterface} (X : IExec I) (P : RealParams I) [DecidablePred P.fallible]
  [∀ r c st, Decidable (P.avail r c st)] (R : ResultFn I)

/-- The run of two schedules in sequence: the run of the first, then that of the second from the
last configuration of the first. -/
theorem IExec.erun_append {pol : TrapPolicy} :
    ∀ (ms₁ ms₂ : List (Move I)) (cfg m : Config I) (tr₁ : List (StepLabel I × Config I)),
      X.erun P R pol cfg ms₁ = some (tr₁, m) →
      X.erun P R pol cfg (ms₁ ++ ms₂) =
        (X.erun P R pol m ms₂).map fun x => (tr₁ ++ x.1, x.2)
  | [], ms₂, cfg, m, tr₁, h => by
    simp only [IExec.erun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases h₂ : X.erun P R pol cfg ms₂ <;> simp [h₂]
  | m₀ :: ms, ms₂, cfg, m, tr₁, h => by
    simp only [IExec.erun, List.cons_append] at h ⊢
    cases hn : X.enext P R pol cfg m₀ with
    | none => rw [hn] at h; cases h
    | some x =>
      obtain ⟨l, cfg₁⟩ := x
      rw [hn] at h
      simp only at h ⊢
      cases hr : X.erun P R pol cfg₁ ms with
      | none => rw [hr] at h; cases h
      | some y =>
        obtain ⟨tr', m'⟩ := y
        rw [hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [IExec.erun_append ms ms₂ cfg₁ m' tr' hr]
        cases h₂ : X.erun P R pol m' ms₂ <;> simp

/-- The trace of two schedules the executor follows in sequence. -/
theorem IExec.etrace_append {pol : TrapPolicy} {cfg : Config I} {ms₁ ms₂ : List (Move I)}
    (h₁ : X.eok P R pol cfg ms₁ = true)
    (h₂ : X.eok P R pol (X.efinal P R pol cfg ms₁) ms₂ = true) :
    X.etrace P R pol cfg (ms₁ ++ ms₂) =
      X.etrace P R pol cfg ms₁ ++ X.etrace P R pol (X.efinal P R pol cfg ms₁) ms₂ := by
  unfold IExec.eok at h₁ h₂
  unfold IExec.etrace IExec.efinal at *
  cases hr : X.erun P R pol cfg ms₁ with
  | none => rw [hr] at h₁; cases h₁
  | some x =>
    obtain ⟨tr₁, m⟩ := x
    rw [hr] at h₂
    simp only at h₂ ⊢
    rw [X.erun_append P R ms₁ ms₂ cfg m tr₁ hr]
    cases hr₂ : X.erun P R pol m ms₂ with
    | none => rw [hr₂] at h₂; cases h₂
    | some y => rfl

end Executor

/-- Two runs with the same trace from the same configuration end in the same configuration. -/
theorem erun_end_unique {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy}
    {cfg a b : Config I} {tr : List (StepLabel I × Config I)} (h₁ : ERun P R pol cfg tr a)
    (h₂ : ERun P R pol cfg tr b) : a = b := by
  induction h₁ with
  | nil => cases h₂; rfl
  | cons _ _ ih => cases h₂ with | cons _ h' => exact ih h'

/-! ## The central witness on the safe instance (B1.7, P31, P33) -/

namespace ACS

/-- The type contract of the raw instance. -/
abbrev K₀ : TyContract := rawK (gK tyB)

/-- The safe instance of the central witness. -/
abbrev I (pm : ProviderMeta) : OpInterface :=
  safeInterface pm kAtomic mutexLayout K₀ OW42.T OW42.D
/-- Its result function. -/
abbrev R (pm : ProviderMeta) : ResultFn (I pm) :=
  safeResult pm kAtomic mutexLayout K₀ OW42.T OW42.D
/-- The map of the raw instance to it. -/
abbrev sm (pm : ProviderMeta) : IfaceMap AWC.I (I pm) :=
  safeMap pm kAtomic mutexLayout K₀ OW42.T OW42.D

/-- **The judgment of the context `c`** (B1.7, P31, P33): the written contents are valid for the
bounds; the admissible observations are the results valid for the bounds; the guarantee and the
rely are those read from the rights. -/
abbrev J (pm : ProviderMeta) (c : Nat) : Judgment (I pm) Nat :=
  safeJudg pm kAtomic mutexLayout K₀ OW42.T OW42.D AWC.Φ (RelyOf c) (GuarOf c)
    (resDom kAtomic AWC.Φ)

/-- The same judgment on the instance with observed leaves. -/
abbrev JO (c : Nat) : Judgment AWC.I Nat :=
  obsJudg kAtomic mutexLayout K₀ OW42.T OW42.D AWC.Φ (RelyOf c) (GuarOf c) (resDom kAtomic AWC.Φ)

/-- The analysis state of context 1 at its entry: it holds the authority 1, whose effective mode
permits `Observe` on the leaves 1 and 3; the leaf 1 is `Init`; no synchronization entry. -/
def A₁ : SState (gK tyB) :=
  [.ref (.held 1 1), .ref .quiet, .ref (.exer 1 .observe 1), .ref (.init 1),
    .ref (.exer 1 .observe 3)]

/-- The analysis state of context 1 after its read: the value read is valid for the bound. -/
def B₁ : SState (gK tyB) := .base (.valid 0 (2 : Nat)) :: A₁

/-- The analysis state of context 2 at its entry: it holds the authority 2, whose effective mode
permits `Observe` on the leaves 3 and 1; the leaf 3 is `Init`; no synchronization entry. -/
def A₂ : SState (gK tyB) :=
  [.ref (.held 2 2), .ref .quiet, .ref (.exer 2 .observe 3), .ref (.init 3),
    .ref (.exer 2 .observe 1)]

/-- The analysis state of context 2 after its read: the value read is valid for the bound. -/
def B₂ : SState (gK tyB) := .base (.valid 0 (2 : Nat)) :: A₂

/-- Every fact of `A₁` bears on what context 1 holds. -/
theorem sup_A₁ : ∀ f ∈ A₁, f.Supported 1 A₁ := by
  intro f hf
  simp only [A₁, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rfl
  · trivial
  · show _ ∈ A₁; simp [A₁]
  · exact ⟨1, .observe, by simp [A₁], by simp [A₁]⟩
  · show _ ∈ A₁; simp [A₁]

/-- Every fact of `B₁` bears on what context 1 holds. -/
theorem sup_B₁ : ∀ f ∈ B₁, f.Supported 1 B₁ := by
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · rfl
  · exact (sup_A₁ f hf).mono fun g hg => List.mem_cons_of_mem _ hg

/-- Every fact of `A₂` bears on what context 2 holds. -/
theorem sup_A₂ : ∀ f ∈ A₂, f.Supported 2 A₂ := by
  intro f hf
  simp only [A₂, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · rfl
  · trivial
  · show _ ∈ A₂; simp [A₂]
  · exact ⟨2, .observe, by simp [A₂], by simp [A₂]⟩
  · show _ ∈ A₂; simp [A₂]

/-- Every fact of `B₂` bears on what context 2 holds. -/
theorem sup_B₂ : ∀ f ∈ B₂, f.Supported 2 B₂ := by
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · rfl
  · exact (sup_A₂ f hf).mono fun g hg => List.mem_cons_of_mem _ hg

/-- The facts of `A₁` read no environment. -/
theorem ref_A₁ : ∀ f ∈ A₁, f.isRef = true := by
  intro f hf
  simp only [A₁, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The facts of `A₂` read no environment. -/
theorem ref_A₂ : ∀ f ∈ A₂, f.isRef = true := by
  intro f hf
  simp only [A₂, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The image of the body of context 1 on the safe instance: the same requests. -/
theorem body₁_image (pm : ProviderMeta) : AWC.body₁.image (sm pm) =
    .seq (.op (fun _ => ⟨.readShared 1 1 .acquire, rfl⟩) (fun _ => 0) (some 0) .trap)
      (.op (fun env => ⟨.store 1 [3] none (fun _ => env 0), rfl⟩) (fun _ => 0) none .trap) :=
  rfl

/-- The image of the body of context 2 on the safe instance: the same requests. -/
theorem body₂_image (pm : ProviderMeta) : AWC.body₂.image (sm pm) =
    .seq (.op (fun _ => ⟨.kernel (.read 2 [3]) (), rfl⟩) (fun _ => 0) (some 0) .trap)
      (.op (fun env => ⟨.store 2 [1] (some .release) (fun _ => env 0), rfl⟩) (fun _ => 0) none
        .trap) :=
  rfl

/-- **The body of context 1 has a derivation with `Ready`** (B1.7, P31, P33), under the rely
read from the rights, from the analysis state `A₁` read on the states of the kernel invariant.
`Ready` is established for the `readShared` and for the `store` from the facts
(`ready_readShared_facts`, `ready_store_facts`); the steps are within the guarantee of the
context (`guar_readShared`, `guar_store`); the analysis states are stable
(`SState.stable_obs`). The protocol premise of the leaf 3 is recorded. -/
theorem body₁_derives (pm : ProviderMeta) :
    Derives (J pm 1) (R pm) 1 True A₁.inv (AWC.body₁.image (sm pm)) (fun _ _ => True) [3] := by
  rw [body₁_image]
  refine .seq (B := B₁.inv) (O₁ := []) (O₂ := [3]) (.opTrap ?_) (.opTrap ?_)
  · refine OpPrem.safe (rule_observe_shared (a := fun _ => 1) (l := fun _ => 1)
      (ord := fun _ => .acquire) (SState.stable_obs sup_A₁) (fun h => h.elim)
      (fun _ _ _ _ _ _ hs => guar_readShared hs.2.1) (fun _ _ _ hs => absurd hs (by decide)) ?_)
      fun _ => ready_readShared_facts (by simp [A₁]) (by simp [A₁]) (by simp [A₁])
        (by simp [A₁]) (by decide) ⟨_, _, rfl⟩ (by decide) (by decide) fun _ _ _ =>
          ⟨(⟨0, trivial⟩, ()), fun l v h => ?_, fun _ _ _ h => by cases h⟩
    · intro e s hA v hv s' hl
      obtain rfl : s' = s.1 := (lstep_readShared hl).1
      refine ⟨hA.1, SState.den_cons.2 ⟨?_, SState.den_env ref_A₁ hA.2⟩⟩
      show AWC.Φ 3 ((e.bindRes (some 0) (.vals [some v.1])) 0)
      rw [AW.bind_val]
      exact AWC.valid_13.1 (hv.1 1 v.1 (by simp [EReq.obsAtO, EReq.obsAt]))
    · simp only [EReq.obsAtO, EReq.obsAt, EReq.syncAt] at h
      split at h
      · rename_i h'
        split at h'
        · rename_i hl
          obtain rfl := hl
          cases h'
          cases h
          decide
        · cases h'
      · cases h
  · refine OpPrem.safe (rule_store (a := fun _ => 1) (ls := fun _ => [3]) (ord := fun _ => none)
      (w := fun e _ => e 0) (SState.stable_obs sup_B₁) (fun h => h.elim)
      (fun _ _ _ _ _ _ hs => guar_store (testKS_dd _ _ _) hs.2.1)
      (fun e s hA l hl => by
        obtain rfl := List.mem_singleton.1 hl
        exact hA.2 _ (List.mem_cons_self ..))
      (fun _ _ _ l hl _ => hl) fun _ _ _ _ _ => trivial)
      fun _ => ready_store_facts (by simp [B₁, A₁]) (by simp [B₁, A₁])
        (fun l hl => by obtain rfl := List.mem_singleton.1 hl; simp [B₁, A₁]) (by decide)
        (by decide) fun _ _ _ => ⟨((), ()), fun l v h => ?_, fun _ _ _ h => by cases h⟩
    simp [EReq.obsAtO, EReq.obsAt, EReq.syncAt] at h

/-- **The body of context 2 has a derivation with `Ready`** (B1.7, P31, P33), under the rely
read from the rights, from the analysis state `A₂` read on the states of the kernel invariant.
`Ready` is established for the ordinary read and for the `store` from the facts
(`ready_read_facts`, `ready_store_facts`); the steps are within the guarantee of the context
(`guar_read`, `guar_store`); the analysis states are stable (`SState.stable_obs`). The protocol
premise of the leaf 3 is recorded. -/
theorem body₂_derives (pm : ProviderMeta) :
    Derives (J pm 2) (R pm) 2 True A₂.inv (AWC.body₂.image (sm pm)) (fun _ _ => True) [3] := by
  rw [body₂_image]
  refine .seq (B := B₂.inv) (O₁ := [3]) (O₂ := []) (.opTrap ?_) (.opTrap ?_)
  · refine OpPrem.safe (rule_observe (a := fun _ => 2) (ls := fun _ => [3])
      (SState.stable_obs sup_A₂) (fun h => h.elim) (fun _ _ _ _ _ _ hs => guar_read hs.2.1)
      (fun _ _ _ l hl _ => hl) ?_)
      fun _ => ready_read_facts (by simp [A₂]) (by simp [A₂])
        (fun l hl => by
          obtain rfl := List.mem_singleton.1 hl
          exact ⟨by simp [A₂], by simp [A₂]⟩)
        (fun l hl => by obtain rfl := List.mem_singleton.1 hl; decide)
        (fun _ _ _ l hl hv => by
          obtain rfl := List.mem_singleton.1 hl
          exact absurd (.inr (by decide)) hv.2.2.2)
        fun _ _ _ => ⟨(fun _ _ _ => ⟨0, trivial⟩, fun _ _ _ => ⟨0, trivial⟩), fun l v h => ?_,
          fun _ _ _ h l hl hv => ?_⟩
    · intro e s hA o ho s' hl
      obtain rfl : s' = s.1 := (lstep_read hl).1
      refine ⟨hA.1, SState.den_cons.2 ⟨?_, SState.den_env ref_A₂ hA.2⟩⟩
      show AWC.Φ 1 ((e.bindRes (some 0) (.vals (readValsO kAtomic K₀ s.2 [3] o.1 o.2))) 0)
      rw [AWC.readVals_3, AW.bind_val]
      exact AWC.valid_13.2 (ho.1 3 _ (AWC.obsAt_3 o))
    · obtain rfl := List.mem_singleton.1 (obsAtO_mem h)
      rw [AWC.obsAt_3] at h
      cases h
      show AWC.Φ 3 0
      decide
    · cases h
      obtain rfl := List.mem_singleton.1 hl
      exact absurd (.inr (by decide)) hv.2.2.2
  · refine OpPrem.safe (rule_store (a := fun _ => 2) (ls := fun _ => [1])
      (ord := fun _ => some .release) (w := fun e _ => e 0) (SState.stable_obs sup_B₂)
      (fun h => h.elim) (fun _ _ _ _ _ _ hs => guar_store (testKS_dd _ _ _) hs.2.1)
      (fun e s hA l hl => by
        obtain rfl := List.mem_singleton.1 hl
        exact hA.2 _ (List.mem_cons_self ..))
      (fun _ _ _ l hl hs => by
        obtain rfl := List.mem_singleton.1 hl
        exact absurd hs (by decide)) fun _ _ _ _ _ => trivial)
      fun _ => ready_store_facts (by simp [B₂, A₂]) (by simp [B₂, A₂])
        (fun l hl => by obtain rfl := List.mem_singleton.1 hl; simp [B₂, A₂]) (by decide)
        (by decide) fun _ _ _ => ⟨((), ()), fun l v h => ?_, fun _ _ _ h => by cases h⟩
    simp [EReq.obsAtO, EReq.obsAt, EReq.syncAt] at h

/-! ## The configuration after the creations (B1.7, P31, P33) -/

/-- The state after the creations satisfies the kernel invariant (C20): the initial state does
(Spec 1 §47) and every step keeps it. -/
theorem kinvA : KInvCA AWC.cfgA.st.1.1 :=
  orun_kInvCA (testKS_dd _ _ _) (owPreExec AWC.creations_ok)
    (init_inv (k := kAtomic.toK) (testKS_dd _ _ _) atomicStatics_ok mutexLayout).1

/-- The facts of `A₁` hold in the state after the creations. -/
theorem facts₁ (e : Env) : A₁.den e AWC.cfgA.st := by
  intro f hf
  simp only [A₁, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel : (RFact.held 1 1).den AWC.cfgA.st.1)
  · exact (by decide +kernel : RFact.quiet.den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.exer 1 .observe 1).den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.init 1).den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.exer 1 .observe 3).den AWC.cfgA.st.1)

/-- The facts of `A₂` hold in the state after the creations. -/
theorem facts₂ (e : Env) : A₂.den e AWC.cfgA.st := by
  intro f hf
  simp only [A₂, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel : (RFact.held 2 2).den AWC.cfgA.st.1)
  · exact (by decide +kernel : RFact.quiet.den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.exer 2 .observe 3).den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.init 3).den AWC.cfgA.st.1)
  · exact (by decide +kernel : (RFact.exer 2 .observe 1).den AWC.cfgA.st.1)

/-- **Witness: the configuration after the creations of the central witness is accepted with
`Ready`, from the states of the kernel invariant** (B1.7, P31, P33; C20), once the protocol
premise of the leaf 3 is supplied for the contexts 1 and 2. The judgment of each context has the
guarantee and the rely read from the rights; the analysis states are made of facts on the state
of the reference and of the validity of the value read; the admissible observations are the
results valid for the bounds, whatever value is observed among them. `compat` holds in every
state; `ends` and the stability of the analysis states hold from the states of the invariant,
which holds after the creations and which every step keeps. The judgment derives neither the
creations nor the context ends. -/
theorem witness_central_acceptedInv (pm : ProviderMeta) (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) :
    AcceptedInv (J pm) (R pm) True (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC (fun _ => [.finish])
      (fun _ _ _ => True) (fun s => KInvCA s.1.1) (AWC.cfgA.image (sm pm)) where
  cont := fun _ => .inr rfl
  body := fun c th hth => by
    obtain ⟨e₀, hthr⟩ := AWC.threadsA
    rw [thr_image] at hth
    unfold Config.thr at hth
    rw [hthr] at hth
    simp only [getT] at hth
    split at hth
    · next hc =>
      subst hc
      obtain rfl := Option.some.inj hth
      exact ⟨.inr (.inr rfl), .inr (.inr ⟨_, AWC.body₂.image (sm pm), [3], Env.empty, rfl,
        body₂_derives pm, ⟨kinvA, facts₂ _⟩, fun ob hob => by
          obtain rfl := List.mem_singleton.1 hob
          exact h₂⟩)⟩
    · split at hth
      · next hc =>
        subst hc
        obtain rfl := Option.some.inj hth
        exact ⟨.inr (.inl rfl), .inr (.inr ⟨_, AWC.body₁.image (sm pm), [3], Env.empty, rfl,
          body₁_derives pm, ⟨kinvA, facts₁ _⟩, fun ob hob => by
            obtain rfl := List.mem_singleton.1 hob
            exact h₁⟩)⟩
      · split at hth
        · next hc =>
          subst hc
          obtain rfl := Option.some.inj hth
          exact ⟨.inl rfl, .inr (.inl ⟨e₀, .inr rfl⟩)⟩
        · cases hth
  compat := fun c d _ _ hdc s s' _ hg => relyOf_compat c d hdc s s' hg
  ends := fun c d _ _ hdc o s s' hk hs => relyOf_ends (testKS_dd _ _ _) c d hdc o s s' hk hs
  entry := kinvA
  pres := fun c r o s s' hk hs => kInvCA_pres (testKS_dd _ _ _) c r o s s' hk hs

/-- **Witness: the same configuration is accepted, `Accepted` as it stands, for the judgments
read from the states of the kernel invariant** (B1.7, P31, P33). -/
theorem witness_central_accepted_under (pm : ProviderMeta) (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) :
    Accepted (fun c => (J pm c).under fun s => KInvCA s.1.1) (R pm) True
      (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC (fun _ => [.finish])
      (fun _ _ s => True ∧ KInvCA s.1.1) (AWC.cfgA.image (sm pm)) :=
  (witness_central_acceptedInv pm PC h₁ h₂).accepted

/-- **The rely read from the rights is not total** (B1.7, P33): no guarantee of another context
contains the transition from the state after the creations to the initial state, where the
authorities that the contexts 1 and 2 hold do not exist. -/
theorem rely_not_total :
    ¬ RelyOf 1 AWC.cfgA.st OW42.st₀ ∧ ¬ RelyOf 2 AWC.cfgA.st OW42.st₀ :=
  ⟨fun h => absurd ((SState.inv_rely sup_A₁ ⟨kinvA, facts₁ Env.empty⟩ h).2 _
      (List.mem_cons_self ..)) (by decide +kernel : ¬ (RFact.held 1 1).den OW42.st₀.1),
    fun h => absurd ((SState.inv_rely sup_A₂ ⟨kinvA, facts₂ Env.empty⟩ h).2 _
      (List.mem_cons_self ..)) (by decide +kernel : ¬ (RFact.held 2 2).den OW42.st₀.1)⟩

end ACS

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/AcceptCentralChecks.lean`

```lean
import Ern.ControlFlow.AcceptCentralSafe

/-!
# The central witness on the safe instance: runs, limits of the conditions, rejected twin

Exploratory formalization of the design text of the evaluation model, section B1.7 (P31, P33,
P34) and section B1.8 (P36). The design text is not normative; the frozen specifications prevail.

* `ACS.witness_central_runs`: the runs of the two bodies whose observations are valid for the
  bounds are runs of the safe instance, whatever valid value is observed.
* `ACS.witness_unstable_exer`: a fact on an authority that another context holds is not stable
  under the rely of the context; the facts on what the context holds are.
* `ACS.witness_ends_all_states`: `ends`, asked of every state, fails for the rely read from the
  rights, in a state that violates the kernel invariant.
* `ACS.witness_end_breaks_fact`: a state, which violates the kernel invariant, from which the
  context end of a context breaks a fact of another.
* `ACS.witness_twin_rejected`: a variant of the body of context 2 that reads through an authority
  it does not hold is not accepted, and its execution reaches a pending request of class
  `reject`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Check

variable {ks : KShared} {L : MutexLayout} [DecidablePred ks.toK.Pinned]
  [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)]
  {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- A request for which `obsStep?` finds a state steps to it. -/
theorem obsStep?_getD {r : EReq} {c : Nat} {o : OObs ks K r} {st : EState}
    (h : (obsStep? ks L K T D r c o st).isSome = true) :
    ObsStep ks L K T D r c o st ((obsStep? ks L K T D r c o st).getD st) := by
  cases hs : obsStep? ks L K T D r c o st with
  | none => rw [hs] at h; cases h
  | some st' => exact obsStep?_sound ks L K T D hs

end Check

/-- With no synchronization entry, a context end of the instance with observed leaves is a
context end of the safe instance (C22). -/
theorem safe_terminate_quiet {pm : ProviderMeta} {ks : KShared} {L : MutexLayout}
    {K : TyContract} {T : TypeContracts} {D : DeferredV} {c : Nat} {o : OObs ks K .terminate}
    {st st' : EState} (h : ObsStep ks L K T D .terminate c o st st') (hq : st.1.2.1 = []) :
    SafeObsStep pm ks L K T D .terminate c o st st' :=
  ⟨h, ⟨trivial, controllerRestriction_quiet hq, trivial⟩, trivial, trivial⟩

section Recs

variable {pm : ProviderMeta} {ks : KShared} [DecidablePred ks.toK.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {Φ Ψ : Nat → Nat → Prop} {rely guar : Nat → EState → EState → Prop} {rdy : Prop}
  {S : Nat → Prop} {PC : Nat → Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))}
  {Posts : Nat → APred (safeInterface pm ks L K T D)} {Inv : EState → Prop}

/-- The three hypotheses that the composition asks of the configuration from which the bodies
run (B1.8, P36), when the admissible observations are the results valid for the bounds: the
hypothesis on the observations is read on the recorded steps (`domHyp_of_recs`). -/
theorem acceptedInv_mid_recs {cfg : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hacc : AcceptedInv (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ))
      (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv (cfg.image (safeMap pm ks L K T D)))
    (hrecs : ∀ x ∈ obsRecs cfg.st tr, x.ObsOK Φ ∧ x.ReadOKO ks Φ)
    (hend : EndsSafe pm ks L (obsRecs cfg.st tr)) :
    AcceptedInv (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ))
      (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv (cfg.image (safeMap pm ks L K T D)) ∧
    DomHyp (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) cfg.st
      (safeTrace pm tr) ∧
    EndsSafe pm ks L (obsRecs cfg.st tr) :=
  ⟨hacc, domHyp_of_recs _ _ hrecs, hend⟩

/-- `acceptedInv_transport` (B1.8, P36; B1.7, P31, P33), with its hypothesis on the observations
read on the recorded steps (`domHyp_of_recs`). -/
theorem acceptedInv_transport_recs (hr : rdy) {P : RealParams (obsInterface ks L K T D)}
    {pol : TrapPolicy} {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (hacc : AcceptedInv (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ))
      (safeResult pm ks L K T D) rdy S PC k₀ Posts Inv (cfg.image (safeMap pm ks L K T D)))
    (hrun : ERun P (obsResult ks L K T D) pol cfg tr cfg')
    (hrecs : ∀ x ∈ obsRecs cfg.st tr, x.ObsOK Φ ∧ x.ReadOKO ks Φ)
    (hend : EndsSafe pm ks L (obsRecs cfg.st tr)) :
    DomHyp (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) cfg.st
      (safeTrace pm tr) ∧
    ERun (RealParams.safe pm P) (safeResult pm ks L K T D) pol
      (cfg.image (safeMap pm ks L K T D)) (safeTrace pm tr)
      (cfg'.image (safeMap pm ks L K T D)) ∧
    SafeSteps pm ks L (obsRecs cfg.st tr) ∧
    ∀ c, (cfg'.image (safeMap pm ks L K T D)).PendingReject c →
      ∃ th, (cfg'.image (safeMap pm ks L K T D)).thr c = some th ∧ Ended th :=
  ⟨domHyp_of_recs _ _ hrecs,
    acceptedInv_transport hr hacc hrun (domHyp_of_recs _ _ hrecs) hend⟩

end Recs

namespace ACS

/-! ## The runs of the two bodies (B1.8, P36) -/

/-- The executor follows the rest of the schedule, with the valid values 0 and 1. -/
theorem rest_ok {v : Nat} (hv : v = 0 ∨ v = 1) : AWC.restOk v = true := by
  rcases hv with rfl | rfl <;> decide +kernel

/-- The last configuration of the rest of the schedule. -/
abbrev fin (v : Nat) : Config AWC.I :=
  AWC.X.efinal (noRealFail AWC.I) AWC.R .localStop AWC.cfgA (AWC.rest v)

/-- The recorded steps of the rest of the schedule observe valid values and read valid contents,
with the valid values 0 and 1. -/
theorem rest_recs {v : Nat} (hv : v = 0 ∨ v = 1) :
    ∀ x ∈ obsRecs AWC.cfgA.st (AWC.restTr v), x.ObsOK AWC.Φ ∧ x.ReadOKO kAtomic AWC.Φ := by
  have h₁ : typedObsB (gK tyB) (obsRecs AWC.cfgA.st (AWC.restTr v)) = true := by
    rcases hv with rfl | rfl <;> decide +kernel
  have h₂ : ((obsRecs AWC.cfgA.st (AWC.restTr v)).all fun x =>
      readObservedB kAtomic x.req) = true := by
    rcases hv with rfl | rfl <;> decide +kernel
  exact fun x hx =>
    ⟨typedObs_of_check h₁ x hx, readOKO_of_observed (List.all_eq_true.1 h₂ x hx)⟩

/-- The rest of the schedule has no context end. -/
theorem rest_endsSafe (pm : ProviderMeta) {v : Nat} (hv : v = 0 ∨ v = 1) :
    EndsSafe pm kAtomic mutexLayout (obsRecs AWC.cfgA.st (AWC.restTr v)) :=
  endsSafe_of_noEnd (by rcases hv with rfl | rfl <;> decide +kernel)

/-- **Witness: the runs of the two accepted bodies are runs of the safe instance, whatever valid
value is observed** (B1.8, P36; B1.7, P31, P33). From the configuration after the creations,
accepted from the states of the kernel invariant, the executor follows the two bodies with the
observed value 0 and with the observed value 1. Both runs have admissible observations and no
context end; by `acceptedInv_transport` each is a run of the safe instance, its operation steps
satisfy the hypothesis of composition, and no context of its last configuration is in front of a
request of class `reject`, except a context in front of its context end. The acceptance does not
depend on the value. -/
theorem witness_central_runs (pm : ProviderMeta) (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) {v : Nat} (hv : v = 0 ∨ v = 1) :
    AWC.restOk v = true ∧
    EndsSafe pm kAtomic mutexLayout (obsRecs AWC.cfgA.st (AWC.restTr v)) ∧
    DomHyp (J pm) AWC.cfgA.st (safeTrace pm (AWC.restTr v)) ∧
    ERun (RealParams.safe pm (noRealFail AWC.I)) (R pm) .localStop (AWC.cfgA.image (sm pm))
      (safeTrace pm (AWC.restTr v)) ((fin v).image (sm pm)) ∧
    SafeSteps pm kAtomic mutexLayout (obsRecs AWC.cfgA.st (AWC.restTr v)) ∧
    ∀ c, ((fin v).image (sm pm)).PendingReject c →
      ∃ th, ((fin v).image (sm pm)).thr c = some th ∧ Ended th :=
  ⟨rest_ok hv, rest_endsSafe pm hv,
    acceptedInv_transport_recs (Φ := AWC.Φ) (Ψ := AWC.Φ) (rely := RelyOf) (guar := GuarOf) trivial
      (witness_central_acceptedInv pm PC h₁ h₂)
      (IExec.erun_of_ok AWC.X (noRealFail AWC.I) AWC.R (rest_ok hv)) (rest_recs hv)
      (rest_endsSafe pm hv)⟩

/-! ## A fact on what another context holds (B1.7, P33) -/

/-- The state after the context end of context 2, taken from the state after the creations. -/
def sE : EState :=
  (obsStep? kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) AWC.cfgA.st).getD
    AWC.cfgA.st

/-- **Witness: a fact on an authority that another context holds is not stable under the rely**
(B1.7, P33; C7). From the state after the creations, the context end of context 2 is a
successful step of the safe instance; it is within the guarantee of context 2 (`guar_terminate`),
hence within the rely of context 1. The facts "context 2 holds the authority 2" and "the
effective mode of the authority 2 permits `Observe` on the leaf 3" hold before it and not after:
an analysis state of context 1 that contains the second is not stable. The analysis state `A₁`,
whose facts bear on what context 1 holds, still holds after it (`SState.inv_rely`). -/
theorem witness_unstable_exer (pm : ProviderMeta) :
    (I pm).step .terminate 2 ((), ()) AWC.cfgA.st sE ∧ RelyOf 1 AWC.cfgA.st sE ∧
    (RFact.held 2 2).den AWC.cfgA.st.1 ∧ ¬ (RFact.held 2 2).den sE.1 ∧
    (RFact.exer 2 .observe 3).den AWC.cfgA.st.1 ∧ ¬ (RFact.exer 2 .observe 3).den sE.1 ∧
    ¬ Stable (JO 1) (SState.inv ([.ref (.exer 2 .observe 3)] : SState (gK tyB))) ∧
    A₁.inv Env.empty sE := by
  have hobs : ObsStep kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) AWC.cfgA.st
      sE := obsStep?_getD (by decide +kernel)
  have hq : AWC.cfgA.st.1.2.1 = [] := (by decide +kernel : RFact.quiet.den AWC.cfgA.st.1)
  have hrely : RelyOf 1 AWC.cfgA.st sE :=
    .of_guar (by decide) (guar_terminate (testKS_dd _ _ _) hobs.2.1 kinvA)
  have hbefore : (RFact.exer 2 .observe 3).den AWC.cfgA.st.1 := by decide +kernel
  have hafter : ¬ (RFact.exer 2 .observe 3).den sE.1 := by decide +kernel
  refine ⟨safe_terminate_quiet hobs hq, hrely, by decide +kernel, by decide +kernel, hbefore,
    hafter, fun hst => hafter ?_, SState.inv_rely sup_A₁ ⟨kinvA, facts₁ Env.empty⟩ hrely⟩
  exact (hst Env.empty AWC.cfgA.st sE ⟨kinvA, fun f hf => by
    obtain rfl := List.mem_singleton.1 hf
    exact hbefore⟩ hrely).2 _ (List.mem_singleton.2 rfl)

/-! ## `ends`, asked of every state (B1.7, P33) -/

/-- An authority that is active and held by a frame that no context has. -/
def deadAuth : Authority := ⟨.observe, none, [], .frame 99, true⟩

/-- The state after the creations, with one more authority, active and held by a frame that no
context has. It violates Spec 1 §49.8. -/
def sD : EState :=
  (({ AWC.cfgA.st.1.1 with A := AWC.cfgA.st.1.1.A ++ [deadAuth] }, AWC.cfgA.st.1.2),
    AWC.cfgA.st.2)

/-- The state after the context end of context 2, taken from `sD`. -/
def sD' : EState :=
  (obsStep? kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) sD).getD sD

/-- The transition from `sD` to `sD'` is within the guarantee of no context: it ends an authority
held by a frame that no context has. -/
theorem sD_no_guar (d : Nat) : ¬ GuarOf d sD sD' := fun hg => by
  have hstk : 99 ∉ sD.1.1.stk d := fun h =>
    absurd (SC.mem_frames_of h) (by decide +kernel : 99 ∉ sD.1.1.frames)
  obtain ⟨y', hy', ha', -⟩ := hg.auth 3 deadAuth 99 (by decide +kernel) rfl hstk
  have hoff : OptP (sD'.1.1.A[3]?) (fun y => y.active = false) False := by decide +kernel
  rw [hy'] at hoff
  rw [show y'.active = false from hoff] at ha'
  cases ha'

/-- **Witness: `ends`, asked of every state, fails for the rely read from the rights** (B1.7,
P33; C7; Spec 1 §49.8, §73). From `sD` the context end of context 2 is a successful step of the
safe instance. It ends the authority that a frame of no context holds: the transition is within
the guarantee of no context, hence within the rely of no context, and the condition `ends` of
`Accepted` fails for the judgments of the central witness. The state `sD` violates the kernel
invariant: no execution reaches it. -/
theorem witness_ends_all_states (pm : ProviderMeta) :
    (I pm).step .terminate 2 ((), ()) sD sD' ∧ (∀ c, ¬ RelyOf c sD sD') ∧ ¬ KInvCA sD.1.1 ∧
    ¬ (∀ c d, (c = 0 ∨ c = 1 ∨ c = 2) → (d = 0 ∨ d = 1 ∨ d = 2) → d ≠ c →
      ∀ (o : (I pm).Obs (I pm).finishReq) (s s' : EState),
        (I pm).step (I pm).finishReq d o s s' → (J pm c).rely s s') := by
  have hobs : ObsStep kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) sD sD' :=
    obsStep?_getD (by decide +kernel)
  have hq : sD.1.2.1 = [] := (by decide +kernel : RFact.quiet.den sD.1)
  have hstep : (I pm).step .terminate 2 ((), ()) sD sD' := safe_terminate_quiet hobs hq
  have hno : ∀ c, ¬ RelyOf c sD sD' := fun c ⟨d, _, hg⟩ => sD_no_guar d hg
  refine ⟨hstep, hno, fun hk => ?_, fun h => hno 1 (h 1 2 (.inr (.inl rfl)) (.inr (.inr rfl))
    (by decide) ((), ()) sD sD' hstep)⟩
  exact absurd (hk.parts.2.1.holders 3 deadAuth (by decide +kernel) rfl)
    (by decide +kernel : ¬ HolderLive sD.1.1.flat (.frame 99))

/-- The state after the creations, in which the local stack of context 2 is that of context 1:
the two contexts have the same frame. It violates C3. -/
def sS : EState :=
  (({ AWC.cfgA.st.1.1 with
      C := AWC.cfgA.st.1.1.C.modify 2 fun x => { x with stack := AWC.cfgA.st.1.1.stk 1 } },
    AWC.cfgA.st.1.2), AWC.cfgA.st.2)

/-- The state after the context end of context 2, taken from `sS`. -/
def sS' : EState :=
  (obsStep? kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) sS).getD sS

/-- The facts of `A₁` hold in `sS`. -/
theorem facts_sS (e : Env) : A₁.den e sS := by
  intro f hf
  simp only [A₁, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact (by decide +kernel : (RFact.held 1 1).den sS.1)
  · exact (by decide +kernel : RFact.quiet.den sS.1)
  · exact (by decide +kernel : (RFact.exer 1 .observe 1).den sS.1)
  · exact (by decide +kernel : (RFact.init 1).den sS.1)
  · exact (by decide +kernel : (RFact.exer 1 .observe 3).den sS.1)

/-- **Witness: a state from which the context end of a context breaks a fact of another** (B1.7,
P33; C3, C7). In `sS` the facts of `A₁` hold, and the contexts 1 and 2 have the same frame. The
context end of context 2 is a successful step of the safe instance from `sS`; after it, context 1
no longer holds the authority 1. Hence the facts of `A₁`, read without the kernel invariant, are
stable under no rely that contains this transition, and nothing is derived from them: `ends`,
asked of every state, and the stability of these facts cannot both hold. The state `sS` violates
the kernel invariant: no execution reaches it. Read on the states of the invariant, `A₁` is
stable (`SState.inv_rely`) and the configuration is accepted
(`witness_central_acceptedInv`). -/
theorem witness_end_breaks_fact (pm : ProviderMeta) :
    (∀ e, A₁.den e sS) ∧ (I pm).step .terminate 2 ((), ()) sS sS' ∧
    ¬ (RFact.held 1 1).den sS'.1 ∧ ¬ KInvCA sS.1.1 ∧
    ∀ Jd : Judgment (I pm) Nat, Jd.rely sS sS' → ¬ Stable Jd A₁.den ∧
      ∀ (rdy : Prop) (p : Prog (I pm)) (Post : APred (I pm)) (O : List Nat),
        ¬ Derives Jd (R pm) 1 rdy A₁.den p Post O := by
  have hobs : ObsStep kAtomic mutexLayout K₀ OW42.T OW42.D .terminate 2 ((), ()) sS sS' :=
    obsStep?_getD (by decide +kernel)
  have hq : sS.1.2.1 = [] := (by decide +kernel : RFact.quiet.den sS.1)
  have hafter : ¬ (RFact.held 1 1).den sS'.1 := by decide +kernel
  have hN : ¬ A₁.den Env.empty sS' := fun h => hafter (h _ (List.mem_cons_self ..))
  refine ⟨facts_sS, safe_terminate_quiet hobs hq, hafter, fun hk => ?_, fun Jd hr =>
    ⟨fun hst => hN (hst Env.empty sS sS' (facts_sS _) hr),
      fun _ _ _ _ => Derives.not_of_unstable (facts_sS Env.empty) hr hN⟩⟩
  exact absurd hk.parts.1.nodup (by decide +kernel : ¬ sS.1.1.frames.Nodup)

/-! ## A rejected twin (B1.7, P31, P34; Spec 1 §43, §66) -/

/-- The body of context 2, reading the leaf 3 through the authority 1, which context 1 holds. -/
def twin₂ : Prog AWC.I :=
  .seq (.op (fun _ => ⟨.kernel (.read 1 [3]) (), rfl⟩) (fun _ => 0) (some 0) .trap)
    (.op (fun env => ⟨.store 2 [1] (some .release) (fun _ => env 0), rfl⟩) (fun _ => 0) none
      .trap)

/-- The program of the central witness, with the body `twin₂` for context 2. -/
def progT : Prog AWC.I :=
  bseq [owOp tyB OW42.T OW42.D (.kernel (.derive 0 [1, 3] .observe) ()),
    owOp tyB OW42.T OW42.D (.kernel (.derive 0 [1, 3] .observe) ()),
    .spawn (fun _ => ⟨.spawn [1] [], rfl⟩) .trap AWC.body₁ (some 0),
    .spawn (fun _ => ⟨.spawn [2] [], rfl⟩) .trap twin₂ (some 1)]

/-- The configuration after the creations of the twin program. -/
def cfgT₀ : Config AWC.I :=
  owFinal tyB OW42.T OW42.D OW42.V0 progT AWC.creations .localStop

/-- One move of context 2. -/
def mvT : List (Move AWC.I) := [owMv tyB OW42.T OW42.D 2]

/-- The configuration after the first control step of context 2. -/
def cfgT : Config AWC.I := AWC.X.efinal (noRealFail AWC.I) AWC.R .localStop cfgT₀ mvT

/-- The trace of that step. -/
def trT : List (StepLabel AWC.I × Config AWC.I) :=
  AWC.X.etrace (noRealFail AWC.I) AWC.R .localStop cfgT₀ mvT

/-- **Witness: a body that reads through an authority its context does not hold is not accepted**
(B1.7, P31, P34; Spec 1 §43, §66.2; C2). The twin of the central witness: context 2 reads the
leaf 3 through the authority 1, which context 1 holds. The executor follows the creations, then
one control step of context 2, which is then in front of the read. The authority 1 is not
exercisable in the view of context 2 (Spec 1 §43): the read is of class `reject` for every
observation (Spec 1 §66.2), in the instance and in the safe instance, and context 2 has not
completed its body. Hence the configuration after the creations is accepted from the states of
no invariant, with `Ready`, for the judgments of the central witness, whatever exit states and
protocol premises: `acceptedInv_transport` would exclude this pending request. The accepted
twin is `witness_central_acceptedInv`. -/
theorem witness_twin_rejected (pm : ProviderMeta) :
    owOk tyB OW42.T OW42.D OW42.V0 progT AWC.creations .localStop = true ∧
    AWC.X.eok (noRealFail AWC.I) AWC.R .localStop cfgT₀ mvT = true ∧
    cfgT.Fronts 2 (.kernel (.read 1 [3]) ()) ∧
    ¬ (cfgT.st.1.1.view 2).ExercisableAt 1 .observe ∧
    cfgT.PendingReject 2 ∧ (cfgT.image (sm pm)).PendingReject 2 ∧
    ∀ (PC : Nat → Nat → Prop) (Posts : Nat → APred (I pm)) (Inv : EState → Prop),
      ¬ AcceptedInv (J pm) (R pm) True (fun c => c = 0 ∨ c = 1 ∨ c = 2) PC (fun _ => [.finish])
        Posts Inv (cfgT₀.image (sm pm)) := by
  have hok₀ : owOk tyB OW42.T OW42.D OW42.V0 progT AWC.creations .localStop = true := by
    decide +kernel
  have hok : AWC.X.eok (noRealFail AWC.I) AWC.R .localStop cfgT₀ mvT = true := by decide +kernel
  have hrun : ERun (noRealFail AWC.I) AWC.R .localStop cfgT₀ trT cfgT :=
    IExec.erun_of_ok AWC.X (noRealFail AWC.I) AWC.R hok
  have hf : cfgT.Fronts 2 (.kernel (.read 1 [3]) ()) := fronts_of_front? (by rfl)
  have hne : ¬ (cfgT.st.1.1.view 2).ExercisableAt 1 .observe := by decide +kernel
  have hrej : ∀ o, AWC.I.reject (.kernel (.read 1 [3]) ()) 2 o cfgT.st := fun _ =>
    .inr ⟨.reject, .reject fun hp => hne hp.exercisable, rfl⟩
  have hpr : cfgT.PendingReject 2 := ⟨_, hf, hrej⟩
  have hprS : (cfgT.image (sm pm)).PendingReject 2 := (pending_safe (pm := pm) cfgT 2).2.2.2.1 hpr
  refine ⟨hok₀, hok, hf, hne, hpr, hprS, fun PC Posts Inv hacc => ?_⟩
  have hlen : (obsRecs cfgT₀.st trT).length = 0 := by decide +kernel
  have hnil : obsRecs cfgT₀.st trT = [] := List.eq_nil_of_length_eq_zero hlen
  have hend : EndsSafe pm kAtomic mutexLayout (obsRecs cfgT₀.st trT) := fun x hx => by
    rw [hnil] at hx; cases hx
  have hthr : ∃ (p : Prog AWC.I) (k : List (Kont AWC.I)) (e : Env),
      cfgT.thr 2 = some ⟨.run p, k, e, false⟩ := ⟨_, _, _, rfl⟩
  obtain ⟨p, k, e, hthr⟩ := hthr
  obtain ⟨th, hth, env, h | h⟩ := (acceptedInv_transport_recs (Φ := AWC.Φ) (Ψ := AWC.Φ)
    (rely := RelyOf) (guar := GuarOf) trivial hacc hrun
    (fun x hx => by rw [hnil] at hx; cases hx) hend).2.2.2 2 hprS
  all_goals
    rw [thr_image, hthr] at hth
    obtain rfl := Option.some.inj hth
    cases (congrArg Thread.focus h)

end ACS

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/AcceptNoUncovered.lean`

```lean
import Ern.ControlFlow.AcceptCentralChecks
import Ern.ControlFlow.ObsStoreObserved

/-!
# No uncovered effect on an observed leaf, at the request point

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4 and
section B1.7 (P34). The design text is not normative; the frozen specifications prevail.

* `NoUncoveredAt`: at a request point, in every state of the analysis state and for every
  successor, the request has no uncovered effect on an observed leaf. It is posed beside the
  formation contract of the judgment, which does not read the state. It is an explicit
  restriction of the fragment, not a rejection rule.
* `noUncoveredAt_of_ruleForm`: it holds, from every analysis state, for the requests of the
  forms of the instance rules. `noUncoveredAt_store_iff`: for the O8 `store` it holds exactly
  when the target is not observed or no state of the analysis state has a successor.
* `orun_observedFree`: the statement that consumes it along a run, from `step_observedFree`.
* `ACS.witness_noUncovered`: the request points and the runs of the bodies of the central
  witness; the creation prefix, whose context creations `step_observedFree` does not treat.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Def

variable (pm : ProviderMeta) (ks : KShared) [DecidablePred ks.toK.SharedMutable]
  (L : MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV)

/-- **Named premise at the request point** (B1.4.1.4; B1.7, P34): in every state of the analysis
state `A`, and for every successor by the request of context `c`, the request has no uncovered
effect on an observed leaf (`NoUncoveredObservedEffect`). The formation contract of the judgment
reads the request only; this premise reads the pair of the analysis state and the request. It
restricts the fragment; it is not a rejection rule. -/
def NoUncoveredAt (c : Nat) (A : APred (safeInterface pm ks L K T D))
    (req : Env → ReqOf (safeInterface pm ks L K T D) .plain) : Prop :=
  ∀ e s, A e s → ∀ (o : OObs ks K (req e).1) (s' : EState),
    SafeObsStep pm ks L K T D (req e).1 c o s s' →
    NoUncoveredObservedEffect ks (req e).1 s.1 s'.1

end Def

/-- The forms of the requests of the instance rules (B1.7, P34): ordinary read, ordinary write,
write of a shared region, `readShared`, `store`, RMW and compare-and-exchange. -/
def EReq.ruleForm : EReq → Bool
  | .kernel (.read ..) _ => true
  | .kernel (.write ..) _ => true
  | .kernel (.writeShared ..) _ => true
  | .readShared .. => true
  | .store .. => true
  | .rmw .. => true
  | .cas .. => true
  | _ => false

/-- A request of a form of the instance rules has no uncovered effect on an observed leaf
(B1.4.1.4): none is an O8 `store`, a transfer, an `issue` or a by-value context creation. -/
theorem noUncovered_of_ruleForm {ks : KShared} {r : EReq} (h : r.ruleForm = true)
    (s s' : RefState) : NoUncoveredObservedEffect ks r s s' := by
  cases r with
  | kernel op w =>
    cases op <;>
      first
      | (unfold NoUncoveredObservedEffect; trivial)
      | (simp [EReq.ruleForm] at h)
  | _ =>
    first
    | (unfold NoUncoveredObservedEffect; trivial)
    | (simp [EReq.ruleForm] at h)

section Facts

variable {pm : ProviderMeta} {ks : KShared} [DecidablePred ks.toK.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {c : Nat}
  {A : APred (safeInterface pm ks L K T D)}

/-- **`NoUncoveredAt` holds for the requests of the forms of the instance rules** (B1.4.1.4;
B1.7, P34), from every analysis state: the premise constrains none of them. -/
theorem noUncoveredAt_of_ruleForm {req : Env → ReqOf (safeInterface pm ks L K T D) .plain}
    (h : ∀ e, (req e).1.ruleForm = true) : NoUncoveredAt pm ks L K T D c A req :=
  fun e s _ _ s' _ => noUncovered_of_ruleForm (h e) s.1 s'.1

/-- **`NoUncoveredAt` for the O8 `store`** (B1.4.1.4; Spec 1 §65): it holds exactly when the
target is not an observed leaf, or no state of the analysis state has a successor by the
request. On an observed target it holds only where the request never succeeds. -/
theorem noUncoveredAt_store_iff {a p : Nat} :
    NoUncoveredAt pm ks L K T D c A (fun _ => ⟨.kernel (.store a p) (), rfl⟩) ↔
      (¬ Observed ks p ∨ ∀ e s, A e s →
        ∀ (o : OObs ks K (.kernel (.store a p) ())) (s' : EState),
          ¬ SafeObsStep pm ks L K T D (.kernel (.store a p) ()) c o s s') :=
  ⟨fun h =>
    if hp : Observed ks p then .inr fun e s hA o s' hs => (h e s hA o s' hs) hp else .inl hp,
    fun h e s hA o s' hs => h.elim id fun hn => absurd hs (hn e s hA o s')⟩

end Facts

section Chain

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- **The statement that consumes the premise along a run** (B1.4.1.4; C36; Spec 1 §65, §77):
when every operation step of a run of the instance is of a family that `domFam` treats and has no
uncovered effect on an observed leaf, the property that no observed leaf holds an active derived
authority is kept from the first state to the last. Each step is `step_observedFree`. Fragment:
no frame entry, allocation, context creation or transfer. -/
theorem orun_observedFree {P : RealParams (obsInterface ks L K T D)}
    {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
    {cfg cfg' : Config (obsInterface ks L K T D)}
    {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))}
    (h : ERun P R pol cfg tr cfg')
    (hs : ∀ x ∈ obsRecs cfg.st tr, domFam (eLabel x.req x.ctx x.obs.1) ≠ .other ∧
      NoUncoveredObservedEffect ks x.req x.pre.1 x.post.1)
    (hf : ∀ l, Observed ks l → ¬ StoredAccess cfg.st.1.1 l) :
    ∀ l, Observed ks l → ¬ StoredAccess cfg'.st.1.1 l := by
  induction h with
  | nil => exact hf
  | @cons cfg cfg₁ cfg₂ l tr hst _ ih =>
    cases l with
    | ctl c =>
      refine ih (fun x hx => hs x hx) ?_
      rw [estep_ctl_state hst.2 id]
      exact hf
    | fail c r o =>
      refine ih (fun x hx => hs x hx) ?_
      rw [estep_ctl_state hst.2 id]
      exact hf
    | op c r o w =>
      have he : ObsStep ks L K T D r c o cfg.st cfg₁.st := hst.2.op_state
      obtain ⟨hfam, hn⟩ := hs ⟨c, r, o, cfg.st, cfg₁.st⟩ (List.mem_cons_self ..)
      exact ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (step_observedFree he hfam hn hf)

end Chain

namespace ACS

/-- The holder of an authority is a frame. -/
def framed (y : Authority) : Bool :=
  match y.holder with
  | .frame _ => true
  | .place _ => false

/-- After the creations, no place holds an authority. -/
theorem cfgA_no_stored (l : Nat) : ¬ StoredAccess AWC.cfgA.st.1.1 l := by
  rintro ⟨b, -, hb⟩
  obtain ⟨y, hy, -, -, hh⟩ := storedBy_iff.1 hb
  have hall : (AWC.cfgA.st.1.1.A.all framed) = true := by decide +kernel
  have hfr := List.all_eq_true.1 hall y (List.mem_of_getElem? hy)
  unfold framed at hfr
  rw [hh] at hfr
  cases hfr

/-- **Witness: the premise at the request points of the central witness, and what consumes it**
(B1.4.1.4; B1.7, P34; C36). The four request points of the two accepted bodies satisfy
`NoUncoveredAt` from their analysis states: their requests are of the forms of the instance
rules. Every operation step of the runs of the bodies, with the observed value 0 and with the
observed value 1, has a request of these forms, hence no uncovered effect on an observed leaf,
and is of a family that `domFam` treats: `orun_observedFree` carries to the last state the
property that no observed leaf holds an active derived authority. The creation prefix is not in
its fragment: its two `derive` are of the family `keeps`, its two context creations of no treated
family; the property is read directly on the state after the creations, where no place holds an
authority. -/
theorem witness_noUncovered (pm : ProviderMeta) {v : Nat} (hv : v = 0 ∨ v = 1) :
    NoUncoveredAt pm kAtomic mutexLayout K₀ OW42.T OW42.D 1 A₁.inv
      (fun _ => ⟨.readShared 1 1 .acquire, rfl⟩) ∧
    NoUncoveredAt pm kAtomic mutexLayout K₀ OW42.T OW42.D 1 B₁.inv
      (fun env => ⟨.store 1 [3] none (fun _ => env 0), rfl⟩) ∧
    NoUncoveredAt pm kAtomic mutexLayout K₀ OW42.T OW42.D 2 A₂.inv
      (fun _ => ⟨.kernel (.read 2 [3]) (), rfl⟩) ∧
    NoUncoveredAt pm kAtomic mutexLayout K₀ OW42.T OW42.D 2 B₂.inv
      (fun env => ⟨.store 2 [1] (some .release) (fun _ => env 0), rfl⟩) ∧
    (∀ x ∈ obsRecs AWC.cfgA.st (AWC.restTr v), x.req.ruleForm = true ∧
      domFam (eLabel x.req x.ctx x.obs.1) ≠ .other ∧
      NoUncoveredObservedEffect kAtomic x.req x.pre.1 x.post.1) ∧
    (owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop).map
      (fun x => domFam (eLabel x.req x.ctx x.obs.1)) = [.keeps, .keeps, .other, .other] ∧
    (∀ l, Observed kAtomic l → ¬ StoredAccess AWC.cfgA.st.1.1 l) ∧
    ∀ l, Observed kAtomic l → ¬ StoredAccess (fin v).st.1.1 l := by
  have hall : ((obsRecs AWC.cfgA.st (AWC.restTr v)).all fun x =>
      x.req.ruleForm && decide (domFam (eLabel x.req x.ctx x.obs.1) ≠ .other)) = true := by
    rcases hv with rfl | rfl <;> decide +kernel
  have hrecs : ∀ x ∈ obsRecs AWC.cfgA.st (AWC.restTr v), x.req.ruleForm = true ∧
      domFam (eLabel x.req x.ctx x.obs.1) ≠ .other ∧
      NoUncoveredObservedEffect kAtomic x.req x.pre.1 x.post.1 := fun x hx => by
    have h := List.all_eq_true.1 hall x hx
    rw [Bool.and_eq_true] at h
    exact ⟨h.1, of_decide_eq_true h.2, noUncovered_of_ruleForm h.1 _ _⟩
  refine ⟨noUncoveredAt_of_ruleForm fun _ => rfl, noUncoveredAt_of_ruleForm fun _ => rfl,
    noUncoveredAt_of_ruleForm fun _ => rfl, noUncoveredAt_of_ruleForm fun _ => rfl, hrecs,
    by decide +kernel, fun l _ => cfgA_no_stored l, ?_⟩
  have hrun : ERun (noRealFail AWC.I) AWC.R .localStop AWC.cfgA (AWC.restTr v) (fin v) :=
    IExec.erun_of_ok AWC.X (noRealFail AWC.I) AWC.R (rest_ok hv)
  generalize fin v = cfg' at hrun ⊢
  exact orun_observedFree hrun (fun x hx => (hrecs x hx).2) fun l _ => cfgA_no_stored l

end ACS

end Ern.ControlFlow
```


#### `formal/Ern/ControlFlow/AcceptCentralCompose.lean`

```lean
import Ern.ControlFlow.AcceptCentralChecks
import Ern.ControlFlow.SafeComposeWitnesses

/-!
# The composition on the central witness, from its acceptance

Exploratory formalization of the design text of the evaluation model, section B1.8 (P36, P37),
with C51 and C52. The design text is not normative; the frozen specifications prevail.

* `ow_acceptedInv_compose`: on a run of the witness base that is a creation prefix followed by
  the run of bodies accepted from the states of an invariant, the hypothesis of composition and
  `SafeConcurrentTrace`, under the nine named premises on the graph.
* `ACS.creations_safeSteps`: the creation prefix of the central witness satisfies the hypothesis
  of composition.
* `ACS.central_exec`, `ACS.central_ctl`: the execution of the central witness with its graph,
  and the condition on the controller leaves.
* `ACS.witness_central_composed`: on the execution of the central witness and its graph, the
  hypothesis of composition, `SafeConcurrentTrace` and the absence of race, from the acceptance
  of the two bodies.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Base

variable {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore}
  {p : Prog (owI ty T D)} {ms : List (Move (owI ty T D))} {pol : TrapPolicy}
  {cfg : Config (owI ty T D)}

/-- **Composition from an accepted configuration, on a run of the witness base** (B1.8, P36,
P37; C51). The run is a creation prefix, which satisfies the hypothesis of composition, followed
by a run from the configuration `m₀`, accepted from the states of an invariant, whose recorded
steps observe valid values and whose context ends satisfy the restrictions. Then the steps of
the whole run satisfy the hypothesis of composition (`acceptedInv_safeSteps`) and, under the
nine named premises on the graph, the execution is a `SafeConcurrentTrace`
(`acceptedInv_safeConcurrentTrace`). -/
theorem ow_acceptedInv_compose {E U S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
    {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E} {Φ Ψ : Nat → Nat → Prop}
    {rely guar : Nat → EState → EState → Prop} {rdy : Prop} {Sc : Nat → Prop}
    {PC : Nat → Nat → Prop}
    {k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D))}
    {Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D)}
    {Inv : EState → Prop} {ms₁ : List (Move (owI ty T D))}
    {tr₂ : List (StepLabel (owI ty T D) × Config (owI ty T D))} {m₀ : Config (owI ty T D)}
    (hr : rdy)
    (hx : OExecution (noRealFail (owI ty T D))
      (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol atomicStatics V₀ p
      (owTrace ty T D V₀ p ms pol) cfg G ρ)
    (htr : owTrace ty T D V₀ p ms pol = owTrace ty T D V₀ p ms₁ pol ++ tr₂)
    (hm₀ : ERun (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      (owInit ty T D V₀ p) (owTrace ty T D V₀ p ms₁ pol) m₀)
    (hpre : SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms₁ pol))
    (hacc : AcceptedInv
      (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
        (resDom kAtomic Φ))
      (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀ Posts Inv
      (m₀.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D)))
    (hrecs : ∀ x ∈ obsRecs m₀.st tr₂, x.ObsOK Φ ∧ x.ReadOKO kAtomic Φ)
    (hend : EndsSafe pm kAtomic mutexLayout (obsRecs m₀.st tr₂))
    {A : AccessData G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ} (h₁ : G.OrderLegal)
    (h₂ : StepOrders kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₃ : UnitLeaf kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₄ : ConfinedExcl kAtomic (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)))
    (h₅ : ConfinedHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₆ : SyncOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₇ : HandoffOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₈ : LifetimeOrdered G A) (h₉ : LockEdge G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ) :
    SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms pol) ∧
    SafeConcurrentTrace pm kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ A := by
  have hmid : ∀ m, ERun (noRealFail (owI ty T D))
      (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      (obsInit kAtomic mutexLayout (rawK (gK ty)) T D atomicStatics V₀ p)
      (owTrace ty T D V₀ p ms₁ pol) m →
      AcceptedInv
        (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
          (resDom kAtomic Φ))
        (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀ Posts Inv
        (m.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D)) ∧
      DomHyp
        (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
          (resDom kAtomic Φ)) m.st (safeTrace pm tr₂) ∧
      EndsSafe pm kAtomic mutexLayout (obsRecs m.st tr₂) := fun m hm => by
    obtain rfl : m₀ = m := erun_end_unique hm₀ hm
    exact acceptedInv_mid_recs hacc hrecs hend
  refine ⟨?_, acceptedInv_safeConcurrentTrace hr hx htr hpre hmid h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉⟩
  have hrun := hx.pre
  rw [htr] at hrun
  show SafeSteps pm kAtomic mutexLayout
    (obsRecs (owInit ty T D V₀ p).st (owTrace ty T D V₀ p ms pol))
  rw [htr]
  exact acceptedInv_safeSteps hr hrun hpre hmid

end Base

namespace ACS

/-- The projected labels of the creation prefix of the central witness (C4; Spec 1 §60). -/
def lblsP : List Label :=
  [.kernel 0 (.derive 0 [1, 3] .observe), .kernel 0 (.derive 0 [1, 3] .observe),
   .spawn 0 [1] [], .spawn 0 [2] []]

/-- The projection of the creation prefix is `lblsP`. -/
theorem labelsP_eq :
    oprojLabels (owTrace tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop) =
      lblsP := by
  decide +kernel

/-- **The creation prefix of the central witness satisfies the hypothesis of composition**
(B1.8, P36; C22, C35, C51 item 1): its two `derive` and its two context creations are
encapsulated steps, with no ordinary access to an `Atomic` unit and no inherited restriction to
check. The judgment derives no creation: this is checked on the four steps. -/
theorem creations_safeSteps {pm : ProviderMeta} :
    SafeSteps pm kAtomic mutexLayout
      (owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop) := by
  have hls : ∀ i lbl,
      ((owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop).map fun x =>
        eLabel x.req x.ctx x.obs.1)[i]? = some lbl →
      LStep kAtomic mutexLayout lbl
        (owNamed tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop i)
        (owNamed tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop (i + 1)) :=
    ochain_lstep (obsRecs_chain (owPreExec AWC.creations_ok))
  have hmap : ((owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop).map
      fun x => eLabel x.req x.ctx x.obs.1) = lblsP := (obsRecs_labels _ _).trans labelsP_eq
  rw [hmap] at hls
  have hrun : EncapRun pm kAtomic mutexLayout
      (owNamed tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop) lblsP := by
    refine encapRun_of_steps fun i hi lbl hlb => ⟨?_, hls i lbl hlb⟩
    match i, hi with
    | 0, _ => cases hlb; encap_step
    | 1, _ => cases hlb; encap_step
    | 2, _ => cases hlb; encap_step
    | 3, _ => cases hlb; encap_step
  exact ow_safeSteps (owPreExec AWC.creations_ok) (labelsP_eq ▸ hrun) (by decide +kernel)
    (by decide +kernel)

/-- The schedule of the central witness is the creations followed by the moves of the bodies. -/
theorem sched_split : OW42.sched 0 = AWC.creations ++ AWC.rest 0 := rfl

/-- The trace of the central witness is the trace of the creations followed by the trace of the
bodies from the configuration after the creations. -/
theorem tr_split :
    OW42.tr 0 =
      owTrace tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop ++ AWC.restTr 0 := by
  show AWC.X.etrace (noRealFail AWC.I) AWC.R .localStop
    (owInit tyB OW42.T OW42.D OW42.V0 OW42.prog) (OW42.sched 0) = _
  rw [sched_split]
  exact IExec.etrace_append AWC.X (noRealFail AWC.I) AWC.R AWC.creations_ok (rest_ok (.inl rfl))

/-- The run of the central witness that observes 0 is an execution with its graph (C26, C51). -/
theorem central_exec :
    OExecution (noRealFail (owI tyB OW42.T OW42.D))
      (obsResult kAtomic mutexLayout (rawK (gK tyB)) OW42.T OW42.D) .localStop atomicStatics
      OW42.V0 OW42.prog (OW42.tr 0) (OW42.fin 0) (GW42.G true 0).toGraph GW42.K := by
  have hok : owOk tyB OW42.T OW42.D OW42.V0 OW42.prog (OW42.sched 0) .localStop = true := by
    decide +kernel
  have hcons : (GW42.G true 0).toGraph.EventConsistent := by decide +kernel
  exact owExec [(2, 1), (3, 2)] hok hcons (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- The condition on the controller leaves, on the central witness (C22). -/
theorem central_ctl : CtlAtomic kAtomic mutexLayout (OW42.σ 0) (oprojLabels (OW42.tr 0)) :=
  ctlAtomic_of_check (by decide +kernel)

set_option synthInstance.maxSize 4096 in
/-- **Witness: the composition on the central witness, from its acceptance** (B1.8, P36, P37;
C51, C52). The execution of the central witness that observes 0 and its graph. Its trace is the
creation prefix followed by the run of the two bodies from the configuration after the
creations. The prefix satisfies the hypothesis of composition (`creations_safeSteps`); the
configuration is accepted with `Ready` from the states of the kernel invariant
(`witness_central_acceptedInv`); the recorded steps of the bodies observe valid values; the run
has no context end. Hence every step satisfies the hypothesis of composition
(`acceptedInv_safeSteps`), and, the nine named premises being checked on the graph, the
execution is a `SafeConcurrentTrace` (`acceptedInv_safeConcurrentTrace`). With the
correspondences of the accesses, of the orders and of the lifetimes and the atomicity of the
controller, checked on the graph, no two events are in a race (C52). The premise on the
`Synchronized` storage (C51 item 2(d)) is checked on the graph, not deduced: the
`release`/`acquire` exchange on the unit of leaf 1 orders the write and the read of leaf 3. -/
theorem witness_central_composed {pm : ProviderMeta} (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) :
    SafeSteps pm kAtomic mutexLayout
      (owSteps tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations .localStop) ∧
    SafeSteps pm kAtomic mutexLayout (OW42.steps 0) ∧
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K OW42.dat0 ∧
    ∀ a b, ¬ (GW42.G true 0).toGraph.Race a b := by
  have hex := central_exec
  have hso : StepOrders kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K :=
    stepOrders_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hul : UnitLeaf kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K :=
    unitLeaf_of_check (listK_none (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  obtain ⟨hs, hS⟩ := ow_acceptedInv_compose (pm := pm) (m₀ := AWC.cfgA) (tr₂ := AWC.restTr 0)
    (Φ := AWC.Φ) (Ψ := AWC.Φ) (rely := RelyOf) (guar := GuarOf) (A := OW42.dat0) trivial hex
    tr_split (owPreExec AWC.creations_ok) creations_safeSteps
    (witness_central_acceptedInv pm PC h₁ h₂) (rest_recs (.inl rfl))
    (rest_endsSafe pm (.inl rfl)) (orderLegal_of_check (by decide +kernel)) hso hul
    (confinedExcl_of_check [4] 3 kAtomic_conf (by decide +kernel) (by decide +kernel))
    (confinedHandoff_of_check (by decide +kernel)) (syncOrdered_of_check (by decide +kernel))
    (handoffOrdered_of_check (by decide +kernel))
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩ (lockEdge_none (by decide +kernel))
  have hq1 : CorrQ1 (GW42.G true 0).toGraph (oprojLabels (OW42.tr 0)) GW42.K OW42.dat0 := by
    unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders (OW42.σ 0) (oprojLabels (OW42.tr 0))
      (GW42.G true 0).toGraph GW42.K OW42.dat0 :=
    corrQ2_of_check (listK_none (by decide +kernel)) (by decide +kernel)
  have hq3 : CorrQ3 OW42.dat0 := by unfold CorrQ3; decide +kernel
  exact ⟨creations_safeSteps, hs, hS,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl hex.corresponds hS hq1 hq2 hq3 central_ctl⟩

end ACS

end Ern.ControlFlow
```


### Assemblage — `AcceptTransferWitness`

| Témoin | Ce qu'il exécute | Théorèmes appliqués |
|---|---|---|
| `ACS.witness_central_vcoherent` | l'exécution du témoin central qui observe 0 | `ow_acceptedInv_vcoherence_ext` (d'où `accepted_vcoherence_ext`, `vcoherence_ext`) ; les vérificateurs de `VEffectsCheck` |
| `XA.witness_transfer_not_accepted` | le programme de `XW` après ses créations, le lecteur d'abord | `acceptedInv_transport` |
| `XA.witness_transfer_read_not_ready` | l'exécution de `XW` jusqu'à la lecture de la feuille 5 | `not_opPrem_read_store`, `RelyOf.of_store` |

#### `formal/Ern/ControlFlow/AcceptTransferWitness.lean`

```lean
import Ern.ControlFlow.AcceptCentralCompose
import Ern.ControlFlow.AcceptStoreLimit
import Ern.ControlFlow.VTransferWitnessOrder

/-!
# Acceptance and the moves of content: assembly

Exploratory formalization of the design text of the evaluation model, section B1.8 (P36, P37),
section B1.7 (P31, P33) and section B1.4.1.4. The design text is not normative; the frozen
specifications prevail.

* `ow_acceptedInv_vcoherence_ext`: on a run of the witness base that is a creation prefix
  followed by the run of bodies accepted from the states of an invariant, the coherence of the
  logical store with the moves of content (`accepted_vcoherence_ext`).
* `ACS.witness_central_vcoherent`: it applies to the central witness, whose bodies are accepted;
  no step of that execution has an effect of content on a leaf that is not observed, and the
  four statements bear on no pair of its steps.
* `XA.witness_transfer_not_accepted`: the witness of a transfer between two contexts is not
  accepted with `Ready` after its creations: under the schedule in which the reader runs before
  the transfer, its read is of class `reject`.
* `XA.witness_transfer_read_not_ready`: in front of that read in the run of the witness, where
  the read succeeds, the configuration is accepted with `Ready` for no family of judgments
  whose rely keeps no content of the logical store.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Base

variable {ty : Nat → Nat} {T : TypeContracts} {D : DeferredV} {V₀ : VStore}
  {p : Prog (owI ty T D)} {ms : List (Move (owI ty T D))} {pol : TrapPolicy}
  {cfg : Config (owI ty T D)}

/-- **The coherence of the logical store with the moves of content, from a configuration
accepted from the states of an invariant, on a run of the witness base** (B1.8, P36, P37;
B1.4.1.4; C51). The hypotheses of `ow_acceptedInv_compose`, the condition on the controller
leaves and the named premises `VEffectCorr`, `EffectHandoff`, `ValidityOnce` and `VFrame` give
the four statements of `VCoherent`, by `accepted_vcoherence_ext` applied to the judgments read
from the states of the invariant. -/
theorem ow_acceptedInv_vcoherence_ext {E U S : Type} {pm : ProviderMeta} {Rc : CtlOrders}
    {G : Events.Graph E Nat U Nat S} {ρ : StepEvents E} {Φ Ψ : Nat → Nat → Prop}
    {rely guar : Nat → EState → EState → Prop} {rdy : Prop} {Sc : Nat → Prop}
    {PC : Nat → Nat → Prop}
    {k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D))}
    {Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty)) T D)}
    {Inv : EState → Prop} {ms₁ : List (Move (owI ty T D))}
    {tr₂ : List (StepLabel (owI ty T D) × Config (owI ty T D))} {m₀ : Config (owI ty T D)}
    (hr : rdy)
    (hx : OExecution (noRealFail (owI ty T D))
      (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol atomicStatics V₀ p
      (owTrace ty T D V₀ p ms pol) cfg G ρ)
    (htr : owTrace ty T D V₀ p ms pol = owTrace ty T D V₀ p ms₁ pol ++ tr₂)
    (hm₀ : ERun (noRealFail (owI ty T D)) (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      (owInit ty T D V₀ p) (owTrace ty T D V₀ p ms₁ pol) m₀)
    (hpre : SafeSteps pm kAtomic mutexLayout (owSteps ty T D V₀ p ms₁ pol))
    (hacc : AcceptedInv
      (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
        (resDom kAtomic Φ))
      (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀ Posts Inv
      (m₀.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D)))
    (hrecs : ∀ x ∈ obsRecs m₀.st tr₂, x.ObsOK Φ ∧ x.ReadOKO kAtomic Φ)
    (hend : EndsSafe pm kAtomic mutexLayout (obsRecs m₀.st tr₂))
    {A : AccessData G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ} (h₁ : G.OrderLegal)
    (h₂ : StepOrders kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₃ : UnitLeaf kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₄ : ConfinedExcl kAtomic (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)))
    (h₅ : ConfinedHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₆ : SyncOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₇ : HandoffOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)) G ρ)
    (h₈ : LifetimeOrdered G A) (h₉ : LockEdge G (oprojLabels (owTrace ty T D V₀ p ms pol)) ρ)
    (h12 : CtlAtomic kAtomic mutexLayout (owNamed ty T D V₀ p ms pol)
      (oprojLabels (owTrace ty T D V₀ p ms pol)))
    (hec : VEffectCorr kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (owSteps ty T D V₀ p ms pol) ρ)
    (heh : EffectHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol)
      (owSteps ty T D V₀ p ms pol) G ρ)
    (hvo : ValidityOnce kAtomic (owSteps ty T D V₀ p ms pol))
    (hfr : VFrame kAtomic (owSteps ty T D V₀ p ms pol)) :
    VCoherent kAtomic (owInit ty T D V₀ p).st (owSteps ty T D V₀ p ms pol) G ρ := by
  have hmid : ∀ m, ERun (noRealFail (owI ty T D))
      (obsResult kAtomic mutexLayout (rawK (gK ty)) T D) pol
      (obsInit kAtomic mutexLayout (rawK (gK ty)) T D atomicStatics V₀ p)
      (owTrace ty T D V₀ p ms₁ pol) m →
      Accepted
        (fun c => (safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
          (resDom kAtomic Φ)).under Inv)
        (safeResult pm kAtomic mutexLayout (rawK (gK ty)) T D) rdy Sc PC k₀
        (fun c e s => Posts c e s ∧ Inv s)
        (m.image (safeMap pm kAtomic mutexLayout (rawK (gK ty)) T D)) ∧
      DomHyp
        (fun c => (safeJudg pm kAtomic mutexLayout (rawK (gK ty)) T D Ψ (rely c) (guar c)
          (resDom kAtomic Φ)).under Inv) m.st (safeTrace pm tr₂) ∧
      EndsSafe pm kAtomic mutexLayout (obsRecs m.st tr₂) := fun m hm => by
    obtain rfl : m₀ = m := erun_end_unique hm₀ hm
    exact ⟨hacc.accepted, domHyp_under _ _ (acceptedInv_mid_recs hacc hrecs hend).2.1, hend⟩
  have key : ∀ (lbls : List Label)
      (_ : olabels (owSteps ty T D V₀ p ms pol) = lbls) (A' : AccessData G lbls ρ),
      StepOrders kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol) lbls G ρ →
      UnitLeaf kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol) lbls G ρ →
      ConfinedExcl kAtomic (owNamed ty T D V₀ p ms pol) lbls →
      ConfinedHandoff kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol) lbls G ρ →
      SyncOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol) lbls G ρ →
      HandoffOrdered kAtomic mutexLayout Rc (owNamed ty T D V₀ p ms pol) lbls G ρ →
      LifetimeOrdered G A' → LockEdge G lbls ρ →
      CtlAtomic kAtomic mutexLayout (owNamed ty T D V₀ p ms pol) lbls →
      VCoherent kAtomic (owInit ty T D V₀ p).st (owSteps ty T D V₀ p ms pol) G ρ := by
    rintro lbls rfl A' k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k12
    exact accepted_vcoherence_ext (pm := pm) hr hx rfl htr hpre hmid h₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉
      (testKS_dd _ _ _) atomicStatics_ok k12 hec heh hvo hfr
  exact key _ (obsRecs_labels _ _) A h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h12

end Base

namespace ACS

/-- **Witness: the chain from the acceptance to the coherence of the logical store applies to the
central witness, and concludes on no pair** (B1.8, P36, P37; B1.4.1.4; C51). The execution of
the central witness, whose two bodies are accepted with `Ready` from the states of the kernel
invariant. The named premises `VEffectCorr`, `EffectHandoff`, `ValidityOnce` and `VFrame` hold
of it, and `accepted_vcoherence_ext` gives the four statements of `VCoherent`; the nine premises
on the graph are those of `witness_central_composed`. No step of this execution fixes, reads or
invalidates a leaf that is not observed: the premises on the effects of content hold of no step,
and the four statements bear on no pair. It is not an inhabitant of the chain with an effect of
content. -/
theorem witness_central_vcoherent {pm : ProviderMeta} (PC : Nat → Nat → Prop) (h₁ : PC 1 3)
    (h₂ : PC 2 3) :
    VEffectCorr kAtomic mutexLayout refOrders (OW42.σ 0) (OW42.steps 0) GW42.K ∧
    EffectHandoff kAtomic mutexLayout refOrders (OW42.σ 0) (OW42.steps 0)
      (GW42.G true 0).toGraph GW42.K ∧
    ValidityOnce kAtomic (OW42.steps 0) ∧ VFrame kAtomic (OW42.steps 0) ∧
    (∀ x ∈ OW42.steps 0, ∀ l, ¬ x.TouchesB kAtomic l) ∧
    VCoherent kAtomic OW42.st₀ (OW42.steps 0) (GW42.G true 0).toGraph GW42.K := by
  obtain ⟨-, -, hS, -⟩ := witness_central_composed (pm := pm) PC h₁ h₂
  have hB : TouchBound kAtomic (OW42.steps 0) 9 := by decide +kernel
  have hec : VEffectCorr kAtomic mutexLayout refOrders (OW42.σ 0) (OW42.steps 0) GW42.K :=
    veffectCorr_of_check hB (by decide +kernel)
  have heh : EffectHandoff kAtomic mutexLayout refOrders (OW42.σ 0) (OW42.steps 0)
      (GW42.G true 0).toGraph GW42.K := effectHandoff_of_check hB (by decide +kernel)
  have hvo : ValidityOnce kAtomic (OW42.steps 0) := validityOnce_of_check hB (by decide +kernel)
  have hfr : VFrame kAtomic (OW42.steps 0) :=
    vframe_obsD (obsRecs_chain central_exec.pre)
  have hno : ∀ x ∈ OW42.steps 0, ∀ l < 9, ¬ x.TouchesB kAtomic l := by decide +kernel
  exact ⟨hec, heh, hvo, hfr, fun x hx l ht => hno x hx l (touch_lt hB hx ht) ht,
    ow_acceptedInv_vcoherence_ext (pm := pm) (m₀ := AWC.cfgA) (tr₂ := AWC.restTr 0)
      (Φ := AWC.Φ) (Ψ := AWC.Φ) (rely := RelyOf) (guar := GuarOf) (A := OW42.dat0) trivial
      central_exec tr_split (owPreExec AWC.creations_ok) creations_safeSteps
      (witness_central_acceptedInv pm PC h₁ h₂) (rest_recs (.inl rfl))
      (rest_endsSafe pm (.inl rfl)) hS.orderLegal hS.stepOrders hS.unitLeaf hS.confinedExcl
      hS.confinedHandoff hS.synchronized hS.handoff hS.lifetime hS.lockOrder central_ctl hec heh
      hvo hfr⟩

end ACS

namespace XA

/-- The executor of the instance of the transfer witness. -/
abbrev X : IExec (owI ty0 XW.T XW.D) := obsIExec kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D
/-- Its result function. -/
abbrev R : ResultFn (owI ty0 XW.T XW.D) :=
  obsResult kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D
/-- The validity of a content for the bound of its leaf: every content is valid. -/
abbrev Φ : Nat → Nat → Prop := fun l v => (gK ty0).Valid ((gK ty0).tyOf l) v

/-- The moves of the initial context of the transfer witness until the end of its program. -/
def creations : List (Move (owI ty0 XW.T XW.D)) :=
  (List.replicate 30 0).map fun c => owMv ty0 XW.T XW.D c (fun _ => 0) (fun _ => 0)

/-- The configuration after the creations of the contexts 1 and 2. -/
def cfg₀ : Config (owI ty0 XW.T XW.D) :=
  owFinal ty0 XW.T XW.D OW42.V0 XW.prog creations .localStop

/-- Three moves of context 1, the reader, before any move of context 2. -/
def mvs : List (Move (owI ty0 XW.T XW.D)) :=
  (List.replicate 3 1).map fun c => owMv ty0 XW.T XW.D c (fun _ => 0) (fun _ => 0)

/-- The configuration after these moves. -/
def cfg₁ : Config (owI ty0 XW.T XW.D) :=
  X.efinal (noRealFail (owI ty0 XW.T XW.D)) R .localStop cfg₀ mvs

/-- The trace of these moves. -/
def tr₁ : List (StepLabel (owI ty0 XW.T XW.D) × Config (owI ty0 XW.T XW.D)) :=
  X.etrace (noRealFail (owI ty0 XW.T XW.D)) R .localStop cfg₀ mvs

/-- **Witness: the program of a transfer between two contexts is not accepted with `Ready` after
its creations** (B1.7, P31, P33; B1.8, P36; Spec 1 §66.1, §66.2). The program of
`witness_transfer_read`, from the configuration after its creations, under the schedule in
which context 1, the reader, runs first: after its `acquire` read of the unit of leaf 1, it is in
front of the read of the leaf 5 through the authority 3. Context 2 has neither transferred the
leaf 4 into the leaf 5 nor released the authority 4, derived from the authority 3: the leaf 5 is
not `Init` (Spec 1 §66.1) and the effective mode of the authority 3 on it is absent (Spec 1
§66.2); the read is of class `reject` for every observation. Hence no family of judgments with
the typed domain accepts the configuration with `Ready`, whatever rely, guarantee, invariant,
exit states and protocol premises: `acceptedInv_transport` would exclude this pending request.
The execution of `witness_transfer_read` is safe by its schedule, in which the transfer and the
release precede the read; that order is a premise on the graph, which the judgment does not
give. -/
theorem witness_transfer_not_accepted (pm : ProviderMeta) :
    owOk ty0 XW.T XW.D OW42.V0 XW.prog creations .localStop = true ∧
    X.eok (noRealFail (owI ty0 XW.T XW.D)) R .localStop cfg₀ mvs = true ∧
    cfg₁.Fronts 1 (.kernel (.read 3 [5]) ()) ∧
    cfg₁.st.1.1.I 5 ≠ .init ∧ effective (cfg₁.st.1.1.view 1) 3 5 = none ∧
    ¬ Read3Pre (cfg₁.st.1.1.view 1) 3 [5] ∧
    cfg₁.PendingReject 1 ∧
    ∀ (rely guar : Nat → EState → EState → Prop) (Sc : Nat → Prop) (PC : Nat → Nat → Prop)
      (k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)))
      (Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D))
      (Inv : EState → Prop),
      ¬ AcceptedInv
        (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D Φ (rely c) (guar c)
          (resDom kAtomic Φ))
        (safeResult pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) True Sc PC k₀ Posts Inv
        (cfg₀.image (safeMap pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)) := by
  have hok₀ : owOk ty0 XW.T XW.D OW42.V0 XW.prog creations .localStop = true := by
    decide +kernel
  have hok : X.eok (noRealFail (owI ty0 XW.T XW.D)) R .localStop cfg₀ mvs = true := by
    decide +kernel
  have hrun : ERun (noRealFail (owI ty0 XW.T XW.D)) R .localStop cfg₀ tr₁ cfg₁ :=
    IExec.erun_of_ok X (noRealFail (owI ty0 XW.T XW.D)) R hok
  have hf : cfg₁.Fronts 1 (.kernel (.read 3 [5]) ()) := fronts_of_front? (by rfl)
  have hne : ¬ Read3Pre (cfg₁.st.1.1.view 1) 3 [5] := by decide +kernel
  have hrej : ∀ o, (owI ty0 XW.T XW.D).reject (.kernel (.read 3 [5]) ()) 1 o cfg₁.st :=
    fun _ => .inr ⟨.reject, .reject fun hp => hne hp, rfl⟩
  have hpr : cfg₁.PendingReject 1 := ⟨_, hf, hrej⟩
  have hprS : (cfg₁.image (safeMap pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)).PendingReject
      1 := (pending_safe (pm := pm) cfg₁ 1).2.2.2.1 hpr
  refine ⟨hok₀, hok, hf, by decide +kernel, by decide +kernel, hne, hpr,
    fun rely guar Sc PC k₀ Posts Inv hacc => ?_⟩
  have hend : EndsSafe pm kAtomic mutexLayout (obsRecs cfg₀.st tr₁) :=
    endsSafe_of_noEnd (by decide +kernel)
  have h₁ : typedObsB (gK ty0) (obsRecs cfg₀.st tr₁) = true := by decide +kernel
  have h₂ : ((obsRecs cfg₀.st tr₁).all fun x => readObservedB kAtomic x.req) = true := by
    decide +kernel
  have hthr : ∃ (q : Prog (owI ty0 XW.T XW.D)) (k : List (Kont (owI ty0 XW.T XW.D)))
      (e : Env), cfg₁.thr 1 = some ⟨.run q, k, e, false⟩ := ⟨_, _, _, rfl⟩
  obtain ⟨q, k, e, hthr⟩ := hthr
  obtain ⟨th, hth, env, h | h⟩ := (acceptedInv_transport_recs (Φ := Φ) (Ψ := Φ) (rely := rely)
    (guar := guar) trivial hacc hrun
    (fun x hx => ⟨typedObs_of_check h₁ x hx, readOKO_of_observed (List.all_eq_true.1 h₂ x hx)⟩)
    hend).2.2.2 1 hprS
  all_goals
    rw [thr_image, hthr] at hth
    obtain rfl := Option.some.inj hth
    cases (congrArg Thread.focus h)

/-- The moves of the witness until context 1 is in front of its read of the leaf 5: the
creations, the run of context 2 and the `acquire` read of context 1. -/
def toRead : List (Move (owI ty0 XW.T XW.D)) :=
  (List.replicate 30 0 ++ List.replicate 7 2 ++ List.replicate 3 1).map fun c =>
    owMv ty0 XW.T XW.D c (fun _ => 0) (fun _ => 0)

/-- The configuration in front of that read. -/
def cfgR : Config (owI ty0 XW.T XW.D) :=
  owFinal ty0 XW.T XW.D OW42.V0 XW.prog toRead .localStop

/-- **Witness: in front of the read of the destination of the transfer, no judgment whose rely
keeps no content of the logical store accepts with `Ready`** (B1.7, P31, P33; B1.8, P36; Spec 1
§66.3). The run of `witness_transfer_read` until context 1 is in front of its read of the leaf
5: context 2 has transferred the leaf 4 into it and released its authority. The preconditions
of the read hold on the view of context 1 (Spec 1 §66.1, §66.2), the leaf 5 is in the domain of
the store with the content 9, and the next move of the witness is this read, which succeeds.
The contexts 0 and 2 have completed their programs, and context 1 has this read left. Yet the
configuration is accepted with `Ready` for no family of judgments on the safe instance in which
the rely of context 1 contains the changes of the logical store alone, whatever bound,
guarantee, domain, invariant, exit states and protocol premises: by `not_opPrem_read_store` the
premises of the rule of the read do not hold in any stable analysis state that contains this
state. The rely read from the rights is such a rely (`RelyOf.of_store`): its guarantee has no
clause on the store. The state without contents that the stability reaches satisfies the
invariant of the domain no more: no run reaches it. A rely read from the states of an invariant
that reads the store is not such a rely; nothing is established for it. The read of the leaf 3
by context 2 of the central witness, a leaf that is observed, is derived with `Ready`
(`ACS.body₂_derives`). -/
theorem witness_transfer_read_not_ready (pm : ProviderMeta) :
    XW.sched = toRead ++ [owMv ty0 XW.T XW.D 1 (fun _ => 0) (fun _ => 0)] ∧
    owOk ty0 XW.T XW.D OW42.V0 XW.prog XW.sched .localStop = true ∧
    owOk ty0 XW.T XW.D OW42.V0 XW.prog toRead .localStop = true ∧
    cfgR.Fronts 1 (.kernel (.read 3 [5]) ()) ∧
    Read3Pre (cfgR.st.1.1.view 1) 3 [5] ∧
    VDomO kAtomic cfgR.st.1.1 5 ∧ cfgR.st.2 5 = some 9 ∧
    ¬ VInvO kAtomic cfgR.st.1.1 (fun _ => none) ∧
    (∀ c s V', RelyOf c s (s.1, V')) ∧
    ∀ (Ψ : Nat → Nat → Prop) (rely guar : Nat → EState → EState → Prop)
      (dom : Nat → (r : EReq) → OObs kAtomic (rawK (gK ty0)) r → EState → Prop)
      (Sc : Nat → Prop) (PC : Nat → Nat → Prop)
      (k₀ : Nat → List (Kont (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)))
      (Posts : Nat → APred (safeInterface pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D))
      (Inv : EState → Prop), (∀ s V', rely 1 s (s.1, V')) →
      ¬ AcceptedInv
        (fun c => safeJudg pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D Ψ (rely c) (guar c)
          (dom c))
        (safeResult pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D) True Sc PC k₀ Posts Inv
        (cfgR.image (safeMap pm kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)) := by
  have hd : VDomO kAtomic cfgR.st.1.1 5 := by decide +kernel
  refine ⟨rfl, XW.ok, by decide +kernel, fronts_of_front? (by rfl), by decide +kernel, hd,
    by decide +kernel, not_vinvO_none hd, RelyOf.of_store,
    fun Ψ rely guar dom Sc PC k₀ Posts Inv hrel hacc => ?_⟩
  have hthr : ∃ (w : Env → Nat) (e : Env), cfgR.thr 1 =
      some ⟨.run (.op (fun _ => ⟨.kernel (.read 3 [5]) (), rfl⟩) w (some 1) .trap), [.finish], e,
        false⟩ := ⟨_, _, rfl⟩
  obtain ⟨w, e, hthr⟩ := hthr
  obtain ⟨-, h | ⟨env, h | h⟩ | ⟨A, p, O, env, hth, hder, hA, -⟩⟩ :=
    hacc.body 1 _ (by rw [thr_image, hthr]; rfl)
  · cases h
  · cases (congrArg Thread.focus h)
  · cases (congrArg Thread.focus h)
  · obtain rfl : p = .op (fun _ => ⟨.kernel (.read 3 [5]) (), rfl⟩) w (some 1) .trap :=
      (Focus.run.inj (congrArg Thread.focus hth)).symm
    cases hder with
    | opTrap hp =>
      exact not_opPrem_read_store (ks := kAtomic) (K' := gK ty0) (a := fun _ => 3)
        (ls := fun _ => [5]) (l := 5) hA (List.mem_singleton.2 rfl) hd (hrel _ _) hp

end XA

end Ern.ControlFlow
```



## 10. Corpus

Aucun cas de corpus ne change de verdict. Les deux lignes demandées, telles que la livraison
précédente les donne, puis ce que A143 et A145 leur ajoutent.

| Cas | Source | Nature | Porté par | Ce qui est porté, ce qui ne l'est pas |
|---|---|---|---|---|
| 42 | C28, C32, C34.6, C44, C51.2(d) ; P21 ; B1.4.1.4 | ce travail ; historique | A79, A80 : `witness_central_one`, `witness_central_zero`. Historique : `witness_cycle_through_store`, `witness_store_ordered` | même programme, même ordonnancement, même graphe : l'observation 1 reste dans le domaine typé et échoue à la correspondance des observations `Synchronized` ; l'observation 0 est justifiée. La cible, l'adéquation de bout en bout, n'est pas prouvée (A119). Le programme à `spawn` par valeur n'est pas traité |
| B1-N15 | P21, P35–36, C26, C44, C51 | ce travail ; historique | A79, A80 : `witness_central_one`, `witness_central_zero`. Historique : `witness_cycle_through_store` | comme le cas 42 ; la preuve de couverture reste due (A119) |

Ce que ce travail ajoute aux deux lignes, sans changer leur verdict :

- **A143** : les deux corps du cas 42, reposés sur l'instance sûre, sont acceptés avec `Ready`
  depuis la configuration qui suit les créations, sous un rely non total, quelle que soit la
  valeur observée parmi les valeurs valides (`ACS.witness_central_acceptedInv`,
  `ACS.witness_central_runs`). L'acceptation ne distingue donc pas l'observation 1 de
  l'observation 0 : c'est la correspondance des observations `Synchronized` qui écarte 1, comme
  avant.
- **A145** : pour l'observation 0, `SafeSteps`, `SafeConcurrentTrace` et l'absence de course sont
  obtenus depuis cette acceptation par les théorèmes de composition
  (`ACS.witness_central_composed`), non plus par construction directe. `SyncOrdered` y reste
  vérifiée sur le graphe.
- **Ce qui reste dû**, pour les deux lignes : l'adéquation de bout en bout. La part (d) de A119
  s'applique maintenant au cas 42 (`ACS.witness_central_vcoherent`) mais n'y conclut sur aucune
  paire, le cas n'ayant aucun effet de contenu sur une feuille non observée ; la justification
  de la valeur observée n'est pas tirée de l'acceptation ; le programme à `spawn` par valeur
  n'est toujours pas traité.


## 11. Limites de l'instance et de la référence

Chaque limite avec le témoin ou le théorème qui montre le besoin.

### Frontière du fragment à un événement par pas

`StepEvents` donne au plus un événement par pas. Ce que ce fragment porte, et ce qu'il ne porte
pas :

- **porté** : un pas dont l'effet de contenu tient en un événement. Un `transfert` d'une feuille
  vers une feuille (pas 3 et 12 du témoin de transfert), une lecture ou une écriture d'une
  région d'une feuille non observée, une sortie de cadre qui termine un seul stockage (pas 5).
  `ValidityCorr` y est habitée ;
- **non porté** : une sortie de cadre ou une fin de contexte qui termine la validité de
  plusieurs stockages — `ValidityCorr.ends` demande que l'événement du pas soit `EndOf` de
  chacune des identités, ce qu'un seul événement ne peut pas être ; un accès classé à des
  feuilles de stockages distincts — `ValidityCorr.access` demande que l'identité de stockage de
  l'événement soit celle de chaque feuille ; un `transfert` d'une partie à plusieurs feuilles
  n'est pas exclu par les définitions, mais aucun témoin n'en contient. Aucune correspondance à
  plusieurs événements par pas n'est construite : la demande l'exclut.

### La référence ne classe pas les effets de la réalisation

`classify` ne donne aucun accès à un `transfert`, un stockage d'autorité, un `issue` ni une
création par valeur (`classify_realized`). C'est la limite que la livraison précédente a
rapportée ; ce travail la contourne sans l'étendre : l'ordre d'une paire dont un membre est un
tel pas vient du marqueur de perte (`effect_pair_hb`), et `VAccessed` reste fausse sur toute
trace qui en contient un (`not_vaccessed_of_realized`). Besoin montré par :
`witness_transfer_unordered`, où sans `EffectHandoff` rien n'ordonne le `transfert` et la
lecture.

### `cap` n'est pas l'exerçabilité

La précondition d'un `transfert` (S1 §63.1) demande un droit exerçable depuis le cadre courant ;
`cap` (C43) exclut l'attribution par une autorité gardée. La capacité `Modify` du contexte d'un
`transfert` n'est donc établie que sur une `EncapsulatedTrace` (`transfer_cap`), où C22.6 lit les
droits hors garde. C'est la raison de la double issue de A127.

### Les registres de la Spec 2 hors de la garantie

`GuarOf` laisse les registres tels quels (clause `reg`) et `Ready` demande le fait `quiet`. Un
corps qui crée ou prend un mutex, ou une arène, est hors du fragment du lot 13. Le témoin
central n'en contient pas ; aucun témoin ne montre le besoin au-delà.

### Le magasin logique hors de la garantie

`GuarOf` ne lit pas `V`. Besoin montré par `XA.witness_transfer_read_not_ready` et par le lemme
`not_opPrem_read_store` : aucune lecture d'un contenu de `V` n'est `Ready` sous ce rely.

### Le jugement ne dérive ni création ni fin de contexte

Fixé par la demande. Conséquences constatées : le préfixe de création du témoin central est
vérifié pas à pas (`ACS.creations_safeSteps`) ; `EndsSafe` est déchargée parce que l'exécution
des corps n'a aucune fin de contexte (`ACS.rest_endsSafe`) ; `orun_observedFree` ne couvre pas
le préfixe, dont les créations ne sont d'aucune famille traitée (`ACS.witness_noUncovered`).

### Le `spawn` par valeur

Non traité, dans les trois lots : A121 et A124 l'excluent, `EReq.Realized` le range en classe
(b) sans lemme, et aucun témoin ne l'emploie.

### L'instance à feuilles observées et son contrat de lecture

Les résultats de `Ready` et la limite de A147 sont posés avec `obsContracts`, dont le contrat de
lecture demande, pour chaque feuille de la région qui est dans le domaine de `V`, un contenu
présent et valide. Un autre contrat de lecture donnerait un autre résultat ; aucun n'est
éprouvé.


## 12. Constats sur les specs gelées

Aucun passage gelé n'a présenté deux lectures qui changent un verdict, et aucun cas d'arrêt n'a
été rencontré. Aucun constat nouveau sur les specs gelées.

Trois obstacles de ce travail citent une clause gelée. Passage et exemple pour chacun ; aucun
n'est un défaut du texte.

- **S1 §63.1 et C43 (A127).** Passages : la précondition du `transfer` demande que le cadre
  courant ait un `Modify` exerçable sur les empreintes de la source et de la destination
  (S1 §63.1) ; C43 dit que `cap` « is **not** `ExercisableAt` », qu'il n'attribue une autorité
  que par une chaîne qui ne passe par l'autorité `guarded` d'aucune entrée de synchronisation
  vivante, et que C22.6 restreint séparément ce que l'interface sûre expose. Exemple : un
  `transfer` dont le droit sur la source repose sur l'autorité `guarded` d'une entrée vivante
  satisfait S1 §63.1 sur la machine brute, et C43 n'attribue rien par cette autorité. Les deux
  textes sont explicites et concordants : la capacité `Modify` du contexte d'un `transfer` est
  établie là où C22.6 s'applique (`transfer_cap`), non depuis la précondition seule. Aucun état
  de cet exemple n'a été construit.
- **C26 et C51 `LifetimeOrdered` (A131).** Passages : C51 demande qu'un accès au stockage
  d'identité `x` soit ordonné avant `endValidity(x)`, « across contexts it is `hb` » ; C26 dit
  que l'ordre des transitions est un entrelacement abstrait qui n'implique pas `hb` entre
  contextes distincts. Aucun passage ne dit la réciproque — que `hb` entre deux contextes
  respecte l'ordre des transitions. Point voisin, non identique, de celui rapporté au 6.3 de
  `formal/reports/spec2-causal-cycle.md` (branche `formal/spec2-causal-cycle`) : celui-là porte
  sur la source `rf` d'une lecture, celui-ci sur `hb` ; ni l'un ni l'autre n'est rouvert ici.
  Ce n'est pas un passage à deux lectures qui change un verdict : sous l'une comme sous l'autre
  lecture, le sous-verdict de A131 est « non établi », aucun énoncé livré n'en dépend.
  Exemple de sa conséquence dans ce travail : pour un accès classé d'un autre contexte placé,
  dans la trace, après la fin de validité du stockage, L2 donne `hb` de l'accès vers la fin, et
  rien n'en tire une contradiction ; l'énoncé `classified_end_lt` est donc limité à un même
  contexte, et l'exclusion entre contextes passe par la prémisse d'état `ValidityOnce.ends`.
  Aucune exécution de cet exemple n'a été construite.
- **C36, C27 et C29 : accès du `transfer`, du stockage d'autorité, de `issue`.** Inchangé depuis
  la livraison précédente : C36 classe O9, O10 et O11 et renvoie pour les autres opérations à
  leur réalisation ; c'est la référence qui ne leur donne aucun accès classé
  (`classify_realized`). Limite de la référence, section 11.


## 13. Constats

### Constats qui bloquent une hypothèse des documents joints

1. **Le vocabulaire de faits et le rely de l'amendement ne rendent `Ready` aucune lecture d'un
   contenu de `V`.** Hypothèse touchée : amendement, section 2, deuxième point (faits sur `S_C` :
   holder, activité, mode effectif, exerçabilité, ancres, `Init`, utilisabilité ; rely défini
   depuis les effets et droits des autres contextes), lue avec B1.7, P31, ligne `readV` (« `A ⊢ r
   ready`, O9.1–3, disponibilité et Decode établis » ; « un fait de contenu ne survit que sous
   P33 »). Aucun des faits listés ne porte sur le contenu, et une garantie lue des droits ne lit
   pas `V` : la disponibilité que P31 demande n'a pas de fait qui la porte, donc aucun fait de
   contenu à faire survivre. Preuve : `not_opPrem_read_store` (générique) et
   `XA.witness_transfer_read_not_ready` (sur l'exécution du témoin de transfert). Ce qui n'est
   pas établi : qu'un fait de contenu et une clause de garantie sur `V`, ou un invariant qui lit
   le magasin, suffisent — non tenté.
2. **La chaîne « accepté, donc sûr, donc `V` cohérent » n'a aucun habitant avec un effet de
   contenu.** Hypothèse touchée : amendement, section 4, points 1 et 2 pris ensemble ; B1.8, P36.
   Deux causes indépendantes : le constat 1 ; et le fait que le programme du témoin de transfert
   a un ordonnancement qui mène à un rejet (`XA.witness_transfer_not_accepted`), l'ordre entre
   la cession et la lecture n'étant donné que par la prémisse de graphe `EffectHandoff`. Le
   jugement n'a rien qui tire cet ordre d'un protocole : `PC` est enregistrée, non exploitée.
3. **`Accepted` tel que livré échoue pour les jugements à rely lu des droits.** Hypothèse
   touchée : amendement, section 2, troisième point. `ends`, demandée de tout état, a un
   contre-exemple (`ACS.witness_ends_all_states`), sur un état qu'aucune exécution n'atteint. La
   variante à invariant commun, que l'amendement pose comme hypothèse à éprouver, lève
   l'obstacle : ses quatre analogues sont prouvés (A142) et le témoin central l'habite (A143).
   Sa limite : son champ `body` dérive pour les jugements bruts, et l'invariant n'entre dans la
   stabilité que par les états d'analyse (`SState.inv`).

### Limites qui ne bloquent pas

- **A133** : les anciennes prémisses de A114 à A116 n'admettent aucun `transfer` — `VAccessed`
  est fausse sur toute trace où un pas de `EReq.Realized` fixe ou lit une feuille
  (`not_vaccessed_of_realized`). Cela confirme l'amendement, section 1 : les anciens théorèmes
  gardent leur portée, et l'extension passe par un nouvel énoncé.
- **A127** : la capacité `Modify` du contexte d'un `transfer` n'est établie que sur une
  `EncapsulatedTrace` ; `vcoherence_ext` est posé sous `SafeConcurrentTrace`, qui en est une.
- **A128, A130** : pour un `transfer`, un O8 ou un `issue` en position précoce, rien n'exclut en
  général que le pas soit son propre marqueur de perte ; sur les quatre paires du témoin le
  marqueur est un pas strictement ultérieur. `EffectHandoff` ne coïncide avec la conclusion
  `hb` des deux événements sur aucune paire rencontrée ; elle y coïnciderait si le marqueur était
  le pas précoce lui-même.
- **A131** : l'exclusion d'un accès d'un autre contexte après la fin de validité n'est pas un
  théorème d'ordre ; elle est la prémisse d'état `ValidityOnce.ends`.
- **A132** : `ValidityOnce` est une prémisse posée en plus ; son champ `birth` écarte un stockage
  qui commence avec un contenu qu'un autre contexte emploie. Les champs `realized` et `logical`
  de `VEffectCorr` et le champ `birth` ne sont exercés par aucun témoin.
- **A137** : pour O8 et `issue`, seule la capacité est établie ; leurs effets et leur ordre
  restent la prémisse `VEffectCorr.realized`, sans témoin.
- **A126** : un `writeShared` hérité n'a d'accès classé que sous l'acceptation de discipline.
- **A140** : l'existence d'une observation admissible reste une prémisse de `Ready`.
- **A145** : `SyncOrdered` est vérifiée sur le graphe ; `PC` n'est consommée que par le champ
  `body`. Le préfixe de création est vérifié pas à pas.
- **A146** : aucun théorème général ne tire, d'une acceptation et de `NoUncoveredAt` aux points
  de requête, `NoUncoveredObservedEffect` de chaque pas d'une exécution.
- **Fragment** : un événement par pas ; registres de la Spec 2 inchangés (fait `quiet`) ; ni
  création ni fin de contexte dérivées ; `spawn` par valeur non traité.
- **Mesures** : les tables d'effets et de marqueurs de la section 7 viennent d'évaluations hors
  dépôt des prédicats décidables, non de théorèmes ; les faits du témoin que les énoncés
  emploient (`XW.mv_facts`, `XW.rd_reads`, `XW.wr_fixes`, `XW.loc_reads`, `XW.exit_ends`,
  `XW.lastFix`, `XW.effectHandoff`) sont, eux, des théorèmes.


## 14. Ce que le travail n'établit pas

- **Aucun programme qui déplace une valeur n'est accepté avec `Ready`.** La chaîne entière n'a
  d'habitant que le témoin central, sans effet de contenu.
- **Aucune lecture d'un contenu de `V` n'est dérivée avec `Ready`**, sous quelque rely que ce
  soit. Sous le rely lu des droits elle ne peut pas l'être ; sous un rely relativisé à un
  invariant qui lit le magasin, rien n'est tenté.
- **Les maillons du déplaceur** : garantie, `Ready` et `NoUncoveredAt` d'un `transfer` et d'une
  restitution. Non tentés.
- **L'ordre entre une cession et l'usage qui la suit n'est tiré d'aucun protocole** : il reste
  la prémisse de graphe `EffectHandoff`, comme `SyncOrdered` pour le témoin central.
- **Le `spawn` par valeur**, dans les trois lots.
- **Les effets d'un O8 et d'un `issue`** sur le contenu, et leur ordre.
- **La capacité du contexte d'un `transfer` hors d'une trace encapsulée.**
- **Qu'un pas non classé ne soit jamais son propre marqueur de perte.**
- **L'ordre d'un accès d'un autre contexte et d'une fin de validité antérieure dans la trace.**
- **La préservation de `HolderInit`, `StoredRepr` et `StoredUnique` par un `spawn` par valeur**,
  et `StoredRepr` sous `transfer` sans `HXfer` (un témoin montre qu'elle y échoue).
- **Une correspondance à plusieurs événements par pas.**
- **Les créations et les fins de contexte par le jugement** ; `EndsSafe` reste une prémisse.
- **La justification de la valeur observée depuis l'acceptation**, donc l'adéquation de bout en
  bout du cas 42.
- **Tout ce que la livraison précédente a laissé ouvert et que la demande ne reprend pas** :
  `EndedCoherent`, `IdsBound`, le second ordre de A117, le transport général des résultats du
  jalon 2.

### État des trois vides

| Vide | État | Ce qui le ferme | Ce qui reste ouvert |
|---|---|---|---|
| 1. La cohérence de `V` ne couvre aucun déplacement de valeur | **fermé au niveau des prémisses de graphe** | `vcoherence_ext` (A132) ; habitant à trois contextes avec `transfer`, cession et lecture (`witness_transfer_read`, A135) ; nécessité de `EffectHandoff` (`witness_transfer_unordered`, A136) | O8, `issue`, `spawn` par valeur ; les champs non exercés des prémisses ; la jonction avec l'acceptation |
| 2. Aucun programme à plusieurs contextes n'est accepté avec `Ready` | **fermé pour des corps sur des feuilles observées** | `ACS.witness_central_acceptedInv` (A143), composé par `ACS.witness_central_composed` (A145) ; jumeau rejeté (A144) | un corps qui lit ou déplace un contenu de `V` : réfuté sous le rely lu des droits pour la lecture, non tenté pour le déplacement |
| 3. `StoredRepr` et `StoredUnique` ne sont pas établis sous `transfer` | **fermé** | `transfer_storedUnique` (A122), `step_storedRepr_transfer` (A123), `ochain_storedInv` (A124) ; habitant à deux contextes (`witness_transfer_stored_contexts`) ; nécessité de `HXfer` (`witness_transfer_needs_hxfer`) | `spawn` par valeur |

La conjonction des trois — un programme qui déplace une valeur entre contextes, accepté avec
`Ready`, dont l'acceptation entraîne la cohérence de `V` — n'est pas obtenue (A147).


## 15. Annexe

### Énoncés non repris dans les sections 4 et 5

Chaque déclaration des modules de théorie qui n'apparaît pas plus haut, avec son énoncé source,
sa signature élaborée et ses axiomes ; puis chaque théorème des modules de témoins qui n'apparaît
pas plus haut, avec sa signature élaborée et ses axiomes (source en section 9).

### `ObsStoreHolder.lean`

**`store_target`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 76 à 89. Texte source, preuve exclue :

```lean
/-- The target of an `ok` controlled storage is a leaf, and it is `Init` after the step (Spec 1
§65.2, §65 `ok` effect). -/
theorem store_target {a p : Nat} (h : opStepC ks.toK (.store a p) c s (.ok s')) :
    (p < s.P.length ∧ isLeaf s.P p) ∧ s'.I p = .init :=
```

Sortie de `#check @Ern.ControlFlow.store_target` :

```text
@store_target : ∀ {ks : KShared} {c : Nat} {s s' : SC} {a p : Nat},
  opStepC ks.toK (KernelOp.store a p) c s (Outcome3.ok s') → (p < s.P.length ∧ isLeaf s.P p) ∧ s'.I p = InitSt.init
```

Axiomes : `propext`, `Quot.sound`.

**`endUse_init_fwd`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 91 à 118. Texte source, preuve exclue :

```lean
/-- A leaf that holds a stored authority after an `ok` `endUse` keeps its initialization state:
the authorities held within the place whose use ends are released (Spec 1 §69 `ok` effect). -/
theorem endUse_init_fwd {p l b : Nat} (h : opStepC ks.toK (.endUse p) c s (.ok s'))
    (hb : StoredBy s' l b) : s'.I l = s.I l :=
```

Sortie de `#check @Ern.ControlFlow.endUse_init_fwd` :

```text
@endUse_init_fwd : ∀ {ks : KShared} {c : Nat} {s s' : SC} {p l b : Nat},
  opStepC ks.toK (KernelOp.endUse p) c s (Outcome3.ok s') → StoredBy s' l b → s'.I l = s.I l
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_init_fwd`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 122 à 177. Texte source, preuve exclue :

```lean
/-- **Spec 1 §62, §65, §69, §70, §73, §77, §78; C7, C13–C18**: a leaf that holds a stored
authority after a step of a family `loses` of `domFam`, and that is not the leaf in which the
step stores an authority, has the initialization state it had before the step. -/
theorem lstep_init_fwd {st st' : RefState} {lbl : Label} (h : LStep ks L lbl st st')
    (hf : domFam lbl = .loses) {l b : Nat} (ht : storeTarget lbl ≠ some l)
    (hb : StoredBy st'.1 l b) : st'.1.I l = st.1.I l :=
```

Sortie de `#check @Ern.ControlFlow.lstep_init_fwd` :

```text
@lstep_init_fwd : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {lbl : Label},
  LStep ks L lbl st st' →
    domFam lbl = DomFam.loses →
      ∀ {l b : Nat}, storeTarget lbl ≠ some l → StoredBy st'.fst l b → st'.fst.I l = st.fst.I l
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_target_init`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 179 à 200. Texte source, preuve exclue :

```lean
/-- **Spec 1 §65.2, §77.2**: the leaf in which a step stores an authority is a leaf of the place
structure before the step, and it is `Init` after it. -/
theorem lstep_target_init {st st' : RefState} {lbl : Label} (h : LStep ks L lbl st st') {l : Nat}
    (ht : storeTarget lbl = some l) :
    (l < st.1.P.length ∧ isLeaf st.1.P l) ∧ st'.1.I l = .init :=
```

Sortie de `#check @Ern.ControlFlow.lstep_target_init` :

```text
@lstep_target_init : ∀ {ks : KShared} {L : MutexLayout} {st st' : RefState} {lbl : Label},
  LStep ks L lbl st st' →
    ∀ {l : Nat}, storeTarget lbl = some l → (l < st.fst.P.length ∧ isLeaf st.fst.P l) ∧ st'.fst.I l = InitSt.init
```

Axiomes : `propext`, `Quot.sound`.

**`holderInit_of_append`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 240 à 248. Texte source, preuve exclue :

```lean
/-- A step that appends places, keeps the leaves and the initialization states of the former
places, and gives no authority to a leaf preserves `HolderInit`. -/
theorem holderInit_of_append {s s' : SC} (hsb : ∀ l b, StoredBy s' l b → StoredBy s l b)
    (hlen : s.P.length ≤ s'.P.length)
    (hleaf : ∀ l, l < s.P.length → (isLeaf s'.P l ↔ isLeaf s.P l))
    (hI : ∀ l, l < s.P.length → s'.I l = s.I l) (hh : HolderInit s) : HolderInit s' :=
```

Sortie de `#check @Ern.ControlFlow.holderInit_of_append` :

```text
@holderInit_of_append : ∀ {s s' : SC},
  (∀ (l b : Nat), StoredBy s' l b → StoredBy s l b) →
    s.P.length ≤ s'.P.length →
      (∀ (l : Nat), l < s.P.length → (isLeaf s'.P l ↔ isLeaf s.P l)) →
        (∀ (l : Nat), l < s.P.length → s'.I l = s.I l) → HolderInit s → HolderInit s'
```

Axiomes : `propext`.

**`push_holderInit`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 250 à 264. Texte source, preuve exclue :

```lean
/-- `HolderInit` after the effect of O6 on the view of `c`, whatever the contexts written with it
(Spec 1 §72 `ok` effect; C4): the locals are new places. -/
theorem push_holderInit {s : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} {C' : List Ctx}
    (hsh : ShapeOK s.P.length ls.toShape) (hh : HolderInit s) :
    HolderInit ({ s.set (enterEff (s.view c) ps ls) with C := C' } : SC) :=
```

Sortie de `#check @Ern.ControlFlow.push_holderInit` :

```text
@push_holderInit : ∀ {s : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} {C' : List Ctx},
  ShapeOK s.P.length ls.toShape →
    HolderInit s →
      HolderInit
        (have __src := s.set (enterEff (s.view c) ps ls);
        { C := C', nF := __src.nF, P := __src.P, I := __src.I, A := __src.A, D := __src.D, dead := __src.dead,
          pins := __src.pins })
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_storedBy`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 304 à 356. Texte source, preuve exclue :

```lean
/-- **The stored authorities after an `ok` transfer** (Spec 1 §63 `ok` effect, §63.2, §63.3). A
leaf that holds a stored authority after the transfer either held it before and is a leaf
neither of the source nor of the destination, or is the leaf of the destination that corresponds
to the leaf of the source that held it. Under `HolderInit`, on a well-formed state (C20). -/
theorem transfer_storedBy {s : SC} {c src dst l b : Nat} (hwf : ConcurrentWF s)
    (hp : TransferPreC ks.toK s c src dst) (hh : HolderInit s)
    (hb : StoredBy (transferEffC s c src dst) l b) :
    (StoredBy s l b ∧ l ∉ footprint s.P src ∧ l ∉ footprint s.P dst) ∨
      ∃ r, StoredBy s r b ∧ r ∈ footprint s.P src ∧ corr s.P src dst r = some l ∧
        l ∈ footprint s.P dst :=
```

Sortie de `#check @Ern.ControlFlow.transfer_storedBy` :

```text
@transfer_storedBy : ∀ {ks : KShared} {s : SC} {c src dst l b : Nat},
  ConcurrentWF s →
    TransferPreC ks.toK s c src dst →
      HolderInit s →
        StoredBy (transferEffC s c src dst) l b →
          StoredBy s l b ∧ ¬l ∈ footprint s.P src ∧ ¬l ∈ footprint s.P dst ∨
            ∃ r, StoredBy s r b ∧ r ∈ footprint s.P src ∧ corr s.P src dst r = some l ∧ l ∈ footprint s.P dst
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_storedBy_fwd`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 358 à 375. Texte source, preuve exclue :

```lean
/-- **An authority stored in a leaf of the source follows its leaf** (Spec 1 §63 `ok` effect):
after an `ok` transfer, the corresponding leaf of the destination holds it. -/
theorem transfer_storedBy_fwd {s : SC} {c src dst r l b : Nat}
    (hb : StoredBy s r b) (hr : r ∈ footprint s.P src) (hc : corr s.P src dst r = some l) :
    StoredBy (transferEffC s c src dst) l b :=
```

Sortie de `#check @Ern.ControlFlow.transfer_storedBy_fwd` :

```text
@transfer_storedBy_fwd : ∀ {s : SC} {c src dst r l b : Nat},
  StoredBy s r b → r ∈ footprint s.P src → corr s.P src dst r = some l → StoredBy (transferEffC s c src dst) l b
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_vdomO_back`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 424 à 442. Texte source, preuve exclue :

```lean
/-- A leaf of the domain after an `ok` transfer that is not a leaf of the destination is in the
domain before it (Spec 1 §63 `ok` effect). On a well-formed state (C20). -/
theorem transfer_vdomO_back {s : SC} {c src dst l : Nat} (hwf : ConcurrentWF s)
    (hp : TransferPreC ks.toK s c src dst) (hd' : VDomO ks (transferEffC s c src dst) l)
    (hnd : l ∉ footprint s.P dst) : VDomO ks s l :=
```

Sortie de `#check @Ern.ControlFlow.transfer_vdomO_back` :

```text
@transfer_vdomO_back : ∀ {ks : KShared} {s : SC} {c src dst l : Nat},
  ConcurrentWF s →
    TransferPreC ks.toK s c src dst → VDomO ks (transferEffC s c src dst) l → ¬l ∈ footprint s.P dst → VDomO ks s l
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_source_vdomO`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 444 à 454. Texte source, preuve exclue :

```lean
/-- A leaf of the source of an `ok` transfer whose corresponding leaf is not observed is in the
domain before the transfer, under `HXfer` (Spec 1 §63.1, §63.3). On a well-formed state (C20). -/
theorem transfer_source_vdomO {K' : TyContract} {s : SC} {c src dst r l : Nat}
    (hwf : ConcurrentWF s) (hp : TransferPreC ks.toK s c src dst)
    (hx : HXfer ks K' s.P src dst) (hr : r ∈ footprint s.P src)
    (hc : corr s.P src dst r = some l) (hno : ¬ Observed ks l) : VDomO ks s r :=
```

Sortie de `#check @Ern.ControlFlow.transfer_source_vdomO` :

```text
@transfer_source_vdomO : ∀ {ks : KShared} {K' : TyContract} {s : SC} {c src dst r l : Nat},
  ConcurrentWF s →
    TransferPreC ks.toK s c src dst →
      HXfer ks K' s.P src dst → r ∈ footprint s.P src → corr s.P src dst r = some l → ¬Observed ks l → VDomO ks s r
```

Axiomes : `propext`, `Quot.sound`.

**`storedBy_holder`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 493 à 501. Texte source, preuve exclue :

```lean
/-- The holder of an authority is one place. -/
theorem storedBy_holder {s : SC} {l r a : Nat} (h₁ : StoredBy s l a) (h₂ : StoredBy s r a) :
    l = r :=
```

Sortie de `#check @Ern.ControlFlow.storedBy_holder` :

```text
@storedBy_holder : ∀ {s : SC} {l r a : Nat}, StoredBy s l a → StoredBy s r a → l = r
```

Axiomes : `propext`.

**`transfer_stored_follows`** — `formal/Ern/ControlFlow/ObsStoreHolder.lean`, lignes 503 à 535. Texte source, preuve exclue :

```lean
/-- **A stored authority follows its leaf** (B1.4.3, P09; Spec 1 §63 `ok` effect, §65, §82.3). Let
the leaf `r` of the source of an `ok` transfer hold the stored authority `a`, and `l` be the leaf
of the destination that corresponds to it. After the step, `l` holds `a`; if `l` is in the domain
of the store, its content is `rep a`; `r` no longer holds `a` and is out of the domain. -/
theorem transfer_stored_follows {K' : TyContract} {rep : Nat → Nat} {c src dst : Nat}
    {w : KWritten (.transfer src dst)} {o : OObs ks K (.kernel (.transfer src dst) w)}
    {st st' : EState}
    (h : ObsStep ks L K T (obsD ks rep) (.kernel (.transfer src dst) w) c o st st')
    (hwf : ConcurrentWF st.1.1) (hx : HXfer ks K' st.1.1.P src dst) (hh : HolderInit st.1.1)
    (hrep : StoredRepr rep ks st.1.1 st.2) {r l a : Nat} (hb : StoredBy st.1.1 r a)
    (hr : r ∈ footprint st.1.1.P src) (hc : corr st.1.1.P src dst r = some l) :
    StoredBy st'.1.1 l a ∧ (VDomO ks st'.1.1 l → st'.2 l = some (rep a)) ∧
      ¬ StoredBy st'.1.1 r a ∧ ¬ VDomO ks st'.1.1 r :=
```

Sortie de `#check @Ern.ControlFlow.transfer_stored_follows` :

```text
@transfer_stored_follows : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {K' : TyContract}
  {rep : Nat → Nat} {c src dst : Nat} {w : KWritten (KernelOp.transfer src dst)}
  {o : OObs ks K (EReq.kernel (KernelOp.transfer src dst) w)} {st st' : EState},
  ObsStep ks L K T (obsD ks rep) (EReq.kernel (KernelOp.transfer src dst) w) c o st st' →
    ConcurrentWF st.fst.fst →
      HXfer ks K' st.fst.fst.P src dst →
        HolderInit st.fst.fst →
          StoredRepr rep ks st.fst.fst st.snd →
            ∀ {r l a : Nat},
              StoredBy st.fst.fst r a →
                r ∈ footprint st.fst.fst.P src →
                  corr st.fst.fst.P src dst r = some l →
                    StoredBy st'.fst.fst l a ∧
                      (VDomO ks st'.fst.fst l → st'.snd l = some (rep a)) ∧
                        ¬StoredBy st'.fst.fst r a ∧ ¬VDomO ks st'.fst.fst r
```

Axiomes : `propext`, `Quot.sound`.

### `VEffects.lean`

**`vMode_modify`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 44 à 50. Texte source, preuve exclue :

```lean
/-- A step that fixes or invalidates a leaf employs `Modify` on it. -/
theorem vMode_modify {x : ObsRec ks K} {l : Nat} (h : x.FixesV ks l ∨ x.InvalidatesV ks l) :
    x.vMode ks l = .modify :=
```

Sortie de `#check @Ern.ControlFlow.vMode_modify` :

```text
@vMode_modify : ∀ {ks : KShared} {K : TyContract} {x : ObsRec ks K} {l : Nat},
  ObsRec.FixesV ks x l ∨ ObsRec.InvalidatesV ks x l → ObsRec.vMode ks x l = Mode.modify
```

Axiomes : `propext`, `Quot.sound`.

**`invalidatesV_iff`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 81 à 92. Texte source, preuve exclue :

```lean
/-- An invalidation ends the validity of the storage of the leaf, or takes the leaf out of the
domain with no end of validity (C27). -/
theorem invalidatesV_iff {x : ObsRec ks K} {l : Nat} :
    x.InvalidatesV ks l ↔ x.EndsValidityV ks l ∨ x.LeavesV ks l :=
```

Sortie de `#check @Ern.ControlFlow.invalidatesV_iff` :

```text
@invalidatesV_iff : ∀ {ks : KShared} {K : TyContract} {x : ObsRec ks K} {l : Nat},
  ObsRec.InvalidatesV ks x l ↔ ObsRec.EndsValidityV ks x l ∨ ObsRec.LeavesV ks x l
```

Axiomes : `propext`, `Quot.sound`.

**`isTransfer_iff`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 109 à 114. Texte source, preuve exclue :

```lean
/-- A request of `EReq.IsTransfer` is a transfer. -/
theorem isTransfer_iff {r : EReq} (h : r.IsTransfer = true) :
    ∃ src dst, ∃ w : KWritten (.transfer src dst), r = .kernel (.transfer src dst) w :=
```

Sortie de `#check @Ern.ControlFlow.isTransfer_iff` :

```text
@isTransfer_iff : ∀ {r : EReq}, r.IsTransfer = true → ∃ src dst w, r = EReq.kernel (KernelOp.transfer src dst) w
```

Axiomes : `propext`.

**`noAccess_realized`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 148 à 155. Texte source, preuve exclue :

```lean
/-- A step of a request of `EReq.Realized` has no classified access. -/
theorem noAccess_realized {Rc : CtlOrders} {σ : Nat → RefState} {steps : List (ObsRec ks K)}
    {i : Nat} {x : ObsRec ks K} (hx : steps[i]? = some x) (h : x.req.Realized = true)
    (l : Nat) : NoAccessOn ks L Rc σ (olabels steps) i l :=
```

Sortie de `#check @Ern.ControlFlow.noAccess_realized` :

```text
@noAccess_realized : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {Rc : CtlOrders} {σ : Nat → RefState}
  {steps : List (ObsRec ks K)} {i : Nat} {x : ObsRec ks K},
  steps[i]? = some x → x.req.Realized = true → ∀ (l : Nat), NoAccessOn ks L Rc σ (olabels steps) i l
```

Axiomes : `propext`, `Quot.sound`.

**`ctxAt_olabels`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 157 à 161. Texte source, preuve exclue :

```lean
/-- The context of a step of the list of labels of the steps. -/
theorem ctxAt_olabels {steps : List (ObsRec ks K)} {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) : ctxAt (olabels steps) i = x.ctx :=
```

Sortie de `#check @Ern.ControlFlow.ctxAt_olabels` :

```text
@ctxAt_olabels : ∀ {ks : KShared} {K : TyContract} {steps : List (ObsRec ks K)} {i : Nat} {x : ObsRec ks K},
  steps[i]? = some x → ctxAt (olabels steps) i = x.ctx
```

Axiomes : `propext`.

**`transfer_step`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 169 à 179. Texte source, preuve exclue :

```lean
/-- The precondition and the effect of the step of a transfer. -/
theorem transfer_step (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) :
    TransferPreC ks.toK x.pre.1.1 x.ctx src dst ∧
      x.post.1.1 = transferEffC x.pre.1.1 x.ctx src dst :=
```

Sortie de `#check @Ern.ControlFlow.transfer_step` :

```text
@transfer_step : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {x : ObsRec ks K} {src dst : Nat} {w : KWritten (KernelOp.transfer src dst)},
  ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post →
    x.req = EReq.kernel (KernelOp.transfer src dst) w →
      TransferPreC ks.toK x.pre.fst.fst x.ctx src dst ∧ x.post.fst.fst = transferEffC x.pre.fst.fst x.ctx src dst
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_usable_after`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 181 à 189. Texte source, preuve exclue :

```lean
/-- A place usable before an `ok` transfer is usable after it (Spec 1 §63.14). -/
theorem transfer_usable_after {s : SC} {c : Nat} (hwf : ConcurrentWF s)
    (hp : TransferPreC ks.toK s c src dst) {q : Nat} (h : s.flat.Usable q) :
    (transferEffC s c src dst).flat.Usable q :=
```

Sortie de `#check @Ern.ControlFlow.transfer_usable_after` :

```text
@transfer_usable_after : ∀ {ks : KShared} {src dst : Nat} {s : SC} {c : Nat},
  ConcurrentWF s →
    TransferPreC ks.toK s c src dst → ∀ {q : Nat}, s.flat.Usable q → (transferEffC s c src dst).flat.Usable q
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_source_out`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 191 à 199. Texte source, preuve exclue :

```lean
/-- A leaf of the source of an `ok` transfer is not in the domain after it: it is `Moved`
(Spec 1 §63 `ok` effect). -/
theorem transfer_source_out {s : SC} {c : Nat} (hp : TransferPreC ks.toK s c src dst)
    (hl : l ∈ footprint s.P src) : ¬ VDomO ks (transferEffC s c src dst) l :=
```

Sortie de `#check @Ern.ControlFlow.transfer_source_out` :

```text
@transfer_source_out : ∀ {ks : KShared} {src dst l : Nat} {s : SC} {c : Nat},
  TransferPreC ks.toK s c src dst → l ∈ footprint s.P src → ¬VDomO ks (transferEffC s c src dst) l
```

Axiomes : `propext`, `Quot.sound`.

**`transfer_effect_leaf`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 271 à 280. Texte source, preuve exclue :

```lean
/-- Every leaf on which a transfer has an effect is a leaf of its source or of its destination
(Spec 1 §63 `ok` effect). On a well-formed state (C20). -/
theorem transfer_effect_leaf (hs : ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post)
    (hr : x.req = .kernel (.transfer src dst) w) (hwf : ConcurrentWF x.pre.1.1)
    (h : x.FixesV ks l ∨ x.ReadsVO ks l ∨ x.InvalidatesV ks l) :
    l ∈ footprint x.pre.1.1.P src ∨ l ∈ footprint x.pre.1.1.P dst :=
```

Sortie de `#check @Ern.ControlFlow.transfer_effect_leaf` :

```text
@transfer_effect_leaf : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {x : ObsRec ks K} {src dst l : Nat} {w : KWritten (KernelOp.transfer src dst)},
  ObsStep ks L K T D x.req x.ctx x.obs x.pre x.post →
    x.req = EReq.kernel (KernelOp.transfer src dst) w →
      ConcurrentWF x.pre.fst.fst →
        ObsRec.FixesV ks x l ∨ ObsRec.ReadsVO ks x l ∨ ObsRec.InvalidatesV ks x l →
          l ∈ footprint x.pre.fst.fst.P src ∨ l ∈ footprint x.pre.fst.fst.P dst
```

Axiomes : `propext`, `Quot.sound`.

**`cap_of_hasRightFree`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 348 à 353. Texte source, preuve exclue :

```lean
/-- A guard-free right over a place gives the capability on each of its leaves (C22.6, C43). -/
theorem cap_of_hasRightFree {st : SC × SyncReg} {c q l : Nat} {m : Mode} (hF : FramesC st.1)
    (h : HasRightFree st c m q) (hl : l ∈ footprint st.1.P q) :
    Allows (cap st.1 st.2 c l) m :=
```

Sortie de `#check @Ern.ControlFlow.cap_of_hasRightFree` :

```text
@cap_of_hasRightFree : ∀ {st : SC × SyncReg} {c q l : Nat} {m : Mode},
  FramesC st.fst → HasRightFree st c m q → l ∈ footprint st.fst.P q → Allows (cap st.fst st.snd c l) m
```

Axiomes : `propext`, `Quot.sound`.

**`encap_rights`** — `formal/Ern/ControlFlow/VEffects.lean`, lignes 359 à 377. Texte source, preuve exclue :

```lean
/-- The rights that an `EncapsulatedTrace` reads at the step of rank `i` (C22.6), in the state
before the step, with the frame condition of that state (C20). -/
theorem encap_rights (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h0 : st₀.1 = (SC.ofS3 (S3.init statics), [], [])) (hch : OChain L T D st₀ steps)
    (hrun : EncapRun pm ks L (oNamed st₀ steps) (olabels steps)) {i : Nat} {x : ObsRec ks K}
    (hx : steps[i]? = some x) :
    RightsReadFree ks L x.pre.1 (eLabel x.req x.ctx x.obs.1) ∧ KInvCA x.pre.1.1 ∧
      KInvCA x.post.1.1 :=
```

Sortie de `#check @Ern.ControlFlow.encap_rights` :

```text
@encap_rights : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {pm : ProviderMeta} {statics : Statics} {st₀ : EState} {steps : List (ObsRec ks K)},
  DDSound ks.toK →
    StaticsOK statics →
      st₀.fst = (SC.ofS3 (S3.init statics), [], []) →
        OChain L T D st₀ steps →
          EncapRun pm ks L (oNamed st₀ steps) (olabels steps) →
            ∀ {i : Nat} {x : ObsRec ks K},
              steps[i]? = some x →
                RightsReadFree ks L x.pre.fst (eLabel x.req x.ctx x.obs.fst) ∧
                  KInvCA x.pre.fst.fst ∧ KInvCA x.post.fst.fst
```

Axiomes : `propext`, `Quot.sound`.

### `VCoherenceExt.lean`

**`vClass_classified`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 82 à 93. Texte source, preuve exclue :

```lean
/-- An effect of the class of the classified accesses: the step neither begins nor ends a
validity, is not of `EReq.Realized` and does not invalidate the leaf. -/
theorem vClass_classified (h : x.vClass ks l = .classified) :
    ¬ x.EndsValidityV ks l ∧ ¬ x.BeginsValidityV ks l ∧ ¬ x.req.Realized = true ∧
      ¬ x.InvalidatesV ks l :=
```

Sortie de `#check @Ern.ControlFlow.vClass_classified` :

```text
@vClass_classified : ∀ {ks : KShared} {K : TyContract} {x : ObsRec ks K} {l : Nat},
  ObsRec.vClass ks x l = VClass.classified →
    ¬ObsRec.EndsValidityV ks x l ∧ ¬ObsRec.BeginsValidityV ks x l ∧ ¬x.req.Realized = true ∧ ¬ObsRec.InvalidatesV ks x l
```

Axiomes : `propext`, `Quot.sound`.

**`vClass_realized`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 95 à 103. Texte source, preuve exclue :

```lean
/-- An effect of the class of the realizations is one of a request of `EReq.Realized`. -/
theorem vClass_realized (h : x.vClass ks l = .realized) : x.req.Realized = true :=
```

Sortie de `#check @Ern.ControlFlow.vClass_realized` :

```text
@vClass_realized : ∀ {ks : KShared} {K : TyContract} {x : ObsRec ks K} {l : Nat},
  ObsRec.vClass ks x l = VClass.realized → x.req.Realized = true
```

Axiomes : `propext`, `Quot.sound`.

**`vClass_logical`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 105 à 113. Texte source, preuve exclue :

```lean
/-- An effect of the logical class invalidates the leaf. -/
theorem vClass_logical (h : x.vClass ks l = .logical) : x.InvalidatesV ks l :=
```

Sortie de `#check @Ern.ControlFlow.vClass_logical` :

```text
@vClass_logical : ∀ {ks : KShared} {K : TyContract} {x : ObsRec ks K} {l : Nat},
  ObsRec.vClass ks x l = VClass.logical → ObsRec.InvalidatesV ks x l
```

Axiomes : `propext`, `Quot.sound`.

**`VConflictAt.touches`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 115 à 125. Texte source, preuve exclue :

```lean
/-- The two steps of a conflict have an effect on the leaf. -/
theorem VConflictAt.touches {x y : ObsRec ks K} {l : Nat} (h : VConflictAt ks x y l) :
    x.Touches ks l ∧ y.Touches ks l :=
```

Sortie de `#check @Ern.ControlFlow.VConflictAt.touches` :

```text
@VConflictAt.touches : ∀ {ks : KShared} {K : TyContract} {x y : ObsRec ks K} {l : Nat},
  VConflictAt ks x y l → ObsRec.Touches ks x l ∧ ObsRec.Touches ks y l
```

Axiomes : `propext`, `Quot.sound`.

**`classified_access`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 137 à 148. Texte source, preuve exclue :

```lean
/-- A step with an effect of the class of the classified accesses has a classified access to
the leaf. -/
theorem classified_access {σ : Nat → RefState} (hec : VEffectCorr ks L Rc σ steps ρ) {n l : Nat}
    {z : ObsRec ks K} (hz : steps[n]? = some z) (ht : z.Touches ks l)
    (hc : z.vClass ks l = .classified) :
    ∃ ax, StepAccess ks L Rc σ (olabels steps) n ax ∧ ax.leaf = l :=
```

Sortie de `#check @Ern.ControlFlow.classified_access` :

```text
@classified_access : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E : Type} {Rc : CtlOrders} {ρ : StepEvents E}
  {steps : List (ObsRec ks K)} {σ : Nat → RefState},
  VEffectCorr ks L Rc σ steps ρ →
    ∀ {n l : Nat} {z : ObsRec ks K},
      steps[n]? = some z →
        ObsRec.Touches ks z l →
          ObsRec.vClass ks z l = VClass.classified → ∃ ax, StepAccess ks L Rc σ (olabels steps) n ax ∧ ax.leaf = l
```

Axiomes : `propext`, `Quot.sound`.

**`ochain_stay`** — `formal/Ern/ControlFlow/VCoherenceExt.lean`, lignes 306 à 338. Texte source, preuve exclue :

```lean
/-- Between a step and a later one before which the leaf is in the domain, when no step between
them fixes the leaf: the leaf is in the domain after the first, and no step between them
invalidates it. A leaf that leaves the domain returns to it only by a step that fixes it. -/
theorem ochain_stay (hch : OChain L T D st₀ steps) (hfr : VFrame ks steps) :
    ∀ n k z x, steps[k]? = some z → steps[k + n + 1]? = some x → VDomO ks x.pre.1.1 l →
      (∀ m w, k < m → m < k + n + 1 → steps[m]? = some w → ¬ w.FixesV ks l) →
      VDomO ks z.post.1.1 l ∧
        ∀ m w, k < m → m < k + n + 1 → steps[m]? = some w → ¬ w.InvalidatesV ks l :=
```

Sortie de `#check @Ern.ControlFlow.ochain_stay` :

```text
@ochain_stay : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {st₀ : EState}
  {steps : List (ObsRec ks K)} {l : Nat},
  OChain L T D st₀ steps →
    VFrame ks steps →
      ∀ (n k : Nat) (z x : ObsRec ks K),
        steps[k]? = some z →
          steps[k + n + 1]? = some x →
            VDomO ks x.pre.fst.fst l →
              (∀ (m : Nat) (w : ObsRec ks K), k < m → m < k + n + 1 → steps[m]? = some w → ¬ObsRec.FixesV ks w l) →
                VDomO ks z.post.fst.fst l ∧
                  ∀ (m : Nat) (w : ObsRec ks K),
                    k < m → m < k + n + 1 → steps[m]? = some w → ¬ObsRec.InvalidatesV ks w l
```

Axiomes : `propext`, `Quot.sound`.

### `VEffectsCheck.lean`

**`EReq.rsupp`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 25 à 31. Déclaration entière :

```lean
/-- The leaves a request may read (Spec 1 §63, §66; C5): those of an ordinary read, the leaves of
the source of a transfer, the leaves of the sources of a by-value context creation. -/
def EReq.rsupp : EReq → RefState → RefState → List Nat
  | .kernel (.read _ ls) _, _, _ => ls
  | .kernel (.transfer src _) _, s, _ => footprint s.1.P src
  | .spawnVal _ _ vs, _, s' => vs.flatMap fun v => footprint s'.1.P v.1
  | _, _, _ => []
```

Sortie de `#check @Ern.ControlFlow.EReq.rsupp` :

```text
EReq.rsupp : EReq → RefState → RefState → List Nat
```

**`EReq.fsupp`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 33 à 46. Déclaration entière :

```lean
/-- The leaves in which a request may write, move or store a content (Spec 1 §63, §65, §67, §68,
§77; C5, C39). -/
def EReq.fsupp : EReq → RefState → RefState → List Nat
  | .kernel (.write _ ls) _, _, _ => ls
  | .kernel (.writeShared _ ls) _, _, _ => ls
  | .kernel (.transfer src dst) _, s, _ => (footprint s.1.P src).filterMap (corr s.1.P src dst)
  | .kernel (.store _ p) _, _, _ => [p]
  | .store _ region _ _, _, _ => region
  | .rmw _ l' _ _, _, _ => [l']
  | .cas _ l' _ _ _ _, _, _ => [l']
  | .issue _ _ dst, _, _ => [dst]
  | .spawnVal _ _ vs, _, s' =>
    vs.flatMap fun v => (footprint s'.1.P v.1).filterMap (corr s'.1.P v.1 v.2)
  | _, _, _ => []
```

Sortie de `#check @Ern.ControlFlow.EReq.fsupp` :

```text
EReq.fsupp : EReq → RefState → RefState → List Nat
```

**`ObsRec.ReadsB`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 48 à 50. Déclaration entière :

```lean
/-- An upper approximation of `ObsRec.ReadsVO`, decidable. -/
def ObsRec.ReadsB (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  VDomO ks x.pre.1.1 l ∧ l ∈ x.req.rsupp x.pre.1 x.post.1
```

Sortie de `#check @Ern.ControlFlow.ObsRec.ReadsB` :

```text
@ObsRec.ReadsB : {K : TyContract} → (ks : KShared) → ObsRec ks K → Nat → Prop
```

**`ObsRec.TouchesB`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 55 à 57. Déclaration entière :

```lean
/-- An upper approximation of `ObsRec.Touches`, decidable. -/
abbrev ObsRec.TouchesB (ks : KShared) (x : ObsRec ks K) (l : Nat) : Prop :=
  x.FixesV ks l ∨ x.ReadsB ks l ∨ x.InvalidatesV ks l
```

Sortie de `#check @Ern.ControlFlow.ObsRec.TouchesB` :

```text
@ObsRec.TouchesB : {K : TyContract} → (ks : KShared) → ObsRec ks K → Nat → Prop
```

**`VConflictB`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 59 à 62. Déclaration entière :

```lean
/-- An upper approximation of `VConflictAt`, decidable. -/
def VConflictB (ks : KShared) (x y : ObsRec ks K) (l : Nat) : Prop :=
  ((x.FixesV ks l ∨ x.InvalidatesV ks l) ∧ y.TouchesB ks l) ∨
    ((y.FixesV ks l ∨ y.InvalidatesV ks l) ∧ x.TouchesB ks l)
```

Sortie de `#check @Ern.ControlFlow.VConflictB` :

```text
@VConflictB : {K : TyContract} → (ks : KShared) → ObsRec ks K → ObsRec ks K → Nat → Prop
```

**`readsB_of_reads`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 71 à 86. Texte source, preuve exclue :

```lean
theorem readsB_of_reads (h : x.ReadsVO ks l) : x.ReadsB ks l :=
```

Sortie de `#check @Ern.ControlFlow.readsB_of_reads` :

```text
@readsB_of_reads : ∀ {ks : KShared} {K : TyContract} {x : ObsRec ks K} {l : Nat},
  ObsRec.ReadsVO ks x l → ObsRec.ReadsB ks x l
```

Axiomes : `propext`, `Quot.sound`.

**`touchesB_of_touches`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 88 à 89. Texte source, preuve exclue :

```lean
theorem touchesB_of_touches (h : x.Touches ks l) : x.TouchesB ks l :=
```

Sortie de `#check @Ern.ControlFlow.touchesB_of_touches` :

```text
@touchesB_of_touches : ∀ {ks : KShared} {K : TyContract} {x : ObsRec ks K} {l : Nat},
  ObsRec.Touches ks x l → ObsRec.TouchesB ks x l
```

Axiomes : `propext`, `Quot.sound`.

**`vconflictB_of`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 91 à 95. Texte source, preuve exclue :

```lean
theorem vconflictB_of (h : VConflictAt ks x y l) : VConflictB ks x y l :=
```

Sortie de `#check @Ern.ControlFlow.vconflictB_of` :

```text
@vconflictB_of : ∀ {ks : KShared} {K : TyContract} {x y : ObsRec ks K} {l : Nat},
  VConflictAt ks x y l → VConflictB ks x y l
```

Axiomes : `propext`, `Quot.sound`.

**`fixesV_supp`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 97 à 165. Texte source, preuve exclue :

```lean
/-- A leaf a step fixes is a leaf of `EReq.fsupp` or a leaf of the domain after the step. -/
theorem fixesV_supp (h : x.FixesV ks l) :
    l ∈ x.req.fsupp x.pre.1 x.post.1 ∨ VDomO ks x.post.1.1 l :=
```

Sortie de `#check @Ern.ControlFlow.fixesV_supp` :

```text
@fixesV_supp : ∀ {ks : KShared} {K : TyContract} {x : ObsRec ks K} {l : Nat},
  ObsRec.FixesV ks x l → l ∈ x.req.fsupp x.pre.fst x.post.fst ∨ VDomO ks x.post.fst.fst l
```

Axiomes : `propext`, `Quot.sound`.

**`TouchBound`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 169 à 173. Déclaration entière :

```lean
/-- A bound on the leaves of the effects of the steps: the places of the states and the leaves
of `EReq.fsupp` are below `B`. -/
def TouchBound (ks : KShared) (steps : List (ObsRec ks K)) (B : Nat) : Prop :=
  ∀ x ∈ steps, x.pre.1.1.P.length ≤ B ∧ x.post.1.1.P.length ≤ B ∧
    ∀ l ∈ x.req.fsupp x.pre.1 x.post.1, l < B
```

Sortie de `#check @Ern.ControlFlow.TouchBound` :

```text
@TouchBound : {K : TyContract} → (ks : KShared) → List (ObsRec ks K) → Nat → Prop
```

**`touch_lt`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 178 à 187. Texte source, preuve exclue :

```lean
/-- A leaf on which a step has an effect is below the bound. -/
theorem touch_lt {steps : List (ObsRec ks K)} {B : Nat} (hB : TouchBound ks steps B)
    {x : ObsRec ks K} (hx : x ∈ steps) {l : Nat} (ht : x.TouchesB ks l) : l < B :=
```

Sortie de `#check @Ern.ControlFlow.touch_lt` :

```text
@touch_lt : ∀ {ks : KShared} {K : TyContract} {steps : List (ObsRec ks K)} {B : Nat},
  TouchBound ks steps B → ∀ {x : ObsRec ks K}, x ∈ steps → ∀ {l : Nat}, ObsRec.TouchesB ks x l → l < B
```

Axiomes : `propext`, `Quot.sound`.

**`VEffectAccAt`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 196 à 203. Déclaration entière :

```lean
/-- The check of the classified accesses of `VEffectCorr` for the step `x` of rank `i` and the
leaf `l`. -/
def VEffectAccAt (x : ObsRec ks K) (i l : Nat) : Prop :=
  (x.FixesV ks l → x.vClass ks l = .classified →
    ∃ ax ∈ stepAcc ks L Rc σ (olabels steps) i,
      ax.leaf = l ∧ ax.kind.Writes ∧ ax.order = none) ∧
  (x.ReadsB ks l → x.vClass ks l = .classified →
    ∃ ax ∈ stepAcc ks L Rc σ (olabels steps) i, ax.leaf = l ∧ ax.order = none)
```

Sortie de `#check @Ern.ControlFlow.VEffectAccAt` :

```text
VEffectAccAt : (ks : KShared) →
  MutexLayout → {K : TyContract} → CtlOrders → (Nat → RefState) → List (ObsRec ks K) → ObsRec ks K → Nat → Nat → Prop
```

**`VEffectCapAt`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 208 à 216. Déclaration entière :

```lean
/-- The check of the other classes of `VEffectCorr` for the step `x` of rank `i` and the leaf
`l`. -/
def VEffectCapAt (x : ObsRec ks K) (i l : Nat) : Prop :=
  (x.TouchesB ks l → x.vClass ks l = .realized → x.req.IsTransfer = false →
    cap (σ i).1 (σ i).2.1 x.ctx l = some .modify ∧ (x.FixesV ks l ∨ x.InvalidatesV ks l)) ∧
  (x.vClass ks l = .logical →
    cap (σ i).1 (σ i).2.1 x.ctx l = some .modify ∧
      ∀ ax ∈ stepAcc ks L Rc σ (olabels steps) i, ax.leaf ≠ l) ∧
  (x.EndsValidityV ks l → ∀ ax ∈ stepAcc ks L Rc σ (olabels steps) i, ax.leaf ≠ l)
```

Sortie de `#check @Ern.ControlFlow.VEffectCapAt` :

```text
VEffectCapAt : (ks : KShared) →
  MutexLayout → {K : TyContract} → CtlOrders → (Nat → RefState) → List (ObsRec ks K) → ObsRec ks K → Nat → Nat → Prop
```

**`VEffectCheck`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 221 à 224. Déclaration entière :

```lean
/-- The check of `VEffectCorr` on the leaves below `B`; every step has an event. -/
def VEffectCheck : Prop :=
  ∀ i (h : i < steps.length), (ρ.ev i).isSome = true ∧ ∀ l, l < B →
    VEffectAccAt ks L Rc σ steps steps[i] i l ∧ VEffectCapAt ks L Rc σ steps steps[i] i l
```

Sortie de `#check @Ern.ControlFlow.VEffectCheck` :

```text
VEffectCheck : (ks : KShared) →
  MutexLayout →
    {K : TyContract} → {E : Type} → CtlOrders → (Nat → RefState) → List (ObsRec ks K) → StepEvents E → Nat → Prop
```

**`EffectHandoffAt`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 233 à 240. Déclaration entière :

```lean
/-- The check of `EffectHandoff` for the steps `x` and `y` of ranks `i` and `j` and the leaf
`l`. -/
def EffectHandoffAt (x y : ObsRec ks K) (i j l : Nat) : Prop :=
  x.ctx ≠ y.ctx → VConflictB ks x y l →
    ((∀ ax ∈ stepAcc ks L Rc σ (olabels steps) i, ax.leaf ≠ l) ∨
      (∀ ax ∈ stepAcc ks L Rc σ (olabels steps) j, ax.leaf ≠ l)) →
    IncompatModify (cap (σ i).1 (σ i).2.1 x.ctx l) (y.vMode ks l) →
    EffHandoff σ (olabels steps) G ρ i j l (y.vMode ks l)
```

Sortie de `#check @Ern.ControlFlow.EffectHandoffAt` :

```text
EffectHandoffAt : (ks : KShared) →
  MutexLayout →
    {K : TyContract} →
      {E U V S : Type} →
        CtlOrders →
          (Nat → RefState) →
            List (ObsRec ks K) → Graph E Nat U V S → StepEvents E → ObsRec ks K → ObsRec ks K → Nat → Nat → Nat → Prop
```

**`EffectHandoffCheck`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 246 à 249. Déclaration entière :

```lean
/-- The check of `EffectHandoff` on the leaves below `B`. -/
def EffectHandoffCheck : Prop :=
  ∀ j (hj : j < steps.length), ∀ i (hi : i < j), ∀ l, l < B →
    EffectHandoffAt ks L Rc σ steps G ρ (steps[i]'(Nat.lt_trans hi hj)) steps[j] i j l
```

Sortie de `#check @Ern.ControlFlow.EffectHandoffCheck` :

```text
EffectHandoffCheck : (ks : KShared) →
  MutexLayout →
    {K : TyContract} →
      {E U V S : Type} →
        CtlOrders → (Nat → RefState) → List (ObsRec ks K) → Graph E Nat U V S → StepEvents E → Nat → Prop
```

**`ValidityOnceCheck`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 255 à 261. Déclaration entière :

```lean
/-- The check of `ValidityOnce` on the leaves below `B`. -/
def ValidityOnceCheck : Prop :=
  ∀ i (hi : i < steps.length), ∀ l, l < B →
    (steps[i].EndsValidityV ks l →
      ∀ j (hj : j < steps.length), i < j → ¬ steps[j].TouchesB ks l) ∧
    (steps[i].BeginsValidityV ks l →
      ∀ j (hj : j < steps.length), steps[j].TouchesB ks l → steps[i].ctx = steps[j].ctx)
```

Sortie de `#check @Ern.ControlFlow.ValidityOnceCheck` :

```text
ValidityOnceCheck : (ks : KShared) → {K : TyContract} → List (ObsRec ks K) → Nat → Prop
```

**`ValidityCorrAt`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 266 à 269. Déclaration entière :

```lean
/-- The check of `ValidityCorr` for the step `x`, its event `a` and the leaf `l`. -/
def ValidityCorrAt (sid : E → S) (ι : Nat → S) (x : ObsRec ks K) (l : Nat) (a : E) : Prop :=
  ((x.FixesV ks l ∨ x.ReadsB ks l) → x.vClass ks l = .classified → G.IsAcc a ∧ sid a = ι l) ∧
    (x.EndsValidityV ks l → G.EndOf a (ι l))
```

Sortie de `#check @Ern.ControlFlow.ValidityCorrAt` :

```text
ValidityCorrAt : (ks : KShared) →
  {K : TyContract} → {E U V S : Type} → Graph E Nat U V S → (E → S) → (Nat → S) → ObsRec ks K → Nat → E → Prop
```

**`ValidityCorrCheck`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 275 à 278. Déclaration entière :

```lean
/-- The check of `ValidityCorr` on the leaves below `B`. -/
def ValidityCorrCheck (sid : E → S) (ι : Nat → S) : Prop :=
  ∀ i (h : i < steps.length), ∀ l, l < B →
    OptP (ρ.ev i) (ValidityCorrAt ks G sid ι steps[i] l) True
```

Sortie de `#check @Ern.ControlFlow.ValidityCorrCheck` :

```text
ValidityCorrCheck : (ks : KShared) →
  {K : TyContract} →
    {E U V S : Type} → List (ObsRec ks K) → Graph E Nat U V S → StepEvents E → Nat → (E → S) → (Nat → S) → Prop
```

**`validityCorr_of_check`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 286 à 300. Texte source, preuve exclue :

```lean
/-- `ValidityCorr` from its check under the bound. -/
theorem validityCorr_of_check {sid : E → S} {ι : Nat → S} (hB : TouchBound ks steps B)
    (h : ValidityCorrCheck ks steps G ρ B sid ι) : ValidityCorr ks steps G ρ sid ι :=
```

Sortie de `#check @Ern.ControlFlow.validityCorr_of_check` :

```text
@validityCorr_of_check : ∀ {ks : KShared} {K : TyContract} {E U V S : Type} {steps : List (ObsRec ks K)}
  {G : Graph E Nat U V S} {ρ : StepEvents E} {B : Nat} {sid : E → S} {ι : Nat → S},
  TouchBound ks steps B → ValidityCorrCheck ks steps G ρ B sid ι → ValidityCorr ks steps G ρ sid ι
```

Axiomes : `propext`, `Quot.sound`.

**`veffectCorr_of_check`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 302 à 333. Texte source, preuve exclue :

```lean
/-- `VEffectCorr` from its check under the bound. -/
theorem veffectCorr_of_check (hB : TouchBound ks steps B)
    (h : VEffectCheck ks L Rc σ steps ρ B) : VEffectCorr ks L Rc σ steps ρ :=
```

Sortie de `#check @Ern.ControlFlow.veffectCorr_of_check` :

```text
@veffectCorr_of_check : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E : Type} {Rc : CtlOrders}
  {σ : Nat → RefState} {steps : List (ObsRec ks K)} {ρ : StepEvents E} {B : Nat},
  TouchBound ks steps B → VEffectCheck ks L Rc σ steps ρ B → VEffectCorr ks L Rc σ steps ρ
```

Axiomes : `propext`, `Quot.sound`.

**`effectHandoff_of_check`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 335 à 345. Texte source, preuve exclue :

```lean
/-- `EffectHandoff` from its check under the bound. -/
theorem effectHandoff_of_check [Events.Enum E] [DecidableEq E] [DecidableRel G.HB]
    (hB : TouchBound ks steps B) (h : EffectHandoffCheck ks L Rc σ steps G ρ B) :
    EffectHandoff ks L Rc σ steps G ρ :=
```

Sortie de `#check @Ern.ControlFlow.effectHandoff_of_check` :

```text
@effectHandoff_of_check : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {E U V S : Type} {Rc : CtlOrders}
  {σ : Nat → RefState} {steps : List (ObsRec ks K)} {G : Graph E Nat U V S} {ρ : StepEvents E} {B : Nat} [Enum E]
  [DecidableEq E] [DecidableRel G.HB],
  TouchBound ks steps B → EffectHandoffCheck ks L Rc σ steps G ρ B → EffectHandoff ks L Rc σ steps G ρ
```

Axiomes : `propext`, `Quot.sound`.

**`validityOnce_of_check`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 347 à 358. Texte source, preuve exclue :

```lean
/-- `ValidityOnce` from its check under the bound. -/
theorem validityOnce_of_check (hB : TouchBound ks steps B)
    (h : ValidityOnceCheck ks steps B) : ValidityOnce ks steps :=
```

Sortie de `#check @Ern.ControlFlow.validityOnce_of_check` :

```text
@validityOnce_of_check : ∀ {ks : KShared} {K : TyContract} {steps : List (ObsRec ks K)} {B : Nat},
  TouchBound ks steps B → ValidityOnceCheck ks steps B → ValidityOnce ks steps
```

Axiomes : `propext`, `Quot.sound`.

**`EReq.readOf`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 364 à 367. Déclaration entière :

```lean
/-- The operands of an ordinary read. -/
def EReq.readOf : EReq → Option (Nat × List Nat)
  | .kernel (.read a ls) _ => some (a, ls)
  | _ => none
```

Sortie de `#check @Ern.ControlFlow.EReq.readOf` :

```text
EReq.readOf : EReq → Option (Nat × List Nat)
```

**`EReq.transferOf`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 369 à 372. Déclaration entière :

```lean
/-- The operands of a transfer. -/
def EReq.transferOf : EReq → Option (Nat × Nat)
  | .kernel (.transfer src dst) _ => some (src, dst)
  | _ => none
```

Sortie de `#check @Ern.ControlFlow.EReq.transferOf` :

```text
EReq.transferOf : EReq → Option (Nat × Nat)
```

**`readOf_eq`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 374 à 381. Texte source, preuve exclue :

```lean
theorem readOf_eq {r : EReq} {a : Nat} {ls : List Nat} (h : r.readOf = some (a, ls)) :
    ∃ w, r = .kernel (.read a ls) w :=
```

Sortie de `#check @Ern.ControlFlow.readOf_eq` :

```text
@readOf_eq : ∀ {r : EReq} {a : Nat} {ls : List Nat},
  r.readOf = some (a, ls) → ∃ w, r = EReq.kernel (KernelOp.read a ls) w
```

Axiomes : `propext`.

**`transferOf_eq`** — `formal/Ern/ControlFlow/VEffectsCheck.lean`, lignes 383 à 390. Texte source, preuve exclue :

```lean
theorem transferOf_eq {r : EReq} {src dst : Nat} (h : r.transferOf = some (src, dst)) :
    ∃ w, r = .kernel (.transfer src dst) w :=
```

Sortie de `#check @Ern.ControlFlow.transferOf_eq` :

```text
@transferOf_eq : ∀ {r : EReq} {src dst : Nat},
  r.transferOf = some (src, dst) → ∃ w, r = EReq.kernel (KernelOp.transfer src dst) w
```

Axiomes : `propext`.

### `AcceptFacts.lean`

**`SState.den_cons`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 96 à 99. Texte source, preuve exclue :

```lean
/-- The denotation of an analysis state with one more fact. -/
theorem SState.den_cons {f : SFact K} {A : SState K} {e : Env} {s : EState} :
    SState.den (f :: A) e s ↔ f.den e s ∧ A.den e s :=
```

Sortie de `#check @Ern.ControlFlow.SState.den_cons` :

```text
@SState.den_cons : ∀ {K : TyContract} {f : SFact K} {A : SState K} {e : Env} {s : EState},
  SState.den (f :: A) e s ↔ f.den e s ∧ A.den e s
```

Axiomes : `propext`, `Quot.sound`.

**`RelyOf.of_guar`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 133 à 136. Texte source, preuve exclue :

```lean
/-- The rely of a context contains the guarantee of every other context. -/
theorem RelyOf.of_guar {c d : Nat} {s s' : EState} (hdc : d ≠ c) (h : GuarOf d s s') :
    RelyOf c s s' :=
```

Sortie de `#check @Ern.ControlFlow.RelyOf.of_guar` :

```text
@RelyOf.of_guar : ∀ {c d : Nat} {s s' : EState}, d ≠ c → GuarOf d s s' → RelyOf c s s'
```

Axiomes : aucun.

**`GuarOf.of_same`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 138 à 150. Texte source, preuve exclue :

```lean
/-- A step that changes neither the contexts nor the authorities nor the registries, that keeps
the kernel invariant and that leaves `Init` every leaf that is, is within the guarantee of every
context. -/
theorem GuarOf.of_same {d : Nat} {s s' : EState} (hwf : KInvCA s.1.1 → KInvCA s'.1.1)
    (hreg : s'.1.2 = s.1.2) (hC : s'.1.1.C = s.1.1.C) (hA : s'.1.1.A = s.1.1.A)
    (hI : ∀ l, s.1.1.I l = .init → s'.1.1.I l = .init) : GuarOf d s s' where
```

Sortie de `#check @Ern.ControlFlow.GuarOf.of_same` :

```text
@GuarOf.of_same : ∀ {d : Nat} {s s' : EState},
  (KInvCA s.fst.fst → KInvCA s'.fst.fst) →
    s'.fst.snd = s.fst.snd →
      s'.fst.fst.C = s.fst.fst.C →
        s'.fst.fst.A = s.fst.fst.A →
          (∀ (l : Nat), s.fst.fst.I l = InitSt.init → s'.fst.fst.I l = InitSt.init) → GuarOf d s s'
```

Axiomes : `propext`, `Quot.sound`.

**`GuarOf.of_eq`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 152 à 158. Texte source, preuve exclue :

```lean
/-- A step that leaves the state of the reference as it is is within the guarantee of every
context. -/
theorem GuarOf.of_eq {d : Nat} {s s' : EState} (h : s'.1 = s.1) : GuarOf d s s' :=
```

Sortie de `#check @Ern.ControlFlow.GuarOf.of_eq` :

```text
@GuarOf.of_eq : ∀ {d : Nat} {s s' : EState}, s'.fst = s.fst → GuarOf d s s'
```

Axiomes : `propext`, `Quot.sound`.

**`usable_of_eff`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 162 à 169. Texte source, preuve exclue :

```lean
/-- A leaf on which an authority has a present effective mode is a usable place, under
`NoDangling` (Spec 1 §49.4, §54). -/
theorem usable_of_eff {t : S3} (hw : WF3 t) (hnd : NoDangling t) {a l : Nat}
    (h : effective t a l ≠ none) : t.Usable l ∧ l ∈ footprint t.P l :=
```

Sortie de `#check @Ern.ControlFlow.usable_of_eff` :

```text
@usable_of_eff : ∀ {t : S3},
  WF3 t → NoDangling t → ∀ {a l : Nat}, effective t a l ≠ none → t.Usable l ∧ l ∈ footprint t.P l
```

Axiomes : `propext`, `Quot.sound`.

**`leafOfUsable_of_eff`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 171 à 176. Texte source, preuve exclue :

```lean
/-- A leaf on which an authority has a present effective mode belongs to a usable place, under
`NoDangling` (Spec 1 §54, §66.1). -/
theorem leafOfUsable_of_eff {t : S3} (hw : WF3 t) (hnd : NoDangling t) {a l : Nat}
    (h : effective t a l ≠ none) : LeafOfUsable t l :=
```

Sortie de `#check @Ern.ControlFlow.leafOfUsable_of_eff` :

```text
@leafOfUsable_of_eff : ∀ {t : S3}, WF3 t → NoDangling t → ∀ {a l : Nat}, effective t a l ≠ none → LeafOfUsable t l
```

Axiomes : `propext`, `Quot.sound`.

**`depsValid_of_usable`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 178 à 182. Texte source, preuve exclue :

```lean
/-- The anchors of the places that contain a usable leaf are valid, under `I3` (Spec 1 §52,
§66.3). -/
theorem depsValid_of_usable {t : S3} (hw : WF3 t) (h3 : I3 t) {l : Nat} (hu : t.Usable l) :
    DepsValid t l :=
```

Sortie de `#check @Ern.ControlFlow.depsValid_of_usable` :

```text
@depsValid_of_usable : ∀ {t : S3}, WF3 t → I3 t → ∀ {l : Nat}, t.Usable l → DepsValid t l
```

Axiomes : `propext`, `Quot.sound`.

**`allows_eff_le`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 184 à 189. Texte source, preuve exclue :

```lean
/-- An effective mode that permits `m` rests on an own mode that permits `m` (Spec 1 §43). -/
theorem allows_eff_le {t : S3} {a l : Nat} {m : Mode} {y : Authority} (hy : t.A[a]? = some y)
    (h : Allows (effective t a l) m) : m.le y.mode :=
```

Sortie de `#check @Ern.ControlFlow.allows_eff_le` :

```text
@allows_eff_le : ∀ {t : S3} {a l : Nat} {m : Mode} {y : Authority},
  t.A[a]? = some y → Allows (effective t a l) m → m.le y.mode
```

Axiomes : `propext`, `Quot.sound`.

**`Held.get`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 193 à 202. Texte source, preuve exclue :

```lean
/-- The parts of `Held`. -/
theorem Held.get {s : SC} {a c : Nat} (h : Held s a c) :
    ∃ y f r, s.stk c = f :: r ∧ s.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f :=
```

Sortie de `#check @Ern.ControlFlow.Held.get` :

```text
@Held.get : ∀ {s : SC} {a c : Nat},
  Held s a c → ∃ y f r, s.stk c = f :: r ∧ s.A[a]? = some y ∧ y.active = true ∧ y.holder = Holder.frame f
```

Axiomes : `propext`.

**`Held.intro`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 204 à 208. Texte source, preuve exclue :

```lean
/-- `Held` from its parts. -/
theorem Held.intro {s : SC} {a c f : Nat} {r : List Nat} {y : Authority} (hs : s.stk c = f :: r)
    (hy : s.A[a]? = some y) (ha : y.active = true) (hh : y.holder = .frame f) : Held s a c :=
```

Sortie de `#check @Ern.ControlFlow.Held.intro` :

```text
@Held.intro : ∀ {s : SC} {a c f : Nat} {r : List Nat} {y : Authority},
  s.stk c = f :: r → s.A[a]? = some y → y.active = true → y.holder = Holder.frame f → Held s a c
```

Axiomes : `propext`.

**`Held.exerFree`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 210 à 216. Texte source, preuve exclue :

```lean
/-- What a context holds by its current frame is exercisable from that frame, when no authority
is the `guarded` authority of a live entry (Spec 1 §43, base case; C22.6). -/
theorem Held.exerFree {s : SC} {reg : SyncReg} {a c : Nat} {m : Mode} {l : Nat} (h : Held s a c)
    (hreg : reg = []) (he : Allows (effective s.flat a l) m) : ExerFree s reg c a m :=
```

Sortie de `#check @Ern.ControlFlow.Held.exerFree` :

```text
@Held.exerFree : ∀ {s : SC} {reg : SyncReg} {a c : Nat} {m : Mode} {l : Nat},
  Held s a c → reg = [] → Allows (effective s.flat a l) m → ExerFree s reg c a m
```

Axiomes : `propext`, `Quot.sound`.

**`Held.outside`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 218 à 225. Texte source, preuve exclue :

```lean
/-- The frame by which a context holds an authority is no frame of another context, under the
kernel invariant (C3: frame identities are globally unique). -/
theorem Held.outside {s : SC} {a c d : Nat} (hk : KInvCA s) (hdc : d ≠ c) (h : Held s a c) :
    ∃ y f r, s.stk c = f :: r ∧ s.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧
      f ∉ s.stk d :=
```

Sortie de `#check @Ern.ControlFlow.Held.outside` :

```text
@Held.outside : ∀ {s : SC} {a c d : Nat},
  KInvCA s →
    d ≠ c →
      Held s a c →
        ∃ y f r, s.stk c = f :: r ∧ s.A[a]? = some y ∧ y.active = true ∧ y.holder = Holder.frame f ∧ ¬f ∈ s.stk d
```

Axiomes : `propext`, `Quot.sound`.

**`SFact.isRef`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 323 à 326. Déclaration entière :

```lean
/-- The facts on the state of the reference: they read no environment. -/
def SFact.isRef : SFact K → Bool
  | .ref _ => true
  | .base _ => false
```

Sortie de `#check @Ern.ControlFlow.SFact.isRef` :

```text
@SFact.isRef : {K : TyContract} → SFact K → Bool
```

**`SState.den_env`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 328 à 335. Texte source, preuve exclue :

```lean
/-- An analysis state made of facts on the state of the reference holds in every environment as
soon as it holds in one. -/
theorem SState.den_env {A : SState K} (h : ∀ f ∈ A, f.isRef = true) {e e' : Env} {s : EState}
    (hA : A.den e s) : A.den e' s :=
```

Sortie de `#check @Ern.ControlFlow.SState.den_env` :

```text
@SState.den_env : ∀ {K : TyContract} {A : SState K},
  (∀ (f : SFact K), f ∈ A → f.isRef = true) → ∀ {e e' : Env} {s : EState}, A.den e s → A.den e' s
```

Axiomes : `propext`, `Quot.sound`.

**`SFact.Supported.mono`** — `formal/Ern/ControlFlow/AcceptFacts.lean`, lignes 337 à 349. Texte source, preuve exclue :

```lean
/-- A fact that bears on what the context holds still does in a larger analysis state. -/
theorem SFact.Supported.mono {c : Nat} {A A' : SState K} (hsub : ∀ f ∈ A, f ∈ A') {f : SFact K}
    (h : f.Supported c A) : f.Supported c A' :=
```

Sortie de `#check @Ern.ControlFlow.SFact.Supported.mono` :

```text
@SFact.Supported.mono : ∀ {K : TyContract} {c : Nat} {A A' : SState K},
  (∀ (f : SFact K), f ∈ A → f ∈ A') → ∀ {f : SFact K}, SFact.Supported c A f → SFact.Supported c A' f
```

Axiomes : `propext`.

### `AcceptGuar.lean`

**`lstep_read`** — `formal/Ern/ControlFlow/AcceptGuar.lean`, lignes 34 à 45. Texte source, preuve exclue :

```lean
/-- A successful ordinary read leaves the state as it is and satisfies its preconditions on the
view of its context (Spec 1 §66; C2). -/
theorem lstep_read {c a : Nat} {ls : List Nat} {st st' : RefState}
    (h : LStep ks L (.kernel c (.read a ls)) st st') :
    st' = st ∧ Read3Pre (st.1.view c) a ls :=
```

Sortie de `#check @Ern.ControlFlow.lstep_read` :

```text
@lstep_read : ∀ {ks : KShared} {L : MutexLayout} {c a : Nat} {ls : List Nat} {st st' : RefState},
  LStep ks L (Label.kernel c (KernelOp.read a ls)) st st' → st' = st ∧ Read3Pre (st.fst.view c) a ls
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_readShared`** — `formal/Ern/ControlFlow/AcceptGuar.lean`, lignes 47 à 52. Texte source, preuve exclue :

```lean
/-- A successful `readShared` leaves the state as it is and satisfies its preconditions (C37). -/
theorem lstep_readShared {c a l v : Nat} {ord : MemOrder} {st st' : RefState}
    (h : LStep ks L (.readShared c a l ord v) st st') :
    st' = st ∧ ReadSharedPre ks st.1 c a l ord :=
```

Sortie de `#check @Ern.ControlFlow.lstep_readShared` :

```text
@lstep_readShared : ∀ {ks : KShared} {L : MutexLayout} {c a l v : Nat} {ord : MemOrder} {st st' : RefState},
  LStep ks L (Label.readShared c a l ord v) st st' → st' = st ∧ ReadSharedPre ks st.fst c a l ord
```

Axiomes : `propext`, `Quot.sound`.

**`lstep_store`** — `formal/Ern/ControlFlow/AcceptGuar.lean`, lignes 54 à 62. Texte source, preuve exclue :

```lean
/-- A successful concurrent `writeShared` has the O11 effect on the view of its context, keeps
the registries and satisfies its preconditions (C39; Spec 1 §68). -/
theorem lstep_store {c a : Nat} {ls : List Nat} {ord : Option MemOrder} {kind : WriteKind}
    {st st' : RefState} (h : LStep ks L (.writeShared c a ls ord kind) st st') :
    st'.1 = writeSharedCEff st.1 c ls ∧ st'.2 = st.2 ∧ WriteSharedCPre ks st.1 c a ls ord kind :=
```

Sortie de `#check @Ern.ControlFlow.lstep_store` :

```text
@lstep_store : ∀ {ks : KShared} {L : MutexLayout} {c a : Nat} {ls : List Nat} {ord : Option MemOrder} {kind : WriteKind}
  {st st' : RefState},
  LStep ks L (Label.writeShared c a ls ord kind) st st' →
    st'.fst = writeSharedCEff st.fst c ls ∧ st'.snd = st.snd ∧ WriteSharedCPre ks st.fst c a ls ord kind
```

Axiomes : `propext`, `Quot.sound`.

### `AcceptReady.lean`

**`Held.exerFree_observe`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 30 à 36. Texte source, preuve exclue :

```lean
/-- What a context holds by its current frame is exercisable in `Observe` from that frame, when
the registry of synchronization entries is empty (Spec 1 §43, base case; C22.6). -/
theorem Held.exerFree_observe {s : SC} {reg : SyncReg} {a c : Nat} (h : Held s a c)
    (hreg : reg = []) : ExerFree s reg c a .observe :=
```

Sortie de `#check @Ern.ControlFlow.Held.exerFree_observe` :

```text
@Held.exerFree_observe : ∀ {s : SC} {reg : SyncReg} {a c : Nat}, Held s a c → reg = [] → ExerFree s reg c a Mode.observe
```

Axiomes : `propext`, `Quot.sound`.

**`Held.exercisable`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 38 à 44. Texte source, preuve exclue :

```lean
/-- What a context holds by its current frame is exercisable in `Observe` on its view (Spec 1
§43, base case; C2). -/
theorem Held.exercisable {s : SC} {a c : Nat} (h : Held s a c) :
    (s.view c).ExercisableAt a .observe :=
```

Sortie de `#check @Ern.ControlFlow.Held.exercisable` :

```text
@Held.exercisable : ∀ {s : SC} {a c : Nat}, Held s a c → (s.view c).ExercisableAt a Mode.observe
```

Axiomes : `propext`, `Quot.sound`.

**`view_usable_deps`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 46 à 55. Texte source, preuve exclue :

```lean
/-- The leaves on which an authority held by the context has a present effective mode are usable
and their anchors are valid, on the view of the context, under the kernel invariant (Spec 1 §52,
§54; C2, C20). -/
theorem view_usable_deps {s : SC} {a c : Nat} (hk : KInvCA s) (h : Held s a c) {l : Nat}
    (he : effective s.flat a l ≠ none) :
    LeafOfUsable (s.view c) l ∧ DepsValid (s.view c) l :=
```

Sortie de `#check @Ern.ControlFlow.view_usable_deps` :

```text
@view_usable_deps : ∀ {s : SC} {a c : Nat},
  KInvCA s → Held s a c → ∀ {l : Nat}, effective s.flat a l ≠ none → LeafOfUsable (s.view c) l ∧ DepsValid (s.view c) l
```

Axiomes : `propext`, `Quot.sound`.

**`read3Pre_of_facts`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 57 à 68. Texte source, preuve exclue :

```lean
/-- **The preconditions of an ordinary read, from the facts** (Spec 1 §66; B1.7, P31): the
kernel invariant, an authority held by the context, a present effective mode on each leaf, and
each leaf `Init`. -/
theorem read3Pre_of_facts {s : SC} {a c : Nat} {ls : List Nat} (hk : KInvCA s) (h : Held s a c)
    (he : ∀ l ∈ ls, Allows (effective s.flat a l) .observe) (hi : ∀ l ∈ ls, s.I l = .init) :
    Read3Pre (s.view c) a ls where
```

Sortie de `#check @Ern.ControlFlow.read3Pre_of_facts` :

```text
@read3Pre_of_facts : ∀ {s : SC} {a c : Nat} {ls : List Nat},
  KInvCA s →
    Held s a c →
      (∀ (l : Nat), l ∈ ls → Allows (effective s.flat a l) Mode.observe) →
        (∀ (l : Nat), l ∈ ls → s.I l = InitSt.init) → Read3Pre (s.view c) a ls
```

Axiomes : `propext`, `Quot.sound`.

**`writeSharedPre_of_facts`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 70 à 79. Texte source, preuve exclue :

```lean
/-- **The O11 preconditions of a shared write, from the facts** (Spec 1 §68; B1.7, P31). -/
theorem writeSharedPre_of_facts {k : K} {s : SC} {a c : Nat} {ls : List Nat} (hk : KInvCA s)
    (h : Held s a c) (he : ∀ l ∈ ls, Allows (effective s.flat a l) .observe)
    (hsh : ∀ l ∈ ls, k.SharedMutable l) : WriteSharedPre k (s.view c) a ls where
```

Sortie de `#check @Ern.ControlFlow.writeSharedPre_of_facts` :

```text
@writeSharedPre_of_facts : ∀ {k : K} {s : SC} {a c : Nat} {ls : List Nat},
  KInvCA s →
    Held s a c →
      (∀ (l : Nat), l ∈ ls → Allows (effective s.flat a l) Mode.observe) →
        (∀ (l : Nat), l ∈ ls → k.SharedMutable l) → WriteSharedPre k (s.view c) a ls
```

Axiomes : `propext`, `Quot.sound`.

**`controllerRestriction_quiet`** — `formal/Ern/ControlFlow/AcceptReady.lean`, lignes 81 à 86. Texte source, preuve exclue :

```lean
/-- With no synchronization entry, no step touches a controller (C22.4). -/
theorem controllerRestriction_quiet {pm : ProviderMeta} {L : MutexLayout} {st st' : RefState}
    {lbl : Label} (hreg : st.2.1 = []) : ControllerRestriction pm L st lbl st' :=
```

Sortie de `#check @Ern.ControlFlow.controllerRestriction_quiet` :

```text
@controllerRestriction_quiet : ∀ {pm : ProviderMeta} {L : MutexLayout} {st st' : RefState} {lbl : Label},
  st.snd.fst = [] → ControllerRestriction pm L st lbl st'
```

Axiomes : `propext`, `Quot.sound`.

### `AcceptInv.lean`

**`OpPrem.under`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 50 à 63. Texte source, preuve exclue :

```lean
/-- The premises of the rule of an operation, read from the states of an invariant that the
steps of the context keep. -/
theorem OpPrem.under
    (hpres : ∀ (r : I.Req) (o : I.Obs r) (s s' : I.State), Inv s → I.step r c o s s' → Inv s')
    {A Post : APred I} {req : Env → ReqOf I .plain} {x : Option Nat} {O : List Ob}
    (h : OpPrem J R c rdy A req x Post O) :
    OpPrem (J.under Inv) R c rdy (fun e s => A e s ∧ Inv s) req x (fun e s => Post e s ∧ Inv s)
      O where
```

Sortie de `#check @Ern.ControlFlow.OpPrem.under` :

```text
@OpPrem.under : ∀ {I : OpInterface} {Ob : Type} {J : Judgment I Ob} {R : ResultFn I} {c : Nat} {rdy : Prop}
  {Inv : I.State → Prop},
  (∀ (r : I.Req) (o : I.Obs r) (s s' : I.State), Inv s → I.step r c o s s' → Inv s') →
    ∀ {A Post : APred I} {req : Env → ReqOf I ReqKind.plain} {x : Option Nat} {O : List Ob},
      OpPrem J R c rdy A req x Post O →
        OpPrem (J.under Inv) R c rdy (fun e s => A e s ∧ Inv s) req x (fun e s => Post e s ∧ Inv s) O
```

Axiomes : aucun.

**`Derives.under`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 65 à 88. Texte source, preuve exclue :

```lean
/-- **A derivation, read from the states of an invariant** (B1.7, P31, P33): a derivation for a
judgment is a derivation for the judgment read from the states of an invariant that the steps of
the context keep; the invariant is added to each analysis state. -/
theorem Derives.under
    (hpres : ∀ (r : I.Req) (o : I.Obs r) (s s' : I.State), Inv s → I.step r c o s s' → Inv s')
    {A Post : APred I} {p : Prog I} {O : List Ob} (h : Derives J R c rdy A p Post O) :
    Derives (J.under Inv) R c rdy (fun e s => A e s ∧ Inv s) p (fun e s => Post e s ∧ Inv s)
      O :=
```

Sortie de `#check @Ern.ControlFlow.Derives.under` :

```text
@Derives.under : ∀ {I : OpInterface} {Ob : Type} {J : Judgment I Ob} {R : ResultFn I} {c : Nat} {rdy : Prop}
  {Inv : I.State → Prop},
  (∀ (r : I.Req) (o : I.Obs r) (s s' : I.State), Inv s → I.step r c o s s' → Inv s') →
    ∀ {A Post : APred I} {p : Prog I} {O : List Ob},
      Derives J R c rdy A p Post O →
        Derives (J.under Inv) R c rdy (fun e s => A e s ∧ Inv s) p (fun e s => Post e s ∧ Inv s) O
```

Axiomes : aucun.

**`domHyp_under`** — `formal/Ern/ControlFlow/AcceptInv.lean`, lignes 90 à 96. Texte source, preuve exclue :

```lean
/-- The hypothesis on the observations of a run reads the domains only: it is the same for the
judgments read from the states of an invariant. -/
theorem domHyp_under {Js : Nat → Judgment I Ob} :
    ∀ (s : I.State) (tr : List (StepLabel I × Config I)), DomHyp Js s tr →
      DomHyp (fun c => (Js c).under Inv) s tr
```

Sortie de `#check @Ern.ControlFlow.domHyp_under` :

```text
@domHyp_under : ∀ {I : OpInterface} {Ob : Type} {Inv : I.State → Prop} {Js : Nat → Judgment I Ob} (s : I.State)
  (tr : List (StepLabel I × Config I)), DomHyp Js s tr → DomHyp (fun c => (Js c).under Inv) s tr
```

Axiomes : aucun.

### `ObsStoreHolderWitnesses.lean` (théorèmes ; source complet en section 9)

**`ochain_take`** — `formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean`, lignes 31 à 41 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ochain_take` :

```text
@ochain_take : ∀ {ks : KShared} {K : TyContract} {L : MutexLayout} {T : TypeContracts} {D : DeferredV} {st : EState}
  {xs : List (ObsRec ks K)}, OChain L T D st xs → ∀ (n : Nat), OChain L T D st (List.take n xs)
```

Axiomes : `propext`, `Quot.sound`.

**`OWS.run_chain`** — `formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean`, lignes 45 à 48 ; source en section 9. Sortie de `#check @Ern.ControlFlow.OWS.run_chain` :

```text
@OWS.run_chain : ∀ {p : Prog (owI ty0 OWS.T OWS.D)} {n : Nat},
  OWS.runs OWS.T p n → OChain mutexLayout OWS.T OWS.D (OWS.ini OWS.T p).st (OWS.steps OWS.T p n)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`OWS.ini_kInvCA`** — `formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean`, lignes 50 à 52 ; source en section 9. Sortie de `#check @Ern.ControlFlow.OWS.ini_kInvCA` :

```text
OWS.ini_kInvCA : ∀ (p : Prog (owI ty0 OWS.T OWS.D)), KInvCA (OWS.ini OWS.T p).st.fst.fst
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`OWS.ini_storedInv`** — `formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean`, lignes 54 à 60 ; source en section 9. Sortie de `#check @Ern.ControlFlow.OWS.ini_storedInv` :

```text
OWS.ini_storedInv : ∀ (p : Prog (owI ty0 OWS.T OWS.D)), StoredInv id kAtomic (OWS.ini OWS.T p).st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `VTransferWitness.lean` (théorèmes ; source complet en section 9)

**`XW.ok`** — `formal/Ern/ControlFlow/VTransferWitness.lean`, lignes 124 à 126 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.ok` :

```text
XW.ok : owOk ty0 XW.T XW.D OW42.V0 XW.prog XW.sched TrapPolicy.localStop = true
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.labels_eq`** — `formal/Ern/ControlFlow/VTransferWitness.lean`, lignes 128 à 130 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.labels_eq` :

```text
XW.labels_eq : olabels XW.steps = XW.lbls
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.chain`** — `formal/Ern/ControlFlow/VTransferWitness.lean`, lignes 132 à 133 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.chain` :

```text
XW.chain : OChain mutexLayout XW.T XW.D XW.st₀ XW.steps
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.encapRun`** — `formal/Ern/ControlFlow/VTransferWitness.lean`, lignes 135 à 160 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.encapRun` :

```text
@XW.encapRun : ∀ {pm : ProviderMeta}, EncapRun pm kAtomic mutexLayout XW.σ XW.lbls
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `VTransferWitnessOrder.lean` (théorèmes ; source complet en section 9)

**`XW.len`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 35 à 36 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.len` :

```text
XW.len : XW.steps.length = 17
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.stepAt_eq`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 42 à 44 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.stepAt_eq` :

```text
XW.stepAt_eq : ∀ (i : Nat) (h : i < 17), XW.steps[i]? = some (XW.stepAt i h)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.cons`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 46 à 49 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.cons` :

```text
XW.cons : ∀ (twin : Bool), (XW.G twin).toGraph.EventConsistent
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.exec`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 51 à 57 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.exec` :

```text
XW.exec : ∀ (twin : Bool),
  OExecution (noRealFail (owI ty0 XW.T XW.D)) (obsResult kAtomic mutexLayout (rawK (gK ty0)) XW.T XW.D)
    TrapPolicy.localStop atomicStatics OW42.V0 XW.prog XW.tr XW.fin (XW.G twin).toGraph XW.K
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.corr`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 59 à 63 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.corr` :

```text
XW.corr : ∀ (twin : Bool), Corresponds (XW.G twin).toGraph XW.σ (olabels XW.steps) XW.K
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.safe`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 65 à 87 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.safe` :

```text
@XW.safe : ∀ {pm : ProviderMeta} (twin : Bool),
  SafeConcurrentTrace pm kAtomic mutexLayout refOrders XW.σ (olabels XW.steps) (XW.G twin).toGraph XW.K (XW.dat twin)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.ctl`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 89 à 92 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.ctl` :

```text
XW.ctl : CtlAtomic kAtomic mutexLayout XW.σ (olabels XW.steps)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.bound`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 94 à 96 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.bound` :

```text
XW.bound : TouchBound kAtomic XW.steps 9
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.effectCorr`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 98 à 101 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.effectCorr` :

```text
XW.effectCorr : VEffectCorr kAtomic mutexLayout refOrders XW.σ XW.steps XW.K
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.validityOnce`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 103 à 106 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.validityOnce` :

```text
XW.validityOnce : ValidityOnce kAtomic XW.steps
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.validityCorr`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 108 à 113 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.validityCorr` :

```text
XW.validityCorr : ∀ (twin : Bool), ValidityCorr kAtomic XW.steps (XW.G twin).toGraph XW.K (XW.dat twin).sid id
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.effectHandoff`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 115 à 119 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.effectHandoff` :

```text
XW.effectHandoff : EffectHandoff kAtomic mutexLayout refOrders XW.σ XW.steps (XW.G false).toGraph XW.K
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.mv_req`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 123 à 125 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.mv_req` :

```text
XW.mv_req : ∃ w, (XW.stepAt 12 ⋯).req = EReq.kernel (KernelOp.transfer 4 5) w
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.mv_facts`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 127 à 133 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.mv_facts` :

```text
XW.mv_facts : (XW.stepAt 12 ⋯).ctx = 2 ∧
  ObsRec.FixesV kAtomic (XW.stepAt 12 ⋯) 5 ∧
    xferSource (XW.stepAt 12 ⋯).req (XW.stepAt 12 ⋯).pre.fst (XW.stepAt 12 ⋯).post.fst 5 = some 4 ∧
      VDomO kAtomic (XW.stepAt 12 ⋯).pre.fst.fst 4 ∧
        (XW.stepAt 12 ⋯).pre.snd 4 = some 9 ∧ (XW.stepAt 12 ⋯).req.Realized = true
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.mv_reads`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 135 à 137 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.mv_reads` :

```text
XW.mv_reads : ObsRec.ReadsVO kAtomic (XW.stepAt 12 ⋯) 4
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.rd_reads`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 139 à 143 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.rd_reads` :

```text
XW.rd_reads : (XW.stepAt 16 ⋯).ctx = 1 ∧ ObsRec.ReadsVO kAtomic (XW.stepAt 16 ⋯) 5
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.wr_fixes`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 145 à 149 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.wr_fixes` :

```text
XW.wr_fixes : (XW.stepAt 0 ⋯).ctx = 0 ∧ ObsRec.FixesV kAtomic (XW.stepAt 0 ⋯) 4 ∧ (XW.stepAt 0 ⋯).req.Realized = false
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.loc_reads`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 151 à 155 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.loc_reads` :

```text
XW.loc_reads : ObsRec.ReadsVO kAtomic (XW.stepAt 4 ⋯) 7 ∧ ObsRec.vClass kAtomic (XW.stepAt 4 ⋯) 7 = VClass.classified
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.exit_ends`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 157 à 160 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.exit_ends` :

```text
XW.exit_ends : ObsRec.EndsValidityV kAtomic (XW.stepAt 5 ⋯) 7 ∧ (XW.stepAt 5 ⋯).ctx = (XW.stepAt 4 ⋯).ctx
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.lastFix`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 162 à 169 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.lastFix` :

```text
XW.lastFix : LastFixV kAtomic XW.steps 5 12 16
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`XW.evs`** — `formal/Ern/ControlFlow/VTransferWitnessOrder.lean`, lignes 171 à 174 ; source en section 9. Sortie de `#check @Ern.ControlFlow.XW.evs` :

```text
XW.evs : XW.K.ev 0 = some 1 ∧ XW.K.ev 4 = some 5 ∧ XW.K.ev 5 = some 6 ∧ XW.K.ev 12 = some 15 ∧ XW.K.ev 16 = some 19
```

Axiomes : `propext`.

### `AcceptCentralSafe.lean` (théorèmes ; source complet en section 9)

**`orun_kInvCA`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 32 à 49 ; source en section 9. Sortie de `#check @Ern.ControlFlow.orun_kInvCA` :

```text
@orun_kInvCA : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  {P : RealParams (obsInterface ks L K T D)} {R : ResultFn (obsInterface ks L K T D)} {pol : TrapPolicy}
  {cfg cfg' : Config (obsInterface ks L K T D)}
  {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))},
  DDSound ks.toK → ERun P R pol cfg tr cfg' → KInvCA cfg.st.fst.fst → KInvCA cfg'.st.fst.fst
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`readOKO_of_observed`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 56 à 61 ; source en section 9. Sortie de `#check @Ern.ControlFlow.readOKO_of_observed` :

```text
@readOKO_of_observed : ∀ {ks : KShared} {K : TyContract} {Φ : Nat → Nat → Prop} {x : ObsRec ks K},
  readObservedB ks x.req = true → ObsRec.ReadOKO ks Φ x
```

Axiomes : `propext`, `Quot.sound`.

**`domHyp_of_recs`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 63 à 83 ; source en section 9. Sortie de `#check @Ern.ControlFlow.domHyp_of_recs` :

```text
@domHyp_of_recs : ∀ {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}
  [inst : DecidablePred ks.SharedMutable] {pm : ProviderMeta} {Φ Ψ : Nat → Nat → Prop}
  {rely guar : Nat → EState → EState → Prop} (st : EState)
  (tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))),
  (∀ (x : ObsRec ks K), x ∈ obsRecs st tr → x.ObsOK Φ ∧ ObsRec.ReadOKO ks Φ x) →
    DomHyp (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) st (safeTrace pm tr)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`IExec.erun_append`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 92 à 119 ; source en section 9. Sortie de `#check @Ern.ControlFlow.IExec.erun_append` :

```text
@IExec.erun_append : ∀ {I : OpInterface} (X : IExec I) (P : RealParams I) [inst : DecidablePred P.fallible]
  [inst_1 : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] (R : ResultFn I) {pol : TrapPolicy}
  (ms₁ ms₂ : List (Move I)) (cfg m : Config I) (tr₁ : List (StepLabel I × Config I)),
  X.erun P R pol cfg ms₁ = some (tr₁, m) →
    X.erun P R pol cfg (ms₁ ++ ms₂) = Option.map (fun x => (tr₁ ++ x.fst, x.snd)) (X.erun P R pol m ms₂)
```

Axiomes : `propext`, `Quot.sound`.

**`IExec.etrace_append`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 121 à 138 ; source en section 9. Sortie de `#check @Ern.ControlFlow.IExec.etrace_append` :

```text
@IExec.etrace_append : ∀ {I : OpInterface} (X : IExec I) (P : RealParams I) [inst : DecidablePred P.fallible]
  [inst_1 : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] (R : ResultFn I) {pol : TrapPolicy}
  {cfg : Config I} {ms₁ ms₂ : List (Move I)},
  X.eok P R pol cfg ms₁ = true →
    X.eok P R pol (X.efinal P R pol cfg ms₁) ms₂ = true →
      X.etrace P R pol cfg (ms₁ ++ ms₂) = X.etrace P R pol cfg ms₁ ++ X.etrace P R pol (X.efinal P R pol cfg ms₁) ms₂
```

Axiomes : `propext`, `Quot.sound`.

**`erun_end_unique`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 142 à 148 ; source en section 9. Sortie de `#check @Ern.ControlFlow.erun_end_unique` :

```text
@erun_end_unique : ∀ {I : OpInterface} {P : RealParams I} {R : ResultFn I} {pol : TrapPolicy} {cfg a b : Config I}
  {tr : List (StepLabel I × Config I)}, ERun P R pol cfg tr a → ERun P R pol cfg tr b → a = b
```

Axiomes : `propext`.

**`ACS.sup_A₁`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 196 à 205 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.sup_A₁` :

```text
ACS.sup_A₁ : ∀ (f : SFact (gK tyB)), f ∈ ACS.A₁ → SFact.Supported 1 ACS.A₁ f
```

Axiomes : `propext`.

**`ACS.sup_B₁`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 207 à 212 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.sup_B₁` :

```text
ACS.sup_B₁ : ∀ (f : SFact (gK tyB)), f ∈ ACS.B₁ → SFact.Supported 1 ACS.B₁ f
```

Axiomes : `propext`.

**`ACS.sup_A₂`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 214 à 223 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.sup_A₂` :

```text
ACS.sup_A₂ : ∀ (f : SFact (gK tyB)), f ∈ ACS.A₂ → SFact.Supported 2 ACS.A₂ f
```

Axiomes : `propext`.

**`ACS.sup_B₂`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 225 à 230 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.sup_B₂` :

```text
ACS.sup_B₂ : ∀ (f : SFact (gK tyB)), f ∈ ACS.B₂ → SFact.Supported 2 ACS.B₂ f
```

Axiomes : `propext`.

**`ACS.ref_A₁`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 232 à 236 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.ref_A₁` :

```text
ACS.ref_A₁ : ∀ (f : SFact (gK tyB)), f ∈ ACS.A₁ → f.isRef = true
```

Axiomes : `propext`.

**`ACS.ref_A₂`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 238 à 242 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.ref_A₂` :

```text
ACS.ref_A₂ : ∀ (f : SFact (gK tyB)), f ∈ ACS.A₂ → f.isRef = true
```

Axiomes : `propext`.

**`ACS.body₁_image`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 244 à 248 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.body₁_image` :

```text
ACS.body₁_image : ∀ (pm : ProviderMeta),
  Prog.image (ACS.sm pm) AWC.body₁ =
    (Prog.op (fun x => ⟨EReq.readShared 1 1 MemOrder.acquire, ⋯⟩) (fun x => 0) (some 0) Handler.trap).seq
      (Prog.op (fun env => ⟨EReq.store 1 [3] none fun x => env 0, ⋯⟩) (fun x => 0) none Handler.trap)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.body₂_image`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 250 à 255 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.body₂_image` :

```text
ACS.body₂_image : ∀ (pm : ProviderMeta),
  Prog.image (ACS.sm pm) AWC.body₂ =
    (Prog.op (fun x => ⟨EReq.kernel (KernelOp.read 2 [3]) (), ⋯⟩) (fun x => 0) (some 0) Handler.trap).seq
      (Prog.op (fun env => ⟨EReq.store 2 [1] (some MemOrder.release) fun x => env 0, ⋯⟩) (fun x => 0) none Handler.trap)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.kinvA`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 355 à 359 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.kinvA` :

```text
ACS.kinvA : KInvCA AWC.cfgA.st.fst.fst
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.facts₁`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 361 à 370 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.facts₁` :

```text
ACS.facts₁ : ∀ (e : Env), ACS.A₁.den e AWC.cfgA.st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.facts₂`** — `formal/Ern/ControlFlow/AcceptCentralSafe.lean`, lignes 372 à 381 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.facts₂` :

```text
ACS.facts₂ : ∀ (e : Env), ACS.A₂.den e AWC.cfgA.st
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `AcceptCentralChecks.lean` (théorèmes ; source complet en section 9)

**`obsStep?_getD`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 34 à 40 ; source en section 9. Sortie de `#check @Ern.ControlFlow.obsStep?_getD` :

```text
@obsStep?_getD : ∀ {ks : KShared} {L : MutexLayout} [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 : (p : Nat) → (ls : LocalShape) → (s : S3) → Decidable (ks.Satisfiable p ls s)] {K : TyContract}
  {T : TypeContracts} {D : DeferredV} {r : EReq} {c : Nat} {o : OObs ks K r} {st : EState},
  (obsStep? ks L K T D r c o st).isSome = true → ObsStep ks L K T D r c o st ((obsStep? ks L K T D r c o st).getD st)
```

Axiomes : `propext`, `Quot.sound`.

**`safe_terminate_quiet`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 44 à 50 ; source en section 9. Sortie de `#check @Ern.ControlFlow.safe_terminate_quiet` :

```text
@safe_terminate_quiet : ∀ {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts}
  {D : DeferredV} {c : Nat} {o : OObs ks K EReq.terminate} {st st' : EState},
  ObsStep ks L K T D EReq.terminate c o st st' →
    st.fst.snd.fst = [] → SafeObsStep pm ks L K T D EReq.terminate c o st st'
```

Axiomes : `propext`, `Quot.sound`.

**`acceptedInv_mid_recs`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 61 à 75 ; source en section 9. Sortie de `#check @Ern.ControlFlow.acceptedInv_mid_recs` :

```text
@acceptedInv_mid_recs : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable] {L : MutexLayout}
  {K : TyContract} {T : TypeContracts} {D : DeferredV} {Φ Ψ : Nat → Nat → Prop}
  {rely guar : Nat → EState → EState → Prop} {rdy : Prop} {S : Nat → Prop} {PC : Nat → Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {Inv : EState → Prop} {cfg : Config (obsInterface ks L K T D)}
  {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))},
  AcceptedInv (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) (safeResult pm ks L K T D) rdy S PC k₀
      Posts Inv (Config.image (safeMap pm ks L K T D) cfg) →
    (∀ (x : ObsRec ks K), x ∈ obsRecs cfg.st tr → x.ObsOK Φ ∧ ObsRec.ReadOKO ks Φ x) →
      EndsSafe pm ks L (obsRecs cfg.st tr) →
        AcceptedInv (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) (safeResult pm ks L K T D) rdy S
            PC k₀ Posts Inv (Config.image (safeMap pm ks L K T D) cfg) ∧
          DomHyp (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) cfg.st (safeTrace pm tr) ∧
            EndsSafe pm ks L (obsRecs cfg.st tr)
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`acceptedInv_transport_recs`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 77 à 96 ; source en section 9. Sortie de `#check @Ern.ControlFlow.acceptedInv_transport_recs` :

```text
@acceptedInv_transport_recs : ∀ {pm : ProviderMeta} {ks : KShared} [inst : DecidablePred ks.SharedMutable]
  {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} {Φ Ψ : Nat → Nat → Prop}
  {rely guar : Nat → EState → EState → Prop} {rdy : Prop} {S : Nat → Prop} {PC : Nat → Nat → Prop}
  {k₀ : Nat → List (Kont (safeInterface pm ks L K T D))} {Posts : Nat → APred (safeInterface pm ks L K T D)}
  {Inv : EState → Prop},
  rdy →
    ∀ {P : RealParams (obsInterface ks L K T D)} {pol : TrapPolicy} {cfg cfg' : Config (obsInterface ks L K T D)}
      {tr : List (StepLabel (obsInterface ks L K T D) × Config (obsInterface ks L K T D))},
      AcceptedInv (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) (safeResult pm ks L K T D) rdy S
          PC k₀ Posts Inv (Config.image (safeMap pm ks L K T D) cfg) →
        ERun P (obsResult ks L K T D) pol cfg tr cfg' →
          (∀ (x : ObsRec ks K), x ∈ obsRecs cfg.st tr → x.ObsOK Φ ∧ ObsRec.ReadOKO ks Φ x) →
            EndsSafe pm ks L (obsRecs cfg.st tr) →
              DomHyp (fun c => safeJudg pm ks L K T D Ψ (rely c) (guar c) (resDom ks Φ)) cfg.st (safeTrace pm tr) ∧
                ERun (RealParams.safe pm P) (safeResult pm ks L K T D) pol (Config.image (safeMap pm ks L K T D) cfg)
                    (safeTrace pm tr) (Config.image (safeMap pm ks L K T D) cfg') ∧
                  SafeSteps pm ks L (obsRecs cfg.st tr) ∧
                    ∀ (c : Nat),
                      (Config.image (safeMap pm ks L K T D) cfg').PendingReject c →
                        ∃ th, (Config.image (safeMap pm ks L K T D) cfg').thr c = some th ∧ Ended th
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.rest_ok`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 104 à 106 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.rest_ok` :

```text
@ACS.rest_ok : ∀ {v : Nat}, v = 0 ∨ v = 1 → AWC.restOk v = true
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.rest_recs`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 112 à 122 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.rest_recs` :

```text
@ACS.rest_recs : ∀ {v : Nat},
  v = 0 ∨ v = 1 →
    ∀ (x : ObsRec kAtomic (rawK (gK tyB))),
      x ∈ obsRecs AWC.cfgA.st (AWC.restTr v) → x.ObsOK AWC.Φ ∧ ObsRec.ReadOKO kAtomic AWC.Φ x
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.rest_endsSafe`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 124 à 127 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.rest_endsSafe` :

```text
ACS.rest_endsSafe : ∀ (pm : ProviderMeta) {v : Nat},
  v = 0 ∨ v = 1 → EndsSafe pm kAtomic mutexLayout (obsRecs AWC.cfgA.st (AWC.restTr v))
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.sD_no_guar`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 201 à 210 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.sD_no_guar` :

```text
ACS.sD_no_guar : ∀ (d : Nat), ¬GuarOf d ACS.sD ACS.sD'
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.facts_sS`** — `formal/Ern/ControlFlow/AcceptCentralChecks.lean`, lignes 244 à 253 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.facts_sS` :

```text
ACS.facts_sS : ∀ (e : Env), ACS.A₁.den e ACS.sS
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `AcceptNoUncovered.lean` (théorèmes ; source complet en section 9)

**`ACS.cfgA_no_stored`** — `formal/Ern/ControlFlow/AcceptNoUncovered.lean`, lignes 144 à 152 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.cfgA_no_stored` :

```text
ACS.cfgA_no_stored : ∀ (l : Nat), ¬StoredAccess AWC.cfgA.st.fst.fst l
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### `AcceptCentralCompose.lean` (théorèmes ; source complet en section 9)

**`ACS.labelsP_eq`** — `formal/Ern/ControlFlow/AcceptCentralCompose.lean`, lignes 113 à 117 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.labelsP_eq` :

```text
ACS.labelsP_eq : oprojLabels (owTrace tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations TrapPolicy.localStop) =
  ACS.lblsP
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.sched_split`** — `formal/Ern/ControlFlow/AcceptCentralCompose.lean`, lignes 147 à 148 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.sched_split` :

```text
ACS.sched_split : OW42.sched 0 = AWC.creations ++ AWC.rest 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

**`ACS.tr_split`** — `formal/Ern/ControlFlow/AcceptCentralCompose.lean`, lignes 150 à 158 ; source en section 9. Sortie de `#check @Ern.ControlFlow.ACS.tr_split` :

```text
ACS.tr_split : OW42.tr 0 =
  owTrace tyB OW42.T OW42.D OW42.V0 OW42.prog AWC.creations TrapPolicy.localStop ++ AWC.restTr 0
```

Axiomes : `propext`, `Classical.choice`, `Quot.sound`.

### Clauses citées par module

| Module | Spec 1 | Spec 2 | Documents de conception |
|---|---|---|---|
| `ObsStoreHolder.lean` | §47 §60 §62 §63 §63.1 §63.2 §63.3 §64 §65 §65.2 §69 §70 §71 §72 §73 §77 §77.2 §78 §82.3 | C3 C4 C7 C13 C18 C20 | B1.4.1.4 B1.4.3 P09 |
| `VEffects.lean` | §47 §63 §63.14 §63.4 §65 §65.3 §68 §69 §77 | C20 C22.6 C27 C36 C38 C39 C43 C44 C45 C46 C48 C51 | B1.4.1.4 B1.4.5 |
| `VCoherenceExt.lean` | §40 §47 §63 | C20 C27 C29 C33 C34.5 C36 C43 C44 C47 C50 C51 | B1.4.1.4 B1.4.5 B1.8 P36 P37 |
| `VValidity.lean` | — | C20 C26 C27 C29 C47 C51 | B1.4.1.4 |
| `VEffectsCheck.lean` | §63 §65 §66 §67 §68 §77 | C5 C39 | B1.4.1.4 |
| `AcceptFacts.lean` | §42 §43 §44 §49 §49.4 §52 §54 §66.1 §66.3 | C2 C3 C12 C20 C22.4 C22.6 C43 C45 | B1.7 P31 P33 P34 |
| `AcceptGuar.lean` | §49.8 §66 §67 §68 §73 §80 | C2 C7 C20 C37 C39 | B1.7 P33 |
| `AcceptReady.lean` | §43 §52 §54 §66 §66.3 §68 | C2 C20 C22 C22.4 C22.6 C35 C37 C37.3 C37.4 C39 C40 C42 | B1.4.1.2 B1.7 P31 P33 P34 |
| `AcceptInv.lean` | §80 | C7 C20 C51 | B1.7 B1.8 P31 P33 P34 P36 P37 |
| `AcceptStoreLimit.lean` | §66.3 | — | B1.4.1.4 B1.7 P31 P33 |
| `ObsStoreHolderWitnesses.lean` | §47 §63 §65 | C4 C20 | B1.4.3 B1.4.5 P09 |
| `VTransferWitness.lean` | §43 §60 §62 §63 §66 §67 §72 §73 | C4 C27 C29 C31 C37 C39 C44 C46 C50 C51 | B1.4.1.4 |
| `VTransferWitnessOrder.lean` | §63 | C22 C33 C43 C44 C46 C47 C51 | B1.1.8 B1.4.1.4 B1.8 P35 |
| `AcceptCentralSafe.lean` | §47 §80 | C20 | B1.4.7 B1.7 B1.8 P31 P33 P34 P36 |
| `AcceptCentralChecks.lean` | §43 §49.8 §66 §66.2 §73 | C2 C3 C7 C22 | B1.7 B1.8 P31 P33 P34 P36 |
| `AcceptNoUncovered.lean` | §65 §77 | C36 | B1.4.1.4 B1.7 P34 |
| `AcceptCentralCompose.lean` | §60 | C4 C22 C26 C35 C51 C52 | B1.8 P36 P37 |
| `AcceptTransferWitness.lean` | §66.1 §66.2 §66.3 | C51 | B1.4.1.4 B1.7 B1.8 P31 P33 P36 P37 |
