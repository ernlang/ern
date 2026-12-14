# Spec 3, bloc B2 — portées, stockage automatique et contrôle structuré

Formalisation exploratoire, en une seule livraison. Rien ici n'est normatif : les specs gelées de `specs/` prévalent, et les documents de conception sont des hypothèses mises à l'épreuve. Ce travail ne prouve pas la soundness d'ERN. Il dit, énoncé par énoncé, ce qui est prouvé et sous quelles prémisses, ce qui est réfuté, et ce qui reste ouvert.

| Élément | Valeur |
|---|---|
| Branche | `formal/spec3-b2`, locale, créée depuis `T2`, jamais mergée ; aucun push, aucune PR, aucune étiquette |
| Base de confiance `S` | `436141f84bf418cf7c130e614abd7ac333d8e680`, épinglée par son SHA (section 1, écart 1) |
| `T2` (pointe contrôlée par la tâche 0) | `abd0de0c9f0c266d04663b1e7bf3061b0fd1be80` |
| Tête de code | `230ecaffed14f35fb28bd96c8b5c5d5c84751a24` |
| Arbre de la tête de code | `4d466d1875b8be7ac4f03ea5ec703b11279ea4c3` |
| Décision | D22 : la convention de formalisation de B1 (D19, reprise sous D20) est reconduite pour B2 |
| Demande | `brief-spec3-b2.md`, SHA-256 `a6f1c3cff16987d4fb5be11ea564cb863590e51094b48dcbbe40552a1bbf74c7` |
| Documents joints, non commités | `ERN_Spec_3_Control_Flow_B2_Consolidated_v0.1.md` (SHA-256 `e6667724ff8ab2e0f69b4723c8ccfaeca137a678d78403281251389556d9dd96`) ; `ERN_Spec_3_Control_Flow_B1_Consolidated_v1.1.md` (SHA-256 `90cfb64f19f4bc1429d6009ba1b54b0bfa7cfbdf6923abc1f697dbfc101c4657`) |
| Correctif | `spec3-b2.patch`, hors dépôt, `git diff --binary 436141f… 230ecaf…`, SHA-256 `464813bd420e2e64c7ce0d0d45795dcf84e91c4858928e8b9b406f2ccfb35292` |
| Sortie de la comparaison exacte | `spec3-b2.exactdiff.tsv`, hors dépôt, SHA-256 `e94c12f17c8988d9be128133bcf1a7822ed88b4235e72942300378edcd6d59fd` |
| Rapport | ce fichier, commité après la tête de code ; il n'entre pas dans le correctif. Le SHA du commit qui le porte ne peut pas figurer dans le fichier : il est donné à la remise. Il n'y a pas d'autre commit de rapport |

Les numéros E38 à E47 et A148 à A193 sont ceux de la demande. Les identifiants `B2.x`, `B2-Txx`, `B2-Hxx` et `CF-Txx` sont ceux du document joint B2. Les noms Lean sont donnés sans le préfixe `Ern.ControlFlow`. « La référence » désigne la formalisation des Spec 1 et Spec 2 v0.1 à `S`.

Précision de lecture donnée par le propriétaire avec l'autorisation, portée « précisé » à A172 : A172 se lit comme A173. Sur toute exécution, achevée ou non, la suite des items de `exitItems t K` déjà retirés est un préfixe de cette liste, du haut vers le bas, et chaque item est retiré au plus une fois. (i) et (iii) tiennent à chaque état intermédiaire. La suite est complète quand `c` atteint `landing t K`. Une exécution qui attend ou trappe en cours de sortie n'établit que le préfixe.

## Résumé

Trente-six modules sont ajoutés sous `formal/Ern/ControlFlow/` (11 846 lignes, 1 561 déclarations nommées, 635 théorèmes nommés). Aucun fichier présent à `T2` n'est modifié, hors trente-six lignes `import` ajoutées à `formal/Ern.lean`. La comparaison exacte contre `S` rend le code 0 : toute déclaration de la base est U, aucune constante externe ne diffère, et aucun axiome ne sort de l'ensemble admis. `Classical.choice` entre par quinze origines : les quatorze de `T2` et une nouvelle, `Ern.ConcurrencyModel.witness_s8_twin`, théorème de la base employé par le témoin de A192 (section 3).

Aucun cas d'arrêt n'a joué après la tâche 0. Deux écarts de la tâche 0 ont été soumis au propriétaire et acceptés (section 1). Trois conjectures de la demande sont réfutées (A162, A163, A165 (b) au sens littéral), et une réfutation attendue est obtenue (A160 (c)). Trois énoncés restent non prouvés, en tout ou partie (A150, A179 (e), A189).

| Verdict obtenu | Énoncés |
|---|---|
| Prouvé tel qu'écrit | A148, A151 (a), A152 (lemme), A158 (a) (b), A164, A168, A169, A170 (a) à (c), A171, A173, A175, A176 (a) (b), A179 (a) à (c), A182, A183 (par construction), A187, A191 |
| Prouvé sous une prémisse nommée en plus | A149 (`WF3`) ; A151 (b) (`I1`, ou `DDSound` et `StaticsOK` sur un état `Reachable`) ; A160 (a) (`WF3`, `I3`, `PinsExisting`, aucun épinglage statique des feuilles nouvelles) ; A160 (b) (`WF3`, `I1`) ; A165 (a) et (c) (`WF3`) ; A177, A178, A180 et A193 (`DDSound`, `KInvCA`) |
| Précisé | A165 (b) (logements sans parent ni propriétaire place, ce que `ProviderOK` donne) ; A170 (d) (sans `ScopeOps.Regular`) ; A172 (lecture en préfixe) ; A174 (sans `wf`) ; A176 (c) (sans forme racine en tête) ; A177, A178 et A180 (sans `wf`) ; A179 (d) (`KInv` et `KInvCA`) ; A184 à A186 (`exit` : les places qui meurent par S1 §73) ; A193 (c) (pas de `c`, sous `H-solo`) |
| Réfuté, contre-exemple | A162 ; A163 (deux contre-exemples, dont un sous toute lecture de (H3)) ; A165 (b) au sens littéral (deux contre-exemples) |
| Réfuté comme attendu | A160 (c) |
| Non prouvé, obstacle donné | A150 (réduit au droit) ; A179 (e) (`read`, `write`, `free` dans `st'`, et les six requêtes dans les états ultérieurs) ; A189 (prouvé pour onze requêtes, non prouvé pour les autres) |
| Témoins conformes à l'attendu | A151 (c), A152, A153 à A157, A158 (c), A159, A161, A166, A167, A170, A172, A174, A180, A181, A184 à A186, A188, A190, A192, A193 |

Un seul constat bloque une hypothèse : A163. Il touche E40 et B2.8.1, étape 3 : un plan de clôture peut exiger la fin d'usage de la racine même de l'unité. Les autres constats ne bloquent pas (section 14).

## 1. Tâche 0

Contrôles exécutés avant tout fichier nouveau, sans rebasage.

| Contrôle | Attendu | Obtenu | Verdict |
|---|---|---|---|
| SHA-256 de la demande | `a6f1c3cf…74c7` | `a6f1c3cff16987d4fb5be11ea564cb863590e51094b48dcbbe40552a1bbf74c7` | conforme |
| SHA-256 des documents joints | `e6667724…dd96`, `90cfb64f…4c657` | `e6667724ff8ab2e0f69b4723c8ccfaeca137a678d78403281251389556d9dd96`, `90cfb64f19f4bc1429d6009ba1b54b0bfa7cfbdf6923abc1f697dbfc101c4657` | conforme |
| `git ls-remote origin main` | `436141f84bf418cf7c130e614abd7ac333d8e680` | `4a820ca9a164e69fc21ccc79e277181558f0543b` | **écart 1** |
| `git rev-parse formal/spec3-b1` | `abd0de0c…` | `abd0de0c9f0c266d04663b1e7bf3061b0fd1be80` | conforme |
| `git rev-parse 41efbf8…^{tree}` | `7f84126c…` | `7f84126cf2146e9a5e26e158c3290ff5d68b9dee` | conforme |
| `git merge-base --is-ancestor 41efbf8… formal/spec3-b1` | code 0 | code 0 | conforme |
| `git diff --name-status 41efbf8… formal/spec3-b1` | sous `formal/reports/` seulement | `A	formal/reports/spec3-b1c.md` | conforme |
| SHA-256 de `formal/reports/spec3-b1c.md` à la pointe | `02cc94bf…60c9` | `02cc94bf73a86f35c2e1f2b600ee2912c0ac200b347986b5ecfcd5decb8060c9` | conforme |
| `git status --porcelain` | vide | quatre fichiers non suivis : `formal/reports/spec1-archivage.md`, `spec1-dn001.md`, `spec1-gai.md`, `spec1-stability.md` | **écart 2** |
| `git switch -c formal/spec3-b2 formal/spec3-b1` | branche créée, même pointe | créée à `abd0de0…` | conforme |
| `lake build` | succès, 233 jobs, aucun avertissement | `Build completed successfully (233 jobs).`, aucun avertissement | conforme |
| SHA-256 du script de comparaison | `428bff4b…4490` | `428bff4b952d53f2ef990d7d1eb506afa1ad10ae238ec7e5d9168fd99fdb4490` | conforme |
| Comparaison exacte, `S` contre `T2` | code 0 ; N 7 661 ; M, Mt, A, R vides ; U 15 017 ; externes 0 ; 2 539 avec `Classical.choice` ; quatorze origines | code 0 ; N 7 661 (3 986 non auxiliaires) ; M, Mt, A, R 0 ; U 15 017 (9 701) ; U strict 0 ; modules déplacés 0 ; externes 0, 0, 0 ; 2 539 ; quatorze origines, les treize de la phase B et `loss_marker_modify` | conforme |
| SHA-256 de cette sortie | `9bad7308…3b083`, celui de la livraison précédente | `9bad7308148ac0c0390a6339b6b97a6e1d23ab670f838ba3732dc17cd56b5083`, identique | conforme |

**Écart 1.** `origin/main` est à `4a820ca`, et non à `436141f`. `436141f` en est l'ancêtre direct : `4a820ca` est la fusion de la PR #7 (stabilité sous observation, Spec 1 §21), qui ajoute deux modules et modifie `formal/Ern.lean` et `formal/Ern/MemoryModel/Access/Ops.lean`. Le propriétaire a accepté l'écart et fixé `S` par son SHA, `436141f`. Toute comparaison de ce rapport est faite contre `436141f`, jamais contre `origin/main`.

**Écart 2.** Les quatre rapports Spec 1 non suivis sont, à ma connaissance, leurs seules copies. Le propriétaire a demandé de les laisser en place. Ils n'ont été ni déplacés, ni remisés, ni commités : chaque `git add` de ce travail nomme ses chemins un à un. Ils figurent encore dans `git status --porcelain` à la livraison.

Ces deux écarts ne sont pas parmi les deux exceptions que la demande admet. Ils ont donc été soumis au propriétaire avant tout fichier nouveau. La suite n'a commencé qu'après son accord.

## 2. État Git et build

Tête de code `230ecaffed14f35fb28bd96c8b5c5d5c84751a24`, arbre `4d466d1875b8be7ac4f03ea5ec703b11279ea4c3`.

Correctif : `git diff --binary 436141f84bf418cf7c130e614abd7ac333d8e680 230ecaffed14f35fb28bd96c8b5c5d5c84751a24 > spec3-b2.patch`, 5 659 392 octets, SHA-256 `464813bd420e2e64c7ce0d0d45795dcf84e91c4858928e8b9b406f2ccfb35292`. Il contient le jalon 1 rebasé, le jalon 2, la formalisation de B1, son complément et ce travail. Il ne contient pas ce rapport. Vérification sur une copie propre de `S`, sans toucher l'arbre de travail : un index temporaire est lu à `436141f` (`git read-tree`), le correctif y est appliqué (`git apply --cached`), puis `git write-tree` rend `4d466d1875b8be7ac4f03ea5ec703b11279ea4c3`, égal à `git rev-parse 230ecaf…^{tree}`. `git apply --check` passe aussi sur l'arbre de travail détaché de la base.

Sortie de la comparaison exacte : `spec3-b2.exactdiff.tsv`, SHA-256 `e94c12f17c8988d9be128133bcf1a7822ed88b4235e72942300378edcd6d59fd`, produite sur la tête de code, arbre propre et build relancé au moment du script.

### Commits de `T2` à la tête de code

| Commit | Message |
|---|---|
| `b7ea75b25625908499a6ab9e7ab28af579c25fc2` | feat(control-flow): add the units of scopes with automatic storage and the kernel facts of their storage operations |
| `7e0d141b4f7c44557dd76373d357cf3c8fad8c1f` | feat(control-flow): add the right of free over the authorities of a unit and the quiescence of fresh and ended storage |
| `b6e1566deced80d8d36f3d51b8e831ca0021bcc8` | feat(control-flow): add the idempotence of the effect of an end of use and the witnesses of the kernel facts of units |
| `0ee0f6f7e20983169a38719806f4675dd83d2a20` | feat(control-flow): add the obstacles to the free of a unit, the hypotheses of a closing order and their counterexamples |
| `cbc40f50cb117387e39966977506066990a66f2e` | feat(control-flow): reduce the repetition of an end of use to its right, refute the absence of holding cycles and add the necessity witnesses of quiescence |
| `9fcadf3286cc15db6c5e83f8cfa4768953cc510b` | feat(control-flow): add the capacity contract outcomes, the load accounting of alloc and free and the preservation of units and provider by hygienic requests |
| `117a7938bec45a227bdfce8c403e919b9de98b35` | feat(control-flow): add the witnesses of the capacity contract, of the load accounting and of the deallocation contracts |
| `3bce7e72f3f53f5499b1b566ee53d38d9160a145` | feat(control-flow): add the structured syntax with scopes and deferred actions and the structured control machine |
| `11d3a6c0fe15bf892bfb7b018232304b5bb1d58e` | fix(control-flow): cite sections in docstrings, separate the death of a freed unit and add the witness of a slot owned by a place |
| `e54586f30f2ff1fb4b3f5bc92d257809bca4de7d` | feat(control-flow): add the step shapes of the structured machine, its preserved forms, the steps of one context and the toy executor |
| `8d0f15e23e300c398001ee53f64cbc45e8f9aa45` | feat(control-flow): add the frame of an activation item, the exit path of a transfer, the order of the deferred actions, the iterations and the normal completion |
| `69f09c9aac9ec0224dc8399c459fcad30912297c` | feat(control-flow): add the registration invariant of the deferred actions and the shape of a registration |
| `7aaea821f7e7723f3e4cbce3fb324ed947ba7fb0` | feat(control-flow): state the exit path on the sequence of removals along the run |
| `760054bf432d81a3ea57adc5115b50bff5f0a872` | test(control-flow): add the execution witnesses of the structured machine on the toy interface |
| `b7c7c70db685dab29bc06a569d6b888a2fc8a48b` | feat(control-flow): carry the exit path, the completion, the order of the actions and the iterations to runs of configurations |
| `1f3f64a287989402117ef577a4b1e63c58d12b74` | feat(control-flow): add the reference instance of the structured machine, its hygiene and the coherence of control and storage |
| `c25906532c544ce4ff1916427ecfe58ab6f871e6` | feat(control-flow): state the postcondition of the closing of a unit on the reference instance |
| `5a3b88704dd586bf41991395076f6b142776f6b6` | feat(control-flow): prove that the allocation of a scope is never of class fail under the capacity contract |
| `42cf80e7e9f5d401f54d7ea89ea5c348b5081377` | test(control-flow): add the executor of the structured machine and its execution witnesses on the reference instance |
| `02bb081b3118fd357af5f748d6c5bac28bd66b10` | test(control-flow): apply the coherence, end of storage and closing theorems to reached configurations |
| `d3177dfffc860631cc706002292a4d46a0918ce5` | feat(control-flow): assemble coherence, capacity, end of storage and closing on the reference instance |
| `a17283819def541446c9c1c85a12d6cb5c60f2ad` | feat(control-flow): add the mandatory termination contract and its interface |
| `857a48822d9d80959c4483fb6fe015315c3f6a03` | test(control-flow): add the witnesses of the termination contract on the reference instance |
| `1b5882b14e52657f9c032ca4056d5ac8d3184802` | feat(control-flow): add the scope of depend across contexts, availability and non-superposition |
| `64e102a340130ba57ad72533c00bbc0729cb5916` | test(control-flow): add the concurrency witnesses of dependencies, closing and non-superposition |
| `02cd1cff7e853acff483afd36a8716bbdb3c1a4a` | test(control-flow): drop the file-level elaboration options of the witnesses |
| `86c832d0ea37696b456085c5169777bf29d38952` | feat(control-flow): prove the stability of the closing of a unit under write, writeShared and unpin |
| `8f4b98833fc708303df516a39df52ab894e2885b` | feat(control-flow): prove the stability of the closing of a unit under the library steps that keep the kernel state |
| `0ee426719da67487eb0482cc8a65d888f398465a` | test(control-flow): inhabit the guarantee on depend and expose the accesses of the reuse twin |
| `e3f4b10e4bf8b227bff01a55ac17ccb01208e9ea` | test(control-flow): apply the assembly statement to a finished run on the reference instance |
| `230ecaffed14f35fb28bd96c8b5c5d5c84751a24` | test(control-flow): take the irreflexivity of hb of the reuse twin from its consistency |


Le commit `1b5882b…` (lot 20) ajoute à `formal/Ern.lean` l'import de `ScopeConcWitnesses`, dont le fichier n'arrive qu'au commit suivant `64e102a…` : `1b5882b` ne se construit pas seul. L'historique n'a pas été réécrit. Tous les autres commits construisent. La tête de code construit.

### Les trois `git diff` de l'audit

`git diff --name-status 436141f84bf418cf7c130e614abd7ac333d8e680 230ecaffed14f35fb28bd96c8b5c5d5c84751a24` :

```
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
A	formal/Ern/ControlFlow/ScopeActions.lean
A	formal/Ern/ControlFlow/ScopeAssembly.lean
A	formal/Ern/ControlFlow/ScopeAssemblyWitnesses.lean
A	formal/Ern/ControlFlow/ScopeCap.lean
A	formal/Ern/ControlFlow/ScopeConc.lean
A	formal/Ern/ControlFlow/ScopeConcWitnesses.lean
A	formal/Ern/ControlFlow/ScopeExec.lean
A	formal/Ern/ControlFlow/ScopeExit.lean
A	formal/Ern/ControlFlow/ScopeExitFacts.lean
A	formal/Ern/ControlFlow/ScopeForms.lean
A	formal/Ern/ControlFlow/ScopeFrame.lean
A	formal/Ern/ControlFlow/ScopeMachine.lean
A	formal/Ern/ControlFlow/ScopeRef.lean
A	formal/Ern/ControlFlow/ScopeRefCap.lean
A	formal/Ern/ControlFlow/ScopeRefClose.lean
A	formal/Ern/ControlFlow/ScopeRefInv.lean
A	formal/Ern/ControlFlow/ScopeRefKernel.lean
A	formal/Ern/ControlFlow/ScopeRefWitnesses.lean
A	formal/Ern/ControlFlow/ScopeRegister.lean
A	formal/Ern/ControlFlow/ScopeRuns.lean
A	formal/Ern/ControlFlow/ScopeStability.lean
A	formal/Ern/ControlFlow/ScopeStep.lean
A	formal/Ern/ControlFlow/ScopeSyntax.lean
A	formal/Ern/ControlFlow/ScopeTerm.lean
A	formal/Ern/ControlFlow/ScopeTermWitnesses.lean
A	formal/Ern/ControlFlow/ScopeToy.lean
A	formal/Ern/ControlFlow/ScopeWitnesses.lean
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
A	formal/Ern/ControlFlow/UnitCapacity.lean
A	formal/Ern/ControlFlow/UnitCapacityWitnesses.lean
A	formal/Ern/ControlFlow/UnitClose.lean
A	formal/Ern/ControlFlow/UnitCloseWitnesses.lean
A	formal/Ern/ControlFlow/UnitDefs.lean
A	formal/Ern/ControlFlow/UnitHygiene.lean
A	formal/Ern/ControlFlow/UnitKernel.lean
A	formal/Ern/ControlFlow/UnitKernelWitnesses.lean
A	formal/Ern/ControlFlow/UnitQuiescent.lean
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
A	formal/reports/spec3-b1c.md
A	formal/reports/spec3-m1.md
A	formal/reports/spec3-m2a.md
A	formal/reports/spec3-m2b.md
```

`git diff --name-status abd0de0c9f0c266d04663b1e7bf3061b0fd1be80 230ecaffed14f35fb28bd96c8b5c5d5c84751a24` :

```
M	formal/Ern.lean
A	formal/Ern/ControlFlow/ScopeActions.lean
A	formal/Ern/ControlFlow/ScopeAssembly.lean
A	formal/Ern/ControlFlow/ScopeAssemblyWitnesses.lean
A	formal/Ern/ControlFlow/ScopeCap.lean
A	formal/Ern/ControlFlow/ScopeConc.lean
A	formal/Ern/ControlFlow/ScopeConcWitnesses.lean
A	formal/Ern/ControlFlow/ScopeExec.lean
A	formal/Ern/ControlFlow/ScopeExit.lean
A	formal/Ern/ControlFlow/ScopeExitFacts.lean
A	formal/Ern/ControlFlow/ScopeForms.lean
A	formal/Ern/ControlFlow/ScopeFrame.lean
A	formal/Ern/ControlFlow/ScopeMachine.lean
A	formal/Ern/ControlFlow/ScopeRef.lean
A	formal/Ern/ControlFlow/ScopeRefCap.lean
A	formal/Ern/ControlFlow/ScopeRefClose.lean
A	formal/Ern/ControlFlow/ScopeRefInv.lean
A	formal/Ern/ControlFlow/ScopeRefKernel.lean
A	formal/Ern/ControlFlow/ScopeRefWitnesses.lean
A	formal/Ern/ControlFlow/ScopeRegister.lean
A	formal/Ern/ControlFlow/ScopeRuns.lean
A	formal/Ern/ControlFlow/ScopeStability.lean
A	formal/Ern/ControlFlow/ScopeStep.lean
A	formal/Ern/ControlFlow/ScopeSyntax.lean
A	formal/Ern/ControlFlow/ScopeTerm.lean
A	formal/Ern/ControlFlow/ScopeTermWitnesses.lean
A	formal/Ern/ControlFlow/ScopeToy.lean
A	formal/Ern/ControlFlow/ScopeWitnesses.lean
A	formal/Ern/ControlFlow/UnitCapacity.lean
A	formal/Ern/ControlFlow/UnitCapacityWitnesses.lean
A	formal/Ern/ControlFlow/UnitClose.lean
A	formal/Ern/ControlFlow/UnitCloseWitnesses.lean
A	formal/Ern/ControlFlow/UnitDefs.lean
A	formal/Ern/ControlFlow/UnitHygiene.lean
A	formal/Ern/ControlFlow/UnitKernel.lean
A	formal/Ern/ControlFlow/UnitKernelWitnesses.lean
A	formal/Ern/ControlFlow/UnitQuiescent.lean
```

`git diff abd0de0c9f0c266d04663b1e7bf3061b0fd1be80 230ecaffed14f35fb28bd96c8b5c5d5c84751a24 -- formal/Ern.lean` :

```diff
diff --git a/formal/Ern.lean b/formal/Ern.lean
index 17c934c..58c7c4b 100644
--- a/formal/Ern.lean
+++ b/formal/Ern.lean
@@ -94,6 +94,33 @@ import Ern.ControlFlow.RefExecutor
 import Ern.ControlFlow.Reference
 import Ern.ControlFlow.ReferenceFrames
 import Ern.ControlFlow.Scope
+import Ern.ControlFlow.ScopeActions
+import Ern.ControlFlow.ScopeAssembly
+import Ern.ControlFlow.ScopeAssemblyWitnesses
+import Ern.ControlFlow.ScopeCap
+import Ern.ControlFlow.ScopeConc
+import Ern.ControlFlow.ScopeConcWitnesses
+import Ern.ControlFlow.ScopeExec
+import Ern.ControlFlow.ScopeExit
+import Ern.ControlFlow.ScopeExitFacts
+import Ern.ControlFlow.ScopeForms
+import Ern.ControlFlow.ScopeFrame
+import Ern.ControlFlow.ScopeMachine
+import Ern.ControlFlow.ScopeRef
+import Ern.ControlFlow.ScopeRefCap
+import Ern.ControlFlow.ScopeRefClose
+import Ern.ControlFlow.ScopeRefInv
+import Ern.ControlFlow.ScopeRefKernel
+import Ern.ControlFlow.ScopeRefWitnesses
+import Ern.ControlFlow.ScopeRegister
+import Ern.ControlFlow.ScopeRuns
+import Ern.ControlFlow.ScopeStability
+import Ern.ControlFlow.ScopeStep
+import Ern.ControlFlow.ScopeSyntax
+import Ern.ControlFlow.ScopeTerm
+import Ern.ControlFlow.ScopeTermWitnesses
+import Ern.ControlFlow.ScopeToy
+import Ern.ControlFlow.ScopeWitnesses
 import Ern.ControlFlow.Status
 import Ern.ControlFlow.Steps
 import Ern.ControlFlow.StoreDomain
@@ -103,6 +130,15 @@ import Ern.ControlFlow.StoreRead
 import Ern.ControlFlow.StoreValid
 import Ern.ControlFlow.StoreWitnessBase
 import Ern.ControlFlow.StoreWitnesses
+import Ern.ControlFlow.UnitCapacity
+import Ern.ControlFlow.UnitCapacityWitnesses
+import Ern.ControlFlow.UnitClose
+import Ern.ControlFlow.UnitCloseWitnesses
+import Ern.ControlFlow.UnitDefs
+import Ern.ControlFlow.UnitHygiene
+import Ern.ControlFlow.UnitKernel
+import Ern.ControlFlow.UnitKernelWitnesses
+import Ern.ControlFlow.UnitQuiescent
 import Ern.ControlFlow.ValueCorr
 import Ern.ControlFlow.Propagation
 import Ern.ControlFlow.Reorder
```


Les lignes `A` sous `formal/reports/` du premier diff sont les rapports des livraisons antérieures, déjà présents à `T2`. Le second diff ne montre que `M formal/Ern.lean` et des lignes `A`. Le troisième ne montre que des lignes `import` ajoutées.

### Build

`lake build` dans `formal/` : `Build completed successfully (269 jobs).`, aucun avertissement. `grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .` ne rend rien. `grep -rn 'noncomputable' formal/Ern/ControlFlow/` ne rend rien. Le contrôle des références (`grep -nE '\b[AE][0-9]{2,3}\b|H-[a-z]+|annex|B1-D|brief'`) ne rend rien sur les fichiers nouveaux, ni sur les messages de commit.

### Emplois de `set_option`

Aucun `set_option maxHeartbeats`, `set_option synthInstance.…` ni `set_option maxRecDepth` dans les fichiers nouveaux, ni au niveau d'une déclaration ni à celui d'un fichier. Trois options `maxRecDepth` au niveau du fichier, et des options `synthInstance` posées en cours de travail, ont été retirées au commit `02cd1cf…`. Les seules lignes `set_option` restantes :

```
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/AcceptCentralCompose.lean:175:set_option synthInstance.maxSize 4096 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/EvalWitnesses.lean:182:set_option maxHeartbeats 1000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/EvalWitnesses.lean:592:set_option maxHeartbeats 1000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnesses.lean:121:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnesses.lean:152:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnesses.lean:170:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnesses.lean:266:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesOrder.lean:99:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesOrder.lean:158:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesOrder.lean:296:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesOrder.lean:348:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesOrder.lean:400:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesPrior.lean:147:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesPrior.lean:165:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesPrior.lean:175:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesPrior.lean:244:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesPrior.lean:265:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesPrior.lean:360:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafe.lean:71:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafe.lean:83:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafe.lean:115:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafe.lean:124:set_option synthInstance.maxSize 4096 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafe.lean:125:set_option synthInstance.maxHeartbeats 400000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafe.lean:126:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:45:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:49:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:75:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:94:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:98:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:124:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:133:set_option synthInstance.maxSize 4096 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:134:set_option synthInstance.maxHeartbeats 400000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:135:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:171:set_option synthInstance.maxSize 4096 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:172:set_option synthInstance.maxHeartbeats 400000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/GraphWitnessesSafeStore.lean:173:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/IdRenamingWitnesses.lean:304:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/LocalSoundness.lean:33:set_option maxRecDepth 100000
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean:98:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean:134:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreHolderWitnesses.lean:178:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnesses.lean:181:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnesses.lean:215:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnesses.lean:230:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnesses.lean:267:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnesses.lean:283:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnesses.lean:308:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnesses.lean:318:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnesses.lean:333:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnessesDomain.lean:26:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnessesDomain.lean:54:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnessesDomain.lean:110:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnessesDomain.lean:141:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnessesDomain.lean:167:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsStoreWitnessesDomain.lean:241:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:38:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:49:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:53:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:92:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:113:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:130:set_option synthInstance.maxSize 4096 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:131:set_option synthInstance.maxHeartbeats 400000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:132:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:189:set_option synthInstance.maxSize 4096 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:190:set_option synthInstance.maxHeartbeats 400000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessCentral.lean:191:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessMixed.lean:46:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSafe.lean:50:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:178:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:207:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:249:set_option synthInstance.maxSize 4096 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:250:set_option synthInstance.maxHeartbeats 400000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:251:set_option maxHeartbeats 64000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:385:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:389:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:416:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:423:set_option synthInstance.maxSize 4096 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:424:set_option synthInstance.maxHeartbeats 400000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ObsWitnessSync.lean:425:set_option maxHeartbeats 64000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/OrderSafe.lean:68:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/PremiseWitnesses.lean:196:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/PremiseWitnesses.lean:249:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/PremiseWitnesses.lean:312:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/ReorderWitnesses.lean:55:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitness.lean:124:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitness.lean:128:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitness.lean:135:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitness.lean:162:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:46:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:51:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:65:set_option synthInstance.maxSize 4096 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:66:set_option synthInstance.maxHeartbeats 400000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:67:set_option maxHeartbeats 32000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:89:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:94:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:98:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:103:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:108:set_option maxHeartbeats 16000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:115:set_option maxHeartbeats 32000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:127:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:139:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:145:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:151:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:157:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:162:set_option maxHeartbeats 4000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/VTransferWitnessOrder.lean:243:set_option maxHeartbeats 8000000 in
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/WitnessGraphs.lean:20:set_option maxRecDepth 100000
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/WitnessOutcomes.lean:18:set_option maxRecDepth 100000
230ecaffed14f35fb28bd96c8b5c5d5c84751a24:formal/Ern/ControlFlow/WitnessParallel.lean:13:set_option maxRecDepth 100000
```


## 3. Audit

### Comparaison exacte `S` contre la tête de code

Script de la demande, inchangé (SHA-256 `428bff4b…4490`), lancé depuis le `formal/` de la tête avec la base construite dans un arbre de travail détaché à `436141f`. Code de sortie 0, erreur standard vide. Lignes de synthèse, telles quelles :

```
constants: base 80989, head 91335; declarations Ern.*: base 15017, head 25363
N: 10346 (not auxiliary: 5547)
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


Les compteurs sont contrôlés un à un. M, Mt, A et R valent 0. U vaut 15 017, soit toutes les déclarations `Ern.*` de la base. U strict (identique au renommage des liaisons près seulement) vaut 0. Aucun module d'attribution n'a changé. Les constantes externes ne diffèrent pas : 0 changée, 0 dans la tête seule, 0 dans la base seule. Aucune déclaration N n'a d'axiome hors de `{propext, Quot.sound, Classical.choice}`, aucune n'emploie directement une constante externe porteuse, et les deux calculs d'axiomes coïncident partout. Aucun auxiliaire engendré n'a changé de module.

Déclarations N par module nouveau (les autres N sont celles des livraisons antérieures, présentes à `T2`) :

| Module | Déclarations N | dont non auxiliaires | dont dépendant de `Classical.choice` |
|---|---|---|---|
| `ScopeActions` | 39 | 20 | 0 |
| `ScopeAssembly` | 5 | 4 | 1 |
| `ScopeAssemblyWitnesses` | 8 | 2 | 6 |
| `ScopeCap` | 89 | 34 | 0 |
| `ScopeConc` | 26 | 12 | 0 |
| `ScopeConcWitnesses` | 77 | 39 | 14 |
| `ScopeExec` | 82 | 23 | 2 |
| `ScopeExit` | 29 | 6 | 0 |
| `ScopeExitFacts` | 134 | 58 | 0 |
| `ScopeForms` | 191 | 77 | 0 |
| `ScopeFrame` | 39 | 31 | 0 |
| `ScopeMachine` | 310 | 220 | 0 |
| `ScopeRef` | 27 | 15 | 20 |
| `ScopeRefCap` | 20 | 7 | 6 |
| `ScopeRefClose` | 22 | 17 | 4 |
| `ScopeRefInv` | 27 | 24 | 18 |
| `ScopeRefKernel` | 10 | 8 | 0 |
| `ScopeRefWitnesses` | 146 | 73 | 103 |
| `ScopeRegister` | 103 | 46 | 0 |
| `ScopeRuns` | 27 | 12 | 0 |
| `ScopeStability` | 40 | 34 | 0 |
| `ScopeStep` | 100 | 66 | 0 |
| `ScopeSyntax` | 181 | 136 | 0 |
| `ScopeTerm` | 73 | 37 | 7 |
| `ScopeTermWitnesses` | 84 | 45 | 48 |
| `ScopeToy` | 268 | 141 | 0 |
| `ScopeWitnesses` | 83 | 34 | 0 |
| `UnitCapacity` | 37 | 21 | 0 |
| `UnitCapacityWitnesses` | 48 | 33 | 0 |
| `UnitClose` | 97 | 81 | 0 |
| `UnitCloseWitnesses` | 23 | 23 | 0 |
| `UnitDefs` | 99 | 70 | 0 |
| `UnitHygiene` | 49 | 39 | 0 |
| `UnitKernel` | 17 | 8 | 0 |
| `UnitKernelWitnesses` | 53 | 53 | 0 |
| `UnitQuiescent` | 22 | 12 | 0 |


Aucun module du lot 17 ni des lots 14 à 16 n'a de déclaration dépendant de `Classical.choice`. Il en va de même pour `ScopeConc`, `ScopeStability`, `ScopeCap` et `ScopeRefKernel`. Dans les autres modules, `Classical.choice` entre par `refInterface` de la base (`Ern.ConcurrencyModel.Outcomes`), ou par les témoins de graphes de la base.

### Origines de `Classical.choice`

| Origine | Module | Parmi les quatorze de `T2` |
|---|---|---|
| `Ern.ConcurrencyModel.acquire_classes` | `Ern.ConcurrencyModel.Outcomes` | oui |
| `Ern.ConcurrencyModel.loss_marker_modify` | `Ern.ConcurrencyModel.LossMarker` | oui |
| `Ern.ConcurrencyModel.newMutex_outcomes` | `Ern.ConcurrencyModel.Outcomes` | oui |
| `Ern.ConcurrencyModel.no_race` | `Ern.ConcurrencyModel.SafeTrace` | oui |
| `Ern.ConcurrencyModel.pair_confined` | `Ern.ConcurrencyModel.SafeTrace` | oui |
| `Ern.ConcurrencyModel.pair_exclusive` | `Ern.ConcurrencyModel.SafeTrace` | oui |
| `Ern.ConcurrencyModel.requests_have_outcome` | `Ern.ConcurrencyModel.Outcomes` | oui |
| `Ern.ConcurrencyModel.resetLock_outcomes` | `Ern.ConcurrencyModel.Outcomes` | oui |
| `Ern.ConcurrencyModel.unlock_outcomes` | `Ern.ConcurrencyModel.Outcomes` | oui |
| `Ern.ConcurrencyModel.witness_s8_twin` | `Ern.ConcurrencyModel.WitnessSafeShared` | **non : origine nouvelle** |
| `Ern.ConcurrencyModel.Events.instDecidableRelFinMoToGraph` | `Ern.ConcurrencyModel.EventDecide` | oui |
| `Ern.ConcurrencyModel.Events.instDecidableRelFinRfToGraph` | `Ern.ConcurrencyModel.EventDecide` | oui |
| `Ern.ConcurrencyModel.Events.Graph.instDecidableConflictOfDecidableEq` | `Ern.ConcurrencyModel.EventDecide` | oui |
| `Ern.ConcurrencyModel.Events.Graph.instDecidableEventConsistent` | `Ern.ConcurrencyModel.EventDecide` | oui |
| `Ern.ConcurrencyModel.Events.Graph.instDecidableRelHB` | `Ern.ConcurrencyModel.EventDecide` | oui |


`Ern.ConcurrencyModel.witness_s8_twin` est un théorème de `S` (module `WitnessSafeShared`), employé directement par le témoin `ScopeConcW.witness_reuse` de A192. Il fournit `LifetimeOrdered`, `CorrQ2` et `CorrQ3` du jumeau accepté de S8. C'est une origine admise par la convention, car héritée d'une constante de la base, et listée ici parce qu'elle est nouvelle.

### `#print axioms` des théorèmes nouveaux depuis `T2`

Pour chaque théorème nommé des modules nouveaux, la colonne `collectAxioms` de la sortie de comparaison, qui coïncide sur chaque ligne avec le second calcul du script. Les `#print axioms` lancés à part sur les théorèmes principaux de chaque lot rendent les mêmes ensembles. Sur 635 théorèmes, 134 n'ont aucun axiome, 160 n'ont que `propext`, 266 ont `propext` et `Quot.sound`, et 75 ont `propext`, `Classical.choice` et `Quot.sound`. Ces 75 sont tous dans les modules de l'instance de référence (`ScopeRef`, `ScopeRefInv`, `ScopeRefClose`, `ScopeRefCap`, `ScopeExec`), de la terminaison (`ScopeTerm`), de l'assemblage et des témoins des lots 18 à 20. `Classical.choice` y vient d'une des quinze origines ci-dessus. Aucun théorème des lots 14 à 17, de `ScopeConc`, de `ScopeStability`, de `ScopeCap` ni de `ScopeRefKernel` n'en dépend.


#### `ScopeActions` (16 théorèmes)

| Théorème | Axiomes |
|---|---|
| `actions_order` | `[propext, Quot.sound]` |
| `actions_run` | `[propext, Quot.sound]` |
| `completion_path` | `[propext, Quot.sound]` |
| `completion_run` | `[propext, Quot.sound]` |
| `completion_step` | `[propext, Quot.sound]` |
| `gone_run` | `[propext]` |
| `ids_split_nodup` | `[propext, Quot.sound]` |
| `iterations` | `[propext]` |
| `loopAt_run` | `[propext]` |
| `loopAt_step` | `[propext]` |
| `loop_entry` | `[propext]` |
| `loop_step` | `[propext]` |
| `startOf_cases` | `[propext]` |
| `startOf_of` | `[propext]` |
| `trun_states_ids` | `[propext]` |
| `tstep_ret_act` | `[propext]` |

#### `ScopeAssembly` (4 théorèmes)

| Théorème | Axiomes |
|---|---|
| `assembly` | `[propext, Classical.choice, Quot.sound]` |
| `head_finished` | `[propext]` |
| `sstep_ctl_st` | `[propext]` |
| `sstep_op_step` | `[propext]` |

#### `ScopeAssemblyWitnesses` (1 théorèmes)

| Théorème | Axiomes |
|---|---|
| `ScopeRefW.witness_assembly` | `[propext, Classical.choice, Quot.sound]` |

#### `ScopeCap` (28 théorèmes)

| Théorème | Axiomes |
|---|---|
| `SProg.apeakDefers.eq_def` | `[propext]` |
| `SProg.peak.eq_def` | `[propext]` |
| `SProg.topDefers.eq_def` | `[propext]` |
| `apeakDefers_of_nil` | `[propext]` |
| `apeak_block` | `[propext]` |
| `apeak_defer` | `[propext]` |
| `apeak_eq` | `[propext]` |
| `apeak_ite` | `[propext]` |
| `apeak_loop` | `[propext]` |
| `apeak_of_nil` | `[propext]` |
| `apeak_op` | `[propext]` |
| `apeak_scope` | `[propext]` |
| `apeak_seq` | `[propext, Quot.sound]` |
| `cap_ctl` | `[propext, Quot.sound]` |
| `cap_fail` | `[propext, Quot.sound]` |
| `cap_free` | `[propext, Quot.sound]` |
| `cap_head` | `[propext, Quot.sound]` |
| `cap_op` | `[propext, Quot.sound]` |
| `cap_scope` | `[propext, Quot.sound]` |
| `cap_start` | `[propext, Quot.sound]` |
| `fcap_of` | `[propext]` |
| `kcap_congr` | `[propext, Quot.sound]` |
| `ne_run_ret` | `[]` |
| `ne_run_xfer` | `[]` |
| `register_kcap` | `[propext, Quot.sound]` |
| `usum_loop` | `[propext]` |
| `usum_nonunit` | `[propext]` |
| `usum_seq` | `[propext]` |

#### `ScopeConc` (4 théorèmes)

| Théorème | Axiomes |
|---|---|
| `depend_ok` | `[propext, Quot.sound]` |
| `depend_reject` | `[propext, Quot.sound]` |
| `non_superposition` | `[propext, Quot.sound]` |
| `refStepD?_sound` | `[propext, Quot.sound]` |

#### `ScopeConcWitnesses` (24 théorèmes)

| Théorème | Axiomes |
|---|---|
| `ScopeConcW.avail_lt` | `[propext]` |
| `ScopeConcW.depGuar_of` | `[propext, Quot.sound]` |
| `ScopeConcW.depend_rej` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.kstep_inv` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.noCommonLeaf_of` | `[propext, Quot.sound]` |
| `ScopeConcW.okB_sound` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.reach_facts` | `[propext, Quot.sound]` |
| `ScopeConcW.rr.eq_def` | `[propext, Quot.sound]` |
| `ScopeConcW.rr_sound` | `[propext, Quot.sound]` |
| `ScopeConcW.run_of_isSome` | `[propext, Quot.sound]` |
| `ScopeConcW.stepAccess_of` | `[propext, Quot.sound]` |
| `ScopeConcW.step_facts` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.untouched_of` | `[propext]` |
| `ScopeConcW.witness_depGuar` | `[propext, Quot.sound]` |
| `ScopeConcW.witness_depGuar_fails` | `[propext, Quot.sound]` |
| `ScopeConcW.witness_grantedDepend` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.witness_remoteDepend` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.witness_remoteDepend_none` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.witness_reuse` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.witness_stable_depend_needs_avail` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.witness_stable_read` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.witness_unordered` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeConcW.witness_unrelatedDepend` | `[propext, Classical.choice, Quot.sound]` |
| `refStepD?.congr_simp` | `[propext, Quot.sound]` |

#### `ScopeExec` (8 théorèmes)

| Théorème | Axiomes |
|---|---|
| `noTrapB_sound` | `[propext, Quot.sound]` |
| `refRej?.congr_simp` | `[propext, Quot.sound]` |
| `refRej?_sound` | `[propext, Classical.choice, Quot.sound]` |
| `refStepB?_sound` | `[propext, Quot.sound]` |
| `sget_mem_of` | `[propext]` |
| `srunX.eq_def` | `[propext]` |
| `srunX_sound` | `[propext, Quot.sound]` |
| `sstepX_sound` | `[propext, Quot.sound]` |

#### `ScopeExitFacts` (22 théorèmes)

| Théorème | Axiomes |
|---|---|
| `ExitPath.append` | `[]` |
| `ExitPath.brecOn` | `[]` |
| `ExitPath.head` | `[]` |
| `ExitPath.items_eq` | `[propext]` |
| `ExitPath.kept_eq` | `[propext]` |
| `ExitPath.ne_nil` | `[]` |
| `Exiting.facts` | `[propext]` |
| `TRun.fresh_le` | `[propext]` |
| `closing_end_ids` | `[propext]` |
| `exitItems.eq_def` | `[]` |
| `exitPath_of_forms` | `[propext]` |
| `exit_path` | `[propext, Quot.sound]` |
| `exiting_removals` | `[propext, Quot.sound]` |
| `exiting_step` | `[propext]` |
| `filter_eq_nil_of` | `[]` |
| `kept.eq_def` | `[propext]` |
| `landedOn_landed` | `[propext]` |
| `removals.eq_def` | `[propext, Quot.sound]` |
| `removedBy_eq` | `[propext, Quot.sound]` |
| `tstep_closing_end` | `[propext]` |
| `tstep_closing_start` | `[propext]` |
| `tstep_xfer` | `[propext]` |

#### `ScopeForms` (47 théorèmes)

| Théorème | Axiomes |
|---|---|
| `Forms.focus` | `[propext]` |
| `Forms.kont` | `[propext]` |
| `Forms.noLoop` | `[propext]` |
| `ProgPred.block` | `[]` |
| `ProgPred.defer` | `[]` |
| `ProgPred.ite` | `[]` |
| `ProgPred.loop` | `[]` |
| `ProgPred.miss` | `[]` |
| `ProgPred.named` | `[]` |
| `ProgPred.op` | `[]` |
| `ProgPred.scopeB` | `[]` |
| `ProgPred.scopeH` | `[]` |
| `ProgPred.seq` | `[]` |
| `SHandler.deferTop.eq_def` | `[propext]` |
| `SHandler.wf.eq_def` | `[]` |
| `SProg.deferTop.eq_def` | `[propext]` |
| `SProg.wf.eq_def` | `[]` |
| `allForms_run` | `[propext, Quot.sound]` |
| `allForms_step` | `[propext, Quot.sound]` |
| `blocked_no_step` | `[propext]` |
| `ctl_progress` | `[propext]` |
| `dtP_pred` | `[propext]` |
| `fail_keeps_kont` | `[propext]` |
| `fail_not_blocked` | `[]` |
| `forms_preserved` | `[propext, Quot.sound]` |
| `forms_start` | `[propext]` |
| `forms_step` | `[propext, Quot.sound]` |
| `free_no_fail` | `[propext]` |
| `free_removes` | `[propext]` |
| `head_ne_unresolved` | `[propext]` |
| `itemsOf_act` | `[propext]` |
| `itemsOf_closing` | `[propext]` |
| `itemsOf_loop` | `[propext]` |
| `itemsOf_seq` | `[propext]` |
| `kscope.eq_def` | `[]` |
| `register.eq_def` | `[propext]` |
| `register_forms` | `[propext]` |
| `register_items` | `[propext]` |
| `register_some` | `[propext]` |
| `selectActs_mem` | `[propext, Quot.sound]` |
| `sstep_frame` | `[propext]` |
| `step_not_blocked` | `[]` |
| `trap_global` | `[propext]` |
| `tstep_fail_kont` | `[propext]` |
| `tstep_items` | `[propext]` |
| `unit_item_removed` | `[propext]` |
| `wfP_pred` | `[propext]` |

#### `ScopeFrame` (17 théorèmes)

| Théorème | Axiomes |
|---|---|
| `allIds_run` | `[propext]` |
| `allIds_step` | `[propext]` |
| `cons_eq_append` | `[]` |
| `idsOk_start` | `[propext]` |
| `idsOk_step` | `[propext]` |
| `idsOk_trun` | `[propext]` |
| `ids_step` | `[propext]` |
| `itemIds_act` | `[propext]` |
| `itemIds_append` | `[propext]` |
| `itemIds_closing` | `[propext]` |
| `itemIds_loop` | `[propext]` |
| `itemIds_seq` | `[propext]` |
| `itemsOf_append` | `[propext]` |
| `mem_ids_cons_of` | `[propext]` |
| `register_frame` | `[propext]` |
| `register_ids` | `[propext]` |
| `tstep_frame` | `[propext]` |

#### `ScopeMachine` (52 théorèmes)

| Théorème | Axiomes |
|---|---|
| `AKind.block.inj` | `[]` |
| `AKind.block.injEq` | `[propext]` |
| `AKind.block.sizeOf_spec` | `[]` |
| `AKind.iter.sizeOf_spec` | `[]` |
| `AKind.root.sizeOf_spec` | `[]` |
| `AKind.unit.inj` | `[]` |
| `AKind.unit.injEq` | `[propext]` |
| `AKind.unit.sizeOf_spec` | `[]` |
| `ARes.done.sizeOf_spec` | `[]` |
| `ARes.going.inj` | `[]` |
| `ARes.going.injEq` | `[propext]` |
| `ARes.going.sizeOf_spec` | `[]` |
| `SConfig.mk.inj` | `[]` |
| `SConfig.mk.injEq` | `[propext]` |
| `SConfig.mk.sizeOf_spec` | `[]` |
| `SFocus.ret.sizeOf_spec` | `[]` |
| `SFocus.run.inj` | `[]` |
| `SFocus.run.injEq` | `[propext]` |
| `SFocus.run.sizeOf_spec` | `[]` |
| `SFocus.xfer.inj` | `[]` |
| `SFocus.xfer.injEq` | `[propext]` |
| `SFocus.xfer.sizeOf_spec` | `[]` |
| `SHead.ctl.sizeOf_spec` | `[]` |
| `SHead.finished.sizeOf_spec` | `[]` |
| `SHead.req.inj` | `[]` |
| `SHead.req.injEq` | `[propext]` |
| `SHead.req.sizeOf_spec` | `[]` |
| `SHead.trapped.sizeOf_spec` | `[]` |
| `SHead.unresolved.sizeOf_spec` | `[]` |
| `SKont.act.inj` | `[]` |
| `SKont.act.injEq` | `[propext]` |
| `SKont.act.sizeOf_spec` | `[]` |
| `SKont.closing.inj` | `[]` |
| `SKont.closing.injEq` | `[propext]` |
| `SKont.closing.sizeOf_spec` | `[]` |
| `SKont.loop.inj` | `[]` |
| `SKont.loop.injEq` | `[propext]` |
| `SKont.loop.sizeOf_spec` | `[]` |
| `SKont.seq.inj` | `[]` |
| `SKont.seq.injEq` | `[propext]` |
| `SKont.seq.sizeOf_spec` | `[]` |
| `SRun.brecOn` | `[propext]` |
| `SThread.mk.inj` | `[]` |
| `SThread.mk.injEq` | `[propext]` |
| `SThread.mk.sizeOf_spec` | `[]` |
| `ScopeOps.mk.inj` | `[]` |
| `ScopeOps.mk.injEq` | `[propext]` |
| `ScopeOps.mk.sizeOf_spec` | `[]` |
| `sget.eq_def` | `[]` |
| `sget_sset_ne` | `[propext]` |
| `sget_sset_self` | `[propext]` |
| `sset.eq_def` | `[]` |

#### `ScopeRef` (5 théorèmes)

| Théorème | Axiomes |
|---|---|
| `alloc_fail_iff` | `[propext, Classical.choice, Quot.sound]` |
| `alloc_newRoot` | `[propext, Classical.choice, Quot.sound]` |
| `alloc_step_view` | `[propext, Classical.choice, Quot.sound]` |
| `free_noFail` | `[propext, Classical.choice, Quot.sound]` |
| `hygP_pred` | `[propext, Classical.choice, Quot.sound]` |

#### `ScopeRefCap` (6 théorèmes)

| Théorème | Axiomes |
|---|---|
| `alloc_sizes` | `[propext, Quot.sound]` |
| `capacity` | `[propext, Classical.choice, Quot.sound]` |
| `load_usum` | `[propext, Quot.sound]` |
| `refCap_run` | `[propext, Classical.choice, Quot.sound]` |
| `refCap_step` | `[propext, Classical.choice, Quot.sound]` |
| `sum_range_mem` | `[propext, Quot.sound]` |

#### `ScopeRefClose` (4 théorèmes)

| Théorème | Axiomes |
|---|---|
| `RefAfter.brecOn` | `[propext, Quot.sound]` |
| `close_post` | `[propext, Classical.choice, Quot.sound]` |
| `freeEff_A_get_eq` | `[propext, Quot.sound]` |
| `free_step_view` | `[propext, Classical.choice, Quot.sound]` |

#### `ScopeRefInv` (19 théorèmes)

| Théorème | Axiomes |
|---|---|
| `IsUnit.lt` | `[propext]` |
| `RefInv.ctx` | `[propext, Classical.choice, Quot.sound]` |
| `RefInv.kinv` | `[propext, Classical.choice, Quot.sound]` |
| `RefInv.pok` | `[propext, Classical.choice, Quot.sound]` |
| `RefInv.thr` | `[propext, Classical.choice, Quot.sound]` |
| `coherence` | `[propext, Classical.choice, Quot.sound]` |
| `ctl_kunits` | `[propext]` |
| `kunits_act` | `[propext]` |
| `kunits_closing` | `[propext]` |
| `kunits_loop` | `[propext]` |
| `kunits_seq` | `[propext]` |
| `refInv_run` | `[propext, Classical.choice, Quot.sound]` |
| `refInv_start` | `[propext, Classical.choice, Quot.sound]` |
| `refInv_step` | `[propext, Classical.choice, Quot.sound]` |
| `ref_kernel_step` | `[propext, Classical.choice, Quot.sound]` |
| `storage_end` | `[propext, Classical.choice, Quot.sound]` |
| `tstep_kunits` | `[propext]` |
| `unitsOf_nonunit` | `[propext]` |
| `view_set_eq` | `[propext, Quot.sound]` |

#### `ScopeRefKernel` (8 théorèmes)

| Théorème | Axiomes |
|---|---|
| `B2.ProviderOK.slots_frame` | `[propext, Quot.sound]` |
| `B2.alloc_providerOK` | `[propext, Quot.sound]` |
| `B2.alloc_units` | `[propext, Quot.sound]` |
| `B2.freeEff_A_get` | `[propext, Quot.sound]` |
| `B2.free_providerOK` | `[propext, Quot.sound]` |
| `B2.free_units` | `[propext, Quot.sound]` |
| `B2.hygC_calm` | `[propext, Quot.sound]` |
| `B2.providerOK_keep` | `[propext, Quot.sound]` |

#### `ScopeRefWitnesses` (30 théorèmes)

| Théorème | Axiomes |
|---|---|
| `ScopeRefW.condInside_hyg` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.init_kInvCA` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.init_noUnit` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.init_providerOK` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.nestedDefer_apeak` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.nestedDefer_hyg` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.rejected` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.run3_facts` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.run_facts` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.scopeHead_spec` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.self_mem_unitPlaces` | `[propext, Quot.sound]` |
| `ScopeRefW.solo_of` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.step_of_op` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.trapAct_hyg` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.trapped_stuck` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.unitsAt_spec` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_brk` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_capacity_at` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_capacity_below` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_carried` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_close` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_cond` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_deferRead` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_empty` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_innerPtr` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_loop` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_siblings` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_siblings_close` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_storedOut` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeRefW.witness_trap` | `[propext, Classical.choice, Quot.sound]` |

#### `ScopeRegister` (22 théorèmes)

| Théorème | Axiomes |
|---|---|
| `RegM.eq_def` | `[propext]` |
| `RegMode.exit.inj` | `[]` |
| `RegMode.exit.injEq` | `[propext]` |
| `RegMode.exit.sizeOf_spec` | `[]` |
| `RegMode.iterOut.inj` | `[]` |
| `RegMode.iterOut.injEq` | `[propext]` |
| `RegMode.iterOut.sizeOf_spec` | `[]` |
| `RegMode.pend.inj` | `[]` |
| `RegMode.pend.injEq` | `[propext]` |
| `RegMode.pend.sizeOf_spec` | `[]` |
| `allReg_run` | `[propext, Quot.sound]` |
| `allReg_step` | `[propext, Quot.sound]` |
| `dt_focus` | `[propext]` |
| `regM_acts` | `[propext]` |
| `regM_cons` | `[propext]` |
| `regM_exit` | `[propext]` |
| `regTh_acts` | `[propext]` |
| `regTh_start` | `[propext]` |
| `regTh_step` | `[propext, Quot.sound]` |
| `register_regM` | `[propext, Quot.sound]` |
| `register_shape` | `[propext, Quot.sound]` |
| `registration` | `[propext, Quot.sound]` |

#### `ScopeRuns` (10 théorèmes)

| Théorème | Axiomes |
|---|---|
| `NoneBefore.tail` | `[propext]` |
| `actions_order_run` | `[propext, Quot.sound]` |
| `completion_path_run` | `[propext, Quot.sound]` |
| `exit_path_run` | `[propext, Quot.sound]` |
| `iterations_run` | `[propext, Quot.sound]` |
| `labeledRemovals.eq_def` | `[propext, Quot.sound]` |
| `labeledRemovals_items` | `[propext, Quot.sound]` |
| `labeledRemovals_label` | `[propext, Quot.sound]` |
| `reached_facts` | `[propext, Quot.sound]` |
| `srun_thr_nb` | `[propext, Quot.sound]` |

#### `ScopeStability` (28 théorèmes)

| Théorème | Axiomes |
|---|---|
| `cleanup_A_IP` | `[propext, Quot.sound]` |
| `exAt_IP` | `[propext, Quot.sound]` |
| `freeAccessOK_IP` | `[propext, Quot.sound]` |
| `freeAnchorOK_IP` | `[propext, Quot.sound]` |
| `freeEffActive_IP` | `[propext, Quot.sound]` |
| `freePre_IP` | `[propext, Quot.sound]` |
| `freePre_read` | `[propext, Quot.sound]` |
| `freePre_unpin` | `[propext, Quot.sound]` |
| `freePre_write` | `[propext, Quot.sound]` |
| `freePre_writeShared` | `[propext, Quot.sound]` |
| `freeS_IP` | `[propext, Quot.sound]` |
| `freeStable_cas` | `[propext, Quot.sound]` |
| `freeStable_join` | `[propext, Quot.sound]` |
| `freeStable_newArena` | `[propext, Quot.sound]` |
| `freeStable_newMutex` | `[propext, Quot.sound]` |
| `freeStable_read` | `[propext, Quot.sound]` |
| `freeStable_readShared` | `[propext, Quot.sound]` |
| `freeStable_resetLock` | `[propext, Quot.sound]` |
| `freeStable_unpin` | `[propext, Quot.sound]` |
| `freeStable_write` | `[propext, Quot.sound]` |
| `freeStable_writeShared` | `[propext, Quot.sound]` |
| `freeStable_writeSharedC` | `[propext, Quot.sound]` |
| `freedLeaf_IP` | `[propext, Quot.sound]` |
| `holderLiveFree_IP` | `[propext, Quot.sound]` |
| `holderLive_IP` | `[propext]` |
| `pin_unpin` | `[propext]` |
| `usableFree_IP` | `[propext, Quot.sound]` |
| `usable_IP` | `[propext]` |

#### `ScopeStep` (8 théorèmes)

| Théorème | Axiomes |
|---|---|
| `TRun.brecOn` | `[propext]` |
| `ctlStep_shape` | `[propext]` |
| `head_handler` | `[propext]` |
| `resume_shape` | `[propext]` |
| `sokStep_shape` | `[propext]` |
| `srun_thr` | `[propext, Quot.sound]` |
| `sstep_thr` | `[propext]` |
| `sstep_thr_none` | `[propext]` |

#### `ScopeSyntax` (37 théorèmes)

| Théorème | Axiomes |
|---|---|
| `DeferFilter.always.sizeOf_spec` | `[]` |
| `DeferFilter.ofNat_ctorIdx` | `[]` |
| `DeferFilter.onError.sizeOf_spec` | `[]` |
| `ExitClass.error.sizeOf_spec` | `[]` |
| `ExitClass.normal.sizeOf_spec` | `[]` |
| `ExitClass.ofNat_ctorIdx` | `[]` |
| `SHandler.brecOn.eq` | `[]` |
| `SHandler.cont.inj` | `[]` |
| `SHandler.cont.injEq` | `[propext]` |
| `SHandler.cont.sizeOf_spec` | `[]` |
| `SHandler.trap.sizeOf_spec` | `[]` |
| `SProg.block.inj` | `[]` |
| `SProg.block.injEq` | `[propext]` |
| `SProg.block.sizeOf_spec` | `[]` |
| `SProg.brecOn.eq` | `[]` |
| `SProg.defer.inj` | `[]` |
| `SProg.defer.injEq` | `[propext]` |
| `SProg.defer.sizeOf_spec` | `[]` |
| `SProg.ite.inj` | `[]` |
| `SProg.ite.injEq` | `[propext]` |
| `SProg.ite.sizeOf_spec` | `[]` |
| `SProg.loop.inj` | `[]` |
| `SProg.loop.injEq` | `[propext]` |
| `SProg.loop.sizeOf_spec` | `[]` |
| `SProg.op.inj` | `[]` |
| `SProg.op.injEq` | `[propext]` |
| `SProg.op.sizeOf_spec` | `[]` |
| `SProg.scope.inj` | `[]` |
| `SProg.scope.injEq` | `[propext]` |
| `SProg.scope.sizeOf_spec` | `[]` |
| `SProg.seq.inj` | `[]` |
| `SProg.seq.injEq` | `[propext]` |
| `SProg.seq.sizeOf_spec` | `[]` |
| `SProg.skip.sizeOf_spec` | `[]` |
| `SProg.xfer.inj` | `[]` |
| `SProg.xfer.injEq` | `[propext]` |
| `SProg.xfer.sizeOf_spec` | `[]` |

#### `ScopeTerm` (9 théorèmes)

| Théorème | Axiomes |
|---|---|
| `TermContract.mk.inj` | `[]` |
| `TermContract.mk.injEq` | `[propext]` |
| `TermContract.mk.sizeOf_spec` | `[]` |
| `endOK_carrier_iff` | `[propext, Classical.choice, Quot.sound]` |
| `srun_endOK` | `[propext]` |
| `sstep_endOK` | `[propext]` |
| `termClasses` | `[]` |
| `termInterface_regular` | `[]` |
| `term_reject` | `[]` |

#### `ScopeTermWitnesses` (14 théorèmes)

| Théorème | Axiomes |
|---|---|
| `ScopeTermW.blocked` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeTermW.layerAccepts_sound` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeTermW.layerRejects_sound` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeTermW.reach_facts` | `[propext, Quot.sound]` |
| `ScopeTermW.reqRun.eq_def` | `[propext, Quot.sound]` |
| `ScopeTermW.reqRun_sound` | `[propext, Quot.sound]` |
| `ScopeTermW.trun_facts` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeTermW.witness_endUse` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeTermW.witness_exit` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeTermW.witness_free` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeTermW.witness_scopeExit` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeTermW.witness_scopeExit_twins` | `[propext, Classical.choice, Quot.sound]` |
| `ScopeTermW.witness_uninitOwner` | `[propext, Classical.choice, Quot.sound]` |
| `refStepB?.congr_simp` | `[propext, Quot.sound]` |

#### `ScopeToy` (38 théorèmes)

| Théorème | Axiomes |
|---|---|
| `Toy.TEv.act.inj` | `[]` |
| `Toy.TEv.act.injEq` | `[propext]` |
| `Toy.TEv.act.sizeOf_spec` | `[]` |
| `Toy.TEv.alloc.inj` | `[]` |
| `Toy.TEv.alloc.injEq` | `[propext]` |
| `Toy.TEv.alloc.sizeOf_spec` | `[]` |
| `Toy.TEv.free.inj` | `[]` |
| `Toy.TEv.free.injEq` | `[propext]` |
| `Toy.TEv.free.sizeOf_spec` | `[]` |
| `Toy.TOut.fail.sizeOf_spec` | `[]` |
| `Toy.TOut.notEnabled.sizeOf_spec` | `[]` |
| `Toy.TOut.ok.inj` | `[]` |
| `Toy.TOut.ok.injEq` | `[propext]` |
| `Toy.TOut.ok.sizeOf_spec` | `[]` |
| `Toy.TOut.reject.sizeOf_spec` | `[]` |
| `Toy.TReq.act.inj` | `[]` |
| `Toy.TReq.act.injEq` | `[propext]` |
| `Toy.TReq.act.sizeOf_spec` | `[]` |
| `Toy.TReq.alloc.sizeOf_spec` | `[]` |
| `Toy.TReq.blocked.inj` | `[]` |
| `Toy.TReq.blocked.injEq` | `[propext]` |
| `Toy.TReq.blocked.sizeOf_spec` | `[]` |
| `Toy.TReq.ex.sizeOf_spec` | `[]` |
| `Toy.TReq.failing.inj` | `[]` |
| `Toy.TReq.failing.injEq` | `[propext]` |
| `Toy.TReq.failing.sizeOf_spec` | `[]` |
| `Toy.TReq.fin.sizeOf_spec` | `[]` |
| `Toy.TReq.free.inj` | `[]` |
| `Toy.TReq.free.injEq` | `[propext]` |
| `Toy.TReq.free.sizeOf_spec` | `[]` |
| `Toy.TS.mk.inj` | `[]` |
| `Toy.TS.mk.injEq` | `[propext]` |
| `Toy.TS.mk.sizeOf_spec` | `[]` |
| `Toy.noTrap_sound` | `[propext, Quot.sound]` |
| `Toy.sget_mem` | `[propext, Quot.sound]` |
| `Toy.srunC.eq_def` | `[propext, Quot.sound]` |
| `Toy.srunC_sound` | `[propext, Quot.sound]` |
| `Toy.sstepC_sound` | `[propext, Quot.sound]` |

#### `ScopeWitnesses` (15 théorèmes)

| Théorème | Axiomes |
|---|---|
| `Toy.blockedHead_stuck` | `[propext, Quot.sound]` |
| `Toy.cfg1_forms` | `[propext, Quot.sound]` |
| `Toy.srun_trapped` | `[propext, Quot.sound]` |
| `Toy.trappedAt_some` | `[propext, Quot.sound]` |
| `Toy.witness_blocked_action` | `[propext, Quot.sound]` |
| `Toy.witness_enabled_twin` | `[propext, Quot.sound]` |
| `Toy.witness_exit_path` | `[propext, Quot.sound]` |
| `Toy.witness_mixed_filters` | `[propext, Quot.sound]` |
| `Toy.witness_nested_loops` | `[propext, Quot.sound]` |
| `Toy.witness_no_trap_two_contexts` | `[propext, Quot.sound]` |
| `Toy.witness_programs_wf` | `[propext, Quot.sound]` |
| `Toy.witness_skipped_site` | `[propext, Quot.sound]` |
| `Toy.witness_trap_two_contexts` | `[propext, Quot.sound]` |
| `Toy.witness_trapping_action` | `[propext, Quot.sound]` |
| `Toy.xferAt_focus` | `[propext, Quot.sound]` |

#### `UnitCapacity` (19 théorèmes)

| Théorème | Axiomes |
|---|---|
| `B2.alloc_load` | `[propext, Quot.sound]` |
| `B2.capK_allocStatic` | `[propext, Quot.sound]` |
| `B2.capK_fail_iff` | `[propext, Quot.sound]` |
| `B2.capK_ok_iff` | `[propext, Quot.sound]` |
| `B2.capK_writeShared` | `[propext, Quot.sound]` |
| `B2.free_load` | `[propext, Quot.sound]` |
| `B2.free_never_fails` | `[propext, Quot.sound]` |
| `B2.free_not_unit` | `[propext, Quot.sound]` |
| `B2.length_filter_sum` | `[propext, Quot.sound]` |
| `B2.load_eq` | `[propext, Quot.sound]` |
| `B2.optP_some` | `[]` |
| `B2.partOf_noParent` | `[propext]` |
| `B2.size_eq` | `[propext, Quot.sound]` |
| `B2.sum_filter_map` | `[propext]` |
| `B2.sum_range_add` | `[propext, Quot.sound]` |
| `B2.sum_range_congr` | `[propext, Quot.sound]` |
| `B2.sum_range_one` | `[propext]` |
| `B2.sum_range_remove` | `[propext, Quot.sound]` |
| `B2.sum_range_zero` | `[propext]` |

#### `UnitCapacityWitnesses` (12 théorèmes)

| Théorème | Axiomes |
|---|---|
| `B2.Lot16.counterexample_free_load_slot_in_unit` | `[propext, Quot.sound]` |
| `B2.Lot16.counterexample_free_load_slot_owned` | `[propext, Quot.sound]` |
| `B2.Lot16.fails` | `[propext, Quot.sound]` |
| `B2.Lot16.habitation_hdealloc_capacity` | `[propext, Quot.sound]` |
| `B2.Lot16.necessity_provider_aggregate` | `[propext, Quot.sound]` |
| `B2.Lot16.next_fail` | `[propext, Quot.sound]` |
| `B2.Lot16.witness_alloc_load` | `[propext, Quot.sound]` |
| `B2.Lot16.witness_capacity_fail_ok` | `[propext, Quot.sound]` |
| `B2.Lot16.witness_death_without_free` | `[propext, Quot.sound]` |
| `B2.Lot16.witness_free_load` | `[propext, Quot.sound]` |
| `B2.Lot16.witness_free_reject_not_fail` | `[propext, Quot.sound]` |
| `B2.Lot16.witness_hygOp_keeps` | `[propext, Quot.sound]` |

#### `UnitClose` (19 théorèmes)

| Théorème | Axiomes |
|---|---|
| `B2.CloseHyp.deallocable` | `[propext, Quot.sound]` |
| `B2.CloseHyp.freeCompat` | `[propext, Quot.sound]` |
| `B2.CloseHyp.h1` | `[propext, Quot.sound]` |
| `B2.CloseHyp.h2` | `[propext, Quot.sound]` |
| `B2.CloseHyp.h3` | `[propext, Quot.sound]` |
| `B2.CloseHyp.h4` | `[propext, Quot.sound]` |
| `B2.CloseHyp.ownedRoot` | `[propext, Quot.sound]` |
| `B2.CloseHyp.slot` | `[propext, Quot.sound]` |
| `B2.CloseHyp.usable` | `[propext, Quot.sound]` |
| `B2.FreeConj.access.sizeOf_spec` | `[]` |
| `B2.FreeConj.anchors.sizeOf_spec` | `[]` |
| `B2.FreeConj.deallocable.sizeOf_spec` | `[]` |
| `B2.FreeConj.freeCompat.sizeOf_spec` | `[]` |
| `B2.FreeConj.keptDesc.sizeOf_spec` | `[]` |
| `B2.FreeConj.notPinned.sizeOf_spec` | `[]` |
| `B2.FreeConj.ofNat_ctorIdx` | `[]` |
| `B2.FreeConj.ownedRoot.sizeOf_spec` | `[]` |
| `B2.FreeConj.right.sizeOf_spec` | `[]` |
| `B2.freePre_iff_failing` | `[propext, Quot.sound]` |

#### `UnitCloseWitnesses` (15 théorèmes)

| Théorème | Axiomes |
|---|---|
| `B2.Lot15.closing_release` | `[propext, Quot.sound]` |
| `B2.Lot15.counterexample_closure_outside` | `[propext, Quot.sound]` |
| `B2.Lot15.counterexample_closure_root` | `[propext, Quot.sound]` |
| `B2.Lot15.counterexample_holding_cycle` | `[propext, Quot.sound]` |
| `B2.Lot15.not_closable` | `[propext, Quot.sound]` |
| `B2.Lot15.obstacle_anchor` | `[propext, Quot.sound]` |
| `B2.Lot15.obstacle_contract` | `[propext, Quot.sound]` |
| `B2.Lot15.obstacle_descendant` | `[propext, Quot.sound]` |
| `B2.Lot15.obstacle_frame` | `[propext, Quot.sound]` |
| `B2.Lot15.obstacle_not_root` | `[propext, Quot.sound]` |
| `B2.Lot15.obstacle_part` | `[propext, Quot.sound]` |
| `B2.Lot15.obstacle_pinned` | `[propext, Quot.sound]` |
| `B2.Lot15.obstacle_survivor` | `[propext, Quot.sound]` |
| `B2.Lot15.witness_closable` | `[propext, Quot.sound]` |
| `B2.Lot15.witness_holding_direction` | `[propext, Quot.sound]` |

#### `UnitDefs` (18 théorèmes)

| Théorème | Axiomes |
|---|---|
| `B2.Closable.brecOn` | `[propext, Quot.sound]` |
| `B2.ProviderOK.frameOwned` | `[propext, Quot.sound]` |
| `B2.ProviderOK.init` | `[propext, Quot.sound]` |
| `B2.ProviderOK.leaf` | `[propext, Quot.sound]` |
| `B2.ProviderOK.noDerived` | `[propext, Quot.sound]` |
| `B2.ProviderOK.noParent` | `[propext, Quot.sound]` |
| `B2.ProviderOK.nodup` | `[propext, Quot.sound]` |
| `B2.ProviderOK.right` | `[propext, Quot.sound]` |
| `B2.ProviderOK.usable` | `[propext, Quot.sound]` |
| `B2.Quiescent.noAnchor` | `[propext, Quot.sound]` |
| `B2.Quiescent.noDerived` | `[propext, Quot.sound]` |
| `B2.Quiescent.noHeld` | `[propext, Quot.sound]` |
| `B2.Quiescent.noOwned` | `[propext, Quot.sound]` |
| `B2.Quiescent.notPinned` | `[propext, Quot.sound]` |
| `B2.Quiescent.uninit` | `[propext, Quot.sound]` |
| `B2.Quiescent.usable` | `[propext, Quot.sound]` |
| `B2.QuiescentStrong.noRootDesc` | `[propext, Quot.sound]` |
| `B2.QuiescentStrong.quiescent` | `[propext, Quot.sound]` |

#### `UnitHygiene` (31 théorèmes)

| Théorème | Axiomes |
|---|---|
| `B2.Calm.dead` | `[propext, Quot.sound]` |
| `B2.Calm.frames` | `[propext, Quot.sound]` |
| `B2.Calm.init` | `[propext, Quot.sound]` |
| `B2.Calm.len` | `[propext, Quot.sound]` |
| `B2.Calm.noDer` | `[propext, Quot.sound]` |
| `B2.Calm.ownBack` | `[propext, Quot.sound]` |
| `B2.Calm.ownFix` | `[propext, Quot.sound]` |
| `B2.Calm.par` | `[propext, Quot.sound]` |
| `B2.Calm.parent` | `[propext, Quot.sound]` |
| `B2.Calm.root` | `[propext, Quot.sound]` |
| `B2.Calm.top` | `[propext, Quot.sound]` |
| `B2.Calm.usable_frame` | `[propext, Quot.sound]` |
| `B2.ProviderOK.fp_pr` | `[propext, Quot.sound]` |
| `B2.ProviderOK.get` | `[propext, Quot.sound]` |
| `B2.ProviderOK.partOf_eq` | `[propext, Quot.sound]` |
| `B2.calm_endUse` | `[propext, Quot.sound]` |
| `B2.calm_isUnit` | `[propext, Quot.sound]` |
| `B2.calm_load` | `[propext, Quot.sound]` |
| `B2.calm_of` | `[propext, Quot.sound]` |
| `B2.calm_of_A` | `[propext, Quot.sound]` |
| `B2.calm_of_add` | `[propext, Quot.sound]` |
| `B2.calm_providerOK` | `[propext, Quot.sound]` |
| `B2.calm_size` | `[propext, Quot.sound]` |
| `B2.calm_transfer` | `[propext, Quot.sound]` |
| `B2.chain_not_leaf` | `[propext, Quot.sound]` |
| `B2.deact_get` | `[propext]` |
| `B2.footprint_leaf` | `[propext, Quot.sound]` |
| `B2.hygOp_calm` | `[propext, Quot.sound]` |
| `B2.hygOp_keeps` | `[propext, Quot.sound]` |
| `B2.noDer_of` | `[propext]` |
| `B2.top_mem` | `[propext, Quot.sound]` |

#### `UnitKernel` (7 théorèmes)

| Théorème | Axiomes |
|---|---|
| `B2.alloc_new_partOf_root` | `[propext, Quot.sound]` |
| `B2.alloc_ok_facts` | `[propext, Quot.sound]` |
| `B2.alloc_root_fresh` | `[propext, Quot.sound]` |
| `B2.endUse_ok_effects` | `[propext, Quot.sound]` |
| `B2.freePre_right` | `[propext, Quot.sound]` |
| `B2.kstep_ids` | `[propext, Quot.sound]` |
| `B2.store_anchor` | `[propext, Quot.sound]` |

#### `UnitKernelWitnesses` (28 théorèmes)

| Théorème | Axiomes |
|---|---|
| `B2.Lot14.counterexample_quiescentStrong` | `[propext, Quot.sound]` |
| `B2.Lot14.endUse_again` | `[propext, Quot.sound]` |
| `B2.Lot14.kinv` | `[propext, Quot.sound]` |
| `B2.Lot14.necessity_root_grounding` | `[propext, Quot.sound]` |
| `B2.Lot14.necessity_static_pin` | `[propext, Quot.sound]` |
| `B2.Lot14.rej` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_alloc_quiescent` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_alloc_uninit_owner` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_depend_root` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_empty_derived` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_endUse_derived` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_endUse_moved` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_endUse_owner` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_endUse_quiescent` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_endUse_repeat` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_endUse_uninit` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_free_frame` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_free_right` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_free_stored` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_fresh_ids` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_outer_frame` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_pinned` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_pinsExisting` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_store_anchor` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_stored_chain` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_stored_local` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_stored_outside` | `[propext, Quot.sound]` |
| `B2.Lot14.witness_unit_c0` | `[propext, Quot.sound]` |

#### `UnitQuiescent` (10 théorèmes)

| Théorème | Axiomes |
|---|---|
| `B2.alloc_new_quiescentStrong` | `[propext, Quot.sound]` |
| `B2.allows_modify` | `[]` |
| `B2.covering_in_chain` | `[propext, Quot.sound]` |
| `B2.endUseEff_idem` | `[propext, Quot.sound]` |
| `B2.endUse_quiescent` | `[propext, Quot.sound]` |
| `B2.endUse_repeat_of_right` | `[propext, Quot.sound]` |
| `B2.free_covering_in_chain` | `[propext, Quot.sound]` |
| `B2.free_covering_in_chain_reachable` | `[propext, Quot.sound]` |
| `B2.not_partOf_new` | `[propext, Quot.sound]` |
| `B2.reachable_pinsExisting` | `[propext, Quot.sound]` |


## 4. Prémisses nommées et définitions E38 à E47

Les signatures sont celles qu'élabore Lean à la tête de code (`#print` ou `#check @`), avec les espaces de noms `Ern.ControlFlow`, `Ern.ControlFlow.B2`, `Ern.MemoryModel`, `Ern.MemoryModel.Access`, `Ern.ConcurrencyModel` et `Ern.ConcurrencyModel.Events` ouverts.

### Tableau de synthèse des prémisses

| Prémisse | Représentation | Énoncés qui la portent | Habitation non triviale | Nécessité |
|---|---|---|---|---|
| `H-slot` | `ProviderOK (view c) pr slots` (E38) | A165 (c) (`hygOp_keeps`), A177, A178, A180, A193 | `ScopeRefW.init_providerOK`, employé par `witness_capacity_at`, `witness_close` et `witness_assembly` ; `Lot14.witness_unit_c0` au grain du noyau | `Lot16.necessity_provider_aggregate` : fournisseur et logement parties d'un agrégat de frame ; `endUse` de l'agrégat est `ok`, tue l'unité et laisse le fournisseur non `Init` |
| `H-hyg` | `Hyg slots pr p` (E45), et `HygOp` au grain du noyau (E38) | A165 (c), A177, A178, A180, A193 | `ScopeRefW.nestedDefer_hyg`, `ScopeRefW.condInside_hyg`, `ScopeRefW.trapAct_hyg` ; `Lot16.witness_hygOp_keeps` | aucun témoin de nécessité |
| `H-dealloc` | `HDealloc k auth Roots` | A167 seulement ; ce n'est la prémisse d'aucun théorème général | `Lot16.habitation_hdealloc_capacity` (contrat `kH`, avec la relation de E41) | `Lot15.obstacle_contract`, `Lot16.witness_free_reject_not_fail` : sans elle, `free` est `reject` |
| `H-cap` | `capK base slots cap`, `capKS` (E41), et `apeak p ≤ cap` | A164, A180, A193 | `ScopeRefW.witness_capacity_at`, `witness_assembly` (capacité 2, demande 2) | `ScopeRefW.witness_capacity_below` : sous la capacité 1, l'allocation intérieure est `fail` |
| `H-solo` | `∀ x ∈ tr, x.1.ctx = c` | A177, A178, A180, A193 | `ScopeRefW.solo_of`, employé par chaque témoin d'exécution du lot 18 | aucun témoin de nécessité ; la frontière est le lot 20 |
| `ScopeOps.Regular` | `∀ r c o st, ¬ I.fail (S.freeReq r).val c o st` | aucun théorème : `free_no_fail` (A170 (d)) tient sans elle | `free_noFail` (A176 (a)) : la référence la satisfait | sans objet |
| `TermContract` | structure à deux champs `obl`, `ends` (E46) | A182 à A186 | `carrierT carriers`, avec `ScopeTermW.witness_endUse` où `obl` tient pour la place porteuse | sans objet : c'est un paramètre |
| `DepGuar` | `DepGuar σ lbls` (E47) | aucun théorème général : c'est une obligation exportée à B7 | `ScopeConcW.witness_depGuar` : l'exécution `grantedRun`, dont le pas 3 est `depend 5 5` du contexte 1 | `ScopeConcW.witness_depGuar_fails` : l'exécution `remoteRun` viole la garantie au pas 2, `depend` du contexte 1 sur une ancre non disponible |

Prémisses nommées en plus de celles de la demande, chacune exigée par une preuve :

| Prémisse | Contenu (source) | Énoncés | Habitation | Nécessité |
|---|---|---|---|---|
| `WF3 s` | bonne formation de la référence (S1 §49) | A149, A150 (réduction), A160 (a) (b), A165 (a) (c) | tout état atteint : `reachable_kinv` de la base, employé par les témoins des lots 14 et 16 | aucun témoin de nécessité |
| `I1 s` | invariant de chaîne d'origine (S1 §50) | A151 (b), A150 (réduction, sur `s'`), A160 (b) | idem | aucun témoin de nécessité |
| `DDSound k`, `StaticsOK statics` | contrat de régions déclarées disjointes cohérent, statiques bien formées (S1 §57, §47) | A151 (b) sur un état `Reachable` (pour obtenir `I1` par `reachable_kinv`) | `KD.ddSound` de la base, employé par `Lot14.witness_free_right` | aucun témoin de nécessité |
| `I3 s`, `PinsExisting s`, aucune feuille nouvelle sous `k.Pinned` | invariants d'épinglage (S1 §50, §74) | A160 (a) | `Lot14.witness_pinsExisting` (avec une obligation d'épinglage), `reachable_pinsExisting` | `Lot14.necessity_static_pin` : sous `kP`, une feuille nouvelle est épinglée statiquement et la place nouvelle n'est pas `Quiescent` |
| fondement racine | le droit `Modify` sur `p` est fondé par une autorité sans origine | A160 (b) ; c'est l'hypothèse écrite par la demande, rendue explicite | `Lot14.witness_endUse_quiescent` | `Lot14.necessity_root_grounding` : `endUse` par une dérivée `Modify` est `ok`, la dérivée reste active, `Quiescent` est faux |
| `DDSound ks.toK`, `KInvCA cfg₀.st.1` | contrat cohérent, invariant concurrent de la référence (C2 ; S1 §50) | A177, A178, A180, A193, A179 (d) | `ScopeRefW.init_kInvCA` (par `init_inv` et `testKS_dd` de la base) | aucun témoin de nécessité |
| `G1`, `G2`, `G3` | hypothèses de A189, écrites dans `FreeStableOp` par `UnitUntouched` et `Avail` | A189 | `ScopeConcW.witness_stable_read` : `Avail st 1 5` est vrai, l'hypothèse n'est pas vide | `G3` : `ScopeConcW.witness_stable_depend_needs_avail` ; `G1`, `G2` : aucun |

`H-dealloc` n'est la prémisse d'aucun théorème général : `capacity`, `coherence`, `storage_end` et `assembly` ne supposent aucune absence de `reject`, et un `free` rejeté par le contrat laisse le contexte sans pas (A170 (b)). `ScopeOps.Regular` n'est pas non plus une prémisse : la tête d'une requête terminale n'a pas de traitement d'échec (`SHead.req r none`), et la règle d'échec de `SStep` demande `some h`.

Hypothèses de la demande qui ne servent pas, retirées des énoncés (élargissements) : `wf` pour A174, A177, A178, A180 et A193 ; `deferTop` pour A177 et A178 ; la forme « racine en tête » pour A176 (c). `capacity` et `assembly` gardent `deferTop`.

### E38 — unités, logements, fournisseur

Source : S1 §40, §70.1, §71 ; B2.1.4. Module `UnitDefs`.

`B2.IsUnit`

```lean
def Ern.ControlFlow.B2.IsUnit : S3 → List Nat → Nat → Prop :=
fun s slots u =>
  OwnedRoot s u ∧ (∃ sl, sl ∈ slots ∧ OptP s.P[u]? (fun pl => pl.owner = Holder.place sl) False) ∧ s.Usable u
```

`B2.unitPlaces`

```lean
def Ern.ControlFlow.B2.unitPlaces : S3 → Nat → List Nat :=
fun s u => List.filter (fun q => decide (FreedPlace s.P u q)) (List.range s.P.length)
```

`B2.unitLeaves`

```lean
def Ern.ControlFlow.B2.unitLeaves : S3 → Nat → List Nat :=
fun s u => List.filter (fun q => decide (isLeaf s.P q)) (unitPlaces s u)
```

`B2.size`

```lean
def Ern.ControlFlow.B2.size : S3 → Nat → Nat :=
fun s u => (List.filter (fun q => decide (partOf s.P q u)) (List.range s.P.length)).length
```

`B2.liveUnits`

```lean
def Ern.ControlFlow.B2.liveUnits : S3 → List Nat → List Nat :=
fun s slots => List.filter (fun u => decide (IsUnit s slots u)) (List.range s.P.length)
```

`B2.load`

```lean
def Ern.ControlFlow.B2.load : S3 → List Nat → Nat :=
fun s slots => (List.map (size s) (liveUnits s slots)).sum
```

`B2.HygOp`

```lean
def Ern.ControlFlow.B2.HygOp : List Nat → Nat → KernelOp → Prop :=
fun slots pr x =>
  match x with
  | KernelOp.derive src region m => Avoids (pr :: slots) region
  | KernelOp.split src rs => ∀ (r : List Nat), r ∈ rs → Avoids (pr :: slots) r
  | KernelOp.release a => True
  | KernelOp.transfer src dst => Avoids (pr :: slots) [src, dst]
  | KernelOp.depend q x => Avoids (pr :: slots) [q]
  | KernelOp.enter ps ls => False
  | KernelOp.exit => False
  | KernelOp.read a ls => Avoids (pr :: slots) ls
  | KernelOp.write a ls => Avoids (pr :: slots) ls
  | KernelOp.writeShared a ls => Avoids (pr :: slots) ls
  | KernelOp.pin p => Avoids (pr :: slots) [p]
  | KernelOp.unpin o => True
  | KernelOp.endUse p => Avoids (pr :: slots) [p]
  | KernelOp.free p auth => False
  | KernelOp.alloc pr ow ls => False
  | KernelOp.store a p => Avoids (pr :: slots) [p]
```

`B2.Avoids`

```lean
def Ern.ControlFlow.B2.Avoids : List Nat → List Nat → Prop :=
fun bad l => ∀ (q : Nat), q ∈ l → ¬q ∈ bad
```

`B2.ProviderOK`

```lean
structure Ern.ControlFlow.B2.ProviderOK (s : S3) (pr : Nat) (slots : List Nat) : Prop
number of parameters: 3
fields:
  Ern.ControlFlow.B2.ProviderOK.leaf : ∀ (q : Nat), q ∈ pr :: slots → isLeaf s.P q
  Ern.ControlFlow.B2.ProviderOK.noParent : ∀ (q : Nat), q ∈ pr :: slots → parentOf s.P q = none
  Ern.ControlFlow.B2.ProviderOK.frameOwned : ∀ (q : Nat),
      q ∈ pr :: slots → OptP s.P[q]? (fun pl => pl.owner = Holder.frame s.top) False
  Ern.ControlFlow.B2.ProviderOK.usable : ∀ (q : Nat), q ∈ pr :: slots → s.Usable q
  Ern.ControlFlow.B2.ProviderOK.right : ∀ (q : Nat), q ∈ pr :: slots → HasRight s Mode.modify q
  Ern.ControlFlow.B2.ProviderOK.noDerived : ∀ (q : Nat),
      q ∈ pr :: slots →
        ∀ (j : Nat),
          j ∈ List.range s.A.length → OptP s.A[j]? (fun y => y.active = true → y.origin ≠ none → ¬q ∈ y.footprint) True
  Ern.ControlFlow.B2.ProviderOK.init : ∀ (l : Nat), l ∈ footprint s.P pr → s.I l = InitSt.init
  Ern.ControlFlow.B2.ProviderOK.nodup : (pr :: slots).Nodup
constructor:
  Ern.ControlFlow.B2.ProviderOK.mk {s : S3} {pr : Nat} {slots : List Nat}
    (leaf : ∀ (q : Nat), q ∈ pr :: slots → isLeaf s.P q)
    (noParent : ∀ (q : Nat), q ∈ pr :: slots → parentOf s.P q = none)
    (frameOwned : ∀ (q : Nat), q ∈ pr :: slots → OptP s.P[q]? (fun pl => pl.owner = Holder.frame s.top) False)
    (usable : ∀ (q : Nat), q ∈ pr :: slots → s.Usable q)
    (right : ∀ (q : Nat), q ∈ pr :: slots → HasRight s Mode.modify q)
    (noDerived :
      ∀ (q : Nat),
        q ∈ pr :: slots →
          ∀ (j : Nat),
            j ∈ List.range s.A.length →
              OptP s.A[j]? (fun y => y.active = true → y.origin ≠ none → ¬q ∈ y.footprint) True)
    (init : ∀ (l : Nat), l ∈ footprint s.P pr → s.I l = InitSt.init) (nodup : (pr :: slots).Nodup) :
    ProviderOK s pr slots
```


Décisions de représentation :

- `unitPlaces s u` filtre `List.range s.P.length` par `FreedPlace s.P u` de la référence ; `unitLeaves` en garde les feuilles ;
- `liveUnits` est la liste des `u < s.P.length` qui satisfont `IsUnit` ; `load` est la somme de `size` sur elle ;
- `HygOp` est une fonction par cas de `KernelOp`. `Avoids bad l` dit qu'aucune place de `l` n'est dans `bad`. Elle ne parle pas des feuilles de `pr` et des logements : sous `ProviderOK`, ce sont des feuilles, et leur seule feuille est elles-mêmes. `release` et `unpin` ne nomment aucune place et sont admis ; `enter`, `exit`, `alloc` et `free` sont exclus.

### E39 — `Quiescent`

Source : B2.8.3. Module `UnitDefs`.

`B2.Quiescent`

```lean
structure Ern.ControlFlow.B2.Quiescent (k : K) (s : S3) (p : Nat) : Prop
number of parameters: 3
fields:
  Ern.ControlFlow.B2.Quiescent.usable : s.Usable p
  Ern.ControlFlow.B2.Quiescent.uninit : ∀ (l : Nat), l ∈ footprint s.P p → s.I l = InitSt.uninit
  Ern.ControlFlow.B2.Quiescent.noDerived : ∀ (j : Nat),
      j ∈ List.range s.A.length →
        OptP s.A[j]? (fun y => y.active = true → y.origin ≠ none → ∀ (l : Nat), l ∈ footprint s.P p → ¬l ∈ y.footprint)
          True
  Ern.ControlFlow.B2.Quiescent.noAnchor : ∀ (q : Nat),
      q ∈ List.range s.P.length →
        s.Usable q → ∀ (x : Nat), x ∈ s.D q → OptP s.A[x]? (fun y => ¬IsRootOf s p y ∧ ¬heldIn s.P p y.holder) True
  Ern.ControlFlow.B2.Quiescent.notPinned : ∀ (l : Nat), l ∈ footprint s.P p → s.pin l = false ∧ ¬k.Pinned l
  Ern.ControlFlow.B2.Quiescent.noOwned : ∀ (q : Nat), q ∈ List.range s.P.length → OwnedIn s.P p q → ¬s.Usable q
  Ern.ControlFlow.B2.Quiescent.noHeld : ∀ (j : Nat),
      j ∈ List.range s.A.length → OptP s.A[j]? (fun y => y.active = true → ¬heldIn s.P p y.holder) True
constructor:
  Ern.ControlFlow.B2.Quiescent.mk {k : K} {s : S3} {p : Nat} (usable : s.Usable p)
    (uninit : ∀ (l : Nat), l ∈ footprint s.P p → s.I l = InitSt.uninit)
    (noDerived :
      ∀ (j : Nat),
        j ∈ List.range s.A.length →
          OptP s.A[j]?
            (fun y => y.active = true → y.origin ≠ none → ∀ (l : Nat), l ∈ footprint s.P p → ¬l ∈ y.footprint) True)
    (noAnchor :
      ∀ (q : Nat),
        q ∈ List.range s.P.length →
          s.Usable q → ∀ (x : Nat), x ∈ s.D q → OptP s.A[x]? (fun y => ¬IsRootOf s p y ∧ ¬heldIn s.P p y.holder) True)
    (notPinned : ∀ (l : Nat), l ∈ footprint s.P p → s.pin l = false ∧ ¬k.Pinned l)
    (noOwned : ∀ (q : Nat), q ∈ List.range s.P.length → OwnedIn s.P p q → ¬s.Usable q)
    (noHeld :
      ∀ (j : Nat), j ∈ List.range s.A.length → OptP s.A[j]? (fun y => y.active = true → ¬heldIn s.P p y.holder) True) :
    Quiescent k s p
```

`B2.QuiescentStrong`

```lean
structure Ern.ControlFlow.B2.QuiescentStrong (k : K) (s : S3) (p : Nat) : Prop
number of parameters: 3
fields:
  Ern.ControlFlow.B2.QuiescentStrong.quiescent : Quiescent k s p
  Ern.ControlFlow.B2.QuiescentStrong.noRootDesc : ∀ (j : Nat),
      j ∈ List.range s.A.length → s.Active j → ∀ (a : Nat), a ∈ s.ancs j → OptP s.A[a]? (fun y => ¬IsRootOf s p y) True
constructor:
  Ern.ControlFlow.B2.QuiescentStrong.mk {k : K} {s : S3} {p : Nat} (quiescent : Quiescent k s p)
    (noRootDesc :
      ∀ (j : Nat),
        j ∈ List.range s.A.length →
          s.Active j → ∀ (a : Nat), a ∈ s.ancs j → OptP s.A[a]? (fun y => ¬IsRootOf s p y) True) :
    QuiescentStrong k s p
```

`B2.QuiescentBC`

```lean
def Ern.ControlFlow.B2.QuiescentBC : S3 → Nat → Prop :=
fun s p =>
  (∀ (j : Nat),
      j ∈ List.range s.A.length →
        OptP s.A[j]? (fun y => y.active = true → y.origin ≠ none → ∀ (l : Nat), l ∈ footprint s.P p → ¬l ∈ y.footprint)
          True) ∧
    ∀ (q : Nat),
      q ∈ List.range s.P.length →
        s.Usable q → ∀ (x : Nat), x ∈ s.D q → OptP s.A[x]? (fun y => ¬IsRootOf s p y ∧ ¬heldIn s.P p y.holder) True
```

`B2.QuiescentDEF`

```lean
def Ern.ControlFlow.B2.QuiescentDEF : K → S3 → Nat → Prop :=
fun k s p =>
  (∀ (l : Nat), l ∈ footprint s.P p → s.pin l = false ∧ ¬k.Pinned l) ∧
    (∀ (q : Nat), q ∈ List.range s.P.length → OwnedIn s.P p q → ¬s.Usable q) ∧
      ∀ (j : Nat), j ∈ List.range s.A.length → OptP s.A[j]? (fun y => y.active = true → ¬heldIn s.P p y.holder) True
```


Les six champs de `Quiescent` suivent (a) à (f), plus le champ `usable` : la place est utilisable. Les quantifications sur les autorités et les places sont bornées par `List.range`. `QuiescentBC` regroupe (b) et (c), `QuiescentDEF` regroupe (d) à (f). L'instance de décision de `Quiescent` passe par elles (`decidable_of_iff`) ; elles ne servent à rien d'autre.

### E40 — fermeture d'une unité

Source : B2.8.1 étapes 3 et 4 ; S1 §62, §69, §70. Module `UnitClose`.

`B2.ClosingOp`

```lean
inductive Ern.ControlFlow.B2.ClosingOp : S3 → Nat → KernelOp → Prop
number of parameters: 2
constructors:
Ern.ControlFlow.B2.ClosingOp.release : ∀ {s : S3} {u a : Nat} {y : Authority},
  s.A[a]? = some y →
    y.active = true →
      y.origin ≠ none →
        (∃ b,
            b ∈ a :: s.ancs a ∧
              OptP s.A[b]?
                (fun z =>
                  (∃ l, l ∈ z.footprint ∧ l ∈ B2.unitLeaves s u) ∨ ∃ q, q ∈ unitPlaces s u ∧ z.holder = Holder.place q)
                False) →
          ClosingOp s u (KernelOp.release a)
Ern.ControlFlow.B2.ClosingOp.endUse : ∀ {s : S3} {u q : Nat},
  q ∈ unitPlaces s u → q ≠ u → ClosingOp s u (KernelOp.endUse q)
```

`B2.Closable`

```lean
inductive Ern.ControlFlow.B2.Closable : K → Nat → Nat → S3 → Prop
number of parameters: 3
constructors:
Ern.ControlFlow.B2.Closable.free : ∀ {k : K} {u auth : Nat} {s : S3}, FreePre k s u auth → Closable k u auth s
Ern.ControlFlow.B2.Closable.step : ∀ {k : K} {u auth : Nat} {s s' : S3} {op : KernelOp},
  ClosingOp s u op → KernelOp.Step k op s (Outcome3.ok s') → Closable k u auth s' → Closable k u auth s
```

`B2.TouchesUnit`

```lean
def Ern.ControlFlow.B2.TouchesUnit : S3 → Nat → Authority → Prop :=
fun s u y => (∃ l, l ∈ y.footprint ∧ l ∈ B2.unitLeaves s u) ∨ ∃ q, q ∈ unitPlaces s u ∧ y.holder = Holder.place q
```

`B2.CloseHyp`

```lean
structure Ern.ControlFlow.B2.CloseHyp (k : K) (s : S3) (u auth : Nat) : Prop
number of parameters: 4
fields:
  Ern.ControlFlow.B2.CloseHyp.ownedRoot : OwnedRoot s u
  Ern.ControlFlow.B2.CloseHyp.usable : s.Usable u
  Ern.ControlFlow.B2.CloseHyp.slot : OwnerSlot s u
  Ern.ControlFlow.B2.CloseHyp.deallocable : k.Deallocable u
  Ern.ControlFlow.B2.CloseHyp.freeCompat : k.FreeCompat u auth
  Ern.ControlFlow.B2.CloseHyp.h1 : CloseH1 s u
  Ern.ControlFlow.B2.CloseHyp.h2 : CloseH2 s u
  Ern.ControlFlow.B2.CloseHyp.h3 : CloseH3 s u
  Ern.ControlFlow.B2.CloseHyp.h4 : CloseH4 k s u
constructor:
  Ern.ControlFlow.B2.CloseHyp.mk {k : K} {s : S3} {u auth : Nat} (ownedRoot : OwnedRoot s u) (usable : s.Usable u)
    (slot : OwnerSlot s u) (deallocable : k.Deallocable u) (freeCompat : k.FreeCompat u auth) (h1 : CloseH1 s u)
    (h2 : CloseH2 s u) (h3 : CloseH3 s u) (h4 : CloseH4 k s u) : CloseHyp k s u auth
```

`B2.CloseH1`

```lean
def Ern.ControlFlow.B2.CloseH1 : S3 → Nat → Prop :=
fun s u => ∀ (j : Nat), j ∈ List.range s.A.length → OptP s.A[j]? (CloseH1At s u) True
```

`B2.CloseH2`

```lean
def Ern.ControlFlow.B2.CloseH2 : S3 → Nat → Prop :=
fun s u => ∀ (j : Nat), j ∈ List.range s.A.length → OptP s.A[j]? (CloseH2At s u j) True
```

`B2.CloseH3`

```lean
def Ern.ControlFlow.B2.CloseH3 : S3 → Nat → Prop :=
fun s u =>
  ∀ (q : Nat),
    q ∈ List.range s.P.length →
      s.Usable q → ¬q ∈ unitPlaces s u → ∀ (x : Nat), x ∈ s.D q → OptP s.A[x]? (fun y => ¬TouchesUnit s u y) True
```

`B2.CloseH4`

```lean
def Ern.ControlFlow.B2.CloseH4 : K → S3 → Nat → Prop :=
fun k s u => ∀ (l : Nat), l ∈ B2.unitLeaves s u → s.pin l = false ∧ ¬k.Pinned l
```

`B2.ClosureOrderExists`

```lean
def Ern.ControlFlow.B2.ClosureOrderExists : K → Statics → Prop :=
fun k statics => ∀ (s : S3) (u auth : Nat), Reachable k statics s → CloseHyp k s u auth → Closable k u auth s
```


`ClosingOp` suit la demande à la lettre : `release a` si `a` est active, d'origine non vide, et si `a` ou un ancêtre (`s.ancs a`) couvre une feuille de l'unité ou est détenu dans une place de l'unité ; `endUse q` pour `q ∈ unitPlaces s u`, `q ≠ u`. `Closable` est inductive. `CloseHyp` regroupe les hypothèses de A163, `CloseH1` à `CloseH4` dans les termes de la demande. `OwnerSlot s u` dit que le propriétaire de `u` est une place `sl` avec `SlotOK s sl` : une feuille possédée par la frame courante, sous `HasRight s .modify sl`. `ClosureOrderExists k statics` est l'énoncé de A163 pour tout état `Reachable`.

### E41 — contrat de capacité

Source : B2.1.4. Module `UnitDefs` (`capK`) et `UnitCapacity` (`capKS`).

`B2.capK`

```lean
def Ern.ControlFlow.B2.capK : K → List Nat → Nat → K :=
fun base slots cap =>
  { DeclaredDisjoint := base.DeclaredDisjoint, SharedMutable := base.SharedMutable, Pinned := base.Pinned,
    ExternalDone := base.ExternalDone, Deallocable := base.Deallocable, FreeCompat := base.FreeCompat,
    Satisfiable := fun x ls s => load s slots + List.length ls ≤ cap }
```

`B2.capKS`

```lean
def Ern.ControlFlow.B2.capKS : KShared → List Nat → Nat → KShared :=
fun base slots cap =>
  have __K := capK base.toK slots cap;
  { toK := __K, SharedDiscipline := base.SharedDiscipline, CompositeContract := base.CompositeContract }
```


### E42 — syntaxe structurée

Source : B2.2 à B2.7. Module `ScopeSyntax`.

`DeferFilter`

```lean
inductive Ern.ControlFlow.DeferFilter : Type
number of parameters: 0
constructors:
Ern.ControlFlow.DeferFilter.always : DeferFilter
Ern.ControlFlow.DeferFilter.onError : DeferFilter
```

`SProg`

```lean
inductive Ern.ControlFlow.SProg : OpInterface → Type
number of parameters: 1
constructors:
Ern.ControlFlow.SProg.skip : {I : OpInterface} → SProg I
Ern.ControlFlow.SProg.seq : {I : OpInterface} → SProg I → SProg I → SProg I
Ern.ControlFlow.SProg.op : {I : OpInterface} →
  (Env → ReqOf I ReqKind.plain) → (Env → Nat) → Option Nat → SHandler I → SProg I
Ern.ControlFlow.SProg.ite : {I : OpInterface} → (Env → Bool) → SProg I → SProg I → SProg I
Ern.ControlFlow.SProg.loop : {I : OpInterface} → SProg I → SProg I
Ern.ControlFlow.SProg.xfer : {I : OpInterface} → Target → ExitClass → SProg I
Ern.ControlFlow.SProg.block : {I : OpInterface} → Nat → SProg I → SProg I
Ern.ControlFlow.SProg.scope : {I : OpInterface} → ReqOf I ReqKind.plain → Nat → SHandler I → SProg I → SProg I
Ern.ControlFlow.SProg.defer : {I : OpInterface} → DeferFilter → SProg I → SProg I
```

`SHandler`

```lean
inductive Ern.ControlFlow.SHandler : OpInterface → Type
number of parameters: 1
constructors:
Ern.ControlFlow.SHandler.cont : {I : OpInterface} → SProg I → SHandler I
Ern.ControlFlow.SHandler.trap : {I : OpInterface} → SHandler I
```

`SProg.wf`

```lean
def Ern.ControlFlow.SProg.wf : {I : OpInterface} → SProg I → List Target → Bool :=
fun {I} x x_1 => x.brecOn SProg.wf._f SHandler.wf._f x_1
```

`SHandler.wf`

```lean
def Ern.ControlFlow.SHandler.wf : {I : OpInterface} → SHandler I → List Target → Bool :=
fun {I} x x_1 => x.brecOn SProg.wf._f SHandler.wf._f x_1
```

`SProg.topDefers`

```lean
def Ern.ControlFlow.SProg.topDefers : {I : OpInterface} → SProg I → List (DeferFilter × SProg I) :=
fun {I} x => x.brecOn SProg.topDefers._f fun t f => PUnit.unit
```

`SProg.deferTop`

```lean
def Ern.ControlFlow.SProg.deferTop : {I : OpInterface} → SProg I → Bool :=
fun {I} x => x.brecOn SProg.deferTop._f SHandler.deferTop._f
```

`SHandler.deferTop`

```lean
def Ern.ControlFlow.SHandler.deferTop : {I : OpInterface} → SHandler I → Bool :=
fun {I} x => x.brecOn SProg.deferTop._f SHandler.deferTop._f
```

`SProg.peak`

```lean
def Ern.ControlFlow.SProg.peak : {I : OpInterface} → (I.Req → Nat) → SProg I → Nat :=
fun {I} usize x =>
  (x.brecOn (fun t f => ⟨SProg.peak._f usize t f, SProg.apeakDefers._f usize t f⟩) (SHandler.peak._f usize)).1
```

`SHandler.peak`

```lean
def Ern.ControlFlow.SHandler.peak : {I : OpInterface} → (I.Req → Nat) → SHandler I → Nat :=
fun {I} usize x =>
  x.brecOn (fun t f => ⟨SProg.peak._f usize t f, SProg.apeakDefers._f usize t f⟩) (SHandler.peak._f usize)
```

`SProg.apeakDefers`

```lean
def Ern.ControlFlow.SProg.apeakDefers : {I : OpInterface} → (I.Req → Nat) → SProg I → Nat :=
fun {I} usize x =>
  (x.brecOn (fun t f => ⟨SProg.peak._f usize t f, SProg.apeakDefers._f usize t f⟩) (SHandler.peak._f usize)).2
```

`SProg.apeak`

```lean
def Ern.ControlFlow.SProg.apeak : {I : OpInterface} → (I.Req → Nat) → SProg I → Nat :=
fun {I} usize body => max (SProg.peak usize body) (SProg.apeakDefers usize body)
```


Décisions de représentation :

- `SProg I` est un type inductif nouveau, indépendant de la syntaxe du jalon 1, dont il reprend `Target`, `ReqOf`, `Env` et le traitement d'échec (`SHandler` : `cont p` ou `trap`) ;
- `wf`, `deferTop`, `peak` et `apeak` sont des fonctions booléennes ou numériques, définies par récursion mutuelle sur `SProg` et `SHandler` ;
- `apeak` d'un programme est le maximum de `peak` et de `apeakDefers (topDefers p)`. La récursion passe par le corps des actions, sous-terme strict ;
- `SHandler.peak` rend `peak` de la continuation d'échec (0 pour `trap`), non son `apeak`. Les deux coïncident sous `deferTop`, qui exige `topDefers` vide pour toute continuation d'échec (`SHandler.deferTop`) ; `capacity` et `assembly` supposent `deferTop` ;
- `wf` prend la liste des frontières offertes par les activations qui enclosent le terme. `loop` offre `brk` et `next`, `block n` offre `named n`, `scope` n'en offre aucune, et le corps d'une action différée est contrôlé avec la liste vide.

### E43 — machine structurée

Source : B2.5 à B2.8 ; classes de pas, B1.3.8. Modules `ScopeMachine`, `ScopeExit`.

`ScopeOps`

```lean
structure Ern.ControlFlow.ScopeOps (I : OpInterface) : Type
number of parameters: 1
fields:
  Ern.ControlFlow.ScopeOps.freeReq : Nat → ReqOf I ReqKind.plain
  Ern.ControlFlow.ScopeOps.newRoot : I.Req → I.State → Nat
constructor:
  Ern.ControlFlow.ScopeOps.mk {I : OpInterface} (freeReq : Nat → ReqOf I ReqKind.plain)
    (newRoot : I.Req → I.State → Nat) : ScopeOps I
```

`ScopeOps.Regular`

```lean
def Ern.ControlFlow.ScopeOps.Regular : {I : OpInterface} → ScopeOps I → Prop :=
fun {I} S => ∀ (r c : Nat) (o : I.Obs (S.freeReq r).val) (st : I.State), ¬I.fail (S.freeReq r).val c o st
```

`AKind`

```lean
inductive Ern.ControlFlow.AKind : Type
number of parameters: 0
constructors:
Ern.ControlFlow.AKind.root : AKind
Ern.ControlFlow.AKind.iter : AKind
Ern.ControlFlow.AKind.block : Nat → AKind
Ern.ControlFlow.AKind.unit : Nat → AKind
```

`ARes`

```lean
inductive Ern.ControlFlow.ARes : Type
number of parameters: 0
constructors:
Ern.ControlFlow.ARes.done : ARes
Ern.ControlFlow.ARes.going : Target → ExitClass → ARes
```

`SKont`

```lean
inductive Ern.ControlFlow.SKont : OpInterface → Type
number of parameters: 1
constructors:
Ern.ControlFlow.SKont.seq : {I : OpInterface} → SProg I → SKont I
Ern.ControlFlow.SKont.loop : {I : OpInterface} → SProg I → SKont I
Ern.ControlFlow.SKont.act : {I : OpInterface} → AKind → List (DeferFilter × SProg I) → Nat → SProg I → SKont I
Ern.ControlFlow.SKont.closing : {I : OpInterface} → AKind → List (SProg I) → ARes → Nat → SKont I
```

`SFocus`

```lean
inductive Ern.ControlFlow.SFocus : OpInterface → Type
number of parameters: 1
constructors:
Ern.ControlFlow.SFocus.run : {I : OpInterface} → SProg I → SFocus I
Ern.ControlFlow.SFocus.ret : {I : OpInterface} → SFocus I
Ern.ControlFlow.SFocus.xfer : {I : OpInterface} → Target → ExitClass → SFocus I
```

`SThread`

```lean
structure Ern.ControlFlow.SThread (I : OpInterface) : Type
number of parameters: 1
fields:
  Ern.ControlFlow.SThread.focus : SFocus I
  Ern.ControlFlow.SThread.kont : List (SKont I)
  Ern.ControlFlow.SThread.env : Env
  Ern.ControlFlow.SThread.trapped : Bool
  Ern.ControlFlow.SThread.fresh : Nat
constructor:
  Ern.ControlFlow.SThread.mk {I : OpInterface} (focus : SFocus I) (kont : List (SKont I)) (env : Env) (trapped : Bool)
    (fresh : Nat) : SThread I
```

`selectActs`

```lean
def Ern.ControlFlow.selectActs : {I : OpInterface} → ExitClass → List (DeferFilter × SProg I) → List (SProg I) :=
fun {I} cls acts => List.map (fun x => x.snd) (List.filter (fun fa => fa.fst.sel cls) acts)
```

`SHead`

```lean
inductive Ern.ControlFlow.SHead : OpInterface → Type
number of parameters: 1
constructors:
Ern.ControlFlow.SHead.ctl : {I : OpInterface} → SHead I
Ern.ControlFlow.SHead.req : {I : OpInterface} → I.Req → Option (SHandler I) → SHead I
Ern.ControlFlow.SHead.finished : {I : OpInterface} → SHead I
Ern.ControlFlow.SHead.trapped : {I : OpInterface} → SHead I
Ern.ControlFlow.SHead.unresolved : {I : OpInterface} → SHead I
```

`SThread.head`

```lean
def Ern.ControlFlow.SThread.head : {I : OpInterface} → ScopeOps I → SThread I → SHead I :=
fun {I} S th =>
  if th.trapped = true then SHead.trapped
  else
    match th.focus with
    | SFocus.run p =>
      match p with
      | SProg.op req wval bind h => SHead.req (req th.env).val (some h)
      | SProg.scope a x h body => SHead.req a.val (some h)
      | x => SHead.ctl
    | SFocus.ret =>
      match th.kont with
      | [] => SHead.finished
      | SKont.closing (AKind.unit r) [] res id :: tail => SHead.req (S.freeReq r).val none
      | SKont.loop body :: tail => SHead.unresolved
      | x => SHead.ctl
    | SFocus.xfer t cls =>
      match th.kont with
      | [] => SHead.unresolved
      | SKont.act AKind.root acts id body :: tail => SHead.unresolved
      | SKont.closing k rest res id :: tail => SHead.unresolved
      | SKont.loop body :: tail => SHead.unresolved
      | x => SHead.ctl
```

`SThread.start`

```lean
def Ern.ControlFlow.SThread.start : {I : OpInterface} → SProg I → SThread I :=
fun {I} p =>
  { focus := SFocus.run p, kont := [SKont.act AKind.root [] 0 p], env := Env.empty, trapped := false, fresh := 1 }
```

`SConfig`

```lean
structure Ern.ControlFlow.SConfig (I : OpInterface) : Type
number of parameters: 1
fields:
  Ern.ControlFlow.SConfig.st : I.State
  Ern.ControlFlow.SConfig.threads : List (Nat × SThread I)
constructor:
  Ern.ControlFlow.SConfig.mk {I : OpInterface} (st : I.State) (threads : List (Nat × SThread I)) : SConfig I
```

`SStep`

```lean
inductive Ern.ControlFlow.SStep : {I : OpInterface} → ScopeOps I → SConfig I → StepLabel I → SConfig I → Prop
number of parameters: 3
constructors:
Ern.ControlFlow.SStep.ctl : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat} {th th' : SThread I},
  ¬cfg.SomeTrapped →
    cfg.thr c = some th →
      SThread.head S th = SHead.ctl →
        th.ctlStep = some th' →
          cfg' = { st := cfg.st, threads := sset c th' cfg.threads } → SStep S cfg (StepLabel.ctl c) cfg'
Ern.ControlFlow.SStep.op : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat} {th : SThread I}
  {r : I.Req} {h : Option (SHandler I)} {o : I.Obs r} {st' : I.State} {w : Nat},
  ¬cfg.SomeTrapped →
    cfg.thr c = some th →
      SThread.head S th = SHead.req r h →
        I.step r c o cfg.st st' →
          w = th.wval →
            cfg' = { st := st', threads := sset c (SThread.okStep S th (I.obsVal r o) cfg.st) cfg.threads } →
              SStep S cfg (StepLabel.op c r o w) cfg'
Ern.ControlFlow.SStep.fail : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat} {th : SThread I}
  {r : I.Req} {h : SHandler I} {o : I.Obs r},
  ¬cfg.SomeTrapped →
    cfg.thr c = some th →
      SThread.head S th = SHead.req r (some h) →
        I.fail r c o cfg.st →
          cfg' = { st := cfg.st, threads := sset c (th.failStep h) cfg.threads } →
            SStep S cfg (StepLabel.fail c r o) cfg'
```

`SRun`

```lean
inductive Ern.ControlFlow.SRun : {I : OpInterface} →
  ScopeOps I → SConfig I → List (StepLabel I × SConfig I) → SConfig I → Prop
number of parameters: 2
constructors:
Ern.ControlFlow.SRun.nil : ∀ {I : OpInterface} {S : ScopeOps I} {cfg : SConfig I}, SRun S cfg [] cfg
Ern.ControlFlow.SRun.cons : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg₁ cfg₂ : SConfig I} {l : StepLabel I}
  {tr : List (StepLabel I × SConfig I)}, SStep S cfg l cfg₁ → SRun S cfg₁ tr cfg₂ → SRun S cfg ((l, cfg₁) :: tr) cfg₂
```

`exitItems`

```lean
def Ern.ControlFlow.exitItems : {I : OpInterface} → Target → List (SKont I) → List (AKind × Nat) :=
fun {I} t x => List.brecOn x (exitItems._f t)
```

`kept`

```lean
def Ern.ControlFlow.kept : {I : OpInterface} → Target → List (SKont I) → List (SKont I) :=
fun {I} t x => List.brecOn x (kept._f t)
```

`Landed`

```lean
def Ern.ControlFlow.Landed : {I : OpInterface} → Target → List (SKont I) → SThread I → Prop :=
fun {I} t k th =>
  match t with
  | Target.next =>
    match kept t k with
    | SKont.loop b :: k' => ∃ id, th.focus = SFocus.run b ∧ th.kont = SKont.act AKind.iter [] id b :: SKont.loop b :: k'
    | x => False
  | x => th.focus = SFocus.ret ∧ th.kont = kept t k
```

`unitsOf`

```lean
def Ern.ControlFlow.unitsOf : List (AKind × Nat) → List Nat :=
fun x => List.brecOn x unitsOf._f
```


Décisions de représentation de la machine :

- **Un pas de contrôle partiel.** `SThread.ctlStep : SThread I → Option (SThread I)` rend `none` exactement là où la demande dit `unresolved`. `SThread.head` classe l'état : `trapped`, `req r h`, `finished`, `unresolved` ou `ctl`. A168 montre que `unresolved` n'est jamais atteint depuis un programme `wf`.
- **Identités fantômes.** Chaque item `act` reçoit à son empilement l'identité `th.fresh`, et `fresh` augmente. L'item la garde en devenant `closing`. Ni l'identité ni le corps porté par `act` (pour A174) n'interviennent dans un pas : `ctlStep`, `okStep` et `failStep` ne lisent que les genres, les actions et les drapeaux. `SKont.act kd acts id body` porte le corps de son activation, et `SKont.closing kd rest res id` son identité.
- **Résultat d'une clôture.** `ARes` vaut `done` (achèvement normal) ou `going t cls` (transfert en cours). `ARes.after` donne le foyer de la reprise après le retrait d'un item `block`, `unit` ou `root`. La reprise d'une itération est dans `resume`.
- **Sélection.** `selectActs cls acts` est un `filterMap` qui garde, dans l'ordre de la liste, les corps des entrées de filtre `always`, et celles de filtre `onError` si `cls = error`.
- **Enregistrement.** `register fa k` ajoute l'action en tête du premier item `act` de `k`, en passant les items `seq` ; il rend `none` s'il rencontre un autre item.
- **Départ.** `SThread.start p` vaut le foyer `run p`, la continuation `[act root [] 0 p]`, l'environnement vide, `trapped := false` et `fresh := 1`.
- **Configurations.** `SConfig I` porte l'état de l'interface et une liste d'associations `(contexte, SThread I)`, avec `sget` et `sset`. Aucune règle ne crée de contexte.
- **Pas.** `SStep S cfg l cfg'` a trois règles : `ctl` (pas de contrôle), `op` (pas `I.step`, qui lie l'observation et la valeur de mot `wval`) et `fail` (pas `I.fail`, qui exige un traitement `some h`). Chacune a la prémisse `¬ cfg.SomeTrapped` : c'est la lecture `globalStop` du jalon 1. Une requête de classe `reject` ou non activable n'a pas de pas. La requête terminale d'une unité a la tête `req (S.freeReq r).val none` : sans traitement, son échec n'a pas de pas.
- **Requête d'une portée.** `scope a x h b` a la tête `req a.val (some h)`. Son pas `ok` lie `x` à `S.newRoot a.val st`, où `st` est l'état avant le pas, empile `act (unit r) [] fresh b` et passe au foyer `run b`.
- **Exécution d'un contexte.** `TStep S c th l th'` et `TRun` sont la projection d'un contexte. `sstep_thr` et `srun_thr` relient `SStep` et `SRun` à elles, quel que soit l'entrelacement.

### E44 — instance de référence

Source : S1 §70, §71 ; C2. Module `ScopeRef`.

`refOps`

```lean
def Ern.ControlFlow.refOps : (ks : KShared) → (L : MutexLayout) → Nat → ScopeOps (refInterface ks L) :=
fun ks L auth =>
  { freeReq := fun r => ⟨RefReq.kernel (KernelOp.free r auth), ⋯⟩, newRoot := fun x st => st.fst.P.length }
```


`refOps ks L auth` a `freeReq r := ⟨.kernel (.free r auth), _⟩` et `newRoot` qui rend `st.1.P.length`. `refUsize` rend la longueur de la forme d'une requête `.kernel (.alloc _ _ shape)`, et 0 sinon. `RootFirst shape` dit que la forme a une seule racine, en tête ; seule `Hyg` l'exige.

### E45 — hygiène et invariants de l'instance

Source : B2.1.4 ; B2.8.3. Module `ScopeRef`.

`Hyg`

```lean
def Ern.ControlFlow.Hyg : {ks : KShared} → {L : MutexLayout} → List Nat → Nat → SProg (refInterface ks L) → Prop :=
fun {ks} {L} slots pr x => x.brecOn (Hyg._f slots pr) (HygH._f slots pr)
```

`UnitsLive`

```lean
def Ern.ControlFlow.UnitsLive : {ks : KShared} →
  {L : MutexLayout} → List Nat → SConfig (refInterface ks L) → Nat → Prop :=
fun {ks} {L} slots cfg c =>
  ∀ (th : SThread (refInterface ks L)),
    cfg.thr c = some th → (kunits th.kont).Nodup ∧ ∀ (r : Nat), r ∈ kunits th.kont → IsUnit (cfg.st.fst.view c) slots r
```

`UnitsExact`

```lean
def Ern.ControlFlow.UnitsExact : {ks : KShared} →
  {L : MutexLayout} → List Nat → SConfig (refInterface ks L) → Nat → Prop :=
fun {ks} {L} slots cfg c =>
  ∀ (th : SThread (refInterface ks L)),
    cfg.thr c = some th → ∀ (u : Nat), IsUnit (cfg.st.fst.view c) slots u → u ∈ kunits th.kont
```


`UnitsLive` et `UnitsExact` lisent les racines des items `act (unit r)` et `closing (unit r)` de la continuation de `c` par `kunits`. `IsUnit` est évalué dans `cfg.st.1.view c`.

### E46 — contrat de terminaison

Source : B2.3.2 ; Design Note 001 §2.3. Module `ScopeTerm`.

`TermContract`

```lean
structure Ern.ControlFlow.TermContract (I : OpInterface) : Type
number of parameters: 1
fields:
  Ern.ControlFlow.TermContract.obl : I.State → Nat → Prop
  Ern.ControlFlow.TermContract.ends : I.Req → Nat → I.State → Nat → Prop
constructor:
  Ern.ControlFlow.TermContract.mk {I : OpInterface} (obl : I.State → Nat → Prop)
    (ends : I.Req → Nat → I.State → Nat → Prop) : TermContract I
```

`EndOK`

```lean
def Ern.ControlFlow.EndOK : {I : OpInterface} → TermContract I → I.Req → Nat → I.State → Prop :=
fun {I} T r c st => ∀ (p : Nat), T.ends r c st p → ¬T.obl st p
```

`termInterface`

```lean
@[reducible] def Ern.ControlFlow.termInterface : (I : OpInterface) →
  (T : TermContract I) → [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)] → OpInterface :=
fun I T [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)] =>
  { State := I.State, Req := I.Req, Obs := I.Obs, step := fun r c o st st' => I.step r c o st st' ∧ EndOK T r c st,
    fail := I.fail, reject := fun r c o st => I.reject r c o st ∨ (∃ st', I.step r c o st st') ∧ ¬EndOK T r c st,
    notEnabled := I.notEnabled, kind := I.kind, exitReq := I.exitReq, finishReq := I.finishReq, newCtx := I.newCtx,
    obsVal := I.obsVal, classes := ⋯, exit_kind := ⋯, finish_kind := ⋯ }
```

`termOps`

```lean
@[reducible] def Ern.ControlFlow.termOps : {I : OpInterface} →
  (T : TermContract I) →
    [inst : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)] →
      ScopeOps I → ScopeOps (termInterface I T) :=
fun {I} T [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)] S =>
  { freeReq := S.freeReq, newRoot := S.newRoot }
```

`OpsEndOK`

```lean
def Ern.ControlFlow.OpsEndOK : {I : OpInterface} →
  (T : TermContract I) →
    [inst : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)] →
      SConfig (termInterface I T) → List (StepLabel (termInterface I T) × SConfig (termInterface I T)) → Prop :=
fun {I} T [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)] x x_1 =>
  List.brecOn (motive := fun x => SConfig (termInterface I T) → Prop) x_1 (OpsEndOK._f T) x
```

`carrierEnds`

```lean
def Ern.ControlFlow.carrierEnds : RefReq → Nat → RefState → Nat → Prop :=
fun x x_1 x_2 x_3 =>
  match x, x_1, x_2, x_3 with
  | RefReq.kernel (KernelOp.endUse q), c, st, p => partOf (st.fst.view c).P p q ∨ OwnedIn (st.fst.view c).P q p
  | RefReq.kernel (KernelOp.free u auth), c, st, p => FreedPlace (st.fst.view c).P u p
  | RefReq.kernel KernelOp.exit, c, st, p =>
    (st.fst.view c).Usable p ∧
      ¬(have __src := st.fst.view c;
            { F := List.tail (st.fst.view c).F, nF := __src.nF, P := __src.P, I := __src.I, A := __src.A, D := __src.D,
              dead := __src.dead, pins := __src.pins }).Usable
          p
  | x, x_4, x_5, x_6 => False
```

`carrierT`

```lean
def Ern.ControlFlow.carrierT : {ks : KShared} → {L : MutexLayout} → List Nat → TermContract (refInterface ks L) :=
fun {ks} {L} carriers =>
  {
    obl := fun st p =>
      ∃ x, x ∈ carriers ∧ OptP st.fst.A[x]? (fun y => y.active = true ∧ y.holder = Holder.place p) False,
    ends := carrierEnds }
```


`termInterface I T` est un `abbrev` : le pas exige `EndOK`, et la classe `reject` est étendue aux requêtes qui ont un pas dans `I` sans `EndOK`. Les classes `fail` et « non activable » restent celles de `I`. Pour `exit`, `carrierEnds` prend les places utilisables dans la vue de `c` qui ne le sont plus une fois la frame du sommet retirée de la pile (S1 §73). Ce sont les places qui meurent avec la frame, propriété transitive comprise, au lieu des seules « places de la frame qui sort » : c'est la lecture précisée de E46. Pour `endUse q`, ce sont les places `p` avec `partOf p q` ou `OwnedIn q p` ; pour `free u`, celles de `FreedPlace u` ; pour les autres requêtes, aucune.

### E47 — disponibilité

Source : B2.8.4. Module `ScopeConc`.

`HeldByCtx`

```lean
def Ern.ControlFlow.HeldByCtx : SC → Nat → Authority → Prop :=
fun s c z =>
  match z.holder with
  | Holder.frame f => f ∈ s.stk c
  | Holder.place p => OptP (s.flat.pframe p) (fun x => x ∈ s.stk c) False
```

`Avail`

```lean
def Ern.ControlFlow.Avail : SC → Nat → Nat → Prop :=
fun s c x => ∃ y, y ∈ x :: s.flat.ancs x ∧ OptP s.A[y]? (HeldByCtx s c) False
```

`DepGuar`

```lean
def Ern.ControlFlow.DepGuar : (Nat → SC × SyncReg × ArenaReg) → List Label → Prop :=
fun σ lbls =>
  ∀ (i : Nat) (h : i < lbls.length) (c q x : Nat), lbls[i] = Label.kernel c (KernelOp.depend q x) → Avail (σ i).fst c x
```


`Avail s c x` suit la demande : `x` ou un ancêtre de `x` (`s.flat.ancs x`) est détenu par une frame de la pile de `c`, ou par une place dont `pframe` est dans cette pile. `DepGuar σ lbls` porte sur une suite d'étiquettes et la suite des états `σ` d'une exécution de la référence : tout pas `kernel c (depend q x)` satisfait `Avail (σ i).1 c x`.

### Définitions du lot 20 posées pour A189

Module `ScopeStability`. `Touches s p z` dit que l'autorité `z` couvre une place libérée avec `p` ou qu'elle est détenue par une telle place. `UnitUntouched s c' p` traduit `G1` : aucune autorité disponible pour `c'` ne touche `p`, ni aucun de ses ancêtres. `FreeStableOp k op` est l'énoncé de A189 pour une opération, sur tout `SC`. Il ne suppose aucun invariant, ce que la demande n'exige pas.

`FreeStableOp`

```lean
def Ern.ControlFlow.FreeStableOp : K → KernelOp → Prop :=
fun k op =>
  ∀ (s s' : SC) (c c' u auth sl : Nat),
    c' ≠ c →
      FreePre k (s.view c) u auth →
        OptP s.P[u]? (fun pl => pl.owner = Holder.place sl) False →
          UnitUntouched s c' u →
            UnitUntouched s c' sl →
              (∀ (q x : Nat), op = KernelOp.depend q x → Avail s c' x) →
                opStepC k op c' s (Outcome3.ok s') → FreePre k (s'.view c) u auth
```

`UnitUntouched`

```lean
def Ern.ControlFlow.UnitUntouched : SC → Nat → Nat → Prop :=
fun s c' p => ∀ (x : Nat), Avail s c' x → ¬Touches s p x ∧ ∀ (z : Nat), z ∈ s.flat.ancs x → ¬Touches s p z
```

`Touches`

```lean
def Ern.ControlFlow.Touches : SC → Nat → Nat → Prop :=
fun s p z => OptP s.A[z]? (fun y => (∃ l, l ∈ y.footprint ∧ FreedPlace s.P p l) ∨ HolderIn s p y.holder) False
```

`HolderIn`

```lean
def Ern.ControlFlow.HolderIn : SC → Nat → Holder → Prop :=
fun s p x =>
  match x with
  | Holder.place q => FreedPlace s.P p q
  | Holder.frame f => False
```

`B2.HDealloc`

```lean
def Ern.ControlFlow.B2.HDealloc : K → Nat → (Nat → Prop) → Prop :=
fun k auth Roots => ∀ (r : Nat), Roots r → k.Deallocable r ∧ k.FreeCompat r auth
```

`B2.PinsExisting`

```lean
def Ern.ControlFlow.B2.PinsExisting : S3 → Prop :=
fun s => ∀ (i : Nat) (ob : PinOb), s.pins[i]? = some ob → ∀ (l : Nat), l ∈ ob.leaves → l < s.P.length
```

`Ern.ConcurrencyModel.KInvCA`

```lean
def Ern.ConcurrencyModel.KInvCA : SC → Prop :=
fun s => KInvC s ∧ KAux s.flat ∧ HeldAnchored s.flat
```

`Ern.MemoryModel.Access.DDSound`

```lean
def Ern.MemoryModel.Access.DDSound : K → Prop :=
fun k => ∀ (r r' : List Nat), k.DeclaredDisjoint r r' → ∀ (l : Nat), l ∈ r → ¬l ∈ r'
```

`Ern.MemoryModel.Access.WF3`

```lean
structure Ern.MemoryModel.Access.WF3 (s : S3) : Prop
number of parameters: 1
fields:
  Ern.MemoryModel.Access.WF3.frames : s.F ≠ [] ∧ List.Nodup s.F ∧ ∀ (f : Nat), f ∈ s.F → f < s.nF
  Ern.MemoryModel.Access.WF3.places : ∀ (q : Nat) (pl : Place) (r : Nat),
      s.P[q]? = some pl →
        pl.parent = some r → ∃ pr, s.P[r]? = some pr ∧ r < q ∧ pr.owner = pl.owner ∧ s.dead r = s.dead q
  Ern.MemoryModel.Access.WF3.owners : (∀ (q : Nat) (pl : Place) (f : Nat),
        s.P[q]? = some pl → pl.owner = Holder.frame f → f < s.nF) ∧
      (∀ (q : Nat) (pl : Place) (o : Nat), s.P[q]? = some pl → pl.owner = Holder.place o → o < s.P.length) ∧
        ∀ (q : Nat), s.Usable q → ∃ f, FrameOf s q f ∧ f ∈ s.F
  Ern.MemoryModel.Access.WF3.footprints : ∀ (a : Nat) (x : Authority),
      s.A[a]? = some x → ∀ (l : Nat), l ∈ x.footprint → l < s.P.length ∧ isLeaf s.P l
  Ern.MemoryModel.Access.WF3.origins : ∀ (b : Nat) (y : Authority) (a : Nat),
      s.A[b]? = some y → y.origin = some a → a < b
  Ern.MemoryModel.Access.WF3.rootChain : RootChain s
  Ern.MemoryModel.Access.WF3.rootHeld : RootHeld s
  Ern.MemoryModel.Access.WF3.holders : ∀ (a : Nat) (y : Authority),
      s.A[a]? = some y → y.active = true → HolderLive s y.holder
constructor:
  Ern.MemoryModel.Access.WF3.mk {s : S3} (frames : s.F ≠ [] ∧ List.Nodup s.F ∧ ∀ (f : Nat), f ∈ s.F → f < s.nF)
    (places :
      ∀ (q : Nat) (pl : Place) (r : Nat),
        s.P[q]? = some pl →
          pl.parent = some r → ∃ pr, s.P[r]? = some pr ∧ r < q ∧ pr.owner = pl.owner ∧ s.dead r = s.dead q)
    (owners :
      (∀ (q : Nat) (pl : Place) (f : Nat), s.P[q]? = some pl → pl.owner = Holder.frame f → f < s.nF) ∧
        (∀ (q : Nat) (pl : Place) (o : Nat), s.P[q]? = some pl → pl.owner = Holder.place o → o < s.P.length) ∧
          ∀ (q : Nat), s.Usable q → ∃ f, FrameOf s q f ∧ f ∈ s.F)
    (footprints :
      ∀ (a : Nat) (x : Authority), s.A[a]? = some x → ∀ (l : Nat), l ∈ x.footprint → l < s.P.length ∧ isLeaf s.P l)
    (origins : ∀ (b : Nat) (y : Authority) (a : Nat), s.A[b]? = some y → y.origin = some a → a < b)
    (rootChain : RootChain s) (rootHeld : RootHeld s)
    (holders : ∀ (a : Nat) (y : Authority), s.A[a]? = some y → y.active = true → HolderLive s y.holder) : WF3 s
```

`Ern.MemoryModel.Access.I1`

```lean
def Ern.MemoryModel.Access.I1 : S3 → Prop :=
fun s =>
  ∀ (a b : Nat) (x y : Authority) (p : Nat),
    a ≠ b →
      s.A[a]? = some x →
        s.A[b]? = some y →
          x.active = true →
            y.active = true →
              p ∈ x.footprint →
                p ∈ y.footprint → ¬a ∈ s.ancs b → ¬b ∈ s.ancs a → x.mode = Mode.observe ∧ y.mode = Mode.observe
```


## 5. Énoncés A148 à A193

Pour chaque énoncé : sa source, le verdict attendu par la demande, le verdict obtenu, la nature du résultat, puis les énoncés élaborés. Trois natures de résultat : **générique** (un théorème quantifié sur tout contrat, tout état ou toute interface), **instance** (un théorème sur la référence ou sur `capK`, quantifié sur les états et les exécutions), **exécution concrète** (un témoin sur une suite d'opérations fixée, décidé par `decide`, `decide +kernel` ou par l'exécuteur du corpus de la référence). Les états des témoins du noyau sont atteints par `Runs`/`RunsTo` de `Ern.Corpus.Runner` depuis l'état initial de S1 §47, sous le contrat `kB` (places 2 à 7 désallocables par l'autorité 7, obligations d'épinglage 0 et 1 terminées) sauf mention contraire. Les suites nommées (`c0`, `u1`, `ptr`, `a0`, `e0`, `f156`, `g156`, `em`, `em1`, `md`, `mdR`, `h158`, `p159`, …) sont données en entier dans les sources de la section 10. Elles suivent les traces de l'annexe de la demande, et chaque verdict obtenu y est celui de l'annexe.

### Lot 14 — le noyau : opérations de stockage

Modules `UnitDefs`, `UnitKernel`, `UnitQuiescent`, `UnitKernelWitnesses`.

#### A148 — allocation et propriétaire

Source S1 §71. Attendu : prouvé ; témoin `ok`. **Obtenu : prouvé tel qu'écrit**, générique, sans prémisse. `alloc_ok_facts` donne les huit conjoints : les états d'initialisation anciens inchangés, les places nouvelles utilisables de feuilles `Uninit`, l'unique racine nouvelle `OwnedRoot` de propriétaire `.place ow`, et l'autorité racine ajoutée en fin de `A`, active, `Modify`, sans origine, détenue par `.place ow`, d'empreinte les feuilles nouvelles. Le témoin `witness_alloc_uninit_owner` (suite `u1`, logement 1 jamais écrit) applique `alloc_ok_facts` au pas `alloc 0 1 [lf]` : `ok`, et `I 1` n'est pas `init`.

`B2.alloc_ok_facts`

```lean
@alloc_ok_facts : ∀ {k : K} {pr ow : Nat} {ls : LocalShape} {s s' : S3},
  AllocStep k pr ow ls s (Outcome3.ok s') →
    (∀ (l : Nat), l < s.P.length → s'.I l = s.I l) ∧
      s'.P.length = s.P.length + List.length ls ∧
        (∀ (q : Nat),
            s.P.length ≤ q →
              q < s'.P.length → s'.Usable q ∧ ∀ (l : Nat), l ∈ footprint s'.P q → s'.I l = InitSt.uninit) ∧
          OwnedRoot s' s.P.length ∧
            OptP s'.P[s.P.length]? (fun pl => pl.owner = Holder.place ow) False ∧
              (∀ (r : Nat), s.P.length ≤ r → r < s'.P.length → parentOf s'.P r = none → r = s.P.length) ∧
                s'.A =
                    s.A ++
                      [{ mode := Mode.modify, origin := none, footprint := footprint s'.P s.P.length,
                          holder := Holder.place ow, active := true }] ∧
                  ∀ (l : Nat), l ∈ footprint s'.P s.P.length ↔ s.P.length ≤ l ∧ l < s'.P.length ∧ isLeaf s'.P l
```

`B2.Lot14.witness_alloc_uninit_owner`

```lean
Lot14.witness_alloc_uninit_owner : Ern.Corpus.Runs Lot14.kB [] Lot14.u1 ∧
  (Lot14.st Lot14.pre1).I 1 = InitSt.uninit ∧
    AllocStep Lot14.kB 0 1 [Lot14.lf] (Lot14.st Lot14.pre1)
        (Outcome3.ok (Lot14.nx Lot14.pre1 (Ern.Corpus.Op.alloc 0 1 [Lot14.lf]))) ∧
      (∀ (l : Nat),
          l < (Lot14.st Lot14.pre1).P.length →
            (Lot14.nx Lot14.pre1 (Ern.Corpus.Op.alloc 0 1 [Lot14.lf])).I l = (Lot14.st Lot14.pre1).I l) ∧
        OwnedRoot (Lot14.nx Lot14.pre1 (Ern.Corpus.Op.alloc 0 1 [Lot14.lf])) (Lot14.st Lot14.pre1).P.length
```


#### A149 — fin d'usage, sans condition d'initialisation

Source S1 §69. Attendu : prouvé ; trois témoins `ok`. **Obtenu : prouvé sous la prémisse nommée `WF3 s`**, générique. `endUse_ok_effects` en a besoin pour que les places possédées par `p` soient exactement celles que tue `endUseEff` (S1 §49). Aucun témoin de nécessité ; `WF3` tient sur tout état atteint. Les trois témoins appliquent `endUse_ok_effects` à un état atteint, où `WF3` vient de `reachable_kinv` : `witness_endUse_uninit` (place jamais écrite), `witness_endUse_moved` (place `Moved` après `transfer 0 1`), `witness_endUse_owner` (logement `Uninit` de `u1`, dont l'unité 2 meurt).

`B2.endUse_ok_effects`

```lean
@endUse_ok_effects : ∀ {k : K} {p : Nat} {s s' : S3},
  WF3 s →
    EndUseStep k p s (Outcome3.ok s') →
      s'.Usable p ∧
        (∀ (l : Nat), l ∈ footprint s.P p → s'.I l = InitSt.uninit) ∧
          (∀ (q : Nat), OwnedIn s.P p q → s'.dead q = true ∧ ¬s'.Usable q) ∧
            ∀ (j : Nat) (y : Authority), s'.A[j]? = some y → heldIn s.P p y.holder → y.active = false
```

`B2.Lot14.witness_endUse_uninit`

```lean
Lot14.witness_endUse_uninit : (Lot14.st [Ern.Corpus.Op.enter [] [Lot14.lf, Lot14.lf]]).I 1 = InitSt.uninit ∧
  EndUseStep Lot14.kB 1 (Lot14.st [Ern.Corpus.Op.enter [] [Lot14.lf, Lot14.lf]])
      (Outcome3.ok (Lot14.nx [Ern.Corpus.Op.enter [] [Lot14.lf, Lot14.lf]] (Ern.Corpus.Op.endUse 1))) ∧
    (Lot14.nx [Ern.Corpus.Op.enter [] [Lot14.lf, Lot14.lf]] (Ern.Corpus.Op.endUse 1)).Usable 1
```

`B2.Lot14.witness_endUse_moved`

```lean
Lot14.witness_endUse_moved : Ern.Corpus.Runs Lot14.kB [] Lot14.mv ∧
  (Lot14.st Lot14.mv).I 0 = InitSt.moved ∧
    EndUseStep Lot14.kB 0 (Lot14.st Lot14.mv) (Outcome3.ok (Lot14.nx Lot14.mv (Ern.Corpus.Op.endUse 0))) ∧
      ∀ (l : Nat),
        l ∈ footprint (Lot14.st Lot14.mv).P 0 → (Lot14.nx Lot14.mv (Ern.Corpus.Op.endUse 0)).I l = InitSt.uninit
```

`B2.Lot14.witness_endUse_owner`

```lean
Lot14.witness_endUse_owner : EndUseStep Lot14.kB 1 (Lot14.st Lot14.u1)
    (Outcome3.ok (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1))) ∧
  (∀ (q : Nat),
      OwnedIn (Lot14.st Lot14.u1).P 1 q →
        (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1)).dead q = true ∧
          ¬(Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1)).Usable q) ∧
    IsUnit (Lot14.st Lot14.u1) [1] 2 ∧
      ¬IsUnit (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1)) [1] 2 ∧
        load (Lot14.st Lot14.u1) [1] = 1 ∧ load (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1)) [1] = 0
```


#### A150 — répétition de O12

Source S1 §69 ; B2.8.3. Attendu : à prouver ou réfuter. **Obtenu : non prouvé.** L'énoncé est écrit tel quel, sous la prémisse nommée `Reachable k statics s` que la demande autorise : `EndUseRepeat k statics` (une définition `Prop`, sans preuve). Énoncé littéral de la demande : `EndUseStep k p s (.ok s') → EndUseStep k p s' (.ok s')`.

Ce qui est prouvé :

- `endUseEff_idem` (générique, sans prémisse) : l'effet de `endUse` appliqué à son propre résultat le laisse inchangé ;
- `endUse_repeat_of_right` (générique, sous `WF3 s` et `I1 s'`) : si `s'` a encore le droit `Modify` exerçable sur `p`, la seconde fin d'usage est `ok` et rend `s'`. La question est ainsi réduite au droit sur `p` en `s'`.

Obstacle : montrer que l'autorité qui fonde le droit en `s` reste active et `ExercisableAt` en `s'`. Il faut une induction sur la dérivation de `ExercisableAt`, en montrant que les détenteurs de la chaîne d'exercice ne meurent pas par l'effet de `endUse p`. Cela demande au moins l'unicité de la racine de la chaîne (`RootChain`) et l'acyclicité de l'utilisabilité, dont la référence n'a pas de lemme. Une recherche aléatoire (1 600 exécutions de 25 pas, sur quatre préfixes) n'a trouvé aucun contre-exemple.

Témoin sur trois états, `witness_endUse_repeat`, qui applique `endUseEff_idem` : après `[enter [] [lf, lf]]`, après `u1` et après `ptr`, une fin d'usage `ok` suivie d'une seconde fin d'usage `ok` qui rend le même état.

`B2.EndUseRepeat`

```lean
def Ern.ControlFlow.B2.EndUseRepeat : K → Statics → Prop :=
fun k statics =>
  ∀ (s s' : S3) (p : Nat),
    Reachable k statics s → EndUseStep k p s (Outcome3.ok s') → EndUseStep k p s' (Outcome3.ok s')
```

`B2.endUseEff_idem`

```lean
endUseEff_idem : ∀ (s : S3) (p : Nat), endUseEff (endUseEff s p) p = endUseEff s p
```

`B2.endUse_repeat_of_right`

```lean
@endUse_repeat_of_right : ∀ {k : K} {p : Nat} {s s' : S3},
  WF3 s → I1 s' → EndUseStep k p s (Outcome3.ok s') → HasRight s' Mode.modify p → EndUseStep k p s' (Outcome3.ok s')
```

`B2.Lot14.witness_endUse_repeat`

```lean
Lot14.witness_endUse_repeat : EndUseStep Lot14.kB 1
    (Lot14.nx [Ern.Corpus.Op.enter [] [Lot14.lf, Lot14.lf]] (Ern.Corpus.Op.endUse 1))
    (Outcome3.ok (Lot14.nx [Ern.Corpus.Op.enter [] [Lot14.lf, Lot14.lf]] (Ern.Corpus.Op.endUse 1))) ∧
  EndUseStep Lot14.kB 1 (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1))
      (Outcome3.ok (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1))) ∧
    EndUseStep Lot14.kB 5 (Lot14.nx Lot14.ptr (Ern.Corpus.Op.endUse 5))
      (Outcome3.ok (Lot14.nx Lot14.ptr (Ern.Corpus.Op.endUse 5)))
```


#### A151 — O13 exige le droit sur toute l'unité

Source S1 §70.3 ; É-2. Attendus : (a) prouvé ; (b) à prouver ou réfuter ; (c) `reject`, jumeaux `ok`. Obtenu :

- **(a) prouvé tel qu'écrit**, générique : `freePre_right` ;
- **(b) prouvé sous `I1 s`**, générique : `free_covering_in_chain`. Sur un état `Reachable`, `free_covering_in_chain_reachable` l'obtient sous `DDSound k` et `StaticsOK statics`, qui donnent `I1` par `reachable_kinv` de la base. C'est l'énoncé de la demande, dont les prémisses de `Reachable` sont nommées ;
- **(c) témoins conformes**, exécutions concrètes. `witness_free_stored` (`ptr ++ [free 2 7]` est `reject` ; jumeaux `endUse 3` puis `free`, et `release 3` puis `free`, `ok`), `witness_free_frame` (dérivée détenue par la frame : `reject`, puis `release 3` et `free` : `ok`). `witness_free_right` applique (a) et (b) à l'état atteint `ptrE`.

`B2.freePre_right`

```lean
@freePre_right : ∀ {k : K} {s : S3} {u auth : Nat}, FreePre k s u auth → HasRight s Mode.modify u
```

`B2.free_covering_in_chain`

```lean
@free_covering_in_chain : ∀ {k : K} {s : S3} {u auth : Nat},
  I1 s →
    FreePre k s u auth →
      ∃ g,
        Grounds s Mode.modify u g ∧
          ∀ (j : Nat) (y : Authority),
            s.A[j]? = some y →
              y.active = true → y.origin ≠ none → (∃ l, l ∈ footprint s.P u ∧ l ∈ y.footprint) → RightChain s g j
```

`B2.free_covering_in_chain_reachable`

```lean
@free_covering_in_chain_reachable : ∀ {k : K} {statics : Statics} {s : S3} {u auth : Nat},
  DDSound k →
    StaticsOK statics →
      Reachable k statics s →
        FreePre k s u auth →
          ∃ g,
            Grounds s Mode.modify u g ∧
              ∀ (j : Nat) (y : Authority),
                s.A[j]? = some y →
                  y.active = true → y.origin ≠ none → (∃ l, l ∈ footprint s.P u ∧ l ∈ y.footprint) → RightChain s g j
```

`B2.Lot14.witness_free_stored`

```lean
Lot14.witness_free_stored : Ern.Corpus.Runs Lot14.kB [] Lot14.ptr ∧
  FreeStep Lot14.kB 2 7 (Lot14.st Lot14.ptr) Outcome3.reject ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.ptr ++ [Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.free 2 7]) ∧
      Ern.Corpus.Runs Lot14.kB [] (Lot14.ptr ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7])
```

`B2.Lot14.witness_free_frame`

```lean
Lot14.witness_free_frame : Ern.Corpus.Runs Lot14.kB [] Lot14.fr ∧
  FreeStep Lot14.kB 2 7 (Lot14.st Lot14.fr) Outcome3.reject ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.fr ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7])
```

`B2.Lot14.witness_free_right`

```lean
Lot14.witness_free_right : Ern.Corpus.Runs Lot14.kB [] Lot14.ptrE ∧
  FreePre Lot14.kB (Lot14.st Lot14.ptrE) 2 7 ∧
    HasRight (Lot14.st Lot14.ptrE) Mode.modify 2 ∧
      ∃ g,
        Grounds (Lot14.st Lot14.ptrE) Mode.modify 2 g ∧
          ∀ (j : Nat) (y : Authority),
            (Lot14.st Lot14.ptrE).A[j]? = some y →
              y.active = true →
                y.origin ≠ none →
                  (∃ l, l ∈ footprint (Lot14.st Lot14.ptrE).P 2 ∧ l ∈ y.footprint) →
                    RightChain (Lot14.st Lot14.ptrE) g j
```


#### A152 — racine commune

Source S1 §64, §65, §69.3, §70.3 ; B2.1.3, B2-T21. Attendu : `reject` / `ok` comme écrit ; lemme prouvé. **Obtenu : conforme.** Le lemme `store_anchor` est prouvé, générique, sans prémisse. `witness_depend_root` : après `c0 ++ [depend 4 2]`, `endUse 3` est `reject` et `free 2 7` est `ok` ; jumeau `c0 ++ [endUse 3]`, `ok`. `witness_store_anchor` applique `store_anchor` au `store` de `ptr` : `endUse 5` est `ok` et `endUse 4` est `reject`.

`B2.store_anchor`

```lean
@store_anchor : ∀ {a p : Nat} {s s' : S3},
  StoreStep a p s (Outcome3.ok s') →
    s'.D p = s.D p ++ [a] ∧
      (∀ (q : Nat), q ≠ p → s'.D q = s.D q) ∧
        ∃ y,
          s.A[a]? = some y ∧
            y.origin ≠ none ∧ ∀ (y' : Authority), s'.A[a]? = some y' → y'.origin ≠ none ∧ ∀ (q : Nat), ¬IsRootOf s' q y'
```

`B2.Lot14.witness_depend_root`

```lean
Lot14.witness_depend_root : Ern.Corpus.Runs Lot14.kB [] (Lot14.c0 ++ [Ern.Corpus.Op.depend 4 2]) ∧
  EndUseStep Lot14.kB 3 (Lot14.st (Lot14.c0 ++ [Ern.Corpus.Op.depend 4 2])) Outcome3.reject ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.c0 ++ [Ern.Corpus.Op.endUse 3]) ∧
      Ern.Corpus.Runs Lot14.kB [] (Lot14.c0 ++ [Ern.Corpus.Op.depend 4 2, Ern.Corpus.Op.free 2 7])
```

`B2.Lot14.witness_store_anchor`

```lean
Lot14.witness_store_anchor : StoreStep 3 3 (Lot14.st (Lot14.c0 ++ [Ern.Corpus.Op.derive 2 [4] Mode.observe]))
    (Outcome3.ok (Lot14.nx (Lot14.c0 ++ [Ern.Corpus.Op.derive 2 [4] Mode.observe]) (Ern.Corpus.Op.store 3 3))) ∧
  (Lot14.nx (Lot14.c0 ++ [Ern.Corpus.Op.derive 2 [4] Mode.observe]) (Ern.Corpus.Op.store 3 3)).D 3 =
      (Lot14.st (Lot14.c0 ++ [Ern.Corpus.Op.derive 2 [4] Mode.observe])).D 3 ++ [3] ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.ptr ++ [Ern.Corpus.Op.endUse 5]) ∧
      EndUseStep Lot14.kB 4 (Lot14.st Lot14.ptr) Outcome3.reject
```


#### A153 à A157 — témoins du noyau

Exécutions concrètes, toutes conformes aux verdicts attendus de la demande et de son annexe.

| Énoncé | Source | Témoin | Obtenu |
|---|---|---|---|
| A153, descendant à empreinte vide | S1 §69.2, §70.3 ; B2-T19 | `witness_empty_derived` | dans `em`, `derive 2 [] .observe` est `ok`, `free 2 7` est `reject`, `endUse 3` est `ok` ; dans `em1`, `endUse 0` est `ok` et l'autorité 1 reste active |
| A154, exemption de la chaîne d'exercice | S1 §69.2 ; B2-T20 | `witness_endUse_derived` | dans `md`, `endUse 0` par la dérivée `Modify` 1 est `ok`, et 1 reste active ; dans le jumeau `mdR` (1 libérée d'abord), plus de dérivée active |
| A155 (a) | S1 §43, §65, §69.2, §73 ; B2-T04 | `witness_stored_local` | après `a0`, `read 2 [0]` est `ok`, `endUse 0` est `reject`, `write 0 [0]` est `reject`, `exit` est `ok` |
| A155 (b), (c) | S1 §70.3 ; B2-T34 | `witness_stored_outside` | dans `e0`, `free 3 7` est `reject` ; `endUse 2` puis `free 3 7` est `ok` ; dans `c155`, dérivée d'une place extérieure stockée dans une autre place extérieure, `free 3 7` est `ok` |
| A156, réancrage | S1 §70.3, §73.4 ; B2.8.2, B2-T12 | `witness_stored_chain` | dans `f156`, `free 4 7` est `reject` ; `endUse 3` puis `free 4 7` est `ok` ; dans `g156`, `exit` est `ok`, et l'autorité 5 est active, d'origine 0, détenue par une place |
| A157, frame courante | S1 §43 ; B2.1.2, B2-T16 | `witness_outer_frame` | après un `enter`, `write 0 [0]` est `reject` ; dans la même frame, `ok` |

`B2.Lot14.witness_empty_derived`

```lean
Lot14.witness_empty_derived : Ern.Corpus.Runs Lot14.kB [] Lot14.em ∧
  FreeStep Lot14.kB 2 7 (Lot14.st Lot14.em) Outcome3.reject ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.em ++ [Ern.Corpus.Op.endUse 3]) ∧
      Ern.Corpus.Runs Lot14.kB [] Lot14.em1 ∧ (Lot14.st Lot14.em1).Active 1
```

`B2.Lot14.witness_endUse_derived`

```lean
Lot14.witness_endUse_derived : Ern.Corpus.Runs Lot14.kB [] Lot14.md ∧
  (Lot14.st Lot14.md).Active 1 ∧ Ern.Corpus.Runs Lot14.kB [] Lot14.mdR ∧ ¬(Lot14.st Lot14.mdR).Active 1
```

`B2.Lot14.witness_stored_local`

```lean
Lot14.witness_stored_local : Ern.Corpus.Runs Lot14.kB [] (Lot14.a0 ++ [Ern.Corpus.Op.read 2 [0]]) ∧
  EndUseStep Lot14.kB 0 (Lot14.st Lot14.a0) Outcome3.reject ∧
    Write3Step 0 [0] (Lot14.st Lot14.a0) Outcome3.reject ∧
      Ern.Corpus.Runs Lot14.kB [] (Lot14.a0 ++ [Ern.Corpus.Op.exit])
```

`B2.Lot14.witness_stored_outside`

```lean
Lot14.witness_stored_outside : Ern.Corpus.Runs Lot14.kB [] Lot14.e0 ∧
  FreeStep Lot14.kB 3 7 (Lot14.st Lot14.e0) Outcome3.reject ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.e0 ++ [Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.free 3 7]) ∧
      Ern.Corpus.Runs Lot14.kB [] (Lot14.c155 ++ [Ern.Corpus.Op.free 3 7])
```

`B2.Lot14.witness_stored_chain`

```lean
Lot14.witness_stored_chain : Ern.Corpus.Runs Lot14.kB [] Lot14.f156 ∧
  FreeStep Lot14.kB 4 7 (Lot14.st Lot14.f156) Outcome3.reject ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.f156 ++ [Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.free 4 7]) ∧
      Ern.Corpus.Runs Lot14.kB [] Lot14.g156 ∧
        (Lot14.st Lot14.g156).Active 5 ∧
          OptP (Lot14.st Lot14.g156).A[5]? (fun y => y.origin = some 0 ∧ y.holder.isPlace = true) False
```

`B2.Lot14.witness_outer_frame`

```lean
Lot14.witness_outer_frame : Write3Step 0 [0]
    (Lot14.st [Ern.Corpus.Op.enter [] [Lot14.lf], Ern.Corpus.Op.write 0 [0], Ern.Corpus.Op.enter [] []])
    Outcome3.reject ∧
  Ern.Corpus.Runs Lot14.kB [] [Ern.Corpus.Op.enter [] [Lot14.lf], Ern.Corpus.Op.write 0 [0], Ern.Corpus.Op.write 0 [0]]
```


#### A158 — identités

Source S1 §38, §70, §71 ; B2.2.2, B2-T03. Attendu : prouvé ; témoin comme écrit. **Obtenu : (a) et (b) prouvés tels qu'écrits**, génériques, sans prémisse : `kstep_ids`, `alloc_root_fresh`. **(c) conforme**, exécution concrète : `witness_fresh_ids`. Après `h158`, l'état a quatre places, la place 2 est morte et non utilisable, la place 3 est utilisable, et `read 2 [2]` est `reject`. Le témoin décide ses conjoints. Il n'invoque ni `kstep_ids` ni `alloc_root_fresh`, dont il est une instance (section 10).

`B2.kstep_ids`

```lean
@kstep_ids : ∀ {k : K} {s s' : S3},
  Access.KStep k s s' → s.P.length ≤ s'.P.length ∧ ∀ (q : Nat), q < s.P.length → s.dead q = true → s'.dead q = true
```

`B2.alloc_root_fresh`

```lean
@alloc_root_fresh : ∀ {k : K} {pr ow : Nat} {ls : LocalShape} {s s' : S3},
  AllocStep k pr ow ls s (Outcome3.ok s') →
    OwnedRoot s' s.P.length ∧
      ¬s.P.length < s.P.length ∧ ∀ (r : Nat), s.P.length ≤ r → r < s'.P.length → parentOf s'.P r = none → r = s.P.length
```

`B2.Lot14.witness_fresh_ids`

```lean
Lot14.witness_fresh_ids : Ern.Corpus.Runs Lot14.kB [] Lot14.h158 ∧
  (Lot14.st Lot14.h158).P.length = 4 ∧
    (Lot14.st Lot14.h158).dead 2 = true ∧
      ¬(Lot14.st Lot14.h158).Usable 2 ∧
        (Lot14.st Lot14.h158).Usable 3 ∧ Read3Step 2 [2] (Lot14.st Lot14.h158) Outcome3.reject
```


#### A159 — épinglage

Source S1 §70.4, §74, §75 ; B2-T11. **Obtenu : conforme**, exécution concrète. `witness_pinned` : dans `p159`, `free 2 7` est `reject` ; après `unpin 0`, `ok`.

`B2.Lot14.witness_pinned`

```lean
Lot14.witness_pinned : Ern.Corpus.Runs Lot14.kB [] Lot14.p159 ∧
  FreeStep Lot14.kB 2 7 (Lot14.st Lot14.p159) Outcome3.reject ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.p159 ++ [Ern.Corpus.Op.unpin 0, Ern.Corpus.Op.free 2 7])
```


#### A160 — `Quiescent`

Source S1 §69, §71 ; B2.8.3. Attendus : (a) et (b) à prouver ou réfuter ; (c) réfuté par témoin.

- **(a) prouvé sous prémisses nommées**, générique : `alloc_new_quiescentStrong`. Prémisses : `WF3 s`, `I3 s`, `PinsExisting s` (S1 §74 : toute obligation d'épinglage porte sur une place existante) et l'absence de `k.Pinned` sur les feuilles nouvelles. `reachable_pinsExisting` établit `PinsExisting` sur tout état `Reachable`. Nécessité de la dernière : `necessity_static_pin`. Témoin : `witness_alloc_quiescent`.
- **(b) prouvé sous prémisses nommées**, générique : `endUse_quiescent`. Prémisses : `WF3 s`, `I1 s`, et l'hypothèse de la demande, un droit fondé par une autorité sans origine. Nécessité de celle-ci : `necessity_root_grounding`. Témoin : `witness_endUse_quiescent`.
- **(c) réfuté comme attendu** : `counterexample_quiescentStrong`. Après `em1`, le dernier témoin de A153, la place 0 est `Quiescent` mais pas `QuiescentStrong` : l'autorité 1, d'empreinte vide et de racine dans sa chaîne, reste active.

`B2.alloc_new_quiescentStrong`

```lean
@alloc_new_quiescentStrong : ∀ {k : K} {pr ow : Nat} {ls : LocalShape} {s s' : S3},
  WF3 s →
    I3 s →
      PinsExisting s →
        (∀ (l : Nat), s.P.length ≤ l → l < s.P.length + List.length ls → ¬k.Pinned l) →
          AllocStep k pr ow ls s (Outcome3.ok s') →
            ∀ (q : Nat), s.P.length ≤ q → q < s'.P.length → QuiescentStrong k s' q
```

`B2.endUse_quiescent`

```lean
@endUse_quiescent : ∀ {k : K} {p : Nat} {s s' : S3},
  WF3 s →
    I1 s →
      (∃ g, Grounds s Mode.modify p g ∧ OptP s.A[g]? (fun y => y.origin = none) False) →
        EndUseStep k p s (Outcome3.ok s') → Quiescent k s' p
```

`B2.reachable_pinsExisting`

```lean
@reachable_pinsExisting : ∀ {k : K} {statics : Statics} {s : S3}, Reachable k statics s → PinsExisting s
```

`B2.Lot14.witness_alloc_quiescent`

```lean
Lot14.witness_alloc_quiescent : QuiescentStrong Lot14.kB (Lot14.nx Lot14.pre1 (Ern.Corpus.Op.alloc 0 1 [Lot14.lf])) 2
```

`B2.Lot14.witness_endUse_quiescent`

```lean
Lot14.witness_endUse_quiescent : EndUseStep Lot14.kB 2 (Lot14.st Lot14.u1)
    (Outcome3.ok (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 2))) ∧
  Quiescent Lot14.kB (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 2)) 2
```

`B2.Lot14.counterexample_quiescentStrong`

```lean
Lot14.counterexample_quiescentStrong : Ern.Corpus.Runs Lot14.kB [] Lot14.em1 ∧
  Quiescent Lot14.kB (Lot14.st Lot14.em1) 0 ∧ ¬QuiescentStrong Lot14.kB (Lot14.st Lot14.em1) 0
```

`B2.Lot14.necessity_root_grounding`

```lean
Lot14.necessity_root_grounding : Ern.Corpus.Runs Lot14.kB [] Lot14.md ∧ ¬Quiescent Lot14.kB (Lot14.st Lot14.md) 0
```

`B2.Lot14.necessity_static_pin`

```lean
Lot14.necessity_static_pin : Ern.Corpus.Runs Lot14.kP [] Lot14.u1 ∧
  ¬QuiescentStrong Lot14.kP (Ern.Corpus.final Lot14.kP [] Lot14.u1).kern 2
```

`B2.Lot14.witness_pinsExisting`

```lean
Lot14.witness_pinsExisting : (Lot14.st Lot14.p159).pins ≠ [] ∧ PinsExisting (Lot14.st Lot14.p159)
```


### Lot 15 — clôture d'une unité

Modules `UnitClose`, `UnitCloseWitnesses`.

#### A161 — inventaire des obstacles à O13

Source S1 §70.1 à §70.4. Attendu : huit `reject`, huit jumeaux `ok`. **Obtenu : conforme**, exécutions concrètes. `freeFailing k s u auth` liste les conjoints de `FreePre` qui échouent. `freePre_iff_failing` (générique) établit que `FreePre` tient si et seulement si cette liste est vide. Les huit lignes sont reprises à la section 7. Le conjoint `access` échoue chaque fois que `right` échoue, car il demande une autorité qui fonde le droit (`Grounds`).

`B2.freeFailing`

```lean
def Ern.ControlFlow.B2.freeFailing : (k : K) →
  [DecidablePred k.Pinned] →
    [DecidablePred k.Deallocable] → [(p a : Nat) → Decidable (k.FreeCompat p a)] → S3 → Nat → Nat → List FreeConj :=
fun k [DecidablePred k.Pinned] [DecidablePred k.Deallocable] [(p a : Nat) → Decidable (k.FreeCompat p a)] s p auth =>
  (((((((if OwnedRoot s p then [] else [FreeConj.ownedRoot]) ++
                if k.Deallocable p then [] else [FreeConj.deallocable]) ++
              if k.FreeCompat p auth then [] else [FreeConj.freeCompat]) ++
            if HasRight s Mode.modify p then [] else [FreeConj.right]) ++
          if
              ∃ g,
                g ∈ List.range s.A.length ∧
                  Grounds s Mode.modify p g ∧
                    ∀ (j : Nat), j ∈ List.range s.A.length → RightChain s g j ∨ FreeAccessOK s p j then
            []
          else [FreeConj.access]) ++
        if
            ∀ (a : Nat),
              a ∈ List.range s.A.length →
                ∀ (j : Nat),
                  j ∈ List.range s.A.length →
                    s.Active a → ¬(freeEff s p).Active a → a ∈ s.ancs j → ¬(freeEff s p).Active j then
          []
        else [FreeConj.keptDesc]) ++
      if
          ∀ (q : Nat),
            q ∈ List.range s.P.length → (freeS s p).Usable q → ∀ (x : Nat), x ∈ s.D q → FreeAnchorOK s p x then
        []
      else [FreeConj.anchors]) ++
    if ∀ (l : Nat), l ∈ List.range s.P.length → FreedLeaf s p l → s.pin l = false ∧ ¬k.Pinned l then []
    else [FreeConj.notPinned]
```

`B2.freePre_iff_failing`

```lean
freePre_iff_failing : ∀ (k : K) [inst : DecidablePred k.Pinned] [inst_1 : DecidablePred k.Deallocable]
  [inst_2 : (p a : Nat) → Decidable (k.FreeCompat p a)] (s : S3) (p auth : Nat),
  FreePre k s p auth ↔ freeFailing k s p auth = []
```

`B2.Lot15.obstacle_frame`

```lean
Lot15.obstacle_frame : FreeStep Lot14.kB 2 7 (Lot14.st Lot14.fr) Outcome3.reject ∧
  freeFailing Lot14.kB (Lot14.st Lot14.fr) 2 7 = [FreeConj.right, FreeConj.access] ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.fr ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7])
```

`B2.Lot15.obstacle_part`

```lean
Lot15.obstacle_part : FreeStep Lot14.kB 2 7 (Lot14.st Lot14.ptr) Outcome3.reject ∧
  freeFailing Lot14.kB (Lot14.st Lot14.ptr) 2 7 = [FreeConj.right, FreeConj.access] ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.ptr ++ [Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.free 2 7])
```

`B2.Lot15.obstacle_survivor`

```lean
Lot15.obstacle_survivor : FreeStep Lot14.kB 3 7 (Lot14.st Lot14.e0) Outcome3.reject ∧
  freeFailing Lot14.kB (Lot14.st Lot14.e0) 3 7 = [FreeConj.right, FreeConj.access, FreeConj.anchors] ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.e0 ++ [Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.free 3 7])
```

`B2.Lot15.obstacle_anchor`

```lean
Lot15.obstacle_anchor : Ern.Corpus.Runs Lot14.kB [] Lot15.a4 ∧
  FreeStep Lot14.kB 3 7 (Lot14.st Lot15.a4) Outcome3.reject ∧
    freeFailing Lot14.kB (Lot14.st Lot15.a4) 3 7 = [FreeConj.anchors] ∧
      Ern.Corpus.Runs Lot14.kB [] (Lot15.a4 ++ [Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.free 3 7])
```

`B2.Lot15.obstacle_descendant`

```lean
Lot15.obstacle_descendant : FreeStep Lot14.kB 2 7 (Lot14.st Lot14.em) Outcome3.reject ∧
  freeFailing Lot14.kB (Lot14.st Lot14.em) 2 7 = [FreeConj.keptDesc] ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.em ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧
      FreeStep Lot14.kB 4 7 (Lot14.st Lot14.f156) Outcome3.reject ∧
        freeFailing Lot14.kB (Lot14.st Lot14.f156) 4 7 = [FreeConj.keptDesc] ∧
          Ern.Corpus.Runs Lot14.kB [] (Lot14.f156 ++ [Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.free 4 7])
```

`B2.Lot15.obstacle_pinned`

```lean
Lot15.obstacle_pinned : FreeStep Lot14.kB 2 7 (Lot14.st Lot14.p159) Outcome3.reject ∧
  freeFailing Lot14.kB (Lot14.st Lot14.p159) 2 7 = [FreeConj.notPinned] ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.p159 ++ [Ern.Corpus.Op.unpin 0, Ern.Corpus.Op.free 2 7])
```

`B2.Lot15.obstacle_contract`

```lean
Lot15.obstacle_contract : FreeStep Lot14.kB 2 8 (Lot14.st Lot14.u1) Outcome3.reject ∧
  freeFailing Lot14.kB (Lot14.st Lot14.u1) 2 8 = [FreeConj.freeCompat] ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.u1 ++ [Ern.Corpus.Op.free 2 7]) ∧
      Ern.Corpus.Runs Lot15.kD [] Lot14.u1 ∧
        FreeStep Lot15.kD 2 7 (Ern.Corpus.final Lot15.kD [] Lot14.u1).kern Outcome3.reject ∧
          freeFailing Lot15.kD (Ern.Corpus.final Lot15.kD [] Lot14.u1).kern 2 7 = [FreeConj.deallocable]
```

`B2.Lot15.obstacle_not_root`

```lean
Lot15.obstacle_not_root : FreeStep Lot14.kB 3 7 (Lot14.st Lot14.c0) Outcome3.reject ∧
  freeFailing Lot14.kB (Lot14.st Lot14.c0) 3 7 = [FreeConj.ownedRoot] ∧
    Ern.Corpus.Runs Lot14.kB [] (Lot14.c0 ++ [Ern.Corpus.Op.free 2 7]) ∧
      FreeStep Lot14.kB 2 7 (Lot14.st Lot15.u3) Outcome3.reject ∧
        freeFailing Lot14.kB (Lot14.st Lot15.u3) 2 7 = [FreeConj.ownedRoot] ∧
          Ern.Corpus.Runs Lot14.kB [] (Lot15.u3 ++ [Ern.Corpus.Op.free 3 7])
```


#### A162 — pas de cycle de détention

Source S1 §65.5, §43. Attendu : à prouver ou réfuter ; témoin `reject`. **Obtenu : réfuté**, exécution concrète. `counterexample_holding_cycle` : la suite `cyc = [enter [] [lf, lf], derive 1 [1] .modify, store 2 0, derive 2 [1] .modify, derive 0 [0] .observe, store 4 1]` est entièrement `ok`. Dans l'état atteint, le local 0 détient l'autorité 2, active, qui couvre le local 1, et le local 1 détient l'autorité 4, active, qui couvre le local 0 : `HoldsCover s 0 1` et `HoldsCover s 1 0`, donc `¬ NoHoldingCycle kB []`. Le dernier `store` est légal : il est exercé par l'autorité 3, une dérivée `Modify` de 2 détenue par la frame. Le témoin de la direction est conforme : `witness_holding_direction`. Dans `ptr`, la partie 3 couvre la partie 4 et non l'inverse ; le `store` d'une dérivée sur 3 dans 4 est `reject`, faute de `HasRight … .modify 4`.

`B2.HoldsCover`

```lean
def Ern.ControlFlow.B2.HoldsCover : S3 → Nat → Nat → Prop :=
fun s p q =>
  s.Usable p ∧
    s.Usable q ∧
      ∃ j,
        j ∈ List.range s.A.length ∧
          OptP s.A[j]?
            (fun y => y.active = true ∧ y.holder = Holder.place p ∧ ∃ l, l ∈ footprint s.P q ∧ l ∈ y.footprint) False
```

`B2.NoHoldingCycle`

```lean
def Ern.ControlFlow.B2.NoHoldingCycle : K → Statics → Prop :=
fun k statics => ∀ (s : S3), Reachable k statics s → ∀ (p : Nat), ¬Relation.TransGen (HoldsCover s) p p
```

`B2.Lot15.witness_holding_direction`

```lean
Lot15.witness_holding_direction : HoldsCover (Lot14.st Lot14.ptr) 3 4 ∧
  ¬HoldsCover (Lot14.st Lot14.ptr) 4 3 ∧
    Ern.Corpus.Runs Lot14.kB [] Lot15.hc ∧
      StoreStep 4 4 (Lot14.st Lot15.hc) Outcome3.reject ∧ ¬HasRight (Lot14.st Lot15.hc) Mode.modify 4
```

`B2.Lot15.counterexample_holding_cycle`

```lean
Lot15.counterexample_holding_cycle : Ern.Corpus.Runs Lot14.kB [] Lot15.cyc ∧
  HoldsCover (Lot14.st Lot15.cyc) 0 1 ∧ HoldsCover (Lot14.st Lot15.cyc) 1 0 ∧ ¬NoHoldingCycle Lot14.kB []
```


#### A163 — existence d'un ordre de clôture

Source S1 §62, §69, §70 ; B2.8.1 ; É-2. Attendu : à prouver ou réfuter ; témoin comme écrit. **Obtenu : réfuté**, deux contre-exemples concrets. Le témoin obligatoire est conforme.

- **Témoin obligatoire** `witness_closable` : dans `m163 = [enter [] [lf, lf], write 0 [0], alloc 0 1 [lf], derive 2 [] .observe]`, l'unité 2 satisfait `CloseHyp`. `free 2 7` est `reject`, et `release 3` puis `free 2 7` est `ok` : `Closable kB 2 7` tient par ce `release` (`closing_release`).
- **Contre-exemple sous toute lecture de (H3)** `counterexample_closure_root` : `ceB = m163 ++ [depend 2 3]`. La racine de l'unité, place 2, garde dans `D` l'autorité 3 : empreinte vide, origine la racine, détenue par la frame. `CloseHyp kB s 2 7` tient : (H3) ne porte que sur les places hors de l'unité, et l'ancre est sur l'unité même. `freeFailing` vaut `[keptDesc]` : 3 est un descendant, détenu hors de l'unité, d'une autorité que `free` rend inactive (S1 §70.3). La seule opération de clôture candidate, `release 3`, est `reject` : 3 est l'ancre d'une place utilisable (S1 §62.4). Aucune autre opération de clôture n'existe, l'unité n'ayant pas d'autre place que sa racine (`not_closable`). Donc `¬ Closable` et `¬ ClosureOrderExists kB []`. **Opération manquante : `endUse 2`, la fin d'usage de la racine de l'unité, que E40 exclut (`q ≠ u`).** La suite `ceB ++ [endUse 2, release 3, free 2 7]` est entièrement `ok`.
- **Contre-exemple sous (H3) littérale** `counterexample_closure_outside` : `ceA = [enter [] [lf, lf, lf], write 0 [0], alloc 0 1 [lf], derive 3 [] .observe, depend 2 4]`. Le local 2, hors de l'unité 3, garde l'ancre 4, d'empreinte vide et d'origine la racine de l'unité. (H3) littérale ne la voit pas : 4 ne couvre aucune feuille de l'unité, et elle n'y est pas détenue. `freeFailing` vaut `[keptDesc]`, et `release 4` est `reject`. **Opération manquante : `endUse 2` d'une place hors de l'unité**, qui n'est pas une opération de clôture de E40. La suite `ceA ++ [endUse 2, release 4, free 3 7]` est entièrement `ok`. Ce second contre-exemple disparaît si (H3) s'étend aux chaînes d'origine, comme (H2) ; le premier demeure sous cette lecture.

Une recherche bornée, où (H3) est étendue aux chaînes d'origine et `endUse u` admis comme opération de clôture, n'a trouvé aucun contre-exemple jusqu'à la profondeur 6. Le seul cas candidat se clôt en neuf pas. Ce n'est pas une preuve.

Constat bloquant (section 14) : la conjonction de S1 §62.4 (`release` d'une ancre rejeté) et de S1 §70.3 (descendant gardé, `keptDesc`) peut exiger la fin d'usage de la racine même de l'unité avant O13.

`B2.Lot15.closing_release`

```lean
@Lot15.closing_release : ∀ {s : S3} {u a : Nat},
  OptP s.A[a]? (fun y => y.active = true ∧ y.origin ≠ none) False →
    (∃ b, b ∈ a :: s.ancs a ∧ OptP s.A[b]? (TouchesUnit s u) False) → ClosingOp s u (KernelOp.release a)
```

`B2.Lot15.witness_closable`

```lean
Lot15.witness_closable : Ern.Corpus.Runs Lot14.kB [] Lot15.m163 ∧
  CloseHyp Lot14.kB (Lot14.st Lot15.m163) 2 7 ∧
    FreeStep Lot14.kB 2 7 (Lot14.st Lot15.m163) Outcome3.reject ∧
      Ern.Corpus.Runs Lot14.kB [] (Lot15.m163 ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧
        Closable Lot14.kB 2 7 (Lot14.st Lot15.m163)
```

`B2.Lot15.not_closable`

```lean
@Lot15.not_closable : ∀ {k : K} {s : S3} {u auth : Nat},
  ¬FreePre k s u auth →
    (∀ (a : Nat), a ∈ List.range s.A.length → ¬ReleasePre s a) → unitPlaces s u = [u] → ¬Closable k u auth s
```

`B2.Lot15.counterexample_closure_root`

```lean
Lot15.counterexample_closure_root : Ern.Corpus.Runs Lot14.kB [] Lot15.ceB ∧
  CloseHyp Lot14.kB (Lot14.st Lot15.ceB) 2 7 ∧
    freeFailing Lot14.kB (Lot14.st Lot15.ceB) 2 7 = [FreeConj.keptDesc] ∧
      ReleaseStep 3 (Lot14.st Lot15.ceB) Outcome3.reject ∧
        ¬Closable Lot14.kB 2 7 (Lot14.st Lot15.ceB) ∧
          ¬ClosureOrderExists Lot14.kB [] ∧
            Ern.Corpus.Runs Lot14.kB []
              (Lot15.ceB ++ [Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7])
```

`B2.Lot15.counterexample_closure_outside`

```lean
Lot15.counterexample_closure_outside : Ern.Corpus.Runs Lot14.kB [] Lot15.ceA ∧
  CloseHyp Lot14.kB (Lot14.st Lot15.ceA) 3 7 ∧
    freeFailing Lot14.kB (Lot14.st Lot15.ceA) 3 7 = [FreeConj.keptDesc] ∧
      ReleaseStep 4 (Lot14.st Lot15.ceA) Outcome3.reject ∧
        ¬Closable Lot14.kB 3 7 (Lot14.st Lot15.ceA) ∧
          Ern.Corpus.Runs Lot14.kB []
            (Lot15.ceA ++ [Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.release 4, Ern.Corpus.Op.free 3 7])
```


### Lot 16 — fournisseur et capacité, au grain du noyau

Modules `UnitCapacity`, `UnitHygiene`, `UnitCapacityWitnesses`.

#### A164 — issues sous le contrat de capacité

Source S1 §71 ; B2.1.4, B2-T27. Attendu : prouvé ; `fail` puis `ok`. **Obtenu : prouvé tel qu'écrit**, générique : `capK_allocStatic`, `capK_fail_iff`, `capK_ok_iff`. Témoin `witness_capacity_fail_ok`, qui applique `capK_fail_iff`. Sous la capacité 1, après `w164`, la charge est 1. L'allocation suivante est `fail`, l'état est inchangé, et la même requête après `free` est `ok`.

`B2.capK_allocStatic`

```lean
@capK_allocStatic : ∀ {base : K} {slots : List Nat} {cap : Nat} {s : S3} {pr ow : Nat} {ls : LocalShape},
  AllocStatic (capK base slots cap) s pr ow ls ↔ AllocStatic base s pr ow ls
```

`B2.capK_fail_iff`

```lean
@capK_fail_iff : ∀ {base : K} {slots : List Nat} {cap : Nat} {s : S3} {pr ow : Nat} {ls : LocalShape},
  AllocStep (capK base slots cap) pr ow ls s Outcome3.fail ↔
    AllocStatic base s pr ow ls ∧ cap < load s slots + List.length ls
```

`B2.capK_ok_iff`

```lean
@capK_ok_iff : ∀ {base : K} {slots : List Nat} {cap : Nat} {s s' : S3} {pr ow : Nat} {ls : LocalShape},
  AllocStep (capK base slots cap) pr ow ls s (Outcome3.ok s') ↔
    AllocStatic base s pr ow ls ∧ load s slots + List.length ls ≤ cap ∧ s' = allocEff s ow ls
```

`B2.Lot16.witness_capacity_fail_ok`

```lean
Lot16.witness_capacity_fail_ok : Ern.Corpus.Runs (Lot16.kc 1) [] Lot16.w164 ∧
  load (Ern.Corpus.final (Lot16.kc 1) [] Lot16.w164).kern [1] = 1 ∧
    AllocStep (Lot16.kc 1) 0 1 [Lot14.lf] (Ern.Corpus.final (Lot16.kc 1) [] Lot16.w164).kern Outcome3.fail ∧
      (AllocStatic Lot14.kB (Ern.Corpus.final (Lot16.kc 1) [] Lot16.w164).kern 0 1 [Lot14.lf] ∧
          1 < load (Ern.Corpus.final (Lot16.kc 1) [] Lot16.w164).kern [1] + [Lot14.lf].length) ∧
        Ern.Corpus.next (Lot16.kc 1) (Ern.Corpus.final (Lot16.kc 1) [] Lot16.w164)
              (Ern.Corpus.Op.alloc 0 1 [Lot14.lf]) =
            Ern.Corpus.final (Lot16.kc 1) [] Lot16.w164 ∧
          Ern.Corpus.Runs (Lot16.kc 1) [] (Lot16.w164 ++ [Ern.Corpus.Op.free 2 7, Ern.Corpus.Op.alloc 0 1 [Lot14.lf]])
```


#### A165 — comptabilité

Source S1 §60 à §75 ; B2.1.4, B2-T30. Attendu : prouvé, opération par opération.

- **(a) prouvé sous `WF3 s`**, générique : `alloc_load`. Témoin `witness_alloc_load`.
- **(b) réfuté au sens littéral, puis précisé.** Deux contre-exemples, exécutions concrètes. Dans `counterexample_free_load_slot_in_unit` (logements `[1, 3]`), le logement 3 est une partie de l'unité 2 ; `free 2 7` tue aussi l'unité 4 que possède 3, et la charge passe de 3 à 0, non à `3 − size 2 = 1`. Dans `counterexample_free_load_slot_owned` (logements `[1, 2]`), le logement 2 est lui-même l'unité de 1, et la charge passe de 2 à 0, non à 1. Version prouvée, générique : `free_load`, sous la prémisse « tout logement est sans parent structurel et sans propriétaire place ». `ProviderOK` (`H-slot`) la donne : `noParent`, et `frameOwned`, qui fait du propriétaire la frame courante. `free_not_unit` montre que `u` ne satisfait plus `IsUnit`, sans prémisse. Témoin `witness_free_load`.
- **(c) prouvé sous `WF3 s`**, générique : `hygOp_keeps`, à partir de `ProviderOK` et de `HygOp` seulement, effets indirects compris. La preuve passe par `Calm` (`UnitHygiene`) : `hygOp_calm` montre qu'un pas `ok` hygiénique est calme sur le fournisseur et les logements, opération par opération ; `calm_isUnit`, `calm_size`, `calm_load` et `calm_providerOK` en tirent les conservations. `WF3` sert pour l'enracinement du droit du fournisseur et des logements, les frames du nettoyage, et `partOf` sous `transfer`. Témoin de nécessité, conforme à la demande : `necessity_provider_aggregate`. Fournisseur 1 et logement 2 sont des parties de l'agrégat 0 ; `endUse 0`, qui ne nomme ni l'un ni l'autre, est `ok`, tue l'unité 3 et laisse le fournisseur non `Init`. `ProviderOK` y est faux (`noParent`). Témoin `witness_hygOp_keeps`.

`B2.alloc_load`

```lean
@alloc_load : ∀ {k : K} {slots : List Nat} {pr ow : Nat} {ls : LocalShape} {s s' : S3},
  WF3 s →
    ow ∈ slots →
      AllocStep k pr ow ls s (Outcome3.ok s') →
        IsUnit s' slots s.P.length ∧ load s' slots = load s slots + List.length ls
```

`B2.free_not_unit`

```lean
@free_not_unit : ∀ {k : K} {slots : List Nat} {u auth : Nat} {s s' : S3},
  FreeStep k u auth s (Outcome3.ok s') → ¬IsUnit s' slots u
```

`B2.free_load`

```lean
@free_load : ∀ {k : K} {slots : List Nat} {u auth : Nat} {s s' : S3},
  (∀ (sl : Nat), sl ∈ slots → parentOf s.P sl = none ∧ OptP s.P[sl]? (fun pl => pl.owner.isPlace = false) False) →
    IsUnit s slots u →
      FreeStep k u auth s (Outcome3.ok s') → ¬IsUnit s' slots u ∧ load s' slots = load s slots - size s u
```

`B2.hygOp_calm`

```lean
@hygOp_calm : ∀ {pr : Nat} {slots : List Nat} {s s' : S3} {k : K} {op : KernelOp},
  WF3 s → ProviderOK s pr slots → HygOp slots pr op → KernelOp.Step k op s (Outcome3.ok s') → Calm pr slots s s'
```

`B2.hygOp_keeps`

```lean
@hygOp_keeps : ∀ {pr : Nat} {slots : List Nat} {s s' : S3} {k : K} {op : KernelOp},
  WF3 s →
    ProviderOK s pr slots →
      HygOp slots pr op →
        KernelOp.Step k op s (Outcome3.ok s') →
          (∀ (u : Nat), IsUnit s' slots u ↔ IsUnit s slots u) ∧
            (∀ (u : Nat), size s' u = size s u) ∧ load s' slots = load s slots ∧ ProviderOK s' pr slots
```

`B2.Lot16.witness_alloc_load`

```lean
Lot16.witness_alloc_load : IsUnit (Lot14.st Lot14.u1) [1] 2 ∧
  load (Lot14.st Lot14.u1) [1] = load (Lot14.st Lot14.pre1) [1] + 1 ∧ load (Lot14.st Lot14.pre1) [1] = 0
```

`B2.Lot16.witness_free_load`

```lean
Lot16.witness_free_load : ¬IsUnit (Lot14.nx Lot14.u1 (Ern.Corpus.Op.free 2 7)) [1] 2 ∧
  load (Lot14.nx Lot14.u1 (Ern.Corpus.Op.free 2 7)) [1] = load (Lot14.st Lot14.u1) [1] - size (Lot14.st Lot14.u1) 2 ∧
    load (Lot14.st Lot14.u1) [1] = 1 ∧ size (Lot14.st Lot14.u1) 2 = 1
```

`B2.Lot16.counterexample_free_load_slot_in_unit`

```lean
Lot16.counterexample_free_load_slot_in_unit : Ern.Corpus.Runs Lot14.kB [] Lot16.cb ∧
  IsUnit (Lot14.st Lot16.cb) [1, 3] 2 ∧
    IsUnit (Lot14.st Lot16.cb) [1, 3] 4 ∧
      FreeStep Lot14.kB 2 7 (Lot14.st Lot16.cb) (Outcome3.ok (Lot14.nx Lot16.cb (Ern.Corpus.Op.free 2 7))) ∧
        load (Lot14.st Lot16.cb) [1, 3] = 3 ∧
          size (Lot14.st Lot16.cb) 2 = 2 ∧
            load (Lot14.nx Lot16.cb (Ern.Corpus.Op.free 2 7)) [1, 3] = 0 ∧
              load (Lot14.nx Lot16.cb (Ern.Corpus.Op.free 2 7)) [1, 3] ≠
                  load (Lot14.st Lot16.cb) [1, 3] - size (Lot14.st Lot16.cb) 2 ∧
                parentOf (Lot14.st Lot16.cb).P 3 = some 2
```

`B2.Lot16.counterexample_free_load_slot_owned`

```lean
Lot16.counterexample_free_load_slot_owned : Ern.Corpus.Runs Lot14.kB [] Lot16.cp ∧
  IsUnit (Lot14.st Lot16.cp) [1, 2] 2 ∧
    IsUnit (Lot14.st Lot16.cp) [1, 2] 3 ∧
      FreeStep Lot14.kB 2 7 (Lot14.st Lot16.cp) (Outcome3.ok (Lot14.nx Lot16.cp (Ern.Corpus.Op.free 2 7))) ∧
        load (Lot14.st Lot16.cp) [1, 2] = 2 ∧
          size (Lot14.st Lot16.cp) 2 = 1 ∧
            load (Lot14.nx Lot16.cp (Ern.Corpus.Op.free 2 7)) [1, 2] = 0 ∧ parentOf (Lot14.st Lot16.cp).P 2 = none
```

`B2.Lot16.witness_hygOp_keeps`

```lean
Lot16.witness_hygOp_keeps : ProviderOK (Lot14.st Lot14.c0) 0 [1] ∧
  HygOp [1] 0 (KernelOp.derive 2 [4] Mode.observe) ∧
    IsUnit (Lot14.nx Lot14.c0 (Ern.Corpus.Op.derive 2 [4] Mode.observe)) [1] 2 ∧
      load (Lot14.nx Lot14.c0 (Ern.Corpus.Op.derive 2 [4] Mode.observe)) [1] = 4 ∧
        ProviderOK (Lot14.nx Lot14.c0 (Ern.Corpus.Op.derive 2 [4] Mode.observe)) 0 [1]
```

`B2.Lot16.necessity_provider_aggregate`

```lean
Lot16.necessity_provider_aggregate : Ern.Corpus.Runs Lot14.kB [] Lot16.nc ∧
  ¬ProviderOK (Lot14.st (List.take 2 Lot16.nc)) 1 [2] ∧
    parentOf (Lot14.st (List.take 2 Lot16.nc)).P 1 = some 0 ∧
      parentOf (Lot14.st (List.take 2 Lot16.nc)).P 2 = some 0 ∧
        HygOp [2] 1 (KernelOp.endUse 0) ∧
          EndUseStep Lot14.kB 0 (Lot14.st Lot16.nc) (Outcome3.ok (Lot14.nx Lot16.nc (Ern.Corpus.Op.endUse 0))) ∧
            IsUnit (Lot14.st Lot16.nc) [2] 3 ∧
              ¬IsUnit (Lot14.nx Lot16.nc (Ern.Corpus.Op.endUse 0)) [2] 3 ∧
                load (Lot14.st Lot16.nc) [2] = 1 ∧
                  load (Lot14.nx Lot16.nc (Ern.Corpus.Op.endUse 0)) [2] = 0 ∧
                    (Lot14.st Lot16.nc).I 1 = InitSt.init ∧
                      (Lot14.nx Lot16.nc (Ern.Corpus.Op.endUse 0)).I 1 ≠ InitSt.init
```


#### A166 — limite : mort sans O13

Source S1 §69 ; B2.1.4, B2.1.5, B2-T14. Attendu : témoin ; limite à rapporter. **Obtenu : conforme**, exécution concrète. Dans `witness_death_without_free`, `endUse 1` du logement de `u1` est `ok` : `IsUnit … 2` devient faux, et la charge passe de 1 à 0 sans aucun `free`. `liveUnits` et `load` sont égaux après `endUse 1` et après `free 2 7` : `S3` ne distingue pas les deux morts. Limite rapportée à la section 12.

`B2.Lot16.witness_death_without_free`

```lean
Lot16.witness_death_without_free : EndUseStep Lot14.kB 1 (Lot14.st Lot14.u1)
    (Outcome3.ok (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1))) ∧
  FreeStep Lot14.kB 2 7 (Lot14.st Lot14.u1) (Outcome3.ok (Lot14.nx Lot14.u1 (Ern.Corpus.Op.free 2 7))) ∧
    IsUnit (Lot14.st Lot14.u1) [1] 2 ∧
      ¬IsUnit (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1)) [1] 2 ∧
        load (Lot14.st Lot14.u1) [1] = 1 ∧
          load (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1)) [1] = 0 ∧
            liveUnits (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1)) [1] =
                liveUnits (Lot14.nx Lot14.u1 (Ern.Corpus.Op.free 2 7)) [1] ∧
              load (Lot14.nx Lot14.u1 (Ern.Corpus.Op.endUse 1)) [1] =
                load (Lot14.nx Lot14.u1 (Ern.Corpus.Op.free 2 7)) [1]
```


#### A167 — contrats de désallocation

Source S1 §70.2 ; É-3. Attendu : `reject` ; jumeau `ok`. **Obtenu : conforme.** Générique : `free_never_fails` (aucun `FreeStep` n'a l'issue `fail`). Exécution concrète : `witness_free_reject_not_fail`, qui applique `free_never_fails`. Sous `kD`, la racine 2 n'est pas `Deallocable` et `free 2 7` est `reject`, jamais `fail` ; sous `kB`, `ok`. Habitation : `habitation_hdealloc_capacity`. Le contrat `kH` satisfait `HDealloc kH 7 (2 ≤ ·)` et la relation de E41 avec `[1]` et la capacité 1. Sur la suite `hab`, l'unité 2 est créée puis libérée, puis l'unité 3 l'est à son tour. Pendant que 3 vit, une allocation de plus est `fail`, et à la fin la charge est nulle. Ce que É-3 interdit d'exprimer : section 12.

`B2.free_never_fails`

```lean
@free_never_fails : ∀ {k : K} {p auth : Nat} {s : S3}, ¬FreeStep k p auth s Outcome3.fail
```

`B2.Lot16.witness_free_reject_not_fail`

```lean
Lot16.witness_free_reject_not_fail : Ern.Corpus.Runs Lot15.kD [] Lot14.u1 ∧
  FreeStep Lot15.kD 2 7 (Ern.Corpus.final Lot15.kD [] Lot14.u1).kern Outcome3.reject ∧
    ¬FreeStep Lot15.kD 2 7 (Ern.Corpus.final Lot15.kD [] Lot14.u1).kern Outcome3.fail ∧
      ¬Lot15.kD.Deallocable 2 ∧
        FreeStep Lot14.kB 2 7 (Lot14.st Lot14.u1) (Outcome3.ok (Lot14.nx Lot14.u1 (Ern.Corpus.Op.free 2 7)))
```

`B2.Lot16.habitation_hdealloc_capacity`

```lean
Lot16.habitation_hdealloc_capacity : (HDealloc Lot16.kH 7 fun r => 2 ≤ r) ∧
  (∀ (p : Nat) (ls : LocalShape) (s : S3), Lot16.kH.Satisfiable p ls s ↔ load s [1] + List.length ls ≤ 1) ∧
    Ern.Corpus.Runs Lot16.kH [] Lot16.hab ∧
      IsUnit (Ern.Corpus.final Lot16.kH [] (List.take 3 Lot16.hab)).kern [1] 2 ∧
        IsUnit (Ern.Corpus.final Lot16.kH [] (List.take 5 Lot16.hab)).kern [1] 3 ∧
          load (Ern.Corpus.final Lot16.kH [] Lot16.hab).kern [1] = 0 ∧
            AllocStep Lot16.kH 0 1 [Lot14.lf] (Ern.Corpus.final Lot16.kH [] (List.take 5 Lot16.hab)).kern Outcome3.fail
```


### Lot 17 — machine de contrôle structurée, pour toute interface

Modules `ScopeSyntax`, `ScopeMachine`, `ScopeExit`, `ScopeStep`, `ScopeForms`, `ScopeFrame`, `ScopeExitFacts`, `ScopeActions`, `ScopeRegister`, `ScopeRuns` ; témoins sur l'interface jouet `Toy.TI` (`ScopeToy`, `ScopeWitnesses`). Tous les théorèmes de ce lot sont génériques en l'interface `I` et en `S : ScopeOps I`. Aucun module du lot n'importe la référence (section 9).

#### A168 — formes préservées

Source B2.6.1, B2.7.3. Attendu : prouvé. **Obtenu : prouvé tel qu'écrit.** `Forms P th` étend `wf` et `deferTop` aux états de contrôle (foyer, items, traitements, corps d'actions). `forms_step` le conserve par tout pas, `forms_preserved` par toute exécution de configurations. Depuis le départ de programmes `wf` (`StartsWf`), aucun contexte n'a la tête `unresolved`. `ctl_progress` : sous ces formes, toute tête `ctl` a un pas de contrôle.

`forms_step`

```lean
@forms_step : ∀ {I : OpInterface} {P : SProg I → List Target → Prop},
  ProgPred P →
    ∀ {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}, Forms P th → TStep S c th l th' → Forms P th'
```

`forms_preserved`

```lean
@forms_preserved : ∀ {I : OpInterface} {S : ScopeOps I},
  (∀ {cfg cfg' : SConfig I} {l : StepLabel I},
      SStep S cfg l cfg' → SConfig.AllForms WfP cfg → SConfig.AllForms WfP cfg') ∧
    (∀ {cfg cfg' : SConfig I} {l : StepLabel I},
        SStep S cfg l cfg' → SConfig.AllForms DtP cfg → SConfig.AllForms DtP cfg') ∧
      ∀ {cfg cfg' : SConfig I} {tr : List (StepLabel I × SConfig I)},
        SRun S cfg tr cfg' →
          cfg.StartsWf → ∀ (c : Nat) (th : SThread I), cfg'.thr c = some th → SThread.head S th ≠ SHead.unresolved
```

`head_ne_unresolved`

```lean
@head_ne_unresolved : ∀ {I : OpInterface} {S : ScopeOps I} {th : SThread I},
  Forms WfP th → SThread.head S th ≠ SHead.unresolved
```

`ctl_progress`

```lean
@ctl_progress : ∀ {I : OpInterface} {P : SProg I → List Target → Prop} {S : ScopeOps I} {th : SThread I},
  Forms P th → SThread.head S th = SHead.ctl → ∃ th', th.ctlStep = some th'
```


#### A169 — pas de contrôle

Source B2.8.1 ; B1.3.8. Attendu : prouvé. **Obtenu : prouvé tel qu'écrit** : `sstep_frame`. Un pas de label `l` laisse le contrôle de tout contexte autre que `l.ctx` inchangé, et un pas qui n'est pas une opération laisse l'état de l'interface inchangé.

`sstep_frame`

```lean
@sstep_frame : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg' : SConfig I} {l : StepLabel I},
  SStep S cfg l cfg' → (∀ (d : Nat), d ≠ l.ctx → cfg'.thr d = cfg.thr d) ∧ (¬l.IsOp → cfg'.st = cfg.st)
```


#### A170 — classes, attente, trap

Source B1-D01 ; B2.4.1, B2.7.2 ; B2-T09, B2-T10, B2-T38. Attendu : prouvé ; témoins. Obtenu :

- (a) **prouvé tel qu'écrit** : `trap_global` ;
- (b) **prouvé tel qu'écrit** : `blocked_no_step` ;
- (c) **prouvé tel qu'écrit** : `fail_keeps_kont`, pour toute requête et en particulier pour l'allocation d'un `scope` : la continuation est inchangée et aucune activation n'est empilée ;
- (d) **précisé : prouvé sans `ScopeOps.Regular`** : `free_no_fail`. Un contexte de foyer `ret` n'a aucun pas d'échec. La requête terminale n'est posée que devant `closing (unit r) [] res` avec le foyer `ret`, et sans traitement. La règle d'échec exige un traitement. L'énoncé de la demande en est un cas particulier.

Témoins sur l'interface jouet, exécutions concrètes :

- `witness_blocked_action`, qui applique `blocked_no_step` : la clôture de l'unité s'arrête à son action, jamais activable, et le contexte n'a plus de pas. Jumeau `witness_enabled_twin` : l'action s'exécute, l'unité est libérée, le contexte s'achève.
- `witness_trapping_action`, qui applique `trap_global` : la première action trappe, l'autre ne démarre jamais, et la requête terminale n'est jamais émise.
- `witness_trap_two_contexts`, qui applique `trap_global` : le premier contexte trappe pendant une action différée ; le second, devant une requête activable, ne fait plus de pas. Jumeau `witness_no_trap_two_contexts` : les deux actions s'exécutent, l'unité est libérée et le second contexte avance.

`trap_global`

```lean
@trap_global : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg' : SConfig I} {l : StepLabel I},
  cfg.SomeTrapped → ¬SStep S cfg l cfg'
```

`blocked_no_step`

```lean
@blocked_no_step : ∀ {I : OpInterface} {S : ScopeOps I} {cfg : SConfig I} {c : Nat} {th : SThread I} {r : I.Req}
  {h : Option (SHandler I)},
  cfg.thr c = some th →
    SThread.head S th = SHead.req r h →
      (∀ (o : I.Obs r), I.reject r c o cfg.st ∨ I.notEnabled r c o cfg.st) →
        ∀ {l : StepLabel I} {cfg' : SConfig I}, l.ctx = c → ¬SStep S cfg l cfg'
```

`fail_keeps_kont`

```lean
@fail_keeps_kont : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat} {r : I.Req} {o : I.Obs r}
  {th : SThread I},
  SStep S cfg (StepLabel.fail c r o) cfg' →
    cfg.thr c = some th → ∃ th', cfg'.thr c = some th' ∧ th'.kont = th.kont ∧ cfg'.st = cfg.st
```

`free_no_fail`

```lean
@free_no_fail : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat} {th : SThread I},
  cfg.thr c = some th → th.focus = SFocus.ret → ∀ {r : I.Req} {o : I.Obs r}, ¬SStep S cfg (StepLabel.fail c r o) cfg'
```

`Toy.witness_blocked_action`

```lean
Toy.witness_blocked_action : ∃ tr cfg',
  SRun Toy.tops (Toy.cfg1 Toy.ts0 Toy.pBlocked) tr cfg' ∧
    cfg'.st.log = [Toy.TEv.alloc 0] ∧
      ∀ (l : StepLabel Toy.TI) (cfg'' : SConfig Toy.TI), l.ctx = 0 → ¬SStep Toy.tops cfg' l cfg''
```

`Toy.witness_enabled_twin`

```lean
Toy.witness_enabled_twin : ∃ tr cfg',
  SRun Toy.tops (Toy.cfg1 Toy.ts0 Toy.pEnabled) tr cfg' ∧
    cfg'.st.log = [Toy.TEv.alloc 0, Toy.TEv.act 5, Toy.TEv.free 0] ∧ Toy.finishedHead cfg' 0 = true
```

`Toy.witness_trapping_action`

```lean
Toy.witness_trapping_action : ∃ tr cfg',
  SRun Toy.tops (Toy.cfg1 Toy.ts0 Toy.pTrap) tr cfg' ∧
    cfg'.st.log = [Toy.TEv.alloc 0] ∧
      cfg'.SomeTrapped ∧
        ∀ (tr' : List (StepLabel Toy.TI × SConfig Toy.TI)) (cfg'' : SConfig Toy.TI),
          SRun Toy.tops cfg' tr' cfg'' → tr' = []
```

`Toy.witness_trap_two_contexts`

```lean
Toy.witness_trap_two_contexts : ∃ tr cfg',
  SRun Toy.tops (Toy.cfg2 Toy.pTrap) tr cfg' ∧
    cfg'.st.log = [Toy.TEv.alloc 0] ∧
      Toy.trappedAt cfg' 0 = true ∧
        Toy.enabledHead cfg' 1 = true ∧
          ∀ (tr' : List (StepLabel Toy.TI × SConfig Toy.TI)) (cfg'' : SConfig Toy.TI),
            SRun Toy.tops cfg' tr' cfg'' → tr' = []
```

`Toy.witness_no_trap_two_contexts`

```lean
Toy.witness_no_trap_two_contexts : ∃ tr cfg',
  SRun Toy.tops (Toy.cfg2 Toy.pNoTrap) tr cfg' ∧
    cfg'.st.log = [Toy.TEv.alloc 0, Toy.TEv.act 6, Toy.TEv.act 7, Toy.TEv.free 0, Toy.TEv.act 9] ∧
      Toy.finishedHead cfg' 0 = true ∧ Toy.finishedHead cfg' 1 = true
```


#### A171 — une unité, une requête terminale

Source B2.8.1 étape 4. Attendu : prouvé. **Obtenu : prouvé tel qu'écrit** : `unit_item_removed` (sens direct), `free_removes` (réciproque).

`unit_item_removed`

```lean
@unit_item_removed : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg' : SConfig I} {l : StepLabel I} {c : Nat}
  {th th' : SThread I} {r ι : Nat},
  SStep S cfg l cfg' →
    cfg.thr c = some th →
      cfg'.thr c = some th' →
        (AKind.unit r, ι) ∈ itemsOf th.kont →
          ¬(AKind.unit r, ι) ∈ itemsOf th'.kont →
            (∃ o w, l = StepLabel.op c (S.freeReq r).val o w) ∧
              th.focus = SFocus.ret ∧ ∃ res k, th.kont = SKont.closing (AKind.unit r) [] res ι :: k ∧ th'.kont = k
```

`free_removes`

```lean
@free_removes : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg' : SConfig I} {c : Nat} {th : SThread I} {u : Nat}
  {res : ARes} {ι : Nat} {k : List (SKont I)} {r : I.Req} {o : I.Obs r} {w : Nat},
  SStep S cfg (StepLabel.op c r o w) cfg' →
    cfg.thr c = some th →
      th.focus = SFocus.ret →
        th.kont = SKont.closing (AKind.unit u) [] res ι :: k →
          r = (S.freeReq u).val ∧ ∃ th', cfg'.thr c = some th' ∧ th'.kont = k ∧ th'.focus = res.after
```


#### A172 — chemin de sortie

Source B2.6.1, B2.8.1. Attendu : prouvé ; témoin. **Obtenu : précisé, au sens de la précision de lecture du propriétaire** (A172 se lit comme A173).

- `exit_path` porte sur une exécution `TRun S c th₀ tr th` du contexte `c`, depuis un état de foyer `xfer t cls` qui respecte les formes (`Forms WfP`, `IdsOk`). Elle va jusqu'à un état quelconque, sans atterrissage avant le dernier (`NoneBefore (LandedOn t (kept t th₀.kont)) tr`). Elle établit :
  - (i) `kept t K` est un suffixe de la continuation ;
  - (ii) la suite des items de `exitItems t K` déjà retirés, `removals`, est un préfixe `pre` de cette liste, du haut vers le bas. Ces items ne figurent plus dans la continuation, et ceux du reste `rem` y figurent tous ;
  - (iii) les items au-dessus, `J`, ont des identités au moins égales à `th₀.fresh` et ne sont pas des items de sortie : ce sont les activations empilées par des corps d'actions.
  - Si `rem = []`, l'état est l'atterrissage `Landed t K`. Une exécution qui attend ou trappe en cours de sortie n'établit que le préfixe.
- `exit_path_run` relève l'énoncé aux exécutions de configurations, quel que soit l'entrelacement, par `srun_thr`.
- `labeledRemovals_label` établit que chaque retrait d'un item `unit r` est l'opération de `c` sur `freeReq r` ; la suite des racines retirées est donc un préfixe de `unitsOf (exitItems t K)`.
- La variante d'achèvement normal, réduite à un item, est `completion_path` / `completion_path_run` (section A173).

Témoin obligatoire `witness_exit_path`, exécution concrète. Le programme `pExit` a trois unités à quitter, dont la plus extérieure a une action qui crée et libère une unité `V`. L'exécution atteint le foyer `xfer (named 0) normal` où `Forms WfP` et `IdsOk` tiennent, établis par `allForms_run`, `forms_start`, `idsOk_trun` et `srun_thr` : les hypothèses de `exit_path` sont habitées. `unitsOf (exitItems …) = [2, 1, 0]`, et le journal complet est `alloc 0, alloc 1, alloc 2, free 2, free 1, alloc 3, free 3, free 0` : `U3`, `U2`, `V`, `U1`. Le témoin n'invoque pas `exit_path` lui-même ; il en établit les hypothèses et décide l'ordre des libérations (section 10).

`exitPath_of_forms`

```lean
@exitPath_of_forms : ∀ {I : OpInterface} {t : Target} (K : List (SKont I)),
  KOk WfP K → ¬LoopHead K → t ∈ kscope K → ∃ P, ExitPath t K P (kept t K)
```

`exit_path`

```lean
@exit_path : ∀ {I : OpInterface} {S : ScopeOps I} {c : Nat} {th₀ th : SThread I} {tr : List (StepLabel I × SThread I)}
  {t : Target} {cls : ExitClass},
  th₀.focus = SFocus.xfer t cls →
    Forms WfP th₀ →
      IdsOk th₀ →
        TRun S c th₀ tr th →
          NoneBefore (LandedOn t (kept t th₀.kont)) tr →
            (∃ L, th.kont = L ++ kept t th₀.kont) ∧
              ∃ pre rem,
                exitItems t th₀.kont = pre ++ rem ∧
                  removals (exitItems t th₀.kont) th₀ tr = pre ∧
                    (∀ (x : AKind × Nat), x ∈ pre → ¬x ∈ itemsOf th.kont) ∧
                      (∀ (x : AKind × Nat), x ∈ rem → x ∈ itemsOf th.kont) ∧
                        ((∃ J Rest,
                            th.kont = J ++ Rest ++ kept t th₀.kont ∧
                              (∀ (i : Nat), i ∈ itemIds J → th₀.fresh ≤ i) ∧
                                (∀ (x : AKind × Nat), x ∈ itemsOf J → ¬x ∈ exitItems t th₀.kont) ∧ itemsOf Rest = rem) ∨
                          rem = [] ∧ Landed t th₀.kont th)
```

`exit_path_run`

```lean
@exit_path_run : ∀ {I : OpInterface} {S : ScopeOps I} {c : Nat} {cfg₀ cfg cfg' : SConfig I}
  {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {t : Target} {cls : ExitClass},
  cfg₀.StartsWf →
    SRun S cfg₀ tr₀ cfg →
      cfg.thr c = some th₀ →
        th₀.focus = SFocus.xfer t cls →
          SRun S cfg tr cfg' →
            NoneBefore (fun cfg => ∃ th, cfg.thr c = some th ∧ LandedOn t (kept t th₀.kont) th) tr →
              ∃ trc th,
                cfg'.thr c = some th ∧
                  TRun S c th₀ trc th ∧
                    List.map (fun x => x.fst) trc = List.filter (fun l => l.ctx == c) (List.map (fun x => x.fst) tr) ∧
                      (∃ L, th.kont = L ++ kept t th₀.kont) ∧
                        ∃ pre rem,
                          exitItems t th₀.kont = pre ++ rem ∧
                            List.map (fun x => x.snd) (labeledRemovals (exitItems t th₀.kont) th₀ trc) = pre ∧
                              (∀ (p : StepLabel I × AKind × Nat),
                                  p ∈ labeledRemovals (exitItems t th₀.kont) th₀ trc →
                                    ∀ (r : Nat),
                                      p.snd.fst = AKind.unit r → ∃ o w, p.fst = StepLabel.op c (S.freeReq r).val o w) ∧
                                (∀ (x : AKind × Nat), x ∈ pre → ¬x ∈ itemsOf th.kont) ∧
                                  (∀ (x : AKind × Nat), x ∈ rem → x ∈ itemsOf th.kont) ∧
                                    ((∃ J Rest,
                                        th.kont = J ++ Rest ++ kept t th₀.kont ∧
                                          (∀ (i : Nat), i ∈ itemIds J → th₀.fresh ≤ i) ∧
                                            (∀ (x : AKind × Nat), x ∈ itemsOf J → ¬x ∈ exitItems t th₀.kont) ∧
                                              itemsOf Rest = rem) ∨
                                      rem = [] ∧ Landed t th₀.kont th)
```

`labeledRemovals_label`

```lean
@labeledRemovals_label : ∀ {I : OpInterface} {S : ScopeOps I} {c : Nat} {X : List (AKind × Nat)} {th th' : SThread I}
  {tr : List (StepLabel I × SThread I)},
  TRun S c th tr th' →
    ∀ (p : StepLabel I × AKind × Nat),
      p ∈ labeledRemovals X th tr →
        ∀ (r : Nat), p.snd.fst = AKind.unit r → ∃ o w, p.fst = StepLabel.op c (S.freeReq r).val o w
```

`Toy.witness_exit_path`

```lean
Toy.witness_exit_path : (∃ tr cfg' th,
    SRun Toy.tops (Toy.cfg1 Toy.ts0 Toy.pExit) tr cfg' ∧
      cfg'.thr 0 = some th ∧
        th.focus = SFocus.xfer (Target.named 0) ExitClass.normal ∧
          Forms WfP th ∧ IdsOk th ∧ unitsOf (exitItems (Target.named 0) th.kont) = [2, 1, 0]) ∧
  ∃ tr cfg',
    SRun Toy.tops (Toy.cfg1 Toy.ts0 Toy.pExit) tr cfg' ∧
      Toy.finishedHead cfg' 0 = true ∧
        cfg'.st.log =
          [Toy.TEv.alloc 0, Toy.TEv.alloc 1, Toy.TEv.alloc 2, Toy.TEv.free 2, Toy.TEv.free 1, Toy.TEv.alloc 3,
            Toy.TEv.free 3, Toy.TEv.free 0]
```


#### A173 — ordre et filtre des actions

Source B2.7.2 ; B2-T05, B2-T06, B2-T24. Attendu : prouvé. **Obtenu : prouvé tel qu'écrit** : `actions_order`. Depuis l'état où l'item d'identité `ι` est `closing kd (selectActs cls acts) res ι`, la suite des corps démarrés pour `ι` concaténée au reste vaut `selectActs cls acts` tant que l'item est présent, et lui est égale une fois l'item retiré. Aucune action n'est démarrée deux fois ni hors de la sélection. `actions_order_run` le relève aux configurations. `completion_path` donne l'achèvement normal d'un item `act` réduit à cet item.

`actions_order`

```lean
@actions_order : ∀ {I : OpInterface} {S : ScopeOps I} {c ι : Nat} {kd : AKind} {res : ARes} {B J : List (SKont I)}
  {cls : ExitClass} {acts : List (DeferFilter × SProg I)} {th₀ th : SThread I} {tr : List (StepLabel I × SThread I)},
  IdsOk th₀ →
    th₀.kont = J ++ SKont.closing kd (selectActs cls acts) res ι :: B →
      TRun S c th₀ tr th →
        (∃ J' rest,
            th.kont = J' ++ SKont.closing kd rest res ι :: B ∧ startedOn ι th₀ tr ++ rest = selectActs cls acts) ∨
          ¬ι ∈ itemIds th.kont ∧ startedOn ι th₀ tr = selectActs cls acts
```

`actions_order_run`

```lean
@actions_order_run : ∀ {I : OpInterface} {S : ScopeOps I} {c ι : Nat} {cfg₀ cfg cfg' : SConfig I}
  {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {kd : AKind} {res : ARes} {B J : List (SKont I)}
  {cls : ExitClass} {acts : List (DeferFilter × SProg I)},
  cfg₀.StartsWf →
    SRun S cfg₀ tr₀ cfg →
      cfg.thr c = some th₀ →
        th₀.kont = J ++ SKont.closing kd (selectActs cls acts) res ι :: B →
          SRun S cfg tr cfg' →
            ∃ trc th,
              cfg'.thr c = some th ∧
                TRun S c th₀ trc th ∧
                  List.map (fun x => x.fst) trc = List.filter (fun l => l.ctx == c) (List.map (fun x => x.fst) tr) ∧
                    ((∃ J' rest,
                        th.kont = J' ++ SKont.closing kd rest res ι :: B ∧
                          startedOn ι th₀ trc ++ rest = selectActs cls acts) ∨
                      ¬ι ∈ itemIds th.kont ∧ startedOn ι th₀ trc = selectActs cls acts)
```

`completion_path`

```lean
@completion_path : ∀ {I : OpInterface} {S : ScopeOps I} {c ι : Nat} {kd : AKind} {acts : List (DeferFilter × SProg I)}
  {bd : SProg I} {k : List (SKont I)} {th₀ th₁ th : SThread I} {l : StepLabel I} {tr : List (StepLabel I × SThread I)},
  th₀.focus = SFocus.ret →
    th₀.kont = SKont.act kd acts ι bd :: k →
      IdsOk th₀ →
        TStep S c th₀ l th₁ →
          TRun S c th₁ tr th →
            NoneBefore (fun th => ¬ι ∈ itemIds th.kont) tr →
              th₁.kont = SKont.closing kd (selectActs ExitClass.normal acts) ARes.done ι :: k ∧
                ((∃ J rest,
                    th.kont = J ++ SKont.closing kd rest ARes.done ι :: k ∧
                      ∀ (i : Nat), i ∈ itemIds J → th₀.fresh ≤ i) ∨
                  CompLanded kd ι k th)
```

`completion_path_run`

```lean
@completion_path_run : ∀ {I : OpInterface} {S : ScopeOps I} {c ι : Nat} {cfg₀ cfg cfg' : SConfig I}
  {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {kd : AKind} {acts : List (DeferFilter × SProg I)}
  {bd : SProg I} {k : List (SKont I)},
  cfg₀.StartsWf →
    SRun S cfg₀ tr₀ cfg →
      cfg.thr c = some th₀ →
        th₀.focus = SFocus.ret →
          th₀.kont = SKont.act kd acts ι bd :: k →
            SRun S cfg tr cfg' →
              NoneBefore (fun cfg => ∃ th, cfg.thr c = some th ∧ ¬ι ∈ itemIds th.kont) tr →
                ∃ trc th,
                  cfg'.thr c = some th ∧
                    TRun S c th₀ trc th ∧
                      List.map (fun x => x.fst) trc = List.filter (fun l => l.ctx == c) (List.map (fun x => x.fst) tr) ∧
                        (∀ (p : StepLabel I × AKind × Nat),
                            p ∈ labeledRemovals [(kd, ι)] th₀ trc →
                              ∀ (r : Nat),
                                p.snd.fst = AKind.unit r → ∃ o w, p.fst = StepLabel.op c (S.freeReq r).val o w) ∧
                          (trc = [] ∨
                            ∃ l th₁ trc',
                              trc = (l, th₁) :: trc' ∧
                                th₁.kont = SKont.closing kd (selectActs ExitClass.normal acts) ARes.done ι :: k ∧
                                  ((∃ J rest,
                                      th.kont = J ++ SKont.closing kd rest ARes.done ι :: k ∧
                                        ∀ (i : Nat), i ∈ itemIds J → th₀.fresh ≤ i) ∨
                                    CompLanded kd ι k th))
```


#### A174 — enregistrement

Source B2.7.1, B2.7.3 (B2-H13). Attendu : prouvé ; témoins. **Obtenu : précisé : prouvé sous `deferTop` seul**, sans `wf` (élargissement) : `registration`. (a) Pour tout item `act kd acts id bd` atteint, `acts.reverse` est un préfixe de `bd.topDefers`. (b) `register` ne modifie que le premier item `act` sous des items `seq` : aucun item `closing` n'est modifié. L'invariant est `RegM` (`regTh_step`).

Témoins, exécutions concrètes :

- `witness_skipped_site` : un site après un transfert n'est ni enregistré ni exécuté ;
- `witness_nested_loops` : chaque itération repart de la liste vide et exécute ses propres actions ;
- `witness_mixed_filters` : sur une sortie `normal`, les actions 3 puis 1 ; sur une sortie `error`, 3, 2, 1.

`witness_programs_wf` établit que les programmes des témoins sont `wf` et `deferTop`. Ces témoins n'invoquent pas `registration` (section 10).

`regTh_step`

```lean
@regTh_step : ∀ {I : OpInterface} {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I},
  Forms DtP th → RegTh th → TStep S c th l th' → RegTh th'
```

`registration`

```lean
@registration : ∀ {I : OpInterface} {S : ScopeOps I} {cfg cfg' : SConfig I} {tr : List (StepLabel I × SConfig I)},
  SRun S cfg tr cfg' →
    (∀ (c : Nat) (th : SThread I), cfg.thr c = some th → ∃ p, p.deferTop = true ∧ th = SThread.start p) →
      (∀ (c : Nat) (th : SThread I),
          cfg'.thr c = some th →
            ∀ (kd : AKind) (acts : List (DeferFilter × SProg I)) (id : Nat) (bd : SProg I),
              SKont.act kd acts id bd ∈ th.kont → acts.reverse <+: bd.topDefers) ∧
        ∀ {fa : DeferFilter × SProg I} {k k' : List (SKont I)},
          register fa k = some k' →
            ∃ pre kd acts id bd post,
              (∀ (x : SKont I), x ∈ pre → x.IsSeq) ∧
                k = pre ++ SKont.act kd acts id bd :: post ∧ k' = pre ++ SKont.act kd (fa :: acts) id bd :: post
```

`Toy.witness_skipped_site`

```lean
Toy.witness_skipped_site : ∃ tr cfg',
  SRun Toy.tops (Toy.cfg1 Toy.ts0 Toy.pSkip) tr cfg' ∧ Toy.finishedHead cfg' 0 = true ∧ cfg'.st.log = [Toy.TEv.act 1]
```

`Toy.witness_mixed_filters`

```lean
Toy.witness_mixed_filters : (∃ tr cfg',
    SRun Toy.tops (Toy.cfg1 Toy.ts0 (Toy.pMixed ExitClass.normal)) tr cfg' ∧
      Toy.finishedHead cfg' 0 = true ∧ cfg'.st.log = [Toy.TEv.alloc 0, Toy.TEv.act 3, Toy.TEv.act 1, Toy.TEv.free 0]) ∧
  ∃ tr cfg',
    SRun Toy.tops (Toy.cfg1 Toy.ts0 (Toy.pMixed ExitClass.error)) tr cfg' ∧
      Toy.finishedHead cfg' 0 = true ∧
        cfg'.st.log = [Toy.TEv.alloc 0, Toy.TEv.act 3, Toy.TEv.act 2, Toy.TEv.act 1, Toy.TEv.free 0]
```

`Toy.witness_nested_loops`

```lean
Toy.witness_nested_loops : ∃ tr cfg',
  SRun Toy.tops (Toy.cfg1 Toy.ts0 Toy.pNested) tr cfg' ∧
    Toy.finishedHead cfg' 0 = true ∧
      cfg'.st.log =
        [Toy.TEv.alloc 0, Toy.TEv.free 0, Toy.TEv.act 200, Toy.TEv.alloc 1, Toy.TEv.free 1, Toy.TEv.act 200,
          Toy.TEv.alloc 2, Toy.TEv.free 2, Toy.TEv.act 200, Toy.TEv.alloc 3, Toy.TEv.free 3, Toy.TEv.act 200,
          Toy.TEv.alloc 4, Toy.TEv.free 4, Toy.TEv.act 100, Toy.TEv.alloc 5, Toy.TEv.free 5, Toy.TEv.act 200,
          Toy.TEv.alloc 6, Toy.TEv.free 6, Toy.TEv.act 100]
```

`Toy.witness_programs_wf`

```lean
Toy.witness_programs_wf : Toy.pBlocked.wf [] = true ∧
  Toy.pEnabled.wf [] = true ∧
    Toy.pTrap.wf [] = true ∧
      Toy.pNoTrap.wf [] = true ∧
        Toy.pExit.wf [] = true ∧
          Toy.pSkip.wf [] = true ∧
            (Toy.pMixed ExitClass.normal).wf [] = true ∧
              (Toy.pMixed ExitClass.error).wf [] = true ∧
                Toy.pNested.wf [] = true ∧
                  Toy.pBlocked.deferTop = true ∧
                    Toy.pEnabled.deferTop = true ∧
                      Toy.pTrap.deferTop = true ∧
                        Toy.pNoTrap.deferTop = true ∧
                          Toy.pExit.deferTop = true ∧
                            Toy.pSkip.deferTop = true ∧
                              (Toy.pMixed ExitClass.normal).deferTop = true ∧
                                (Toy.pMixed ExitClass.error).deferTop = true ∧ Toy.pNested.deferTop = true
```


#### A175 — itérations

Source B2.5.1 ; B2-T07. Attendu : prouvé. **Obtenu : prouvé tel qu'écrit** : `iterations`, `loop_entry`, `loop_step`, `iterations_run`. Juste après le pas qui lance une itération, la continuation est `act iter [] f b :: loop b :: K₀`, et aucune identité créée pendant une itération antérieure n'y figure.

`loop_entry`

```lean
@loop_entry : ∀ {I : OpInterface} {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I} {b : SProg I},
  th.focus = SFocus.run b.loop →
    TStep S c th l th' →
      th'.focus = SFocus.run b ∧
        th'.kont = SKont.act AKind.iter [] th.fresh b :: SKont.loop b :: th.kont ∧ LoopAt b th.kont th.fresh th'
```

`loop_step`

```lean
@loop_step : ∀ {I : OpInterface} {S : ScopeOps I} {c : Nat} {b : SProg I} {K₀ : List (SKont I)} {f₀ : Nat}
  {th th' : SThread I} {l : StepLabel I} {J : List (SKont I)} {R : SKont I} {id : Nat},
  th.kont = J ++ R :: SKont.loop b :: K₀ →
    R.idOf = some (AKind.iter, id) →
      (∀ (i : Nat), i ∈ itemIds J → f₀ ≤ i) →
        f₀ ≤ th.fresh →
          TStep S c th l th' →
            (∃ J' R',
                th'.kont = J' ++ R' :: SKont.loop b :: K₀ ∧
                  R'.idOf = some (AKind.iter, id) ∧ ∀ (i : Nat), i ∈ itemIds J' → f₀ ≤ i) ∨
              th'.focus = SFocus.run b ∧ th'.kont = SKont.act AKind.iter [] th.fresh b :: SKont.loop b :: K₀ ∨
                th'.kont = K₀
```

`iterations`

```lean
@iterations : ∀ {I : OpInterface} {S : ScopeOps I} {c : Nat} {b : SProg I} {th₀ th₁ th : SThread I} {l : StepLabel I}
  {tr : List (StepLabel I × SThread I)},
  th₀.focus = SFocus.run b.loop →
    IdsOk th₀ →
      TStep S c th₀ l th₁ →
        TRun S c th₁ tr th →
          NoneBefore (fun th => th.kont = th₀.kont) tr →
            th₁.focus = SFocus.run b ∧
              th₁.kont = SKont.act AKind.iter [] th₀.fresh b :: SKont.loop b :: th₀.kont ∧
                (LoopAt b th₀.kont th₀.fresh th ∨ th.kont = th₀.kont) ∧
                  ∀ {l' : StepLabel I} {th' : SThread I},
                    TStep S c th l' th' →
                      LoopAt b th₀.kont th₀.fresh th →
                        LoopAt b th₀.kont th₀.fresh th' ∨
                          th'.kont = th₀.kont ∨
                            th'.focus = SFocus.run b ∧
                              th'.kont = SKont.act AKind.iter [] th.fresh b :: SKont.loop b :: th₀.kont ∧
                                ∀ (x : StepLabel I × SThread I),
                                  x ∈ (l, th₁) :: tr →
                                    ∀ (i : Nat), i ∈ itemIds x.snd.kont → ¬i ∈ itemIds th₀.kont → ¬i ∈ itemIds th'.kont
```

`iterations_run`

```lean
@iterations_run : ∀ {I : OpInterface} {S : ScopeOps I} {c : Nat} {cfg₀ cfg cfg' : SConfig I}
  {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {b : SProg I},
  cfg₀.StartsWf →
    SRun S cfg₀ tr₀ cfg →
      cfg.thr c = some th₀ →
        th₀.focus = SFocus.run b.loop →
          SRun S cfg tr cfg' →
            NoneBefore (fun cfg => ∃ th, cfg.thr c = some th ∧ th.kont = th₀.kont) tr →
              ∃ trc th,
                cfg'.thr c = some th ∧
                  TRun S c th₀ trc th ∧
                    List.map (fun x => x.fst) trc = List.filter (fun l => l.ctx == c) (List.map (fun x => x.fst) tr) ∧
                      (trc = [] ∨
                        ∃ l th₁ trc',
                          trc = (l, th₁) :: trc' ∧
                            th₁.focus = SFocus.run b ∧
                              th₁.kont = SKont.act AKind.iter [] th₀.fresh b :: SKont.loop b :: th₀.kont ∧
                                (LoopAt b th₀.kont th₀.fresh th ∨ th.kont = th₀.kont) ∧
                                  ∀ {l' : StepLabel I} {th' : SThread I},
                                    TStep S c th l' th' →
                                      LoopAt b th₀.kont th₀.fresh th →
                                        LoopAt b th₀.kont th₀.fresh th' ∨
                                          th'.kont = th₀.kont ∨
                                            th'.focus = SFocus.run b ∧
                                              th'.kont =
                                                  SKont.act AKind.iter [] th.fresh b :: SKont.loop b :: th₀.kont ∧
                                                ∀ (x : StepLabel I × SThread I),
                                                  x ∈ (l, th₁) :: trc' →
                                                    ∀ (i : Nat),
                                                      i ∈ itemIds x.snd.kont →
                                                        ¬i ∈ itemIds th₀.kont → ¬i ∈ itemIds th'.kont)
```


### Lot 18 — instance de référence

Modules `ScopeRef`, `ScopeRefKernel`, `ScopeRefInv`, `ScopeRefClose`, `ScopeCap`, `ScopeRefCap`, `ScopeExec`, `ScopeRefWitnesses`. Les hypothèses communes de A177, A178 et A180 sont écrites en entier dans chaque énoncé : `H-solo`, `ProviderOK` au départ, `Hyg`, aucune place `IsUnit` au départ. Deux prémisses nommées s'ajoutent, `DDSound ks.toK` et `KInvCA cfg₀.st.1` : elles portent l'invariant de la référence le long de l'exécution (`lstep_kInvCA`). `wf` ne sert à aucune de ces preuves et en est retiré ; `deferTop` ne sert qu'à A180.

`ScopeExec` est un exécuteur décidable de la machine structurée (`sstepX`, `srunX`, avec `sstepX_sound` et `srunX_sound`). Les témoins du lot l'emploient sur la référence par `refIExecB`, et `refRej?` y décide le rejet de `read`, `write`, `free`, `endUse`, `transfer` et `store` (`refRej?_sound`).

#### A176 — classes de l'instance

Source S1 §58, §70, §71 ; C2. Attendu : prouvé. Obtenu :

- (a) **prouvé tel qu'écrit** : `free_noFail` ;
- (b) **prouvé tel qu'écrit** : `alloc_fail_iff` ;
- (c) **précisé : prouvé sans la forme « racine en tête »** : `alloc_newRoot`, pour toute forme `shape`.

`free_noFail`

```lean
@free_noFail : ∀ {ks : KShared} {L : MutexLayout} (auth : Nat), (refOps ks L auth).Regular
```

`alloc_fail_iff`

```lean
@alloc_fail_iff : ∀ {ks : KShared} {L : MutexLayout} {pr ow c : Nat} {ls : LocalShape}
  {o : RefObs (RefReq.kernel (KernelOp.alloc pr ow ls))} {st : RefState},
  (refInterface ks L).fail (RefReq.kernel (KernelOp.alloc pr ow ls)) c o st ↔
    AllocStatic ks.toK (st.fst.view c) pr ow ls ∧ ¬ks.Satisfiable pr ls (st.fst.view c)
```

`alloc_newRoot`

```lean
@alloc_newRoot : ∀ {ks : KShared} {L : MutexLayout} (auth : Nat) {pr sl c : Nat} {shape : LocalShape}
  {o : RefObs (RefReq.kernel (KernelOp.alloc pr sl shape))} {st st' : RefState},
  (refInterface ks L).step (RefReq.kernel (KernelOp.alloc pr sl shape)) c o st st' →
    OwnedRoot (st'.fst.view c) ((refOps ks L auth).newRoot (RefReq.kernel (KernelOp.alloc pr sl shape)) st) ∧
      OptP (st'.fst.view c).P[(refOps ks L auth).newRoot (RefReq.kernel (KernelOp.alloc pr sl shape)) st]?
          (fun pl => pl.owner = Holder.place sl) False ∧
        ¬(refOps ks L auth).newRoot (RefReq.kernel (KernelOp.alloc pr sl shape)) st < st.fst.P.length
```


#### A177 — cohérence contrôle–stockage

Source B2.1.1, B2.1.4, B2.2.2 (B2-H01) ; B2-T16. Attendu : prouvé. **Obtenu : prouvé, précisé** (sans `wf` ni `deferTop`, sous `DDSound` et `KInvCA`) : `coherence`. À toute configuration atteinte : `UnitsLive`, `UnitsExact`, la pile de `c` inchangée, `ProviderOK`. L'invariant est `RefInv` (`refInv_start`, `refInv_step`, `refInv_run`). Les unités le long d'un pas sont suivies par `tstep_kunits`, et le noyau par `alloc_units`, `free_units`, `alloc_providerOK`, `free_providerOK`, `providerOK_keep` et `hygC_calm` (`ScopeRefKernel`).

`coherence`

```lean
@coherence : ∀ {ks : KShared} {L : MutexLayout} (auth : Nat) {slots : List Nat} {pr c : Nat}
  {p : SProg (refInterface ks L)} {cfg₀ cfg : SConfig (refInterface ks L)}
  {tr : List (StepLabel (refInterface ks L) × SConfig (refInterface ks L))},
  DDSound ks.toK →
    KInvCA cfg₀.st.fst →
      cfg₀.thr c = some (SThread.start p) →
        Hyg slots pr p →
          ProviderOK (cfg₀.st.fst.view c) pr slots →
            (∀ (u : Nat), ¬IsUnit (cfg₀.st.fst.view c) slots u) →
              SRun (refOps ks L auth) cfg₀ tr cfg →
                (∀ (x : StepLabel (refInterface ks L) × SConfig (refInterface ks L)), x ∈ tr → x.fst.ctx = c) →
                  UnitsLive slots cfg c ∧
                    UnitsExact slots cfg c ∧
                      cfg.st.fst.stk c = cfg₀.st.fst.stk c ∧ ProviderOK (cfg.st.fst.view c) pr slots
```


#### A178 — fin de stockage par O13 seulement

Source B2.1.5, B2.8.3 (`StorageEnded`). Attendu : prouvé. **Obtenu : prouvé, précisé** comme A177 : `storage_end`.

`storage_end`

```lean
@storage_end : ∀ {ks : KShared} {L : MutexLayout} (auth : Nat) {slots : List Nat} {pr c : Nat}
  {p : SProg (refInterface ks L)} {cfg₀ cfg cfg' : SConfig (refInterface ks L)}
  {tr : List (StepLabel (refInterface ks L) × SConfig (refInterface ks L))} {l : StepLabel (refInterface ks L)},
  DDSound ks.toK →
    KInvCA cfg₀.st.fst →
      cfg₀.thr c = some (SThread.start p) →
        Hyg slots pr p →
          ProviderOK (cfg₀.st.fst.view c) pr slots →
            (∀ (u : Nat), ¬IsUnit (cfg₀.st.fst.view c) slots u) →
              SRun (refOps ks L auth) cfg₀ tr cfg →
                (∀ (x : StepLabel (refInterface ks L) × SConfig (refInterface ks L)), x ∈ tr → x.fst.ctx = c) →
                  SStep (refOps ks L auth) cfg l cfg' →
                    l.ctx = c →
                      ∀ {u : Nat},
                        IsUnit (cfg.st.fst.view c) slots u →
                          ¬IsUnit (cfg'.st.fst.view c) slots u →
                            ∃ th o w res ι k,
                              cfg.thr c = some th ∧
                                l = StepLabel.op c (RefReq.kernel (KernelOp.free u auth)) o w ∧
                                  th.focus = SFocus.ret ∧ th.kont = SKont.closing (AKind.unit u) [] res ι :: k
```


#### A179 — postcondition de clôture

Source S1 §70 effet, §57 ; B2.8.3 (B2-H20). Attendu : prouvé. `close_post`, sans autre hypothèse que le pas, donne `ClosePost` :

- **(a), (b), (c) prouvés tels qu'écrits** ;
- **(d) précisé** : `KInv (st.1.view c) → KInv (st'.1.view c)` par `free_preserves`, le théorème de préservation de la référence, avec `KInv = WF3 ∧ Inv3 ∧ AnchorOrderHeld ∧ NoOrphan` ; et `DDSound → KInvCA st.1 → KInvCA st'.1` par `lstep_kInvCA` ;
- **(e) prouvé en partie** : dans `st'`, `transfer` vers ou depuis une place de l'unité, `store` dans une telle place et `endUse` d'une telle place sont `reject` pour tout contexte et toute observation.

**Non prouvé** : (e) pour `read` et `write` d'une feuille de l'unité, et pour `free` d'une place de l'unité, dans `st'` ; et (e) pour les six requêtes dans tout état ultérieur. L'énoncé complet est posé tel quel, `DeadUnitRejects ks L` (une définition `Prop`, sans preuve). Obstacle : la monotonie de la mort des places de l'unité et de l'inactivité des autorités qui les couvrent, le long de toute étiquette `LStep` de la référence, y compris `spawn`, `terminate`, les transferts entre contextes et les requêtes de la bibliothèque. Un lemme par étiquette serait nécessaire. `kstep_ids` (A158) le donne pour la mort au grain de `S3`, mais pas pour les vues par contexte ni pour l'inactivité. Avec A171 et A173 : au retrait de l'item, sa liste d'actions est vide (`free_removes` n'est pris que devant `closing (unit r) [] res`).

C'est la projection de `ScopeClosed` sur le fragment, obtenue et non supposée. `LifetimeOrdered` n'en fait pas partie.

`ClosePost`

```lean
def Ern.ControlFlow.ClosePost : KShared → MutexLayout → Nat → Nat → RefState → RefState → Prop :=
fun ks L r c st st' =>
  (∀ (q : Nat), q ∈ unitPlaces (st.fst.view c) r → (st'.fst.view c).dead q = true ∧ ¬(st'.fst.view c).Usable q) ∧
    (∀ (j : Nat) (y : Authority),
        (st'.fst.view c).A[j]? = some y →
          ((∃ l, l ∈ y.footprint ∧ l ∈ B2.unitLeaves (st.fst.view c) r) ∨
              ∃ q, q ∈ unitPlaces (st.fst.view c) r ∧ y.holder = Holder.place q) →
            y.active = false) ∧
      (∀ (q : Nat),
          (st'.fst.view c).Usable q →
            ∀ (x : Nat),
              x ∈ (st'.fst.view c).D q →
                ∀ (y : Authority),
                  (st'.fst.view c).A[x]? = some y →
                    (∀ (l : Nat), l ∈ y.footprint → ¬l ∈ unitPlaces (st.fst.view c) r) ∧
                      ∀ (q' : Nat), q' ∈ unitPlaces (st.fst.view c) r → y.holder ≠ Holder.place q') ∧
        (KInv (st.fst.view c) → KInv (st'.fst.view c)) ∧
          (DDSound ks.toK → KInvCA st.fst → KInvCA st'.fst) ∧
            ∀ (d q : Nat),
              q ∈ unitPlaces (st.fst.view c) r →
                (∀ (src : Nat) (o' : RefObs (RefReq.kernel (KernelOp.transfer src q))),
                    (refInterface ks L).reject (RefReq.kernel (KernelOp.transfer src q)) d o' st') ∧
                  (∀ (dst : Nat) (o' : RefObs (RefReq.kernel (KernelOp.transfer q dst))),
                      (refInterface ks L).reject (RefReq.kernel (KernelOp.transfer q dst)) d o' st') ∧
                    (∀ (a : Nat) (o' : RefObs (RefReq.kernel (KernelOp.store a q))),
                        (refInterface ks L).reject (RefReq.kernel (KernelOp.store a q)) d o' st') ∧
                      ∀ (o' : RefObs (RefReq.kernel (KernelOp.endUse q))),
                        (refInterface ks L).reject (RefReq.kernel (KernelOp.endUse q)) d o' st'
```

`close_post`

```lean
@close_post : ∀ {ks : KShared} {L : MutexLayout} {r auth c : Nat} {o : RefObs (RefReq.kernel (KernelOp.free r auth))}
  {st st' : RefState},
  (refInterface ks L).step (RefReq.kernel (KernelOp.free r auth)) c o st st' → ClosePost ks L r c st st'
```

`DeadUnitRejects`

```lean
def Ern.ControlFlow.DeadUnitRejects : KShared → MutexLayout → Prop :=
fun ks L =>
  ∀ (r auth c : Nat) (o : RefObs (RefReq.kernel (KernelOp.free r auth))) (st st' st'' : RefState),
    (refInterface ks L).step (RefReq.kernel (KernelOp.free r auth)) c o st st' →
      RefAfter ks L st' st'' →
        ∀ (d : Nat),
          (∀ (l : Nat),
              l ∈ B2.unitLeaves (st.fst.view c) r →
                ∀ (a : Nat) (ls : List Nat),
                  l ∈ ls →
                    (∀ (o' : (refInterface ks L).Obs (RefReq.kernel (KernelOp.read a ls))),
                        (refInterface ks L).reject (RefReq.kernel (KernelOp.read a ls)) d o' st'') ∧
                      ∀ (o' : (refInterface ks L).Obs (RefReq.kernel (KernelOp.write a ls))),
                        (refInterface ks L).reject (RefReq.kernel (KernelOp.write a ls)) d o' st'') ∧
            ∀ (q : Nat),
              q ∈ unitPlaces (st.fst.view c) r →
                (∀ (src : Nat) (o' : (refInterface ks L).Obs (RefReq.kernel (KernelOp.transfer src q))),
                    (refInterface ks L).reject (RefReq.kernel (KernelOp.transfer src q)) d o' st'') ∧
                  (∀ (dst : Nat) (o' : (refInterface ks L).Obs (RefReq.kernel (KernelOp.transfer q dst))),
                      (refInterface ks L).reject (RefReq.kernel (KernelOp.transfer q dst)) d o' st'') ∧
                    (∀ (a : Nat) (o' : (refInterface ks L).Obs (RefReq.kernel (KernelOp.store a q))),
                        (refInterface ks L).reject (RefReq.kernel (KernelOp.store a q)) d o' st'') ∧
                      (∀ (o' : (refInterface ks L).Obs (RefReq.kernel (KernelOp.endUse q))),
                          (refInterface ks L).reject (RefReq.kernel (KernelOp.endUse q)) d o' st'') ∧
                        ∀ (au : Nat) (o' : (refInterface ks L).Obs (RefReq.kernel (KernelOp.free q au))),
                          (refInterface ks L).reject (RefReq.kernel (KernelOp.free q au)) d o' st''
```


#### A180 — capacité

Source B2.1.4 (B2-H14) ; B2-T27, B2-T30. Attendu : prouvé ; jumeau `fail`. **Obtenu : prouvé, précisé** (sans `wf`, sous `deferTop`, `DDSound`, `KInvCA`) : `capacity`. L'invariant est le mien, générique sur toute interface (`ScopeCap`) :

- `KCap` sur une continuation et `FCap` sur un état de contrôle bornent par `cap` la somme de `load` et de la demande `apeak` de tout ce qui reste à exécuter : foyer, suites en attente, corps de boucle, actions enregistrées et restantes, avec les unités ouvertes sous elles ;
- `cap_ctl`, `cap_fail`, `cap_scope` et `cap_free` le conservent ; `refCap_step` et `refCap_run` le portent sur la référence, avec `load_usum` et `alloc_sizes` ;
- `cap_head` en tire, devant l'allocation d'une portée, que sa taille tient sous `cap` au-dessus de la charge.

Ce n'est pas une prémisse : l'énoncé ne suppose que `apeak p ≤ cap` au départ.

Témoin obligatoire, programme `nestedDefer` : une action différée enregistre elle-même une action qui contient une portée de taille 2, et la demande est 2.

- `witness_capacity_below` : sous la capacité 1, l'allocation de l'action intérieure est `fail`, son traitement s'applique, aucune unité n'est créée et le contexte s'achève ;
- `witness_capacity_at` : sous la capacité 2, toutes les prémisses sont déchargées, et `capacity` et `coherence` sont appliqués à la configuration atteinte devant l'allocation intérieure. `K.Satisfiable` tient, la classe `fail` est exclue, puis l'exécution s'achève.

`KCap`

```lean
def Ern.ControlFlow.KCap : {I : OpInterface} → (I.Req → Nat) → (Nat → Nat) → Nat → List (SKont I) → Prop :=
fun {I} us sz cap x => List.brecOn x (KCap._f us sz cap)
```

`FCap`

```lean
def Ern.ControlFlow.FCap : {I : OpInterface} → (I.Req → Nat) → (Nat → Nat) → Nat → SThread I → Prop :=
fun {I} us sz cap th =>
  KCap us sz cap th.kont ∧
    match th.focus with
    | SFocus.run p => usum sz th.kont + SProg.apeak us p ≤ cap
    | x => True
```

`capacity`

```lean
capacity : ∀ (auth : Nat) {base : KShared} {L : MutexLayout} {slots : List Nat} {pr c cap : Nat}
  {p : SProg (refInterface (capKS base slots cap) L)} {cfg₀ cfg : SConfig (refInterface (capKS base slots cap) L)}
  {tr : List (StepLabel (refInterface (capKS base slots cap) L) × SConfig (refInterface (capKS base slots cap) L))},
  DDSound base.toK →
    KInvCA cfg₀.st.fst →
      cfg₀.thr c = some (SThread.start p) →
        p.deferTop = true →
          Hyg slots pr p →
            ProviderOK (cfg₀.st.fst.view c) pr slots →
              (∀ (u : Nat), ¬IsUnit (cfg₀.st.fst.view c) slots u) →
                SProg.apeak refUsize p ≤ cap →
                  SRun (refOps (capKS base slots cap) L auth) cfg₀ tr cfg →
                    (∀
                        (x :
                          StepLabel (refInterface (capKS base slots cap) L) ×
                            SConfig (refInterface (capKS base slots cap) L)),
                        x ∈ tr → x.fst.ctx = c) →
                      ∀ {th : SThread (refInterface (capKS base slots cap) L)},
                        cfg.thr c = some th →
                          ∀ {a : ReqOf (refInterface (capKS base slots cap) L) ReqKind.plain} {x : Nat}
                            {h : SHandler (refInterface (capKS base slots cap) L)}
                            {b : SProg (refInterface (capKS base slots cap) L)},
                            th.focus = SFocus.run (SProg.scope a x h b) →
                              (∀ (pr' sl : Nat) (shape : LocalShape),
                                  a.val = RefReq.kernel (KernelOp.alloc pr' sl shape) →
                                    (capKS base slots cap).Satisfiable pr' shape (cfg.st.fst.view c)) ∧
                                ∀ (o : (refInterface (capKS base slots cap) L).Obs a.val),
                                  ¬(refInterface (capKS base slots cap) L).fail a.val c o cfg.st
```

`ScopeRefW.witness_capacity_below`

```lean
ScopeRefW.witness_capacity_below : ∃ tr cfg,
  SRun (ScopeRefW.ops (ScopeRefW.KC 1)) (ScopeRefW.init (ScopeRefW.KC 1) (ScopeRefW.nestedDefer (ScopeRefW.KC 1))) tr
      cfg ∧
    ScopeRefW.okReqs (ScopeRefW.KC 1) tr = [] ∧
      ScopeRefW.failReqs (ScopeRefW.KC 1) tr = [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u2)] ∧
        ScopeRefW.isFinished (ScopeRefW.KC 1) cfg = true
```

`ScopeRefW.witness_capacity_at`

```lean
ScopeRefW.witness_capacity_at : (∃ tr cfg,
    SRun (ScopeRefW.ops (ScopeRefW.KC 2)) (ScopeRefW.init (ScopeRefW.KC 2) (ScopeRefW.nestedDefer (ScopeRefW.KC 2))) tr
        cfg ∧
      (∀ (x : StepLabel (ScopeRefW.RI (ScopeRefW.KC 2)) × SConfig (ScopeRefW.RI (ScopeRefW.KC 2))),
          x ∈ tr → x.fst.ctx = 0) ∧
        ScopeRefW.scopeHead (ScopeRefW.KC 2) (RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u2)) cfg = true ∧
          (ScopeRefW.KC 2).Satisfiable 0 ScopeRefW.u2 (cfg.st.fst.view 0) ∧
            ¬refFail (ScopeRefW.KC 2) (RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u2)) 0 cfg.st ∧
              UnitsLive [1] cfg 0 ∧ UnitsExact [1] cfg 0) ∧
  ∃ tr cfg,
    SRun (ScopeRefW.ops (ScopeRefW.KC 2)) (ScopeRefW.init (ScopeRefW.KC 2) (ScopeRefW.nestedDefer (ScopeRefW.KC 2))) tr
        cfg ∧
      ScopeRefW.okReqs (ScopeRefW.KC 2) tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u2), RefReq.kernel (KernelOp.free 4 0)] ∧
        ScopeRefW.failReqs (ScopeRefW.KC 2) tr = [] ∧ ScopeRefW.isFinished (ScopeRefW.KC 2) cfg = true
```


#### A181 — témoins d'exécution

Source S1 §66, §69, §70 ; B2.4, B2.5, B2.7 ; B2-T07, T17, T25, T33, T37, T38 ; CF-T05, CF-T06, CF-T16. Attendu : comme écrit. **Obtenu : conforme**, exécutions concrètes de la machine structurée sur la référence, sous le contrat `KF` (et `KC n` pour la capacité). Chaque témoin calcule son exécution par `srunX` et la relève par `srunX_sound`. Les rejets sont établis pour toute observation par `refRej?_sound`, et l'absence de pas par `blocked_no_step`.

| N° | Témoin | Obtenu | Jumeau |
|---|---|---|---|
| (1) | `witness_siblings`, `witness_siblings_close` | sous la capacité d'une unité d'une place, deux portées sœurs : allocations `ok`, racines 4 et 5 distinctes, `free 4` avant `alloc` de 5 ; `close_post` donne la mort de la première | deux portées imbriquées : l'allocation intérieure est `fail`, son traitement s'applique, seule l'extérieure est libérée |
| (2) | `witness_loop` | deux itérations, racines fraîches 4 puis 5 ; sur `xfer next`, l'action enregistrée s'exécute, puis le `free` de l'unité, avant l'allocation suivante | `xfer brk` à la première itération : une allocation, son action, son `free`, la boucle se termine |
| (3) | `witness_cond` | l'unité est libérée avant la branche dont le corps lit une partie : la lecture est `reject`, le contexte n'a plus de pas | la portée enclôt la branche : lecture `ok`, puis `free`, le contexte s'achève |
| (4) | `witness_empty` | la requête terminale d'une unité jamais initialisée est émise, `ok` ; la feuille reste `Uninit` | sous la capacité 0 : allocation `fail`, traitement appliqué, aucun `free` émis |
| (5) | `witness_carried` | un chemin saute l'écriture puis lit : `reject` | le chemin écrit : lecture `ok`, la boucle se termine, l'unité est libérée |
| (6) | `witness_deferRead` | `defer` lisant `x`, corps qui transfère `x` : la lecture de l'action est `reject` | `errdefer` non sélectionné sur sortie `normal` (achèvement) ; sélectionné sur sortie `error`, sa lecture est `reject` |
| (7) | `witness_storedOut` | dérivée d'une partie stockée dans une place extérieure : à la sortie, `free` est `reject`, ni `fail` ni trap | une action termine d'abord la place dépendante : `free` `ok`, achèvement |
| (8) | `witness_innerPtr` | pointeur d'une partie vers une autre : `free` est `reject` | `defer` de `endUse` du détenteur : `free` `ok`, achèvement |
| (9) | `witness_trap` | sous la capacité d'une unité, l'allocation de l'action est `fail` de traitement `trap` : plus aucun pas d'aucun contexte, la requête terminale n'est jamais émise, et par `coherence` l'unité reste `IsUnit` | sous la capacité 2, l'action s'achève, ses unités sont libérées |
| (10) | `witness_brk` | branche `xfer brk` : la boucle se clôt, une seule activation de corps est créée | branche `skip` : une seconde activation de corps est créée |

`witness_close` applique en plus `coherence`, `close_post` et `storage_end` à la requête terminale du programme `condInside`.

`ScopeRefW.witness_siblings`

```lean
ScopeRefW.witness_siblings : (∃ tr cfg,
    SRun (ScopeRefW.ops (ScopeRefW.KC 1)) (ScopeRefW.init (ScopeRefW.KC 1) (ScopeRefW.siblings (ScopeRefW.KC 1))) tr
        cfg ∧
      ScopeRefW.okReqs (ScopeRefW.KC 1) tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1), RefReq.kernel (KernelOp.free 4 0),
            RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1), RefReq.kernel (KernelOp.free 5 0)] ∧
        ScopeRefW.failReqs (ScopeRefW.KC 1) tr = [] ∧ ScopeRefW.isFinished (ScopeRefW.KC 1) cfg = true) ∧
  ∃ tr cfg,
    SRun (ScopeRefW.ops (ScopeRefW.KC 1)) (ScopeRefW.init (ScopeRefW.KC 1) (ScopeRefW.nested (ScopeRefW.KC 1))) tr cfg ∧
      ScopeRefW.okReqs (ScopeRefW.KC 1) tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1), RefReq.kernel (KernelOp.free 4 0)] ∧
        ScopeRefW.failReqs (ScopeRefW.KC 1) tr = [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1)] ∧
          ScopeRefW.isFinished (ScopeRefW.KC 1) cfg = true
```

`ScopeRefW.witness_siblings_close`

```lean
ScopeRefW.witness_siblings_close : ∃ tr cfg l cfg' tr' cfg'',
  SRun (ScopeRefW.ops (ScopeRefW.KC 1)) (ScopeRefW.init (ScopeRefW.KC 1) (ScopeRefW.siblings (ScopeRefW.KC 1))) tr cfg ∧
    SStep (ScopeRefW.ops (ScopeRefW.KC 1)) cfg l cfg' ∧
      SRun (ScopeRefW.ops (ScopeRefW.KC 1)) cfg' tr' cfg'' ∧
        ScopeRefW.labOp (ScopeRefW.KC 1) l = some (0, RefReq.kernel (KernelOp.free 4 0)) ∧
          (∀ (q : Nat),
              q ∈ unitPlaces (cfg.st.fst.view 0) 4 →
                (cfg'.st.fst.view 0).dead q = true ∧ ¬(cfg'.st.fst.view 0).Usable q) ∧
            ScopeRefW.okReqs (ScopeRefW.KC 1) tr' =
                [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1), RefReq.kernel (KernelOp.free 5 0)] ∧
              ScopeRefW.failReqs (ScopeRefW.KC 1) tr' = []
```

`ScopeRefW.witness_loop`

```lean
ScopeRefW.witness_loop : (∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.loopScope 5)) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1), RefReq.kernel (KernelOp.read 2 [2]),
            RefReq.kernel (KernelOp.free 4 0), RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1),
            RefReq.kernel (KernelOp.read 2 [2]), RefReq.kernel (KernelOp.free 5 0)] ∧
        ScopeRefW.isFinished ScopeRefW.KF cfg = true) ∧
  ∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.loopScope 4)) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1), RefReq.kernel (KernelOp.read 2 [2]),
            RefReq.kernel (KernelOp.free 4 0)] ∧
        ScopeRefW.isFinished ScopeRefW.KF cfg = true
```

`ScopeRefW.witness_cond`

```lean
ScopeRefW.witness_cond : (∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF ScopeRefW.condAfter) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u2), RefReq.kernel (KernelOp.write 4 [5]),
            RefReq.kernel (KernelOp.free 4 0)] ∧
        ScopeRefW.headReq ScopeRefW.KF cfg = some (RefReq.kernel (KernelOp.read 4 [5])) ∧
          (∀ (o : (ScopeRefW.RI ScopeRefW.KF).Obs (RefReq.kernel (KernelOp.read 4 [5]))),
              (ScopeRefW.RI ScopeRefW.KF).reject (RefReq.kernel (KernelOp.read 4 [5])) 0 o cfg.st) ∧
            ∀ {l : StepLabel (ScopeRefW.RI ScopeRefW.KF)} {cfg' : SConfig (ScopeRefW.RI ScopeRefW.KF)},
              l.ctx = 0 → ¬SStep (ScopeRefW.ops ScopeRefW.KF) cfg l cfg') ∧
  ∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF ScopeRefW.condInside) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u2), RefReq.kernel (KernelOp.write 4 [5]),
            RefReq.kernel (KernelOp.read 4 [5]), RefReq.kernel (KernelOp.free 4 0)] ∧
        ScopeRefW.isFinished ScopeRefW.KF cfg = true
```

`ScopeRefW.witness_close`

```lean
ScopeRefW.witness_close : ∃ tr cfg l cfg',
  SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF ScopeRefW.condInside) tr cfg ∧
    SStep (ScopeRefW.ops ScopeRefW.KF) cfg l cfg' ∧
      ScopeRefW.labOp ScopeRefW.KF l = some (0, RefReq.kernel (KernelOp.free 4 0)) ∧
        IsUnit (cfg.st.fst.view 0) [1] 4 ∧
          ¬IsUnit (cfg'.st.fst.view 0) [1] 4 ∧
            (∃ th o w res ι k,
                cfg.thr 0 = some th ∧
                  l = StepLabel.op 0 (RefReq.kernel (KernelOp.free 4 0)) o w ∧
                    th.focus = SFocus.ret ∧ th.kont = SKont.closing (AKind.unit 4) [] res ι :: k) ∧
              (∀ (q : Nat),
                  q ∈ unitPlaces (cfg.st.fst.view 0) 4 →
                    (cfg'.st.fst.view 0).dead q = true ∧ ¬(cfg'.st.fst.view 0).Usable q) ∧
                KInvCA cfg'.st.fst
```

`ScopeRefW.witness_empty`

```lean
ScopeRefW.witness_empty : (∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.emptyScope ScopeRefW.KF)) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1), RefReq.kernel (KernelOp.free 4 0)] ∧
        cfg.st.fst.I 4 = InitSt.uninit ∧ ScopeRefW.isFinished ScopeRefW.KF cfg = true) ∧
  ∃ tr cfg,
    SRun (ScopeRefW.ops (ScopeRefW.KC 0)) (ScopeRefW.init (ScopeRefW.KC 0) (ScopeRefW.emptyScope (ScopeRefW.KC 0))) tr
        cfg ∧
      ScopeRefW.okReqs (ScopeRefW.KC 0) tr = [] ∧
        ScopeRefW.failReqs (ScopeRefW.KC 0) tr = [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1)] ∧
          ScopeRefW.isFinished (ScopeRefW.KC 0) cfg = true
```

`ScopeRefW.witness_carried`

```lean
ScopeRefW.witness_carried : (∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.carried false)) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr = [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1)] ∧
        ScopeRefW.headReq ScopeRefW.KF cfg = some (RefReq.kernel (KernelOp.read 4 [4])) ∧
          (∀ (o : (ScopeRefW.RI ScopeRefW.KF).Obs (RefReq.kernel (KernelOp.read 4 [4]))),
              (ScopeRefW.RI ScopeRefW.KF).reject (RefReq.kernel (KernelOp.read 4 [4])) 0 o cfg.st) ∧
            ∀ {l : StepLabel (ScopeRefW.RI ScopeRefW.KF)} {cfg' : SConfig (ScopeRefW.RI ScopeRefW.KF)},
              l.ctx = 0 → ¬SStep (ScopeRefW.ops ScopeRefW.KF) cfg l cfg') ∧
  ∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.carried true)) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1), RefReq.kernel (KernelOp.write 4 [4]),
            RefReq.kernel (KernelOp.read 4 [4]), RefReq.kernel (KernelOp.free 4 0)] ∧
        ScopeRefW.isFinished ScopeRefW.KF cfg = true
```

`ScopeRefW.witness_deferRead`

```lean
ScopeRefW.witness_deferRead : (∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.deferRead DeferFilter.always false)) tr
        cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr = [RefReq.kernel (KernelOp.transfer 2 3)] ∧
        ScopeRefW.headReq ScopeRefW.KF cfg = some (RefReq.kernel (KernelOp.read 2 [2])) ∧
          (∀ (o : (ScopeRefW.RI ScopeRefW.KF).Obs (RefReq.kernel (KernelOp.read 2 [2]))),
              (ScopeRefW.RI ScopeRefW.KF).reject (RefReq.kernel (KernelOp.read 2 [2])) 0 o cfg.st) ∧
            ∀ {l : StepLabel (ScopeRefW.RI ScopeRefW.KF)} {cfg' : SConfig (ScopeRefW.RI ScopeRefW.KF)},
              l.ctx = 0 → ¬SStep (ScopeRefW.ops ScopeRefW.KF) cfg l cfg') ∧
  (∃ tr cfg,
      SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.deferRead DeferFilter.onError false)) tr
          cfg ∧
        ScopeRefW.okReqs ScopeRefW.KF tr = [RefReq.kernel (KernelOp.transfer 2 3)] ∧
          ScopeRefW.isFinished ScopeRefW.KF cfg = true) ∧
    ∃ tr cfg,
      SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.deferRead DeferFilter.onError true)) tr
          cfg ∧
        ScopeRefW.okReqs ScopeRefW.KF tr = [RefReq.kernel (KernelOp.transfer 2 3)] ∧
          ScopeRefW.headReq ScopeRefW.KF cfg = some (RefReq.kernel (KernelOp.read 2 [2])) ∧
            ∀ (o : (ScopeRefW.RI ScopeRefW.KF).Obs (RefReq.kernel (KernelOp.read 2 [2]))),
              (ScopeRefW.RI ScopeRefW.KF).reject (RefReq.kernel (KernelOp.read 2 [2])) 0 o cfg.st
```

`ScopeRefW.witness_storedOut`

```lean
ScopeRefW.witness_storedOut : (∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.storedOut false)) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u2), RefReq.kernel (KernelOp.derive 4 [5] Mode.observe),
            RefReq.kernel (KernelOp.store 5 2)] ∧
        ScopeRefW.failReqs ScopeRefW.KF tr = [] ∧
          ScopeRefW.isTrapped ScopeRefW.KF cfg = false ∧
            ScopeRefW.headReq ScopeRefW.KF cfg = some (RefReq.kernel (KernelOp.free 4 0)) ∧
              (∀ (o : (ScopeRefW.RI ScopeRefW.KF).Obs (RefReq.kernel (KernelOp.free 4 0))),
                  (ScopeRefW.RI ScopeRefW.KF).reject (RefReq.kernel (KernelOp.free 4 0)) 0 o cfg.st) ∧
                ∀ {l : StepLabel (ScopeRefW.RI ScopeRefW.KF)} {cfg' : SConfig (ScopeRefW.RI ScopeRefW.KF)},
                  l.ctx = 0 → ¬SStep (ScopeRefW.ops ScopeRefW.KF) cfg l cfg') ∧
  ∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.storedOut true)) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u2), RefReq.kernel (KernelOp.derive 4 [5] Mode.observe),
            RefReq.kernel (KernelOp.store 5 2), RefReq.kernel (KernelOp.endUse 2), RefReq.kernel (KernelOp.free 4 0)] ∧
        ScopeRefW.isFinished ScopeRefW.KF cfg = true
```

`ScopeRefW.witness_innerPtr`

```lean
ScopeRefW.witness_innerPtr : (∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.innerPtr false)) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u3), RefReq.kernel (KernelOp.derive 4 [6] Mode.observe),
            RefReq.kernel (KernelOp.store 5 5)] ∧
        ScopeRefW.headReq ScopeRefW.KF cfg = some (RefReq.kernel (KernelOp.free 4 0)) ∧
          (∀ (o : (ScopeRefW.RI ScopeRefW.KF).Obs (RefReq.kernel (KernelOp.free 4 0))),
              (ScopeRefW.RI ScopeRefW.KF).reject (RefReq.kernel (KernelOp.free 4 0)) 0 o cfg.st) ∧
            ∀ {l : StepLabel (ScopeRefW.RI ScopeRefW.KF)} {cfg' : SConfig (ScopeRefW.RI ScopeRefW.KF)},
              l.ctx = 0 → ¬SStep (ScopeRefW.ops ScopeRefW.KF) cfg l cfg') ∧
  ∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.innerPtr true)) tr cfg ∧
      ScopeRefW.okReqs ScopeRefW.KF tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u3), RefReq.kernel (KernelOp.derive 4 [6] Mode.observe),
            RefReq.kernel (KernelOp.store 5 5), RefReq.kernel (KernelOp.endUse 5), RefReq.kernel (KernelOp.free 4 0)] ∧
        ScopeRefW.isFinished ScopeRefW.KF cfg = true
```

`ScopeRefW.witness_trap`

```lean
ScopeRefW.witness_trap : (∃ tr cfg,
    SRun (ScopeRefW.ops (ScopeRefW.KC 1)) (ScopeRefW.init (ScopeRefW.KC 1) (ScopeRefW.trapAct (ScopeRefW.KC 1))) tr
        cfg ∧
      ScopeRefW.okReqs (ScopeRefW.KC 1) tr = [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1)] ∧
        ScopeRefW.failReqs (ScopeRefW.KC 1) tr = [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1)] ∧
          IsUnit (cfg.st.fst.view 0) [1] 4 ∧
            ∀ {l : StepLabel (ScopeRefW.RI (ScopeRefW.KC 1))} {cfg' : SConfig (ScopeRefW.RI (ScopeRefW.KC 1))},
              ¬SStep (ScopeRefW.ops (ScopeRefW.KC 1)) cfg l cfg') ∧
  ∃ tr cfg,
    SRun (ScopeRefW.ops (ScopeRefW.KC 2)) (ScopeRefW.init (ScopeRefW.KC 2) (ScopeRefW.trapAct (ScopeRefW.KC 2))) tr
        cfg ∧
      ScopeRefW.okReqs (ScopeRefW.KC 2) tr =
          [RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1), RefReq.kernel (KernelOp.alloc 0 1 ScopeRefW.u1),
            RefReq.kernel (KernelOp.free 5 0), RefReq.kernel (KernelOp.free 4 0)] ∧
        ScopeRefW.isFinished (ScopeRefW.KC 2) cfg = true
```

`ScopeRefW.witness_brk`

```lean
ScopeRefW.witness_brk : (∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.brkLoop true)) tr cfg ∧
      (ScopeRefW.iterIds ScopeRefW.KF tr).length = 1 ∧ ScopeRefW.isFinished ScopeRefW.KF cfg = true) ∧
  ∃ tr cfg,
    SRun (ScopeRefW.ops ScopeRefW.KF) (ScopeRefW.init ScopeRefW.KF (ScopeRefW.brkLoop false)) tr cfg ∧
      (ScopeRefW.iterIds ScopeRefW.KF tr).length = 2
```


### Lot 19 — terminaison obligatoire

Modules `ScopeTerm`, `ScopeTermWitnesses`.

#### A182 — partition

Source B2.3.2 ; B1.2.4. Attendu : prouvé. **Obtenu : prouvé tel qu'écrit**, générique : `termClasses` (sous décidabilité de `EndOK`), `termInterface_regular`.

`termClasses`

```lean
termClasses : ∀ (I : OpInterface) (T : TermContract I)
  [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)] (r : I.Req) (c : Nat) (o : I.Obs r)
  (st : I.State),
  ExactlyOne4 (∃ st', I.step r c o st st' ∧ EndOK T r c st) (I.fail r c o st)
    (I.reject r c o st ∨ (∃ st', I.step r c o st st') ∧ ¬EndOK T r c st) (I.notEnabled r c o st)
```

`termInterface_regular`

```lean
@termInterface_regular : ∀ {I : OpInterface} (T : TermContract I)
  [inst : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)],
  I.Regular → (termInterface I T).Regular
```


#### A183 — aucune fin d'une valeur obligée

Source B2.3.2 ; Design Note 001 §2.3. Attendu : prouvé, par construction. **Obtenu : prouvé, par construction**, générique : `sstep_endOK`, `srun_endOK`. Tout pas d'opération d'une exécution de la machine structurée sur `termInterface I T` satisfait `EndOK`, parce que le pas de `termInterface` l'exige. L'énoncé valide la représentation du contrat. Il ne démontre ni son instanciation par Spec 4, ni la soundness d'une analyse de B3. `term_reject` établit que la classe `reject` de `termInterface` contient les pas de `I` sans `EndOK`.

`sstep_endOK`

```lean
@sstep_endOK : ∀ {I : OpInterface} (T : TermContract I)
  [inst : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)] {S : ScopeOps (termInterface I T)}
  {cfg cfg' : SConfig (termInterface I T)} {c : Nat} {r : I.Req} {o : I.Obs r} {w : Nat},
  SStep S cfg (StepLabel.op c r o w) cfg' → EndOK T r c cfg.st
```

`srun_endOK`

```lean
@srun_endOK : ∀ {I : OpInterface} (T : TermContract I)
  [inst : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)] {S : ScopeOps (termInterface I T)}
  {cfg cfg' : SConfig (termInterface I T)} {tr : List (StepLabel (termInterface I T) × SConfig (termInterface I T))},
  SRun S cfg tr cfg' → OpsEndOK T cfg tr
```

`term_reject`

```lean
@term_reject : ∀ {I : OpInterface} (T : TermContract I)
  [inst : (r : I.Req) → (c : Nat) → (st : I.State) → Decidable (EndOK T r c st)] {X : IExec I} {r : I.Req} {c : Nat}
  {o : I.Obs r} {st st' : I.State}, X.step? r c o st = some st' → ¬EndOK T r c st → (termInterface I T).reject r c o st
```


#### A184 à A186 — le noyau accepte, la couche refuse

Sources Design Note 001 §2.3, T4, F05, F06, F08, F11 ; S1 §63, §69, §70, §71, §73 ; B2.3.2, B2.7.2 ; B2-T18, T22, T23, T24, T31. Attendu : comme écrit. **Obtenu : conforme**, exécutions concrètes sur la référence, sous `carrierT` (précisé pour `exit`, E46). `endOK_carrier_iff` (générique) décide `EndOK` pour ce contrat.

| Énoncé | Témoin | Obtenu | Jumeaux |
|---|---|---|---|
| A184 (i) | `ScopeTermW.witness_endUse` | la place 3 détient la porteuse 4 ; `endUse 3` a un pas dans `refInterface` et est `reject` dans `termInterface` | après `release 4`, accepté ; après `transfer 3 1`, `endUse 3` est accepté et `obl` tient pour 1 |
| A184 (ii) | `ScopeTermW.witness_free` | la partie 5 de l'unité 4 détient la porteuse 5 ; `free 4 0` : pas dans `refInterface`, `reject` dans la couche | après `release 5`, accepté |
| A184 (iii) | `ScopeTermW.witness_exit` | le local 4 détient la porteuse 4 ; `exit` : pas dans `refInterface`, `reject` dans la couche | après `release 4`, accepté |
| A185 | `ScopeTermW.witness_uninitOwner` | après `alloc 0 1 [root]`, le logement 1, sans feuille `Init`, détient l'autorité racine 4, active, sans origine ; `endUse 1` a un pas dans le noyau et est `reject` dans la couche | — |
| A186 | `ScopeTermW.witness_scopeExit`, `witness_scopeExit_twins` | machine structurée sur `termInterface` : la partie 5 détient la porteuse à la sortie ; par achèvement normal (`exitN`) et par `xfer` (`exitX`), `free 4 0` est `reject` pour toute observation, le contexte n'a plus de pas, sans `fail` ni trap ; `OpsEndOK` tient (`srun_endOK`) | `deferN`, `deferX` : un `defer` libère la porteuse, les deux chemins s'achèvent ; `moveOut` : la valeur est transférée vers la place extérieure 3 avec un `errdefer` non sélectionné, le chemin s'achève et `obl` tient pour 3 |

`endOK_carrier_iff`

```lean
@endOK_carrier_iff : ∀ {ks : KShared} {L : MutexLayout} {carriers : List Nat} {r : RefReq} {c : Nat} {st : RefState},
  EndOK (carrierT carriers) r c st ↔ CarrierOK carriers r c st
```

`ScopeTermW.witness_endUse`

```lean
ScopeTermW.witness_endUse : (∃ st,
    LRun ScopeRefW.KF mutexLayout ScopeTermW.st0 (List.map ScopeTermW.lab ScopeTermW.carUse) st ∧
      (ScopeTermW.CT [4]).obl st 3 ∧
        (∃ st', (ScopeRefW.RI ScopeRefW.KF).step (RefReq.kernel (KernelOp.endUse 3)) 0 () st st') ∧
          (ScopeTermW.TI [4]).reject (RefReq.kernel (KernelOp.endUse 3)) 0 () st) ∧
  (∃ st,
      LRun ScopeRefW.KF mutexLayout ScopeTermW.st0
          (List.map ScopeTermW.lab (ScopeTermW.carUse ++ [RefReq.kernel (KernelOp.release 4)])) st ∧
        ∃ st', (ScopeTermW.TI [4]).step (RefReq.kernel (KernelOp.endUse 3)) 0 () st st') ∧
    ∃ st,
      LRun ScopeRefW.KF mutexLayout ScopeTermW.st0
          (List.map ScopeTermW.lab (ScopeTermW.carUse ++ [RefReq.kernel (KernelOp.transfer 3 1)])) st ∧
        (∃ st', (ScopeTermW.TI [4]).step (RefReq.kernel (KernelOp.endUse 3)) 0 () st st') ∧ (ScopeTermW.CT [4]).obl st 1
```

`ScopeTermW.witness_free`

```lean
ScopeTermW.witness_free : (∃ st,
    LRun ScopeRefW.KF mutexLayout ScopeTermW.st0 (List.map ScopeTermW.lab ScopeTermW.carFree) st ∧
      (ScopeTermW.CT [5]).obl st 5 ∧
        (∃ st', (ScopeRefW.RI ScopeRefW.KF).step (RefReq.kernel (KernelOp.free 4 0)) 0 () st st') ∧
          (ScopeTermW.TI [5]).reject (RefReq.kernel (KernelOp.free 4 0)) 0 () st) ∧
  ∃ st,
    LRun ScopeRefW.KF mutexLayout ScopeTermW.st0
        (List.map ScopeTermW.lab (ScopeTermW.carFree ++ [RefReq.kernel (KernelOp.release 5)])) st ∧
      ∃ st', (ScopeTermW.TI [5]).step (RefReq.kernel (KernelOp.free 4 0)) 0 () st st'
```

`ScopeTermW.witness_exit`

```lean
ScopeTermW.witness_exit : (∃ st,
    LRun ScopeRefW.KF mutexLayout ScopeTermW.st0 (List.map ScopeTermW.lab ScopeTermW.carExit) st ∧
      (ScopeTermW.CT [4]).obl st 4 ∧
        (∃ st', (ScopeRefW.RI ScopeRefW.KF).step (RefReq.kernel KernelOp.exit) 0 () st st') ∧
          (ScopeTermW.TI [4]).reject (RefReq.kernel KernelOp.exit) 0 () st) ∧
  ∃ st,
    LRun ScopeRefW.KF mutexLayout ScopeTermW.st0
        (List.map ScopeTermW.lab (ScopeTermW.carExit ++ [RefReq.kernel (KernelOp.release 4)])) st ∧
      ∃ st', (ScopeTermW.TI [4]).step (RefReq.kernel KernelOp.exit) 0 () st st'
```

`ScopeTermW.witness_uninitOwner`

```lean
ScopeTermW.witness_uninitOwner : ∃ st,
  LRun ScopeRefW.KF mutexLayout ScopeTermW.st0
      (List.map ScopeTermW.lab [RefReq.kernel (KernelOp.alloc 0 1 [(none, 0)])]) st ∧
    (∀ (l : Nat), l ∈ footprint st.fst.P 1 → st.fst.I l ≠ InitSt.init) ∧
      OwnedIn st.fst.P 1 4 ∧
        OptP st.fst.A[4]? (fun y => y.origin = none ∧ 4 ∈ y.footprint ∧ y.holder = Holder.place 1 ∧ y.active = true)
            False ∧
          (∃ st', (ScopeRefW.RI ScopeRefW.KF).step (RefReq.kernel (KernelOp.endUse 1)) 0 () st st') ∧
            (ScopeTermW.TI [4]).reject (RefReq.kernel (KernelOp.endUse 1)) 0 () st
```

`ScopeTermW.witness_scopeExit`

```lean
ScopeTermW.witness_scopeExit : (∃ tr cfg,
    SRun (ScopeTermW.tops [5]) (ScopeTermW.tinit [5] (ScopeTermW.exitN [5])) tr cfg ∧
      ScopeTermW.okR [5] tr = ScopeTermW.bodyReqs ∧
        ScopeTermW.failR [5] tr = [] ∧
          ScopeTermW.trapped [5] cfg = false ∧
            OpsEndOK (ScopeTermW.CT [5]) (ScopeTermW.tinit [5] (ScopeTermW.exitN [5])) tr ∧
              (∀ (o : (ScopeTermW.TI [5]).Obs (RefReq.kernel (KernelOp.free 4 0))),
                  (ScopeTermW.TI [5]).reject (RefReq.kernel (KernelOp.free 4 0)) 0 o cfg.st) ∧
                ∀ {l : StepLabel (ScopeTermW.TI [5])} {cfg' : SConfig (ScopeTermW.TI [5])},
                  l.ctx = 0 → ¬SStep (ScopeTermW.tops [5]) cfg l cfg') ∧
  ∃ tr cfg,
    SRun (ScopeTermW.tops [5]) (ScopeTermW.tinit [5] (ScopeTermW.exitX [5])) tr cfg ∧
      ScopeTermW.okR [5] tr = ScopeTermW.bodyReqs ∧
        ScopeTermW.failR [5] tr = [] ∧
          ScopeTermW.trapped [5] cfg = false ∧
            OpsEndOK (ScopeTermW.CT [5]) (ScopeTermW.tinit [5] (ScopeTermW.exitX [5])) tr ∧
              (∀ (o : (ScopeTermW.TI [5]).Obs (RefReq.kernel (KernelOp.free 4 0))),
                  (ScopeTermW.TI [5]).reject (RefReq.kernel (KernelOp.free 4 0)) 0 o cfg.st) ∧
                ∀ {l : StepLabel (ScopeTermW.TI [5])} {cfg' : SConfig (ScopeTermW.TI [5])},
                  l.ctx = 0 → ¬SStep (ScopeTermW.tops [5]) cfg l cfg'
```

`ScopeTermW.witness_scopeExit_twins`

```lean
ScopeTermW.witness_scopeExit_twins : (∃ tr cfg,
    SRun (ScopeTermW.tops [5]) (ScopeTermW.tinit [5] (ScopeTermW.deferN [5])) tr cfg ∧
      ScopeTermW.okR [5] tr =
          ScopeTermW.bodyReqs ++ [RefReq.kernel (KernelOp.release 5), RefReq.kernel (KernelOp.free 4 0)] ∧
        ScopeTermW.finished [5] cfg = true) ∧
  (∃ tr cfg,
      SRun (ScopeTermW.tops [5]) (ScopeTermW.tinit [5] (ScopeTermW.deferX [5])) tr cfg ∧
        ScopeTermW.okR [5] tr =
            ScopeTermW.bodyReqs ++ [RefReq.kernel (KernelOp.release 5), RefReq.kernel (KernelOp.free 4 0)] ∧
          ScopeTermW.finished [5] cfg = true) ∧
    ∃ tr cfg,
      SRun (ScopeTermW.tops [5]) (ScopeTermW.tinit [5] (ScopeTermW.moveOut [5])) tr cfg ∧
        ScopeTermW.okR [5] tr =
            ScopeTermW.bodyReqs ++ [RefReq.kernel (KernelOp.transfer 5 3), RefReq.kernel (KernelOp.free 4 0)] ∧
          ScopeTermW.finished [5] cfg = true ∧ (ScopeTermW.CT [5]).obl cfg.st 3
```


### Lot 20 — concurrence et événements

Modules `ScopeConc`, `ScopeStability`, `ScopeConcWitnesses`. Les témoins sur `SC` sont des exécutions `LRun` de la référence depuis `st0` sous le contrat `KF`. Elles sont calculées par `refStepD?` (`refStepD?_sound`) et suivent les états de l'annexe à un décalage d'identités près, dû à l'état de départ de la référence.

#### A187 — portée de `depend` entre contextes

Source S1 §64.3 réindexé, C2, C3 ; É-1. Attendu : prouvé. **Obtenu : prouvé tel qu'écrit**, générique : `depend_ok`, `depend_reject`.

`depend_ok`

```lean
@depend_ok : ∀ {k : K} {c q x : Nat} {s s' : SC},
  opStepC k (KernelOp.depend q x) c s (Outcome3.ok s') → (s.view c).Active x ∧ EffAnchorOKC s x ((s.view c).pframe q)
```

`depend_reject`

```lean
@depend_reject : ∀ {k : K} {c q x : Nat} {s : SC} {o : Outcome3 SC},
  (∀ (z : Authority) (g f : Nat),
      s.A[s.flat.effAnchor x]? = some z →
        s.flat.hframe z.holder = some g → (s.view c).pframe q = some f → ¬s.ancestorC g f) →
    opStepC k (KernelOp.depend q x) c s o → o = Outcome3.reject
```


#### A188 — dépendance prise par un contexte descendant

Source S1 §64, §70.3 ; C3, C4 ; B2.8.4, B2-T28. Attendu : `ok` puis `reject` ; trois jumeaux. **Obtenu : conforme**, exécutions concrètes.

- `witness_remoteDepend`, qui applique `depend_ok` : après `remote` (le contexte 0 alloue l'unité 4, puis crée le contexte 1 depuis sa frame), le contexte 1 n'a aucun droit sur 4 en `observe` ni en `modify`. `Avail st 1 4` est faux. `depend 5 4` par le contexte 1 est `ok`, et `free` de l'unité par le contexte 0 est alors `reject`.
- Jumeau (1) `witness_remoteDepend_none` : sans la dépendance, `free` est `ok`.
- Jumeau (2) `witness_grantedDepend` : la dérivée 5 de l'unité est cédée au contexte 1 à sa création et lui est disponible. `depend 5 5` est `ok` et `free` est `reject` ; après `endUse 5` et `release 5` par le contexte 1, `free` est `ok`.
- Jumeau (3) `witness_unrelatedDepend`, qui applique `depend_reject` : le contexte 1 est créé avant l'entrée du contexte 0 dans la frame 2. La frame du détenteur de l'ancre 7 n'est pas un `ancestorC` de la frame du local 4 du contexte 1, et toute issue de `depend 4 7` est `reject`, bien que les autres préconditions tiennent.

`ScopeConcW.witness_remoteDepend`

```lean
ScopeConcW.witness_remoteDepend : ∃ st st',
  LRun ScopeRefW.KF mutexLayout ScopeConcW.st0 (List.map ScopeConcW.labC ScopeConcW.remote) st ∧
    (ScopeRefW.RI ScopeRefW.KF).step (RefReq.kernel (KernelOp.depend 5 4)) 1 () st st' ∧
      ¬HasRight (st.fst.view 1) Mode.observe 4 ∧
        ¬HasRight (st.fst.view 1) Mode.modify 4 ∧
          ¬Avail st.fst 1 4 ∧
            (st.fst.view 1).Active 4 ∧
              EffAnchorOKC st.fst 4 ((st.fst.view 1).pframe 5) ∧
                ∀ (o : (ScopeRefW.RI ScopeRefW.KF).Obs (RefReq.kernel (KernelOp.free 4 0))),
                  (ScopeRefW.RI ScopeRefW.KF).reject (RefReq.kernel (KernelOp.free 4 0)) 0 o st'
```

`ScopeConcW.witness_remoteDepend_none`

```lean
ScopeConcW.witness_remoteDepend_none : ∃ st,
  LRun ScopeRefW.KF mutexLayout ScopeConcW.st0 (List.map ScopeConcW.labC ScopeConcW.remote) st ∧
    ∃ st', (ScopeRefW.RI ScopeRefW.KF).step (RefReq.kernel (KernelOp.free 4 0)) 0 () st st'
```

`ScopeConcW.witness_grantedDepend`

```lean
ScopeConcW.witness_grantedDepend : (∃ st st',
    LRun ScopeRefW.KF mutexLayout ScopeConcW.st0 (List.map ScopeConcW.labC ScopeConcW.granted) st ∧
      Avail st.fst 1 5 ∧
        (ScopeRefW.RI ScopeRefW.KF).step (RefReq.kernel (KernelOp.depend 5 5)) 1 () st st' ∧
          ∀ (o : (ScopeRefW.RI ScopeRefW.KF).Obs (RefReq.kernel (KernelOp.free 4 0))),
            (ScopeRefW.RI ScopeRefW.KF).reject (RefReq.kernel (KernelOp.free 4 0)) 0 o st') ∧
  ∃ st,
    LRun ScopeRefW.KF mutexLayout ScopeConcW.st0
        (List.map ScopeConcW.labC
          (ScopeConcW.granted ++
            [(RefReq.kernel (KernelOp.depend 5 5), 1), (RefReq.kernel (KernelOp.endUse 5), 1),
              (RefReq.kernel (KernelOp.release 5), 1)]))
        st ∧
      ∃ st', (ScopeRefW.RI ScopeRefW.KF).step (RefReq.kernel (KernelOp.free 4 0)) 0 () st st'
```

`ScopeConcW.witness_unrelatedDepend`

```lean
ScopeConcW.witness_unrelatedDepend : ∃ st,
  LRun ScopeRefW.KF mutexLayout ScopeConcW.st0 (List.map ScopeConcW.labC ScopeConcW.unrelated) st ∧
    (st.fst.view 1).Usable 4 ∧
      HasRight (st.fst.view 1) Mode.modify 4 ∧
        (st.fst.view 1).Active 7 ∧
          (∀ (o : Outcome3 SC), opStepC ScopeRefW.KF.toK (KernelOp.depend 4 7) 1 st.fst o → o = Outcome3.reject) ∧
            ∀ (o : (ScopeRefW.RI ScopeRefW.KF).Obs (RefReq.kernel (KernelOp.depend 4 7))),
              (ScopeRefW.RI ScopeRefW.KF).reject (RefReq.kernel (KernelOp.depend 4 7)) 1 o st
```


#### A189 — stabilité de `FreePre` sous les pas du noyau d'un autre contexte

Source B2.8.4 (B2-H19) ; S1 §60 à §75. Attendu : à prouver ou réfuter ; inventaire. **Obtenu : prouvé pour onze requêtes, non prouvé pour les autres** ; inventaire à la section 7.

- Prouvé, générique, **sans `G1`, `G2` ni `G3` et pour tout contexte** : `freeStable_read`, `freeStable_write`, `freeStable_writeShared`, `freeStable_unpin` (sous la forme `FreeStableOp`, par `freePre_read`, `freePre_write`, `freePre_writeShared`, `freePre_unpin`, qui ne demandent que le pas). Pour les requêtes de bibliothèque : `freeStable_join`, `freeStable_newMutex`, `freeStable_resetLock`, `freeStable_newArena`, `freeStable_readShared`, `freeStable_writeSharedC`, `freeStable_cas`. Ces requêtes ne changent rien de ce que lit `FreePre`, ou seulement les états d'initialisation et les épinglages qu'elles retirent. `freePre_IP` est le lemme de transport : `FreePre` passe à tout état qui ne diffère que par `I` et par les épinglages, tant qu'aucune feuille libérée n'y est épinglée.
- **Non prouvé** : `FreeStableOp k op` pour `derive`, `split`, `release`, `transfer`, `depend` (sous `G3`), `enter`, `exit`, `store`, `pin`, `endUse`, `free` et `alloc`. L'énoncé est écrit tel quel (`FreeStableOp`, une définition `Prop`), sans affaiblissement. Obstacle principal, commun : aucun lemme ne relie « exerçable par `c'` dans sa vue » à `Avail s c'`. Une autorité détenue par une place d'une frame d'un autre contexte présente dans la vue de `c'` peut y être exercée par `ExercisableAt.held` sans être disponible au sens de E47. `G1` et `G2` ne contraignent donc pas toutes les autorités que le pas de `c'` peut employer. De plus, `FreeStableOp` quantifie sur tout `SC`, sans invariant.
- Habitation : `witness_stable_read`. Après `remote` et une écriture de son local par le contexte 1, `free 4 0` est activable pour le contexte 0, ni l'unité 4 ni son logement 1 ne sont touchés par une autorité disponible pour le contexte 1, et `Avail st.1 1 5` est vrai : les hypothèses portent sur une autorité réelle. `read 5 [5]` est `ok`, et `freeStable_read` garde `free 4 0` activable.
- Nécessité de `G3` : `witness_stable_depend_needs_avail`. Après `remote`, `G1` et `G2` tiennent, mais l'ancre 4 n'est pas disponible pour le contexte 1. `depend 5 4` est `ok`, et `free 4 0` n'est plus activable.
- Habitation de `DepGuar` : `witness_depGuar` sur `grantedRun`, et son jumeau violé `witness_depGuar_fails` sur `remoteRun`.

`freePre_IP`

```lean
@freePre_IP : ∀ {t : S3} {I' : Nat → InitSt} {ps : List PinOb} {k : K} {u auth : Nat},
  FreePre k t u auth →
    (∀ (l : Nat),
        l ∈ List.range t.P.length →
          FreedLeaf t u l →
            { F := t.F, nF := t.nF, P := t.P, I := I', A := t.A, D := t.D, dead := t.dead, pins := ps }.pin l = false) →
      FreePre k { F := t.F, nF := t.nF, P := t.P, I := I', A := t.A, D := t.D, dead := t.dead, pins := ps } u auth
```

`freePre_read`

```lean
@freePre_read : ∀ {k : K} {a : Nat} {ls : List Nat} {s s' : SC} {c c' u auth : Nat},
  opStepC k (KernelOp.read a ls) c' s (Outcome3.ok s') → FreePre k (s.view c) u auth → FreePre k (s'.view c) u auth
```

`freePre_write`

```lean
@freePre_write : ∀ {k : K} {a : Nat} {ls : List Nat} {s s' : SC} {c c' u auth : Nat},
  opStepC k (KernelOp.write a ls) c' s (Outcome3.ok s') → FreePre k (s.view c) u auth → FreePre k (s'.view c) u auth
```

`freePre_writeShared`

```lean
@freePre_writeShared : ∀ {k : K} {a : Nat} {ls : List Nat} {s s' : SC} {c c' u auth : Nat},
  opStepC k (KernelOp.writeShared a ls) c' s (Outcome3.ok s') →
    FreePre k (s.view c) u auth → FreePre k (s'.view c) u auth
```

`freePre_unpin`

```lean
@freePre_unpin : ∀ {k : K} {o : Nat} {s s' : SC} {c c' u auth : Nat},
  opStepC k (KernelOp.unpin o) c' s (Outcome3.ok s') → FreePre k (s.view c) u auth → FreePre k (s'.view c) u auth
```

`freeStable_read`

```lean
freeStable_read : ∀ (k : K) (a : Nat) (ls : List Nat), FreeStableOp k (KernelOp.read a ls)
```

`freeStable_write`

```lean
freeStable_write : ∀ (k : K) (a : Nat) (ls : List Nat), FreeStableOp k (KernelOp.write a ls)
```

`freeStable_writeShared`

```lean
freeStable_writeShared : ∀ (k : K) (a : Nat) (ls : List Nat), FreeStableOp k (KernelOp.writeShared a ls)
```

`freeStable_unpin`

```lean
freeStable_unpin : ∀ (k : K) (o : Nat), FreeStableOp k (KernelOp.unpin o)
```

`freeStable_join`

```lean
@freeStable_join : ∀ {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {c u auth c' d : Nat},
  LStep ks L (Label.join c' d) st st' → FreePre ks.toK (st.fst.view c) u auth → FreePre ks.toK (st'.fst.view c) u auth
```

`freeStable_newMutex`

```lean
@freeStable_newMutex : ∀ {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {c u auth c' g : Nat},
  LStep ks L (Label.newMutex c' g) st st' →
    FreePre ks.toK (st.fst.view c) u auth → FreePre ks.toK (st'.fst.view c) u auth
```

`freeStable_resetLock`

```lean
@freeStable_resetLock : ∀ {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {c u auth c' i : Nat},
  LStep ks L (Label.resetLock c' i) st st' →
    FreePre ks.toK (st.fst.view c) u auth → FreePre ks.toK (st'.fst.view c) u auth
```

`freeStable_newArena`

```lean
@freeStable_newArena : ∀ {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {c u auth c' sto i : Nat},
  LStep ks L (Label.newArena c' sto i) st st' →
    FreePre ks.toK (st.fst.view c) u auth → FreePre ks.toK (st'.fst.view c) u auth
```

`freeStable_readShared`

```lean
@freeStable_readShared : ∀ {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {c u auth c' a l v : Nat}
  {order : MemOrder},
  LStep ks L (Label.readShared c' a l order v) st st' →
    FreePre ks.toK (st.fst.view c) u auth → FreePre ks.toK (st'.fst.view c) u auth
```

`freeStable_writeSharedC`

```lean
@freeStable_writeSharedC : ∀ {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {c u auth c' a : Nat}
  {region : List Nat} {order : Option MemOrder} {kind : WriteKind},
  LStep ks L (Label.writeShared c' a region order kind) st st' →
    FreePre ks.toK (st.fst.view c) u auth → FreePre ks.toK (st'.fst.view c) u auth
```

`freeStable_cas`

```lean
@freeStable_cas : ∀ {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {c u auth c' a l : Nat}
  {succ fail : MemOrder} {br : CasBranch},
  LStep ks L (Label.cas c' a l succ fail br) st st' →
    FreePre ks.toK (st.fst.view c) u auth → FreePre ks.toK (st'.fst.view c) u auth
```

`ScopeConcW.witness_stable_read`

```lean
ScopeConcW.witness_stable_read : ∃ st st',
  LRun ScopeRefW.KF mutexLayout ScopeConcW.st0
      (List.map ScopeConcW.labC (ScopeConcW.remote ++ [(RefReq.kernel (KernelOp.write 5 [5]), 1)])) st ∧
    (ScopeRefW.RI ScopeRefW.KF).step (RefReq.kernel (KernelOp.read 5 [5])) 1 () st st' ∧
      FreePre ScopeRefW.KF.toK (st.fst.view 0) 4 0 ∧
        OptP st.fst.P[4]? (fun pl => pl.owner = Holder.place 1) False ∧
          Avail st.fst 1 5 ∧
            UnitUntouched st.fst 1 4 ∧ UnitUntouched st.fst 1 1 ∧ FreePre ScopeRefW.KF.toK (st'.fst.view 0) 4 0
```

`ScopeConcW.witness_stable_depend_needs_avail`

```lean
ScopeConcW.witness_stable_depend_needs_avail : ∃ st st',
  LRun ScopeRefW.KF mutexLayout ScopeConcW.st0 (List.map ScopeConcW.labC ScopeConcW.remote) st ∧
    opStepC ScopeRefW.KF.toK (KernelOp.depend 5 4) 1 st.fst (Outcome3.ok st'.fst) ∧
      FreePre ScopeRefW.KF.toK (st.fst.view 0) 4 0 ∧
        OptP st.fst.P[4]? (fun pl => pl.owner = Holder.place 1) False ∧
          UnitUntouched st.fst 1 4 ∧
            UnitUntouched st.fst 1 1 ∧ ¬Avail st.fst 1 4 ∧ ¬FreePre ScopeRefW.KF.toK (st'.fst.view 0) 4 0
```

`ScopeConcW.witness_depGuar`

```lean
ScopeConcW.witness_depGuar : (∃ st,
    LRun ScopeRefW.KF mutexLayout ScopeConcW.st0 (List.map ScopeConcW.labC ScopeConcW.grantedRun) st) ∧
  ScopeConcW.prefixesOk ScopeConcW.grantedRun = true ∧
    (List.map ScopeConcW.labC ScopeConcW.grantedRun)[3]? = some (Label.kernel 1 (KernelOp.depend 5 5)) ∧
      DepGuar (ScopeConcW.runStates ScopeConcW.grantedRun) (List.map ScopeConcW.labC ScopeConcW.grantedRun)
```

`ScopeConcW.witness_depGuar_fails`

```lean
ScopeConcW.witness_depGuar_fails : (∃ st,
    LRun ScopeRefW.KF mutexLayout ScopeConcW.st0 (List.map ScopeConcW.labC ScopeConcW.remoteRun) st) ∧
  ScopeConcW.prefixesOk ScopeConcW.remoteRun = true ∧
    (List.map ScopeConcW.labC ScopeConcW.remoteRun)[2]? = some (Label.kernel 1 (KernelOp.depend 5 4)) ∧
      ¬DepGuar (ScopeConcW.runStates ScopeConcW.remoteRun) (List.map ScopeConcW.labC ScopeConcW.remoteRun)
```


#### A190 — clôture sans ordre

Source S1 §70 ; C51 ; B2.8.2, B2-T15. Attendu : `ok`. **Obtenu : conforme**, exécution concrète : `witness_unordered`. Le contexte 1 a écrit dans l'unité par une dérivée cédée, puis a relâché cette dérivée. Il est toujours vivant, et l'exécution n'a ni `terminate` ni `join`. `free` par le contexte 0 est `ok` : le noyau n'exige aucun ordre `hb`. L'ordre que demande `LifetimeOrdered` est une obligation de trace, que ce témoin ne satisfait par rien.

`ScopeConcW.witness_unordered`

```lean
ScopeConcW.witness_unordered : ∃ st,
  LRun ScopeRefW.KF mutexLayout ScopeConcW.st0 (List.map ScopeConcW.labC ScopeConcW.unordered) st ∧
    st.fst.Live 1 ∧ ∃ st', (ScopeRefW.RI ScopeRefW.KF).step (RefReq.kernel (KernelOp.free 4 0)) 0 () st st'
```


#### A191 — non-superposition

Source C27, C30, C50, C51 ; B2.1.2, B2-T17, CF-T53. Attendu : prouvé. **Obtenu : prouvé tel qu'écrit**, générique : `non_superposition`, (a), (b) et (c). (c) est la forme exacte de l'argument contre la superposition sous un stockage valide de l'entrée à la sortie de frame. Il ne dit rien des accès d'un seul contexte, que `Conflict` ne couvre pas : `Conflict` (référence, `EventGraph`) ne compare que des accès de contextes différents.

`non_superposition`

```lean
@non_superposition : ∀ {E U V S : Type} {G : Graph E Nat U V S} {lbls : List Label} {K : StepEvents E} {ks : KShared}
  {L : MutexLayout} {R : CtlOrders} {σ : Nat → SC × SyncReg × ArenaReg} (D : AccessData G lbls K),
  G.HbIrrefl →
    LifetimeOrdered G D →
      CorrQ2 ks L R σ lbls G K D →
        CorrQ3 D →
          ∀ {i j : Nat} {a d : E},
            K.ev i = some a →
              K.ev j = some d →
                G.IsAcc a →
                  G.IsAcc d →
                    G.Conflict a d →
                      (¬∃ x y, StepAccess ks L R σ lbls i x ∧ StepAccess ks L R σ lbls j y ∧ x.leaf = y.leaf) →
                        D.sid a ≠ D.sid d ∧
                          ((∃ v w, G.EndOf v (D.sid a) ∧ G.BeginOf w (D.sid d) ∧ G.HB v w) ∨
                              ∃ v w, G.EndOf v (D.sid d) ∧ G.BeginOf w (D.sid a) ∧ G.HB v w) ∧
                            ¬((∀ (w : E), G.BeginOf w (D.sid d) → G.HB w a) ∧
                                ∀ (w : E), G.BeginOf w (D.sid a) → G.HB w d)
```


#### A192 — jumeau : fin puis début

Source C27, C51 ; B2.1.2. Attendu : témoin. **Obtenu : conforme**, au grain des `StepEvents` et des étiquettes, sans rien de manquant : `witness_reuse`, qui applique `non_superposition`. Le graphe est le jumeau accepté du témoin de réutilisation de stockage de la référence (`s8tG`, `s8tD`, `s8tK`, `s8tL`, `s8tσ`, contrat `kAtomic`, disposition `mutexLayout`, ordres `refOrders`).

- L'écriture de `X` par le contexte 1 (événement 4, pas 3) et celle de `Y` par le contexte 0 (événement 11, pas 9) sont en conflit.
- `StepAccess` donne les feuilles 7 et 8 : aucune feuille n'est accédée par les deux pas.
- `G.HbIrrefl` vient de la cohérence du graphe (`SafeConcurrentTrace.consistent`) ; `LifetimeOrdered`, `CorrQ2` et `CorrQ3` viennent de `witness_s8_twin`.
- La fin de validité de `X` (événement 9) est `hb`-avant le début de celle de `Y` (événement 10).

`ScopeConcW.witness_reuse`

```lean
ScopeConcW.witness_reuse : s8tG.toGraph.HbIrrefl ∧
  LifetimeOrdered s8tG.toGraph s8tD ∧
    CorrQ2 kAtomic mutexLayout refOrders s8tσ s8tL s8tG.toGraph s8tK s8tD ∧
      CorrQ3 s8tD ∧
        s8tK.ev 3 = some 4 ∧
          s8tK.ev 9 = some 11 ∧
            s8tG.toGraph.IsAcc 4 ∧
              s8tG.toGraph.IsAcc 11 ∧
                s8tG.toGraph.Conflict 4 11 ∧
                  (∃ x, StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 3 x ∧ x.leaf = 7) ∧
                    (∃ y, StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 9 y ∧ y.leaf = 8) ∧
                      (¬∃ x y,
                            StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 3 x ∧
                              StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 9 y ∧ x.leaf = y.leaf) ∧
                        s8tG.toGraph.EndOf 9 (s8tD.sid 4) ∧
                          s8tG.toGraph.BeginOf 10 (s8tD.sid 11) ∧
                            s8tG.toGraph.HB 9 10 ∧
                              s8tD.sid 4 ≠ s8tD.sid 11 ∧
                                ¬((∀ (w : Fin 12), s8tG.toGraph.BeginOf w (s8tD.sid 11) → s8tG.toGraph.HB w 4) ∧
                                    ∀ (w : Fin 12), s8tG.toGraph.BeginOf w (s8tD.sid 4) → s8tG.toGraph.HB w 11)
```


### Assemblage — A193

Modules `ScopeAssembly`, `ScopeAssemblyWitnesses`.

Attendu : l'énoncé (a) à (e). **Obtenu : prouvé**, instance sur la référence sous `capKS base slots cap` : `assembly`. Prémisses : `DDSound base.toK`, `KInvCA cfg₀.st.1`, le départ `SThread.start p`, `deferTop`, `Hyg`, `ProviderOK`, aucune unité au départ, `apeak p ≤ cap`, et `H-solo`. Le théorème ne suppose aucune absence de `reject`, ni `wf`.

- (a) `UnitsLive` et `UnitsExact`, par `coherence` ;
- (b) aucune requête d'allocation en tête de `c` n'est de classe `fail`, par `capacity` ;
- (c) **précisé** : pour tout pas de `c` depuis une configuration atteinte, si une unité cesse d'être `IsUnit`, ce pas est l'opération de `c` sur `free u auth` devant l'item de clôture de `u`, et `ClosePost` tient (`storage_end`, `close_post`). Sous `H-solo`, tous les pas sont ceux de `c` ;
- (d) si la tête de `c` est `finished`, aucune place n'est `IsUnit` et `load` est nul ;
- (e) tout pas de contrôle, de tout contexte, laisse l'état de la référence inchangé (`sstep_frame`).

`ClosePost` porte la partie prouvée de A179 ; `DeadUnitRejects` n'y entre pas.

Témoin `witness_assembly` : `nestedDefer` sous `KC 2`, toutes les prémisses déchargées. L'exécution du seul contexte 0 s'achève, et `assembly` y donne `UnitsLive`, `UnitsExact`, aucune unité et une charge nulle.

Prémisses et obligations exportées, avec leur destinataire :

| Élément | Statut dans ce travail | Destinataire |
|---|---|---|
| `Ready` des requêtes de sortie (aucune requête de clôture n'est `reject`) | non supposé : un `reject` arrête le contexte (A170 (b)), et A181 (7), (8), A186 le montrent | B3 |
| choix d'un ordre de clôture légal | A163 réfuté sous E40 : un plan peut exiger `endUse` de la racine de l'unité | B3 |
| `DepGuar` et stabilité sous interférence | `H-solo` ; `DepGuar` candidate et habitée ; A189 partiel | B7 |
| `EndOK` | contrat abstrait `TermContract`, A182 à A186 | Spec 4 |
| `LifetimeOrdered` et correspondance (`CorrQ2`, `CorrQ3`) | hypothèses de A191 ; A190 montre que le noyau ne les impose pas | réalisation |
| `H-dealloc` | hors de tout théorème général ; É-3 | contrat du fournisseur (B2.1.4) |
| `DeadUnitRejects` (A179 (e) complet) | non prouvé | ce bloc, ou B7 pour les requêtes concurrentes |

`assembly`

```lean
assembly : ∀ (auth : Nat) {base : KShared} {L : MutexLayout} {slots : List Nat} {pr c cap : Nat}
  {p : SProg (refInterface (capKS base slots cap) L)} {cfg₀ cfg : SConfig (refInterface (capKS base slots cap) L)}
  {tr : List (StepLabel (refInterface (capKS base slots cap) L) × SConfig (refInterface (capKS base slots cap) L))},
  DDSound base.toK →
    KInvCA cfg₀.st.fst →
      cfg₀.thr c = some (SThread.start p) →
        p.deferTop = true →
          Hyg slots pr p →
            ProviderOK (cfg₀.st.fst.view c) pr slots →
              (∀ (u : Nat), ¬IsUnit (cfg₀.st.fst.view c) slots u) →
                SProg.apeak refUsize p ≤ cap →
                  SRun (refOps (capKS base slots cap) L auth) cfg₀ tr cfg →
                    (∀
                        (x :
                          StepLabel (refInterface (capKS base slots cap) L) ×
                            SConfig (refInterface (capKS base slots cap) L)),
                        x ∈ tr → x.fst.ctx = c) →
                      (UnitsLive slots cfg c ∧ UnitsExact slots cfg c) ∧
                        (∀ (th : SThread (refInterface (capKS base slots cap) L)),
                            cfg.thr c = some th →
                              ∀ (r : (refInterface (capKS base slots cap) L).Req)
                                (h : Option (SHandler (refInterface (capKS base slots cap) L))),
                                SThread.head (refOps (capKS base slots cap) L auth) th = SHead.req r h →
                                  ∀ (pr' sl : Nat) (shape : LocalShape),
                                    r = RefReq.kernel (KernelOp.alloc pr' sl shape) →
                                      ∀ (o : (refInterface (capKS base slots cap) L).Obs r),
                                        ¬(refInterface (capKS base slots cap) L).fail r c o cfg.st) ∧
                          (∀ {l : StepLabel (refInterface (capKS base slots cap) L)}
                              {cfg' : SConfig (refInterface (capKS base slots cap) L)},
                              SStep (refOps (capKS base slots cap) L auth) cfg l cfg' →
                                l.ctx = c →
                                  ∀ (u : Nat),
                                    IsUnit (cfg.st.fst.view c) slots u →
                                      ¬IsUnit (cfg'.st.fst.view c) slots u →
                                        ∃ th o w res ι k,
                                          cfg.thr c = some th ∧
                                            l = StepLabel.op c (RefReq.kernel (KernelOp.free u auth)) o w ∧
                                              th.focus = SFocus.ret ∧
                                                th.kont = SKont.closing (AKind.unit u) [] res ι :: k ∧
                                                  ClosePost (capKS base slots cap) L u c cfg.st cfg'.st) ∧
                            (∀ (th : SThread (refInterface (capKS base slots cap) L)),
                                cfg.thr c = some th →
                                  SThread.head (refOps (capKS base slots cap) L auth) th = SHead.finished →
                                    (∀ (u : Nat), ¬IsUnit (cfg.st.fst.view c) slots u) ∧
                                      load (cfg.st.fst.view c) slots = 0) ∧
                              ∀ {d : Nat} {cfg' : SConfig (refInterface (capKS base slots cap) L)},
                                SStep (refOps (capKS base slots cap) L auth) cfg (StepLabel.ctl d) cfg' →
                                  cfg'.st = cfg.st
```

`ScopeRefW.witness_assembly`

```lean
ScopeRefW.witness_assembly : ∃ tr cfg,
  SRun (ScopeRefW.ops (ScopeRefW.KC 2)) (ScopeRefW.init (ScopeRefW.KC 2) (ScopeRefW.nestedDefer (ScopeRefW.KC 2))) tr
      cfg ∧
    (∀ (x : StepLabel (ScopeRefW.RI (ScopeRefW.KC 2)) × SConfig (ScopeRefW.RI (ScopeRefW.KC 2))),
        x ∈ tr → x.fst.ctx = 0) ∧
      ScopeRefW.isFinished (ScopeRefW.KC 2) cfg = true ∧
        (UnitsLive [1] cfg 0 ∧ UnitsExact [1] cfg 0) ∧
          (∀ (u : Nat), ¬IsUnit (cfg.st.fst.view 0) [1] u) ∧ load (cfg.st.fst.view 0) [1] = 0
```


## 6. Théorèmes cités

Les théorèmes de la base et des livraisons antérieures employés **directement** par une déclaration nouvelle (type ou valeur), relevés sur l'environnement de la tête de code : 125 théorèmes. Énoncé élaboré et axiomes (`collectAxioms`). Les définitions et instances de la base employées ne sont pas listées ; la comparaison exacte établit qu'elles sont toutes U.


### Référence (Spec 1 et Spec 2 v0.1 à `S`)

114 théorèmes.

`Ern.ConcurrencyModel.DependPreC.anchorActive` (`Ern.ConcurrencyModel.Steps`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.ConcurrencyModel.SC} {c q x : Nat}, Ern.ConcurrencyModel.DependPreC s c q x → (s.view c).Active x
```

`Ern.ConcurrencyModel.DependPreC.anchorOrder` (`Ern.ConcurrencyModel.Steps`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.ConcurrencyModel.SC} {c q x : Nat},
  Ern.ConcurrencyModel.DependPreC s c q x → Ern.ConcurrencyModel.EffAnchorOKC s x ((s.view c).pframe q)
```

`Ern.ConcurrencyModel.LifetimeOrdered.before_end` (`Ern.ConcurrencyModel.SafeTrace`), axiomes `[propext]`

```lean
∀ {E U V S : Type} {lbls : List Ern.ConcurrencyModel.Label} {K : Ern.ConcurrencyModel.StepEvents E}
  {G : Ern.ConcurrencyModel.Events.Graph E Nat U V S} {D : Ern.ConcurrencyModel.AccessData G lbls K},
  Ern.ConcurrencyModel.LifetimeOrdered G D → ∀ (a v : E), G.IsAcc a → G.EndOf v (D.sid a) → G.HB a v
```

`Ern.ConcurrencyModel.PreservationAux.view_facts` (`Ern.ConcurrencyModel.Preservation`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.ConcurrencyModel.SC},
  Ern.ConcurrencyModel.KInvCA s →
    ∀ {c : Nat},
      s.Live c →
        Ern.MemoryModel.Access.WF3 (s.view c) ∧
          Ern.MemoryModel.Access.Inv3base (s.view c) ∧
            Ern.MemoryModel.Access.NoDangling (s.view c) ∧
              Ern.MemoryModel.Access.RootHeldConv (s.view c) ∧ Ern.MemoryModel.Access.HeldAnchored (s.view c)
```

`Ern.ConcurrencyModel.SC.view_set` (`Ern.ConcurrencyModel.Library`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.ConcurrencyModel.SC} {c : Nat} {t : Ern.MemoryModel.Access.S3},
  s.Live c → t.F = (s.view c).F → (s.set t).view c = t
```

`Ern.ConcurrencyModel.SafeConcurrentTrace.consistent` (`Ern.ConcurrencyModel.SafeTrace`), axiomes `[propext, Quot.sound]`

```lean
∀ {E U V S : Type} {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared}
  {L : Ern.ConcurrencyModel.MutexLayout} {R : Ern.ConcurrencyModel.CtlOrders}
  {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}
  {lbls : List Ern.ConcurrencyModel.Label} {G : Ern.ConcurrencyModel.Events.Graph E Nat U V S}
  {K : Ern.ConcurrencyModel.StepEvents E} {D : Ern.ConcurrencyModel.AccessData G lbls K},
  Ern.ConcurrencyModel.SafeConcurrentTrace pm ks L R σ lbls G K D → G.EventConsistent
```

`Ern.ConcurrencyModel.SafeConcurrentTrace.lifetime` (`Ern.ConcurrencyModel.SafeTrace`), axiomes `[propext, Quot.sound]`

```lean
∀ {E U V S : Type} {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared}
  {L : Ern.ConcurrencyModel.MutexLayout} {R : Ern.ConcurrencyModel.CtlOrders}
  {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}
  {lbls : List Ern.ConcurrencyModel.Label} {G : Ern.ConcurrencyModel.Events.Graph E Nat U V S}
  {K : Ern.ConcurrencyModel.StepEvents E} {D : Ern.ConcurrencyModel.AccessData G lbls K},
  Ern.ConcurrencyModel.SafeConcurrentTrace pm ks L R σ lbls G K D → Ern.ConcurrencyModel.LifetimeOrdered G D
```

`Ern.ConcurrencyModel.StorePreC.derivedHeld` (`Ern.ConcurrencyModel.Steps`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.ConcurrencyModel.SC} {c a p : Nat},
  Ern.ConcurrencyModel.StorePreC s c a p →
    Ern.MemoryModel.Access.OptP (s.view c).A[a]?
      (fun y => y.active = true ∧ y.origin ≠ none ∧ y.holder = Ern.MemoryModel.Access.Holder.frame (s.view c).top) False
```

`Ern.ConcurrencyModel.StorePreC.usable` (`Ern.ConcurrencyModel.Steps`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.ConcurrencyModel.SC} {c a p : Nat}, Ern.ConcurrencyModel.StorePreC s c a p → (s.view c).Usable p
```

`Ern.ConcurrencyModel.TransferPreC.dstUsable` (`Ern.ConcurrencyModel.Steps`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c src dst : Nat},
  Ern.ConcurrencyModel.TransferPreC k s c src dst → (s.view c).Usable dst
```

`Ern.ConcurrencyModel.TransferPreC.srcUsable` (`Ern.ConcurrencyModel.Steps`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c src dst : Nat},
  Ern.ConcurrencyModel.TransferPreC k s c src dst → (s.view c).Usable src
```

`Ern.ConcurrencyModel.init_inv` (`Ern.ConcurrencyModel.Reachable`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {statics : Ern.MemoryModel.Access.Statics},
  Ern.MemoryModel.Access.DDSound k →
    Ern.MemoryModel.Access.StaticsOK statics →
      ∀ (L : Ern.ConcurrencyModel.MutexLayout),
        Ern.ConcurrencyModel.KInvCA (Ern.ConcurrencyModel.SC.ofS3 (Ern.MemoryModel.Access.S3.init statics)) ∧
          Ern.ConcurrencyModel.LibInv L (Ern.ConcurrencyModel.SC.ofS3 (Ern.MemoryModel.Access.S3.init statics), [], [])
```

`Ern.ConcurrencyModel.lstep_kInvCA` (`Ern.ConcurrencyModel.Reachable`), axiomes `[propext, Quot.sound]`

```lean
∀ {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout} {lbl : Ern.ConcurrencyModel.Label}
  {st st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg},
  Ern.MemoryModel.Access.DDSound ks.toK →
    Ern.ConcurrencyModel.LStep ks L lbl st st' →
      Ern.ConcurrencyModel.KInvCA st.fst → Ern.ConcurrencyModel.KInvCA st'.fst
```

`Ern.ConcurrencyModel.opStepC_live` (`Ern.ConcurrencyModel.Steps`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {op : Ern.MemoryModel.Access.KernelOp} {c : Nat} {s s' : Ern.ConcurrencyModel.SC},
  Ern.ConcurrencyModel.opStepC k op c s (Ern.MemoryModel.Access.Outcome3.ok s') → s.Live c
```

`Ern.ConcurrencyModel.testKS_dd` (`Ern.ConcurrencyModel.WitnessBase`), axiomes `[]`

```lean
∀ (sm : List Nat) (d : Nat → Option Ern.ConcurrencyModel.Discipline) (cc : List Nat → Option (List Nat)),
  Ern.MemoryModel.Access.DDSound (Ern.ConcurrencyModel.testKS sm d cc).toK
```

`Ern.ConcurrencyModel.witness_s8_twin` (`Ern.ConcurrencyModel.WitnessSafeShared`), axiomes `[propext, Classical.choice, Quot.sound]`

```lean
∀ {pm : Ern.ConcurrencyModel.ProviderMeta},
  Ern.ConcurrencyModel.SafeConcurrentTrace pm Ern.ConcurrencyModel.kAtomic Ern.ConcurrencyModel.mutexLayout
      Ern.ConcurrencyModel.refOrders Ern.ConcurrencyModel.s8tσ Ern.ConcurrencyModel.s8tL
      Ern.ConcurrencyModel.s8tG.toGraph Ern.ConcurrencyModel.s8tK Ern.ConcurrencyModel.s8tD ∧
    Ern.ConcurrencyModel.CorrQ1 Ern.ConcurrencyModel.s8tG.toGraph Ern.ConcurrencyModel.s8tL Ern.ConcurrencyModel.s8tK
        Ern.ConcurrencyModel.s8tD ∧
      Ern.ConcurrencyModel.CorrQ2 Ern.ConcurrencyModel.kAtomic Ern.ConcurrencyModel.mutexLayout
          Ern.ConcurrencyModel.refOrders Ern.ConcurrencyModel.s8tσ Ern.ConcurrencyModel.s8tL
          Ern.ConcurrencyModel.s8tG.toGraph Ern.ConcurrencyModel.s8tK Ern.ConcurrencyModel.s8tD ∧
        Ern.ConcurrencyModel.CorrQ3 Ern.ConcurrencyModel.s8tD ∧
          Ern.ConcurrencyModel.CorrQ4 Ern.ConcurrencyModel.kAtomic Ern.ConcurrencyModel.mutexLayout
              Ern.ConcurrencyModel.refOrders Ern.ConcurrencyModel.s8tσ Ern.ConcurrencyModel.s8tL
              Ern.ConcurrencyModel.s8tK ∧
            Ern.ConcurrencyModel.CtlAtomic Ern.ConcurrencyModel.kAtomic Ern.ConcurrencyModel.mutexLayout
                Ern.ConcurrencyModel.s8tσ Ern.ConcurrencyModel.s8tL ∧
              Ern.ConcurrencyModel.s8tG.toGraph.HB 4 11 ∧ ∀ (a b : Fin 12), ¬Ern.ConcurrencyModel.s8tG.toGraph.Race a b
```

`Ern.Corpus.KD.ddSound` (`Ern.Corpus.Runner`), axiomes `[]`

```lean
∀ (d : Ern.Corpus.KD), Ern.MemoryModel.Access.DDSound d.toK
```

`Ern.Corpus.RunsTo.reach` (`Ern.Corpus.Runner`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} [inst : (r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')]
  [inst_1 : DecidablePred k.SharedMutable] [inst_2 : DecidablePred k.Pinned] [inst_3 : DecidablePred k.ExternalDone]
  [inst_4 : DecidablePred k.Deallocable] [inst_5 : (p a : Nat) → Decidable (k.FreeCompat p a)]
  [inst_6 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (k.Satisfiable p ls s)]
  {statics : Ern.MemoryModel.Access.Statics} {os : List Ern.Corpus.Op} {L : Ern.MemoryModel.Arena.LState},
  Ern.Corpus.RunsTo k statics os L → Ern.MemoryModel.Access.Reachable k statics L.kern
```

`Ern.Corpus.lstep_sound` (`Ern.Corpus.Runner`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} [inst : (r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')]
  [inst_1 : DecidablePred k.SharedMutable] [inst_2 : DecidablePred k.Pinned] [inst_3 : DecidablePred k.ExternalDone]
  [inst_4 : DecidablePred k.Deallocable] [inst_5 : (p a : Nat) → Decidable (k.FreeCompat p a)]
  [inst_6 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (k.Satisfiable p ls s)]
  (L : Ern.MemoryModel.Arena.LState) (o : Ern.Corpus.Op), Ern.Corpus.OpRel k L o (Ern.Corpus.lstep k L o)
```

`Ern.Corpus.oks` (`Ern.Corpus.Runner`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} [inst : (r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')]
  [inst_1 : DecidablePred k.SharedMutable] [inst_2 : DecidablePred k.Pinned] [inst_3 : DecidablePred k.ExternalDone]
  [inst_4 : DecidablePred k.Deallocable] [inst_5 : (p a : Nat) → Decidable (k.FreeCompat p a)]
  [inst_6 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (k.Satisfiable p ls s)]
  {L : Ern.MemoryModel.Arena.LState} {o : Ern.Corpus.Op},
  Ern.Corpus.verdictOf (Ern.Corpus.lstep k L o) = Ern.Corpus.Verdict.ok →
    Ern.Corpus.OpRel k L o (Ern.MemoryModel.Access.Outcome3.ok (Ern.Corpus.next k L o))
```

`Ern.Corpus.rejects` (`Ern.Corpus.Runner`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} [inst : (r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')]
  [inst_1 : DecidablePred k.SharedMutable] [inst_2 : DecidablePred k.Pinned] [inst_3 : DecidablePred k.ExternalDone]
  [inst_4 : DecidablePred k.Deallocable] [inst_5 : (p a : Nat) → Decidable (k.FreeCompat p a)]
  [inst_6 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (k.Satisfiable p ls s)]
  {L : Ern.MemoryModel.Arena.LState} {o : Ern.Corpus.Op},
  Ern.Corpus.verdictOf (Ern.Corpus.lstep k L o) = Ern.Corpus.Verdict.reject →
    Ern.Corpus.OpRel k L o Ern.MemoryModel.Access.Outcome3.reject
```

`Ern.Corpus.runsTo` (`Ern.Corpus.Runner`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} [inst : (r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')]
  [inst_1 : DecidablePred k.SharedMutable] [inst_2 : DecidablePred k.Pinned] [inst_3 : DecidablePred k.ExternalDone]
  [inst_4 : DecidablePred k.Deallocable] [inst_5 : (p a : Nat) → Decidable (k.FreeCompat p a)]
  [inst_6 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (k.Satisfiable p ls s)]
  {statics : Ern.MemoryModel.Access.Statics} {os : List Ern.Corpus.Op},
  (Ern.Corpus.lrun k (Ern.MemoryModel.Arena.LState.init statics) os).isSome = true → Ern.Corpus.Runs k statics os
```

`Ern.MemoryModel.Access.Alloc.A_lt` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape} {j : Nat},
  j < s.A.length → (Ern.MemoryModel.Access.allocEff s ow ls).A[j]? = s.A[j]?
```

`Ern.MemoryModel.Access.Alloc.allocA_get` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {pr ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.AllocStatic k s pr ow ls →
    ∀ {j : Nat} {z : Ern.MemoryModel.Access.Authority},
      (Ern.MemoryModel.Access.allocEff s ow ls).A[j]? = some z →
        j < s.A.length ∧ s.A[j]? = some z ∨
          j = s.A.length ∧
            z =
              { mode := Ern.MemoryModel.Access.Mode.modify, origin := none,
                footprint := Ern.MemoryModel.Access.footprint (Ern.MemoryModel.Access.allocP s ow ls) s.P.length,
                holder := Ern.MemoryModel.Access.Holder.place ow, active := true }
```

`Ern.MemoryModel.Access.Alloc.allocEff_A` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {pr ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.AllocStatic k s pr ow ls →
    (Ern.MemoryModel.Access.allocEff s ow ls).A =
      s.A ++
        [{ mode := Ern.MemoryModel.Access.Mode.modify, origin := none,
            footprint := Ern.MemoryModel.Access.footprint (Ern.MemoryModel.Access.allocP s ow ls) s.P.length,
            holder := Ern.MemoryModel.Access.Holder.place ow, active := true }]
```

`Ern.MemoryModel.Access.Alloc.allocP_get` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape} {q : Nat}
  {pl : Ern.MemoryModel.Access.Place},
  (Ern.MemoryModel.Access.allocP s ow ls)[q]? = some pl →
    q < s.P.length ∧ s.P[q]? = some pl ∨
      s.P.length ≤ q ∧
        q < s.P.length + List.length ls ∧
          (pl.parent = ls.toShape[q - s.P.length]?.bind fun x => x.fst) ∧
            pl.owner = Ern.MemoryModel.Access.Holder.place ow
```

`Ern.MemoryModel.Access.Alloc.allocP_len` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (ow : Nat) (ls : Ern.MemoryModel.Access.LocalShape),
  (Ern.MemoryModel.Access.allocP s ow ls).length = s.P.length + List.length ls
```

`Ern.MemoryModel.Access.Alloc.allocP_lt` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape} {q : Nat},
  q < s.P.length → (Ern.MemoryModel.Access.allocP s ow ls)[q]? = s.P[q]?
```

`Ern.MemoryModel.Access.Alloc.allocP_root` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {pr ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.AllocStatic k s pr ow ls →
    (Ern.MemoryModel.Access.allocP s ow ls)[s.P.length]? =
      some
        { parent := none, owner := Ern.MemoryModel.Access.Holder.place ow,
          kind := (Option.map (fun x => x.snd.snd) ls.toShape[0]?).getD 0 }
```

`Ern.MemoryModel.Access.Alloc.ancs_eq` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {pr ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.AllocStatic k s pr ow ls → (Ern.MemoryModel.Access.allocEff s ow ls).ancs = s.ancs
```

`Ern.MemoryModel.Access.Alloc.chain_ge` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.ShapeOK s.P.length ls.toShape →
    ∀ (n q : Nat),
      q < n →
        s.P.length ≤ q →
          ∀ (x : Nat),
            x ∈
                Ern.MemoryModel.Access.chain (Ern.MemoryModel.Access.parentOf (Ern.MemoryModel.Access.allocP s ow ls))
                  q →
              s.P.length ≤ x
```

`Ern.MemoryModel.Access.Alloc.fp_new_ge` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape} {l : Nat},
  l ∈ Ern.MemoryModel.Access.footprint (Ern.MemoryModel.Access.allocP s ow ls) s.P.length → s.P.length ≤ l
```

`Ern.MemoryModel.Access.Alloc.parentOf_ge` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.ShapeOK s.P.length ls.toShape →
    ∀ {q r : Nat},
      s.P.length ≤ q →
        Ern.MemoryModel.Access.parentOf (Ern.MemoryModel.Access.allocP s ow ls) q = some r → s.P.length ≤ r ∧ r < q
```

`Ern.MemoryModel.Access.Alloc.partOf_old` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape} {l r : Nat},
  l < s.P.length →
    (Ern.MemoryModel.Access.partOf (Ern.MemoryModel.Access.allocP s ow ls) l r ↔ Ern.MemoryModel.Access.partOf s.P l r)
```

`Ern.MemoryModel.Access.Alloc.root_unique_new` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {pr ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.AllocStatic k s pr ow ls →
    ∀ {r : Nat},
      s.P.length ≤ r → Ern.MemoryModel.Access.RootPlace (Ern.MemoryModel.Access.allocP s ow ls) r → r = s.P.length
```

`Ern.MemoryModel.Access.Alloc.usable_back` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.WF3 s →
    ∀ {q : Nat}, (Ern.MemoryModel.Access.allocEff s ow ls).Usable q → q < s.P.length → s.Usable q
```

`Ern.MemoryModel.Access.Alloc.usable_new` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape},
  s.Usable ow →
    ∀ {q : Nat}, s.P.length ≤ q → q < s.P.length + List.length ls → (Ern.MemoryModel.Access.allocEff s ow ls).Usable q
```

`Ern.MemoryModel.Access.Alloc.usable_old` (`Ern.MemoryModel.Access.Preserve.Alloc`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {ow : Nat} {ls : Ern.MemoryModel.Access.LocalShape} {q : Nat},
  s.Usable q → (Ern.MemoryModel.Access.allocEff s ow ls).Usable q
```

`Ern.MemoryModel.Access.AllocStatic.nonempty` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {provider owner : Nat}
  {ls : Ern.MemoryModel.Access.LocalShape}, Ern.MemoryModel.Access.AllocStatic k s provider owner ls → ls ≠ []
```

`Ern.MemoryModel.Access.AllocStatic.oneRoot` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {provider owner : Nat}
  {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.AllocStatic k s provider owner ls → (Ern.MemoryModel.Access.rootIdx ls.toShape).length = 1
```

`Ern.MemoryModel.Access.AllocStatic.ownerRight` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {provider owner : Nat}
  {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.AllocStatic k s provider owner ls →
    Ern.MemoryModel.Access.HasRight s Ern.MemoryModel.Access.Mode.modify owner
```

`Ern.MemoryModel.Access.AllocStatic.ownerUsable` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {provider owner : Nat}
  {ls : Ern.MemoryModel.Access.LocalShape}, Ern.MemoryModel.Access.AllocStatic k s provider owner ls → s.Usable owner
```

`Ern.MemoryModel.Access.AllocStatic.providerInit` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {provider owner : Nat}
  {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.AllocStatic k s provider owner ls →
    ∀ (l : Nat), l ∈ Ern.MemoryModel.Access.footprint s.P provider → s.I l = Ern.MemoryModel.Access.InitSt.init
```

`Ern.MemoryModel.Access.AllocStatic.providerRight` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {provider owner : Nat}
  {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.AllocStatic k s provider owner ls →
    Ern.MemoryModel.Access.HasRight s Ern.MemoryModel.Access.Mode.modify provider ∨
      ∃ via,
        via ∈ List.range s.A.length ∧
          Ern.MemoryModel.Access.WriteSharedPre k s via (Ern.MemoryModel.Access.footprint s.P provider)
```

`Ern.MemoryModel.Access.AllocStatic.providerUsable` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {provider owner : Nat}
  {ls : Ern.MemoryModel.Access.LocalShape}, Ern.MemoryModel.Access.AllocStatic k s provider owner ls → s.Usable provider
```

`Ern.MemoryModel.Access.AllocStatic.shapeOK` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {provider owner : Nat}
  {ls : Ern.MemoryModel.Access.LocalShape},
  Ern.MemoryModel.Access.AllocStatic k s provider owner ls → Ern.MemoryModel.Access.ShapeOK s.P.length ls.toShape
```

`Ern.MemoryModel.Access.EndFree.Above.trans` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext]`

```lean
∀ {P : List Ern.MemoryModel.Access.Place} {a b c : Nat},
  Ern.MemoryModel.Access.EndFree.Above P a b →
    Ern.MemoryModel.Access.EndFree.Above P b c → Ern.MemoryModel.Access.EndFree.Above P a c
```

`Ern.MemoryModel.Access.EndFree.OnlyReleases.trans` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext]`

```lean
∀ {s s₁ s₂ : Ern.MemoryModel.Access.S3},
  Ern.MemoryModel.Access.EndFree.OnlyReleases s s₁ →
    Ern.MemoryModel.Access.EndFree.OnlyReleases s₁ s₂ → Ern.MemoryModel.Access.EndFree.OnlyReleases s s₂
```

`Ern.MemoryModel.Access.EndFree.cleanup_releases` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3), Ern.MemoryModel.Access.EndFree.OnlyReleases s (Ern.MemoryModel.Access.cleanup s)
```

`Ern.MemoryModel.Access.EndFree.cleanup_usable` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (q : Nat), (Ern.MemoryModel.Access.cleanup s).Usable q ↔ s.Usable q
```

`Ern.MemoryModel.Access.EndFree.dead_false` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {q : Nat}, s.Usable q → s.dead q = false
```

`Ern.MemoryModel.Access.EndFree.endUseS_releases` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (p : Nat),
  Ern.MemoryModel.Access.EndFree.OnlyReleases s (Ern.MemoryModel.Access.endUseS s p)
```

`Ern.MemoryModel.Access.EndFree.endUse_active` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {p j : Nat} {z : Ern.MemoryModel.Access.Authority},
  (Ern.MemoryModel.Access.endUseEff s p).A[j]? = some z →
    z.active = true →
      s.A[j]? = some z ∧
        ¬Ern.MemoryModel.Access.heldIn s.P p z.holder ∧
          Ern.MemoryModel.Access.HolderLive (Ern.MemoryModel.Access.endUseS s p) z.holder
```

`Ern.MemoryModel.Access.EndFree.not_ownedIn_chain` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3},
  Ern.MemoryModel.Access.WF3 s →
    ∀ {p q : Nat},
      s.Usable p → q = p ∨ Ern.MemoryModel.Access.EndFree.Above s.P p q → ¬Ern.MemoryModel.Access.OwnedIn s.P p q
```

`Ern.MemoryModel.Access.EndUsePre.access` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p : Nat},
  Ern.MemoryModel.Access.EndUsePre k s p →
    ∃ g,
      g ∈ List.range s.A.length ∧
        Ern.MemoryModel.Access.Grounds s Ern.MemoryModel.Access.Mode.modify p g ∧
          ∀ (j : Nat),
            j ∈ List.range s.A.length →
              Ern.MemoryModel.Access.RightChain s g j ∨ Ern.MemoryModel.Access.EndUseAccessOK s p j
```

`Ern.MemoryModel.Access.EndUsePre.anchors` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p : Nat},
  Ern.MemoryModel.Access.EndUsePre k s p →
    ∀ (q : Nat),
      q ∈ List.range s.P.length →
        (Ern.MemoryModel.Access.endUseS s p).Usable q →
          ∀ (x : Nat), x ∈ (Ern.MemoryModel.Access.endUseS s p).D q → Ern.MemoryModel.Access.EndUseAnchorOK s p x
```

`Ern.MemoryModel.Access.EndUsePre.notPinned` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p : Nat},
  Ern.MemoryModel.Access.EndUsePre k s p →
    ∀ (l : Nat), l ∈ List.range s.P.length → Ern.MemoryModel.Access.EndingLeaf s p l → s.pin l = false ∧ ¬k.Pinned l
```

`Ern.MemoryModel.Access.EndUsePre.usable` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p : Nat},
  Ern.MemoryModel.Access.EndUsePre k s p → s.Usable p
```

`Ern.MemoryModel.Access.FreePre.access` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p auth : Nat},
  Ern.MemoryModel.Access.FreePre k s p auth →
    ∃ g,
      g ∈ List.range s.A.length ∧
        Ern.MemoryModel.Access.Grounds s Ern.MemoryModel.Access.Mode.modify p g ∧
          ∀ (j : Nat),
            j ∈ List.range s.A.length →
              Ern.MemoryModel.Access.RightChain s g j ∨ Ern.MemoryModel.Access.FreeAccessOK s p j
```

`Ern.MemoryModel.Access.FreePre.anchors` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p auth : Nat},
  Ern.MemoryModel.Access.FreePre k s p auth →
    ∀ (q : Nat),
      q ∈ List.range s.P.length →
        (Ern.MemoryModel.Access.freeS s p).Usable q → ∀ (x : Nat), x ∈ s.D q → Ern.MemoryModel.Access.FreeAnchorOK s p x
```

`Ern.MemoryModel.Access.FreePre.deallocable` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p auth : Nat},
  Ern.MemoryModel.Access.FreePre k s p auth → k.Deallocable p
```

`Ern.MemoryModel.Access.FreePre.freeCompat` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p auth : Nat},
  Ern.MemoryModel.Access.FreePre k s p auth → k.FreeCompat p auth
```

`Ern.MemoryModel.Access.FreePre.keptDesc` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p auth : Nat},
  Ern.MemoryModel.Access.FreePre k s p auth →
    ∀ (a : Nat),
      a ∈ List.range s.A.length →
        ∀ (j : Nat),
          j ∈ List.range s.A.length →
            s.Active a →
              ¬(Ern.MemoryModel.Access.freeEff s p).Active a →
                a ∈ s.ancs j → ¬(Ern.MemoryModel.Access.freeEff s p).Active j
```

`Ern.MemoryModel.Access.FreePre.notPinned` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p auth : Nat},
  Ern.MemoryModel.Access.FreePre k s p auth →
    ∀ (l : Nat), l ∈ List.range s.P.length → Ern.MemoryModel.Access.FreedLeaf s p l → s.pin l = false ∧ ¬k.Pinned l
```

`Ern.MemoryModel.Access.FreePre.ownedRoot` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p auth : Nat},
  Ern.MemoryModel.Access.FreePre k s p auth → Ern.MemoryModel.Access.OwnedRoot s p
```

`Ern.MemoryModel.Access.FreePre.right` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {p auth : Nat},
  Ern.MemoryModel.Access.FreePre k s p auth → Ern.MemoryModel.Access.HasRight s Ern.MemoryModel.Access.Mode.modify p
```

`Ern.MemoryModel.Access.Guarded.ok_iff` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[]`

```lean
∀ {σ : Type} {Pre : Prop} {eff s' : σ},
  Ern.MemoryModel.Access.Guarded Pre eff (Ern.MemoryModel.Access.Outcome3.ok s') ↔ Pre ∧ s' = eff
```

`Ern.MemoryModel.Access.Mode.le_refl` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext]`

```lean
∀ (m : Ern.MemoryModel.Access.Mode), m.le m
```

`Ern.MemoryModel.Access.ReleasePre.active` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {a : Nat}, Ern.MemoryModel.Access.ReleasePre s a → s.Active a
```

`Ern.MemoryModel.Access.ReleasePre.derived` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {a : Nat},
  Ern.MemoryModel.Access.ReleasePre s a → Ern.MemoryModel.Access.OptP s.A[a]? (fun y => y.origin ≠ none) False
```

`Ern.MemoryModel.Access.S3.Usable.congr` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext]`

```lean
∀ {s s' : Ern.MemoryModel.Access.S3}, s'.P = s.P → s'.F = s.F → s'.dead = s.dead → ∀ {q : Nat}, s'.Usable q ↔ s.Usable q
```

`Ern.MemoryModel.Access.S3.Usable.lt` (`Ern.MemoryModel.Access.Basic`), axiomes `[propext]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {q : Nat}, s.Usable q → q < s.P.length
```

`Ern.MemoryModel.Access.S3.Usable.mono` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext]`

```lean
∀ {s s' : Ern.MemoryModel.Access.S3},
  s'.P = s.P →
    (∀ (f : Nat), f ∈ s'.F → f ∈ s.F) →
      (∀ (q : Nat), s'.dead q = false → s.dead q = false) → ∀ {q : Nat}, s'.Usable q → s.Usable q
```

`Ern.MemoryModel.Access.S3.mk.injEq` (`Ern.MemoryModel.Access.Basic`), axiomes `[propext]`

```lean
∀ (F : Ern.MemoryModel.Access.Frames) (nF : Nat) (P : List Ern.MemoryModel.Access.Place)
  (I : Nat → Ern.MemoryModel.Access.InitSt) (A : List Ern.MemoryModel.Access.Authority) (D : Nat → List Nat)
  (dead : Nat → Bool) (pins : List Ern.MemoryModel.Access.PinOb) (F_1 : Ern.MemoryModel.Access.Frames) (nF_1 : Nat)
  (P_1 : List Ern.MemoryModel.Access.Place) (I_1 : Nat → Ern.MemoryModel.Access.InitSt)
  (A_1 : List Ern.MemoryModel.Access.Authority) (D_1 : Nat → List Nat) (dead_1 : Nat → Bool)
  (pins_1 : List Ern.MemoryModel.Access.PinOb),
  ({ F := F, nF := nF, P := P, I := I, A := A, D := D, dead := dead, pins := pins } =
      { F := F_1, nF := nF_1, P := P_1, I := I_1, A := A_1, D := D_1, dead := dead_1, pins := pins_1 }) =
    (F = F_1 ∧ nF = nF_1 ∧ P = P_1 ∧ I = I_1 ∧ A = A_1 ∧ D = D_1 ∧ dead = dead_1 ∧ pins = pins_1)
```

`Ern.MemoryModel.Access.S3.pin_congr` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ {s s' : Ern.MemoryModel.Access.S3}, s'.pins = s.pins → s'.pin = s.pin
```

`Ern.MemoryModel.Access.S3.pin_iff` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {l : Nat},
  s.pin l = true ↔ ∃ i ob, s.pins[i]? = some ob ∧ ob.active = true ∧ l ∈ ob.leaves
```

`Ern.MemoryModel.Access.StorePre.derivedHeld` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {a p : Nat},
  Ern.MemoryModel.Access.StorePre s a p →
    Ern.MemoryModel.Access.OptP s.A[a]?
      (fun y => y.active = true ∧ y.origin ≠ none ∧ y.holder = Ern.MemoryModel.Access.Holder.frame s.top) False
```

`Ern.MemoryModel.Access.TransferPre.dstUsable` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {src dst : Nat},
  Ern.MemoryModel.Access.TransferPre k s src dst → s.Usable dst
```

`Ern.MemoryModel.Access.WF3.footprints` (`Ern.MemoryModel.Access.Invariants`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3},
  Ern.MemoryModel.Access.WF3 s →
    ∀ (a : Nat) (x : Ern.MemoryModel.Access.Authority),
      s.A[a]? = some x → ∀ (l : Nat), l ∈ x.footprint → l < s.P.length ∧ Ern.MemoryModel.Access.isLeaf s.P l
```

`Ern.MemoryModel.Access.WF3.frames` (`Ern.MemoryModel.Access.Invariants`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3},
  Ern.MemoryModel.Access.WF3 s → s.F ≠ [] ∧ List.Nodup s.F ∧ ∀ (f : Nat), f ∈ s.F → f < s.nF
```

`Ern.MemoryModel.Access.WF3.holders` (`Ern.MemoryModel.Access.Invariants`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3},
  Ern.MemoryModel.Access.WF3 s →
    ∀ (a : Nat) (y : Ern.MemoryModel.Access.Authority),
      s.A[a]? = some y → y.active = true → Ern.MemoryModel.Access.HolderLive s y.holder
```

`Ern.MemoryModel.Access.WF3.owners` (`Ern.MemoryModel.Access.Invariants`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3},
  Ern.MemoryModel.Access.WF3 s →
    (∀ (q : Nat) (pl : Ern.MemoryModel.Access.Place) (f : Nat),
        s.P[q]? = some pl → pl.owner = Ern.MemoryModel.Access.Holder.frame f → f < s.nF) ∧
      (∀ (q : Nat) (pl : Ern.MemoryModel.Access.Place) (o : Nat),
          s.P[q]? = some pl → pl.owner = Ern.MemoryModel.Access.Holder.place o → o < s.P.length) ∧
        ∀ (q : Nat), s.Usable q → ∃ f, Ern.MemoryModel.Access.FrameOf s q f ∧ f ∈ s.F
```

`Ern.MemoryModel.Access.WF3.rootHeld` (`Ern.MemoryModel.Access.Invariants`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3}, Ern.MemoryModel.Access.WF3 s → Ern.MemoryModel.Access.RootHeld s
```

`Ern.MemoryModel.Access.WriteSharedPre.depsValid` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {a : Nat} {ls : List Nat},
  Ern.MemoryModel.Access.WriteSharedPre k s a ls → ∀ (l : Nat), l ∈ ls → Ern.MemoryModel.Access.DepsValid s l
```

`Ern.MemoryModel.Access.WriteSharedPre.effectivePresent` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {a : Nat} {ls : List Nat},
  Ern.MemoryModel.Access.WriteSharedPre k s a ls → ∀ (l : Nat), l ∈ ls → Ern.MemoryModel.Access.effective s a l ≠ none
```

`Ern.MemoryModel.Access.WriteSharedPre.exercisable` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {a : Nat} {ls : List Nat},
  Ern.MemoryModel.Access.WriteSharedPre k s a ls → s.ExercisableAt a Ern.MemoryModel.Access.Mode.observe
```

`Ern.MemoryModel.Access.WriteSharedPre.shared` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {a : Nat} {ls : List Nat},
  Ern.MemoryModel.Access.WriteSharedPre k s a ls → ∀ (l : Nat), l ∈ ls → k.SharedMutable l
```

`Ern.MemoryModel.Access.WriteSharedPre.usable` (`Ern.MemoryModel.Access.Ops`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s : Ern.MemoryModel.Access.S3} {a : Nat} {ls : List Nat},
  Ern.MemoryModel.Access.WriteSharedPre k s a ls → ∀ (l : Nat), l ∈ ls → Ern.MemoryModel.Access.LeafOfUsable s l
```

`Ern.MemoryModel.Access.chainF.eq_def` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[]`

```lean
∀ (org : Nat → Option Nat) (x x_1 : Nat),
  Ern.MemoryModel.Access.chainF org x x_1 =
    match x, x_1 with
    | 0, x => []
    | k.succ, i =>
      match org i with
      | some o => if o < i then o :: Ern.MemoryModel.Access.chainF org k o else []
      | none => []
```

`Ern.MemoryModel.Access.chain_cons` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ {org : Nat → Option Nat} {i o : Nat},
  org i = some o → o < i → Ern.MemoryModel.Access.chain org i = o :: Ern.MemoryModel.Access.chain org o
```

`Ern.MemoryModel.Access.chain_lt` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext]`

```lean
∀ {org : Nat → Option Nat} {i j : Nat}, j ∈ Ern.MemoryModel.Access.chain org i → j < i
```

`Ern.MemoryModel.Access.chain_none` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext]`

```lean
∀ {org : Nat → Option Nat} {i : Nat}, org i = none → Ern.MemoryModel.Access.chain org i = []
```

`Ern.MemoryModel.Access.corr_partOf` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3},
  Ern.MemoryModel.Access.WF3 s →
    ∀ {src dst : Nat},
      dst < s.P.length →
        ∀ (n r r' : Nat),
          r < n → Ern.MemoryModel.Access.corr s.P src dst r = some r' → Ern.MemoryModel.Access.partOf s.P r' dst
```

`Ern.MemoryModel.Access.effOf_cases` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext]`

```lean
∀ {m m' : Ern.MemoryModel.Access.Mode} {ds : List Ern.MemoryModel.Access.Mode},
  Ern.MemoryModel.Access.effOf m ds = some m' →
    ds = [] ∧ m' = m ∨ ds ≠ [] ∧ ¬Ern.MemoryModel.Access.Mode.modify ∈ ds ∧ m' = Ern.MemoryModel.Access.Mode.observe
```

`Ern.MemoryModel.Access.effective_exclusive` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3},
  Ern.MemoryModel.Access.I1 s →
    ∀ {a b p : Nat},
      a ≠ b →
        Ern.MemoryModel.Access.effective s a p = some Ern.MemoryModel.Access.Mode.modify →
          Ern.MemoryModel.Access.effective s b p = none
```

`Ern.MemoryModel.Access.effective_some` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {a p : Nat} {m : Ern.MemoryModel.Access.Mode},
  Ern.MemoryModel.Access.effective s a p = some m →
    ∃ x,
      s.A[a]? = some x ∧
        x.active = true ∧
          p ∈ x.footprint ∧ Ern.MemoryModel.Access.effOf x.mode (Ern.MemoryModel.Access.descModes s a p) = some m
```

`Ern.MemoryModel.Access.endUse_owned_dead` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s s' : Ern.MemoryModel.Access.S3} {p q : Nat},
  Ern.MemoryModel.Access.EndUseStep k p s (Ern.MemoryModel.Access.Outcome3.ok s') →
    Ern.MemoryModel.Access.OwnedIn s.P p q → s'.dead q = true ∧ ¬s'.Usable q
```

`Ern.MemoryModel.Access.endUse_uninit` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s s' : Ern.MemoryModel.Access.S3} {p : Nat},
  Ern.MemoryModel.Access.EndUseStep k p s (Ern.MemoryModel.Access.Outcome3.ok s') →
    ∀ (l : Nat), l ∈ Ern.MemoryModel.Access.footprint s.P p → s'.I l = Ern.MemoryModel.Access.InitSt.uninit
```

`Ern.MemoryModel.Access.footprint_congr` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ {P P' : List Ern.MemoryModel.Access.Place},
  P'.length = P.length →
    Ern.MemoryModel.Access.parentOf P' = Ern.MemoryModel.Access.parentOf P →
      ∀ (q : Nat), Ern.MemoryModel.Access.footprint P' q = Ern.MemoryModel.Access.footprint P q
```

`Ern.MemoryModel.Access.free_preserves` (`Ern.MemoryModel.Access.Preserve.EndFree`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {s s' : Ern.MemoryModel.Access.S3} {p auth : Nat},
  Ern.MemoryModel.Access.KInv s →
    Ern.MemoryModel.Access.FreeStep k p auth s (Ern.MemoryModel.Access.Outcome3.ok s') → Ern.MemoryModel.Access.KInv s'
```

`Ern.MemoryModel.Access.lt_of_getElem?` (`Ern.MemoryModel.Access.Basic`), axiomes `[propext]`

```lean
∀ {α : Type} {l : List α} {i : Nat} {x : α}, l[i]? = some x → i < l.length
```

`Ern.MemoryModel.Access.mem_chain` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ {org : Nat → Option Nat} {i x : Nat},
  x ∈ Ern.MemoryModel.Access.chain org i →
    ∃ o, org i = some o ∧ o < i ∧ (x = o ∨ x ∈ Ern.MemoryModel.Access.chain org o)
```

`Ern.MemoryModel.Access.mem_descModes` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ {s : Ern.MemoryModel.Access.S3} {a p : Nat} {m : Ern.MemoryModel.Access.Mode},
  m ∈ Ern.MemoryModel.Access.descModes s a p ↔
    ∃ j y, s.A[j]? = some y ∧ y.active = true ∧ p ∈ y.footprint ∧ a ∈ s.ancs j ∧ y.mode = m
```

`Ern.MemoryModel.Access.mem_footprint` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ {P : List Ern.MemoryModel.Access.Place} {q l : Nat},
  l ∈ Ern.MemoryModel.Access.footprint P q ↔
    l < P.length ∧ Ern.MemoryModel.Access.isLeaf P l ∧ Ern.MemoryModel.Access.partOf P l q
```

`Ern.MemoryModel.Access.pins_allocEff` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (owner : Nat) (ls : Ern.MemoryModel.Access.LocalShape),
  (Ern.MemoryModel.Access.allocEff s owner ls).pins = s.pins
```

`Ern.MemoryModel.Access.pins_endUseEff` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (p : Nat), (Ern.MemoryModel.Access.endUseEff s p).pins = s.pins
```

`Ern.MemoryModel.Access.pins_releaseEff` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (a : Nat), (Ern.MemoryModel.Access.releaseEff s a).pins = s.pins
```

`Ern.MemoryModel.Access.pins_storeEff` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (a p : Nat), (Ern.MemoryModel.Access.storeEff s a p).pins = s.pins
```

`Ern.MemoryModel.Access.pins_unpinEff` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (o i : Nat),
  (Ern.MemoryModel.Access.unpinEff s o).pins[i]? =
    if o = i then Option.map (fun ob => { place := ob.place, leaves := ob.leaves, active := false }) s.pins[i]?
    else s.pins[i]?
```

`Ern.MemoryModel.Access.reachable_kinv` (`Ern.MemoryModel.Access.Main`), axiomes `[propext, Quot.sound]`

```lean
∀ {k : Ern.MemoryModel.Access.K} {statics : Ern.MemoryModel.Access.Statics} {s : Ern.MemoryModel.Access.S3},
  Ern.MemoryModel.Access.DDSound k →
    Ern.MemoryModel.Access.StaticsOK statics →
      Ern.MemoryModel.Access.Reachable k statics s → Ern.MemoryModel.Access.KInv s
```

`Ern.MemoryModel.Access.transfer_A_get` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (src dst j : Nat),
  (Ern.MemoryModel.Access.transferEff s src dst).A[j]? =
    Option.map
      (fun y =>
        if Ern.MemoryModel.Access.heldIn s.P src y.holder then
          { mode := y.mode, origin := y.origin, footprint := y.footprint,
            holder := Ern.MemoryModel.Access.mvTo s.P src dst y.holder, active := y.active }
        else y)
      s.A[j]?
```

`Ern.MemoryModel.Access.transfer_P_get` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (src dst q : Nat),
  (Ern.MemoryModel.Access.transferEff s src dst).P[q]? =
    Option.map
      (fun pl =>
        if Ern.MemoryModel.Access.heldIn s.P src pl.owner then
          { parent := pl.parent, owner := Ern.MemoryModel.Access.mvTo s.P src dst pl.owner, kind := pl.kind }
        else pl)
      s.P[q]?
```

`Ern.MemoryModel.Access.transfer_len` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (src dst : Nat), (Ern.MemoryModel.Access.transferEff s src dst).P.length = s.P.length
```

`Ern.MemoryModel.Access.transfer_parentOf` (`Ern.MemoryModel.Access.Lemmas`), axiomes `[propext, Quot.sound]`

```lean
∀ (s : Ern.MemoryModel.Access.S3) (src dst : Nat),
  Ern.MemoryModel.Access.parentOf (Ern.MemoryModel.Access.transferEff s src dst).P = Ern.MemoryModel.Access.parentOf s.P
```


### Jalons 1 et 2 et formalisation de B1 (présents à `T2`)

11 théorèmes.

`Ern.ControlFlow.IExec.fail?_sound` (`Ern.ControlFlow.Exec`), axiomes `[]`

```lean
∀ {I : Ern.ControlFlow.OpInterface} (self : Ern.ControlFlow.IExec I) {r : I.Req} {c : Nat} {o : I.Obs r} {st : I.State},
  self.fail? r c o st = true → I.fail r c o st
```

`Ern.ControlFlow.IExec.step?_sound` (`Ern.ControlFlow.Exec`), axiomes `[]`

```lean
∀ {I : Ern.ControlFlow.OpInterface} (self : Ern.ControlFlow.IExec I) {r : I.Req} {c : Nat} {o : I.Obs r}
  {st st' : I.State}, self.step? r c o st = some st' → I.step r c o st st'
```

`Ern.ControlFlow.OpInterface.Regular.exit_noFail` (`Ern.ControlFlow.Interface`), axiomes `[]`

```lean
∀ {I : Ern.ControlFlow.OpInterface},
  I.Regular → ∀ (c : Nat) (o : I.Obs I.exitReq) (st : I.State), ¬I.fail I.exitReq c o st
```

`Ern.ControlFlow.OpInterface.Regular.finish_noFail` (`Ern.ControlFlow.Interface`), axiomes `[]`

```lean
∀ {I : Ern.ControlFlow.OpInterface},
  I.Regular → ∀ (c : Nat) (o : I.Obs I.finishReq) (st : I.State), ¬I.fail I.finishReq c o st
```

`Ern.ControlFlow.OpInterface.Regular.notEnabled_obs` (`Ern.ControlFlow.Interface`), axiomes `[]`

```lean
∀ {I : Ern.ControlFlow.OpInterface},
  I.Regular → ∀ (r : I.Req) (c : Nat) (o o' : I.Obs r) (st : I.State), I.notEnabled r c o st → I.notEnabled r c o' st
```

`Ern.ControlFlow.OpInterface.Regular.obsInhabited` (`Ern.ControlFlow.Interface`), axiomes `[]`

```lean
∀ {I : Ern.ControlFlow.OpInterface}, I.Regular → ∀ (r : I.Req), Nonempty (I.Obs r)
```

`Ern.ControlFlow.OpInterface.classes` (`Ern.ControlFlow.Interface`), axiomes `[]`

```lean
∀ (self : Ern.ControlFlow.OpInterface) (r : self.Req) (c : Nat) (o : self.Obs r) (st : self.State),
  Ern.ControlFlow.ExactlyOne4 (∃ st', self.step r c o st st') (self.fail r c o st) (self.reject r c o st)
    (self.notEnabled r c o st)
```

`Ern.ControlFlow.OpInterface.exit_kind` (`Ern.ControlFlow.Interface`), axiomes `[]`

```lean
∀ (self : Ern.ControlFlow.OpInterface), self.kind self.exitReq = Ern.ControlFlow.ReqKind.exit
```

`Ern.ControlFlow.OpInterface.finish_kind` (`Ern.ControlFlow.Interface`), axiomes `[]`

```lean
∀ (self : Ern.ControlFlow.OpInterface), self.kind self.finishReq = Ern.ControlFlow.ReqKind.finish
```

`Ern.ControlFlow.refFail?_sound` (`Ern.ControlFlow.RefExecutor`), axiomes `[propext, Quot.sound]`

```lean
∀ (ks : Ern.ConcurrencyModel.KShared) [inst : DecidablePred ks.SharedMutable]
  [inst_1 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)]
  {r : Ern.ControlFlow.RefReq} {c : Nat} {o : Ern.ControlFlow.RefObs r} {st : Ern.ControlFlow.RefState},
  Ern.ControlFlow.refFail? ks r c o st = true → Ern.ControlFlow.refFail ks r c st
```

`Ern.ControlFlow.refStep?_sound` (`Ern.ControlFlow.RefExecutor`), axiomes `[propext, Quot.sound]`

```lean
∀ (ks : Ern.ConcurrencyModel.KShared) (L : Ern.ConcurrencyModel.MutexLayout) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)]
  {r : Ern.ControlFlow.RefReq} {c : Nat} {o : Ern.ControlFlow.RefObs r} {st st' : Ern.ControlFlow.RefState},
  Ern.ControlFlow.refStep? ks L r c o st = some st' →
    Ern.ConcurrencyModel.LStep ks L (Ern.ControlFlow.refLabel r c o) st st'
```


## 7. Inventaires

### Obstacles à O13 et conjoint de `FreePre` qui échoue (A161)

`freeFailing` liste les conjoints qui échouent, dans l'ordre de `FreePre` (S1 §70) : `ownedRoot`, `deallocable`, `freeCompat`, `right`, `access`, `keptDesc`, `anchors`, `notPinned`. `freePre_iff_failing` : `FreePre` tient si et seulement si la liste est vide. Chaque ligne est un `reject` décidé par `FreeStep`, avec son jumeau `ok` par `Runs`.

| N° | Obstacle | Témoin (`Lot15`) | État, requête | Conjoints qui échouent | Jumeau `ok` |
|---|---|---|---|---|---|
| (1) | dérivée active détenue par la frame | `obstacle_frame` | `fr`, `free 2 7` | `right`, `access` | `release 3`, puis `free 2 7` |
| (2) | dérivée active détenue par une partie de l'unité | `obstacle_part` | `ptr`, `free 2 7` | `right`, `access` | `endUse 3`, puis `free 2 7` |
| (3) | dérivée active détenue par une place survivante | `obstacle_survivor` | `e0`, `free 3 7` | `right`, `access`, `anchors` | `endUse 2`, puis `free 3 7` |
| (4) | ancre d'une place survivante, posée par O5, sur l'unité | `obstacle_anchor` | `a4`, `free 3 7` | `anchors` | `endUse 2`, puis `free 3 7` |
| (5) | descendant d'une autorité que le pas rend inactive, détenu hors de l'unité ; d'empreinte vide (`em`) et non vide (`f156`) | `obstacle_descendant` | `em`, `free 2 7` ; `f156`, `free 4 7` | `keptDesc` ; `keptDesc` | `release 3`, puis `free 2 7` ; `endUse 3`, puis `free 4 7` |
| (6) | feuille épinglée | `obstacle_pinned` | `p159`, `free 2 7` | `notPinned` | `unpin 0`, puis `free 2 7` |
| (7) | `K.FreeCompat` absent ; `K.Deallocable` absent | `obstacle_contract` | `u1`, `free 2 8` sous `kB` ; `u1`, `free 2 7` sous `kD` | `freeCompat` ; `deallocable` | `free 2 7` sous `kB` |
| (8) | place qui n'est pas une `OwnedRoot` : une partie ; un local de frame | `obstacle_not_root` | `c0`, `free 3 7` ; `u3`, `free 2 7` | `ownedRoot` ; `ownedRoot` | `free 2 7` sur `c0` ; `free 3 7` sur `u3` |

Dans les lignes (1) à (3), `access` échoue avec `right`.

### Conservation de `IsUnit`, `size` et `ProviderOK` par opération (A165)

Sous `WF3 s`, `ProviderOK s pr slots`, `HygOp slots pr op` et un pas `ok` (`hygOp_keeps`, par `hygOp_calm` puis `calm_isUnit`, `calm_size`, `calm_load`, `calm_providerOK`) :

| Opération | `HygOp` | `IsUnit` (deux sens) | `size` | `load` | `ProviderOK` | Lemme de calme |
|---|---|---|---|---|---|---|
| `derive`, `split` | `Avoids (pr :: slots)` sur les régions | conservé | conservé | conservé | conservé | `calm_of_add` : autorités ajoutées hors du fournisseur et des logements |
| `release` | toujours | conservé | conservé | conservé | conservé | `calm_of` : désactivation seulement |
| `transfer src dst` | `Avoids (pr :: slots) [src, dst]` | conservé | conservé | conservé | conservé | `calm_transfer` |
| `depend q x`, `pin p`, `store a p` | `Avoids (pr :: slots)` sur `[q]`, `[p]` | conservé | conservé | conservé | conservé | `calm_of_A`, `calm_of` |
| `read`, `write`, `writeShared` | `Avoids (pr :: slots)` sur les feuilles | conservé | conservé | conservé | conservé | `calm_of_A` : autorités, places, pile et marques de mort conservées |
| `unpin` | toujours | conservé | conservé | conservé | conservé | `calm_of_A` |
| `endUse p` | `Avoids (pr :: slots) [p]` | conservé | conservé | conservé | conservé | `calm_endUse` |
| `alloc` | exclu | ajoute la racine nouvelle (A165 (a), `alloc_load`) | — | `+ ls.length` | — | — |
| `free` | exclu | retire `u` (A165 (b), `free_load`, `free_not_unit`) | — | `− size s u`, sous logements sans parent ni propriétaire place | — | — |
| `enter`, `exit` | exclus | — | — | — | — | — |

Effets indirects : `necessity_provider_aggregate` montre qu'une opération hygiénique (`endUse 0` de l'agrégat de frame dont le fournisseur et le logement sont des parties) met fin à l'unité possédée par le logement. `ProviderOK.noParent` exclut ce cas.

### Stabilité de `FreePre` par requête (A189)

`FreePre k (s.view c) u auth`, `c' ≠ c`, un pas `ok` de `c'`, sous `G1` à `G3`. « Composantes modifiées » : ce que l'effet de la référence change. « Conjoints exposés » : les conjoints de `FreePre` qui lisent ces composantes ; ce n'est pas un contre-exemple.

| Requête | Verdict | Composantes modifiées | Conjoints exposés | Obstacle |
|---|---|---|---|---|
| `read` | **prouvé**, sans `G`, tout contexte (`freeStable_read`) | aucune | — | — |
| `write`, `writeShared` | **prouvé**, sans `G` (`freeStable_write`, `freeStable_writeShared`) | `I` | aucun (`freePre_IP`) | — |
| `unpin` | **prouvé**, sans `G` (`freeStable_unpin`) | épinglages retirés | aucun (`pin_unpin`) | — |
| `derive`, `split` | non prouvé | autorités ajoutées | `right`, `access`, `keptDesc` | l'autorité source peut être exerçable par `c'` sans être disponible ; aucun lemme exerçable → `Avail` |
| `release` | non prouvé | une autorité désactivée | `right`, `access` | idem, pour l'autorité qui fonde le droit de `c` |
| `transfer` | non prouvé | `I`, détenteurs, `D` | `access`, `keptDesc`, `anchors` | idem, et transport de `ExercisableAt` sous changement de détenteur |
| `depend q x` | non prouvé sous `G3` | `D q` | `anchors` | lien entre l'ancre effective de `x` et la chaîne d'origine, sous `Avail` ; nécessité de `G3` montrée |
| `store` | non prouvé | détenteur, `D` | `access`, `keptDesc`, `anchors` | comme `transfer` |
| `pin` | non prouvé | épinglage ajouté | `notPinned` | lien exerçable → `Avail` pour la feuille épinglée |
| `endUse` | non prouvé | morts, désactivations, `D` vidé | `ownedRoot`, `right`, `access` | idem ; `G2` couvre le logement par `Avail` seulement |
| `free` | non prouvé | morts, désactivations | `right`, `access` | idem |
| `alloc` | non prouvé | places et une autorité ajoutées | aucun attendu | transport de `FreePre` sous extension de `P` et `A`, non écrit |
| `enter` | non prouvé | frame ajoutée à la pile de `c'`, visible dans `view c` | `right`, `access` | exerçabilité par les frames de la vue |
| `exit` | non prouvé | morts, réancrage O7, désactivations | `right`, `access`, `keptDesc`, `anchors` | idem |
| `join` | **prouvé**, sans `G` (`freeStable_join`) | aucune de `SC` | — | — |
| `newMutex`, `resetLock` | **prouvé**, sans `G` | registre de synchronisation seul | — | — |
| `newArena` | **prouvé**, sans `G` | registre d'arènes seul | — | — |
| `readShared` | **prouvé**, sans `G` | aucune de `SC` | — | — |
| `writeShared` concurrent, `cas` | **prouvé**, sans `G` (`freeStable_writeSharedC`, `freeStable_cas`) | `I` | aucun | — |
| `spawn` | inventaire | `enterEff` dans la vue du créateur, et un contexte nouveau dont les frames entrent dans `view c` | `right`, `access`, `keptDesc`, `anchors` | — |
| `spawnVal` | inventaire | `spawn`, plus des transferts | comme `spawn` et `transfer` | — |
| `terminate` | inventaire | `exitEff` du contexte, qui est marqué fini ; ses frames meurent | `right`, `access`, `keptDesc`, `anchors` | — |
| `deriveSync`, `acquire` | inventaire | une dérivée `Modify` | `access`, `keptDesc` | — |
| `unlock` | inventaire | un `release` prospectif | `right`, `access` | — |
| `issue` | inventaire | `split`, plus un transfert | comme `split` et `transfer` | — |
| `reset` (arène) | inventaire | effet `Arena.ResetD` de la référence | non analysé conjoint par conjoint | — |

## 8. Lectures du document joint

Règle de sélection. Le seul passage étiqueté [R] est B2.1.2 [D/R]. Ses lectures sont reprises une par une. S'y ajoutent les passages qui se déclarent eux-mêmes « reported reading » : B2.8.4, B2-T21, B2-T32, et le rappel de §13. Les écarts É-1 à É-3 de la demande suivent.

| Passage | Lecture | Verdict | Énoncé |
|---|---|---|---|
| B2.1.2 [D/R] | « changing current frame changes `ExercisableAt` even when the footprint and origin remain unchanged » ; une racine détenue par le parent n'est pas ambiante dans l'appelé | confirmée | A157, `witness_outer_frame` : après `enter`, l'écriture du local appelant est `reject` ; jumeau `ok` |
| B2.1.2 [D/R] | sous A, O12 laisse la place principale utilisable ; les logements automatiques n'acquièrent pas de fin de validité en fermant un bloc | confirmée | A149 (`endUse_ok_effects` : `p` reste utilisable), A166 (`witness_death_without_free`) |
| B2.1.2 [D/R] | `Conflict` compare des accès de contextes différents | confirmée | définition de la référence, employée par A191 ; `non_superposition` ne dit rien d'un seul contexte |
| B2.1.2 [D/R] | `CorrQ2` exige la même feuille pour des accès en conflit de même identité ; `CorrQ3` exige la séparation de validité pour des identités distinctes | confirmée | A191 (a) et (b) en sont la conséquence ; A192 les habite |
| B2.1.2 [D/R] | `AccessData.sid` est abstrait ; `LifetimeOrdered` | confirmée | A191 les prend en hypothèses ; A190 montre que le noyau n'impose pas l'ordre |
| B2.8.4 (verification §1.5) | `DependPre` demande l'ancre active, non exerçable, avec `EffAnchorOK` et `Modify` sur le résultat ; un contexte distant peut dépendre d'une autorité d'une portée locale et bloquer O13 | **précisée** | A187 (a) prouvé : aucun conjoint ne demande l'exerçabilité de `x`. A187 (b) : seuls les contextes dont la frame est descendante (`ancestorC`) le peuvent ; un contexte sans filiation est rejeté (A188 jumeau (3)). A188 : exécution complète atteinte, `free` rejeté |
| B2-T21 | dépendance O5 sur la racine commune : O12 d'une partie rejeté, O13 de l'unité accepté | confirmée | A152, `witness_depend_root` |
| B2-T32 | la répétition de O12 n'est pas toujours un no-op ; preuve ouverte | **précisée**, non tranchée | A150 : l'effet est idempotent (`endUseEff_idem`) ; la répétition se réduit au droit en `s'` (`endUse_repeat_of_right`) ; aucun contre-exemple trouvé, preuve ouverte |
| §13 | l'obstruction `depend` et l'argument `CorrQ2`/`CorrQ3` sont des lectures, non des exécutions | lectures désormais exécutées | A188 (trace atteinte), A191 (théorème), A192 (graphe accepté) |
| É-1 (B2.8.4) | `depend` entre contextes est l'opération réindexée de S2 ; la frame de l'ancre effective doit être un ancêtre étendu de celle du résultat | confirmée | A187, A188 |
| É-2 (B2.1.5, B2.8.1) | O13 exige `Modify` exerçable sur toute l'unité ; une dérivée active sur une feuille, même détenue par une autre partie, le fait rejeter | confirmée | A151 (a), (b) et (c), A161 lignes (1) et (2) ; et A163 : la fin d'usage de la racine même peut être nécessaire |
| É-3 (B2.1.4, B2-H15) | `K.Deallocable` et `K.FreeCompat` ne lisent pas l'état ; leur instanciation ne peut être qu'une hypothèse sur les identités | confirmée | A167, `HDealloc` sur un ensemble d'identités ; section 12 |

## 9. Indépendance des lots

Fermeture transitive des lignes `import` de chaque module nouveau, calculée sur les fichiers de la tête de code. Lot de chaque module : 14 (`UnitDefs`, `UnitKernel`, `UnitQuiescent`, `UnitKernelWitnesses`), 15 (`UnitClose`, `UnitCloseWitnesses`), 16 (`UnitCapacity`, `UnitHygiene`, `UnitCapacityWitnesses`), 17 (machine et jouet), 18 (instance), 19 (`ScopeTerm*`), 20 (`ScopeConc`, `ScopeStability`, `ScopeConcWitnesses`), assemblage (`ScopeAssembly*`).

| Module | Lot | Lots nouveaux atteints | `MemoryModel` | `ConcurrencyModel` | `Corpus.Runner` |
|---|---|---|---|---|---|
| `UnitDefs` | 14 | — | oui | non | non |
| `UnitKernel` | 14 | 14 | oui | non | non |
| `UnitKernelWitnesses` | 14 | 14 | oui | non | oui |
| `UnitQuiescent` | 14 | 14 | oui | non | non |
| `UnitClose` | 15 | 14 | oui | non | non |
| `UnitCloseWitnesses` | 15 | 14, 15 | oui | non | oui |
| `UnitCapacity` | 16 | 14 | oui | oui | non |
| `UnitCapacityWitnesses` | 16 | 14, 15, 16 | oui | oui | oui |
| `UnitHygiene` | 16 | 14, 16 | oui | oui | non |
| `ScopeActions` | 17 | 17 | non | non | non |
| `ScopeExit` | 17 | 17 | non | non | non |
| `ScopeExitFacts` | 17 | 17 | non | non | non |
| `ScopeForms` | 17 | 17 | non | non | non |
| `ScopeFrame` | 17 | 17 | non | non | non |
| `ScopeMachine` | 17 | 17 | non | non | non |
| `ScopeRegister` | 17 | 17 | non | non | non |
| `ScopeRuns` | 17 | 17 | non | non | non |
| `ScopeStep` | 17 | 17 | non | non | non |
| `ScopeSyntax` | 17 | — | non | non | non |
| `ScopeToy` | 17 | 17 | non | non | non |
| `ScopeWitnesses` | 17 | 17 | non | non | non |
| `ScopeCap` | 18 | 14, 16, 17, 18 | oui | oui | non |
| `ScopeExec` | 18 | 14, 16, 17, 18 | oui | oui | non |
| `ScopeRef` | 18 | 14, 16, 17 | oui | oui | non |
| `ScopeRefCap` | 18 | 14, 16, 17, 18 | oui | oui | non |
| `ScopeRefClose` | 18 | 14, 16, 17, 18 | oui | oui | non |
| `ScopeRefInv` | 18 | 14, 16, 17, 18 | oui | oui | non |
| `ScopeRefKernel` | 18 | 14, 16 | oui | oui | non |
| `ScopeRefWitnesses` | 18 | 14, 16, 17, 18 | oui | oui | non |
| `ScopeTerm` | 19 | 14, 16, 17, 18 | oui | oui | non |
| `ScopeTermWitnesses` | 19 | 14, 16, 17, 18, 19 | oui | oui | non |
| `ScopeConc` | 20 | 14, 16, 17, 18 | oui | oui | non |
| `ScopeConcWitnesses` | 20 | 14, 16, 17, 18, 20 | oui | oui | non |
| `ScopeStability` | 20 | 14, 16, 17, 18, 20 | oui | oui | non |
| `ScopeAssembly` | assemblage | 14, 16, 17, 18 | oui | oui | non |
| `ScopeAssemblyWitnesses` | assemblage | 14, 16, 17, 18, assemblage | oui | oui | non |


Contraintes de la demande, toutes vérifiées sur ce tableau :

- les lots 14 à 16 n'atteignent aucun module du lot 17 ;
- le lot 17 n'atteint ni `MemoryModel`, ni `ConcurrencyModel`, ni les lots 14 à 16 ;
- le lot 18 importe les deux : chacun de ses modules atteint les lots 14 et 16, et tous sauf `ScopeRefKernel` atteignent le lot 17 ;
- les lots 19 et 20 ne s'atteignent pas l'un l'autre ;
- seuls `UnitKernelWitnesses`, `UnitCloseWitnesses` et `UnitCapacityWitnesses` atteignent `Ern.Corpus.Runner`, et aucun module d'énoncés généraux ne l'atteint.

Les témoins des lots 17 à 20 n'emploient pas le corpus. Ils emploient l'exécuteur `ScopeExec` et les fonctions décidables de la référence.

## 10. Témoins

Chaque témoin établit la non-vacuité d'une conjonction ; aucun ne remplace une preuve générale. Chaque rejet a un jumeau accepté.

### Témoins demandés hors corpus

| Demande | Témoin |
|---|---|
| habitation de chaque prémisse nommée | section 4, tableaux de synthèse |
| A150 sur deux états au moins | `Lot14.witness_endUse_repeat` (trois états) |
| A162 | `Lot15.counterexample_holding_cycle` (réfutation), `Lot15.witness_holding_direction` |
| A166 | `Lot16.witness_death_without_free` |
| A167 | `Lot16.witness_free_reject_not_fail`, `Lot16.habitation_hdealloc_capacity` |
| A180 des deux côtés de la borne | `ScopeRefW.witness_capacity_below` (capacité 1), `ScopeRefW.witness_capacity_at` (capacité 2) |
| A188 et ses trois jumeaux | `ScopeConcW.witness_remoteDepend`, `witness_remoteDepend_none`, `witness_grantedDepend`, `witness_unrelatedDepend` |
| A192 | `ScopeConcW.witness_reuse` |
| témoin obligatoire de A163 | `Lot15.witness_closable` |
| témoin obligatoire de A165 | `Lot16.necessity_provider_aggregate` |
| témoin obligatoire de A172 | `Toy.witness_exit_path` |
| témoin obligatoire de A180 | `nestedDefer` : `witness_capacity_below`, `witness_capacity_at` |
| témoin à deux contextes de A170 | `Toy.witness_trap_two_contexts`, jumeau `Toy.witness_no_trap_two_contexts` |

### Théorèmes appliqués par chaque témoin

Relevé mécanique sur l'environnement de la tête de code. Pour chaque théorème d'un module de témoins, la clôture de ses dépendances est suivie à travers les modules de témoins. Le relevé s'arrête aux théorèmes des modules d'énoncés nouveaux (troisième colonne) et aux théorèmes de la base (quatrième colonne). Les auxiliaires engendrés (injectivité, `sizeOf`, équations) sont omis.

| Théorème du module de témoins | Module | Théorèmes généraux nouveaux qu'il applique | Théorèmes de la base qu'il applique |
|---|---|---|---|
| `B2.Lot14.counterexample_quiescentStrong` | `UnitKernelWitnesses` | — | `Ern.Corpus.runsTo` |
| `B2.Lot14.endUse_again` | `UnitKernelWitnesses` | `B2.endUseEff_idem` | `Ern.MemoryModel.Access.Guarded.ok_iff` |
| `B2.Lot14.kinv` | `UnitKernelWitnesses` | — | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.KD.ddSound`, `Ern.MemoryModel.Access.reachable_kinv` |
| `B2.Lot14.necessity_root_grounding` | `UnitKernelWitnesses` | — | `Ern.Corpus.runsTo` |
| `B2.Lot14.necessity_static_pin` | `UnitKernelWitnesses` | — | `Ern.Corpus.runsTo` |
| `B2.Lot14.rej` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects` |
| `B2.Lot14.witness_alloc_quiescent` | `UnitKernelWitnesses` | `B2.reachable_pinsExisting`, `B2.alloc_new_quiescentStrong` | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.KD.ddSound`, `Ern.Corpus.oks`, `Ern.Corpus.runsTo`, `Ern.MemoryModel.Access.reachable_kinv` |
| `B2.Lot14.witness_alloc_uninit_owner` | `UnitKernelWitnesses` | `B2.alloc_ok_facts` | `Ern.Corpus.oks`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_depend_root` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_empty_derived` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_endUse_derived` | `UnitKernelWitnesses` | — | `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_endUse_moved` | `UnitKernelWitnesses` | `B2.endUse_ok_effects` | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.KD.ddSound`, `Ern.Corpus.oks`, `Ern.Corpus.runsTo`, `Ern.MemoryModel.Access.reachable_kinv` |
| `B2.Lot14.witness_endUse_owner` | `UnitKernelWitnesses` | `B2.endUse_ok_effects` | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.KD.ddSound`, `Ern.Corpus.oks`, `Ern.Corpus.runsTo`, `Ern.MemoryModel.Access.reachable_kinv` |
| `B2.Lot14.witness_endUse_quiescent` | `UnitKernelWitnesses` | `B2.endUse_quiescent` | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.KD.ddSound`, `Ern.Corpus.oks`, `Ern.Corpus.runsTo`, `Ern.MemoryModel.Access.reachable_kinv` |
| `B2.Lot14.witness_endUse_repeat` | `UnitKernelWitnesses` | `B2.endUseEff_idem` | `Ern.Corpus.oks`, `Ern.MemoryModel.Access.Guarded.ok_iff` |
| `B2.Lot14.witness_endUse_uninit` | `UnitKernelWitnesses` | `B2.endUse_ok_effects` | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.KD.ddSound`, `Ern.Corpus.oks`, `Ern.Corpus.runsTo`, `Ern.MemoryModel.Access.reachable_kinv` |
| `B2.Lot14.witness_free_frame` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_free_right` | `UnitKernelWitnesses` | `B2.freePre_right`, `B2.free_covering_in_chain_reachable` | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.KD.ddSound`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_free_stored` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_fresh_ids` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_outer_frame` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_pinned` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_pinsExisting` | `UnitKernelWitnesses` | `B2.reachable_pinsExisting` | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_store_anchor` | `UnitKernelWitnesses` | `B2.store_anchor` | `Ern.Corpus.rejects`, `Ern.Corpus.oks`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_stored_chain` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_stored_local` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_stored_outside` | `UnitKernelWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot14.witness_unit_c0` | `UnitKernelWitnesses` | — | `Ern.Corpus.runsTo` |
| `B2.Lot15.closing_release` | `UnitCloseWitnesses` | — | — |
| `B2.Lot15.counterexample_closure_outside` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo`, `Ern.MemoryModel.Access.lt_of_getElem?`, `Ern.MemoryModel.Access.Guarded.ok_iff` |
| `B2.Lot15.counterexample_closure_root` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.runsTo`, `Ern.MemoryModel.Access.lt_of_getElem?`, `Ern.MemoryModel.Access.Guarded.ok_iff` |
| `B2.Lot15.counterexample_holding_cycle` | `UnitCloseWitnesses` | — | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.runsTo` |
| `B2.Lot15.not_closable` | `UnitCloseWitnesses` | — | `Ern.MemoryModel.Access.lt_of_getElem?`, `Ern.MemoryModel.Access.Guarded.ok_iff` |
| `B2.Lot15.obstacle_anchor` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot15.obstacle_contract` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot15.obstacle_descendant` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot15.obstacle_frame` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot15.obstacle_not_root` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot15.obstacle_part` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot15.obstacle_pinned` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot15.obstacle_survivor` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot15.witness_closable` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.oks`, `Ern.Corpus.runsTo` |
| `B2.Lot15.witness_holding_direction` | `UnitCloseWitnesses` | — | `Ern.Corpus.rejects`, `Ern.Corpus.runsTo` |
| `B2.Lot16.counterexample_free_load_slot_in_unit` | `UnitCapacityWitnesses` | — | `Ern.Corpus.oks`, `Ern.Corpus.runsTo` |
| `B2.Lot16.counterexample_free_load_slot_owned` | `UnitCapacityWitnesses` | — | `Ern.Corpus.oks`, `Ern.Corpus.runsTo` |
| `B2.Lot16.fails` | `UnitCapacityWitnesses` | — | `Ern.Corpus.lstep_sound` |
| `B2.Lot16.habitation_hdealloc_capacity` | `UnitCapacityWitnesses` | — | `Ern.Corpus.runsTo`, `Ern.Corpus.lstep_sound` |
| `B2.Lot16.necessity_provider_aggregate` | `UnitCapacityWitnesses` | — | `Ern.Corpus.oks`, `Ern.Corpus.runsTo` |
| `B2.Lot16.next_fail` | `UnitCapacityWitnesses` | — | — |
| `B2.Lot16.witness_alloc_load` | `UnitCapacityWitnesses` | `B2.alloc_load` | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.KD.ddSound`, `Ern.Corpus.oks`, `Ern.Corpus.runsTo`, `Ern.MemoryModel.Access.reachable_kinv` |
| `B2.Lot16.witness_capacity_fail_ok` | `UnitCapacityWitnesses` | `B2.capK_fail_iff` | `Ern.Corpus.runsTo`, `Ern.Corpus.lstep_sound` |
| `B2.Lot16.witness_death_without_free` | `UnitCapacityWitnesses` | — | `Ern.Corpus.oks` |
| `B2.Lot16.witness_free_load` | `UnitCapacityWitnesses` | `B2.free_load` | `Ern.Corpus.oks` |
| `B2.Lot16.witness_free_reject_not_fail` | `UnitCapacityWitnesses` | `B2.free_never_fails` | `Ern.Corpus.rejects`, `Ern.Corpus.oks`, `Ern.Corpus.runsTo` |
| `B2.Lot16.witness_hygOp_keeps` | `UnitCapacityWitnesses` | `B2.hygOp_keeps` | `Ern.Corpus.RunsTo.reach`, `Ern.Corpus.KD.ddSound`, `Ern.Corpus.oks`, `Ern.Corpus.runsTo`, `Ern.MemoryModel.Access.reachable_kinv` |
| `ScopeConcW.avail_lt` | `ScopeConcWitnesses` | — | `Ern.MemoryModel.Access.chainF.eq_def` |
| `ScopeConcW.depGuar_of` | `ScopeConcWitnesses` | — | — |
| `ScopeConcW.depend_rej` | `ScopeConcWitnesses` | — | — |
| `ScopeConcW.kstep_inv` | `ScopeConcWitnesses` | — | — |
| `ScopeConcW.noCommonLeaf_of` | `ScopeConcWitnesses` | — | — |
| `ScopeConcW.okB_sound` | `ScopeConcWitnesses` | `refStepD?_sound` | — |
| `ScopeConcW.reach_facts` | `ScopeConcWitnesses` | `refStepD?_sound` | — |
| `ScopeConcW.rr_sound` | `ScopeConcWitnesses` | `refStepD?_sound` | — |
| `ScopeConcW.run_of_isSome` | `ScopeConcWitnesses` | `refStepD?_sound` | — |
| `ScopeConcW.stepAccess_of` | `ScopeConcWitnesses` | — | — |
| `ScopeConcW.step_facts` | `ScopeConcWitnesses` | `refStepD?_sound` | — |
| `ScopeConcW.untouched_of` | `ScopeConcWitnesses` | — | `Ern.MemoryModel.Access.chainF.eq_def` |
| `ScopeConcW.witness_depGuar` | `ScopeConcWitnesses` | `refStepD?_sound` | — |
| `ScopeConcW.witness_depGuar_fails` | `ScopeConcWitnesses` | `refStepD?_sound` | — |
| `ScopeConcW.witness_grantedDepend` | `ScopeConcWitnesses` | `refRej?_sound`, `refStepD?_sound` | — |
| `ScopeConcW.witness_remoteDepend` | `ScopeConcWitnesses` | `refRej?_sound`, `depend_ok`, `refStepD?_sound` | — |
| `ScopeConcW.witness_remoteDepend_none` | `ScopeConcWitnesses` | `refStepD?_sound` | — |
| `ScopeConcW.witness_reuse` | `ScopeConcWitnesses` | `non_superposition` | `Ern.ConcurrencyModel.SafeConcurrentTrace.lifetime`, `Ern.ConcurrencyModel.SafeConcurrentTrace.consistent`, `Ern.ConcurrencyModel.witness_s8_twin` |
| `ScopeConcW.witness_stable_depend_needs_avail` | `ScopeConcWitnesses` | `refStepD?_sound` | `Ern.MemoryModel.Access.chainF.eq_def` |
| `ScopeConcW.witness_stable_read` | `ScopeConcWitnesses` | `refStepD?_sound`, `freeStable_read` | `Ern.MemoryModel.Access.chainF.eq_def` |
| `ScopeConcW.witness_unordered` | `ScopeConcWitnesses` | `refStepD?_sound` | — |
| `ScopeConcW.witness_unrelatedDepend` | `ScopeConcWitnesses` | `depend_reject`, `refStepD?_sound` | — |
| `ScopeRefW.condInside_hyg` | `ScopeRefWitnesses` | — | — |
| `ScopeRefW.init_kInvCA` | `ScopeRefWitnesses` | — | `Ern.ConcurrencyModel.testKS_dd`, `Ern.ConcurrencyModel.init_inv` |
| `ScopeRefW.init_noUnit` | `ScopeRefWitnesses` | `IsUnit.lt` | — |
| `ScopeRefW.init_providerOK` | `ScopeRefWitnesses` | — | — |
| `ScopeRefW.nestedDefer_apeak` | `ScopeRefWitnesses` | — | — |
| `ScopeRefW.nestedDefer_hyg` | `ScopeRefWitnesses` | — | — |
| `ScopeRefW.rejected` | `ScopeRefWitnesses` | `refRej?_sound`, `blocked_no_step` | — |
| `ScopeRefW.run3_facts` | `ScopeRefWitnesses` | `sstepX_sound`, `srunX_sound` | — |
| `ScopeRefW.run_facts` | `ScopeRefWitnesses` | `srunX_sound` | — |
| `ScopeRefW.scopeHead_spec` | `ScopeRefWitnesses` | — | — |
| `ScopeRefW.self_mem_unitPlaces` | `ScopeRefWitnesses` | — | — |
| `ScopeRefW.solo_of` | `ScopeRefWitnesses` | — | — |
| `ScopeRefW.step_of_op` | `ScopeRefWitnesses` | — | — |
| `ScopeRefW.trapAct_hyg` | `ScopeRefWitnesses` | — | — |
| `ScopeRefW.trapped_stuck` | `ScopeRefWitnesses` | `trap_global` | — |
| `ScopeRefW.unitsAt_spec` | `ScopeRefWitnesses` | — | — |
| `ScopeRefW.witness_assembly` | `ScopeAssemblyWitnesses` | `assembly`, `srunX_sound`, `IsUnit.lt` | `Ern.ConcurrencyModel.testKS_dd`, `Ern.ConcurrencyModel.init_inv` |
| `ScopeRefW.witness_brk` | `ScopeRefWitnesses` | `srunX_sound` | — |
| `ScopeRefW.witness_capacity_at` | `ScopeRefWitnesses` | `coherence`, `capacity`, `srunX_sound`, `IsUnit.lt` | `Ern.ConcurrencyModel.testKS_dd`, `Ern.ConcurrencyModel.init_inv` |
| `ScopeRefW.witness_capacity_below` | `ScopeRefWitnesses` | `srunX_sound` | — |
| `ScopeRefW.witness_carried` | `ScopeRefWitnesses` | `refRej?_sound`, `blocked_no_step`, `srunX_sound` | — |
| `ScopeRefW.witness_close` | `ScopeRefWitnesses` | `refInv_run`, `coherence`, `RefInv.kinv`, `refInv_start`, `close_post`, `storage_end`, `sstepX_sound`, `srunX_sound`, `IsUnit.lt` | `Ern.ConcurrencyModel.testKS_dd`, `Ern.ConcurrencyModel.init_inv` |
| `ScopeRefW.witness_cond` | `ScopeRefWitnesses` | `refRej?_sound`, `blocked_no_step`, `srunX_sound` | — |
| `ScopeRefW.witness_deferRead` | `ScopeRefWitnesses` | `refRej?_sound`, `blocked_no_step`, `srunX_sound` | — |
| `ScopeRefW.witness_empty` | `ScopeRefWitnesses` | `srunX_sound` | — |
| `ScopeRefW.witness_innerPtr` | `ScopeRefWitnesses` | `refRej?_sound`, `blocked_no_step`, `srunX_sound` | — |
| `ScopeRefW.witness_loop` | `ScopeRefWitnesses` | `srunX_sound` | — |
| `ScopeRefW.witness_siblings` | `ScopeRefWitnesses` | `srunX_sound` | — |
| `ScopeRefW.witness_siblings_close` | `ScopeRefWitnesses` | `close_post`, `sstepX_sound`, `srunX_sound` | — |
| `ScopeRefW.witness_storedOut` | `ScopeRefWitnesses` | `refRej?_sound`, `blocked_no_step`, `srunX_sound` | — |
| `ScopeRefW.witness_trap` | `ScopeRefWitnesses` | `coherence`, `trap_global`, `srunX_sound`, `IsUnit.lt` | `Ern.ConcurrencyModel.testKS_dd`, `Ern.ConcurrencyModel.init_inv` |
| `ScopeTermW.blocked` | `ScopeTermWitnesses` | `blocked_no_step`, `refStepB?_sound`, `term_reject`, `endOK_carrier_iff` | — |
| `ScopeTermW.layerAccepts_sound` | `ScopeTermWitnesses` | `refStepB?_sound`, `endOK_carrier_iff` | — |
| `ScopeTermW.layerRejects_sound` | `ScopeTermWitnesses` | `refStepB?_sound`, `term_reject`, `endOK_carrier_iff` | — |
| `ScopeTermW.reach_facts` | `ScopeTermWitnesses` | `refStepB?_sound` | — |
| `ScopeTermW.reqRun_sound` | `ScopeTermWitnesses` | `refStepB?_sound` | — |
| `ScopeTermW.trun_facts` | `ScopeTermWitnesses` | `srunX_sound` | — |
| `ScopeTermW.witness_endUse` | `ScopeTermWitnesses` | `refStepB?_sound`, `term_reject`, `endOK_carrier_iff` | — |
| `ScopeTermW.witness_exit` | `ScopeTermWitnesses` | `refStepB?_sound`, `term_reject`, `endOK_carrier_iff` | — |
| `ScopeTermW.witness_free` | `ScopeTermWitnesses` | `refStepB?_sound`, `term_reject`, `endOK_carrier_iff` | — |
| `ScopeTermW.witness_scopeExit` | `ScopeTermWitnesses` | `blocked_no_step`, `refStepB?_sound`, `srun_endOK`, `srunX_sound`, `term_reject`, `endOK_carrier_iff` | — |
| `ScopeTermW.witness_scopeExit_twins` | `ScopeTermWitnesses` | `srunX_sound` | — |
| `ScopeTermW.witness_uninitOwner` | `ScopeTermWitnesses` | `refStepB?_sound`, `term_reject`, `endOK_carrier_iff` | — |
| `Toy.blockedHead_stuck` | `ScopeWitnesses` | `blocked_no_step` | — |
| `Toy.cfg1_forms` | `ScopeWitnesses` | `forms_start` | — |
| `Toy.noTrap_sound` | `ScopeToy` | — | — |
| `Toy.sget_mem` | `ScopeToy` | — | — |
| `Toy.srunC_sound` | `ScopeToy` | — | — |
| `Toy.srun_trapped` | `ScopeWitnesses` | `trap_global` | — |
| `Toy.sstepC_sound` | `ScopeToy` | — | — |
| `Toy.trappedAt_some` | `ScopeWitnesses` | — | — |
| `Toy.witness_blocked_action` | `ScopeWitnesses` | `blocked_no_step` | — |
| `Toy.witness_enabled_twin` | `ScopeWitnesses` | — | — |
| `Toy.witness_exit_path` | `ScopeWitnesses` | `srun_thr`, `idsOk_trun`, `allForms_run`, `forms_start`, `idsOk_start`, `wfP_pred` | — |
| `Toy.witness_mixed_filters` | `ScopeWitnesses` | — | — |
| `Toy.witness_nested_loops` | `ScopeWitnesses` | — | — |
| `Toy.witness_no_trap_two_contexts` | `ScopeWitnesses` | — | — |
| `Toy.witness_programs_wf` | `ScopeWitnesses` | — | — |
| `Toy.witness_skipped_site` | `ScopeWitnesses` | — | — |
| `Toy.witness_trap_two_contexts` | `ScopeWitnesses` | `trap_global` | — |
| `Toy.witness_trapping_action` | `ScopeWitnesses` | `trap_global` | — |
| `Toy.xferAt_focus` | `ScopeWitnesses` | — | — |


Les témoins suivants n'appliquent aucun théorème général nouveau. Ce sont des exécutions concrètes, qui établissent leurs verdicts par la relation de l'opération de la référence : `Corpus.rejects`, `Corpus.oks` et `Corpus.runsTo` de la base, ou l'exécuteur décidable du jouet.

- **Lot 14** : `witness_depend_root`, `witness_empty_derived`, `witness_endUse_derived`, `witness_free_frame`, `witness_free_stored`, `witness_outer_frame`, `witness_pinned`, `witness_stored_chain`, `witness_stored_local`, `witness_stored_outside`, `witness_unit_c0`, `counterexample_quiescentStrong`, `necessity_root_grounding`, `necessity_static_pin`, `witness_fresh_ids`. Pour la plupart, l'énoncé de la demande est lui-même un verdict d'exécution (A153 à A157, A159, A151 (c)). `witness_fresh_ids` (A158 (c)) décide ses conjoints au lieu d'invoquer `kstep_ids` et `alloc_root_fresh`, dont il est une instance.
- **Lot 15** : les huit `obstacle_*`, `witness_closable`, `witness_holding_direction` et les trois contre-exemples ; les lemmes `not_closable` et `closing_release` du même module servent à ces derniers. Les obstacles décident `freeFailing` sans invoquer `freePre_iff_failing`, qui donne le sens de cette liste.
- **Lot 16** : les contre-exemples, `witness_death_without_free`, `necessity_provider_aggregate`, `habitation_hdealloc_capacity`.
- **Lot 17** : `witness_skipped_site`, `witness_nested_loops`, `witness_mixed_filters` (A174) n'invoquent pas `registration`. `witness_enabled_twin` et `witness_no_trap_two_contexts` sont des jumeaux positifs. `witness_exit_path` établit les hypothèses de `exit_path` à l'état atteint, par `allForms_run`, `forms_start`, `idsOk_trun` et `srun_thr`, et décide l'ordre des libérations ; il n'invoque pas `exit_path`.

Ce constat ne change aucun verdict (section 14). Aucun de ces témoins ne recalcule la conclusion d'un théorème général sous une autre définition : chacun décide la relation de la référence ou de la machine elle-même.

### Sources complètes des modules de témoins


### `formal/Ern/ControlFlow/ScopeAssemblyWitnesses.lean` (47 lignes)

```lean
import Ern.ControlFlow.ScopeAssembly
import Ern.ControlFlow.ScopeRefWitnesses

/-!
# Assembly on the reference instance: witness

The assembly statement on the reference instance (B2.1.1, B2.1.4, B2.1.5, B2.8.1, B2.8.3), applied
to the run of context 0 alone on a program with a deferred action that registers an action holding
a scope, under the capacity contract equal to the demand (the statics and programs of
`Ern.ControlFlow.ScopeRefW`).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.ScopeRefW

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.ControlFlow.B2

/-- **Assembly on a finished run** (B2.1.1, B2.1.4, B2.1.5, B2.8.1, B2.8.3). The program
`nestedDefer` under the capacity contract `KC 2`, equal to its demand, with every hypothesis of
`assembly` discharged: a sound declared disjointness, the invariants of the reference at the start,
the place of the deferred actions, hygiene, `ProviderOK` and no unit in the initial view, the
demand within the capacity. The run of context 0 alone finishes; `assembly` gives the coherence of
the control and the storage there, no unit and a zero load. -/
theorem witness_assembly :
    ∃ tr cfg, SRun (ops (KC 2)) (init (KC 2) (nestedDefer (KC 2))) tr cfg ∧
      (∀ x ∈ tr, x.1.ctx = 0) ∧ isFinished (KC 2) cfg = true ∧
      (UnitsLive [1] cfg 0 ∧ UnitsExact [1] cfg 0) ∧
      (∀ u, ¬ IsUnit (cfg.st.1.view 0) [1] u) ∧ load (cfg.st.1.view 0) [1] = 0 := by
  obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 2) (p := nestedDefer (KC 2)) (n := 14)
    (v := (true, true))
    (f := fun x => (x.1.all fun y => y.1.ctx == 0, isFinished (KC 2) x.2)) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  have hsolo := solo_of hv.1
  have hdd : DDSound KF.toK := testKS_dd _ _ _
  obtain ⟨ha, -, -, hd, -⟩ := assembly 0 hdd (init_kInvCA _ _) rfl rfl (nestedDefer_hyg _)
    (init_providerOK _ _) (init_noUnit _ _) (Nat.le_of_eq (nestedDefer_apeak _)) hr hsolo
  have hfin := hv.2
  cases hth : cfg.thr 0 with
  | none => simp only [isFinished, hth] at hfin; cases hfin
  | some th =>
    simp only [isFinished, hth] at hfin
    cases hh : th.head (ops (KC 2)) with
    | finished => exact ⟨tr, cfg, hr, hsolo, hv.2, ha, hd th hth hh⟩
    | _ => simp only [hh] at hfin <;> cases hfin

end Ern.ControlFlow.ScopeRefW
```


### `formal/Ern/ControlFlow/ScopeConcWitnesses.lean` (436 lignes)

```lean
import Ern.ControlFlow.ScopeStability
import Ern.ControlFlow.ScopeRefWitnesses
import Ern.ConcurrencyModel.WitnessSafeShared

/-!
# Scopes and concurrency: witnesses

Witnesses of B2.8.4 and B2.1.2 of the control flow design text on the concurrency model.

The witnesses on the reference run requests of contexts 0 and 1 from the initial state of Spec 1
§47 (the statics of `Ern.ControlFlow.ScopeRefW`: place 0 the provider, place 1 the slot, places 2
and 3 the outer places `x` and `y`, each with the root authority of its index held by frame 0), by
the executor of the reference extended with `depend`; every computed run is a run of the reference
(`LRun`). The verdict of a request is read in the relation of its operation (Spec 1 §58).

The graph witness of non-superposition reuses the accepted twin of the storage-reuse witness of the
concurrency model (`witness_s8_twin`): a write of `X` by context 1, a write of `Y` by context 0, on
the same bytes, with the end of validity of `X` before the begin of validity of `Y`; the accesses
of the two steps are on distinct leaves.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.ScopeConcW

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.ScopeRefW

/-! ## Runs of requests of several contexts -/

/-- The initial state of the reference (Spec 1 §47). -/
def st0 : RefState := (SC.ofS3 (S3.init statics), [], [])

/-- The label of a request of a context. -/
def labC (x : RefReq × Nat) : Label := refLabel x.1 x.2 (refObs0 x.1)

/-- The requests `rs`, each with its context, from `st`, all successful. -/
def rr : RefState → List (RefReq × Nat) → Option RefState
  | st, [] => some st
  | st, x :: rs => (refStepD? KF mutexLayout x.1 x.2 (refObs0 x.1) st).bind fun st' => rr st' rs

/-- A computed run of requests is a run of the reference (C2). -/
theorem rr_sound : ∀ {st st' : RefState} {rs : List (RefReq × Nat)},
    rr st rs = some st' → LRun KF mutexLayout st (rs.map labC) st'
  | _, _, [], h => by cases h; exact .nil
  | st, _, x :: rs, h => by
    unfold rr at h
    cases hs : refStepD? KF mutexLayout x.1 x.2 (refObs0 x.1) st with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs, Option.bind_some] at h
      exact .cons (refStepD?_sound KF mutexLayout hs) (rr_sound h)

/-- A computed reading of a reached state is the reading of a state reached by a run. -/
theorem reach_facts {α : Type} {rs : List (RefReq × Nat)} {f : RefState → α} {v : α}
    (h : (rr st0 rs).map f = some v) :
    ∃ st, LRun KF mutexLayout st0 (rs.map labC) st ∧ f st = v := by
  cases hr : rr st0 rs with
  | none => rw [hr] at h; cases h
  | some st => rw [hr, Option.map_some, Option.some.injEq] at h; exact ⟨st, rr_sound hr, h⟩

/-- A computed reading of a reached state and of the successful step of `r` by `c` from it is the
reading of a run and of a step of the reference. -/
theorem step_facts {α : Type} {rs : List (RefReq × Nat)} {r : RefReq} {c : Nat}
    {f : RefState → RefState → α} {v : α}
    (h : (rr st0 rs).bind (fun st => (refStepD? KF mutexLayout r c (refObs0 r) st).map (f st)) =
      some v) :
    ∃ st st', LRun KF mutexLayout st0 (rs.map labC) st ∧
      (RI KF).step r c (refObs0 r) st st' ∧ f st st' = v := by
  cases hr : rr st0 rs with
  | none => rw [hr] at h; cases h
  | some st =>
    rw [hr, Option.bind_some] at h
    cases hs : refStepD? KF mutexLayout r c (refObs0 r) st with
    | none => rw [hs] at h; cases h
    | some st' =>
      rw [hs, Option.map_some, Option.some.injEq] at h
      exact ⟨st, st', rr_sound hr, refStepD?_sound KF mutexLayout hs, h⟩

/-- The request `r` of `c` has a successful step from `st`. -/
def okB (r : RefReq) (c : Nat) (st : RefState) : Bool :=
  (refStepD? KF mutexLayout r c (refObs0 r) st).isSome

/-- The check gives a successful step of the reference (C2). -/
theorem okB_sound {r : RefReq} {c : Nat} {st : RefState} (h : okB r c st = true) :
    ∃ st', (RI KF).step r c (refObs0 r) st st' := by
  unfold okB at h
  cases hs : refStepD? KF mutexLayout r c (refObs0 r) st with
  | none => rw [hs] at h; cases h
  | some st' => exact ⟨st', refStepD?_sound KF mutexLayout hs⟩

/-- A successful kernel step of the reference is the `ok` outcome of its operation (C2). -/
theorem kstep_inv {op : KernelOp} {c : Nat} {st st' : RefState}
    (h : (RI KF).step (.kernel op) c () st st') : opStepC KF.toK op c st.1 (.ok st'.1) := by
  cases h with
  | kernel h => exact h

/-- A `depend` whose preconditions fail is `reject` (Spec 1 §64; C2). -/
theorem depend_rej {q x c : Nat} {st : RefState} (h : decide (DependPreC st.1 c q x) = false) :
    ∀ o, (RI KF).reject (.kernel (.depend q x)) c o st :=
  fun _ => show opStepC KF.toK (.depend q x) c st.1 .reject from
    Guarded.reject (of_decide_eq_false h)

/-! ## A dependency taken by a descendant context (B2.8.4) -/

/-- Context 0 allocates the unit of root 4 (authority 4, held by the slot 1), then creates
context 1 from its frame, with the local 5 (authority 5, held by the frame 1). -/
def remote : List (RefReq × Nat) := [(.kernel (.alloc 0 1 u1), 0), (.spawn [] [(none, 0)], 0)]

/-- **A dependency taken by a descendant context** (B2.8.4; Spec 1 §64, §70.3; C3, C4). Context 1
has no right on the root of the unit, in either mode, and the root authority 4 is not available to
it; `depend 5 4` by context 1 is `ok`, as `depend_ok` reads it: the anchor is active and ordered.
The `free` of the unit by context 0 is then `reject`. -/
theorem witness_remoteDepend :
    ∃ st st', LRun KF mutexLayout st0 (remote.map labC) st ∧
      (RI KF).step (.kernel (.depend 5 4)) 1 () st st' ∧
      ¬ HasRight (st.1.view 1) .observe 4 ∧ ¬ HasRight (st.1.view 1) .modify 4 ∧
      ¬ Avail st.1 1 4 ∧ (st.1.view 1).Active 4 ∧ EffAnchorOKC st.1 4 ((st.1.view 1).pframe 5) ∧
      ∀ o, (RI KF).reject (.kernel (.free 4 0)) 0 o st' := by
  obtain ⟨st, st', hr, hs, hv⟩ := step_facts (rs := remote) (r := .kernel (.depend 5 4)) (c := 1)
    (f := fun (st st' : RefState) => (decide (HasRight (st.1.view 1) .observe 4),
      decide (HasRight (st.1.view 1) .modify 4), decide (Avail st.1 1 4),
      refRej? KF (.kernel (.free 4 0)) 0 st')) (v := (false, false, false, true))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hv
  obtain ⟨ha, ho⟩ := depend_ok (kstep_inv hs)
  exact ⟨st, st', hr, hs, of_decide_eq_false h₁, of_decide_eq_false h₂, of_decide_eq_false h₃, ha,
    ho, refRej?_sound KF mutexLayout h₄⟩

/-- **Twin (1): without the dependency** (Spec 1 §70): the `free` of the unit by context 0 is
`ok`. -/
theorem witness_remoteDepend_none :
    ∃ st, LRun KF mutexLayout st0 (remote.map labC) st ∧
      ∃ st', (RI KF).step (.kernel (.free 4 0)) 0 () st st' := by
  obtain ⟨st, hr, hv⟩ := reach_facts (rs := remote) (f := okB (.kernel (.free 4 0)) 0) (v := true)
    (by decide +kernel)
  exact ⟨st, hr, okB_sound hv⟩

/-- Context 0 allocates the unit of root 4, derives from its root authority the authority 5 over
the leaf 4, and creates context 1 from its frame, yielding 5 to it, with the local 5 (authority 6,
held by the frame 1). -/
def granted : List (RefReq × Nat) :=
  [(.kernel (.alloc 0 1 u1), 0), (.kernel (.derive 4 [4] .observe), 0), (.spawn [5] [(none, 0)], 0)]

/-- **Twin (2): an authorized dependency, ended before the closing** (B2.8.4; Spec 1 §64, §69,
§70; C4). The derivative 5 of the unit is yielded to context 1 at its creation and is available to
it; `depend 5 5` by context 1 is `ok`, and the `free` of the unit by context 0 is then `reject`;
after context 1 ends `5` and releases the derivative, the `free` is `ok`. -/
theorem witness_grantedDepend :
    (∃ st st', LRun KF mutexLayout st0 (granted.map labC) st ∧ Avail st.1 1 5 ∧
      (RI KF).step (.kernel (.depend 5 5)) 1 () st st' ∧
      ∀ o, (RI KF).reject (.kernel (.free 4 0)) 0 o st') ∧
    ∃ st, LRun KF mutexLayout st0 ((granted ++ [(RefReq.kernel (.depend 5 5), 1),
        (RefReq.kernel (.endUse 5), 1), (RefReq.kernel (.release 5), 1)]).map labC) st ∧
      ∃ st', (RI KF).step (.kernel (.free 4 0)) 0 () st st' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨st, st', hr, hs, hv⟩ := step_facts (rs := granted) (r := .kernel (.depend 5 5)) (c := 1)
      (f := fun (st st' : RefState) => (decide (Avail st.1 1 5), refRej? KF (.kernel (.free 4 0)) 0 st'))
      (v := (true, true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨st, st', hr, of_decide_eq_true hv.1, hs, refRej?_sound KF mutexLayout hv.2⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := granted ++ [(RefReq.kernel (.depend 5 5), 1),
        (RefReq.kernel (.endUse 5), 1), (RefReq.kernel (.release 5), 1)])
      (f := okB (.kernel (.free 4 0)) 0) (v := true) (by decide +kernel)
    exact ⟨st, hr, okB_sound hv⟩

/-- Context 0 creates context 1 from the base frame (local 4), then enters a frame 2 with the
locals 5 and 6, writes 5, and allocates from the provider 5 the unit of root 7 (authority 7) for
the slot 6. -/
def unrelated : List (RefReq × Nat) :=
  [(.spawn [] [(none, 0)], 0), (.kernel (.enter [] [(none, 0), (none, 0)]), 0),
   (.kernel (.write 5 [5]), 0), (.kernel (.alloc 5 6 u1), 0)]

/-- **Twin (3): a context created before the entry in the frame** (Spec 1 §64.3; C3; B2.8.4).
The frame 2 of the holder of the anchor 7 is not an `ancestorC` of the frame 1 of the local 4 of
context 1: every outcome of `depend 4 7` by context 1 is `reject` (`depend_reject`), although the
other preconditions hold. -/
theorem witness_unrelatedDepend :
    ∃ st, LRun KF mutexLayout st0 (unrelated.map labC) st ∧
      (st.1.view 1).Usable 4 ∧ HasRight (st.1.view 1) .modify 4 ∧ (st.1.view 1).Active 7 ∧
      (∀ o, opStepC KF.toK (.depend 4 7) 1 st.1 o → o = .reject) ∧
      ∀ o, (RI KF).reject (.kernel (.depend 4 7)) 1 o st := by
  obtain ⟨st, hr, hv⟩ := reach_facts (rs := unrelated)
    (f := fun st => ((decide ((st.1.view 1).Usable 4), decide (HasRight (st.1.view 1) .modify 4),
      decide ((st.1.view 1).Active 7)),
      ((st.1.A[st.1.flat.effAnchor 7]?).bind fun z => st.1.flat.hframe z.holder,
        (st.1.view 1).pframe 4, decide (st.1.ancestorC 2 1), decide (DependPreC st.1 1 4 7))))
    (v := ((true, true, true), (some 2, some 1, false, false))) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, h₆, h₇⟩ := hv
  have hna : ∀ z g f, st.1.A[st.1.flat.effAnchor 7]? = some z → st.1.flat.hframe z.holder = some g →
      (st.1.view 1).pframe 4 = some f → ¬ st.1.ancestorC g f := by
    intro z g f hz hg hf
    rw [hz, Option.bind_some, hg, Option.some.injEq] at h₄
    rw [hf, Option.some.injEq] at h₅
    subst h₄ h₅
    exact of_decide_eq_false h₆
  exact ⟨st, hr, of_decide_eq_true h₁, of_decide_eq_true h₂, of_decide_eq_true h₃,
    fun _ h => depend_reject hna h, depend_rej h₇⟩

/-! ## The guarantee on `depend` along a run (B2.8.4) -/

/-- The state before the step `i` of a run of requests from the initial state. -/
def runStates (rs : List (RefReq × Nat)) (i : Nat) : RefState := (rr st0 (rs.take i)).getD st0

/-- Every prefix of the run of requests `rs` is computed. -/
def prefixesOk (rs : List (RefReq × Nat)) : Bool :=
  (List.range (rs.length + 1)).all fun i => (rr st0 (rs.take i)).isSome

/-- A computed run of requests is a run of the reference (C2). -/
theorem run_of_isSome {rs : List (RefReq × Nat)} (h : (rr st0 rs).isSome = true) :
    ∃ st, LRun KF mutexLayout st0 (rs.map labC) st := by
  cases hr : rr st0 rs with
  | none => rw [hr] at h; cases h
  | some st => exact ⟨st, rr_sound hr⟩

/-- Every step `depend q x` of a context `c` in `lbls` takes an anchor available to `c` in the
state before it, as a Boolean. -/
def depGuarB (σ : Nat → RefState) (lbls : List Label) : Bool :=
  (List.range lbls.length).all fun i => match lbls[i]? with
    | some (.kernel c (.depend _ x)) => decide (Avail (σ i).1 c x)
    | _ => true

/-- The check gives the guarantee on `depend` (B2.8.4). -/
theorem depGuar_of {σ : Nat → RefState} {lbls : List Label} (h : depGuarB σ lbls = true) :
    DepGuar σ lbls := by
  intro i hi c q x he
  have hc := List.all_eq_true.1 h i (List.mem_range.2 hi)
  rw [List.getElem?_eq_getElem hi, he] at hc
  exact of_decide_eq_true hc

/-- The run of `granted`, then `depend 5 5`, `endUse 5` and `release 5` by context 1. -/
def grantedRun : List (RefReq × Nat) :=
  granted ++ [(.kernel (.depend 5 5), 1), (.kernel (.endUse 5), 1), (.kernel (.release 5), 1)]

/-- The run of `remote`, then `depend 5 4` by context 1. -/
def remoteRun : List (RefReq × Nat) := remote ++ [(.kernel (.depend 5 4), 1)]

/-- **Habitation of the guarantee on `depend`** (B2.8.4). The run of `grantedRun` is a run of the
reference, every prefix of it is computed, its step 3 is `depend 5 5` by context 1, and every
`depend` of it takes an anchor available to its context in the state before it. -/
theorem witness_depGuar :
    (∃ st, LRun KF mutexLayout st0 (grantedRun.map labC) st) ∧
      prefixesOk grantedRun = true ∧
      (grantedRun.map labC)[3]? = some (.kernel 1 (.depend 5 5)) ∧
      DepGuar (runStates grantedRun) (grantedRun.map labC) :=
  ⟨run_of_isSome (by decide +kernel), by decide +kernel, rfl, depGuar_of (by decide +kernel)⟩

/-- **Twin: a dependency on an anchor that is not available** (B2.8.4). The run of `remoteRun` is a
run of the reference, every prefix of it is computed, and the guarantee on `depend` fails at its
step 2, `depend 5 4` by context 1. -/
theorem witness_depGuar_fails :
    (∃ st, LRun KF mutexLayout st0 (remoteRun.map labC) st) ∧
      prefixesOk remoteRun = true ∧
      (remoteRun.map labC)[2]? = some (.kernel 1 (.depend 5 4)) ∧
      ¬ DepGuar (runStates remoteRun) (remoteRun.map labC) := by
  have hn : decide (Avail (runStates remoteRun 2).1 1 4) = false := by decide +kernel
  exact ⟨run_of_isSome (by decide +kernel), by decide +kernel, rfl,
    fun hd => of_decide_eq_false hn (hd 2 (by decide) 1 5 4 rfl)⟩

/-! ## Closing without order (B2.8.2) -/

/-- Context 0 allocates the unit of root 4, derives from its root authority the authority 5 in
mode `Modify` over the leaf 4, and creates context 1, yielding 5 to it; context 1 writes the leaf 4
through 5 and releases 5. -/
def unordered : List (RefReq × Nat) :=
  [(.kernel (.alloc 0 1 u1), 0), (.kernel (.derive 4 [4] .modify), 0), (.spawn [5] [], 0),
   (.kernel (.write 5 [4]), 1), (.kernel (.release 5), 1)]

/-- **Closing without order** (Spec 1 §70; C51; B2.8.2). Context 1 has written in the unit through
a yielded derivative, then released it; it is still live, and was neither terminated nor joined:
the run has no `terminate` and no `join`. The `free` of the unit by context 0 is `ok`: the kernel
asks for no `hb` order. -/
theorem witness_unordered :
    ∃ st, LRun KF mutexLayout st0 (unordered.map labC) st ∧ st.1.Live 1 ∧
      ∃ st', (RI KF).step (.kernel (.free 4 0)) 0 () st st' := by
  obtain ⟨st, hr, hv⟩ := reach_facts (rs := unordered)
    (f := fun st => (decide (st.1.Live 1), okB (.kernel (.free 4 0)) 0 st)) (v := (true, true))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  exact ⟨st, hr, of_decide_eq_true hv.1, okB_sound hv.2⟩

/-! ## Stability of the closing under another context (B2.8.4) -/

/-- An authority available to a context is an authority of the state. -/
theorem avail_lt {s : SC} {c x : Nat} (h : Avail s c x) : x < s.A.length := by
  obtain ⟨y, hy, ho⟩ := h
  have hx : s.A[x]? ≠ none := by
    intro hn
    rcases List.mem_cons.1 hy with rfl | hy
    · rw [hn] at ho; exact ho
    · have horg : s.flat.org x = none := by
        show (s.A[x]?).bind (·.origin) = none
        rw [hn]; rfl
      unfold S3.ancs chain at hy
      cases x with
      | zero => cases hy
      | succ k =>
        unfold chainF at hy
        rw [horg] at hy
        cases hy
  match Nat.lt_or_ge x s.A.length with
  | .inl hl => exact hl
  | .inr hg => exact (hx (List.getElem?_eq_none_iff.2 hg)).elim

/-- `UnitUntouched`, checked on the authorities of the state. -/
theorem untouched_of {s : SC} {c p : Nat}
    (h : ∀ x < s.A.length, Avail s c x → ¬ Touches s p x ∧ ∀ z ∈ s.flat.ancs x, ¬ Touches s p z) :
    UnitUntouched s c p :=
  fun x hx => h x (avail_lt hx) hx

/-- **Habitation of the hypotheses of the stability of `read`** (B2.8.4). After `remote` and a
write of its local by context 1: `free 4 0` is enabled for context 0, the unit 4 is owned by the
slot 1, neither is touched by an authority available to context 1, and `read 5 [5]` by context 1
is `ok`; the authority 5 is available to context 1, so the hypotheses on the unit and its slot
constrain it; `freeStable_read` keeps `free 4 0` enabled after it. -/
theorem witness_stable_read :
    ∃ st st', LRun KF mutexLayout st0 ((remote ++ [(RefReq.kernel (.write 5 [5]), 1)]).map labC) st ∧
      (RI KF).step (.kernel (.read 5 [5])) 1 () st st' ∧
      FreePre KF.toK (st.1.view 0) 4 0 ∧ OptP (st.1.P[4]?) (fun pl => pl.owner = .place 1) False ∧
      Avail st.1 1 5 ∧ UnitUntouched st.1 1 4 ∧ UnitUntouched st.1 1 1 ∧
      FreePre KF.toK (st'.1.view 0) 4 0 := by
  obtain ⟨st, st', hr, hs, hv⟩ := step_facts (rs := remote ++ [(RefReq.kernel (.write 5 [5]), 1)])
    (r := .kernel (.read 5 [5])) (c := 1)
    (f := fun (st _ : RefState) => (decide (FreePre KF.toK (st.1.view 0) 4 0),
      decide (OptP (st.1.P[4]?) (fun (pl : Place) => pl.owner = .place 1) False),
      decide (∀ x < st.1.A.length, Avail st.1 1 x →
        ¬ Touches st.1 4 x ∧ ∀ z ∈ st.1.flat.ancs x, ¬ Touches st.1 4 z),
      decide (∀ x < st.1.A.length, Avail st.1 1 x →
        ¬ Touches st.1 1 x ∧ ∀ z ∈ st.1.flat.ancs x, ¬ Touches st.1 1 z), decide (Avail st.1 1 5)))
    (v := (true, true, true, true, true)) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hv
  have hu₁ := untouched_of (of_decide_eq_true h₃)
  have hu₂ := untouched_of (of_decide_eq_true h₄)
  exact ⟨st, st', hr, hs, of_decide_eq_true h₁, of_decide_eq_true h₂, of_decide_eq_true h₅, hu₁, hu₂,
    freeStable_read KF.toK 5 [5] st.1 st'.1 0 1 4 0 1 (by decide) (of_decide_eq_true h₁)
      (of_decide_eq_true h₂) hu₁ hu₂ (fun _ _ h => by cases h) (kstep_inv hs)⟩

/-- **The availability of the anchor of `depend` is needed** (B2.8.4). After `remote`, `free 4 0`
is enabled for context 0, neither the unit 4 nor its slot 1 is touched by an authority available
to context 1, and the anchor 4 is not available to context 1; `depend 5 4` by context 1 is `ok`
and `free 4 0` is no longer enabled: without the availability of the anchor, the statement of
stability fails for `depend`. -/
theorem witness_stable_depend_needs_avail :
    ∃ st st' : RefState, LRun KF mutexLayout st0 (remote.map labC) st ∧
      opStepC KF.toK (.depend 5 4) 1 st.1 (.ok st'.1) ∧
      FreePre KF.toK (st.1.view 0) 4 0 ∧ OptP (st.1.P[4]?) (fun pl => pl.owner = .place 1) False ∧
      UnitUntouched st.1 1 4 ∧ UnitUntouched st.1 1 1 ∧ ¬ Avail st.1 1 4 ∧
      ¬ FreePre KF.toK (st'.1.view 0) 4 0 := by
  obtain ⟨st, st', hr, hs, hv⟩ := step_facts (rs := remote) (r := .kernel (.depend 5 4)) (c := 1)
    (f := fun (st st' : RefState) => (decide (FreePre KF.toK (st.1.view 0) 4 0),
      decide (OptP (st.1.P[4]?) (fun (pl : Place) => pl.owner = .place 1) False),
      decide (∀ x < st.1.A.length, Avail st.1 1 x →
        ¬ Touches st.1 4 x ∧ ∀ z ∈ st.1.flat.ancs x, ¬ Touches st.1 4 z),
      decide (∀ x < st.1.A.length, Avail st.1 1 x →
        ¬ Touches st.1 1 x ∧ ∀ z ∈ st.1.flat.ancs x, ¬ Touches st.1 1 z),
      decide (Avail st.1 1 4), decide (FreePre KF.toK (st'.1.view 0) 4 0)))
    (v := (true, true, true, true, false, false)) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hv
  exact ⟨st, st', hr, kstep_inv hs, of_decide_eq_true h₁, of_decide_eq_true h₂,
    untouched_of (of_decide_eq_true h₃), untouched_of (of_decide_eq_true h₄),
    of_decide_eq_false h₅, of_decide_eq_false h₆⟩

/-! ## Non-superposition on a graph (B2.1.2; C27, C51) -/

/-- No leaf is accessed by both steps `i` and `j` in the sense of 11e, as a Boolean. -/
def noCommonLeafB (ks : KShared) (L : MutexLayout) (R : CtlOrders)
    (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label) (i j : Nat) : Bool :=
  match lbls[i]?, lbls[j]? with
  | some li, some lj =>
    match classify ks L R (σ i) li, classify ks L R (σ j) lj with
    | some a, some b => a.all fun x => b.all fun y => x.leaf != y.leaf
    | _, _ => true
  | _, _ => true

/-- The check gives that no leaf is accessed by both steps (C36, C38, C39). -/
theorem noCommonLeaf_of {ks : KShared} {L : MutexLayout} {R : CtlOrders}
    {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {i j : Nat}
    (h : noCommonLeafB ks L R σ lbls i j = true) :
    ¬ ∃ x y, StepAccess ks L R σ lbls i x ∧ StepAccess ks L R σ lbls j y ∧ x.leaf = y.leaf := by
  rintro ⟨x, y, ⟨hi, a, ha, hx⟩, ⟨hj, b, hb, hy⟩, hl⟩
  unfold noCommonLeafB at h
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h
  simp only [ha, hb, List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact h x hx y hy hl

/-- A computed access of the step `i` is an access of that step (C36, C38, C39). -/
theorem stepAccess_of {ks : KShared} {L : MutexLayout} {R : CtlOrders}
    {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {i l : Nat} {ls : List Nat}
    (hi : i < lbls.length)
    (h : (classify ks L R (σ i) lbls[i]).map (·.map (·.leaf)) = some ls) (hl : l ∈ ls) :
    ∃ x, StepAccess ks L R σ lbls i x ∧ x.leaf = l := by
  cases ha : classify ks L R (σ i) lbls[i] with
  | none => rw [ha] at h; cases h
  | some acc =>
    rw [ha, Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    exact ⟨x, ⟨hi, acc, ha, hx⟩, rfl⟩

/-- **Twin of non-superposition: end, then begin** (B2.1.2; C27, C51). On the accepted twin of the
storage-reuse witness of the concurrency model, the write of `X` by context 1 (event 4, step 3) and
the write of `Y` by context 0 (event 11, step 9) conflict; no leaf is accessed by both steps;
`HbIrrefl`, `LifetimeOrdered`, Q2 and Q3 hold; the end of validity of `X` (event 9) is `hb`-before
the begin of validity of `Y` (event 10). `non_superposition` applies: the identities differ, an end
of one is `hb`-before a begin of the other, and the begins are not both `hb`-before the accesses. -/
theorem witness_reuse :
    s8tG.toGraph.HbIrrefl ∧ LifetimeOrdered s8tG.toGraph s8tD ∧
    CorrQ2 kAtomic mutexLayout refOrders s8tσ s8tL s8tG.toGraph s8tK s8tD ∧ CorrQ3 s8tD ∧
    s8tK.ev 3 = some 4 ∧ s8tK.ev 9 = some 11 ∧ s8tG.toGraph.IsAcc 4 ∧ s8tG.toGraph.IsAcc 11 ∧
    s8tG.toGraph.Conflict 4 11 ∧
    (∃ x, StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 3 x ∧ x.leaf = 7) ∧
    (∃ y, StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 9 y ∧ y.leaf = 8) ∧
    (¬ ∃ x y, StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 3 x ∧
      StepAccess kAtomic mutexLayout refOrders s8tσ s8tL 9 y ∧ x.leaf = y.leaf) ∧
    s8tG.toGraph.EndOf 9 (s8tD.sid 4) ∧ s8tG.toGraph.BeginOf 10 (s8tD.sid 11) ∧
    s8tG.toGraph.HB 9 10 ∧
    s8tD.sid 4 ≠ s8tD.sid 11 ∧
    ¬ ((∀ w, s8tG.toGraph.BeginOf w (s8tD.sid 11) → s8tG.toGraph.HB w 4) ∧
      (∀ w, s8tG.toGraph.BeginOf w (s8tD.sid 4) → s8tG.toGraph.HB w 11)) := by
  obtain ⟨hS, -, hq2, hq3, -⟩ := witness_s8_twin (pm := fun _ _ _ _ _ _ => true)
  have hirr : s8tG.toGraph.HbIrrefl := hS.consistent.2.2.2.2.1
  have hL := hS.lifetime
  have hno := noCommonLeaf_of (ks := kAtomic) (L := mutexLayout) (R := refOrders) (σ := s8tσ)
    (lbls := s8tL) (i := 3) (j := 9) (by decide +kernel)
  have hc : s8tG.toGraph.Conflict 4 11 := by decide +kernel
  obtain ⟨hne, -, hn⟩ := non_superposition (σ := s8tσ) s8tD hirr hL hq2 hq3 (i := 3) (j := 9)
    (a := 4) (d := 11) (by decide) (by decide) (by decide +kernel) (by decide +kernel) hc hno
  exact ⟨hirr, hL, hq2, hq3, by decide, by decide, by decide +kernel, by decide +kernel, hc,
    stepAccess_of (by decide) (by decide +kernel) (List.mem_singleton_self 7),
    stepAccess_of (by decide) (by decide +kernel) (List.mem_singleton_self 8), hno,
    by decide, by decide, by decide +kernel, hne, hn⟩

end Ern.ControlFlow.ScopeConcW
```


### `formal/Ern/ControlFlow/ScopeRefWitnesses.lean` (810 lignes)

```lean
import Ern.ControlFlow.ScopeExec
import Ern.ControlFlow.WitnessBase
import Ern.ConcurrencyModel.WitnessFrames

/-!
# Structured control on the reference instance: execution witnesses

Executions of the structured machine of B2.8.1 of the control flow design text on the reference
instance, from the initial state of Spec 1 §47, computed by the executor of
`Ern.ControlFlow.ScopeExec` (every computed run is a run). Each witness states the verdict that its
source clause gives, the verdict obtained, and its twin. A `reject` is checked by the relation of
its operation (Spec 1 §58), and the absence of a step by the statements of `ScopeForms`.

The statics (Spec 1 §47): place 0 is the provider (`Init`), place 1 the owner slot of the units,
place 2 an outer place `x` (`Init`), place 3 an outer place `y` (`Uninit`); each has a root
authority of the same index, held by frame 0. Units are allocated by `alloc 0 1 shape` and their
roots are numbered from 4.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.ScopeRefW

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.B2

/-! ## Contracts -/

/-- The test contract of the frame witnesses of Spec 2 (nothing declared disjoint, nothing pinned,
every place deallocable, every deallocation compatible, every allocation satisfiable). -/
abbrev KF : KShared := kFrames

/-- The capacity contract (B2.1.4) on `KF`, for the slot 1. -/
abbrev KC (cap : Nat) : KShared := capKS KF [1] cap

instance (cap : Nat) : DecidablePred (KC cap).toK.Pinned :=
  fun _ => inferInstanceAs (Decidable False)
instance (cap : Nat) : DecidablePred (KC cap).toK.SharedMutable :=
  fun l => inferInstanceAs (Decidable (l ∈ ([] : List Nat)))
instance (cap : Nat) : DecidablePred (KC cap).toK.Deallocable :=
  fun _ => inferInstanceAs (Decidable True)
instance (cap : Nat) : ∀ p a, Decidable ((KC cap).toK.FreeCompat p a) :=
  fun _ _ => inferInstanceAs (Decidable True)
instance (cap : Nat) : ∀ p ls s, Decidable ((KC cap).toK.Satisfiable p ls s) :=
  fun _ ls s => inferInstanceAs (Decidable (load s [1] + ls.length ≤ cap))

/-! ## Programs, runs and their reading -/

section Run

variable (ks : KShared) [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.SharedMutable]
  [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] [DecidablePred ks.toK.Deallocable]
  [∀ p a, Decidable (ks.toK.FreeCompat p a)]

/-- The interface of the witnesses. -/
abbrev RI (ks : KShared) : OpInterface := refInterface ks mutexLayout

/-- The scope operations of the witnesses: `free r 0` ends the unit of root `r` (B2.8.1). -/
abbrev ops (ks : KShared) : ScopeOps (RI ks) := refOps ks mutexLayout 0

/-- The statics of the witnesses (Spec 1 §47). -/
def statics : Statics :=
  [((none, none, 0), true), ((none, none, 0), false), ((none, none, 0), true),
    ((none, none, 0), false)]

/-- The initial configuration: context 0 starts `p` from the initial state (Spec 1 §47). -/
def init (p : SProg (RI ks)) : SConfig (RI ks) :=
  ⟨(SC.ofS3 (S3.init statics), [], []), [(0, SThread.start p)]⟩

/-- An operation with a fixed request. -/
def op (r : RefReq) (hr : refKind r = .plain := by rfl) (h : SHandler (RI ks) := .trap) :
    SProg (RI ks) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) none h

/-- A scope whose unit has the shape `shape`, from the provider 0 for the slot 1 (B2.1.4). -/
def sc (shape : LocalShape) (x : Nat) (h : SHandler (RI ks)) (b : SProg (RI ks)) :
    SProg (RI ks) :=
  .scope ⟨.kernel (.alloc 0 1 shape), rfl⟩ x h b

/-- The run of `n` moves of context 0. -/
def run (p : SProg (RI ks)) (n : Nat) :
    Option (List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks)) :=
  srunX (refIExecB ks mutexLayout) (ops ks) (init ks p) (List.replicate n (mv ks mutexLayout 0))

/-- The requests of the operation steps of a run. -/
def okReqs (tr : List (StepLabel (RI ks) × SConfig (RI ks))) : List RefReq :=
  tr.filterMap fun x => match x.1 with
    | .op _ r _ _ => some r
    | _ => none

/-- The requests of the failure steps of a run. -/
def failReqs (tr : List (StepLabel (RI ks) × SConfig (RI ks))) : List RefReq :=
  tr.filterMap fun x => match x.1 with
    | .fail _ r _ => some r
    | _ => none

/-- The request in front of context 0. -/
def headReq (cfg : SConfig (RI ks)) : Option RefReq :=
  (cfg.thr 0).bind fun th => match th.head (ops ks) with
    | .req r _ => some r
    | _ => none

/-- Context 0 has finished. -/
def isFinished (cfg : SConfig (RI ks)) : Bool :=
  match cfg.thr 0 with
  | some th => match th.head (ops ks) with
    | .finished => true
    | _ => false
  | none => false

/-- Context 0 has trapped. -/
def isTrapped (cfg : SConfig (RI ks)) : Bool :=
  match cfg.thr 0 with
  | some th => th.trapped
  | none => false

/-- The identities of the iteration activations met along a run (B2.5.1). -/
def iterIds (tr : List (StepLabel (RI ks) × SConfig (RI ks))) : List Nat :=
  (tr.filterMap fun x => (x.2.thr 0).bind fun th => match th.kont with
    | .act .iter _ id _ :: _ => some id
    | _ => none).eraseDups

/-- The request in front of context 0 is the allocation request `r` of a scope. -/
def scopeHead (r : RefReq) (cfg : SConfig (RI ks)) : Bool :=
  match cfg.thr 0 with
  | some th => match th.focus with
    | .run (.scope a _ _ _) => decide (a.1 = r)
    | _ => false
  | none => false

/-- The context and the request of an operation step. -/
def labOp : StepLabel (RI ks) → Option (Nat × RefReq)
  | .op c r _ _ => some (c, r)
  | _ => none

/-- The roots of the units of the continuation of context 0. -/
def unitsAt (cfg : SConfig (RI ks)) : Option (List Nat) :=
  (cfg.thr 0).map fun th => kunits th.kont

/-- A run of `n` moves of context 0, one more step, then a run of `m` moves, read by `f`. -/
def run3 {α : Type} (p : SProg (RI ks)) (n m : Nat)
    (f : List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks) →
      StepLabel (RI ks) × SConfig (RI ks) →
      List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks) → α) : Option α :=
  (run ks p n).bind fun x =>
    (sstepX (refIExecB ks mutexLayout) (ops ks) x.2 (mv ks mutexLayout 0)).bind fun y =>
      (srunX (refIExecB ks mutexLayout) (ops ks) y.2 (List.replicate m (mv ks mutexLayout 0))).map
        fun z => f x y z

end Run

section Facts

variable {ks : KShared}

/-- A computed reading of a run is the reading of a run of the structured machine. -/
theorem run_facts [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.SharedMutable]
    [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] [DecidablePred ks.toK.Deallocable]
    [∀ p a, Decidable (ks.toK.FreeCompat p a)] {α : Type} {p : SProg (RI ks)} {n : Nat}
    {f : List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks) → α} {v : α}
    (h : (run ks p n).map f = some v) :
    ∃ tr cfg, SRun (ops ks) (init ks p) tr cfg ∧ f (tr, cfg) = v := by
  cases hr : run ks p n with
  | none => rw [hr] at h; cases h
  | some x =>
    rw [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨x.1, x.2, srunX_sound _ _ hr, h⟩

/-- **A request of class `reject` blocks its context** (Spec 1 §58; B2.4.1): when the check finds
the request in front of context 0 of class `reject`, it is so for every observation, and context
0 has no step. -/
theorem rejected [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.Deallocable]
    [∀ p a, Decidable (ks.toK.FreeCompat p a)] {cfg : SConfig (RI ks)} {r : RefReq} (hh : headReq ks cfg = some r)
    (hj : refRej? ks r 0 cfg.st = true) :
    (∀ o, (RI ks).reject r 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops ks) cfg l cfg' := by
  refine ⟨refRej?_sound ks mutexLayout hj, fun hl => ?_⟩
  unfold headReq at hh
  cases hth : cfg.thr 0 with
  | none => rw [hth] at hh; cases hh
  | some th =>
    rw [hth, Option.bind_some] at hh
    split at hh
    · rename_i r' h hhd
      cases hh
      exact blocked_no_step hth hhd (fun o => .inl (refRej?_sound ks mutexLayout hj o)) hl
    · cases hh

/-- **After a trap, no context has a step** (B2.4.1, B2.7.2). -/
theorem trapped_stuck {cfg : SConfig (RI ks)} (h : isTrapped ks cfg = true) :
    ∀ {l cfg'}, ¬ SStep (ops ks) cfg l cfg' := by
  unfold isTrapped at h
  cases hth : cfg.thr 0 with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    exact trap_global ⟨0, th, hth, h⟩

/-- The scope head of the reading. -/
theorem scopeHead_spec {cfg : SConfig (RI ks)} {r : RefReq} (h : scopeHead ks r cfg = true) :
    ∃ th a x hd b, cfg.thr 0 = some th ∧ th.focus = .run (.scope a x hd b) ∧ a.1 = r := by
  unfold scopeHead at h
  cases hth : cfg.thr 0 with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    simp only at h
    cases hf : th.focus with
    | run p =>
      rw [hf] at h
      cases p with
      | scope a x hd b => exact ⟨th, a, x, hd, b, rfl, hf, of_decide_eq_true h⟩
      | _ => cases h
    | _ => rw [hf] at h; cases h

/-- Every label of a run of context 0 alone is a label of context 0. -/
theorem solo_of {tr : List (StepLabel (RI ks) × SConfig (RI ks))}
    (h : (tr.all fun x => x.1.ctx == 0) = true) : ∀ x ∈ tr, x.1.ctx = 0 :=
  fun x hx => Nat.eq_of_beq_eq_true (List.all_eq_true.1 h x hx)

/-- A computed reading of a run, a step and a run is the reading of runs and a step of the
structured machine. -/
theorem run3_facts [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.SharedMutable]
    [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] [DecidablePred ks.toK.Deallocable]
    [∀ p a, Decidable (ks.toK.FreeCompat p a)] {α : Type} {p : SProg (RI ks)} {n m : Nat}
    {f : List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks) →
      StepLabel (RI ks) × SConfig (RI ks) →
      List (StepLabel (RI ks) × SConfig (RI ks)) × SConfig (RI ks) → α} {v : α}
    (h : run3 ks p n m f = some v) :
    ∃ tr cfg l cfg' tr' cfg'', SRun (ops ks) (init ks p) tr cfg ∧ SStep (ops ks) cfg l cfg' ∧
      SRun (ops ks) cfg' tr' cfg'' ∧ f (tr, cfg) (l, cfg') (tr', cfg'') = v := by
  unfold run3 at h
  cases hr : run ks p n with
  | none => rw [hr] at h; cases h
  | some x =>
    rw [hr, Option.bind_some] at h
    cases hs : sstepX (refIExecB ks mutexLayout) (ops ks) x.2 (mv ks mutexLayout 0) with
    | none => rw [hs] at h; cases h
    | some y =>
      rw [hs, Option.bind_some] at h
      cases hr' : srunX (refIExecB ks mutexLayout) (ops ks) y.2
          (List.replicate m (mv ks mutexLayout 0)) with
      | none => rw [hr'] at h; cases h
      | some z =>
        rw [hr', Option.map_some, Option.some.injEq] at h
        exact ⟨x.1, x.2, y.1, y.2, z.1, z.2, srunX_sound _ _ hr, sstepX_sound _ _ hs,
          srunX_sound _ _ hr', h⟩

/-- An operation step is a step of the interface (B2.8.1). -/
theorem step_of_op {cfg cfg' : SConfig (RI ks)} {c : Nat} {r : RefReq} {o : RefObs r} {w : Nat}
    (h : SStep (ops ks) cfg (.op c r o w) cfg') : (RI ks).step r c o cfg.st cfg'.st := by
  cases h with
  | op _ _ _ hstep _ hcfg => subst hcfg; exact hstep

/-- The units read in the continuation of context 0. -/
theorem unitsAt_spec {cfg : SConfig (RI ks)} {l : List Nat} (h : unitsAt ks cfg = some l) :
    ∃ th, cfg.thr 0 = some th ∧ kunits th.kont = l := by
  unfold unitsAt at h
  cases hth : cfg.thr 0 with
  | none => rw [hth] at h; cases h
  | some th => rw [hth, Option.map_some, Option.some.injEq] at h; exact ⟨th, rfl, h⟩

/-- A root is among the places released with it (§70). -/
theorem self_mem_unitPlaces {s : S3} {u : Nat} (hu : u < s.P.length) : u ∈ unitPlaces s u :=
  List.mem_filter.2 ⟨List.mem_range.2 hu, decide_eq_true (Or.inl ⟨hu, Or.inl rfl⟩)⟩

end Facts

/-! ## Shapes -/

/-- A unit of one place (B2.1.4). -/
def u1 : LocalShape := [(none, 0)]

/-- A unit of a root and one part, allocated when 4 places exist. -/
def u2 : LocalShape := [(none, 0), (some 4, 0)]

/-- A unit of a root and two parts, allocated when 4 places exist. -/
def u3 : LocalShape := [(none, 0), (some 4, 0), (some 4, 0)]

/-! ## The initial state -/

/-- The initial view has no unit for the slot 1 (B2.1.4). -/
theorem init_noUnit (ks : KShared) (p : SProg (RI ks)) :
    ∀ u, ¬ IsUnit ((init ks p).st.1.view 0) [1] u := by
  intro u hu
  have hlt := IsUnit.lt hu
  have h : ∀ u < 4, ¬ IsUnit ((SC.ofS3 (S3.init statics)).view 0) [1] u := by decide
  exact h u hlt hu

/-- The initial view satisfies `ProviderOK` for the provider 0 and the slot 1. -/
theorem init_providerOK (ks : KShared) (p : SProg (RI ks)) :
    ProviderOK ((init ks p).st.1.view 0) 0 [1] := by
  show ProviderOK ((SC.ofS3 (S3.init statics)).view 0) 0 [1]
  decide

/-- The initial state satisfies the invariants of the reference (C2, Spec 1 §47). -/
theorem init_kInvCA (ks : KShared) (p : SProg (RI ks)) : KInvCA (init ks p).st.1 :=
  (init_inv (k := KF.toK) (testKS_dd _ _ _) (by decide) mutexLayout).1

/-! ## (1) Sibling scopes (B2.1.4; B2-T17, B2-T33) -/

/-- Two sibling scopes of one place each. -/
def siblings (ks : KShared) : SProg (RI ks) := .seq (sc ks u1 0 .trap .skip) (sc ks u1 1 .trap .skip)

/-- Two nested scopes of one place each; the inner one has a failure continuation. -/
def nested (ks : KShared) : SProg (RI ks) := sc ks u1 0 .trap (sc ks u1 1 (.cont .skip) .skip)

/-- **Sibling scopes** (B2.1.4, B2.8.1 step 4; Spec 1 §70, §71). Under the capacity contract with
the capacity of one unit of one place, the two allocations of sibling scopes are `ok`: the
terminal request of the first unit, root 4, precedes the allocation of the second, root 5, and both
roots are distinct (`witness_siblings_close` derives the death of the first unit from the
postcondition of its terminal request). Twin: two nested scopes under the same capacity: the inner allocation is of class
`fail`, its failure continuation applies, and only the outer unit is freed. -/
theorem witness_siblings :
    (∃ tr cfg, SRun (ops (KC 1)) (init (KC 1) (siblings (KC 1))) tr cfg ∧
      okReqs (KC 1) tr = [.kernel (.alloc 0 1 u1), .kernel (.free 4 0), .kernel (.alloc 0 1 u1),
        .kernel (.free 5 0)] ∧ failReqs (KC 1) tr = [] ∧ isFinished (KC 1) cfg = true) ∧
    ∃ tr cfg, SRun (ops (KC 1)) (init (KC 1) (nested (KC 1))) tr cfg ∧
      okReqs (KC 1) tr = [.kernel (.alloc 0 1 u1), .kernel (.free 4 0)] ∧
      failReqs (KC 1) tr = [.kernel (.alloc 0 1 u1)] ∧ isFinished (KC 1) cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 1) (p := siblings (KC 1)) (n := 12)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.free 4 0), .kernel (.alloc 0 1 u1),
        .kernel (.free 5 0)], [], true))
      (f := fun x => (okReqs (KC 1) x.1, failReqs (KC 1) x.1, isFinished (KC 1) x.2))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2.1, hv.2.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 1) (p := nested (KC 1)) (n := 7)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.free 4 0)], [.kernel (.alloc 0 1 u1)], true))
      (f := fun x => (okReqs (KC 1) x.1, failReqs (KC 1) x.1, isFinished (KC 1) x.2))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2.1, hv.2.2⟩

/-- **The end of the first sibling unit** (B2.1.5, B2.8.1 step 4; Spec 1 §70). At the terminal
request of the first unit, `close_post` makes its places dead and not usable; the allocation of the
second unit follows, in the rest of the run. -/
theorem witness_siblings_close :
    ∃ tr cfg l cfg' tr' cfg'', SRun (ops (KC 1)) (init (KC 1) (siblings (KC 1))) tr cfg ∧
      SStep (ops (KC 1)) cfg l cfg' ∧ SRun (ops (KC 1)) cfg' tr' cfg'' ∧
      labOp (KC 1) l = some (0, .kernel (.free 4 0)) ∧
      (∀ q ∈ unitPlaces (cfg.st.1.view 0) 4,
        (cfg'.st.1.view 0).dead q = true ∧ ¬ (cfg'.st.1.view 0).Usable q) ∧
      okReqs (KC 1) tr' = [.kernel (.alloc 0 1 u1), .kernel (.free 5 0)] ∧
      failReqs (KC 1) tr' = [] := by
  obtain ⟨tr, cfg, l, cfg', tr', cfg'', hr, hs, hr', hv⟩ := run3_facts (ks := KC 1)
    (p := siblings (KC 1)) (n := 4) (m := 7)
    (f := fun _ y z => (labOp (KC 1) y.1, okReqs (KC 1) z.1, failReqs (KC 1) z.1))
    (v := (some (0, .kernel (.free 4 0)), [.kernel (.alloc 0 1 u1), .kernel (.free 5 0)], []))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃⟩ := hv
  cases l with
  | op c r o w =>
    simp only [labOp, Option.some.injEq, Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    exact ⟨tr, cfg, _, cfg', tr', cfg'', hr, hs, hr', rfl, (close_post (step_of_op hs)).1, h₂, h₃⟩
  | ctl c => simp [labOp] at h₁
  | fail c r o => simp [labOp] at h₁

/-! ## (2) A loop with a scope in its body (B2.5.1, B2.7.1; B2-T03, B2-T07) -/

/-- A loop whose body is a scope that registers a `defer` reading `x`, then leaves the
iteration by `xfer next`, or by `xfer brk` when its root is `stop`. -/
def loopScope (stop : Nat) : SProg (RI KF) :=
  .loop (sc KF u1 0 .trap (.seq (.defer .always (op KF (.kernel (.read 2 [2]))))
    (.ite (fun e => e 0 == stop) (.xfer .brk .normal) (.xfer .next .normal))))

/-- **Two iterations with a scope in the body** (B2.5.1, B2.7.1, B2.8.1; Spec 1 §70, §71). Each
iteration allocates a fresh root, 4 then 5. On `xfer next`, the action registered in the iteration
runs, then the terminal request of its unit, before the allocation of the next iteration. Twin: the
body leaves by `xfer brk` in its first iteration: one allocation, its action, its terminal request,
and the loop ends. -/
theorem witness_loop :
    (∃ tr cfg, SRun (ops KF) (init KF (loopScope 5)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 4 0),
        .kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 5 0)] ∧
      isFinished KF cfg = true) ∧
    ∃ tr cfg, SRun (ops KF) (init KF (loopScope 4)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 4 0)] ∧
      isFinished KF cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := loopScope 5) (n := 31)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 4 0),
        .kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 5 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := loopScope 4) (n := 17)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.read 2 [2]), .kernel (.free 4 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-! ## (3) A condition after the end of a unit (B2.4.2; B2-T25) -/

/-- A scope writes the part 5 of its unit; after the scope, a branch reads it. -/
def condAfter : SProg (RI KF) :=
  .seq (sc KF u2 0 .trap (op KF (.kernel (.write 4 [5]))))
    (.ite (fun _ => true) (op KF (.kernel (.read 4 [5]))) .skip)

/-- The scope encloses the branch. -/
def condInside : SProg (RI KF) :=
  sc KF u2 0 .trap (.seq (op KF (.kernel (.write 4 [5])))
    (.ite (fun _ => true) (op KF (.kernel (.read 4 [5]))) .skip))


/-- The hygiene of `condInside` (B2.1.4) for the provider 0 and the slot 1. -/
theorem condInside_hyg : Hyg [1] 0 condInside :=
  ⟨⟨1, u2, rfl, List.mem_singleton_self 1, 0, [(some 4, 0)], rfl, by decide⟩, trivial,
    ⟨fun _ => ⟨_, rfl, by decide⟩, trivial⟩, ⟨fun _ => ⟨_, rfl, by decide⟩, trivial⟩, trivial⟩

/-- **Region of a condition** (B2.4.2, B2.8.1; Spec 1 §66, §70). The unit is freed before the
selected branch, whose body reads a part of it: the read is of class `reject` and the context has
no step. Twin: the scope encloses the branch: the read is `ok`, then the unit is freed and the
context finishes. -/
theorem witness_cond :
    (∃ tr cfg, SRun (ops KF) (init KF condAfter) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u2), .kernel (.write 4 [5]), .kernel (.free 4 0)] ∧
      headReq KF cfg = some (.kernel (.read 4 [5])) ∧
      (∀ o, (RI KF).reject (.kernel (.read 4 [5])) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg') ∧
    ∃ tr cfg, SRun (ops KF) (init KF condInside) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u2), .kernel (.write 4 [5]), .kernel (.read 4 [5]),
        .kernel (.free 4 0)] ∧ isFinished KF cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := condAfter) (n := 7)
      (v := ([.kernel (.alloc 0 1 u2), .kernel (.write 4 [5]), .kernel (.free 4 0)],
        some (.kernel (.read 4 [5])), true))
      (f := fun x => (okReqs KF x.1, headReq KF x.2,
        refRej? KF (.kernel (.read 4 [5])) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, (rejected h₂ h₃).1, (rejected h₂ h₃).2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := condInside) (n := 10)
      (v := ([.kernel (.alloc 0 1 u2), .kernel (.write 4 [5]), .kernel (.read 4 [5]),
        .kernel (.free 4 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-- **The closing of a unit on a hygienic program** (B2.1.5, B2.8.1 step 4, B2.8.3; Spec 1 §70).
The program `condInside` satisfies the hypotheses of `coherence`; its run reaches the terminal
request of its unit. There, `coherence` gives that the root is a unit; `close_post` gives that the
places of the unit are dead and not usable after the step, hence that the root is no longer a unit,
and that the invariants of the reference hold after it; `storage_end` gives that the step is the
operation of the context on the terminal request, in front of the closing item of the unit. -/
theorem witness_close :
    ∃ tr cfg l cfg', SRun (ops KF) (init KF condInside) tr cfg ∧ SStep (ops KF) cfg l cfg' ∧
      labOp KF l = some (0, .kernel (.free 4 0)) ∧
      IsUnit (cfg.st.1.view 0) [1] 4 ∧ ¬ IsUnit (cfg'.st.1.view 0) [1] 4 ∧
      (∃ th o w res ι k, cfg.thr 0 = some th ∧ l = .op 0 (.kernel (.free 4 0)) o w ∧
        th.focus = .ret ∧ th.kont = .closing (.unit 4) [] res ι :: k) ∧
      (∀ q ∈ unitPlaces (cfg.st.1.view 0) 4,
        (cfg'.st.1.view 0).dead q = true ∧ ¬ (cfg'.st.1.view 0).Usable q) ∧
      KInvCA cfg'.st.1 := by
  obtain ⟨tr, cfg, l, cfg', -, -, hr, hs, -, hv⟩ := run3_facts (ks := KF) (p := condInside)
    (n := 7) (m := 0)
    (f := fun x y _ => (x.1.all fun z => z.1.ctx == 0, unitsAt KF x.2, labOp KF y.1))
    (v := (true, some [4], some (0, .kernel (.free 4 0)))) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃⟩ := hv
  have hsolo := solo_of h₁
  obtain ⟨th, hth, hk⟩ := unitsAt_spec h₂
  have hdd : DDSound KF.toK := testKS_dd _ _ _
  have hI := refInv_run 0 hdd hr hsolo (refInv_start rfl condInside_hyg (init_providerOK _ _)
    (init_noUnit _ _) (init_kInvCA _ _))
  obtain ⟨hco₁, -, -, -⟩ := coherence (ks := KF) 0 hdd (init_kInvCA _ _) rfl condInside_hyg
    (init_providerOK _ _) (init_noUnit _ _) hr hsolo
  have hu : IsUnit (cfg.st.1.view 0) [1] 4 :=
    (hco₁ th hth).2 4 (by rw [hk]; exact List.mem_singleton_self 4)
  cases l with
  | op c r o w =>
    simp only [labOp, Option.some.injEq, Prod.mk.injEq] at h₃
    obtain ⟨rfl, rfl⟩ := h₃
    have hpost := close_post (step_of_op hs)
    have hu' : ¬ IsUnit (cfg'.st.1.view 0) [1] 4 :=
      fun h => (hpost.1 4 (self_mem_unitPlaces (IsUnit.lt hu))).2 h.2.2
    exact ⟨tr, cfg, _, cfg', hr, hs, rfl, hu, hu',
      storage_end 0 hdd (init_kInvCA _ _) rfl condInside_hyg (init_providerOK _ _)
        (init_noUnit _ _) hr hsolo hs rfl hu hu', hpost.1, hpost.2.2.2.2.1 hdd hI.kinv⟩
  | ctl c => simp [labOp] at h₃
  | fail c r o => simp [labOp] at h₃

/-! ## (4) An empty scope (B2.8.1 step 4; B2-T38) -/

/-- An empty scope; its failure continuation is `skip`. -/
def emptyScope (ks : KShared) : SProg (RI ks) := sc ks u1 0 (.cont .skip) .skip

/-- **Empty scope** (B2.8.1 step 4; Spec 1 §70, §71). The terminal request of a unit never
initialized is emitted and is `ok`; the leaf of the unit is still `Uninit`.
Twin: under the capacity contract with capacity 0, the allocation is of class `fail`: its failure
continuation applies, no terminal request is emitted, and the context finishes. -/
theorem witness_empty :
    (∃ tr cfg, SRun (ops KF) (init KF (emptyScope KF)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1), .kernel (.free 4 0)] ∧
      cfg.st.1.I 4 = .uninit ∧ isFinished KF cfg = true) ∧
    ∃ tr cfg, SRun (ops (KC 0)) (init (KC 0) (emptyScope (KC 0))) tr cfg ∧
      okReqs (KC 0) tr = [] ∧ failReqs (KC 0) tr = [.kernel (.alloc 0 1 u1)] ∧
      isFinished (KC 0) cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := emptyScope KF) (n := 6)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.free 4 0)], true, true))
      (f := fun x => (okReqs KF x.1, decide (x.2.st.1.I 4 = .uninit), isFinished KF x.2))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, of_decide_eq_true hv.2.1, hv.2.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 0) (p := emptyScope (KC 0)) (n := 4)
      (v := ([], [.kernel (.alloc 0 1 u1)], true))
      (f := fun x => (okReqs (KC 0) x.1, failReqs (KC 0) x.1, isFinished (KC 0) x.2))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2.1, hv.2.2⟩

/-! ## (5) A place carried by a loop (B2.5.2; CF-T05) -/

/-- A scope around a loop whose body writes the unit on one path only, then reads it and leaves
the loop. -/
def carried (w : Bool) : SProg (RI KF) :=
  sc KF u1 0 .trap (.loop (.seq (.ite (fun _ => w) (op KF (.kernel (.write 4 [4]))) .skip)
    (.seq (op KF (.kernel (.read 4 [4]))) (.xfer .brk .normal))))

/-- **A place carried by a loop** (B2.5.2; Spec 1 §66). A path skips the write of the place, then
reads it: the read is of class `reject` and the context has no step. Twin: the path writes it: the
read is `ok`, the loop ends and the unit is freed. -/
theorem witness_carried :
    (∃ tr cfg, SRun (ops KF) (init KF (carried false)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1)] ∧
      headReq KF cfg = some (.kernel (.read 4 [4])) ∧
      (∀ o, (RI KF).reject (.kernel (.read 4 [4])) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg') ∧
    ∃ tr cfg, SRun (ops KF) (init KF (carried true)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1), .kernel (.write 4 [4]), .kernel (.read 4 [4]),
        .kernel (.free 4 0)] ∧ isFinished KF cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := carried false) (n := 7)
      (v := ([.kernel (.alloc 0 1 u1)], some (.kernel (.read 4 [4])), true))
      (f := fun x => (okReqs KF x.1, headReq KF x.2,
        refRej? KF (.kernel (.read 4 [4])) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, (rejected h₂ h₃).1, (rejected h₂ h₃).2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := carried true) (n := 16)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.write 4 [4]), .kernel (.read 4 [4]),
        .kernel (.free 4 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-! ## (6) A deferred read of a transferred place (B2.7.2; CF-T06, CF-T16, B2-T24) -/

/-- A block registers an action reading `x` with the filter `f`, transfers `x` to `y`, and leaves
normally, or by an exit of class `error` when `err` holds. -/
def deferRead (f : DeferFilter) (err : Bool) : SProg (RI KF) :=
  .block 0 (.seq (.defer f (op KF (.kernel (.read 2 [2]))))
    (.seq (op KF (.kernel (.transfer 2 3))) (if err then .xfer (.named 0) .error else .skip)))

/-- **A deferred read of a transferred place** (B2.7.1, B2.7.2; Spec 1 §63, §66). A `defer`
reads `x`, the body transfers `x`: at the exit, the read of the action is of class `reject` and the
context has no step. Twin: with an `errdefer`, the action is not selected on the exit of class
`normal`, and the context finishes; it is selected on the exit of class `error`, and its read is of
class `reject`. -/
theorem witness_deferRead :
    (∃ tr cfg, SRun (ops KF) (init KF (deferRead .always false)) tr cfg ∧
      okReqs KF tr = [.kernel (.transfer 2 3)] ∧
      headReq KF cfg = some (.kernel (.read 2 [2])) ∧
      (∀ o, (RI KF).reject (.kernel (.read 2 [2])) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg') ∧
    (∃ tr cfg, SRun (ops KF) (init KF (deferRead .onError false)) tr cfg ∧
      okReqs KF tr = [.kernel (.transfer 2 3)] ∧ isFinished KF cfg = true) ∧
    ∃ tr cfg, SRun (ops KF) (init KF (deferRead .onError true)) tr cfg ∧
      okReqs KF tr = [.kernel (.transfer 2 3)] ∧
      headReq KF cfg = some (.kernel (.read 2 [2])) ∧
      (∀ o, (RI KF).reject (.kernel (.read 2 [2])) 0 o cfg.st) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := deferRead .always false) (n := 10)
      (v := ([.kernel (.transfer 2 3)], some (.kernel (.read 2 [2])), true))
      (f := fun x => (okReqs KF x.1, headReq KF x.2,
        refRej? KF (.kernel (.read 2 [2])) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, (rejected h₂ h₃).1, (rejected h₂ h₃).2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := deferRead .onError false) (n := 12)
      (v := ([.kernel (.transfer 2 3)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := deferRead .onError true) (n := 10)
      (v := ([.kernel (.transfer 2 3)], some (.kernel (.read 2 [2])), true))
      (f := fun x => (okReqs KF x.1, headReq KF x.2,
        refRej? KF (.kernel (.read 2 [2])) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, (rejected h₂ h₃).1⟩

/-! ## (7) A derivative of a part stored in an outer place (B2.8.1; B2-T04) -/

/-- A scope derives an observation of its part 5 and stores it in the outer place `x`; with `tw`,
an action registered first ends the use of `x`. -/
def storedOut (tw : Bool) : SProg (RI KF) :=
  sc KF u2 0 .trap (.seq (if tw then .defer .always (op KF (.kernel (.endUse 2))) else .skip)
    (.seq (op KF (.kernel (.derive 4 [5] .observe))) (op KF (.kernel (.store 5 2)))))

/-- **A derivative of a part stored in an outer place** (B2.8.1 steps 3–4; Spec 1 §60, §65, §70).
At the exit, the terminal request of the unit is of class `reject`, neither `fail` nor a trap, and
the context has no step. Twin: an action ends the use of the dependent place first: the terminal
request is `ok` and the context finishes. -/
theorem witness_storedOut :
    (∃ tr cfg, SRun (ops KF) (init KF (storedOut false)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u2), .kernel (.derive 4 [5] .observe),
        .kernel (.store 5 2)] ∧ failReqs KF tr = [] ∧ isTrapped KF cfg = false ∧
      headReq KF cfg = some (.kernel (.free 4 0)) ∧
      (∀ o, (RI KF).reject (.kernel (.free 4 0)) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg') ∧
    ∃ tr cfg, SRun (ops KF) (init KF (storedOut true)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u2), .kernel (.derive 4 [5] .observe),
        .kernel (.store 5 2), .kernel (.endUse 2), .kernel (.free 4 0)] ∧
      isFinished KF cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := storedOut false) (n := 9)
      (v := ([.kernel (.alloc 0 1 u2), .kernel (.derive 4 [5] .observe), .kernel (.store 5 2)],
        [], false, some (.kernel (.free 4 0)), true))
      (f := fun x => (okReqs KF x.1, failReqs KF x.1, isTrapped KF x.2, headReq KF x.2,
        refRej? KF (.kernel (.free 4 0)) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, h₃, h₄, (rejected h₄ h₅).1, (rejected h₄ h₅).2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := storedOut true) (n := 16)
      (v := ([.kernel (.alloc 0 1 u2), .kernel (.derive 4 [5] .observe), .kernel (.store 5 2),
        .kernel (.endUse 2), .kernel (.free 4 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-! ## (8) A pointer from a part to another (B2.8.1) -/

/-- A scope derives an observation of its part 6 and stores it in its part 5; with `tw`, an action
registered first ends the use of the part 5. -/
def innerPtr (tw : Bool) : SProg (RI KF) :=
  sc KF u3 0 .trap (.seq (if tw then .defer .always (op KF (.kernel (.endUse 5))) else .skip)
    (.seq (op KF (.kernel (.derive 4 [6] .observe))) (op KF (.kernel (.store 5 5)))))

/-- **A pointer from a part to another** (B2.8.1 steps 3–4; Spec 1 §60, §65, §69, §70). The
terminal request of the unit is of class `reject` and the context has no step. Twin: a `defer` ends
the use of the holder: the terminal request is `ok` and the context finishes. -/
theorem witness_innerPtr :
    (∃ tr cfg, SRun (ops KF) (init KF (innerPtr false)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u3), .kernel (.derive 4 [6] .observe),
        .kernel (.store 5 5)] ∧
      headReq KF cfg = some (.kernel (.free 4 0)) ∧
      (∀ o, (RI KF).reject (.kernel (.free 4 0)) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg') ∧
    ∃ tr cfg, SRun (ops KF) (init KF (innerPtr true)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u3), .kernel (.derive 4 [6] .observe),
        .kernel (.store 5 5), .kernel (.endUse 5), .kernel (.free 4 0)] ∧
      isFinished KF cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := innerPtr false) (n := 9)
      (v := ([.kernel (.alloc 0 1 u3), .kernel (.derive 4 [6] .observe), .kernel (.store 5 5)],
        some (.kernel (.free 4 0)), true))
      (f := fun x => (okReqs KF x.1, headReq KF x.2,
        refRej? KF (.kernel (.free 4 0)) 0 x.2.st)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact ⟨tr, cfg, hr, h₁, h₂, (rejected h₂ h₃).1, (rejected h₂ h₃).2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := innerPtr true) (n := 16)
      (v := ([.kernel (.alloc 0 1 u3), .kernel (.derive 4 [6] .observe), .kernel (.store 5 5),
        .kernel (.endUse 5), .kernel (.free 4 0)], true))
      (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-! ## (9) An action that traps (B2.4.1, B2.7.2; B2-T09) -/

/-- A scope registers an action that opens a scope of one place, with `trap` as failure handling. -/
def trapAct (ks : KShared) : SProg (RI ks) := sc ks u1 0 .trap (.defer .always (sc ks u1 1 .trap .skip))

/-- The hygiene of `trapAct` (B2.1.4) for the provider 0 and the slot 1. -/
theorem trapAct_hyg (ks : KShared) : Hyg [1] 0 (trapAct ks) :=
  ⟨⟨1, u1, rfl, List.mem_singleton_self 1, 0, [], rfl, by decide⟩, trivial,
    ⟨1, u1, rfl, List.mem_singleton_self 1, 0, [], rfl, by decide⟩, trivial, trivial⟩

/-- **An action that traps** (B2.4.1, B2.7.2; Spec 1 §71). Under the capacity of one unit of one
place, the allocation of the action is of class `fail` and its handling is `trap`: no context has
a step any more, the terminal request of the unit is never emitted and, by `coherence`, the unit
stays `IsUnit`.
Twin: under a capacity of two, the action completes, its unit and then the outer one are freed,
and the context finishes. -/
theorem witness_trap :
    (∃ tr cfg, SRun (ops (KC 1)) (init (KC 1) (trapAct (KC 1))) tr cfg ∧
      okReqs (KC 1) tr = [.kernel (.alloc 0 1 u1)] ∧
      failReqs (KC 1) tr = [.kernel (.alloc 0 1 u1)] ∧
      IsUnit (cfg.st.1.view 0) [1] 4 ∧ ∀ {l cfg'}, ¬ SStep (ops (KC 1)) cfg l cfg') ∧
    ∃ tr cfg, SRun (ops (KC 2)) (init (KC 2) (trapAct (KC 2))) tr cfg ∧
      okReqs (KC 2) tr = [.kernel (.alloc 0 1 u1), .kernel (.alloc 0 1 u1),
        .kernel (.free 5 0), .kernel (.free 4 0)] ∧
      isFinished (KC 2) cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 1) (p := trapAct (KC 1)) (n := 5)
      (f := fun x => ((okReqs (KC 1) x.1, failReqs (KC 1) x.1),
        (x.1.all (fun z => z.1.ctx == 0), unitsAt (KC 1) x.2, isTrapped (KC 1) x.2)))
      (v := (([.kernel (.alloc 0 1 u1)], [.kernel (.alloc 0 1 u1)]), (true, some [4], true)))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hv
    obtain ⟨th, hth, hk⟩ := unitsAt_spec h₄
    obtain ⟨hco₁, -, -, -⟩ := coherence (ks := KC 1) 0 (show DDSound KF.toK from testKS_dd _ _ _) (init_kInvCA _ _) rfl
      (trapAct_hyg _) (init_providerOK _ _) (init_noUnit _ _) hr (solo_of h₃)
    exact ⟨tr, cfg, hr, h₁, h₂, (hco₁ th hth).2 4 (by rw [hk]; exact List.mem_singleton_self 4),
      trapped_stuck h₅⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 2) (p := trapAct (KC 2)) (n := 13)
      (v := ([.kernel (.alloc 0 1 u1), .kernel (.alloc 0 1 u1), .kernel (.free 5 0),
        .kernel (.free 4 0)], true))
      (f := fun x => (okReqs (KC 2) x.1, isFinished (KC 2) x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩

/-! ## (10) A branch that leaves its loop (B2.5.1; B2-T37) -/

/-- A loop whose body is a branch: `xfer brk` when `b`, `skip` otherwise. -/
def brkLoop (b : Bool) : SProg (RI KF) := .loop (.ite (fun _ => b) (.xfer .brk .normal) .skip)

/-- **A branch that leaves its loop** (B2.5.1, B2.6.1). When the selected branch is `xfer brk`, the
loop closes: one activation of the body only is ever created, and the context finishes. Twin: when
the selected branch is `skip`, the body completes and a second activation of the body is
created. -/
theorem witness_brk :
    (∃ tr cfg, SRun (ops KF) (init KF (brkLoop true)) tr cfg ∧
      (iterIds KF tr).length = 1 ∧ isFinished KF cfg = true) ∧
    ∃ tr cfg, SRun (ops KF) (init KF (brkLoop false)) tr cfg ∧ (iterIds KF tr).length = 2 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := brkLoop true) (n := 7)
      (v := (1, true))
      (f := fun x => ((iterIds KF x.1).length, isFinished KF x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := brkLoop false) (n := 8)
      (v := 2)
      (f := fun x => (iterIds KF x.1).length) (by decide +kernel)
    exact ⟨tr, cfg, hr, hv⟩

/-! ## Capacity on both sides of the bound (B2.1.4; B2-T27, B2-T30) -/

/-- A deferred action registers itself an action that opens a scope of two places, with `skip` as
failure continuation. -/
def nestedDefer (ks : KShared) : SProg (RI ks) :=
  .defer .always (.defer .always (sc ks u2 0 (.cont .skip) .skip))

/-- The demand of the program is the size of its scope (B2.1.4). -/
theorem nestedDefer_apeak (ks : KShared) : (nestedDefer ks).apeak refUsize = 2 := rfl

/-- **Capacity below the demand** (B2.1.4; Spec 1 §71). Under the capacity 1, below the demand 2,
the allocation of the inner action is of class `fail`, its failure continuation applies, no unit is
created and the context finishes. -/
theorem witness_capacity_below :
    ∃ tr cfg, SRun (ops (KC 1)) (init (KC 1) (nestedDefer (KC 1))) tr cfg ∧
      okReqs (KC 1) tr = [] ∧ failReqs (KC 1) tr = [.kernel (.alloc 0 1 u2)] ∧
      isFinished (KC 1) cfg = true := by
  obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 1) (p := nestedDefer (KC 1)) (n := 12)
      (v := ([], [.kernel (.alloc 0 1 u2)], true))
    (f := fun x => (okReqs (KC 1) x.1, failReqs (KC 1) x.1, isFinished (KC 1) x.2))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  exact ⟨tr, cfg, hr, hv.1, hv.2.1, hv.2.2⟩

/-- The hygiene of the program (B2.1.4) for the provider 0 and the slot 1. -/
theorem nestedDefer_hyg (ks : KShared) : Hyg [1] 0 (nestedDefer ks) :=
  ⟨⟨1, u2, rfl, List.mem_singleton_self 1, 0, [(some 4, 0)], rfl, by decide⟩, trivial, trivial⟩

/-- **Capacity at the bound, and habitation of the common hypotheses** (B2.1.4; Spec 1 §71). Under
the capacity 2, equal to the demand, the program satisfies every hypothesis of `capacity`,
`coherence` and `storage_end`: a sound declared disjointness, the invariants of the reference at the
start, the place of the deferred actions, hygiene, `ProviderOK` and no unit in the initial view, the
demand within the capacity. The run of context 0 alone reaches the allocation of the inner action;
`capacity` gives `K.Satisfiable` there and excludes the class `fail`, and `coherence` gives the
coherence of the control and the storage. The run then completes: the allocation is `ok` and the
unit is freed. -/
theorem witness_capacity_at :
    (∃ tr cfg, SRun (ops (KC 2)) (init (KC 2) (nestedDefer (KC 2))) tr cfg ∧
      (∀ x ∈ tr, x.1.ctx = 0) ∧ scopeHead (KC 2) (.kernel (.alloc 0 1 u2)) cfg = true ∧
      (KC 2).toK.Satisfiable 0 u2 (cfg.st.1.view 0) ∧
      ¬ refFail (KC 2) (.kernel (.alloc 0 1 u2)) 0 cfg.st ∧
      UnitsLive [1] cfg 0 ∧ UnitsExact [1] cfg 0) ∧
    ∃ tr cfg, SRun (ops (KC 2)) (init (KC 2) (nestedDefer (KC 2))) tr cfg ∧
      okReqs (KC 2) tr = [.kernel (.alloc 0 1 u2), .kernel (.free 4 0)] ∧
      failReqs (KC 2) tr = [] ∧ isFinished (KC 2) cfg = true := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 2) (p := nestedDefer (KC 2)) (n := 6)
      (v := (true, true))
      (f := fun x => (x.1.all fun y => y.1.ctx == 0,
        scopeHead (KC 2) (.kernel (.alloc 0 1 u2)) x.2)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    have hsolo := solo_of hv.1
    obtain ⟨th, a, x, hd, b, hth, hf, ha⟩ := scopeHead_spec hv.2
    have hdd : DDSound KF.toK := testKS_dd _ _ _
    have hcap := capacity 0 hdd (init_kInvCA _ _) rfl rfl (nestedDefer_hyg _)
      (init_providerOK _ _) (init_noUnit _ _) (Nat.le_of_eq (nestedDefer_apeak _)) hr hsolo hth hf
    obtain ⟨hco₁, hco₂, -, -⟩ := coherence (ks := KC 2) 0 hdd (init_kInvCA _ _) rfl
      (nestedDefer_hyg _) (init_providerOK _ _) (init_noUnit _ _) hr hsolo
    have hnf : ¬ refFail (KC 2) a.1 0 cfg.st := hcap.2 (refObs0 _)
    rw [ha] at hnf
    exact ⟨tr, cfg, hr, hsolo, hv.2, hcap.1 0 1 u2 ha, hnf, hco₁, hco₂⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 2) (p := nestedDefer (KC 2)) (n := 14)
      (v := ([.kernel (.alloc 0 1 u2), .kernel (.free 4 0)], [], true))
      (f := fun x => (okReqs (KC 2) x.1, failReqs (KC 2) x.1, isFinished (KC 2) x.2))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2.1, hv.2.2⟩

end Ern.ControlFlow.ScopeRefW
```


### `formal/Ern/ControlFlow/ScopeTermWitnesses.lean` (403 lignes)

```lean
import Ern.ControlFlow.ScopeTerm
import Ern.ControlFlow.ScopeRefWitnesses

/-!
# Mandatory termination: witnesses on the reference instance

Witnesses of the termination contract of B2.3.2 of the control flow design text (Design Note 001
§2.3) on the reference instance, with the contract `carrierT`: a place carries an obligation when
it holds an active authority among the declared carriers.

The kernel witnesses run requests of context 0 from the initial state of Spec 1 §47 (the statics
of `Ern.ControlFlow.ScopeRefW`: place 0 the provider, place 1 the slot, places 2 and 3 the outer
places `x` and `y`, each with the root authority of its index held by frame 0); every computed run
is a run of the reference (`LRun`). The verdict of the last request is read in the reference
(`LStep`, the relation of its operation) and in the interface under the contract. The structured
witnesses run the structured machine of B2.8.1 on the interface under the contract, by the
executor of `Ern.ControlFlow.ScopeExec` guarded by the contract.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.ScopeTermW

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow.ScopeRefW

/-! ## Kernel runs -/

/-- The initial state of the reference (Spec 1 §47). -/
def st0 : RefState := (SC.ofS3 (S3.init statics), [], [])

/-- The label of a request of context 0. -/
def lab (r : RefReq) : Label := refLabel r 0 (refObs0 r)

/-- The requests `rs` of context 0 from `st`, all successful. -/
def reqRun : RefState → List RefReq → Option RefState
  | st, [] => some st
  | st, r :: rs => (refStepB? KF mutexLayout r 0 (refObs0 r) st).bind fun st' => reqRun st' rs

/-- A computed run of requests is a run of the reference (C2). -/
theorem reqRun_sound : ∀ {st st' : RefState} {rs : List RefReq},
    reqRun st rs = some st' → LRun KF mutexLayout st (rs.map lab) st'
  | _, _, [], h => by cases h; exact .nil
  | st, _, r :: rs, h => by
    unfold reqRun at h
    cases hs : refStepB? KF mutexLayout r 0 (refObs0 r) st with
    | none => rw [hs] at h; cases h
    | some st₁ =>
      rw [hs, Option.bind_some] at h
      exact .cons (refStepB?_sound KF mutexLayout hs) (reqRun_sound h)

/-- A computed reading of the state reached by the requests `rs` is the reading of a state
reached by a run of the reference. -/
theorem reach_facts {α : Type} {rs : List RefReq} {f : RefState → α} {v : α}
    (h : (reqRun st0 rs).map f = some v) :
    ∃ st, LRun KF mutexLayout st0 (rs.map lab) st ∧ f st = v := by
  cases hr : reqRun st0 rs with
  | none => rw [hr] at h; cases h
  | some st => rw [hr, Option.map_some, Option.some.injEq] at h; exact ⟨st, reqRun_sound hr, h⟩

/-- The witness contract of the carriers `cs` on the reference (B2.3.2). -/
abbrev CT (cs : List Nat) : TermContract (RI KF) := carrierT cs

/-- The reference under the contract of the carriers `cs` (B2.3.2). -/
abbrev TI (cs : List Nat) : OpInterface := termInterface (RI KF) (CT cs)

/-- The request `r` of context 0 has a successful step in the reference and ends a value that
carries an obligation. -/
def layerRejects (cs : List Nat) (r : RefReq) (st : RefState) : Bool :=
  (refStepB? KF mutexLayout r 0 (refObs0 r) st).isSome && !decide (CarrierOK cs r 0 st)

/-- The request `r` of context 0 has a successful step in the reference and ends no value that
carries an obligation. -/
def layerAccepts (cs : List Nat) (r : RefReq) (st : RefState) : Bool :=
  (refStepB? KF mutexLayout r 0 (refObs0 r) st).isSome && decide (CarrierOK cs r 0 st)

/-- **The kernel accepts, the layer rejects** (B2.3.2): the check gives a successful step in the
reference and the class `reject` under the contract. -/
theorem layerRejects_sound {cs : List Nat} {r : RefReq} {st : RefState}
    (h : layerRejects cs r st = true) :
    (∃ st', (RI KF).step r 0 (refObs0 r) st st') ∧ (TI cs).reject r 0 (refObs0 r) st := by
  unfold layerRejects at h
  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h₁, h₂⟩ := h
  cases hs : refStepB? KF mutexLayout r 0 (refObs0 r) st with
  | none => rw [hs] at h₁; cases h₁
  | some st' =>
    exact ⟨⟨st', refStepB?_sound KF mutexLayout hs⟩,
      term_reject (carrierT cs) (X := refIExecB KF mutexLayout) hs
        (fun hE => h₂ (endOK_carrier_iff.1 hE))⟩

/-- The check gives a successful step under the contract (B2.3.2). -/
theorem layerAccepts_sound {cs : List Nat} {r : RefReq} {st : RefState}
    (h : layerAccepts cs r st = true) : ∃ st', (TI cs).step r 0 (refObs0 r) st st' := by
  unfold layerAccepts at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨h₁, h₂⟩ := h
  cases hs : refStepB? KF mutexLayout r 0 (refObs0 r) st with
  | none => rw [hs] at h₁; cases h₁
  | some st' => exact ⟨st', refStepB?_sound KF mutexLayout hs, endOK_carrier_iff.2 h₂⟩

/-! ## The kernel accepts, the layer rejects -/

/-- A carrier derived from `x` (authority 4) stored in `y` (place 3) (Spec 1 §60, §65). -/
def carUse : List RefReq := [.kernel (.derive 2 [2] .observe), .kernel (.store 4 3)]

/-- A unit of root 4 and part 5, and a carrier derived from `x` (authority 5) stored in the part 5
(Spec 1 §60, §65, §71). -/
def carFree : List RefReq :=
  [.kernel (.alloc 0 1 u2), .kernel (.derive 2 [2] .observe), .kernel (.store 5 5)]

/-- A carrier derived from `x` (authority 4), passed to a frame whose local is the place 4, and
stored there (Spec 1 §60, §65, §72). -/
def carExit : List RefReq :=
  [.kernel (.derive 2 [2] .observe), .kernel (.enter [4] [(none, 0)]), .kernel (.store 4 4)]

/-- **The kernel accepts, the layer rejects: end of use** (B2.3.2; Design Note 001 §2.3; Spec 1
§69). The place 3 holds the carrier 4: `endUse 3` has a successful step in the reference and is
`reject` under the contract. Twins: after the `release` of the carrier, `endUse 3` is accepted;
after the `transfer` of 3 to the place 1, `endUse 3` is accepted and the obligation is at 1. -/
theorem witness_endUse :
    (∃ st, LRun KF mutexLayout st0 (carUse.map lab) st ∧ (CT [4]).obl st 3 ∧
      (∃ st', (RI KF).step (.kernel (.endUse 3)) 0 () st st') ∧
      (TI [4]).reject (.kernel (.endUse 3)) 0 () st) ∧
    (∃ st, LRun KF mutexLayout st0 ((carUse ++ [RefReq.kernel (.release 4)]).map lab) st ∧
      ∃ st', (TI [4]).step (.kernel (.endUse 3)) 0 () st st') ∧
    ∃ st, LRun KF mutexLayout st0 ((carUse ++ [RefReq.kernel (.transfer 3 1)]).map lab) st ∧
      (∃ st', (TI [4]).step (.kernel (.endUse 3)) 0 () st st') ∧ (CT [4]).obl st 1 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carUse)
      (f := fun st => (decide ((CT [4]).obl st 3),
        layerRejects [4] (.kernel (.endUse 3)) st)) (v := (true, true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨st, hr, of_decide_eq_true hv.1, layerRejects_sound hv.2⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carUse ++ [RefReq.kernel (.release 4)])
      (f := layerAccepts [4] (.kernel (.endUse 3))) (v := true) (by decide +kernel)
    exact ⟨st, hr, layerAccepts_sound hv⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carUse ++ [RefReq.kernel (.transfer 3 1)])
      (f := fun st => (layerAccepts [4] (.kernel (.endUse 3)) st,
        decide ((CT [4]).obl st 1))) (v := (true, true))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨st, hr, layerAccepts_sound hv.1, of_decide_eq_true hv.2⟩

/-- **The kernel accepts, the layer rejects: end of a unit** (B2.3.2; Design Note 001 §2.3;
Spec 1 §70). The part 5 of the unit 4 holds the carrier 5: `free 4 0` has a successful step in the
reference and is `reject` under the contract. Twin: after the `release` of the carrier, it is
accepted. -/
theorem witness_free :
    (∃ st, LRun KF mutexLayout st0 (carFree.map lab) st ∧ (CT [5]).obl st 5 ∧
      (∃ st', (RI KF).step (.kernel (.free 4 0)) 0 () st st') ∧
      (TI [5]).reject (.kernel (.free 4 0)) 0 () st) ∧
    ∃ st, LRun KF mutexLayout st0 ((carFree ++ [RefReq.kernel (.release 5)]).map lab) st ∧
      ∃ st', (TI [5]).step (.kernel (.free 4 0)) 0 () st st' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carFree)
      (f := fun st => (decide ((CT [5]).obl st 5),
        layerRejects [5] (.kernel (.free 4 0)) st)) (v := (true, true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨st, hr, of_decide_eq_true hv.1, layerRejects_sound hv.2⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carFree ++ [RefReq.kernel (.release 5)])
      (f := layerAccepts [5] (.kernel (.free 4 0))) (v := true) (by decide +kernel)
    exact ⟨st, hr, layerAccepts_sound hv⟩

/-- **The kernel accepts, the layer rejects: frame exit** (B2.3.2; Design Note 001 §2.3; Spec 1
§72, §73). The local 4 of the entered frame holds the carrier 4: `exit` has a successful step in
the reference and is `reject` under the contract. Twin: after the `release` of the carrier, it is
accepted. -/
theorem witness_exit :
    (∃ st, LRun KF mutexLayout st0 (carExit.map lab) st ∧ (CT [4]).obl st 4 ∧
      (∃ st', (RI KF).step (.kernel .exit) 0 () st st') ∧
      (TI [4]).reject (.kernel .exit) 0 () st) ∧
    ∃ st, LRun KF mutexLayout st0 ((carExit ++ [RefReq.kernel (.release 4)]).map lab) st ∧
      ∃ st', (TI [4]).step (.kernel .exit) 0 () st st' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carExit)
      (f := fun st => (decide ((CT [4]).obl st 4),
        layerRejects [4] (.kernel .exit) st)) (v := (true, true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨st, hr, of_decide_eq_true hv.1, layerRejects_sound hv.2⟩
  · obtain ⟨st, hr, hv⟩ := reach_facts (rs := carExit ++ [RefReq.kernel (.release 4)])
      (f := layerAccepts [4] (.kernel .exit)) (v := true) (by decide +kernel)
    exact ⟨st, hr, layerAccepts_sound hv⟩

/-- **Initialization is not the criterion** (B2.3.2; Spec 1 §71). After `alloc 0 1 [root]`, the
slot 1 has no `Init` leaf and holds the root authority 4 of the storage 4 it owns, taken as a
carrier: `endUse 1` has a successful step in the reference and is `reject` under the contract. -/
theorem witness_uninitOwner :
    ∃ st, LRun KF mutexLayout st0 ([RefReq.kernel (.alloc 0 1 [(none, 0)])].map lab) st ∧
      (∀ l ∈ footprint st.1.P 1, st.1.I l ≠ .init) ∧ OwnedIn st.1.P 1 4 ∧
      OptP (st.1.A[4]?) (fun y => y.origin = none ∧ 4 ∈ y.footprint ∧ y.holder = .place 1 ∧
        y.active = true) False ∧
      (∃ st', (RI KF).step (.kernel (.endUse 1)) 0 () st st') ∧
      (TI [4]).reject (.kernel (.endUse 1)) 0 () st := by
  obtain ⟨st, hr, hv⟩ := reach_facts (rs := [RefReq.kernel (.alloc 0 1 [(none, 0)])])
    (f := fun st => (decide (∀ l ∈ footprint st.1.P 1, st.1.I l ≠ .init),
      decide (OwnedIn st.1.P 1 4), decide (OptP (st.1.A[4]?) (fun (y : Authority) => y.origin = none ∧
        4 ∈ y.footprint ∧ y.holder = .place 1 ∧ y.active = true) False),
      layerRejects [4] (.kernel (.endUse 1)) st)) (v := (true, true, true, true))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hv
  exact ⟨st, hr, of_decide_eq_true h₁, of_decide_eq_true h₂, of_decide_eq_true h₃,
    layerRejects_sound h₄⟩

/-! ## The structured machine under the contract -/

section Run

variable (cs : List Nat)

/-- The scope operations under the contract: `free r 0` ends the unit of root `r` (B2.8.1). -/
abbrev tops : ScopeOps (TI cs) := termOps (carrierT cs) (ops KF)

/-- The executor under the contract. -/
def tX : IExec (TI cs) := termIExec (carrierT cs) (refIExecB KF mutexLayout)

/-- A move of context 0. -/
def tmv : Move (TI cs) := ⟨0, refPick 0 false⟩

/-- The initial configuration: context 0 starts `p` from the initial state (Spec 1 §47). -/
def tinit (p : SProg (TI cs)) : SConfig (TI cs) := ⟨st0, [(0, SThread.start p)]⟩

/-- The run of `n` moves of context 0. -/
def trun (p : SProg (TI cs)) (n : Nat) :
    Option (List (StepLabel (TI cs) × SConfig (TI cs)) × SConfig (TI cs)) :=
  srunX (tX cs) (tops cs) (tinit cs p) (List.replicate n (tmv cs))

/-- An operation with a fixed request. -/
def top (r : RefReq) (hr : refKind r = .plain := by rfl) : SProg (TI cs) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) none .trap

/-- A scope whose unit has the shape `u2` (root 4, part 5), from the provider 0 for the slot 1
(B2.1.4). -/
def tsc (b : SProg (TI cs)) : SProg (TI cs) := .scope ⟨.kernel (.alloc 0 1 u2), rfl⟩ 0 .trap b

/-- The requests of the operation steps of a run. -/
def okR (tr : List (StepLabel (TI cs) × SConfig (TI cs))) : List RefReq :=
  tr.filterMap fun x => match x.1 with
    | .op _ r _ _ => some r
    | _ => none

/-- The requests of the failure steps of a run. -/
def failR (tr : List (StepLabel (TI cs) × SConfig (TI cs))) : List RefReq :=
  tr.filterMap fun x => match x.1 with
    | .fail _ r _ => some r
    | _ => none

/-- The request in front of context 0. -/
def headR (cfg : SConfig (TI cs)) : Option RefReq :=
  (cfg.thr 0).bind fun th => match th.head (tops cs) with
    | .req r _ => some r
    | _ => none

/-- Context 0 has finished. -/
def finished (cfg : SConfig (TI cs)) : Bool :=
  match cfg.thr 0 with
  | some th => match th.head (tops cs) with
    | .finished => true
    | _ => false
  | none => false

/-- Context 0 has trapped. -/
def trapped (cfg : SConfig (TI cs)) : Bool :=
  match cfg.thr 0 with
  | some th => th.trapped
  | none => false

end Run

section Facts

variable {cs : List Nat}

/-- A computed reading of a run is the reading of a run of the structured machine. -/
theorem trun_facts {α : Type} {p : SProg (TI cs)} {n : Nat}
    {f : List (StepLabel (TI cs) × SConfig (TI cs)) × SConfig (TI cs) → α} {v : α}
    (h : (trun cs p n).map f = some v) :
    ∃ tr cfg, SRun (tops cs) (tinit cs p) tr cfg ∧ f (tr, cfg) = v := by
  cases hr : trun cs p n with
  | none => rw [hr] at h; cases h
  | some x =>
    rw [hr, Option.map_some, Option.some.injEq] at h
    exact ⟨x.1, x.2, srunX_sound _ _ hr, h⟩

/-- **A terminal request refused by the contract blocks its context** (B2.3.2, B2.4.1): when the
check finds the kernel request in front of context 0 accepted by the reference and refused by the
contract, it is `reject` for every observation, and context 0 has no step. -/
theorem blocked {cfg : SConfig (TI cs)} {op : KernelOp} (hh : headR cs cfg = some (.kernel op))
    (hj : layerRejects cs (.kernel op) cfg.st = true) :
    (∀ o, (TI cs).reject (.kernel op) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (tops cs) cfg l cfg' := by
  have hr : ∀ o, (TI cs).reject (.kernel op) 0 o cfg.st := fun o => (layerRejects_sound hj).2
  refine ⟨hr, fun hl => ?_⟩
  unfold headR at hh
  cases hth : cfg.thr 0 with
  | none => rw [hth] at hh; cases hh
  | some th =>
    rw [hth, Option.bind_some] at hh
    split at hh
    · rename_i r' h hhd
      cases hh
      exact blocked_no_step hth hhd (fun o => .inl (hr o)) hl
    · cases hh

end Facts

/-! ## Exit of a scope under the contract -/

/-- The body that derives a carrier from `x` (authority 5) and stores it in the part 5. -/
def body0 (cs : List Nat) : SProg (TI cs) :=
  .seq (top cs (.kernel (.derive 2 [2] .observe))) (top cs (.kernel (.store 5 5)))

/-- The scope of `body0`, left by normal completion. -/
def exitN (cs : List Nat) : SProg (TI cs) := tsc cs (body0 cs)

/-- The scope of `body0`, left by a transfer to the enclosing block. -/
def exitX (cs : List Nat) : SProg (TI cs) :=
  .block 0 (tsc cs (.seq (body0 cs) (.xfer (.named 0) .normal)))

/-- `exitN` with a `defer` that releases the carrier. -/
def deferN (cs : List Nat) : SProg (TI cs) :=
  tsc cs (.seq (body0 cs) (.defer .always (top cs (.kernel (.release 5)))))

/-- `exitX` with a `defer` that releases the carrier. -/
def deferX (cs : List Nat) : SProg (TI cs) :=
  .block 0 (tsc cs (.seq (body0 cs) (.seq (.defer .always (top cs (.kernel (.release 5))))
    (.xfer (.named 0) .normal))))

/-- `exitN` where the value of the part 5 is transferred to `y` (place 3) before the exit, with
an `errdefer` that would release the carrier. -/
def moveOut (cs : List Nat) : SProg (TI cs) :=
  tsc cs (.seq (body0 cs) (.seq (.defer .onError (top cs (.kernel (.release 5))))
    (top cs (.kernel (.transfer 5 3)))))

/-- The requests of `body0` after the allocation of its unit. -/
def bodyReqs : List RefReq :=
  [.kernel (.alloc 0 1 u2), .kernel (.derive 2 [2] .observe), .kernel (.store 5 5)]

/-- **Exit of a scope under the contract** (B2.3.2, B2.7.2; B2.8.1 step 4). The part 5 of the unit
holds the carrier 5 at the exit. By normal completion, and by a transfer to the enclosing block,
the terminal request `free 4 0` is `reject` for every observation and context 0 has no step, with
no failure step and no trap; every operation step of the run satisfied the contract. -/
theorem witness_scopeExit :
    (∃ tr cfg, SRun (tops [5]) (tinit [5] (exitN [5])) tr cfg ∧ okR [5] tr = bodyReqs ∧
      failR [5] tr = [] ∧ trapped [5] cfg = false ∧ OpsEndOK (CT [5]) (tinit [5] (exitN [5])) tr ∧
      (∀ o, (TI [5]).reject (.kernel (.free 4 0)) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (tops [5]) cfg l cfg') ∧
    ∃ tr cfg, SRun (tops [5]) (tinit [5] (exitX [5])) tr cfg ∧ okR [5] tr = bodyReqs ∧
      failR [5] tr = [] ∧ trapped [5] cfg = false ∧ OpsEndOK (CT [5]) (tinit [5] (exitX [5])) tr ∧
      (∀ o, (TI [5]).reject (.kernel (.free 4 0)) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (tops [5]) cfg l cfg' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := trun_facts (cs := [5]) (p := exitN [5]) (n := 6)
      (f := fun x => ((okR [5] x.1, failR [5] x.1), (trapped [5] x.2, headR [5] x.2,
        layerRejects [5] (.kernel (.free 4 0)) x.2.st)))
      (v := ((bodyReqs, []), (false, some (.kernel (.free 4 0)), true))) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hv
    obtain ⟨hrj, hno⟩ := blocked h₄ h₅
    exact ⟨tr, cfg, hr, h₁, h₂, h₃, srun_endOK _ hr, hrj, hno⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := trun_facts (cs := [5]) (p := exitX [5]) (n := 10)
      (f := fun x => ((okR [5] x.1, failR [5] x.1), (trapped [5] x.2, headR [5] x.2,
        layerRejects [5] (.kernel (.free 4 0)) x.2.st)))
      (v := ((bodyReqs, []), (false, some (.kernel (.free 4 0)), true))) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hv
    obtain ⟨hrj, hno⟩ := blocked h₄ h₅
    exact ⟨tr, cfg, hr, h₁, h₂, h₃, srun_endOK _ hr, hrj, hno⟩

/-- **Twins of the exit under the contract** (B2.3.2, B2.7.2). A `defer` whose body releases the
carrier: both paths finish, the release before the terminal request. The value of the part 5 is
transferred to `y` before the exit, with an `errdefer` not selected on the normal exit: the path
finishes without the release, and the obligation is at the destination `y`. -/
theorem witness_scopeExit_twins :
    (∃ tr cfg, SRun (tops [5]) (tinit [5] (deferN [5])) tr cfg ∧
      okR [5] tr = bodyReqs ++ [.kernel (.release 5), .kernel (.free 4 0)] ∧
      finished [5] cfg = true) ∧
    (∃ tr cfg, SRun (tops [5]) (tinit [5] (deferX [5])) tr cfg ∧
      okR [5] tr = bodyReqs ++ [.kernel (.release 5), .kernel (.free 4 0)] ∧
      finished [5] cfg = true) ∧
    ∃ tr cfg, SRun (tops [5]) (tinit [5] (moveOut [5])) tr cfg ∧
      okR [5] tr = bodyReqs ++ [.kernel (.transfer 5 3), .kernel (.free 4 0)] ∧
      finished [5] cfg = true ∧ (CT [5]).obl cfg.st 3 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := trun_facts (cs := [5]) (p := deferN [5]) (n := 16)
      (f := fun x => (okR [5] x.1, finished [5] x.2))
      (v := (bodyReqs ++ [.kernel (.release 5), .kernel (.free 4 0)], true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := trun_facts (cs := [5]) (p := deferX [5]) (n := 22)
      (f := fun x => (okR [5] x.1, finished [5] x.2))
      (v := (bodyReqs ++ [.kernel (.release 5), .kernel (.free 4 0)], true)) (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2⟩
  · obtain ⟨tr, cfg, hr, hv⟩ := trun_facts (cs := [5]) (p := moveOut [5]) (n := 15)
      (f := fun x => (okR [5] x.1, finished [5] x.2,
        decide ((CT [5]).obl x.2.st 3)))
      (v := (bodyReqs ++ [.kernel (.transfer 5 3), .kernel (.free 4 0)], true, true))
      (by decide +kernel)
    simp only [Prod.mk.injEq] at hv
    exact ⟨tr, cfg, hr, hv.1, hv.2.1, of_decide_eq_true hv.2.2⟩

end Ern.ControlFlow.ScopeTermW
```


### `formal/Ern/ControlFlow/ScopeToy.lean` (237 lignes)

```lean
import Ern.ControlFlow.ScopeExit

/-!
# Structured control: a toy interface and an executor of the structured machine

A test module for the witnesses of the structured machine of block B2 of the control flow design
text (B2.4 to B2.8). The toy interface has a counter of roots, a list of live roots and a log of
events; an allocation creates the next root, the terminal request of a live root removes it, an
action is logged, a blocked request is legal and not enabled, a failing request is of class
`fail`, and an unknown root is rejected.

* `TI`, `TS`: the toy interface (B1.1.5) and its states; `tops`: its scope operations.
* `sstepC`: the step of a context computed from the classes of the toy interface; `sstepC_sound`:
  a computed step is a step of `SStep`; `srunC`, `srunC_sound`: runs along a schedule of
  contexts.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.Toy

/-- An event of the toy interface. -/
inductive TEv where
  | alloc (r : Nat)
  | free (r : Nat)
  | act (n : Nat)
deriving DecidableEq, Repr

/-- A state of the toy interface: the next root, the live roots, the log. -/
structure TS where
  next : Nat
  live : List Nat
  log : List TEv
deriving DecidableEq, Repr

/-- A request of the toy interface. -/
inductive TReq where
  | alloc
  | free (r : Nat)
  | act (n : Nat)
  | blocked (n : Nat)
  | failing (n : Nat)
  | ex
  | fin
deriving DecidableEq, Repr

/-- The outcome of a request from a state. -/
inductive TOut where
  | ok (st : TS)
  | fail
  | reject
  | notEnabled

/-- The outcome of a toy request (B1.2.4). -/
def tres : TReq → TS → TOut
  | .alloc, st => .ok ⟨st.next + 1, st.next :: st.live, st.log ++ [.alloc st.next]⟩
  | .free r, st => if r ∈ st.live then .ok ⟨st.next, st.live.erase r, st.log ++ [.free r]⟩
      else .reject
  | .act n, st => .ok { st with log := st.log ++ [.act n] }
  | .blocked _, _ => .notEnabled
  | .failing _, _ => .fail
  | .ex, _ => .reject
  | .fin, _ => .reject

/-- The kind of a toy request: frame exit and context end are only there for the interface. -/
def tkind : TReq → ReqKind
  | .ex => .exit
  | .fin => .finish
  | _ => .plain

/-- The toy interface (B1.1.5). -/
def TI : OpInterface where
  State := TS
  Req := TReq
  Obs _ := Unit
  step r _ _ st st' := ∃ st'', tres r st = .ok st'' ∧ st' = st''
  fail r _ _ st := ∃ h : tres r st = .fail, True
  reject r _ _ st := ∃ h : tres r st = .reject, True
  notEnabled r _ _ st := ∃ h : tres r st = .notEnabled, True
  kind := tkind
  exitReq := .ex
  finishReq := .fin
  newCtx _ := 0
  obsVal _ _ := 0
  classes r _ _ st := by
    cases h : tres r st with
    | ok st'' =>
      exact .inl ⟨⟨st'', st'', rfl, rfl⟩, fun ⟨e, _⟩ => (by cases e),
        fun ⟨e, _⟩ => (by cases e), fun ⟨e, _⟩ => (by cases e)⟩
    | fail =>
      exact .inr (.inl ⟨fun ⟨_, _, e, _⟩ => (by cases e), ⟨rfl, trivial⟩,
        fun ⟨e, _⟩ => (by cases e), fun ⟨e, _⟩ => (by cases e)⟩)
    | reject =>
      exact .inr (.inr (.inl ⟨fun ⟨_, _, e, _⟩ => (by cases e),
        fun ⟨e, _⟩ => (by cases e), ⟨rfl, trivial⟩,
        fun ⟨e, _⟩ => (by cases e)⟩))
    | notEnabled =>
      exact .inr (.inr (.inr ⟨fun ⟨_, _, e, _⟩ => (by cases e),
        fun ⟨e, _⟩ => (by cases e), fun ⟨e, _⟩ => (by cases e),
        ⟨rfl, trivial⟩⟩))
  exit_kind := rfl
  finish_kind := rfl

/-- A plain toy request. -/
def pr (r : TReq) (h : tkind r = .plain := by rfl) : ReqOf TI .plain := ⟨r, h⟩

/-- The scope operations of the toy interface (B2.8.1 step 4): the terminal request of the root
`r` is `free r`; an allocation creates the next root. -/
def tops : ScopeOps TI where
  freeReq r := pr (.free r)
  newRoot _ st := st.next

/-! ## The executor -/

/-- No control state of the table has trapped. -/
def noTrap (l : List (Nat × SThread TI)) : Bool := l.all fun e => !e.2.trapped

/-- The step of a control state `th` of context `c`, computed from the classes of the toy
interface. -/
def sstepTh (cfg : SConfig TI) (c : Nat) (th : SThread TI) : Option (StepLabel TI × SConfig TI) :=
  match th.head tops with
  | .ctl => th.ctlStep.map fun th' => (.ctl c, ⟨cfg.st, sset c th' cfg.threads⟩)
  | .req r h =>
    match tres r cfg.st, h with
    | .ok st', _ => some (.op c r () th.wval,
        ⟨st', sset c (th.okStep tops (TI.obsVal r ()) cfg.st) cfg.threads⟩)
    | .fail, some h => some (.fail c r (), ⟨cfg.st, sset c (th.failStep h) cfg.threads⟩)
    | _, _ => none
  | _ => none

/-- The step of context `c`, computed from the classes of the toy interface. -/
def sstepC (cfg : SConfig TI) (c : Nat) : Option (StepLabel TI × SConfig TI) :=
  if noTrap cfg.threads then (cfg.thr c).bind (sstepTh cfg c) else none

/-- A control state of the table belongs to it. -/
theorem sget_mem {c : Nat} {th : SThread TI} :
    ∀ {l : List (Nat × SThread TI)}, sget c l = some th → (c, th) ∈ l
  | [], h => by cases h
  | (d, u) :: l, h => by
    simp only [sget] at h
    by_cases hd : d = c
    · simp only [hd, ↓reduceIte, Option.some.injEq] at h
      subst hd; subst h; exact .head _
    · simp only [hd, ↓reduceIte] at h
      exact .tail _ (sget_mem h)

/-- A table with no trapped control state has no trapped context. -/
theorem noTrap_sound {cfg : SConfig TI} (h : noTrap cfg.threads = true) : ¬ cfg.SomeTrapped := by
  rintro ⟨c, th, hth, ht⟩
  have hm := sget_mem hth
  unfold noTrap at h
  have := List.all_eq_true.1 h _ hm
  simp only [ht, Bool.not_true, Bool.false_eq_true] at this

/-- **A computed step is a step** of the structured machine on the toy interface. -/
theorem sstepC_sound {cfg cfg' : SConfig TI} {c : Nat} {l : StepLabel TI}
    (h : sstepC cfg c = some (l, cfg')) : SStep tops cfg l cfg' := by
  unfold sstepC at h
  cases hnt : noTrap cfg.threads with
  | false => simp only [hnt, Bool.false_eq_true, ↓reduceIte] at h; cases h
  | true =>
  simp only [hnt, ↓reduceIte] at h
  have hn := noTrap_sound hnt
  cases hth : cfg.thr c with
  | none => rw [hth] at h; cases h
  | some th =>
  rw [hth, Option.bind_some] at h
  unfold sstepTh at h
  cases hhd : th.head tops with
  | ctl =>
    simp only [hhd] at h
    cases hc : th.ctlStep with
    | none => rw [hc] at h; cases h
    | some th' =>
      rw [hc] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .ctl hn hth hhd hc rfl
  | req r hh =>
    simp only [hhd] at h
    cases hr : tres r cfg.st with
    | ok st' =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .op (o := ()) hn hth hhd ⟨st', hr, rfl⟩ rfl rfl
    | fail =>
      cases hh with
      | none => simp only [hr] at h; cases h
      | some h0 =>
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .fail (o := ()) hn hth hhd ⟨hr, trivial⟩ rfl
    | reject => simp only [hr] at h; cases h
    | notEnabled => simp only [hr] at h; cases h
  | finished => simp only [hhd] at h; cases h
  | trapped => simp only [hhd] at h; cases h
  | unresolved => simp only [hhd] at h; cases h

/-- The run along a schedule of contexts; `none` as soon as the scheduled context has no step. -/
def srunC : SConfig TI → List Nat → Option (List (StepLabel TI × SConfig TI) × SConfig TI)
  | cfg, [] => some ([], cfg)
  | cfg, c :: cs =>
    match sstepC cfg c with
    | none => none
    | some (l, cfg₁) => (srunC cfg₁ cs).map fun (tr, cfg₂) => ((l, cfg₁) :: tr, cfg₂)

/-- **A computed run is a run** of the structured machine on the toy interface. -/
theorem srunC_sound : ∀ {cfg : SConfig TI} {cs : List Nat}
    {tr : List (StepLabel TI × SConfig TI)} {cfg' : SConfig TI},
    srunC cfg cs = some (tr, cfg') → SRun tops cfg tr cfg'
  | cfg, [], tr, cfg', h => by
    simp only [srunC, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact .nil
  | cfg, c :: cs, tr, cfg', h => by
    simp only [srunC] at h
    split at h
    · cases h
    · rename_i l cfg₁ hs
      cases hr : srunC cfg₁ cs with
      | none => rw [hr] at h; cases h
      | some p =>
        rw [hr] at h
        obtain ⟨tr', cfg₂⟩ := p
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .cons (sstepC_sound hs) (srunC_sound hr)

/-- The run of context `c` alone for `n` steps. -/
def solo (c n : Nat) : List Nat := List.replicate n c

/-- The single-context configuration of a program from a toy state. -/
def cfg1 (st : TS) (p : SProg TI) : SConfig TI := ⟨st, [(0, SThread.start p)]⟩

/-- The empty toy state. -/
def ts0 : TS := ⟨0, [], []⟩

end Ern.ControlFlow.Toy
```


### `formal/Ern/ControlFlow/ScopeWitnesses.lean` (375 lignes)

```lean
import Ern.ControlFlow.ScopeToy
import Ern.ControlFlow.ScopeActions
import Ern.ControlFlow.ScopeRegister

/-!
# Structured control: execution witnesses on the toy interface

Witnesses for block B2 of the control flow design text (B2.4.1, B2.5.1, B2.6.1, B2.7.1 to B2.7.3,
B2.8.1), computed by the executor of `ScopeToy` and checked by the kernel; every computed run is a
run of the structured machine (`srunC_sound`).

* An action whose request is not enabled: the closing waits, nothing else happens; its enabled
  twin completes the closing (B2.7.2).
* An action that traps: no other action starts, the terminal request is never emitted (B2.4.1,
  B2.7.2); with two contexts, the second, in front of an enabled request, makes no more steps,
  and advances in the twin without trap.
* Three units left by a transfer, the outermost with an action that creates and frees a unit `V`:
  the frees are `U3`, `U2`, `V`, `U1` (B2.6.1, B2.8.1).
* A registration site skipped by a transfer, mixed filters, two nested loops (B2.5.1, B2.7.1 to
  B2.7.3).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.Toy

/-! ## Programs -/

/-- The allocation request of a scope. -/
def al : ReqOf TI .plain := pr .alloc

/-- A scope binding `x` to its unit, which traps if the allocation fails. -/
def sc (x : Nat) (b : SProg TI) : SProg TI := .scope al x .trap b

/-- A statement issuing the plain toy request `r`, which traps if it fails. -/
def opr (r : TReq) (h : tkind r = .plain := by rfl) : SProg TI :=
  .op (fun _ => pr r h) (fun _ => 0) none .trap

/-! ## Reading a reached configuration -/

/-- The context `c` is in front of a request that is rejected or not enabled. -/
def blockedHead (cfg : SConfig TI) (c : Nat) : Bool :=
  match cfg.thr c with
  | some th =>
    match th.head tops with
    | .req r _ =>
      match tres r cfg.st with
      | .reject => true
      | .notEnabled => true
      | _ => false
    | _ => false
  | none => false

/-- The context `c` is in front of a request with a successful step. -/
def enabledHead (cfg : SConfig TI) (c : Nat) : Bool :=
  match cfg.thr c with
  | some th =>
    match th.head tops with
    | .req r _ =>
      match tres r cfg.st with
      | .ok _ => true
      | _ => false
    | _ => false
  | none => false

/-- The context `c` has finished. -/
def finishedHead (cfg : SConfig TI) (c : Nat) : Bool :=
  match cfg.thr c with
  | some th =>
    match th.head tops with
    | .finished => true
    | _ => false
  | none => false

/-- The context `c` has trapped. -/
def trappedAt (cfg : SConfig TI) (c : Nat) : Bool :=
  match cfg.thr c with
  | some th => th.trapped
  | none => false

theorem blockedHead_stuck {cfg : SConfig TI} {c : Nat} (h : blockedHead cfg c = true)
    {l : StepLabel TI} {cfg' : SConfig TI} (hl : l.ctx = c) : ¬ SStep tops cfg l cfg' := by
  unfold blockedHead at h
  cases hth : cfg.thr c with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    dsimp only at h
    cases hh : th.head tops with
    | req r hd =>
      rw [hh] at h
      refine blocked_no_step hth hh (fun _ => ?_) hl
      cases hr : tres r cfg.st with
      | reject => exact .inl ⟨hr, trivial⟩
      | notEnabled => exact .inr ⟨hr, trivial⟩
      | ok _ => simp only [hr] at h; cases h
      | fail => simp only [hr] at h; cases h
    | ctl => rw [hh] at h; cases h
    | finished => rw [hh] at h; cases h
    | trapped => rw [hh] at h; cases h
    | unresolved => rw [hh] at h; cases h

theorem trappedAt_some {cfg : SConfig TI} {c : Nat} (h : trappedAt cfg c = true) :
    cfg.SomeTrapped := by
  unfold trappedAt at h
  cases hth : cfg.thr c with
  | none => rw [hth] at h; cases h
  | some th => rw [hth] at h; exact ⟨c, th, hth, h⟩

/-- A configuration where a context has trapped has no run but the empty one (B2.4.1). -/
theorem srun_trapped {S : ScopeOps TI} {cfg cfg' : SConfig TI}
    {tr : List (StepLabel TI × SConfig TI)} (ht : cfg.SomeTrapped) (hr : SRun S cfg tr cfg') :
    tr = [] := by
  cases hr with
  | nil => rfl
  | cons hs _ => exact absurd hs (trap_global ht)

/-! ## A waiting action and its enabled twin (B2.7.2) -/

/-- A scope whose action issues a request that is never enabled. -/
def pBlocked : SProg TI := sc 1 (.defer .always (opr (.blocked 5)))

/-- Its twin, whose action is enabled. -/
def pEnabled : SProg TI := sc 1 (.defer .always (opr (.act 5)))

/-- **A waiting action** (B2.7.2): the closing of the unit stops at its action, never enabled: the
context has no step, neither the end of the closing nor the terminal request of the unit. -/
theorem witness_blocked_action :
    ∃ tr cfg', SRun tops (cfg1 ts0 pBlocked) tr cfg' ∧ cfg'.st.log = [.alloc 0] ∧
      ∀ l cfg'', l.ctx = 0 → ¬ SStep tops cfg' l cfg'' := by
  have h : (srunC (cfg1 ts0 pBlocked) (solo 0 4)).map (fun x => (x.2.st.log, blockedHead x.2 0))
      = some ([.alloc 0], true) := by decide +kernel
  match hr : srunC (cfg1 ts0 pBlocked) (solo 0 4), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg', srunC_sound hr, h.1, fun _ _ hl => blockedHead_stuck h.2 hl⟩

/-- **Its enabled twin** (B2.7.2): the action runs, the unit is freed, the context finishes. -/
theorem witness_enabled_twin :
    ∃ tr cfg', SRun tops (cfg1 ts0 pEnabled) tr cfg' ∧
      cfg'.st.log = [.alloc 0, .act 5, .free 0] ∧ finishedHead cfg' 0 = true := by
  have h : (srunC (cfg1 ts0 pEnabled) (solo 0 10)).map (fun x => (x.2.st.log, finishedHead x.2 0))
      = some ([.alloc 0, .act 5, .free 0], true) := by decide +kernel
  match hr : srunC (cfg1 ts0 pEnabled) (solo 0 10), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩

/-! ## A trapping action (B2.4.1, B2.7.2) -/

/-- A scope with two actions; the last registered, run first, fails and traps. -/
def pTrap : SProg TI :=
  sc 1 (.seq (.defer .always (opr (.act 7))) (.defer .always (opr (.failing 6))))

/-- **A trapping action** (B2.4.1, B2.7.2): the first action run traps; the other action never
starts and the terminal request of the unit is never emitted: the configuration has no run but
the empty one. -/
theorem witness_trapping_action :
    ∃ tr cfg', SRun tops (cfg1 ts0 pTrap) tr cfg' ∧ cfg'.st.log = [.alloc 0] ∧
      cfg'.SomeTrapped ∧ ∀ tr' cfg'', SRun tops cfg' tr' cfg'' → tr' = [] := by
  have h : (srunC (cfg1 ts0 pTrap) (solo 0 8)).map (fun x => (x.2.st.log, trappedAt x.2 0))
      = some ([.alloc 0], true) := by decide +kernel
  match hr : srunC (cfg1 ts0 pTrap) (solo 0 8), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    have ht := trappedAt_some h.2
    exact ⟨tr, cfg', srunC_sound hr, h.1, ht, fun _ _ hr' => srun_trapped ht hr'⟩

/-- Two contexts: the first runs `p`, the second issues the enabled request `act 9`. -/
def cfg2 (p : SProg TI) : SConfig TI := ⟨ts0, [(0, SThread.start p), (1, SThread.start (opr (.act 9)))]⟩

/-- The twin of `pTrap` without trap. -/
def pNoTrap : SProg TI :=
  sc 1 (.seq (.defer .always (opr (.act 7))) (.defer .always (opr (.act 6))))

/-- **The trap is global** (B2.4.1): the first context traps during a deferred action; the second
is in front of an enabled request and makes no more steps: the configuration has no run but the
empty one. -/
theorem witness_trap_two_contexts :
    ∃ tr cfg', SRun tops (cfg2 pTrap) tr cfg' ∧ cfg'.st.log = [.alloc 0] ∧
      trappedAt cfg' 0 = true ∧ enabledHead cfg' 1 = true ∧
      ∀ tr' cfg'', SRun tops cfg' tr' cfg'' → tr' = [] := by
  have h : (srunC (cfg2 pTrap) (solo 0 8)).map
      (fun x => (x.2.st.log, trappedAt x.2 0, enabledHead x.2 1))
      = some ([.alloc 0], true, true) := by decide +kernel
  match hr : srunC (cfg2 pTrap) (solo 0 8), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    have ht := trappedAt_some h.2.1
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2.1, h.2.2, fun _ _ hr' => srun_trapped ht hr'⟩

/-- **Its twin without trap**: both actions run, the unit is freed, and the second context
advances. -/
theorem witness_no_trap_two_contexts :
    ∃ tr cfg', SRun tops (cfg2 pNoTrap) tr cfg' ∧
      cfg'.st.log = [.alloc 0, .act 6, .act 7, .free 0, .act 9] ∧
      finishedHead cfg' 0 = true ∧ finishedHead cfg' 1 = true := by
  have h : (srunC (cfg2 pNoTrap) (solo 0 17 ++ solo 1 3)).map
      (fun x => (x.2.st.log, finishedHead x.2 0, finishedHead x.2 1))
      = some ([.alloc 0, .act 6, .act 7, .free 0, .act 9], true, true) := by decide +kernel
  match hr : srunC (cfg2 pNoTrap) (solo 0 17 ++ solo 1 3), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2.1, h.2.2⟩

/-! ## The exit path (B2.6.1, B2.8.1) -/

/-- Three units `U1`, `U2`, `U3` left by a transfer out of the block `0`; `U1` has an action that
creates and frees a unit `V`. -/
def pExit : SProg TI :=
  .block 0 (sc 1 (.seq (.defer .always (sc 9 .skip)) (sc 2 (sc 3 (.xfer (.named 0) .normal)))))

/-- The exit items of a control state in front of a transfer to `t`, as unit roots. -/
def exitUnits (cfg : SConfig TI) (c : Nat) (t : Target) : Option (List Nat) :=
  (cfg.thr c).map fun th => unitsOf (exitItems t th.kont)

/-- The context `c` is in front of a transfer to `t` of class `cls`. -/
def xferAt (cfg : SConfig TI) (c : Nat) (t : Target) (cls : ExitClass) : Bool :=
  match cfg.thr c with
  | some th =>
    match th.focus with
    | .xfer t' cls' => decide (t' = t) && decide (cls' = cls)
    | _ => false
  | none => false

theorem xferAt_focus {cfg : SConfig TI} {c : Nat} {t : Target} {cls : ExitClass} {th : SThread TI}
    (hth : cfg.thr c = some th) (h : xferAt cfg c t cls = true) : th.focus = .xfer t cls := by
  unfold xferAt at h
  rw [hth] at h
  dsimp only at h
  revert h
  cases th.focus with
  | xfer t' cls' =>
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, h.2]
  | run _ => intro h; cases h
  | ret => intro h; cases h

/-- The forms of well-formedness at the start of a well-formed program. -/
theorem cfg1_forms (st : TS) {p : SProg TI} (hp : p.wf [] = true) : (cfg1 st p).AllForms WfP := by
  intro c th h
  simp only [cfg1, SConfig.thr, sget] at h
  by_cases hc : 0 = c
  · simp only [hc, ↓reduceIte, Option.some.injEq] at h
    subst h; exact forms_start hp
  · simp only [hc, ↓reduceIte] at h; cases h

/-- **The exit path** (B2.6.1, B2.8.1), the mandatory witness. The run reaches the transfer out of
the block `0` with the premises of `exit_path`: the forms of well-formedness, distinct identities,
and the exit units `U3`, `U2`, `U1` (roots 2, 1, 0). The whole run frees `U3`, `U2`, then `V`
(root 3), created by the action of `U1`, then `U1`: the frees are `U3`, `U2`, `V`, `U1`. -/
theorem witness_exit_path :
    (∃ tr cfg' th, SRun tops (cfg1 ts0 pExit) tr cfg' ∧ cfg'.thr 0 = some th ∧
      th.focus = .xfer (.named 0) .normal ∧ Forms WfP th ∧ IdsOk th ∧
      unitsOf (exitItems (.named 0) th.kont) = [2, 1, 0]) ∧
    ∃ tr cfg', SRun tops (cfg1 ts0 pExit) tr cfg' ∧ finishedHead cfg' 0 = true ∧
      cfg'.st.log = [.alloc 0, .alloc 1, .alloc 2, .free 2, .free 1, .alloc 3, .free 3, .free 0] := by
  refine ⟨?_, ?_⟩
  · have h : (srunC (cfg1 ts0 pExit) (solo 0 8)).map
        (fun x => (xferAt x.2 0 (.named 0) .normal, exitUnits x.2 0 (.named 0)))
        = some (true, some [2, 1, 0]) := by decide +kernel
    match hr : srunC (cfg1 ts0 pExit) (solo 0 8), h with
    | some (tr, cfg'), h =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have hrun := srunC_sound hr
      cases hth : cfg'.thr 0 with
      | none => simp only [exitUnits, hth, Option.map_none] at h; cases h.2
      | some th =>
        have hfo := xferAt_focus hth h.1
        simp only [exitUnits, hth, Option.map_some, Option.some.injEq] at h
        have hF : Forms WfP th :=
          allForms_run wfP_pred hrun (cfg1_forms ts0 (by decide +kernel)) 0 th hth
        have hI : IdsOk th := by
          obtain ⟨trc, th', hth', hrc, -⟩ := srun_thr (c := 0) hrun (th := SThread.start pExit) rfl
          rw [hth] at hth'; cases hth'
          exact (idsOk_trun hrc (idsOk_start _)).1
        exact ⟨tr, cfg', th, hrun, hth, hfo, hF, hI, h.2⟩
  · have h : (srunC (cfg1 ts0 pExit) (solo 0 25)).map (fun x => (finishedHead x.2 0, x.2.st.log))
        = some (true, [.alloc 0, .alloc 1, .alloc 2, .free 2, .free 1, .alloc 3, .free 3, .free 0]) := by
      decide +kernel
    match hr : srunC (cfg1 ts0 pExit) (solo 0 25), h with
    | some (tr, cfg'), h =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩

/-! ## Registration (B2.5.1, B2.7.1 to B2.7.3) -/

/-- A registration site skipped by a transfer out of the block `0`. -/
def pSkip : SProg TI :=
  .block 0 (.seq (.defer .always (opr (.act 1)))
    (.seq (.xfer (.named 0) .normal) (.defer .always (opr (.act 2)))))

/-- **A skipped site** (B2.7.1): the site after the transfer is not reached; its action is neither
registered nor run, the other one runs. -/
theorem witness_skipped_site :
    ∃ tr cfg', SRun tops (cfg1 ts0 pSkip) tr cfg' ∧ finishedHead cfg' 0 = true ∧
      cfg'.st.log = [.act 1] := by
  have h : (srunC (cfg1 ts0 pSkip) (solo 0 15)).map (fun x => (finishedHead x.2 0, x.2.st.log))
      = some (true, [.act 1]) := by decide +kernel
  match hr : srunC (cfg1 ts0 pSkip) (solo 0 15), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩

/-- Three actions of mixed filters, `defer 1`, `errdefer 2`, `defer 3`, in a unit left by a
transfer of class `cls`. -/
def pMixed (cls : ExitClass) : SProg TI :=
  .block 0 (sc 1 (.seq (.seq (.defer .always (opr (.act 1)))
    (.seq (.defer .onError (opr (.act 2))) (.defer .always (opr (.act 3)))))
    (.xfer (.named 0) cls)))

/-- **Mixed filters** (B2.7.2): on a normal exit, the actions `3` then `1` run, in reverse
registration order, and the error action is skipped; on an error exit, `3`, `2`, `1` run; then
the unit is freed. -/
theorem witness_mixed_filters :
    (∃ tr cfg', SRun tops (cfg1 ts0 (pMixed .normal)) tr cfg' ∧ finishedHead cfg' 0 = true ∧
      cfg'.st.log = [.alloc 0, .act 3, .act 1, .free 0]) ∧
    ∃ tr cfg', SRun tops (cfg1 ts0 (pMixed .error)) tr cfg' ∧ finishedHead cfg' 0 = true ∧
      cfg'.st.log = [.alloc 0, .act 3, .act 2, .act 1, .free 0] := by
  refine ⟨?_, ?_⟩
  · have h : (srunC (cfg1 ts0 (pMixed .normal)) (solo 0 26)).map
        (fun x => (finishedHead x.2 0, x.2.st.log))
        = some (true, [.alloc 0, .act 3, .act 1, .free 0]) := by decide +kernel
    match hr : srunC (cfg1 ts0 (pMixed .normal)) (solo 0 26), h with
    | some (tr, cfg'), h =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩
  · have h : (srunC (cfg1 ts0 (pMixed .error)) (solo 0 30)).map
        (fun x => (finishedHead x.2 0, x.2.st.log))
        = some (true, [.alloc 0, .act 3, .act 2, .act 1, .free 0]) := by decide +kernel
    match hr : srunC (cfg1 ts0 (pMixed .error)) (solo 0 30), h with
    | some (tr, cfg'), h =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩

/-- A loop whose iterations register the action `n`, and go on while the root of the unit they
create is below `m`. -/
def lp (n m x : Nat) (body : SProg TI) : SProg TI :=
  .loop (.seq (.defer .always (opr (.act n)))
    (.seq body (sc x (.ite (fun e => decide (e x < m)) (.xfer .next .normal) (.xfer .brk .normal)))))

/-- Two nested loops: the inner one registers `200` at each iteration, the outer one `100`. -/
def pNested : SProg TI := lp 100 5 1 (lp 200 3 2 .skip)

/-- **Two nested loops** (B2.5.1, B2.7.1): each iteration starts from an empty list of actions and
runs its own action once, at its closing: four inner iterations (roots 0 to 3), the first outer
iteration closes; one inner iteration (root 5), the second outer iteration closes. -/
theorem witness_nested_loops :
    ∃ tr cfg', SRun tops (cfg1 ts0 pNested) tr cfg' ∧ finishedHead cfg' 0 = true ∧
      cfg'.st.log = [.alloc 0, .free 0, .act 200, .alloc 1, .free 1, .act 200, .alloc 2, .free 2,
        .act 200, .alloc 3, .free 3, .act 200, .alloc 4, .free 4, .act 100, .alloc 5, .free 5,
        .act 200, .alloc 6, .free 6, .act 100] := by
  have h : (srunC (cfg1 ts0 pNested) (solo 0 122)).map (fun x => (finishedHead x.2 0, x.2.st.log))
      = some (true, [.alloc 0, .free 0, .act 200, .alloc 1, .free 1, .act 200, .alloc 2, .free 2,
        .act 200, .alloc 3, .free 3, .act 200, .alloc 4, .free 4, .act 100, .alloc 5, .free 5,
        .act 200, .alloc 6, .free 6, .act 100]) := by decide +kernel
  match hr : srunC (cfg1 ts0 pNested) (solo 0 122), h with
  | some (tr, cfg'), h =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨tr, cfg', srunC_sound hr, h.1, h.2⟩

/-- The programs of the witnesses are well-formed and their deferred actions are at the level of
the statements of an activation (B2.6.1, B2.7.3). -/
theorem witness_programs_wf :
    pBlocked.wf [] = true ∧ pEnabled.wf [] = true ∧ pTrap.wf [] = true ∧ pNoTrap.wf [] = true ∧
    pExit.wf [] = true ∧ pSkip.wf [] = true ∧ (pMixed .normal).wf [] = true ∧
    (pMixed .error).wf [] = true ∧ pNested.wf [] = true ∧
    pBlocked.deferTop = true ∧ pEnabled.deferTop = true ∧ pTrap.deferTop = true ∧
    pNoTrap.deferTop = true ∧ pExit.deferTop = true ∧ pSkip.deferTop = true ∧
    (pMixed .normal).deferTop = true ∧ (pMixed .error).deferTop = true ∧
    pNested.deferTop = true := by
  decide +kernel

end Ern.ControlFlow.Toy
```


### `formal/Ern/ControlFlow/UnitCapacityWitnesses.lean` (244 lignes)

```lean
import Ern.ControlFlow.UnitHygiene
import Ern.ControlFlow.UnitCloseWitnesses

/-!
# Scopes with automatic storage: witnesses of provider and capacity

Concrete executions of the frozen kernel of `specs/ERN_Memory_Model_Specification_v0.1.md`
(§69–§71) for the capacity of the units of block B2 of the control flow design text (B2.1.4,
B2.1.5, "Reference capacity contract"). Runs start from `S3.init []` (§47) and are executed by the
corpus executor, under the test contract `kB` or under the capacity contract `capK kB [1] cap`
(B2.1.4), whose other predicates are those of `kB`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2.Lot16

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2
  Ern.ControlFlow.B2.Lot14

/-! ## The capacity contract on the test contract (B2.1.4) -/

/-- The capacity contract of the witnesses (B2.1.4): `kB` with the capacity `c` for the slot 1. -/
abbrev kc (c : Nat) : K := capK kB [1] c

/-- Decidability of `DeclaredDisjoint` under `kc` (§48). -/
instance (c : Nat) : ∀ r r', Decidable ((kc c).DeclaredDisjoint r r') :=
  fun r r' => inferInstanceAs (Decidable (kB.DeclaredDisjoint r r'))
/-- Decidability of `SharedMutable` under `kc` (§48). -/
instance (c : Nat) : DecidablePred (kc c).SharedMutable :=
  fun l => inferInstanceAs (Decidable (kB.SharedMutable l))
/-- Decidability of `Pinned` under `kc` (§48). -/
instance (c : Nat) : DecidablePred (kc c).Pinned :=
  fun l => inferInstanceAs (Decidable (kB.Pinned l))
/-- Decidability of `ExternalDone` under `kc` (§48). -/
instance (c : Nat) : DecidablePred (kc c).ExternalDone :=
  fun l => inferInstanceAs (Decidable (kB.ExternalDone l))
/-- Decidability of `Deallocable` under `kc` (§48). -/
instance (c : Nat) : DecidablePred (kc c).Deallocable :=
  fun l => inferInstanceAs (Decidable (kB.Deallocable l))
/-- Decidability of `FreeCompat` under `kc` (§48). -/
instance (c : Nat) : ∀ p a, Decidable ((kc c).FreeCompat p a) :=
  fun p a => inferInstanceAs (Decidable (kB.FreeCompat p a))

/-- A step of the executor that fails, from the state after `os` (§58). -/
theorem fails {k : K} [∀ r r', Decidable (k.DeclaredDisjoint r r')]
    [DecidablePred k.SharedMutable] [DecidablePred k.Pinned] [DecidablePred k.ExternalDone]
    [DecidablePred k.Deallocable] [∀ p a, Decidable (k.FreeCompat p a)]
    [∀ p ls s, Decidable (k.Satisfiable p ls s)] {L : LState} {o : Op}
    (h : verdictOf (lstep k L o) = .fail) : OpRel k L o .fail := by
  have hs := lstep_sound (k := k) L o
  revert hs h
  cases lstep k L o with
  | ok => intro h; cases h
  | reject => intro h; cases h
  | fail => intro _ hs; exact hs

/-- A step of the executor that fails leaves the state unchanged (§58). -/
theorem next_fail {k : K} [∀ r r', Decidable (k.DeclaredDisjoint r r')]
    [DecidablePred k.SharedMutable] [DecidablePred k.Pinned] [DecidablePred k.ExternalDone]
    [DecidablePred k.Deallocable] [∀ p a, Decidable (k.FreeCompat p a)]
    [∀ p ls s, Decidable (k.Satisfiable p ls s)] {L : LState} {o : Op}
    (h : verdictOf (lstep k L o) = .fail) : next k L o = L := by
  unfold next
  split
  · rename_i heq; rw [heq] at h; cases h
  · rfl

/-! ## Outcomes under the capacity contract (§71; B2.1.4) -/

/-- Provider 0, slot 1 and a unit of one place (§71). -/
def w164 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf]]

/-- **Witness: `fail` then `ok`** (§71 outcomes; B2.1.4, B2-T27). Under the capacity 1, after
`w164` the load is 1: a second allocation of one place fails, by `capK_fail_iff`, and the
executor's state stays the same; after `free 2 7`, the same allocation is `ok`. -/
theorem witness_capacity_fail_ok :
    Runs (kc 1) [] w164 ∧ load (final (kc 1) [] w164).kern [1] = 1 ∧
      AllocStep (kc 1) 0 1 [lf] (final (kc 1) [] w164).kern .fail ∧
      (AllocStatic kB (final (kc 1) [] w164).kern 0 1 [lf] ∧
        1 < load (final (kc 1) [] w164).kern [1] + [lf].length) ∧
      next (kc 1) (final (kc 1) [] w164) (.alloc 0 1 [lf]) = final (kc 1) [] w164 ∧
      Runs (kc 1) [] (w164 ++ [.free 2 7, .alloc 0 1 [lf]]) := by
  have hf : AllocStep (kc 1) 0 1 [lf] (final (kc 1) [] w164).kern .fail :=
    fails (k := kc 1) (o := .alloc 0 1 [lf]) (by decide)
  exact ⟨runsTo (by decide), by decide, hf, capK_fail_iff.1 hf,
    next_fail (k := kc 1) (o := .alloc 0 1 [lf]) (by decide), runsTo (by decide)⟩

/-! ## Accounting of the load (§70, §71; B2.1.4) -/

/-- **Witness: accounting of an allocation** (§71; B2.1.4). In `u1`, the allocation of the slot 1
creates the unit 2 and raises the load from 0 to 1 (`alloc_load`). -/
theorem witness_alloc_load :
    IsUnit (st u1) [1] 2 ∧ load (st u1) [1] = load (st pre1) [1] + 1 ∧
      load (st pre1) [1] = 0 := by
  have hr : Runs kB [] pre1 := runsTo (by decide)
  have h := alloc_load (kinv hr).1 (by decide : 1 ∈ [1])
    (oks (k := kB) (L := final kB [] pre1) (o := .alloc 0 1 [lf]) (by decide)).1
  exact ⟨h.1, h.2, by decide⟩

/-- **Witness: accounting of a `free`** (§70; B2.1.4). In `u1`, `free 2 7` removes the unit 2 and
lowers the load from 1 to 0 (`free_load`, the slot 1 being a frame leaf with no parent). -/
theorem witness_free_load :
    ¬ IsUnit (nx u1 (.free 2 7)) [1] 2 ∧
      load (nx u1 (.free 2 7)) [1] = load (st u1) [1] - size (st u1) 2 ∧
      load (st u1) [1] = 1 ∧ size (st u1) 2 = 1 :=
  have h := free_load (k := kB) (by decide) (by decide)
    (oks (k := kB) (L := final kB [] u1) (o := .free 2 7) (by decide)).1
  ⟨h.1, h.2, by decide, by decide⟩

/-- A unit with the root 2 and the leaf 3, then a unit 4 whose slot is the leaf 3 (§71). -/
def cb : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 2], .alloc 0 3 [lf]]

/-- **Counterexample: a slot within a unit** (§70 effect; B2.1.4). With the slots `[1, 3]`, the
slot 3 is a part of the unit 2. `free 2 7` is `ok` and also ends the unit 4 owned by the slot 3
(§70: storage owned by a released place): the load falls from 3 to 0, not to `3 - size 2 = 1`.
The accounting of `free` holds only when the slots are no parts of a unit, which `free_load`
requires and `ProviderOK` gives. -/
theorem counterexample_free_load_slot_in_unit :
    Runs kB [] cb ∧ IsUnit (st cb) [1, 3] 2 ∧ IsUnit (st cb) [1, 3] 4 ∧
      FreeStep kB 2 7 (st cb) (.ok (nx cb (.free 2 7))) ∧
      load (st cb) [1, 3] = 3 ∧ size (st cb) 2 = 2 ∧ load (nx cb (.free 2 7)) [1, 3] = 0 ∧
      load (nx cb (.free 2 7)) [1, 3] ≠ load (st cb) [1, 3] - size (st cb) 2 ∧
      parentOf (st cb).P 3 = some 2 :=
  ⟨runsTo (by decide), by decide, by decide,
    (oks (k := kB) (L := final kB [] cb) (o := .free 2 7) (by decide)).1,
    by decide, by decide, by decide, by decide, by decide⟩

/-- A unit 2 of the slot 1, then a unit 3 whose slot is the root 2 (§71). -/
def cp : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf], .alloc 0 2 [lf]]

/-- **Counterexample: a slot owned by a place** (§70 effect; B2.1.4). With the slots `[1, 2]`,
the slot 2 has no structural parent but is the unit of the slot 1. `free 2 7` is `ok` and also
ends the unit 3 owned by 2 (§70: storage owned by the released place): the load falls from 2 to 0,
not to `2 - size 2 = 1`. `free_load` requires the slots not to be owned by a place. -/
theorem counterexample_free_load_slot_owned :
    Runs kB [] cp ∧ IsUnit (st cp) [1, 2] 2 ∧ IsUnit (st cp) [1, 2] 3 ∧
      FreeStep kB 2 7 (st cp) (.ok (nx cp (.free 2 7))) ∧
      load (st cp) [1, 2] = 2 ∧ size (st cp) 2 = 1 ∧ load (nx cp (.free 2 7)) [1, 2] = 0 ∧
      parentOf (st cp).P 2 = none :=
  ⟨runsTo (by decide), by decide, by decide,
    (oks (k := kB) (L := final kB [] cp) (o := .free 2 7) (by decide)).1,
    by decide, by decide, by decide, by decide⟩

/-- **Witness: a hygienic request keeps units and load** (B2.1.4). In `c0`, `derive 2 [4]
.observe` names neither the provider 0 nor the slot 1: by `hygOp_keeps` the unit 2, its size,
the load and `ProviderOK` are kept. -/
theorem witness_hygOp_keeps :
    ProviderOK (st c0) 0 [1] ∧ HygOp [1] 0 (.derive 2 [4] .observe) ∧
      IsUnit (nx c0 (.derive 2 [4] .observe)) [1] 2 ∧
      load (nx c0 (.derive 2 [4] .observe)) [1] = 4 ∧
      ProviderOK (nx c0 (.derive 2 [4] .observe)) 0 [1] := by
  have hr : Runs kB [] c0 := runsTo (by decide)
  have hpo : ProviderOK (st c0) 0 [1] := by decide
  have h := hygOp_keeps (k := kB) (op := .derive 2 [4] .observe) (kinv hr).1 hpo (by decide)
    (oks (k := kB) (L := final kB [] c0) (o := .derive 2 [4] .observe) (by decide)).1
  exact ⟨hpo, by decide, (h.1 2).2 (by decide), by rw [h.2.2.1]; decide, h.2.2.2⟩

/-- The provider 1 and the slot 2 are parts of the frame aggregate 0; the unit 3 (§71). -/
def nc : List Op := [.enter [] [lf, pt 0, pt 0], .write 0 [1], .alloc 1 2 [lf]]

/-- **Necessity witness: provider and slot parts of a frame aggregate** (B2.1.4, B2-T30). Before
the allocation, `ProviderOK` fails only by the structural parent of the provider 1 and the slot 2.
`endUse 0`, which names neither, is hygienic and `ok`; it ends the unit 3 owned by the slot 2
(§69: storage owned by a part of the place) and leaves the provider not `Init`. -/
theorem necessity_provider_aggregate :
    Runs kB [] nc ∧ ¬ ProviderOK (st (nc.take 2)) 1 [2] ∧
      parentOf (st (nc.take 2)).P 1 = some 0 ∧ parentOf (st (nc.take 2)).P 2 = some 0 ∧
      HygOp [2] 1 (.endUse 0) ∧ EndUseStep kB 0 (st nc) (.ok (nx nc (.endUse 0))) ∧
      IsUnit (st nc) [2] 3 ∧ ¬ IsUnit (nx nc (.endUse 0)) [2] 3 ∧
      load (st nc) [2] = 1 ∧ load (nx nc (.endUse 0)) [2] = 0 ∧
      (st nc).I 1 = .init ∧ (nx nc (.endUse 0)).I 1 ≠ .init :=
  ⟨runsTo (by decide), by decide, by decide, by decide, by decide,
    (oks (k := kB) (L := final kB [] nc) (o := .endUse 0) (by decide)).1,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Death of a unit without `free` (§69; B2.1.5) -/

/-- **Witness: death without O13** (§69 effect; B2.1.4, B2.1.5, B2-T14). In `u1`, `endUse 1` of
the slot ends the unit 2 without any `free`: `IsUnit` becomes false and the load falls from 1 to 0.
The state after `endUse 1` and the state after `free 2 7` have the same live units and the same
load: the capacity relation of `capK`, which reads only the state, does not tell them apart. -/
theorem witness_death_without_free :
    EndUseStep kB 1 (st u1) (.ok (nx u1 (.endUse 1))) ∧
      FreeStep kB 2 7 (st u1) (.ok (nx u1 (.free 2 7))) ∧
      IsUnit (st u1) [1] 2 ∧ ¬ IsUnit (nx u1 (.endUse 1)) [1] 2 ∧
      load (st u1) [1] = 1 ∧ load (nx u1 (.endUse 1)) [1] = 0 ∧
      liveUnits (nx u1 (.endUse 1)) [1] = liveUnits (nx u1 (.free 2 7)) [1] ∧
      load (nx u1 (.endUse 1)) [1] = load (nx u1 (.free 2 7)) [1] :=
  ⟨(oks (k := kB) (L := final kB [] u1) (o := .endUse 1) (by decide)).1,
    (oks (k := kB) (L := final kB [] u1) (o := .free 2 7) (by decide)).1,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Deallocation contracts (§70.2) -/

/-- **Witness: `free` under a contract where the root is not deallocable** (§70.2). Under `kD`,
the place 2 is not `K.Deallocable`: `free 2 7` is `reject`, and `free` has no `fail` outcome
(`free_never_fails`); under `kB`, the same request is `ok`. -/
theorem witness_free_reject_not_fail :
    Runs Lot15.kD [] u1 ∧ FreeStep Lot15.kD 2 7 (final Lot15.kD [] u1).kern .reject ∧
      ¬ FreeStep Lot15.kD 2 7 (final Lot15.kD [] u1).kern .fail ∧
      ¬ Lot15.kD.Deallocable 2 ∧ FreeStep kB 2 7 (st u1) (.ok (nx u1 (.free 2 7))) :=
  ⟨runsTo (by decide), rejects (k := Lot15.kD) (o := .free 2 7) (by decide), free_never_fails,
    by decide, (oks (k := kB) (L := final kB [] u1) (o := .free 2 7) (by decide)).1⟩

/-- A contract whose deallocation predicates hold for every identity from 2 on, through the
deallocator 7 (§48, §70.2). -/
abbrev kHb : K := { kB with Deallocable := fun r => 2 ≤ r, FreeCompat := fun _ a => a = 7 }

/-- The contract of the habitation (B2.1.4): `kHb` with the capacity 1 for the slot 1. -/
abbrev kH : K := capK kHb [1] 1

/-- Decidability of `DeclaredDisjoint` under `kH` (§48). -/
instance : ∀ r r', Decidable (kH.DeclaredDisjoint r r') :=
  fun r r' => inferInstanceAs (Decidable (kB.DeclaredDisjoint r r'))
/-- Decidability of `SharedMutable` under `kH` (§48). -/
instance : DecidablePred kH.SharedMutable := fun l => inferInstanceAs (Decidable (kB.SharedMutable l))
/-- Decidability of `Pinned` under `kH` (§48). -/
instance : DecidablePred kH.Pinned := fun l => inferInstanceAs (Decidable (kB.Pinned l))
/-- Decidability of `ExternalDone` under `kH` (§48). -/
instance : DecidablePred kH.ExternalDone := fun l => inferInstanceAs (Decidable (kB.ExternalDone l))
/-- Decidability of `Deallocable` under `kH` (§48). -/
instance : DecidablePred kH.Deallocable := fun l => inferInstanceAs (Decidable (2 ≤ l))
/-- Decidability of `FreeCompat` under `kH` (§48). -/
instance : ∀ p a, Decidable (kH.FreeCompat p a) := fun _ a => inferInstanceAs (Decidable (a = 7))

/-- Two units of one place created and freed in turn under the capacity 1 (§70, §71). -/
def hab : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf], .free 2 7, .alloc 0 1 [lf],
  .free 3 7]

/-- **Habitation: the deallocation hypothesis and the capacity relation together** (§70.2;
B2.1.4). `kH` satisfies `HDealloc` for the deallocator 7 and every identity from 2 on, the
identities the units of the slot 1 receive after the provider and the slot; its `Satisfiable` is
the relation of `capK`. Under `kH`, two units are created and terminated in turn; a third allocation without a
`free` fails. -/
theorem habitation_hdealloc_capacity :
    HDealloc kH 7 (fun r => 2 ≤ r) ∧ (∀ p ls s, kH.Satisfiable p ls s ↔ load s [1] + ls.length ≤ 1) ∧
      Runs kH [] hab ∧ IsUnit (final kH [] (hab.take 3)).kern [1] 2 ∧
      IsUnit (final kH [] (hab.take 5)).kern [1] 3 ∧ load (final kH [] hab).kern [1] = 0 ∧
      AllocStep kH 0 1 [lf] (final kH [] (hab.take 5)).kern .fail :=
  ⟨fun _ h => ⟨h, rfl⟩, fun _ _ _ => Iff.rfl, runsTo (by decide), by decide, by decide, by decide,
    fails (k := kH) (o := .alloc 0 1 [lf]) (by decide)⟩

end Ern.ControlFlow.B2.Lot16
```


### `formal/Ern/ControlFlow/UnitCloseWitnesses.lean` (223 lignes)

```lean
import Ern.ControlFlow.UnitClose
import Ern.ControlFlow.UnitKernelWitnesses

/-!
# Scopes with automatic storage: witnesses on closing a unit

Concrete executions of the frozen kernel of `specs/ERN_Memory_Model_Specification_v0.1.md`
(§62, §65, §69, §70) for the closing of a unit in block B2 of the control flow design text
(B2.8.1, steps 3 to 5), on the test contract `kB` and the runs of `Ern.ControlFlow.B2.Lot14`.

* The obstacles to `free` (§70.1–§70.4): for each, a rejected `free`, the conjuncts of `FreePre`
  that fail (`freeFailing`), and an `ok` twin.
* The direction of holding (§65.5), and a counterexample to `NoHoldingCycle`.
* A closing order (B2.8.1): a unit that is `Closable` through a `release`, and two counterexamples
  to `ClosureOrderExists`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2.Lot15

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2
  Ern.ControlFlow.B2.Lot14

/-! ## Obstacles to `free` (§70) -/

/-- **Obstacle: an active derived authority held by the frame** (§70.3). In `fr`, the authority 3
over the part 4 is held by the frame: `free 2 7` is rejected, `right` fails and, with no authority
grounding the right, `access`; after `release 3`, `free 2 7` is `ok`. -/
theorem obstacle_frame :
    FreeStep kB 2 7 (st fr) .reject ∧ freeFailing kB (st fr) 2 7 = [.right, .access] ∧
    Runs kB [] (fr ++ [.release 3, .free 2 7]) :=
  ⟨rej (o := .free 2 7) (by decide), by decide, runsTo (by decide)⟩

/-- **Obstacle: an active derived authority held by a part of the unit** (§70.3). In `ptr`, the
authority 3 over the part 4 is held by the part 3: `free 2 7` is rejected, `right` and `access`
fail; after `endUse 3`, `free 2 7` is `ok`. -/
theorem obstacle_part :
    FreeStep kB 2 7 (st ptr) .reject ∧ freeFailing kB (st ptr) 2 7 = [.right, .access] ∧
    Runs kB [] (ptr ++ [.endUse 3, .free 2 7]) :=
  ⟨rej (o := .free 2 7) (by decide), by decide, runsTo (by decide)⟩

/-- **Obstacle: an active derived authority held by a surviving place** (§70.3). In `e0`, the
authority 4 over the unit 3 is held by the local 2: `free 3 7` is rejected, `right`, `access` and
`anchors` fail; after `endUse 2`, `free 3 7` is `ok`. -/
theorem obstacle_survivor :
    FreeStep kB 3 7 (st e0) .reject ∧ freeFailing kB (st e0) 3 7 = [.right, .access, .anchors] ∧
    Runs kB [] (e0 ++ [.endUse 2, .free 3 7]) :=
  ⟨rej (o := .free 3 7) (by decide), by decide, runsTo (by decide)⟩

/-- A unit 3 of the slot 1 and the local 2 anchored on its root authority 3 (§64, §71). -/
def a4 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf], .depend 2 3]

/-- **Obstacle: an anchor of a surviving place, set by `depend`, on the unit** (§70.3, §64). In
`a4`, `free 3 7` is rejected and `anchors` fails; after `endUse 2`, `free 3 7` is `ok`. -/
theorem obstacle_anchor :
    Runs kB [] a4 ∧ FreeStep kB 3 7 (st a4) .reject ∧ freeFailing kB (st a4) 3 7 = [.anchors] ∧
    Runs kB [] (a4 ++ [.endUse 2, .free 3 7]) :=
  ⟨runsTo (by decide), rej (o := .free 3 7) (by decide), by decide, runsTo (by decide)⟩

/-- **Obstacle: a descendant, held outside the unit, of an authority the step makes inactive**
(§70.3, last sentence). In `em`, the authority 3 with an empty footprint, derived from the root of
the unit, is held by the frame: `free 2 7` is rejected and `keptDesc` fails; after `release 3`,
`free 2 7` is `ok`. In `f156`, the authority 6 over the local 2, derived from the authority 5
held by the unit 4, is held by the local 3: `free 4 7` is rejected and `keptDesc` fails; after
`endUse 3`, `free 4 7` is `ok`. -/
theorem obstacle_descendant :
    FreeStep kB 2 7 (st em) .reject ∧ freeFailing kB (st em) 2 7 = [.keptDesc] ∧
    Runs kB [] (em ++ [.release 3, .free 2 7]) ∧
    FreeStep kB 4 7 (st f156) .reject ∧ freeFailing kB (st f156) 4 7 = [.keptDesc] ∧
    Runs kB [] (f156 ++ [.endUse 3, .free 4 7]) :=
  ⟨rej (o := .free 2 7) (by decide), by decide, runsTo (by decide),
   rej (o := .free 4 7) (by decide), by decide, runsTo (by decide)⟩

/-- **Obstacle: a pinned leaf** (§70.4, §74). In `p159`, `free 2 7` is rejected and `notPinned`
fails; after `unpin 0`, `free 2 7` is `ok`. -/
theorem obstacle_pinned :
    FreeStep kB 2 7 (st p159) .reject ∧ freeFailing kB (st p159) 2 7 = [.notPinned] ∧
    Runs kB [] (p159 ++ [.unpin 0, .free 2 7]) :=
  ⟨rej (o := .free 2 7) (by decide), by decide, runsTo (by decide)⟩

/-- A test contract where the place 2 is not deallocable (§48). -/
abbrev kD : K := KD.toK { KB with dealloc := [3, 4, 5, 6, 7] }

/-- **Obstacle: `K.FreeCompat` or `K.Deallocable` absent** (§70.2). In `u1`, `free 2 8` is rejected
and `freeCompat` fails; `free 2 7` is `ok`. Under `kD`, where the place 2 is not deallocable,
`free 2 7` is rejected and `deallocable` fails. -/
theorem obstacle_contract :
    FreeStep kB 2 8 (st u1) .reject ∧ freeFailing kB (st u1) 2 8 = [.freeCompat] ∧
    Runs kB [] (u1 ++ [.free 2 7]) ∧
    Runs kD [] u1 ∧ FreeStep kD 2 7 (final kD [] u1).kern .reject ∧
    freeFailing kD (final kD [] u1).kern 2 7 = [.deallocable] :=
  ⟨rej (o := .free 2 8) (by decide), by decide, runsTo (by decide), runsTo (by decide),
   rejects (k := kD) (o := .free 2 7) (by decide), by decide⟩

/-- Three locals and a unit 3 of the slot 1 (§71, §72). -/
def u3 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf]]

/-- **Obstacle: a place that is not an `OwnedRoot`** (§70.1). In `c0`, `free 3 7` on the part 3 is
rejected and `ownedRoot` fails; `free 2 7` is `ok`. In `u3`, `free 2 7` on the local 2 is rejected
and `ownedRoot` fails; `free 3 7` is `ok`. -/
theorem obstacle_not_root :
    FreeStep kB 3 7 (st c0) .reject ∧ freeFailing kB (st c0) 3 7 = [.ownedRoot] ∧
    Runs kB [] (c0 ++ [.free 2 7]) ∧
    FreeStep kB 2 7 (st u3) .reject ∧ freeFailing kB (st u3) 2 7 = [.ownedRoot] ∧
    Runs kB [] (u3 ++ [.free 3 7]) :=
  ⟨rej (o := .free 3 7) (by decide), by decide, runsTo (by decide),
   rej (o := .free 2 7) (by decide), by decide, runsTo (by decide)⟩

/-! ## The direction of holding (§65.5) -/

/-- `ptr`, then a derived authority 4 over the part 3 (§61). -/
def hc : List Op := ptr ++ [.derive 2 [3] .observe]

/-- **Witness: the direction of holding** (§65.5, §43). In `ptr`, the part 3 holds the authority 3
over the part 4 (`HoldsCover 3 4`); after deriving the authority 4 over the part 3, its `store` in
the part 4, which would close a cycle, is rejected: the part 4 has no exercisable `Modify` right
(§65.2), the authority 3 over it being an active descendant of its root. -/
theorem witness_holding_direction :
    HoldsCover (st ptr) 3 4 ∧ ¬ HoldsCover (st ptr) 4 3 ∧ Runs kB [] hc ∧
    StoreStep 4 4 (st hc) .reject ∧ ¬ HasRight (st hc) .modify 4 :=
  ⟨by decide, by decide, runsTo (by decide), rej (o := .store 4 4) (by decide), by decide⟩

/-- Two locals; a derived `Modify` authority 2 over the local 1 stored in the local 0; a derived
`Modify` authority 3 from it, held by the frame; a derived authority 4 over the local 0 stored in
the local 1 (§61, §65). -/
def cyc : List Op := [.enter [] [lf, lf], .derive 1 [1] .modify, .store 2 0,
  .derive 2 [1] .modify, .derive 0 [0] .observe, .store 4 1]

/-- **Counterexample: a holding cycle on a reachable state** (§65.5, §43). In `cyc`, the local 0
holds the authority 2 over the local 1, and the local 1 holds the authority 4 over the local 0.
The last `store` is `ok`: its target keeps an exercisable `Modify` right through the authority 3,
derived from the stored authority 2 and held by the frame. So `NoHoldingCycle kB []` fails. -/
theorem counterexample_holding_cycle :
    Runs kB [] cyc ∧ HoldsCover (st cyc) 0 1 ∧ HoldsCover (st cyc) 1 0 ∧
    ¬ NoHoldingCycle kB [] := by
  have hr : Runs kB [] cyc := runsTo (by decide)
  have h01 : HoldsCover (st cyc) 0 1 := by decide
  have h10 : HoldsCover (st cyc) 1 0 := by decide
  exact ⟨hr, h01, h10, fun h => h _ hr.reach 0 (.tail (.single h01) h10)⟩

/-! ## A closing order (B2.8.1) -/

/-- A release of an active derived authority touching the unit is a closing operation
(B2.8.1, step 3; §62). -/
theorem closing_release {s : S3} {u a : Nat}
    (h : OptP (s.A[a]?) (fun y => y.active = true ∧ y.origin ≠ none) False)
    (hb : ∃ b ∈ a :: s.ancs a, OptP (s.A[b]?) (TouchesUnit s u) False) :
    ClosingOp s u (.release a) := by
  cases hy : s.A[a]? with
  | none => rw [hy] at h; exact h.elim
  | some y =>
    rw [hy] at h
    exact .release hy h.1 h.2 hb

/-- A unit of one leaf and a derived authority 3 with an empty footprint, held by the frame, from
its root (§61, §71). -/
def m163 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf], .derive 2 [] .observe]

/-- **Witness: a unit closable through a `release`** (B2.8.1; §62, §70). In `m163`, the unit 2
meets `CloseHyp`; `free 2 7` is rejected; `release 3` is a closing operation, `ok`, after which
`free 2 7` is `ok`: the unit is `Closable` through this `release`. -/
theorem witness_closable :
    Runs kB [] m163 ∧ CloseHyp kB (st m163) 2 7 ∧ FreeStep kB 2 7 (st m163) .reject ∧
    Runs kB [] (m163 ++ [.release 3, .free 2 7]) ∧ Closable kB 2 7 (st m163) :=
  ⟨runsTo (by decide), by decide, rej (o := .free 2 7) (by decide), runsTo (by decide),
   .step (closing_release (by decide) ⟨2, by decide, by decide⟩)
     (oks (k := kB) (o := .release 3) (by decide)).1 (.free (by decide))⟩

/-- No closing operation succeeds on a state where every `release` is rejected and the unit has
no place but its root (B2.8.1, step 3), and `free` is rejected: the unit is not `Closable`. -/
theorem not_closable {k : K} {s : S3} {u auth : Nat} (hf : ¬ FreePre k s u auth)
    (hr : ∀ a ∈ List.range s.A.length, ¬ ReleasePre s a) (hu : unitPlaces s u = [u]) :
    ¬ Closable k u auth s := by
  intro h
  cases h with
  | free hp => exact hf hp
  | step hop hst _ =>
    cases hop with
    | release hy _ _ _ =>
      exact hr _ (List.mem_range.2 (lt_of_getElem? hy)) (Guarded.ok_iff.1 hst).1
    | endUse hq hne =>
      rw [hu] at hq
      exact hne (List.mem_singleton.1 hq)

/-- `m163`, then the root 2 of the unit anchored on the authority 3 (§64). -/
def ceB : List Op := m163 ++ [.depend 2 3]

/-- **Counterexample to the existence of a closing order** (B2.8.1; §62.4, §69, §70.3). In `ceB`,
the unit 2 meets `CloseHyp`: its root depends on the authority 3 with an empty footprint derived
from its root and held by the frame, and `CloseH3` constrains only the places outside the unit.
`free 2 7` is rejected by `keptDesc`; `release 3`, the only closing operation, is rejected because
the usable place 2 keeps 3 as anchor; the unit has no other place. So the unit is not `Closable`,
and `ClosureOrderExists kB []` fails. An `endUse 2` of the root, which is not a closing operation,
removes the anchor: then `release 3` and `free 2 7` are `ok`. -/
theorem counterexample_closure_root :
    Runs kB [] ceB ∧ CloseHyp kB (st ceB) 2 7 ∧ freeFailing kB (st ceB) 2 7 = [.keptDesc] ∧
    ReleaseStep 3 (st ceB) .reject ∧ ¬ Closable kB 2 7 (st ceB) ∧
    ¬ ClosureOrderExists kB [] ∧ Runs kB [] (ceB ++ [.endUse 2, .release 3, .free 2 7]) := by
  have hr : Runs kB [] ceB := runsTo (by decide)
  have hn : ¬ Closable kB 2 7 (st ceB) := not_closable (by decide) (by decide) (by decide)
  exact ⟨hr, by decide, by decide, rej (o := .release 3) (by decide), hn,
    fun h => hn (h _ 2 7 hr.reach (by decide)), runsTo (by decide)⟩

/-- Three locals, a unit 3 of the slot 1, a derived authority 4 with an empty footprint from its
root, and the local 2 anchored on it (§61, §64, §71). -/
def ceA : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf],
  .derive 3 [] .observe, .depend 2 4]

/-- **Counterexample under the hypothesis on outside anchors as stated** (B2.8.1; §62.4, §70.3).
In `ceA`, the unit 3 meets `CloseHyp`: the local 2, outside the unit, keeps as anchor the
authority 4, which covers no leaf of the unit and is held by the frame, but whose origin is the
root of the unit. `free 3 7` is rejected by `keptDesc` and `release 4` because of the anchor; the
unit is not `Closable`. An `endUse 2` of the outside local removes the anchor: then `release 4`
and `free 3 7` are `ok`. -/
theorem counterexample_closure_outside :
    Runs kB [] ceA ∧ CloseHyp kB (st ceA) 3 7 ∧ freeFailing kB (st ceA) 3 7 = [.keptDesc] ∧
    ReleaseStep 4 (st ceA) .reject ∧ ¬ Closable kB 3 7 (st ceA) ∧
    Runs kB [] (ceA ++ [.endUse 2, .release 4, .free 3 7]) :=
  ⟨runsTo (by decide), by decide, by decide, rej (o := .release 4) (by decide),
   not_closable (by decide) (by decide) (by decide), runsTo (by decide)⟩

end Ern.ControlFlow.B2.Lot15
```


### `formal/Ern/ControlFlow/UnitKernelWitnesses.lean` (391 lignes)

```lean
import Ern.ControlFlow.UnitQuiescent
import Ern.Corpus.Runner

/-!
# Scopes with automatic storage: witnesses on the kernel

Concrete executions of the frozen kernel of `specs/ERN_Memory_Model_Specification_v0.1.md`
(§62–§75) for the units of block B2 of the control flow design text (B2.1.4, B2.1.5, B2.3.2,
B2.8.1, B2.8.3). Each run starts from `S3.init []` (§47) and is executed by the corpus executor;
`Runs` states that every step is `ok`, `OpRel … .reject` that the last step is rejected. A
witness establishes a verdict on one state and replaces no general statement; where a general
theorem applies, it is applied to the concrete step.

The test contract `kB` (§48): the places 2 to 7 are deallocable, through the deallocator 7; the
pinning obligations 0 and 1 are externally done. Places are numbered from 0 after the first
`enterFrame`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2.Lot14

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2

/-- A root leaf of a local shape (§72, §71.1). -/
abbrev lf : Option Nat × Nat := (none, 0)

/-- A leaf part of the shape element `p` (§72, §71.1). -/
abbrev pt (p : Nat) : Option Nat × Nat := (some p, 0)

/-- The test contract of the witnesses (§48): places 2 to 7 deallocable through 7, pinning
obligations 0 and 1 externally done. -/
def KB : KD :=
  { dealloc := [2, 3, 4, 5, 6, 7], compat := [(2, 7), (3, 7), (4, 7), (5, 7), (6, 7), (7, 7)],
    done := [0, 1] }

/-- The kernel contract of the witnesses (§48). -/
abbrev kB : K := KB.toK

/-- The kernel state after the run `os` from `S3.init []` (§47). -/
abbrev st (os : List Op) : S3 := (final kB [] os).kern

/-- The kernel state after the operation `o` from the state after the run `os`. -/
abbrev nx (os : List Op) (o : Op) : S3 := (next kB (final kB [] os) o).kern

/-- `WF3` and the invariants of §57 hold after every run (§57, §80). -/
theorem kinv {os : List Op} (h : Runs kB [] os) : KInv (st os) :=
  reachable_kinv (KD.ddSound KB) (by decide) h.reach

/-- A step of the executor rejected from the state after `os` (§58). -/
theorem rej {os : List Op} {o : Op} (h : verdictOf (lstep kB (final kB [] os) o) = .reject) :
    OpRel kB (final kB [] os) o .reject :=
  rejects (k := kB) h

/-! ## Runs -/

/-- Provider 0, slot 1 and a unit with the root 2 and the parts 3, 4, 5 (§71). -/
def c0 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 2, pt 2, pt 2]]

/-- `c0`, then a derived authority 3 over the leaf 4 stored in the part 3 (§61, §65). -/
def ptr : List Op := c0 ++ [.derive 2 [4] .observe, .store 3 3]

/-- The provider 0 written, before an allocation (§67). -/
def pre1 : List Op := [.enter [] [lf, lf], .write 0 [0]]

/-- Provider 0, slot 1 and a unit with the single leaf 2 (§71). -/
def u1 : List Op := pre1 ++ [.alloc 0 1 [lf]]

/-! ## Units and their provider (B2.1.4) -/

/-- **Witness: a unit and its provider** (B2.1.4, B2.1.5; §71). Before the allocation of `c0`,
the provider 0 and the slot 1 meet `ProviderOK`; after it, the place 2 is a unit of the slot 1,
with the places 2 to 5, the leaves 3 to 5, the size 4 and the load 4. -/
theorem witness_unit_c0 :
    Runs kB [] c0 ∧ ProviderOK (st pre1) 0 [1] ∧ IsUnit (st c0) [1] 2 ∧
      unitPlaces (st c0) 2 = [2, 3, 4, 5] ∧ unitLeaves (st c0) 2 = [3, 4, 5] ∧
      size (st c0) 2 = 4 ∧ load (st c0) [1] = 4 :=
  ⟨runsTo (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Allocation (§71) -/

/-- **Witness: allocation for an `Uninit` owner** (§71, `ok` outcome; B2.1.5). The slot 1 is
`Uninit`; `alloc 0 1 [lf]` is `ok` and the facts of `alloc_ok_facts` hold on the step. -/
theorem witness_alloc_uninit_owner :
    Runs kB [] u1 ∧ (st pre1).I 1 = .uninit ∧
    AllocStep kB 0 1 [lf] (st pre1) (.ok (nx pre1 (.alloc 0 1 [lf]))) ∧
    (∀ l, l < (st pre1).P.length → (nx pre1 (.alloc 0 1 [lf])).I l = (st pre1).I l) ∧
    OwnedRoot (nx pre1 (.alloc 0 1 [lf])) (st pre1).P.length := by
  have h : AllocStep kB 0 1 [lf] (st pre1) (.ok (nx pre1 (.alloc 0 1 [lf]))) :=
    (oks (k := kB) (o := .alloc 0 1 [lf]) (by decide)).1
  have hf := alloc_ok_facts h
  exact ⟨runsTo (by decide), by decide, h, hf.1, hf.2.2.2.1⟩

/-! ## End of use (§69) -/

/-- **Witness: end of use of a never-written place** (§69, `ok` effect). `endUse 1` is `ok` on
the `Uninit` local 1; the facts of `endUse_ok_effects` hold on the step. -/
theorem witness_endUse_uninit :
    (st [.enter [] [lf, lf]]).I 1 = .uninit ∧
    EndUseStep kB 1 (st [.enter [] [lf, lf]]) (.ok (nx [.enter [] [lf, lf]] (.endUse 1))) ∧
    (nx [.enter [] [lf, lf]] (.endUse 1)).Usable 1 := by
  have hr : Runs kB [] [.enter [] [lf, lf]] := runsTo (by decide)
  have h : EndUseStep kB 1 (st [.enter [] [lf, lf]])
      (.ok (nx [.enter [] [lf, lf]] (.endUse 1))) :=
    (oks (k := kB) (o := .endUse 1) (by decide)).1
  exact ⟨by decide, h, (endUse_ok_effects (kinv hr).1 h).1⟩

/-- The local 0 moved into the local 1 (§63). -/
def mv : List Op := [.enter [] [lf, lf], .write 0 [0], .transfer 0 1]

/-- **Witness: end of use of a `Moved` place** (§69, `ok` effect; §63). After `transfer 0 1` the
leaf 0 is `Moved`; `endUse 0` is `ok`, and its leaf is `Uninit` afterwards. -/
theorem witness_endUse_moved :
    Runs kB [] mv ∧ (st mv).I 0 = .moved ∧
    EndUseStep kB 0 (st mv) (.ok (nx mv (.endUse 0))) ∧
    ∀ l ∈ footprint (st mv).P 0, (nx mv (.endUse 0)).I l = .uninit := by
  have hr : Runs kB [] mv := runsTo (by decide)
  have h : EndUseStep kB 0 (st mv) (.ok (nx mv (.endUse 0))) :=
    (oks (k := kB) (o := .endUse 0) (by decide)).1
  exact ⟨hr, by decide, h, (endUse_ok_effects (kinv hr).1 h).2.1⟩

/-- **Witness: end of use of an `Uninit` owner of live storage** (§69, `ok` effect; B2.1.5). The
slot 1 of `u1` is `Uninit` and owns the unit 2; `endUse 1` is `ok`, the unit 2 dies and is no
longer a unit, and the load of the slot falls from 1 to 0. -/
theorem witness_endUse_owner :
    EndUseStep kB 1 (st u1) (.ok (nx u1 (.endUse 1))) ∧
    (∀ q, OwnedIn (st u1).P 1 q → (nx u1 (.endUse 1)).dead q = true ∧
      ¬ (nx u1 (.endUse 1)).Usable q) ∧
    IsUnit (st u1) [1] 2 ∧ ¬ IsUnit (nx u1 (.endUse 1)) [1] 2 ∧
    load (st u1) [1] = 1 ∧ load (nx u1 (.endUse 1)) [1] = 0 := by
  have hr : Runs kB [] u1 := runsTo (by decide)
  have h : EndUseStep kB 1 (st u1) (.ok (nx u1 (.endUse 1))) :=
    (oks (k := kB) (o := .endUse 1) (by decide)).1
  exact ⟨h, (endUse_ok_effects (kinv hr).1 h).2.2.1, by decide, by decide, by decide, by decide⟩

/-! ## Repeating an end of use (§69) -/

/-- A repeated end of use from the result of an `ok` end of use: the effect is the identity by
`endUseEff_idem`; the preconditions are decided on the state (§69). -/
theorem endUse_again {s s' : S3} {p : Nat} (h : EndUseStep kB p s (.ok s'))
    (hpre : EndUsePre kB s' p) : EndUseStep kB p s' (.ok s') := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
  exact Guarded.ok_iff.2 ⟨hpre, (endUseEff_idem s p).symm⟩

/-- **Witness: repeating an end of use on three states** (§69; B2.8.1, step 4). After an `ok`
`endUse p`, a second `endUse p` is `ok` and leaves the state unchanged: for the never-written
local 1, for the slot 1 of `u1` with its unit, and for the part 5 of the unit of `ptr`. -/
theorem witness_endUse_repeat :
    EndUseStep kB 1 (nx [.enter [] [lf, lf]] (.endUse 1))
      (.ok (nx [.enter [] [lf, lf]] (.endUse 1))) ∧
    EndUseStep kB 1 (nx u1 (.endUse 1)) (.ok (nx u1 (.endUse 1))) ∧
    EndUseStep kB 5 (nx ptr (.endUse 5)) (.ok (nx ptr (.endUse 5))) :=
  ⟨endUse_again (oks (k := kB) (o := .endUse 1) (by decide)).1 (by decide),
   endUse_again (oks (k := kB) (o := .endUse 1) (by decide)).1 (by decide),
   endUse_again (oks (k := kB) (o := .endUse 5) (by decide)).1 (by decide)⟩

/-! ## The right of `free` (§70.3) -/

/-- **Witness: a stored derived authority over a unit blocks its `free`** (§70.3; B2.8.1,
steps 4–5). In `ptr`, the authority 3 over the leaf 4 is stored in the part 3 of the unit 2:
`free 2 7` is rejected; after `endUse 3` or `release 3`, it is `ok`. -/
theorem witness_free_stored :
    Runs kB [] ptr ∧ FreeStep kB 2 7 (st ptr) .reject ∧
    Runs kB [] (ptr ++ [.endUse 3, .free 2 7]) ∧ Runs kB [] (ptr ++ [.release 3, .free 2 7]) :=
  ⟨runsTo (by decide), rej (o := .free 2 7) (by decide), runsTo (by decide), runsTo (by decide)⟩

/-- `c0`, then a derived authority 3 over the leaf 4 held by the frame (§61). -/
def fr : List Op := c0 ++ [.derive 2 [4] .observe]

/-- **Witness: a derived authority held by the frame blocks `free`** (§70.3). `free 2 7` is
rejected; `release 3` is `ok`, then `free 2 7` is `ok`. -/
theorem witness_free_frame :
    Runs kB [] fr ∧ FreeStep kB 2 7 (st fr) .reject ∧ Runs kB [] (fr ++ [.release 3, .free 2 7]) :=
  ⟨runsTo (by decide), rej (o := .free 2 7) (by decide), runsTo (by decide)⟩

/-- `ptr`, then the end of use of the part 3 that holds the authority 3 (§69). -/
def ptrE : List Op := ptr ++ [.endUse 3]

/-- **Witness: the right of `free` on a reachable state** (§70.3, §57). After `ptrE` the
preconditions of `free 2 7` hold; `freePre_right` and `free_covering_in_chain_reachable` apply. -/
theorem witness_free_right :
    Runs kB [] ptrE ∧ FreePre kB (st ptrE) 2 7 ∧ HasRight (st ptrE) .modify 2 ∧
    ∃ g, Grounds (st ptrE) .modify 2 g ∧ ∀ (j : Nat) (y : Authority), (st ptrE).A[j]? = some y →
      y.active = true → y.origin ≠ none → (∃ l ∈ footprint (st ptrE).P 2, l ∈ y.footprint) →
      RightChain (st ptrE) g j := by
  have hr : Runs kB [] ptrE := runsTo (by decide)
  have hp : FreePre kB (st ptrE) 2 7 := by decide
  exact ⟨hr, hp, freePre_right hp,
    free_covering_in_chain_reachable (KD.ddSound KB) (by decide) hr.reach hp⟩

/-! ## Anchors and roots (§64, §65, §69.3) -/

/-- **Witness: a dependency on the root of a unit blocks the end of use of a part** (§69.3,
§64). After `depend 4 2`, `endUse 3` is rejected; without it, `endUse 3` is `ok`; `free 2 7` stays
`ok` with it. -/
theorem witness_depend_root :
    Runs kB [] (c0 ++ [.depend 4 2]) ∧ EndUseStep kB 3 (st (c0 ++ [.depend 4 2])) .reject ∧
    Runs kB [] (c0 ++ [.endUse 3]) ∧ Runs kB [] (c0 ++ [.depend 4 2, .free 2 7]) :=
  ⟨runsTo (by decide), rej (o := .endUse 3) (by decide), runsTo (by decide), runsTo (by decide)⟩

/-- **Witness: the anchor a store creates is not a root** (§65 `ok` effect, §69.3). In `ptr` the
store of the authority 3 in the place 3 anchors 3 on the place 3 (`store_anchor`); `endUse 5` is
`ok` and `endUse 4` is rejected. -/
theorem witness_store_anchor :
    StoreStep 3 3 (st (c0 ++ [.derive 2 [4] .observe]))
      (.ok (nx (c0 ++ [.derive 2 [4] .observe]) (.store 3 3))) ∧
    (nx (c0 ++ [.derive 2 [4] .observe]) (.store 3 3)).D 3 =
      (st (c0 ++ [.derive 2 [4] .observe])).D 3 ++ [3] ∧
    Runs kB [] (ptr ++ [.endUse 5]) ∧ EndUseStep kB 4 (st ptr) .reject := by
  have h : StoreStep 3 3 (st (c0 ++ [.derive 2 [4] .observe]))
      (.ok (nx (c0 ++ [.derive 2 [4] .observe]) (.store 3 3))) :=
    (oks (k := kB) (o := .store 3 3) (by decide)).1
  exact ⟨h, (store_anchor h).1, runsTo (by decide), rej (o := .endUse 4) (by decide)⟩

/-! ## Empty derived authorities (§61, §69.2, §70.3) -/

/-- `c0`, then a derived authority 3 with an empty footprint (§61). -/
def em : List Op := c0 ++ [.derive 2 [] .observe]

/-- A local, then a derived authority 1 with an empty footprint, then the end of use of the
local (§61, §69). -/
def em1 : List Op := [.enter [] [lf], .derive 0 [] .observe, .endUse 0]

/-- **Witness: an empty derived authority** (§61, §69.2, §70.3). In `em`, `free 2 7` is rejected
and `endUse 3` is `ok`. In `em1`, `endUse 0` is `ok` and the derived authority 1 stays active. -/
theorem witness_empty_derived :
    Runs kB [] em ∧ FreeStep kB 2 7 (st em) .reject ∧ Runs kB [] (em ++ [.endUse 3]) ∧
    Runs kB [] em1 ∧ (st em1).Active 1 :=
  ⟨runsTo (by decide), rej (o := .free 2 7) (by decide), runsTo (by decide), runsTo (by decide),
    by decide⟩

/-- A written local, a derived `Modify` authority 1 over it, then the end of use of the local
(§61, §69). -/
def md : List Op := [.enter [] [lf], .write 0 [0], .derive 0 [0] .modify, .endUse 0]

/-- `md` with the release of the authority 1 before the end of use (§62, §69). -/
def mdR : List Op := [.enter [] [lf], .write 0 [0], .derive 0 [0] .modify, .release 1, .endUse 0]

/-- **Witness: end of use through a derived authority** (§69.2). In `md`, `endUse 0` is `ok`
through the authority 1, which stays active. In `mdR`, the authority 1 is released first; the end
of use is `ok` through the root and no derived authority is active. -/
theorem witness_endUse_derived :
    Runs kB [] md ∧ (st md).Active 1 ∧ Runs kB [] mdR ∧ ¬ (st mdR).Active 1 :=
  ⟨runsTo (by decide), by decide, runsTo (by decide), by decide⟩

/-! ## Stored authorities over the places of a frame (§65, §69.2, §70.3) -/

/-- A derived authority 2 over the local 0 stored in the local 1 (§65). -/
def a0 : List Op := [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 2 1]

/-- **Witness: a stored authority over a local** (§65, §66, §67, §69.2, §73). After `a0`,
`read 2 [0]` is `ok`, `endUse 0` and `write 0 [0]` are rejected, and `exitFrame` is `ok`. -/
theorem witness_stored_local :
    Runs kB [] (a0 ++ [.read 2 [0]]) ∧ EndUseStep kB 0 (st a0) .reject ∧
    Write3Step 0 [0] (st a0) .reject ∧ Runs kB [] (a0 ++ [.exit]) :=
  ⟨runsTo (by decide), rej (o := .endUse 0) (by decide), rej (o := .write 0 [0]) (by decide),
    runsTo (by decide)⟩

/-- A unit 3 of the slot 1, written, with a derived authority 4 over it stored in the local 2
(§65, §71). -/
def e0 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf], .write 3 [3],
  .derive 3 [3] .observe, .store 4 2]

/-- A unit 3 of the slot 1 and a derived authority 4 over the local 2 stored in the local 0
(§65, §71). -/
def c155 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf],
  .derive 2 [2] .observe, .store 4 0]

/-- **Witness: a unit's authority stored outside the unit** (§70.3, §69). In `e0`, `free 3 7` is
rejected; after `endUse 2`, it is `ok`. In `c155`, the stored authority covers no leaf of the unit
and `free 3 7` is `ok`. -/
theorem witness_stored_outside :
    Runs kB [] e0 ∧ FreeStep kB 3 7 (st e0) .reject ∧ Runs kB [] (e0 ++ [.endUse 2, .free 3 7]) ∧
    Runs kB [] (c155 ++ [.free 3 7]) :=
  ⟨runsTo (by decide), rej (o := .free 3 7) (by decide), runsTo (by decide), runsTo (by decide)⟩

/-- A derived `Modify` authority 5 over the local 2 stored in the unit 4, and its derived
authority 6 stored in the local 3 (§61, §65, §71). -/
def f156 : List Op := [.enter [] [lf, lf, lf, lf], .write 0 [0], .write 2 [2], .alloc 0 1 [lf],
  .derive 2 [2] .modify, .store 5 4, .derive 5 [2] .observe, .store 6 3]

/-- Two derived `Modify` authorities passed to an inner frame, the first stored in its local,
an authority derived from it stored in the outer local 1, then the inner frame left (§61, §65,
§72, §73). -/
def g156 : List Op := [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .modify,
  .derive 1 [1] .modify, .enter [2, 3] [lf], .store 2 2, .derive 2 [0] .observe, .store 5 1, .exit]

/-- **Witness: chains of stored authorities** (§70.3, §69.2, §73). In `f156`, `free 4 7` is
rejected; after `endUse 3`, it is `ok`. `g156` runs to the end; its authority 5, derived from
the authority 2 in the inner frame, is active after `exitFrame`, has the origin 0 and is held by a
place. -/
theorem witness_stored_chain :
    Runs kB [] f156 ∧ FreeStep kB 4 7 (st f156) .reject ∧
    Runs kB [] (f156 ++ [.endUse 3, .free 4 7]) ∧
    Runs kB [] g156 ∧ (st g156).Active 5 ∧
    OptP ((st g156).A[5]?) (fun y => y.origin = some 0 ∧ y.holder.isPlace = true) False :=
  ⟨runsTo (by decide), rej (o := .free 4 7) (by decide), runsTo (by decide), runsTo (by decide),
    by decide, by decide⟩

/-! ## Frames (§43, §72) -/

/-- **Witness: a local of an outer frame** (§43, §67, §72). After entering an inner frame,
`write 0 [0]` on the local of the outer frame is rejected; without the inner frame it is `ok`. -/
theorem witness_outer_frame :
    Write3Step 0 [0] (st [.enter [] [lf], .write 0 [0], .enter [] []]) .reject ∧
    Runs kB [] [.enter [] [lf], .write 0 [0], .write 0 [0]] :=
  ⟨rej (o := .write 0 [0]) (by decide), runsTo (by decide)⟩

/-! ## Identities (§38, §71) -/

/-- An allocation, its `free`, and a second allocation (§70, §71). -/
def h158 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf], .free 2 7,
  .alloc 0 1 [lf]]

/-- **Witness: identities are not reused** (§38, §70, §71). After `h158` the state has four
places; the freed unit 2 is dead, the new unit 3 is usable; a read through the authority 2 of the
freed unit is rejected. -/
theorem witness_fresh_ids :
    Runs kB [] h158 ∧ (st h158).P.length = 4 ∧ (st h158).dead 2 = true ∧
    ¬ (st h158).Usable 2 ∧ (st h158).Usable 3 ∧ Read3Step 2 [2] (st h158) .reject :=
  ⟨runsTo (by decide), by decide, by decide, by decide, by decide, rej (o := .read 2 [2]) (by decide)⟩

/-! ## Pinning (§70.4, §74, §75) -/

/-- A written unit 2, pinned (§74). -/
def p159 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf], .write 2 [2], .pin 2]

/-- **Witness: a pinned unit** (§70.4, §75). `free 2 7` is rejected; after `unpin 0`, it is
`ok`. -/
theorem witness_pinned :
    Runs kB [] p159 ∧ FreeStep kB 2 7 (st p159) .reject ∧
    Runs kB [] (p159 ++ [.unpin 0, .free 2 7]) :=
  ⟨runsTo (by decide), rej (o := .free 2 7) (by decide), runsTo (by decide)⟩

/-! ## Quiescence (B2.8.3) -/

/-- **Witness: fresh storage is quiescent** (§71; B2.8.3). `alloc_new_quiescentStrong` applies
to the allocation of `u1`, with its premises established on the reachable state; the unit 2 is
`QuiescentStrong`. -/
theorem witness_alloc_quiescent :
    QuiescentStrong kB (nx pre1 (.alloc 0 1 [lf])) 2 := by
  have hr : Runs kB [] pre1 := runsTo (by decide)
  have hk := kinv hr
  have h : AllocStep kB 0 1 [lf] (st pre1) (.ok (nx pre1 (.alloc 0 1 [lf]))) :=
    (oks (k := kB) (o := .alloc 0 1 [lf]) (by decide)).1
  exact alloc_new_quiescentStrong hk.1 hk.2.1.1.2.2.1 (reachable_pinsExisting hr.reach)
    (fun _ _ _ hp => List.not_mem_nil hp) h 2 (by decide) (by decide)

/-- **Witness: end of use through a root is quiescent** (§69; B2.8.3). `endUse 2` on the unit of
`u1` is `ok`, its right is grounded by the root authority 2, and `endUse_quiescent` gives
`Quiescent` for the unit. -/
theorem witness_endUse_quiescent :
    EndUseStep kB 2 (st u1) (.ok (nx u1 (.endUse 2))) ∧ Quiescent kB (nx u1 (.endUse 2)) 2 := by
  have hr : Runs kB [] u1 := runsTo (by decide)
  have hk := kinv hr
  have h : EndUseStep kB 2 (st u1) (.ok (nx u1 (.endUse 2))) :=
    (oks (k := kB) (o := .endUse 2) (by decide)).1
  exact ⟨h, endUse_quiescent hk.1 hk.2.1.1.1 ⟨2, by decide, by decide⟩ h⟩

/-- **Counterexample: an end of use does not restore `QuiescentStrong`** (§69; B2.8.3). After
`em1`, the local 0 is `Quiescent` but not `QuiescentStrong`: the derived authority 1, whose origin
0 is the root of the local, stays active. -/
theorem counterexample_quiescentStrong :
    Runs kB [] em1 ∧ Quiescent kB (st em1) 0 ∧ ¬ QuiescentStrong kB (st em1) 0 :=
  ⟨runsTo (by decide), by decide, by decide⟩

/-- **Necessity of the root grounding** (§69; B2.8.3). After `md`, the end of use of the local 0
was `ok` through the derived `Modify` authority 1, which grounds the right and has an origin; the
local 0 is not `Quiescent`: the authority 1 stays active over its leaf. -/
theorem necessity_root_grounding :
    Runs kB [] md ∧ ¬ Quiescent kB (st md) 0 :=
  ⟨runsTo (by decide), by decide⟩

/-- A test contract where the leaf 2 is statically pinned (§48). -/
abbrev kP : K := KD.toK { KB with pinned := [2] }

/-- **Necessity of the absence of static pinning on the new leaves** (§71, §75; B2.8.3). Under
`kP`, the allocation of `u1` is `ok` and its new leaf 2 is statically pinned: the unit 2 is not
`QuiescentStrong`. -/
theorem necessity_static_pin :
    Runs kP [] u1 ∧ ¬ QuiescentStrong kP (final kP [] u1).kern 2 :=
  ⟨runsTo (by decide), by decide⟩

/-- **Inhabitation of `PinsExisting` with an obligation** (§74). After `p159`, the state has a
pinning obligation and `PinsExisting` holds (`reachable_pinsExisting`). -/
theorem witness_pinsExisting :
    (st p159).pins ≠ [] ∧ PinsExisting (st p159) :=
  ⟨by decide, reachable_pinsExisting (runsTo (k := kB) (statics := []) (os := p159)
    (by decide)).reach⟩

end Ern.ControlFlow.B2.Lot14
```


## 11. Corpus

Trois niveaux, toujours distingués : **attendu**, le verdict de la clause gelée (ou du document joint quand la clause est de B2) ; **obtenu**, le verdict sur le modèle ; **couche sûre**, le verdict candidat de la couche sûre (Design Note 001 §5), quand le cas en a un.

| Cas | Porté par | Attendu | Obtenu | Couche sûre (candidat) |
|---|---|---|---|---|
| B2-T01 | A148 (`witness_alloc_uninit_owner`), A169 (`sstep_frame`), A193 (e) | O14 légal après préparation du fournisseur ; une entrée lexicale sans stockage n'a pas d'effet mémoire | `alloc` `ok` ; tout pas de contrôle laisse l'état inchangé | aucune place utilisable sans O14 : par construction de la machine |
| B2-T02 | — | — | non représentable : liaisons, initialisation partielle | — |
| B2-T03 | A158 (`witness_fresh_ids`), A181 (2) (`witness_loop`) | racine fraîche ; l'ancienne reste morte | conforme ; lecture par l'ancienne racine `reject` | désignation périmée refusée (B2-H07, en partie) |
| B2-T04 | A155 (`witness_stored_local`, `witness_stored_outside`), A181 (7) (`witness_storedOut`) | `store` légal au noyau ; O13 `reject` tant que la dépendance survit | conforme ; jumeau `ok` après `endUse` du dépendant | le plan de clôture termine d'abord le dépendant (B3) |
| B2-T05, B2-T06 | A173 (`actions_order`), A174 (`registration`, `witness_skipped_site`, `witness_mixed_filters`) | seules les actions enregistrées, en ordre inverse | prouvé ; témoins conformes | — |
| B2-T07 | A175 (`iterations`), A181 (2) | l'action et O13 de l'itération avant la suivante | prouvé ; `free` avant l'allocation suivante | — |
| B2-T08 | A168 (`forms_preserved`) | un corps d'action ne transfère pas hors de lui | `wf` contrôle le corps avec la portée vide ; préservé | refus à la formation |
| B2-T09 | A170 (a) (`trap_global`, `witness_trapping_action`, `witness_trap_two_contexts`), A181 (9) | trap global, sans nettoyage | prouvé ; aucune action ni requête terminale après le trap | — |
| B2-T10 | A170 (b) (`blocked_no_step`, `witness_blocked_action`) | requête en attente, pas de clôture | prouvé ; jumeau activable qui s'achève | — |
| B2-T11 | A159 (`witness_pinned`) | O13 `reject` sur une feuille épinglée | conforme ; `ok` après `unpin` | — |
| B2-T12 | A156 (`witness_stored_chain`) | O13 ne réancre pas ; O7 réancre | conforme | — |
| B2-T13 | — | — | non représentable : charge utile d'un transfert | — |
| B2-T14 | A149 (`witness_endUse_owner`), A166 (`witness_death_without_free`) | O12 sur le propriétaire tue le stockage sans désallocation | conforme ; `S3` ne distingue pas cette mort d'O13 | O13 obligatoire (B2.1.5) ; non vérifiable sur `S3` (section 12) |
| B2-T15 | A190 (`witness_unordered`) | le noyau n'impose aucun `hb` | `free` `ok` sans `terminate` ni `join` | `LifetimeOrdered` est une obligation de trace |
| B2-T16 | A157 (`witness_outer_frame`), A177 (`coherence`) | sous B, la frame change ; sous C, même frame | `reject` après `enter`, `ok` dans la même frame ; pile inchangée sous C | — |
| B2-T17 | A191, A192, A181 (1) | superposition interdite sans correspondance | (a) à (c) prouvés ; jumeau accepté ; portées sœurs sous capacité d'une unité | — |
| B2-T18 | A148, A149, A185 (`witness_uninitOwner`) | un propriétaire `Uninit` peut posséder du stockage vivant | conforme | `endUse` `reject` dans la couche (porteuse) |
| B2-T19 | A153 (`witness_empty_derived`) | descendant à empreinte vide : O13 `reject` | conforme | — |
| B2-T20 | A154 (`witness_endUse_derived`) | exemption de la chaîne d'exercice | conforme | — |
| B2-T21 | A152 (`witness_depend_root`) | O12 d'une partie `reject`, O13 `ok` | conforme | — |
| B2-T22, B2-T23 | A184, A186 | noyau `ok` ; couche `reject` | conforme | `reject` dans `termInterface` ; jumeaux acceptés |
| B2-T24 | A173, A181 (6) (`witness_deferRead`), A186 (`moveOut`) | `errdefer` non sélectionné sur succès | conforme | obligation à la destination |
| B2-T25 | A181 (3) (`witness_cond`) | région de condition close avant la branche : lecture `reject` | conforme ; jumeau `ok` | la partie liaison (`is`) n'est pas représentable |
| B2-T26 | — | — | non représentable : motifs et gardes | — |
| B2-T27 | A164, A180 | O14 `fail` sous capacité épuisée ; plan positif sous capacité établie | `fail`, état inchangé ; jamais `fail` sous `apeak ≤ cap` | — |
| B2-T28 | A187, A188, A189 | O5 distant légal au noyau, bloque O13 | conforme ; trois jumeaux | `DepGuar` le refuse (`witness_depGuar_fails`) |
| B2-T29 | — | — | non représentable : classification par l'élaboration, raffinement | — |
| B2-T30 | A165, A166, A180 | budget complet avec unités vivantes | comptabilité prouvée ; limite de A166 | — |
| B2-T31 | A186 (`moveOut`), pour sa partie sans préparation immédiate | contenu transféré, `errdefer` non sélectionné | conforme | la partie avec préparation immédiate n'est pas représentable |
| B2-T32 | A150 | répétition de O12 : preuve ouverte | non prouvé ; effet idempotent ; trois états | — |
| B2-T33 | A181 (1) (`witness_siblings`) | O13 réel puis O14 nouveau | conforme | — |
| B2-T34 | A155 (c) (`witness_stored_outside`, suite `c155`) | transfert d'une dérivée extérieure non interdit | `free` de l'unité `ok` | — |
| B2-T35 | — | — | non représentable : destination de résultat | — |
| B2-T36 | A153, A160, A189 | `Quiescent` exact, stabilité séparée | (a), (b) prouvés sous prémisses ; (c) réfuté ; A189 partiel | — |
| B2-T37 | A172 (`exit_path`), A181 (10) (`witness_brk`) | le plan de sortie clôt le suffixe effectif | prouvé (préfixe) ; une seule activation de corps | — |
| B2-T38 | A170 (b) (d), A181 (4) (`witness_empty`) | pas de clôture réussie avant l'action ; O13 même sur une unité jamais initialisée | conforme | — |
| CF-T05 | A181 (5) (`witness_carried`) | lecture d'une place portée non réinitialisée : `reject` | conforme ; jumeau écrit | — |
| CF-T06, CF-T16 | A181 (6) (`witness_deferRead`) | usage différé d'une valeur consommée : `reject` ; `errdefer` non sélectionné | conforme | — |
| CF-T48 | A155, A161 | descendant ou ancre survivante bloque O13 | conforme ; huit obstacles et jumeaux | — |
| CF-T50 | — | — | non représentable : placements alternatifs de `endUse`, qui relèvent de B3 | — |
| CF-T53 | A191, A192 | chemin de réutilisation par O13 puis O14, sous C50/C51 | prouvé ; jumeau accepté | — |

## 12. Limites de l'instance et de la référence

### `S3` ne distingue pas la mort par O13 (A166)

`witness_death_without_free` : `endUse` du logement tue l'unité. `IsUnit`, `liveUnits` et `load` sont les mêmes qu'après `free`. Rien dans `S3` ne marque une place morte par O13 plutôt que par O12 ou O7. La relation de capacité de E41 n'est donc fidèle que si toute unité meurt par O13. Ici, c'est l'hygiène (`H-hyg`) qui garantit qu'aucune opération ordinaire n'atteint un logement, et A178 qui garantit qu'une unité ne cesse d'être vivante que par sa requête terminale.

### Ce que `K` ne peut pas exprimer (A167, É-3)

`K.Deallocable r` et `K.FreeCompat r auth` sont des prédicats sur des identités, sans état. `H-dealloc` ne peut donc être qu'une hypothèse sur un ensemble d'identités (`HDealloc k auth Roots`), celles que les unités automatiques reçoivent. Ces identités ne sont connues qu'à l'exécution : `newRoot` rend la longueur de `P`. Une discipline de pile (libérer d'abord l'unité la plus récente) n'est pas exprimable : elle dépend de l'ordre des allocations vivantes, que `FreeCompat` ne voit pas. `free_never_fails` : sous un contrat qui refuse la désallocation, `free` est `reject`, jamais `fail` (`witness_free_reject_not_fail`).

### Exerçabilité et disponibilité (A189)

`ExercisableAt.held` permet à `c'` d'exercer une autorité détenue par une place d'une frame visible dans `view c'`, sans qu'elle soit `Avail s c'`. `UnitUntouched`, qui traduit `G1` et `G2` par `Avail`, ne contraint pas ces autorités. La stabilité n'a été prouvée que pour les requêtes qui ne lisent aucune autorité.

### Fragment

Une seule invocation, sans création de contexte dans la machine structurée (`H-solo`). La capacité compte des places, non des octets, et les formes sont statiques. Le contrat de terminaison n'a qu'une instance, `carrierT`. `Conflict` ne couvre pas les accès d'un seul contexte (A191). Les événements de validité ne sont pas produits par la machine structurée : A191 et A192 portent sur les graphes de la référence.

## 13. Constats sur les specs gelées

Aucun passage gelé n'a présenté deux lectures qui changent un verdict : le cas d'arrêt 3 n'a pas joué. Observations, sans proposition de rédaction :

- **S1 §65, dernier alinéa, et A162.** Le passage dit lui-même que la clause 5 n'interdit pas tous les cycles. Exemple : `cyc` (A162), où deux `store` légaux créent un cycle de détention entre deux locaux d'une même frame. La conjecture A162 de la demande allait au-delà de la spec.
- **S1 §64 et §62.4, avec §70.3.** Une place peut prendre pour ancre une dérivée, d'empreinte vide, de sa propre autorité racine. Exemple : `ceB` (A163), `depend 2 3` où 3 est dérivée de la racine de l'unité 2. Dès lors, `release 3` est rejeté (S1 §62.4 : 3 est une ancre), et `free 2` aussi (S1 §70.3 : 3 est un descendant gardé). Seule la fin d'usage de 2 (S1 §69) vide `D 2`.
- **S1 §70, effet.** La libération d'une unité tue aussi le stockage possédé par ses places. Exemples : `cb` et `cp` (A165 (b)), où un logement interne à une unité, ou possédé par une place, emporte une seconde unité.

## 14. Constats

### Constats qui bloquent une hypothèse

1. **A163, existence d'un ordre de clôture — réfuté.** Bloque E40 et la conjecture A163 de la demande. Précise B2.8.1, étape 3, qui ne cite que O3 sur les dérivées détenues par la frame. État : `ceB = [enter [] [lf, lf], write 0 [0], alloc 0 1 [lf], derive 2 [] .observe, depend 2 3]`. L'unité 2 satisfait (H1) à (H4), sous toute lecture de (H3), et n'est pas `Closable` au sens de E40. **Opération manquante : `endUse 2`, la fin d'usage de la racine de l'unité.** Le plan `endUse 2, release 3, free 2 7` est légal. Le second contre-exemple, `ceA`, montre en plus que (H3), écrite sur les seules autorités qui couvrent l'unité ou y sont détenues, manque les ancres d'empreinte vide d'origine l'unité. Il y manque `endUse` d'une place extérieure. B2.1.5 dit qu'aucun O12 n'est inséré mécaniquement avant O13, et B2.8.1 admet des O12 « independently required ». Ici, un O12 sur la racine même est requis.

### Limites qui ne bloquent pas

- **A162 — réfuté** (`cyc`). Aucune hypothèse du document joint ne suppose l'acyclicité. S1 §65 l'exclut lui-même (section 13).
- **A165 (b) — réfuté au sens littéral, précisé.** La prémisse qui manque (logements sans parent et sans propriétaire place) est donnée par `H-slot` (`ProviderOK.noParent`, `ProviderOK.frameOwned`). `free_load` est prouvé sous elle.
- **A150 — non prouvé**, réduit au droit en `s'`. Aucun contre-exemple trouvé.
- **A179 (e) — non prouvé** pour `read`, `write`, `free` dans `st'`, et pour toutes les requêtes dans les états ultérieurs (`DeadUnitRejects`).
- **A189 — prouvé pour onze requêtes, non prouvé pour les autres.** La nécessité de `G3` est montrée. Celle de `G1` et `G2` ne l'est pas, et leur suffisance non plus (section 12).
- **Prémisses nommées en plus** : `WF3`, `I1`, `I3`, `PinsExisting`, `DDSound`, `StaticsOK`, `KInvCA`, toutes vraies sur les états atteints de la référence. Leur nécessité n'est montrée que pour l'absence d'épinglage statique et pour le fondement racine (A160).
- **Élargissements** : `wf` retiré de A174, A177, A178, A180 et A193 ; `deferTop` de A177 et A178 ; la forme racine en tête de A176 (c) ; `ScopeOps.Regular` de A170 (d).
- **Témoins sans application de théorème général** (section 10) : `witness_fresh_ids`, les obstacles de A161, les témoins de A174 et `witness_exit_path` décident leurs conjoints au lieu d'invoquer le théorème dont ils sont l'instance. Aucun verdict n'en dépend.
- **`SHandler.peak`** rend `peak` de la continuation d'échec, non son `apeak` (décision de représentation, E42). Les deux coïncident sous `deferTop`, que `capacity` et `assembly` supposent.
- **Historique** : le commit `1b5882b` ne construit pas seul (section 2).
- **Une origine nouvelle** de `Classical.choice`, `witness_s8_twin` (section 3).

## 15. Ce que le travail n'établit pas

- Il ne prouve pas la soundness d'ERN ni de B2. Chaque théorème vaut dans le fragment de la demande : une invocation, `H-solo`, formes statiques, aucun effet de contenu, aucun type.
- **A179 n'établit que la projection de `ScopeClosed` sur le fragment** : (a) à (d), et (e) en partie. Les liaisons, le résultat de transfert et les obligations de terminaison n'y sont pas, et `LifetimeOrdered` n'en fait pas partie.
- **A183 tient par construction de `termInterface`.** Il valide la représentation du contrat, ni son instanciation par Spec 4, ni une analyse de B3.
- A150, A179 (e) et A189, hors des onze requêtes, restent ouverts. A163 est réfuté : l'existence d'un plan de clôture légal sous des hypothèses locales reste à formuler (B3).
- `DepGuar` est une candidate habitée, non une garantie établie (B7). `H-dealloc` reste une hypothèse sur `K`.
- Les trois niveaux restent distincts : un verdict obtenu sur le modèle n'est pas un verdict de la couche sûre.

État des cibles B2-H01 à B2-H20 après ce travail :

| Cible | État |
|---|---|
| B2-H01 | établie dans le fragment : A177 (`coherence`), sous `H-solo` et une invocation |
| B2-H02 | établie dans le fragment : A168 (aucune tête `unresolved`), A172 ; pas de frontière d'invocation |
| B2-H03 | établie dans le fragment : A171, A172 (préfixe, complet à l'atterrissage), A178 ; les régions d'évaluation sont des portées |
| B2-H04 | établie dans le fragment : A173, A174 ; les obligations de contenu préparé sont hors fragment |
| B2-H05 | pas d'énoncé propre : la sélection d'une branche est la définition du pas |
| B2-H06 | établie dans le fragment : A175, A158, A181 (2), A170 (b) |
| B2-H07 | en partie : identités fraîches et racine morte (A158, A181 (2)) ; le fragment n'a de liaison que la variable de `scope` |
| B2-H08 | hors fragment (préservation du résultat) |
| B2-H09 | établie pour l'état et le contrôle des autres contextes : A169, A193 (e) ; `V` et `L` ne sont pas modélisés par la machine structurée |
| B2-H10 | établie : A170, A176, A181 (4), (9) |
| B2-H11 | portée seulement par A169, A178, A191 et A192 |
| B2-H12 | hors fragment (composition avec l'acceptation de B1) |
| B2-H13 | établie dans le fragment : A174, sans préparation |
| B2-H14 | établie pour des formes statiques, en places : A164, A180, A193 (b) ; limite de A166 |
| B2-H15 | non instanciable sur `K` (É-3) : hypothèse `H-dealloc`, A167 |
| B2-H16 | exercée : A152 |
| B2-H17 | en partie : A160 (a) et (b) prouvés sous prémisses, (c) réfuté ; A150 ouvert |
| B2-H18 | établie comme paramètre : A182 à A186 |
| B2-H19 | exercée : A187, A188, `DepGuar` habitée ; stabilité partielle (A189) ; garantie générale ouverte (B7) |
| B2-H20 | projection seulement : A179 (a) à (d), (e) en partie, A193 ; ordre de clôture : A163 réfuté sous E40 |
