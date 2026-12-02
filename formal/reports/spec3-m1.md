# ERN — Spec 3, jalon 1 : infrastructure du contrôle — rapport

Formalisation exploratoire. Branche `formal/spec3-m1`, créée depuis `main`
(`9cc731c0ce9666904e888d265b0bab341c6c0f7f`), 15 commits, tête `8848566`, avant la mise à jour
finale de ce rapport. Ni push,
ni PR, ni étiquette. Le document joint (`ERN_Spec_3_Control_Flow_B1.1-B1.3_Consolidated.md`) n'est
pas commité.

## Résumé

| Catégorie | Énoncés |
|---|---|
| Prouvés tels qu'écrits | 1, 2, 3, 4, 6, 9, 10, 11, 14 |
| Prouvé avec l'égalité stricte, sur toute interface dont le pas réussi est fonctionnel, dont l'instance de référence | 8 |
| Établi par témoin | 12 |
| Faux tels qu'écrits, prouvés sous forme précisée | 5 (seconde phrase), 7 (seconde phrase), 13 |
| Ouverts | aucun |

- **Témoins.** W1 à W11 donnent le verdict attendu. W9 est fait avec deux enfants.
- **H3.** Les deux énoncés positifs sont prouvés : (a) sous F-all, (c) sous F-priorWrite.
- **Aucun cas d'arrêt** n'a été rencontré.

Les trois énoncés faux tels qu'écrits ont chacun un contre-exemple en Lean :

| Énoncé | Ce qui ne tient pas | Contre-exemple | Forme prouvée |
|---|---|---|---|
| 7, seconde phrase | faux pour l'interface D1 nue (P1) | `exitFails_counterexample` | sous `OpInterface.Regular` |
| 13 | faux pour D1 nue (P1) ; situations 1 et 4 non disjointes (P2) | `exitFails_counterexample`, `witness_w8_overlap` | sous `Regular`, situation 4 lue « hors arrêt global » |
| 5, seconde phrase | faux si un contexte créé reçoit une identité déjà prise (P3) | `staleIdentity_counterexample` | avec une prémisse de fraîcheur ; sans prémisse sur l'instance de référence |

Contrôles à la tête de la branche :

| Contrôle | Résultat |
|---|---|
| `lake build` dans `formal/` | réussi, 135 jobs, aucun avertissement |
| `grep` d'`AGENTS.md` | n'imprime rien |
| `noncomputable` sous `Ern/ControlFlow` | aucun |
| Axiomes | voir §2 : aucune dépendance hors convention |

## 1. Passages implémentés

### Specs gelées

| Passage | Où |
|---|---|
| Spec 1 §3, §4, §6, §7 | lus ; §4 cité par `soundAll_a` |
| Spec 1 §20, §58 | classes d'issues : `refFail`, `refReject`, `refClasses`, `refFail_iff` |
| Spec 1 §45, §72, §73 | `frame` (entrée, sortie), `lstep_stk`, `enter_stk`, `exit_stk`, W4, W6 |
| Spec 1 §47 | `refInit` |
| Spec 1 §60–§75 | requêtes `RefReq.kernel` ; exclusions `kernelStep_excl`, `opStepC_excl` |
| Spec 1 §63, §66 | W1 |
| Spec 1 §71 | `refFail`, `opStepC_fail_alloc`, W5, W8 |
| Spec 1 §76–§78 | `issueStepC_excl`, `resetStepC_excl` |
| C1–C3 | contextes, `refLabel_requester`, `CtxInv` |
| C4, C5 | `spawn`, `Thread.child`, `stkFacts_of_append` |
| C6, C7 | `exit_stk`, `terminate_not_live`, `trap_terminal` |
| C8 | `refNotEnabled`, W2, `trap_terminal` |
| C10 | modèle clos : cité par `Deadlock`, `noStep_cases` |
| C12–C19 | requêtes des bibliothèques ; C16 : `refNotEnabled`, W3 |
| C22, C23 | lus ; non utilisés (aucun énoncé de sûreté dans ce jalon) |
| C26–C29, C34 | `IsExecution`, W11 |
| C37, C39, C40 | `RefObs`, `casStep_excl`, `casStep_reject_branch`, W7 |
| C51 | lu ; cité au §6 (H3) |

### Document joint

| Section | Où |
|---|---|
| B1.1.3 | `Config`, `Thread`, `CtxInv`, `preExec_ctxInv` |
| B1.1.4 | `Env` (valeurs sans ressource) ; magasin de valeurs : hors périmètre |
| B1.1.5 | `OpInterface`, `refInterface` |
| B1.1.7 | `kstep_det`, `lstep_det`, `refInterface_stepFunctional` |
| B1.1.8 | `PreExec`, `projLabels`, `namedStates`, `IsExecution`, W11 |
| B1.1.9 | `SoundAll`, `SoundPriorWrite`, W10 |
| B1.2.1 | `Behavior`, `Exhibits` |
| B1.2.2 | `Prog`, `Handler`, `Target`, `Prog.wf` |
| B1.2.3 | `Thread.head`, `Thread.okStep`, W6 |
| B1.2.4 | `OpInterface.classes`, `RealParams.classes`, `refClasses` |
| B1.2.5 | `PendingReject`, `head_status`, `noStepOf_iff`, W1 |
| B1.2.7 | `not_exhibits_ub` |
| B1.2.8 | `TrapPolicy`, `Step`, `trap_passage`, `trap_terminal`, W8, W9 |
| B1.3.1 | `LegalWait`, `legalWait_no_step`, W2, W3 |
| B1.3.2 | W7 |
| B1.3.3 | `kstep_other`, `kstep_other_ref` |
| B1.3.4, B1.3.5 | `RealParams`, `fail_step_origin`, `fail_step_ref`, W4, W5 |
| B1.3.6 | W5 |
| B1.3.7 | `kstep_fail_state` |
| B1.3.8 | `KStep`, `kstep_ctl_state`, `proj_lrun` |
| B1.3.9 | `NoStep`, `Deadlock`, `noStep_cases`, W9 |

Non formalisés, conformément au périmètre : B1.1.1, B1.1.2, B1.1.6, B1.2.6.

## 2. Audit des axiomes

### Théorèmes de référence réutilisés (première tâche)

`#print axioms` sur `main`, avant tout code nouveau.

| Axiomes | Théorèmes de référence |
|---|---|
| `[]` | `Guarded.ok_iff`, `Guarded.reject_iff`, `readShared_ok_eq`, `set_C`, `testKS_dd` |
| `[propext]` | `join_classes`, `joinStep_live`, `not_live_of_done`, `not_live_of_ge`, `lifeOf_init`, `finitePast_fin`, `Graph.finiteCausalPast_of_finite` |
| `[propext, Quot.sound]` | `acquire_reject_precedence`, `acquire_dead_reject`, `dead_requests_reject`, `dead_only_reject`, `lstep_live`, `deriveSync_outcomes`, `lstep_life`, `opStepC_life`, `life_append`, `opStepC_live`, `spawnStep_live`, `termStep_live`, `alloc_ok_satisfiable`, `alloc_fail_unsatisfiable`, `readShared_case`, `cas_failure_case`, `writeSharedC_ok_kernel`, `cas_ok_cases`, `issueStepC_ok`, `resetStepC_ok`, `newArenaStepC_ok`, `transfersEff_C`, `exitEffC_C_get`, `termEffC_C_get`, `spawn_C`, `corresponds_of_check`, `init_inv`, `alloc_fail_realizedC`, `issue_fail_realizedC`, `lstep_join` |
| `[propext, Classical.choice, Quot.sound]` | `acquire_classes`, `requests_have_outcome`, `notEnabled_live`, `unlock_outcomes`, `resetLock_outcomes`, `newMutex_outcomes`, `guarded_exists`, `kernelStep_exists`, `opStepC_exists` |

### Théorèmes nouveaux

Comptés dans les sources : 174 théorèmes sous `Ern/ControlFlow`.

| Ensemble d'axiomes | Nombre | Lesquels |
|---|---|---|
| inclus dans `{propext, Quot.sound}` | 122 | tous les énoncés génériques sur l'interface D1, et tous les lemmes sur les définitions de référence |
| `{propext, Classical.choice, Quot.sound}` | 52 | ceux dont l'énoncé ou la preuve mentionne l'instance `refInterface` |

Aucun autre axiome (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` : absents).

### Provenance de `Classical.choice`

`#print axioms` ne donne pas l'origine. Elle est établie par un parcours de l'environnement : pour
chaque constante nouvelle (1789, auxiliaires compris), les constantes que son type et sa valeur
utilisent directement et dont les axiomes contiennent `Classical.choice` sont classées par module.

| Origine directe | Nombre | Détail |
|---|---|---|
| constante hors `Ern` (noyau Lean) | **0** | aucune preuve nouvelle n'introduit l'axiome |
| constante de référence | 8, utilisées par 2 théorèmes nouveaux | tableau suivant |
| constante nouvelle | le reste | héritage par `refInterface` |

| Théorème nouveau | Constantes de référence portant l'axiome qu'il utilise directement |
|---|---|
| `refClasses` | `requests_have_outcome`, `acquire_classes`, `newMutex_outcomes`, `unlock_outcomes`, `resetLock_outcomes` |
| `witness_w11` | `Events.Graph.instDecidableEventConsistent`, `Events.instDecidableRelFinRfToGraph`, `Events.instDecidableRelFinMoToGraph` |

`refClasses` suit la règle de provenance : il applique aux théorèmes de référence des lemmes
nouveaux sans `Classical.choice` (`exactlyOne_of_outcome`, `exactlyOne_of_pre`,
`exactlyOne_of_guarded`, et les exclusions `opStepC_excl`, `issueStepC_excl`, `resetStepC_excl`,
`casStep_excl`). Il est le champ `classes` de `refInterface` ; les 50 autres théorèmes héritent par
cette constante.

`witness_w11` : la séparation n'est pas praticable. Les trois constantes sont les instances de
décision de la référence pour `EventConsistent`, `rf` et `mo` d'un `ListGraph` ; le témoin les
utilise par `decide`, comme les témoins de référence (`witness_w7`).

Le parcours a trouvé deux défauts pendant le travail, corrigés : un `omega` sur une équivalence
(`kstep_ctxInv`) et une appartenance à une liste de `Fin` décidée par `decide` (`witness_w11`).

Les 52 théorèmes : `refClasses`, `refInterface_regular`, `refInterface_stepFunctional`,
`namedStates_zero`, `proj_lrun`, `proj_named`, `ctxInv_init`, `ctxInv_afterOk`, `kstep_ctxInv`,
`preExec_ctxInv`, `kstep_other_ref`, `pendingReject_iff_exists`, `fail_step_live`,
`trapped_stays`, `trap_terminal`, `fail_step_ref`, `pendingReject_of`, `legalWait_of`,
`preExec_of_ok`, `plain_no_fail`, `SoundAll.priorWrite`, `soundAll_a`, `soundPriorWrite_c`,
`W10.a6_ctl`, `W10.a7_lt`, `W10.a7_ge`, `W10.stageA_step`, `W10.stageA_no_reject`, `W10.thr_one`,
`W10.thr_two`, `W10.invC_step`, `W10.invC_no_reject`, et les 20 témoins `witness_*`.

### Script de provenance

Le script n'est pas commité (tout fichier `.lean` sous `formal/` entre dans la cible de build). Il
se lance par `lake env lean` depuis `formal/`. Sortie à la tête : `new constants: 1789; with
Classical.choice: 275`, `violations: 0`, puis les huit origines du tableau ci-dessus.

```lean
import Lean
import Ern
open Lean Elab Command in
elab "#prov" : command => do
  let env ← getEnv
  let modOf (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!
  let mut cache : Std.HashMap Name Bool := {}
  let mut viol : Array String := #[]
  let mut origins : Std.HashMap Name (Array Name) := {}
  let mut nNew := 0
  let mut nChoice := 0
  for (n, ci) in env.constants.toList do
    match modOf n with
    | none => pure ()
    | some m =>
      if (`Ern.ControlFlow).isPrefixOf m then
        nNew := nNew + 1
        let axs ← liftCoreM <| collectAxioms n
        if axs.contains ``Classical.choice then nChoice := nChoice + 1
        let val? : Option Expr := match ci with
          | .thmInfo t => some t.value
          | .defnInfo d => some d.value
          | .opaqueInfo o => some o.value
          | _ => none
        let used := ci.type.getUsedConstants ++ (match val? with | some v => v.getUsedConstants | none => #[])
        for u in used do
          let hasC ← match cache[u]? with
            | some b => pure b
            | none => do
              let a ← liftCoreM <| collectAxioms u
              pure (a.contains ``Classical.choice)
          cache := cache.insert u hasC
          if hasC then
            match modOf u with
            | some mu =>
              if (`Ern.ControlFlow).isPrefixOf mu then pure ()
              else if (`Ern).isPrefixOf mu then
                origins := origins.insert u ((origins.getD u #[]).push n)
              else viol := viol.push s!"{n} uses {u} ({mu})"
            | none => viol := viol.push s!"{n} uses {u} (no module)"
  IO.println s!"new constants: {nNew}; with Classical.choice: {nChoice}"
  IO.println s!"violations: {viol.size}"
  for v in viol do IO.println v
  IO.println "reference origins of Classical.choice (reference constant <- new constants using it directly):"
  for (u, ns) in origins.toList do
    let parents := (ns.toList.map fun n => if n.isInternal then n.getPrefix else n).eraseDups
    IO.println s!"  {u} <- {parents}"
#prov
```

## 3. Définitions D1 à D8 et décisions de représentation

Toutes les décisions ci-dessous sont des choix de représentation au sens d'`AGENTS.md` (« Source of
truth », dernier point), sauf celles signalées au §7.

### D1 — `OpInterface` (`Interface.lean`)

| Élément | Représentation | Raison |
|---|---|---|
| Observations | famille `Obs : Req → Type`, et non un seul type | une requête sans observation a le type `Unit` : aucune observation mal formée à classer |
| Classes | `fail`, `reject`, `notEnabled` sur (requête, contexte, observation, état) | comme demandé |
| Hypothèse | champ `classes : ExactlyOne4 …` | comme demandé |
| Requêtes structurelles | `kind : Req → ReqKind`, `exitReq`, `finishReq`, avec `exit_kind`, `finish_kind` | l'entrée et la création ont des arguments ; la sortie et la fin n'en ont pas |
| Identité créée | `newCtx : State → Nat` | fonction de l'état avant le pas, comme `Creates` |
| Valeur liée | `obsVal : (r : Req) → Obs r → Nat` | l'environnement ne porte que des `Nat` |

`OpInterface.Regular` est une structure séparée (problème P1). Elle n'est prise en hypothèse que
par `blocked_of_no_kstep`, `noStepOf_iff`, `legalWait_not_pendingReject` et `noStep_cases`.
`exitFails_counterexample` montre qu'elle est nécessaire.

### D2 — `refInterface` (`Reference.lean`)

- `RefReq` : une `Label` sans contexte ni observation, 16 constructeurs. `RefObs` vaut `Nat` pour
  `readShared`, `CasBranch` pour `cas`, `Unit` sinon.
- `refFail` est l'issue `.fail` de la relation de l'opération. `refFail_iff` prouve que seuls
  `alloc` et `issue` l'ont.
- `refReject` et `refNotEnabled` sont pris de leurs clauses ; aucune classe n'est définie comme le
  complément des autres.
- `refInterface` est un `abbrev` : les réécritures voient à travers l'instance.
- `obsVal` d'un `cas` est la valeur observée, sur les deux branches. La branche elle-même n'est pas
  liable à une variable (limite, §9).

### D3 — `RealParams` (`Interface.lean`)

Structure à trois champs : `fallible`, `avail`, et la preuve `fallible_kind` que les requêtes
faillibles sont d'entrée de frame ou de création. Classes `RealParams.Ok` et `RealParams.Fail`.
La décidabilité des deux paramètres n'est demandée que par `RealParams.classes` et par les énoncés
qui en dépendent.

### D4 — `Prog`, `Handler` (`Syntax.lean`)

- Inductifs mutuels. Requêtes, conditions et valeurs écrites sont des fonctions de l'environnement.
- **Règle de forme 1, par construction** : la requête d'une `op` a le type
  `ReqOf I .plain = { r // I.kind r = .plain }`.
- **Règle de forme 2, par prédicat porté en hypothèse** : `Prog.wf` sur les programmes,
  `Thread.scoped` sur les états de contrôle, `Config.Scoped` sur les configurations. Préservé par
  tout pas (`kstep_scoped`, `run_scoped`, `init_scoped`). Hypothèse de `head_status`,
  `noStepOf_iff` et `noStep_cases`.
- Boucle : `loop body`, avec les transferts `xfer .brk` et `xfer .next`. Frontière nommée :
  `block n body` et `xfer (.named n)`.
- **La charge d'un transfert est omise** : aucune construction du jalon ne l'utilise.
- `wval`, la valeur écrite gardée à côté du pas, n'existe que pour F-priorWrite.

### D5, D6 — `Thread`, `Config`, `KStep` (`Machine.lean`)

- État de contrôle : `focus` (`run p`, `ret`, `xfer t`), une pile de continuations `kont`,
  l'environnement, le drapeau `trapped`. Le transfert en cours est le `focus` `xfer t`.
- Un contexte en `trap` **garde son reste de programme** : l'énoncé 9 compte ses `frame` ouverts.
- Un contexte fini **garde un état de contrôle** : `focus = ret`, `kont = []`.
- `Thread.head` est une fonction totale : construction de contrôle, requête, fini, `trap`, ou
  transfert non résolu (exclu par la règle de forme 2).
- Les contextes sont une liste d'association, finie par construction. `SomeTrapped` est donc
  décidable, et `noStep_cases` vaut pour toute configuration, sans hypothèse d'atteignabilité.
- Le contexte créé commence avec un environnement vide : aucune capture n'est modélisée.
- `KStep` a trois constructeurs. La prémisse du pas d'opération est la classe `ok` de D3, pas
  l'existence d'un pas de l'interface.

### D7 — `TrapPolicy` (`Policy.lean`)

Un type à deux valeurs, `globalStop` et `localStop`, et une garde `TrapPolicy.Halts` au-dessus de
la relation noyau : `Step P pol cfg l cfg' := ¬ pol.Halts cfg ∧ KStep P cfg l cfg'`.

Pourquoi cette forme :

- le noyau commun est défini une fois (`KStep`) et ne lit pas la politique ;
- une propriété indépendante de la politique s'énonce sur `KStep` ou pour tout `pol` ;
- une propriété qui exige une politique nomme sa valeur dans l'énoncé ;
- l'état de `trap` est le drapeau `trapped` de l'état de contrôle ; `SC`, C7 et C8 ne sont pas
  touchés.

### D8 — statuts, comportements, exécutions (`Status.lean`, `Behavior.lean`, `RefExec.lean`)

- `Fronts`, `Finished`, `Trapped`, `PendingReject`, `LegalWait`. Les deux derniers quantifient sur
  toute observation (problème P4).
- `NoStep` (sans pas), `TrapPolicy.Halts` (arrêt global), `Deadlock` (interblocage).
- `Behavior` a les quatre comportements de `DESIGN.md`. `Exhibits` prend la condition de
  terminaison en paramètre ; `InitialFinished` et `AllFinished` sont exposés sans choix. Aucune
  règle ne produit `ub` (`not_exhibits_ub`).
- `PreExec`, `projLabels`, `namedStates`, `IsExecution`.

### Outil des témoins (`Exec.lean`, `RefExecutor.lean`)

Un exécuteur ordonnancé : une liste de coups (contexte, observation) est le carburant ; un coup
impossible ne rend rien. `IExec.run_sound` prouve que tout résultat est un `Run`. Il ne décide
jamais l'absence de pas : ces faits viennent des énoncés de `Status.lean`.

## 4. Énoncés 1 à 14

| N° | Statut | Théorèmes | Fragment |
|---|---|---|---|
| 1 | prouvé | `kstep_ctl_state` | toute interface, tous paramètres ; ne lit pas la politique |
| 2 | prouvé | `proj_lrun`, `proj_named` | tout `Run` de l'instance de référence, tous paramètres, toute politique |
| 3 | prouvé | `RealParams.classes`, `refClasses` | toute interface, paramètres décidables ; instance : tout état |
| 4 | prouvé | `RealParams.reject_not_ok_fail`, `reject_no_step` | toute interface, tous paramètres |
| 5 | prouvé, seconde phrase précisée | `legalWait_no_step`, `kstep_other`, `kstep_other_ref` ; contre-exemple `staleIdentity_counterexample` | voir ci-dessous |
| 6 | prouvé | `kstep_fail_state`, `kstep_changes_isOp` | toute interface |
| 7 | prouvé, seconde phrase précisée | `head_status`, `noStepOf_iff` ; contre-exemple `exitFails_counterexample` | voir ci-dessous |
| 8 | prouvé, égalité stricte | `kstep_det`, `kstep_same_req`, `lstep_det`, `refInterface_stepFunctional` | voir ci-dessous |
| 9 | prouvé | `preExec_ctxInv`, `kstep_ctxInv`, `lstep_stk` | pré-exécutions de l'instance de référence, toute politique |
| 10 | prouvé | `trap_passage`, `trapped_no_step`, `trapped_stays`, `trap_terminal` | les deux politiques |
| 11 | prouvé | `globalStop_no_step`, `localStop_step_iff`, `run_no_create`, `policies_agree_no_create` | toute interface |
| 12 | établi par témoin | `witness_w11` | une pré-exécution |
| 13 | prouvé sous forme précisée | `noStep_cases` ; contre-exemples `exitFails_counterexample`, `witness_w8_overlap` | voir ci-dessous |
| 14 | prouvé | `fail_step_origin`, `fail_step_ref`, `refFail_iff` | toute interface ; instance de référence |

### Énoncé 5

- Première phrase : `legalWait_no_step`, sur `KStep`, donc pour les deux politiques.
- Seconde phrase : `kstep_other` porte une prémisse. Si le pas crée un contexte, l'identité que
  l'interface lui donne n'est pas celle du contexte considéré. D1 ne dit rien de la fraîcheur.
- Sans la prémisse, l'énoncé est faux : `staleIdentity_counterexample`.
- Sur l'instance de référence, `kstep_other_ref` n'a pas cette prémisse : elle vient de l'énoncé 9
  (`CtxInv`), donc vaut dans toute configuration d'une pré-exécution.

### Énoncé 7

- Première phrase : `head_status`, pour tout état de contrôle qui satisfait la règle de forme 2,
  et `RealParams.classes` pour les quatre classes à observation fixée.
- Seconde phrase : `noStepOf_iff`, sous `OpInterface.Regular`, règle de forme 2, paramètres
  décidables. L'instance de référence satisfait `Regular` (`refInterface_regular`).
- Sans `Regular`, l'énoncé est faux : `exitFails_counterexample`.
- Sans la règle de forme 2, un transfert sans frontière n'a aucun des quatre statuts :
  `witness_w6_scope`.

### Énoncé 8

`kstep_det` : à configuration, contexte et observation fixés (`l₁.ctx = l₂.ctx` et
`l₁.reqObs = l₂.reqObs`), même étiquette et même successeur, **avec l'égalité stricte**, sous
l'hypothèse que le pas réussi de l'interface est fonctionnel (`OpInterface.StepFunctional`).
L'instance de référence la satisfait (`lstep_det`, `refInterface_stepFunctional`).

Sources de non-déterminisme :

| Source | Statut |
|---|---|
| Choix du contexte qui avance | entrelacement ; non contraint |
| Valeur de l'observation | non contrainte par le pas (C37, C39) |
| Relation de pas de l'interface | non fonctionnelle en général ; fonctionnelle dans l'instance de référence |
| Disponibilité de réalisation | paramètre, fixé par l'énoncé |
| Identités fraîches | **aucune** : `|C|`, `nF`, `|A|`, `|P|` sont déterminés par l'état |

Aucun renommage n'est nécessaire. Ce résultat porte sur la machine de référence, qui choisit ses
identités ; il ne dit rien d'une élaboration (B1.1.1).

### Énoncé 13

`noStep_cases` : sous `Regular`, `Config.Scoped` et paramètres décidables, une configuration sans
pas est dans exactement une de ces situations : `pol.Halts cfg` ; non arrêtée avec un
`PendingReject` ; `Deadlock` ; non arrêtée avec `AllEnded`.

La quatrième situation porte « hors arrêt global ». Lue sans, elle recouvre la première :
`witness_w8_overlap` exhibe une configuration à la fois arrêtée par la politique `globalStop` et
dont tous les contextes sont finis ou en `trap`.

Les hypothèses de `noStep_cases` sont réunies sur un cas concret : `witness_w9_situations`
l'applique à la configuration finale de W9 sous `localStop`, qui tombe dans la troisième situation
et dans aucune autre.

## 5. Témoins W1 à W11

Tous dans `WitnessOutcomes.lean`, sauf mention. Les verdicts attendus viennent des clauses citées.

| N° | Théorème | Verdict attendu (source) | Obtenu | Jumeau |
|---|---|---|---|---|
| W1 | `witness_w1` | `reject`, ni attente ni fin (Spec 1 §63 effet, §66.1) | `PendingReject`, non `LegalWait`, non `Finished`, `NoStep` | `witness_w1_twin` : `read(y)` avance |
| W2 | `witness_w2` | attente légale ; `ok` ; `reject` (C8) | `LegalWait` ; pas pris, créateur fini ; `PendingReject` | les trois cas |
| W3 | `witness_w3` | attente légale (C16.2) | `LegalWait 0` | mutex libre : pas pris (C16.3) |
| W4 | `witness_w4` | `reject`, aucun pas d'échec (Spec 1 §72 ; B1.3.5) | `PendingReject`, `NoStep` | légal indisponible : `[fail, ctl]`, pile `[0]` ; disponible : `[op, ctl, op]` |
| W5 | `witness_w5` | `fail`, état inchangé, source `Moved` (Spec 1 §58, §71 ; B1.3.6) | pas d'échec ; `I 0 = moved`, `I 1 = init`, 3 places | satisfiable : 4 places |
| W6 | `witness_w6`, `witness_w6_scope` | `reject` avec transfert en cours (Spec 1 §73) | devant `exit`, `xfer? = named 0`, `PendingReject`, `NoStep` | sortie légale ; variante avec un pas du contexte 1 entre l'émission et la sortie |
| W7 | `witness_w7` | pas réussi, état inchangé, pas une attente (C39) | un pas d'opération ; `cas_failure_case` ; fini | branche de succès |
| W8 | `witness_w8` | même configuration terminale, ni `exit` ni `terminate` (B1.2.8) | même `Run` sous les deux politiques ; `Trapped`, pile `[1, 0]`, `NoStep` | `witness_w8_twin` |
| W9 | `witness_w9_local`, `witness_w9_global`, `witness_w9_situations` (`WitnessParallel.lean`) | locale : attente légale, interblocage ; globale : arrêt global, pas un interblocage (C7, C8 ; B1.2.8, B1.3.9) | conformes, ci-dessous | `witness_w9_twin` |
| W10 | `LocalSoundness.lean` | voir H3 | voir H3 | voir H3 |
| W11 | `witness_w11` (`WitnessGraphs.lean`) | deux graphes ; un événement d'aucun pas (C26, C34) | conforme, ci-dessous | — |

### W9, avec deux enfants

Un parent, deux contextes créés chacun avec une autorité `Modify` sur une feuille du tampon, les
deux `join`, puis une écriture du tampon par le parent. Le contexte 2 passe en `trap` par un
échec de réalisation de son `enterFrame`.

| Politique | Obtenu |
|---|---|
| `localStop` | le contexte 1 termine ; le parent prend son premier `join` et attend légalement le second ; le contexte 2 est en `trap` et reste `live` dans `SC` ; `Deadlock` ; non arrêté par la politique |
| `globalStop` | arrêté par la politique ; `NoStep` ; pas un `Deadlock`, bien que le parent attende légalement et que le contexte 1 soit devant une requête |
| jumeau, sans `trap` | les trois contextes finissent ; les deux `join` réussissent ; le parent écrit le tampon |

Sous `localStop`, le témoin établit aussi que l'autorité racine du tampon n'a plus de mode
effectif sur la feuille du contexte 2 : son autorité `Modify` reste active (aucun nettoyage).

### W11

La pré-exécution de W3 où le contexte 1 a pris le mutex et où le contexte 0 attend. Deux graphes
de huit événements, tous deux `EventConsistent` avec passé causal fini, correspondent à sa
projection. Le huitième événement est une lecture atomique du contrôleur par le contexte 0 : il
n'est l'événement d'aucun pas ni un marqueur. Les graphes diffèrent par la source `rf` de cette
lecture (l'`acquire` du contexte 1, ou l'écriture de `newMutex`) et par la valeur lue.

## 6. Hypothèses H1 à H6

### H1 — tient

L'interface s'instancie sur `LStep`, `LRun` et les classes d'`Outcomes` sans modifier un module de
référence.

Lemmes de référence utilisés :

| Usage | Lemmes |
|---|---|
| Existence d'une classe | `requests_have_outcome`, `join_classes`, `acquire_classes`, `newMutex_outcomes`, `unlock_outcomes`, `resetLock_outcomes` |
| Inversion des pas | `Guarded.ok_iff`, `Guarded.reject_iff`, `issueStepC_ok`, `readShared_ok_eq`, `cas_ok_cases`, `cas_failure_case`, `lstep_join` |
| Cycle de vie | `lstep_live`, `dead_only_reject`, `lstep_life` |
| Listes de contextes | `ReparentAux.getElem?_modify'`, `exitEffC_C_get`, `termEffC_C_get`, `transfersEff_C`, `spawn_C` |
| Graphes | `corresponds_of_check`, `finitePast_fin` |

`acquire_reject_precedence` n'est pas utilisé : la précédence est déjà dans `AcquireReject` et
`acquire_classes`.

Lemmes ajoutés sur des définitions de référence, dans des fichiers nouveaux :

- `Reference.lean` : `guarded_excl`, `kernelStep_excl`, `viewStep_iff`, `opStepC_excl`,
  `opStepC_fail_alloc`, `issueStepC_excl`, `resetStepC_excl`, `casStep_excl`,
  `casStep_reject_branch`, `lstep_det`.
- `ReferenceFrames.lean` : `opStepC_C`, `enter_stk`, `exit_stk`, `lstep_stk`, `stk_append`,
  `live_iff_lifeOf`, `terminate_not_live`, `live_before`.

Ce qui manquait à la référence : l'exclusion mutuelle des issues hors `join` et `acquire`, la
fonctionnalité de `LStep` à étiquette fixée, et l'effet d'un pas sur la hauteur des piles.

### H2 — tient, à observation fixée

- `refClasses` donne exactement une classe pour toute requête, tout contexte, toute observation.
- Sur l'instance de référence, la classe `reject` ne dépend pas de l'observation : `refReject_obs`.
  Pour `cas`, les deux branches sont rejetées ensemble (`casStep_reject_branch`) : sous des ordres
  légaux, les préconditions de la branche de succès et de la branche d'échec coïncident.
- Conséquence de `refClasses`, non énoncée à part : la classe `ok` d'un `cas` ne dépend pas non
  plus de la branche. La branche est un choix libre du pas (C39).
- Écart de représentation : `WriteKind.rmw` porte une valeur observée dans l'étiquette d'un
  `writeShared`. D2 la laisse dans la requête, pas dans l'observation.

### H3 — soundness locale et valeurs atomiques

| Programme | Formulation | Attendu | Obtenu |
|---|---|---|---|
| (a) | F-all | tient, pour tout `v` | **prouvé** : `soundAll_a`, pour tout `v`, tous paramètres, toute politique |
| (b), `v = 5` | F-all et F-priorWrite | échouent | **témoin** : `witness_w10_b` |
| (c) | F-all | échoue | **témoin** : `witness_w10_c` (`join(9)` : `reject`) |
| (c) | F-priorWrite | tient | **prouvé** : `soundPriorWrite_c`, tous paramètres, toute politique |

Les deux preuves positives sont des invariants sur les configurations atteintes :

- (a) : neuf états de contrôle d'un seul contexte (`W10.StageA`), l'observation `x` restant
  quelconque. Le test `x < 2` porte sur un `Nat` : la lecture du tampon n'est demandée que pour
  `x = 0` ou `x = 1`.
- (c) : les états de contrôle des deux contextes et cinq états de l'interface (`W10.InvC`).
  L'écriture du parent et le `terminate` de l'enfant arrivent dans les deux ordres et donnent deux
  termes d'état distincts (`sWT`, `sTW`). `PriorWrite` force la lecture à observer l'identité
  écrite, donc `join(1)`, que l'exécution connaît.

Non-vacuité du domaine de (c) : `witness_w10_c_domain`. Les 36 entrelacements complets où la
lecture observe la valeur écrite sont des pré-exécutions qui satisfont `PriorWrite` et où les deux
contextes finissent.

**Formulation événementielle : ce qu'il faudrait.** Constat vérifié sur la référence :

- `Corresponds` (K1 à K4) lie le contexte, l'injectivité, `po` et les rôles de cycle de vie.
  `StepOrders` lie le genre et l'ordre mémoire. Aucun ne mentionne `valR`, `valW`, ni la valeur
  `observed` d'une étiquette.
- L'étiquette d'un `writeShared` ne porte pas la valeur écrite.

Ce n'est pas un défaut de la Spec 2 : la correspondance complète des accès est exportée
(`OB-C20`). Il faudrait donc :

1. une correspondance des valeurs : `valR` de l'événement d'un `readShared` est sa valeur
   observée ; `valW` de l'événement d'une écriture est la valeur écrite ;
2. la valeur écrite, que seule la couche de contrôle connaît (c'est le rôle de `wval`) ;
3. alors `RfWF` (C34.1) donne que la valeur observée est celle de la source `rf`.

F-priorWrite n'est ni plus forte ni plus faible que cette formulation (raisonnement, non
formalisé) :

- elle exclut une lecture dont la source `rf` est une écriture d'un autre contexte placée plus
  tard dans la trace, ce que C26 permet ;
- elle admet la lecture d'une écriture antérieure déjà recouverte dans le même contexte, ce que
  la cohérence (C34.4) interdit.

### H4 — tient

Les comportements terminaux n'ont touché aucune transition gelée. Le `trap` est un drapeau de
l'état de contrôle ; « fini » est un état de contrôle ; `Outcome3` n'a reçu aucun constructeur ;
`Life` a toujours deux valeurs.

### H5 — tient

`preExec_ctxInv` est prouvé sans modèle de portée : `frame` n'est ni un bloc ni un appel.

### H6 — politique de `trap`

| Propriété | Théorème | Politique |
|---|---|---|
| Le passage en `trap` laisse l'état inchangé | `trap_passage` | indépendante |
| Un contexte en `trap` n'a plus de pas | `trapped_no_step` | indépendante |
| Son cycle de vie dans `SC` ne change plus | `trapped_stays` | indépendante |
| Aucun `join` qui le vise n'est `ok` | `trap_terminal` | indépendante |
| Ses `frame` ouverts restent ouverts | `preExec_ctxInv`, W8 | indépendante |
| Statut d'un contexte ; sans pas ; quatre situations | `head_status`, `noStepOf_iff`, `noStep_cases` | indépendante (pour tout `pol`) |
| Mêmes pas sans création de contexte | `run_no_create` | indépendante |
| Aucun pas dès qu'un contexte est en `trap` | `globalStop_no_step` | **exige `globalStop`** |
| W9 : arrêt global, pas un interblocage | `witness_w9_global` | **exige `globalStop`** |
| Les autres contextes gardent les pas du noyau | `localStop_step_iff` | **exige `localStop`** |
| W9 : le parent en interblocage | `witness_w9_local` | **exige `localStop`** |

**Incompatibilité avec une règle gelée : aucune trouvée**, pour aucune des deux politiques.

Deux conséquences pour l'arbitrage, sans le trancher :

- Sous `localStop`, un `join` qui vise un contexte en `trap` n'est jamais activable (C8), et les
  autorités que ce contexte détient restent actives. Dans W9, le parent ne retrouve jamais son
  droit `Modify` sur la feuille de l'enfant. C'est conforme à C16 (« non-enablement can persist
  indefinitely ») et à Spec 1 §7 (pas de garantie contre l'interblocage).
- Non formalisé : `DESIGN.md` (« Unsafe contracts ») permet à une région unsafe un écart
  temporaire à la relation entre les modèles. Sous `localStop`, un `trap` dans une telle région
  laisse l'écart en place pendant que les autres contextes continuent. Sous `globalStop`, plus
  rien ne l'observe.

## 7. Problèmes trouvés

### P1 — D1 ne suffit pas aux énoncés 7 (seconde phrase) et 13

Passage : B1.1.5, B1.3.5 ; D6 du brief (« `fail` : le traitement d'échec de la construction
s'applique »).

Trois conditions manquent. Elles sont dans `OpInterface.Regular` :

| Condition | Pourquoi |
|---|---|
| `exit_noFail`, `finish_noFail` | `frame` n'a de traitement d'échec que pour son entrée, et un contexte créé n'en a pas pour sa fin |
| `notEnabled_obs` | l'activabilité est déterminée par l'état (B1.1.7), mais D1 donne l'observation à la classe |
| `obsInhabited` | une requête sans observation possible n'a aucun pas |

Exemple, construit en Lean : l'interface `exitFails`, où la sortie de frame est de classe `fail`.
Un contexte devant cette sortie n'a aucun pas, et n'est ni fini, ni en `trap`, ni devant un
`reject`, ni en attente légale ; sa configuration n'est dans aucune des quatre situations de
l'énoncé 13 (`exitFails_counterexample`).

Le contre-exemple porte sur `exit_noFail`. La nécessité de `notEnabled_obs` et d'`obsInhabited`
n'a pas de contre-exemple : la preuve de `noStepOf_iff` les utilise, rien de plus n'est établi.

L'instance de référence satisfait les trois conditions (`refInterface_regular`).

### P2 — énoncé 13 : les situations 1 et 4 se recouvrent

Passage : énoncé 13 du brief, quatrième situation, « tous les contextes finis ou en trap, sans
attente », sans « hors arrêt global ».

Exemple : W8 sous `globalStop`. Le seul contexte est en `trap` : la configuration est en arrêt
global et tous ses contextes sont finis ou en `trap` (`witness_w8_overlap`).

### P3 — énoncé 5 : la fraîcheur de l'identité créée n'est pas dans D1

Passage : D1 du brief (« création de contexte avec l'identité du contexte créé »).

Exemple, construit en Lean : l'interface `staleIdentity`, dont `newCtx` rend toujours 0. Le pas
de création du contexte 1 remplace l'état de contrôle du contexte 0
(`staleIdentity_counterexample`). C4.2 demande des identités fraîches ; sur la référence, la
fraîcheur découle de l'énoncé 9.

### P4 — une classe est fixée à observation fixée, les statuts de D8 n'ont pas d'observation

Passage : B1.2.4 (« lorsque les paramètres nécessaires sont fixés ») ; B1.2.5.

`PendingReject` et `LegalWait` quantifient sur **toute** observation. Dans une interface où une
requête serait `reject` pour une observation et `ok` pour une autre, le contexte a un pas : il
n'est pas `PendingReject`, alors qu'une observation illégale existe. B1.2.5 ne dit pas laquelle
des deux lectures compte pour la soundness locale.

Sur l'instance de référence les deux lectures coïncident : `pendingReject_iff_exists`, par
`refReject_obs`.

### P5 — B1.3.5 : le schéma rapproche deux notions

Passage : B1.3.5, « Indisponible : non-activation ou échec défini, selon le contrat ».

Dans D3, une réalisation indisponible donne toujours `fail`, jamais une non-activation. Le
schéma laisse ouvert qu'un contrat fasse de l'indisponibilité une attente. Signalé, non tranché.

### Specs gelées

Aucun problème trouvé dans les passages lus.

## 8. Décisions de conception proposées et non prises

1. **Ajouter à B1.1.5** les conditions de P1 et la fraîcheur de P3, ou donner un traitement
   d'échec à la sortie de frame et à la fin de contexte.
2. **Préciser B1.2.5** : la soundness locale porte-t-elle sur une requête illégale pour une
   observation, ou pour toutes (P4) ?
3. **Récrire la quatrième situation** de l'énoncé 13 avec « hors arrêt global » (P2).
4. **Correspondance des valeurs** pour la formulation événementielle de H3 : c'est la partie
   « valeurs » d'`OB-C20`, et elle demande que la valeur écrite soit disponible à côté du pas.
5. **Environnement du contexte créé** : vide ici ; les captures relèvent de B4 et B5.
6. **Comportement `trap` du programme sous `localStop`** : `Exhibits.trap` dit seulement qu'une
   configuration avec un contexte en `trap` est atteinte.

Ce que `formal/DESIGN.md` ne règle pas pour le contrôle :

- la forme de l'état de contrôle (machine à continuations ici, ou sémantique structurelle) ;
- la manière de porter un paramètre ouvert comme B1-D01 dans les théorèmes des jalons suivants ;
- la convention axiomatique quand une instance porte un champ dont la preuve est classique :
  tout énoncé sur l'instance hérite de l'axiome, même si sa propre preuve est constructive ;
- si un exécuteur ordonnancé pour témoins relève de « Interpreters for tests » : il est traité
  comme tel ici (liste de coups comme carburant, correction prouvée).

## 9. Ce que le jalon ne représente pas

- **Correspondance physique du `trap`** : « aucune continuation ordinaire n'est exposée » (B1.2.8)
  n'a pas de contrepartie ; seul l'état abstrait est traité.
- **Instance concrète et classe `ub`** : non construites. D1 n'a pas de classe `ub`. Le rapport
  ne conclut pas que l'interface suffit à cette instance.
- **Événements des tentatives** : au-delà de l'unique lecture de W11, rien.
- **Formulation événementielle de H3** : non construite.
- **Jugement d'acceptation, soundness, élaboration, expressions, blocs, `defer`, invocation,
  magasin de valeurs, contextes externes** : hors périmètre.
- **Branche d'un `cas`** : non liable à une variable ; seule la valeur observée l'est.
- **Exécuteur des témoins** : il ne couvre ni `spawnVal`, ni `deriveSync`, `unlock`, `resetLock`,
  `newArena`, `issue`, `reset`, ni le `fail` d'`issue`. Les énoncés généraux les couvrent ; aucun
  témoin ne les exerce. Parmi les requêtes de l'énoncé 14, seuls `alloc` (W5, W8) et `enter`
  (W4, W9) ont un témoin de pas d'échec.
- **Nécessité de `notEnabled_obs` et d'`obsInhabited`** (P1) : sans contre-exemple.

## 10. Modules

Sous `formal/Ern/ControlFlow/`, 19 fichiers, 5 999 lignes.

| Fichier | Contenu |
|---|---|
| `Interface.lean` | D1, D3, énoncés 3 (générique) et 4 |
| `Reference.lean` | D2, exclusions, `refClasses`, `lstep_det` |
| `ReferenceFrames.lean` | `lstep_stk` et lemmes de cycle de vie |
| `Syntax.lean` | D4 |
| `Machine.lean` | D5, D6 |
| `Policy.lean` | D7, `Run` |
| `Steps.lean` | énoncés 1, 4, 5, 6, 8, 14 |
| `Scope.lean` | règle de forme 2 le long des pas |
| `Status.lean` | D8 (statuts), énoncés 7, 10, 11, 13 |
| `Behavior.lean` | D8 (comportements), `okStep_shape` |
| `RefExec.lean` | D8 (pré-exécutions, exécutions), énoncés 2, 9, 10, 14 |
| `Exec.lean`, `RefExecutor.lean` | exécuteur des témoins |
| `WitnessBase.lean` | matériel commun |
| `WitnessOutcomes.lean` | W1 à W8 |
| `WitnessParallel.lean` | W9 |
| `LocalSoundness.lean` | H3, W10 |
| `WitnessGraphs.lean` | énoncé 12, W11 |
| `Counterexamples.lean` | contre-exemples de P1 et P3 |

## Annexe A — Énoncés Lean

Cette annexe reproduit les définitions et les énoncés de la branche, pour qu'ils soient contrôlés
eux-mêmes. Elle ne résume pas, ne reformule pas et ne corrige pas. Les sections 1 à 10 ne sont pas
modifiées ; aucun fichier `.lean` n'est créé, modifié ou supprimé.

Forme des entrées :

- **Définition** : le fichier, les lignes, puis la déclaration entière, docstring comprise, copiée
  du fichier source.
- **Énoncé** : le fichier et les lignes ; le texte source, de la docstring jusqu'au `:=` ou au
  `where` qui ouvre la preuve, preuve exclue ; puis la signature élaborée, sortie de `#check @nom`.
- Les noms sont donnés sans le préfixe `Ern.ControlFlow`. Les numéros de ligne sont ceux des
  fichiers à la tête donnée en A.1.

Les sorties de `#check` viennent d'un fichier temporaire, hors dépôt, lancé par `lake env lean`
depuis `formal/`. Il commence par :

```lean
import Ern

namespace Ern.ControlFlow
open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events
```

Il contient ensuite une commande `#check @Ern.ControlFlow.<nom>` par énoncé, précédée d'une ligne
de repère (`#eval IO.println`) retirée des sorties, et se termine par `end Ern.ControlFlow`. Les
noms qu'affichent les sorties sont donc abrégés relativement à cet espace de noms et à ces `open`,
qui sont la réunion de ceux des fichiers sources. La largeur d'affichage est celle par défaut.

Les lignes, la coupe de chaque énoncé et les fermetures de A.2 sont calculées par un script Lean
temporaire, hors dépôt, sur l'environnement de `import Ern` : plages de déclaration, position de la
preuve dans l'arbre de syntaxe, constantes utilisées par le terme élaboré.

### A.1 État de la branche

Sorties prises à la racine du dépôt, avant de modifier ce rapport.

| Élément | Commande | Sortie |
|---|---|---|
| Tête | `git rev-parse HEAD` | `1da52411d8128c970d4bccd6030ec91fbb0383f2` |
| Commits depuis `9cc731c0ce9666904e888d265b0bab341c6c0f7f` | `git rev-list --count 9cc731c0ce9666904e888d265b0bab341c6c0f7f..HEAD` | `16` |

`git status --short` : sortie vide.

`git diff --stat 9cc731c0ce9666904e888d265b0bab341c6c0f7f HEAD` :

```text
 formal/Ern.lean                             |  19 +
 formal/Ern/ControlFlow/Behavior.lean        | 159 +++++
 formal/Ern/ControlFlow/Counterexamples.lean | 169 ++++++
 formal/Ern/ControlFlow/Exec.lean            | 321 +++++++++++
 formal/Ern/ControlFlow/Interface.lean       | 161 ++++++
 formal/Ern/ControlFlow/LocalSoundness.lean  | 860 ++++++++++++++++++++++++++++
 formal/Ern/ControlFlow/Machine.lean         | 361 ++++++++++++
 formal/Ern/ControlFlow/Policy.lean          | 107 ++++
 formal/Ern/ControlFlow/RefExec.lean         | 516 +++++++++++++++++
 formal/Ern/ControlFlow/RefExecutor.lean     | 360 ++++++++++++
 formal/Ern/ControlFlow/Reference.lean       | 699 ++++++++++++++++++++++
 formal/Ern/ControlFlow/ReferenceFrames.lean | 267 +++++++++
 formal/Ern/ControlFlow/Scope.lean           | 180 ++++++
 formal/Ern/ControlFlow/Status.lean          | 536 +++++++++++++++++
 formal/Ern/ControlFlow/Steps.lean           | 233 ++++++++
 formal/Ern/ControlFlow/Syntax.lean          | 114 ++++
 formal/Ern/ControlFlow/WitnessBase.lean     | 113 ++++
 formal/Ern/ControlFlow/WitnessGraphs.lean   | 114 ++++
 formal/Ern/ControlFlow/WitnessOutcomes.lean | 533 +++++++++++++++++
 formal/Ern/ControlFlow/WitnessParallel.lean | 196 +++++++
 formal/reports/spec3-m1.md                  | 676 ++++++++++++++++++++++
 21 files changed, 6694 insertions(+)
```

`git diff --stat 9cc731c0ce9666904e888d265b0bab341c6c0f7f HEAD -- specs AGENTS.md CLAUDE.md formal/DESIGN.md formal/Ern/MemoryModel formal/Ern/ConcurrencyModel formal/Ern/Lib formal/Ern/Corpus` :
sortie vide.

### A.2 Définitions

Quatre parties : le contexte des fichiers (A.2.1) ; les 28 définitions demandées, dans l'ordre de
la demande (A.2.2) ; puis la fermeture, soit 143 définitions (A.2.3) et 6 énoncés (A.2.4).

Noms demandés qui n'existent pas sous la forme donnée :

| Demandé | Déclaration qui en tient lieu |
|---|---|
| `PendingReject` | `Config.PendingReject` |
| `LegalWait` | `Config.LegalWait` |
| `NoStep` | `Config.NoStep` |
| `Deadlock` | `Config.Deadlock` |
| le prédicat des écritures antérieures | `PriorWrite` ; ses composants `PriorWriteFrom`, `writesOf` et `readOf` sont en A.2.3 |

Tous les autres noms demandés, définitions et énoncés, existent sous la forme donnée dans l'espace
de noms `Ern.ControlFlow`.

#### A.2.1 Contexte des fichiers

Une déclaration copiée ne montre pas les commandes qui l'entourent. Voici, pour chaque fichier qui
porte une déclaration reproduite, ses commandes `set_option`, `namespace`, `section`, `end`,
`open`, `variable`, `deriving instance`, la ligne `omit … in`, et les bornes de ses blocs
`mutual`. Le nombre en tête de ligne est le numéro de ligne dans le fichier ; le reste de la ligne
est copié du fichier.

Une déclaration faite sous `namespace X` porte le nom `X.<nom>`. Une déclaration faite sous un
`variable` peut recevoir ces variables en tête de ses paramètres : pour un énoncé, la sortie de
`#check` les montre.

`formal/Ern/ControlFlow/Interface.lean` :

```text
  19  set_option autoImplicit false
  21  namespace Ern.ControlFlow
  89  namespace RealParams
  91  variable {I : OpInterface} (P : RealParams I)
 159  end RealParams
 161  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/Syntax.lean` :

```text
  27  set_option autoImplicit false
  29  namespace Ern.ControlFlow
  54  variable (I : OpInterface)
  59  mutual
  87  end
  89  variable {I}
  91  mutual
 112  end
 114  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/Machine.lean` :

```text
  23  set_option autoImplicit false
  25  namespace Ern.ControlFlow
  27  variable {I : OpInterface}
 361  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/Policy.lean` :

```text
  16  set_option autoImplicit false
  18  namespace Ern.ControlFlow
  20  variable {I : OpInterface}
 107  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/Steps.lean` :

```text
  21  set_option autoImplicit false
  23  namespace Ern.ControlFlow
  25  variable {I : OpInterface} {P : RealParams I}
 233  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/Status.lean` :

```text
  24  set_option autoImplicit false
  26  namespace Ern.ControlFlow
  28  variable {I : OpInterface} {P : RealParams I}
 178  section Regular
 180  variable [DecidablePred P.fallible] [∀ r c st, Decidable (P.avail r c st)]
 245  end Regular
 536  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/Exec.lean` :

```text
  15  set_option autoImplicit false
  17  namespace Ern.ControlFlow
  19  variable {I : OpInterface}
  37  section Run
  39  variable (X : IExec I) (P : RealParams I) [DecidablePred P.fallible]
  40    [∀ r c st, Decidable (P.avail r c st)]
 171  end Run
 321  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/Reference.lean` :

```text
  26  set_option autoImplicit false
  28  namespace Ern.ControlFlow
  30  open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
 699  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/ReferenceFrames.lean` :

```text
  17  set_option autoImplicit false
  19  namespace Ern.ControlFlow
  21  open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
 267  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/RefExec.lean` :

```text
  28  set_option autoImplicit false
  30  namespace Ern.ControlFlow
  32  open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
  34  variable {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)}
 516  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/RefExecutor.lean` :

```text
  17  set_option autoImplicit false
  19  namespace Ern.ControlFlow
  21  open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
  90  section Check
  92  variable (ks : KShared) (L : MutexLayout) [DecidablePred ks.toK.Pinned]
  93    [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)]
 310  omit [DecidablePred ks.toK.Pinned] in
 330  end Check
 360  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/WitnessBase.lean` :

```text
  14  set_option autoImplicit false
  16  namespace Ern.ControlFlow
  18  open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
  20  deriving instance DecidableEq for KernelOp
  21  deriving instance DecidableEq for RefReq
  23  variable {ks : KShared} {L : MutexLayout}
 113  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/WitnessOutcomes.lean` :

```text
  17  set_option autoImplicit false
  18  set_option maxRecDepth 100000
  20  namespace Ern.ControlFlow
  22  open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
  26  namespace W1
  42  end W1
  84  namespace W2
 108  end W2
 145  namespace W3
 165  end W3
 201  namespace W4
 220  end W4
 263  namespace W5
 287  end W5
 310  namespace W6
 340  end W6
 403  namespace W7
 420  end W7
 445  namespace W8
 473  end W8
 533  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/WitnessParallel.lean` :

```text
  12  set_option autoImplicit false
  13  set_option maxRecDepth 100000
  15  namespace Ern.ControlFlow
  17  open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
  19  namespace W9
  80  end W9
 196  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/LocalSoundness.lean` :

```text
  32  set_option autoImplicit false
  33  set_option maxRecDepth 100000
  35  namespace Ern.ControlFlow
  37  open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel
  39  variable {ks : KShared} {L : MutexLayout}
 108  namespace W10
 170  end W10
 224  namespace W10
 252  end W10
 313  namespace W10
 482  end W10
 526  namespace W10
 835  end W10
 860  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/WitnessGraphs.lean` :

```text
  19  set_option autoImplicit false
  20  set_option maxRecDepth 100000
  22  namespace Ern.ControlFlow
  24  open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events
  26  deriving instance DecidableEq for Label
  28  namespace W11
  63  end W11
 114  end Ern.ControlFlow
```

`formal/Ern/ControlFlow/Counterexamples.lean` :

```text
  19  set_option autoImplicit false
  21  namespace Ern.ControlFlow
 169  end Ern.ControlFlow
```

#### A.2.2 Définitions demandées

##### D1

###### `OpInterface`

`formal/Ern/ControlFlow/Interface.lean`, lignes 38 à 66.

```lean
/-- The operation interface (B1.1.5): the control constructs are defined over it, independently of
the representation of the operations.

* `step r c o st st'`: the request `r` of context `c`, with the observation `o` supplied to the
  step, succeeds from `st` to `st'`.
* `fail`, `reject`, `notEnabled`: the three other classes of a request (B1.2.4, B1.3.1, B1.3.4);
  none has a successor state.
* `kind`, `exitReq`, `finishReq`: the structural requests (B1.2.3). `newCtx st` is the identity
  the interface gives to a context created from `st`.
* `obsVal`: the resource-free value of an observation (B1.1.4), which a construct may bind.
* `classes`: for each request, context, observation and state, exactly one class applies
  (B1.2.4). -/
structure OpInterface where
  State : Type
  Req : Type
  Obs : Req → Type
  step : (r : Req) → Nat → Obs r → State → State → Prop
  fail : (r : Req) → Nat → Obs r → State → Prop
  reject : (r : Req) → Nat → Obs r → State → Prop
  notEnabled : (r : Req) → Nat → Obs r → State → Prop
  kind : Req → ReqKind
  exitReq : Req
  finishReq : Req
  newCtx : State → Nat
  obsVal : (r : Req) → Obs r → Nat
  classes : ∀ r c o st, ExactlyOne4 (∃ st', step r c o st st') (fail r c o st) (reject r c o st)
    (notEnabled r c o st)
  exit_kind : kind exitReq = .exit
  finish_kind : kind finishReq = .finish
```

###### `OpInterface.Regular`

`formal/Ern/ControlFlow/Interface.lean`, lignes 68 à 79.

```lean
/-- Conditions on an interface that B1.1.5 does not state and that the statements on the status of
a context need (B1.2.5, B1.3.9):

* every request has an observation to be supplied;
* enabledness is determined by the state, not by the observation (B1.1.7);
* frame exit and context end have no `fail` class (B1.3.4): no control construct has a failure
  handling for them. -/
structure OpInterface.Regular (I : OpInterface) : Prop where
  obsInhabited : ∀ r, Nonempty (I.Obs r)
  notEnabled_obs : ∀ r c o o' st, I.notEnabled r c o st → I.notEnabled r c o' st
  exit_noFail : ∀ c o st, ¬ I.fail I.exitReq c o st
  finish_noFail : ∀ c o st, ¬ I.fail I.finishReq c o st
```

###### `OpInterface.StepFunctional`

`formal/Ern/ControlFlow/Steps.lean`, lignes 149 à 152.

```lean
/-- The successful step of the interface is functional: one resulting state at a fixed request,
context, observation and state (B1.1.7). -/
def OpInterface.StepFunctional (I : OpInterface) : Prop :=
  ∀ r c (o : I.Obs r) st st₁ st₂, I.step r c o st st₁ → I.step r c o st st₂ → st₁ = st₂
```

###### `ExactlyOne4`

`formal/Ern/ControlFlow/Interface.lean`, lignes 23 à 25.

```lean
/-- Exactly one of four propositions holds (B1.2.4: exhaustive and disjoint classes). -/
def ExactlyOne4 (a b c d : Prop) : Prop :=
  (a ∧ ¬ b ∧ ¬ c ∧ ¬ d) ∨ (¬ a ∧ b ∧ ¬ c ∧ ¬ d) ∨ (¬ a ∧ ¬ b ∧ c ∧ ¬ d) ∨ (¬ a ∧ ¬ b ∧ ¬ c ∧ d)
```

###### `ReqKind`

`formal/Ern/ControlFlow/Interface.lean`, lignes 27 à 36. Constantes engendrées par cette déclaration et entrées dans la fermeture : `instDecidableEqReqKind`.

```lean
/-- The role of a request for the control layer (B1.1.3, B1.2.3): an ordinary request, or one of
the structural requests that only a control construct issues: frame entry, frame exit, context
creation, context end. -/
inductive ReqKind where
  | plain
  | enter
  | exit
  | create
  | finish
deriving DecidableEq, Repr
```

##### D3

###### `RealParams`

`formal/Ern/ControlFlow/Interface.lean`, lignes 81 à 87.

```lean
/-- The realization-failure parameters (B1.3.5), distinct from the interface: the requests whose
realization may fail, which are frame entries and context creations only, and the availability of
the realization, a parameter of the execution context. -/
structure RealParams (I : OpInterface) where
  fallible : I.Req → Prop
  avail : I.Req → Nat → I.State → Prop
  fallible_kind : ∀ r, fallible r → I.kind r = .enter ∨ I.kind r = .create
```

###### `RealParams.Ok`

`formal/Ern/ControlFlow/Interface.lean`, lignes 93 à 96.

```lean
/-- Class `ok` of a pending request in the control layer (B1.3.5): a successful step exists, and
the request is not realization-fallible or its realization is available. -/
def Ok (r : I.Req) (c : Nat) (o : I.Obs r) (st : I.State) : Prop :=
  (∃ st', I.step r c o st st') ∧ (¬ P.fallible r ∨ P.avail r c st)
```

###### `RealParams.Fail`

`formal/Ern/ControlFlow/Interface.lean`, lignes 98 à 102.

```lean
/-- Class `fail` of a pending request in the control layer (B1.3.4, B1.3.5): the `fail` of the
interface, or a successful step exists and the realization of a fallible request is
unavailable. -/
def Fail (r : I.Req) (c : Nat) (o : I.Obs r) (st : I.State) : Prop :=
  I.fail r c o st ∨ ((∃ st', I.step r c o st st') ∧ P.fallible r ∧ ¬ P.avail r c st)
```

##### D5, D6

###### `Thread`

`formal/Ern/ControlFlow/Machine.lean`, lignes 53 à 59.

```lean
/-- The control state of a context (B1.1.3). A trapped context keeps what remained to run
(B1.2.8: no frame exit, no cleanup). -/
structure Thread (I : OpInterface) where
  focus : Focus I
  kont : List (Kont I)
  env : Env
  trapped : Bool
```

###### `Thread.head`

`formal/Ern/ControlFlow/Machine.lean`, lignes 71 à 102.

```lean
/-- The head of a control state (B1.2.5). A transfer that reaches an entered `frame` is in front
of its exit request (B1.2.3). -/
def Thread.head (th : Thread I) : Head I :=
  if th.trapped then .trapped else
  match th.focus with
  | .run p =>
    match p with
    | .op req _ _ h => .req (req th.env).1 (some h)
    | .frame req h _ => .req (req th.env).1 (some h)
    | .spawn req h _ _ => .req (req th.env).1 (some h)
    | .skip => .ctl
    | .seq _ _ => .ctl
    | .ite _ _ _ => .ctl
    | .loop _ => .ctl
    | .xfer _ => .ctl
    | .block _ _ => .ctl
  | .ret =>
    match th.kont with
    | [] => .finished
    | .frame :: _ => .req I.exitReq none
    | .finish :: _ => .req I.finishReq none
    | .seq _ :: _ => .ctl
    | .loop _ :: _ => .ctl
    | .block _ :: _ => .ctl
  | .xfer _ =>
    match th.kont with
    | [] => .unresolved
    | .finish :: _ => .unresolved
    | .frame :: _ => .req I.exitReq none
    | .seq _ :: _ => .ctl
    | .loop _ :: _ => .ctl
    | .block _ :: _ => .ctl
```

###### `Config`

`formal/Ern/ControlFlow/Machine.lean`, lignes 208 à 211.

```lean
/-- A configuration (B1.1.3): the state of the interface and the control states, by context. -/
structure Config (I : OpInterface) where
  st : I.State
  threads : List (Nat × Thread I)
```

###### `KStep`

`formal/Ern/ControlFlow/Machine.lean`, lignes 306 à 328.

```lean
/-- The kernel step relation (B1.3.8), for the realization parameters `P` (B1.3.5).

* `ctl`: a control step of a context in front of a control construct.
* `op`: an operation step: the request is of class `ok` (a successful step of the interface, and
  the request is not realization-fallible or its realization is available).
* `fail`: a control step: the request is of class `fail`; the state is unchanged and the failure
  handling of the construct applies, continuation or trap (B1.3.4, B1.2.8).

A request of class `reject` or "legal and not enabled" has no step (B1.2.5, B1.3.1). A trapped
context has none (B1.2.8). -/
inductive KStep (P : RealParams I) : Config I → StepLabel I → Config I → Prop where
  | ctl {cfg cfg' : Config I} {c : Nat} {th : Thread I} :
      cfg.thr c = some th → th.head = .ctl → cfg' = cfg.setThr c th.ctlStep →
      KStep P cfg (.ctl c) cfg'
  | op {cfg cfg' : Config I} {c : Nat} {th : Thread I} {r : I.Req} {h : Option (Handler I)}
      {o : I.Obs r} {st' : I.State} {w : Nat} :
      cfg.thr c = some th → th.head = .req r h → I.step r c o cfg.st st' →
      (¬ P.fallible r ∨ P.avail r c cfg.st) → w = th.wval →
      cfg' = cfg.afterOk c th r o st' → KStep P cfg (.op c r o w) cfg'
  | fail {cfg cfg' : Config I} {c : Nat} {th : Thread I} {r : I.Req} {h : Handler I}
      {o : I.Obs r} :
      cfg.thr c = some th → th.head = .req r (some h) → P.Fail r c o cfg.st →
      cfg' = cfg.setThr c (th.failStep h) → KStep P cfg (.fail c r o) cfg'
```

##### D7

###### `TrapPolicy`

`formal/Ern/ControlFlow/Policy.lean`, lignes 22 à 27. Constantes engendrées par cette déclaration et entrées dans la fermeture : `instDecidableEqTrapPolicy`.

```lean
/-- The two readings of the scope of a trap that B1.2.8 leaves open: under `globalStop` no context
has a step once a context has trapped; under `localStop` only the trapped context has none. -/
inductive TrapPolicy where
  | globalStop
  | localStop
deriving DecidableEq, Repr
```

###### `TrapPolicy.Halts`

`formal/Ern/ControlFlow/Policy.lean`, lignes 33 à 36.

```lean
/-- The policy stops every context of the configuration: the reading `globalStop` with a trapped
context (B1.2.8). -/
def TrapPolicy.Halts (pol : TrapPolicy) (cfg : Config I) : Prop :=
  pol = .globalStop ∧ cfg.SomeTrapped
```

###### `Step`

`formal/Ern/ControlFlow/Policy.lean`, lignes 38 à 42.

```lean
/-- A step under a policy: a kernel step from a configuration that the policy does not stop
(B1.2.8). -/
def Step (P : RealParams I) (pol : TrapPolicy) (cfg : Config I) (l : StepLabel I)
    (cfg' : Config I) : Prop :=
  ¬ pol.Halts cfg ∧ KStep P cfg l cfg'
```

###### `Run`

`formal/Ern/ControlFlow/Policy.lean`, lignes 44 à 50.

```lean
/-- A run under a policy: a sequence of steps with its labels and the configurations it
reaches. -/
inductive Run (P : RealParams I) (pol : TrapPolicy) :
    Config I → List (StepLabel I × Config I) → Config I → Prop where
  | nil {cfg : Config I} : Run P pol cfg [] cfg
  | cons {cfg cfg₁ cfg₂ : Config I} {l : StepLabel I} {tr : List (StepLabel I × Config I)} :
      Step P pol cfg l cfg₁ → Run P pol cfg₁ tr cfg₂ → Run P pol cfg ((l, cfg₁) :: tr) cfg₂
```

##### D8

###### `Config.PendingReject`

Nom demandé : `PendingReject`. Ce nom n'existe pas sous cette forme ; la déclaration qui en tient lieu est `Config.PendingReject`.

`formal/Ern/ControlFlow/Status.lean`, lignes 44 à 47.

```lean
/-- The pending request of context `c` is of class `reject` (B1.2.5), whatever observation is
supplied: the context is neither waiting nor finished. -/
def Config.PendingReject (cfg : Config I) (c : Nat) : Prop :=
  ∃ r, cfg.Fronts c r ∧ ∀ o, I.reject r c o cfg.st
```

###### `Config.LegalWait`

Nom demandé : `LegalWait`. Ce nom n'existe pas sous cette forme ; la déclaration qui en tient lieu est `Config.LegalWait`.

`formal/Ern/ControlFlow/Status.lean`, lignes 49 à 52.

```lean
/-- Context `c` waits legally (B1.3.1): its pending request is legal and not enabled, whatever
observation is supplied. -/
def Config.LegalWait (cfg : Config I) (c : Nat) : Prop :=
  ∃ r, cfg.Fronts c r ∧ ∀ o, I.notEnabled r c o cfg.st
```

###### `Config.NoStep`

Nom demandé : `NoStep`. Ce nom n'existe pas sous cette forme ; la déclaration qui en tient lieu est `Config.NoStep`.

`formal/Ern/ControlFlow/Status.lean`, lignes 409 à 411.

```lean
/-- No step is possible under the policy (B1.3.9). -/
def Config.NoStep (P : RealParams I) (pol : TrapPolicy) (cfg : Config I) : Prop :=
  ∀ l cfg', ¬ Step P pol cfg l cfg'
```

###### `Config.Deadlock`

Nom demandé : `Deadlock`. Ce nom n'existe pas sous cette forme ; la déclaration qui en tient lieu est `Config.Deadlock`.

`formal/Ern/ControlFlow/Status.lean`, lignes 413 à 417.

```lean
/-- Deadlock (B1.3.9): no step, not stopped by the policy, no pending request of class `reject`,
and a context that waits legally. Under the reading `localStop` a trapped context does not exclude
it. It is neither a termination nor a further behavior. -/
def Config.Deadlock (P : RealParams I) (pol : TrapPolicy) (cfg : Config I) : Prop :=
  cfg.NoStep P pol ∧ ¬ pol.Halts cfg ∧ (∀ c, ¬ cfg.PendingReject c) ∧ ∃ c, cfg.LegalWait c
```

###### `PreExec`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 45 à 50.

```lean
/-- A pre-execution (B1.1.8): a run from the initial configuration of a program. -/
def PreExec (P : RealParams (refInterface ks L)) (pol : TrapPolicy) (statics : Statics)
    (p : Prog (refInterface ks L))
    (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L)))
    (cfg : Config (refInterface ks L)) : Prop :=
  Run P pol (refInit ks L statics p) tr cfg
```

###### `IsExecution`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 139 à 148.

```lean
/-- An execution (B1.1.8): the event graph `G` and the correspondence `K` of the projection of a
run from the state `st₀`. The graph is `EventConsistent` (C34) and has a finite causal past (C34),
and `Corresponds` relates the projection to it (C26–C28). The labels of the run carry no event,
and the graph is not a function of the run. -/
structure IsExecution {E U V S : Type} (st₀ : RefState)
    (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L)))
    (G : Events.Graph E Nat U V S) (K : StepEvents E) : Prop where
  consistent : G.EventConsistent
  finitePast : G.FiniteCausalPast
  corresponds : Corresponds G (namedStates st₀ tr) (projLabels tr) K
```

###### `CtxInv`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 160 à 166.

```lean
/-- The correspondence between control states and `S_C` (B1.1.3): the contexts that have a control
state are those of the context list; the entered `frame`s of a live context are the frames of its
local stack other than its initial frame. -/
structure CtxInv (cfg : Config (refInterface ks L)) : Prop where
  ctxs : ∀ c, (cfg.thr c).isSome = true ↔ c < cfg.st.1.C.length
  frames : ∀ c th, cfg.thr c = some th → cfg.st.1.Live c →
    openFrames th.kont + 1 = (cfg.st.1.stk c).length
```

##### H3

###### `SoundAll`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 87 à 91.

```lean
/-- Local soundness over all pre-executions (B1.1.9): no pre-execution of the program, whatever
the values of its atomic observations, reaches a pending request of class `reject`. -/
def SoundAll (P : RealParams (refInterface ks L)) (pol : TrapPolicy) (statics : Statics)
    (p : Prog (refInterface ks L)) : Prop :=
  ∀ tr cfg, PreExec P pol statics p tr cfg → ∀ c, ¬ cfg.PendingReject c
```

###### `SoundPriorWrite`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 93 à 98.

```lean
/-- Local soundness over the pre-executions satisfying `PriorWrite` (B1.1.9; an intermediate
device, neither equivalent to the formulation on executions nor sufficient for the soundness of
the concurrent model). -/
def SoundPriorWrite (P : RealParams (refInterface ks L)) (pol : TrapPolicy) (statics : Statics)
    (p : Prog (refInterface ks L)) : Prop :=
  ∀ tr cfg, PreExec P pol statics p tr cfg → PriorWrite tr → ∀ c, ¬ cfg.PendingReject c
```

###### `PriorWrite`

Nom demandé : le prédicat des écritures antérieures. La déclaration qui en tient lieu est `PriorWrite`.

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 64 à 68.

```lean
/-- Each value observed by a `readShared` of the trace is one that an earlier write step of the
trace wrote on the same leaf. A device of this formalization for B1.1.9: it follows the order of
the trace, which is not a memory order (C26). -/
def PriorWrite (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))) : Prop :=
  PriorWriteFrom [] tr
```

##### Contre-exemples

###### `exitFails`

`formal/Ern/ControlFlow/Counterexamples.lean`, lignes 25 à 45.

```lean
/-- An interface without any successful step, whose frame-exit request is of class `fail` and
whose other requests are of class `reject`. -/
def exitFails : OpInterface where
  State := Unit
  Req := ReqKind
  Obs _ := Unit
  step _ _ _ _ _ := False
  fail r _ _ _ := r = .exit
  reject r _ _ _ := r ≠ .exit
  notEnabled _ _ _ _ := False
  kind := id
  exitReq := .exit
  finishReq := .finish
  newCtx _ := 0
  obsVal _ _ := 0
  classes r _ _ _ := by
    by_cases h : r = .exit
    · exact .inr (.inl ⟨fun ⟨_, hf⟩ => hf, h, fun hn => hn h, id⟩)
    · exact .inr (.inr (.inl ⟨fun ⟨_, hf⟩ => hf, h, h, id⟩))
  exit_kind := rfl
  finish_kind := rfl
```

###### `staleIdentity`

`formal/Ern/ControlFlow/Counterexamples.lean`, lignes 126 à 146.

```lean
/-- An interface whose context-creation request always succeeds and gives the created context the
identity 0. -/
def staleIdentity : OpInterface where
  State := Unit
  Req := ReqKind
  Obs _ := Unit
  step r _ _ _ _ := r = .create
  fail _ _ _ _ := False
  reject r _ _ _ := r ≠ .create
  notEnabled _ _ _ _ := False
  kind := id
  exitReq := .exit
  finishReq := .finish
  newCtx _ := 0
  obsVal _ _ := 0
  classes r _ _ _ := by
    by_cases h : r = .create
    · exact .inl ⟨⟨(), h⟩, id, fun hn => hn h, id⟩
    · exact .inr (.inr (.inl ⟨fun ⟨_, hs⟩ => h hs, id, h, id⟩))
  exit_kind := rfl
  finish_kind := rfl
```

#### A.2.3 Fermeture : définitions

Règle de fermeture : toute constante de `Ern.ControlFlow` qui apparaît dans un énoncé de A.3 à A.5
ou dans une définition déjà reproduite est reproduite aussi, jusqu'aux constantes de la référence
et de Lean.

« Apparaît » est pris sur le terme élaboré : le type d'un énoncé ; le type et la valeur d'une
définition, preuves contenues comprises. Un constructeur, un champ ou un récurseur renvoie à la
déclaration de son type. Une constante que Lean engendre à partir d'une déclaration (`casesOn`,
instance d'une clause `deriving`) est rattachée à cette déclaration et signalée sous elle. Les
fichiers de `Ern/ControlFlow` ne déclarent ni notation ni macro.

Les 143 définitions sont données par fichier, dans l'ordre du fichier.

##### `formal/Ern/ControlFlow/Syntax.lean`

###### `Env`

`formal/Ern/ControlFlow/Syntax.lean`, lignes 31 à 33.

```lean
/-- The environment of a context: variables to natural numbers. It holds only resource-free
values (B1.1.4): atomic observations, context identities (C1), constants. -/
abbrev Env := Nat → Nat
```

###### `Env.set`

`formal/Ern/ControlFlow/Syntax.lean`, lignes 35 à 36.

```lean
/-- The environment with `x` bound to `v`. -/
def Env.set (e : Env) (x v : Nat) : Env := fun y => if y = x then v else e y
```

###### `Env.bind`

`formal/Ern/ControlFlow/Syntax.lean`, lignes 38 à 41.

```lean
/-- The optional binding of a value to a variable. -/
def Env.bind (e : Env) : Option Nat → Nat → Env
  | none, _ => e
  | some x, v => e.set x v
```

###### `Env.empty`

`formal/Ern/ControlFlow/Syntax.lean`, lignes 43 à 44.

```lean
/-- The environment of a context that starts. -/
def Env.empty : Env := fun _ => 0
```

###### `Target`

`formal/Ern/ControlFlow/Syntax.lean`, lignes 46 à 52. Constantes engendrées par cette déclaration et entrées dans la fermeture : `Target.casesOn`, `Target.named.noConfusion`, `Target.noConfusion`, `instDecidableEqTarget`, `instDecidableEqTarget.decEq`.

```lean
/-- The target of a transfer of control (B1.2.2): the exit of the enclosing loop, its next
iteration, or a named boundary. -/
inductive Target where
  | brk
  | next
  | named (n : Nat)
deriving DecidableEq, Repr
```

###### `ReqOf`

`formal/Ern/ControlFlow/Syntax.lean`, lignes 56 à 57.

```lean
/-- A request of a given kind. -/
abbrev ReqOf (k : ReqKind) := { r : I.Req // I.kind r = k }
```

###### `Prog`

`formal/Ern/ControlFlow/Syntax.lean`, lignes 61 à 80. Déclaration d'un bloc `mutual` (lignes 59 à 87). Constantes engendrées par cette déclaration et entrées dans la fermeture : `Prog.below`, `Prog.brecOn`, `Prog.casesOn`.

```lean
/-- Programs (B1.2.2). Requests, conditions and written values are computed from the environment.

* `op req wval bind h`: an ordinary request, the optional binding of its observation, and its
  failure handling. `wval` is the value the operation writes, kept beside its step for the test
  of B1.1.9 only; the interface does not read it.
* `loop body`: repeats `body`; `xfer .brk` leaves it, `xfer .next` starts its next iteration.
* `block n body`: the named boundary `n`; `xfer (.named n)` leaves it.
* `frame req h body`: frame entry `req` with its failure handling, `body`, frame exit.
* `spawn req h body bind`: context creation `req` with its failure handling, the body of the
  created context, and the optional binding of its identity in the creator. -/
inductive Prog : Type where
  | skip
  | seq (p q : Prog)
  | op (req : Env → ReqOf I .plain) (wval : Env → Nat) (bind : Option Nat) (h : Handler)
  | ite (b : Env → Bool) (p q : Prog)
  | loop (body : Prog)
  | xfer (t : Target)
  | block (n : Nat) (body : Prog)
  | frame (req : Env → ReqOf I .enter) (h : Handler) (body : Prog)
  | spawn (req : Env → ReqOf I .create) (h : Handler) (body : Prog) (bind : Option Nat)
```

###### `Handler`

`formal/Ern/ControlFlow/Syntax.lean`, lignes 82 à 85. Déclaration d'un bloc `mutual` (lignes 59 à 87). Constantes engendrées par cette déclaration et entrées dans la fermeture : `Handler.below`, `Handler.brecOn`, `Handler.casesOn`.

```lean
/-- The failure handling of a construct (B1.3.4, B1.2.8): a continuation, or `trap`. -/
inductive Handler : Type where
  | cont (p : Prog)
  | trap
```

###### `Prog.wf`

`formal/Ern/ControlFlow/Syntax.lean`, lignes 93 à 105. Déclaration d'un bloc `mutual` (lignes 91 à 112).

```lean
/-- Second form rule: every transfer of the program targets a boundary of the scope `sc` or one
that encloses it in the program; the body of a created context starts with an empty scope, so no
transfer leaves its context. -/
def Prog.wf : Prog I → List Target → Bool
  | .skip, _ => true
  | .seq p q, sc => p.wf sc && q.wf sc
  | .op _ _ _ h, sc => h.wf sc
  | .ite _ p q, sc => p.wf sc && q.wf sc
  | .loop b, sc => b.wf (.brk :: .next :: sc)
  | .xfer t, sc => sc.contains t
  | .block n b, sc => b.wf (.named n :: sc)
  | .frame _ h b, sc => h.wf sc && b.wf sc
  | .spawn _ h b _, sc => h.wf sc && b.wf []
```

###### `Handler.wf`

`formal/Ern/ControlFlow/Syntax.lean`, lignes 107 à 110. Déclaration d'un bloc `mutual` (lignes 91 à 112).

```lean
/-- Second form rule on a failure handling. -/
def Handler.wf : Handler I → List Target → Bool
  | .cont p, sc => p.wf sc
  | .trap, _ => true
```

##### `formal/Ern/ControlFlow/Machine.lean`

###### `Kont`

`formal/Ern/ControlFlow/Machine.lean`, lignes 31 à 44. Constantes engendrées par cette déclaration et entrées dans la fermeture : `Kont.casesOn`.

```lean
/-- An item of the continuation of a context: what follows the construct being run.

* `seq q`: then run `q`;
* `loop body`: the boundaries of a loop;
* `block n`: the named boundary `n`;
* `frame`: an entered `frame`, whose exit request is still to be issued (B1.2.3);
* `finish`: the bottom of a created context, whose context-end request is still to be issued
  (C7). -/
inductive Kont (I : OpInterface) where
  | seq (q : Prog I)
  | loop (body : Prog I)
  | block (n : Nat)
  | frame
  | finish
```

###### `Focus`

`formal/Ern/ControlFlow/Machine.lean`, lignes 46 à 51. Constantes engendrées par cette déclaration et entrées dans la fermeture : `Focus.casesOn`.

```lean
/-- What a context is running: a program, a normal completion being returned to the continuation,
or a transfer in progress (B1.2.2, B1.2.3). -/
inductive Focus (I : OpInterface) where
  | run (p : Prog I)
  | ret
  | xfer (t : Target)
```

###### `Head`

`formal/Ern/ControlFlow/Machine.lean`, lignes 61 à 69. Constantes engendrées par cette déclaration et entrées dans la fermeture : `Head.casesOn`.

```lean
/-- What a control state is in front of (B1.2.5): a control construct; a request, with the failure
handling of the construct that issues it, if it has one; the end of the context; a trap. A transfer
with no enclosing boundary is `unresolved`; the second form rule excludes it (`Thread.scoped`). -/
inductive Head (I : OpInterface) where
  | ctl
  | req (r : I.Req) (h : Option (Handler I))
  | finished
  | trapped
  | unresolved
```

###### `Thread.ctlStep`

`formal/Ern/ControlFlow/Machine.lean`, lignes 104 à 139.

```lean
/-- The control step of a control state in front of a control construct (B1.3.8): sequence, branch,
loop, emission and propagation of a transfer, end of a body. -/
def Thread.ctlStep (th : Thread I) : Thread I :=
  match th.focus with
  | .run p =>
    match p with
    | .skip => { th with focus := .ret }
    | .seq p q => { th with focus := .run p, kont := .seq q :: th.kont }
    | .ite b p q => { th with focus := .run (if b th.env then p else q) }
    | .loop b => { th with focus := .run b, kont := .loop b :: th.kont }
    | .xfer t => { th with focus := .xfer t }
    | .block n b => { th with focus := .run b, kont := .block n :: th.kont }
    | .op _ _ _ _ => th
    | .frame _ _ _ => th
    | .spawn _ _ _ _ => th
  | .ret =>
    match th.kont with
    | .seq q :: k => { th with focus := .run q, kont := k }
    | .loop b :: _ => { th with focus := .run b }
    | .block _ :: k => { th with kont := k }
    | .frame :: _ => th
    | .finish :: _ => th
    | [] => th
  | .xfer t =>
    match th.kont with
    | .seq _ :: k => { th with kont := k }
    | .loop b :: k =>
      match t with
      | .brk => { th with focus := .ret, kont := k }
      | .next => { th with focus := .run b }
      | .named _ => { th with kont := k }
    | .block n :: k => if t = .named n then { th with focus := .ret, kont := k } else
        { th with kont := k }
    | .frame :: _ => th
    | .finish :: _ => th
    | [] => th
```

###### `Thread.okStep`

`formal/Ern/ControlFlow/Machine.lean`, lignes 141 à 166.

```lean
/-- The control state after the successful step of the request it is in front of (B1.3.8); `v` is
the value of the observation and `id` the identity of the created context. An operation completes
and binds its observation; an entered `frame` runs its body; the exit of a `frame` lets the
completion or the transfer continue (B1.2.3); a creator completes and binds the new identity. -/
def Thread.okStep (th : Thread I) (v id : Nat) : Thread I :=
  match th.focus with
  | .run p =>
    match p with
    | .op _ _ x _ => { th with focus := .ret, env := th.env.bind x v }
    | .frame _ _ body => { th with focus := .run body, kont := .frame :: th.kont }
    | .spawn _ _ _ x => { th with focus := .ret, env := th.env.bind x id }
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

###### `Thread.child`

`formal/Ern/ControlFlow/Machine.lean`, lignes 168 à 173.

```lean
/-- The control state of the context created by the successful step of a `spawn` (C4): it runs
the body, then issues the context-end request (C7). -/
def Thread.child (th : Thread I) : Option (Thread I) :=
  match th.focus with
  | .run (.spawn _ _ body _) => some ⟨.run body, [.finish], Env.empty, false⟩
  | _ => none
```

###### `Thread.failStep`

`formal/Ern/ControlFlow/Machine.lean`, lignes 175 à 179.

```lean
/-- The control state after the failure handling of a construct (B1.3.4, B1.2.8): the
continuation runs in place of the construct, or the context traps. -/
def Thread.failStep (th : Thread I) : Handler I → Thread I
  | .cont p => { th with focus := .run p }
  | .trap => { th with trapped := true }
```

###### `Thread.wval`

`formal/Ern/ControlFlow/Machine.lean`, lignes 181 à 185.

```lean
/-- The written value kept beside the step of an operation (device for B1.1.9). -/
def Thread.wval (th : Thread I) : Nat :=
  match th.focus with
  | .run (.op _ w _ _) => w th.env
  | _ => 0
```

###### `openFrames`

`formal/Ern/ControlFlow/Machine.lean`, lignes 187 à 194.

```lean
/-- The number of entered `frame`s of a control state (B1.1.3). -/
def openFrames : List (Kont I) → Nat
  | [] => 0
  | .frame :: k => openFrames k + 1
  | .seq _ :: k => openFrames k
  | .loop _ :: k => openFrames k
  | .block _ :: k => openFrames k
  | .finish :: k => openFrames k
```

###### `getT`

`formal/Ern/ControlFlow/Machine.lean`, lignes 198 à 201.

```lean
/-- The control state of context `c` in a table of control states. -/
def getT (c : Nat) : List (Nat × Thread I) → Option (Thread I)
  | [] => none
  | (d, u) :: l => if d = c then some u else getT c l
```

###### `setT`

`formal/Ern/ControlFlow/Machine.lean`, lignes 203 à 206.

```lean
/-- The table with the control state of context `c` replaced. -/
def setT (c : Nat) (t : Thread I) : List (Nat × Thread I) → List (Nat × Thread I)
  | [] => []
  | (d, u) :: l => if d = c then (d, t) :: l else (d, u) :: setT c t l
```

###### `Config.thr`

`formal/Ern/ControlFlow/Machine.lean`, lignes 213 à 214.

```lean
/-- The control state of context `c`, if it has one. -/
def Config.thr (cfg : Config I) (c : Nat) : Option (Thread I) := getT c cfg.threads
```

###### `Config.setThr`

`formal/Ern/ControlFlow/Machine.lean`, lignes 216 à 218.

```lean
/-- The configuration with the control state of `c` replaced; the state is unchanged. -/
def Config.setThr (cfg : Config I) (c : Nat) (t : Thread I) : Config I :=
  { cfg with threads := setT c t cfg.threads }
```

###### `Config.init`

`formal/Ern/ControlFlow/Machine.lean`, lignes 220 à 222.

```lean
/-- The initial configuration of a program run by context `c₀` from the state `st`. -/
def Config.init (st : I.State) (c₀ : Nat) (p : Prog I) : Config I :=
  ⟨st, [(c₀, ⟨.run p, [], Env.empty, false⟩)]⟩
```

###### `StepLabel`

`formal/Ern/ControlFlow/Machine.lean`, lignes 279 à 285. Constantes engendrées par cette déclaration et entrées dans la fermeture : `StepLabel.casesOn`.

```lean
/-- The label of a step: a control step of a context; an operation step, with its request, the
observation supplied to it (C37, C39) and the written value kept beside it; a failure step
(B1.3.4, B1.3.5). A label carries no event (B1.1.8). -/
inductive StepLabel (I : OpInterface) where
  | ctl (c : Nat)
  | op (c : Nat) (r : I.Req) (o : I.Obs r) (w : Nat)
  | fail (c : Nat) (r : I.Req) (o : I.Obs r)
```

###### `StepLabel.ctx`

`formal/Ern/ControlFlow/Machine.lean`, lignes 287 à 291.

```lean
/-- The context that takes the step. -/
def StepLabel.ctx : StepLabel I → Nat
  | .ctl c => c
  | .op c _ _ _ => c
  | .fail c _ _ => c
```

###### `StepLabel.IsOp`

`formal/Ern/ControlFlow/Machine.lean`, lignes 293 à 296.

```lean
/-- The step is an operation step (B1.3.8). -/
def StepLabel.IsOp : StepLabel I → Prop
  | .op _ _ _ _ => True
  | _ => False
```

###### `Config.afterOk`

`formal/Ern/ControlFlow/Machine.lean`, lignes 298 à 304.

```lean
/-- The configuration after the successful step of the request of `c` (B1.3.8): the state changes
by the step of the interface, the control of `c` advances, and a created context receives the
identity the interface gives it and its control state (C4). -/
def Config.afterOk (cfg : Config I) (c : Nat) (th : Thread I) (r : I.Req) (o : I.Obs r)
    (st' : I.State) : Config I :=
  ⟨st', (th.child.map fun u => (I.newCtx cfg.st, u)).toList ++
    setT c (th.okStep (I.obsVal r o) (I.newCtx cfg.st)) cfg.threads⟩
```

###### `kontScope`

`formal/Ern/ControlFlow/Machine.lean`, lignes 332 à 339.

```lean
/-- The boundaries a continuation offers to a transfer. -/
def kontScope : List (Kont I) → List Target
  | [] => []
  | .seq _ :: k => kontScope k
  | .loop _ :: k => .brk :: .next :: kontScope k
  | .block n :: k => .named n :: kontScope k
  | .frame :: k => kontScope k
  | .finish :: _ => []
```

###### `kontWf`

`formal/Ern/ControlFlow/Machine.lean`, lignes 341 à 348.

```lean
/-- The programs of a continuation satisfy the second form rule. -/
def kontWf : List (Kont I) → Bool
  | [] => true
  | .seq q :: k => q.wf (kontScope k) && kontWf k
  | .loop b :: k => b.wf (.brk :: .next :: kontScope k) && kontWf k
  | .block _ :: k => kontWf k
  | .frame :: k => kontWf k
  | .finish :: k => kontWf k
```

###### `Thread.scoped`

`formal/Ern/ControlFlow/Machine.lean`, lignes 350 à 356.

```lean
/-- A control state satisfies the second form rule: what it runs and its continuation only hold
transfers to boundaries that enclose them, and a transfer in progress has its boundary. -/
def Thread.scoped (th : Thread I) : Bool :=
  (match th.focus with
    | .run p => p.wf (kontScope th.kont)
    | .ret => true
    | .xfer t => (kontScope th.kont).contains t) && kontWf th.kont
```

###### `Config.Scoped`

`formal/Ern/ControlFlow/Machine.lean`, lignes 358 à 359.

```lean
/-- Every control state of the configuration satisfies the second form rule. -/
def Config.Scoped (cfg : Config I) : Prop := ∀ c th, cfg.thr c = some th → th.scoped = true
```

##### `formal/Ern/ControlFlow/Policy.lean`

###### `Config.SomeTrapped`

`formal/Ern/ControlFlow/Policy.lean`, lignes 29 à 31.

```lean
/-- Some context of the configuration has trapped (B1.2.8). -/
def Config.SomeTrapped (cfg : Config I) : Prop :=
  ∃ c th, cfg.thr c = some th ∧ th.trapped = true
```

###### `Config.trappedB`

`formal/Ern/ControlFlow/Policy.lean`, lignes 77 à 81.

```lean
/-- Whether a context has trapped. -/
def Config.trappedB (cfg : Config I) (c : Nat) : Bool :=
  match cfg.thr c with
  | some th => th.trapped
  | none => false
```

###### `instDecidableSomeTrapped`

`formal/Ern/ControlFlow/Policy.lean`, lignes 91 à 97. Instance sans nom dans la source ; le titre est le nom que Lean lui donne.

```lean
/-- Decidability of `SomeTrapped`: a configuration lists finitely many contexts. -/
instance (cfg : Config I) : Decidable cfg.SomeTrapped :=
  decidable_of_iff (∃ c ∈ cfg.threads.map (·.1), cfg.trappedB c = true)
    ⟨fun ⟨c, hc, h⟩ => (someTrapped_iff cfg).2 ⟨c, hc, (trappedB_iff cfg c).1 h⟩,
     fun h => by
      obtain ⟨c, hc, h⟩ := (someTrapped_iff cfg).1 h
      exact ⟨c, hc, (trappedB_iff cfg c).2 h⟩⟩
```

###### `instDecidableHalts`

`formal/Ern/ControlFlow/Policy.lean`, lignes 99 à 101. Instance sans nom dans la source ; le titre est le nom que Lean lui donne.

```lean
/-- Decidability of `TrapPolicy.Halts`. -/
instance (pol : TrapPolicy) (cfg : Config I) : Decidable (pol.Halts cfg) := by
  unfold TrapPolicy.Halts; infer_instance
```

##### `formal/Ern/ControlFlow/Steps.lean`

###### `StepLabel.reqObs`

`formal/Ern/ControlFlow/Steps.lean`, lignes 154 à 158.

```lean
/-- The request and the observation of a step, if it concerns a request. -/
def StepLabel.reqObs : StepLabel I → Option ((r : I.Req) × I.Obs r)
  | .ctl _ => none
  | .op _ r o _ => some ⟨r, o⟩
  | .fail _ r o => some ⟨r, o⟩
```

##### `formal/Ern/ControlFlow/Status.lean`

###### `Config.Fronts`

`formal/Ern/ControlFlow/Status.lean`, lignes 32 à 34.

```lean
/-- Context `c` is in front of the request `r` (B1.2.5). -/
def Config.Fronts (cfg : Config I) (c : Nat) (r : I.Req) : Prop :=
  ∃ th h, cfg.thr c = some th ∧ th.head = .req r h
```

###### `Config.Finished`

`formal/Ern/ControlFlow/Status.lean`, lignes 36 à 38.

```lean
/-- Context `c` has finished (B1.2.1). -/
def Config.Finished (cfg : Config I) (c : Nat) : Prop :=
  ∃ th, cfg.thr c = some th ∧ th.head = .finished
```

###### `Config.Trapped`

`formal/Ern/ControlFlow/Status.lean`, lignes 40 à 42.

```lean
/-- Context `c` has trapped (B1.2.8). -/
def Config.Trapped (cfg : Config I) (c : Nat) : Prop :=
  ∃ th, cfg.thr c = some th ∧ th.head = .trapped
```

###### `StepLabel.IsCreate`

`formal/Ern/ControlFlow/Status.lean`, lignes 336 à 339.

```lean
/-- The step creates a context: an operation step of a context-creation request (C4, C5). -/
def StepLabel.IsCreate : StepLabel I → Prop
  | .op _ r _ _ => I.kind r = .create
  | _ => False
```

###### `NoCreate`

`formal/Ern/ControlFlow/Status.lean`, lignes 341 à 344.

```lean
/-- No step of the run creates a context. -/
def NoCreate : List (StepLabel I × Config I) → Prop
  | [] => True
  | (l, _) :: tr => ¬ l.IsCreate ∧ NoCreate tr
```

###### `Config.AllEnded`

`formal/Ern/ControlFlow/Status.lean`, lignes 419 à 421.

```lean
/-- Every context is finished or trapped: none waits (B1.3.9). -/
def Config.AllEnded (cfg : Config I) : Prop :=
  ∀ c th, cfg.thr c = some th → th.head = .finished ∨ th.head = .trapped
```

##### `formal/Ern/ControlFlow/Exec.lean`

###### `IExec`

`formal/Ern/ControlFlow/Exec.lean`, lignes 21 à 29.

```lean
/-- An executable sufficient check of the successful step and of the `fail` class of an
interface. -/
structure IExec (I : OpInterface) where
  step? : (r : I.Req) → Nat → I.Obs r → I.State → Option I.State
  fail? : (r : I.Req) → Nat → I.Obs r → I.State → Bool
  step?_sound : ∀ {r : I.Req} {c : Nat} {o : I.Obs r} {st st' : I.State},
    step? r c o st = some st' → I.step r c o st st'
  fail?_sound : ∀ {r : I.Req} {c : Nat} {o : I.Obs r} {st : I.State},
    fail? r c o st = true → I.fail r c o st
```

###### `Move`

`formal/Ern/ControlFlow/Exec.lean`, lignes 31 à 35.

```lean
/-- A move of a schedule: the context that steps, and the observation supplied to the request it
is in front of, if any (C37, C39). -/
structure Move (I : OpInterface) where
  ctx : Nat
  pick : (r : I.Req) → I.Obs r
```

###### `IExec.next`

`formal/Ern/ControlFlow/Exec.lean`, lignes 42 à 69.

```lean
/-- The step that a move takes from a configuration, if the executor finds one. -/
def IExec.next (pol : TrapPolicy) (cfg : Config I) (m : Move I) :
    Option (StepLabel I × Config I) :=
  if pol.Halts cfg then none else
  match cfg.thr m.ctx with
  | none => none
  | some th =>
    match th.head with
    | .ctl => some (.ctl m.ctx, cfg.setThr m.ctx th.ctlStep)
    | .req r h =>
      match X.step? r m.ctx (m.pick r) cfg.st with
      | some st' =>
        if ¬ P.fallible r ∨ P.avail r m.ctx cfg.st then
          some (.op m.ctx r (m.pick r) th.wval, cfg.afterOk m.ctx th r (m.pick r) st')
        else
          match h with
          | some hd => some (.fail m.ctx r (m.pick r), cfg.setThr m.ctx (th.failStep hd))
          | none => none
      | none =>
        match h with
        | some hd =>
          if X.fail? r m.ctx (m.pick r) cfg.st then
            some (.fail m.ctx r (m.pick r), cfg.setThr m.ctx (th.failStep hd))
          else none
        | none => none
    | .finished => none
    | .trapped => none
    | .unresolved => none
```

###### `IExec.run`

`formal/Ern/ControlFlow/Exec.lean`, lignes 111 à 121.

```lean
/-- The run that a schedule follows from a configuration, if the executor can follow it. -/
def IExec.run (pol : TrapPolicy) :
    Config I → List (Move I) → Option (List (StepLabel I × Config I) × Config I)
  | cfg, [] => some ([], cfg)
  | cfg, m :: ms =>
    match X.next P pol cfg m with
    | none => none
    | some (l, cfg₁) =>
      match IExec.run pol cfg₁ ms with
      | none => none
      | some (tr, cfg₂) => some ((l, cfg₁) :: tr, cfg₂)
```

###### `IExec.ok`

`formal/Ern/ControlFlow/Exec.lean`, lignes 143 à 145.

```lean
/-- The executor follows the whole schedule. -/
def IExec.ok (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) : Bool :=
  (X.run P pol cfg ms).isSome
```

###### `IExec.trace`

`formal/Ern/ControlFlow/Exec.lean`, lignes 147 à 152.

```lean
/-- The trace of the run of a schedule; empty if the executor cannot follow it. -/
def IExec.trace (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) :
    List (StepLabel I × Config I) :=
  match X.run P pol cfg ms with
  | some (tr, _) => tr
  | none => []
```

###### `IExec.final`

`formal/Ern/ControlFlow/Exec.lean`, lignes 154 à 159.

```lean
/-- The last configuration of the run of a schedule; the first one if the executor cannot follow
it. A witness always states `IExec.ok` beside it. -/
def IExec.final (pol : TrapPolicy) (cfg : Config I) (ms : List (Move I)) : Config I :=
  match X.run P pol cfg ms with
  | some (_, cfg') => cfg'
  | none => cfg
```

###### `Thread.front?`

`formal/Ern/ControlFlow/Exec.lean`, lignes 175 à 179.

```lean
/-- The request a control state is in front of, if any. -/
def Thread.front? (th : Thread I) : Option I.Req :=
  match th.head with
  | .req r _ => some r
  | _ => none
```

###### `Config.front?`

`formal/Ern/ControlFlow/Exec.lean`, lignes 181 à 182.

```lean
/-- The request context `c` is in front of, if any. -/
def Config.front? (cfg : Config I) (c : Nat) : Option I.Req := (cfg.thr c).bind Thread.front?
```

###### `HeadKind`

`formal/Ern/ControlFlow/Exec.lean`, lignes 199 à 206. Constantes engendrées par cette déclaration et entrées dans la fermeture : `instDecidableEqHeadKind`.

```lean
/-- The status of a control state, without its request (B1.2.5). -/
inductive HeadKind where
  | ctl
  | req
  | finished
  | trapped
  | unresolved
deriving DecidableEq, Repr
```

###### `Head.kind`

`formal/Ern/ControlFlow/Exec.lean`, lignes 208 à 214.

```lean
/-- The status of a head. -/
def Head.kind : Head I → HeadKind
  | .ctl => .ctl
  | .req _ _ => .req
  | .finished => .finished
  | .trapped => .trapped
  | .unresolved => .unresolved
```

###### `Config.status?`

`formal/Ern/ControlFlow/Exec.lean`, lignes 216 à 218.

```lean
/-- The status of context `c`, if it has a control state. -/
def Config.status? (cfg : Config I) (c : Nat) : Option HeadKind :=
  (cfg.thr c).map fun th => th.head.kind
```

##### `formal/Ern/ControlFlow/Reference.lean`

###### `RefReq`

`formal/Ern/ControlFlow/Reference.lean`, lignes 34 à 52. Constantes engendrées par cette déclaration et entrées dans la fermeture : `RefReq.casesOn`.

```lean
/-- A request of the reference machine: a `Label` without its requesting context and without the
observation supplied to its step (C1, C37, C39). -/
inductive RefReq where
  | kernel (op : KernelOp)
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
  | writeShared (access : Nat) (region : List Nat) (order : Option MemOrder) (kind : WriteKind)
  | cas (access leaf : Nat) (succ fail : MemOrder)
```

###### `RefObs`

`formal/Ern/ControlFlow/Reference.lean`, lignes 54 à 59.

```lean
/-- The observation supplied to the step of a request: the observed value of a `readShared` (C37),
the branch of a compare-and-exchange (C39); the other requests have none. -/
def RefObs : RefReq → Type
  | .readShared .. => Nat
  | .cas .. => CasBranch
  | _ => Unit
```

###### `refLabel`

`formal/Ern/ControlFlow/Reference.lean`, lignes 61 à 78.

```lean
/-- The label of a request of context `c` with its observation. -/
def refLabel : (r : RefReq) → Nat → RefObs r → Label
  | .kernel op, c, _ => .kernel c op
  | .spawn ps ls, c, _ => .spawn c ps ls
  | .terminate, c, _ => .terminate c
  | .join d, c, _ => .join c d
  | .deriveSync g, c, _ => .deriveSync c g
  | .newMutex g, c, _ => .newMutex c g
  | .acquire i, c, _ => .acquire c i
  | .unlock i, c, _ => .unlock c i
  | .resetLock i, c, _ => .resetLock c i
  | .spawnVal ps ls vs, c, _ => .spawnVal c ps ls vs
  | .newArena sto i, c, _ => .newArena c sto i
  | .issue a region dst, c, _ => .issue c a region dst
  | .reset a, c, _ => .reset c a
  | .readShared a l ord, c, v => .readShared c a l ord v
  | .writeShared a region ord kind, c, _ => .writeShared c a region ord kind
  | .cas a l succ fail, c, br => .cas c a l succ fail br
```

###### `refKind`

`formal/Ern/ControlFlow/Reference.lean`, lignes 85 à 93.

```lean
/-- The structural requests of the reference machine: `enterFrame` (Spec 1 §72), `exitFrame`
(Spec 1 §73; C6), `spawn` and by-value `spawn` (C4, C5), `terminate` (C7). -/
def refKind : RefReq → ReqKind
  | .kernel (.enter _ _) => .enter
  | .kernel .exit => .exit
  | .spawn .. => .create
  | .spawnVal .. => .create
  | .terminate => .finish
  | _ => .plain
```

###### `refObsVal`

`formal/Ern/ControlFlow/Reference.lean`, lignes 95 à 100.

```lean
/-- The resource-free value of an observation (C37, C39): the observed value. -/
def refObsVal : (r : RefReq) → RefObs r → Nat
  | .readShared .., v => v
  | .cas .., .success v => v
  | .cas .., .failure v => v
  | _, _ => 0
```

###### `RefState`

`formal/Ern/ControlFlow/Reference.lean`, lignes 102 à 103.

```lean
/-- The state of the reference machine with its libraries (C2, C12; Spec 1 §46). -/
abbrev RefState := SC × SyncReg × ArenaReg
```

###### `refFail`

`formal/Ern/ControlFlow/Reference.lean`, lignes 107 à 112.

```lean
/-- Class `fail` (Spec 1 §58): the `fail` outcome of the relation of the operation, which only
`alloc` (Spec 1 §71) and `issue` (Spec 1 §77.4) have (`refFail_iff`). -/
def refFail (ks : KShared) : RefReq → Nat → RefState → Prop
  | .kernel op, c, st => opStepC ks.toK op c st.1 .fail
  | .issue i region dst, c, st => IssueStepC ks.toK st.1 st.2.2 c i region dst .fail
  | _, _, _ => False
```

###### `refReject`

`formal/Ern/ControlFlow/Reference.lean`, lignes 114 à 133.

```lean
/-- Class `reject` (Spec 1 §58): the `reject` outcome of the relation of each operation; for
`join` and `acquire`, the classes of C8 and C16.1. -/
def refReject (ks : KShared) (L : MutexLayout) : (r : RefReq) → Nat → RefObs r → RefState → Prop
  | .kernel op, c, _, st => opStepC ks.toK op c st.1 .reject
  | .spawn ps ls, c, _, st => SpawnStep st.1 c ps ls .reject
  | .terminate, c, _, st => TermStep ks.toK st.1 c .reject
  | .join d, c, _, st => JoinReject st.1 c d
  | .deriveSync g, c, _, st => DeriveSyncStep (libKC ks L) st.2.1 st.1 c g .reject
  | .newMutex g, c, _, st => NewMutexOutcome ks.toK L st.2.2 st.1 st.2.1 c g .reject
  | .acquire i, c, _, st => AcquireReject L st.1 st.2.1 c i
  | .unlock i, c, _, st => UnlockOutcome L st.1 st.2.1 c i .reject
  | .resetLock i, c, _, st => ResetLockOutcome L st.1 st.2.1 c i .reject
  | .spawnVal ps ls vs, c, _, st => SpawnValStep ks.toK st.1 c ps ls vs .reject
  | .newArena sto i, c, _, st => NewArenaStepC st.1 st.2.1 st.2.2 c sto i .reject
  | .issue i region dst, c, _, st => IssueStepC ks.toK st.1 st.2.2 c i region dst .reject
  | .reset i, c, _, st => ResetStepC st.1 st.2.2 c i .reject
  | .readShared a l ord, c, _, st => ReadSharedStep ks st.1 c a l ord .reject
  | .writeShared a region ord kind, c, _, st =>
    WriteSharedCStep ks st.1 c a region ord kind .reject
  | .cas a l succ fail, c, br, st => CasStep ks st.1 c a l succ fail br .reject
```

###### `refNotEnabled`

`formal/Ern/ControlFlow/Reference.lean`, lignes 135 à 140.

```lean
/-- Class "legal and not enabled": `join` on a live target (C8) and `acquire` on a recorded grant
(C16.2); no other request has it. -/
def refNotEnabled (L : MutexLayout) : RefReq → Nat → RefState → Prop
  | .join d, c, st => JoinNotEnabled st.1 c d
  | .acquire i, c, st => AcquireNotEnabled L st.1 st.2.1 c i
  | _, _, _ => False
```

###### `refInterface`

`formal/Ern/ControlFlow/Reference.lean`, lignes 628 à 647.

```lean
/-- **The reference instance** of the operation interface (B1.1.5): states `SC × SyncReg ×
ArenaReg`, successful step `LStep ks L`, classes `refFail`, `refReject`, `refNotEnabled`; the
identity of a created context is the one the machine gives it, the length of its context list
(C4). -/
abbrev refInterface (ks : KShared) (L : MutexLayout) : OpInterface where
  State := RefState
  Req := RefReq
  Obs := RefObs
  step r c o st st' := LStep ks L (refLabel r c o) st st'
  fail r c _ st := refFail ks r c st
  reject r c o st := refReject ks L r c o st
  notEnabled r c _ st := refNotEnabled L r c st
  kind := refKind
  exitReq := .kernel .exit
  finishReq := .terminate
  newCtx st := st.1.C.length
  obsVal := refObsVal
  classes := refClasses ks L
  exit_kind := rfl
  finish_kind := rfl
```

##### `formal/Ern/ControlFlow/ReferenceFrames.lean`

###### `labelKind`

`formal/Ern/ControlFlow/ReferenceFrames.lean`, lignes 23 à 30.

```lean
/-- The role of a label for the context structure (Spec 1 §72, §73; C4, C5, C7). -/
def labelKind : Label → ReqKind
  | .kernel _ (.enter _ _) => .enter
  | .kernel _ .exit => .exit
  | .spawn .. => .create
  | .spawnVal .. => .create
  | .terminate _ => .finish
  | _ => .plain
```

###### `StkFacts`

`formal/Ern/ControlFlow/ReferenceFrames.lean`, lignes 76 à 86.

```lean
/-- The statement of `lstep_stk`, for a label, a source state and a resulting state. -/
def StkFacts (lbl : Label) (st st' : RefState) : Prop :=
  (∀ d, d ≠ lbl.requester → d < st.1.C.length → st'.1.stk d = st.1.stk d) ∧
  (labelKind lbl ≠ .create → st'.1.C.length = st.1.C.length) ∧
  (labelKind lbl = .plain → st'.1.stk lbl.requester = st.1.stk lbl.requester) ∧
  (labelKind lbl = .enter →
    (st'.1.stk lbl.requester).length = (st.1.stk lbl.requester).length + 1) ∧
  (labelKind lbl = .exit →
    (st'.1.stk lbl.requester).length + 1 = (st.1.stk lbl.requester).length) ∧
  (labelKind lbl = .create → st'.1.C.length = st.1.C.length + 1 ∧
    st'.1.stk lbl.requester = st.1.stk lbl.requester ∧ (st'.1.stk st.1.C.length).length = 1)
```

##### `formal/Ern/ControlFlow/RefExec.lean`

###### `refInit`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 38 à 43.

```lean
/-- The initial configuration of a program on the reference machine: the initial state of Spec 1
§47 as a single-context state, with empty registries (C3, C12; Spec 1 §46), and the program run by
the initial context. -/
def refInit (ks : KShared) (L : MutexLayout) (statics : Statics) (p : Prog (refInterface ks L)) :
    Config (refInterface ks L) :=
  Config.init (I := refInterface ks L) (SC.ofS3 (S3.init statics), [], []) 0 p
```

###### `refLabelOf`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 52 à 56.

```lean
/-- The label of the reference machine of an operation step (B1.3.8); a control step has none. -/
def refLabelOf : StepLabel (refInterface ks L) → Option Label
  | .op c r o _ => some (refLabel r c o)
  | .ctl _ => none
  | .fail _ _ _ => none
```

###### `projLabels`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 58 à 61.

```lean
/-- The projection of a run (B1.1.8, B1.3.8): the labels of its operation steps. -/
def projLabels (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))) :
    List Label :=
  tr.filterMap fun x => refLabelOf x.1
```

###### `namedStates`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 63 à 72.

```lean
/-- The named states of the projection of a run from the state `st₀` (B1.1.8): state `i` is the
state before the `i`-th operation step, and the last state after the last one. -/
def namedStates (st₀ : RefState) :
    List (StepLabel (refInterface ks L) × Config (refInterface ks L)) → Nat → RefState
  | [], _ => st₀
  | (l, cfg₁) :: tr, i =>
    match refLabelOf l, i with
    | none, i => namedStates st₀ tr i
    | some _, 0 => st₀
    | some _, i + 1 => namedStates cfg₁.st tr i
```

##### `formal/Ern/ControlFlow/RefExecutor.lean`

###### `isAtomicB`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 25 à 28.

```lean
/-- The discipline is `Atomic(size, align)` (C35). -/
def isAtomicB : Option Discipline → Bool
  | some (.atomic _ _) => true
  | _ => false
```

###### `instDecidableReadSharedPreOfDecidablePredNatSharedMutable`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 38 à 44. Instance sans nom dans la source ; le titre est le nom que Lean lui donne.

```lean
/-- Decidability of the preconditions of `readShared` (C37). -/
instance (ks : KShared) [DecidablePred ks.toK.SharedMutable] (s : SC) (c a l : Nat)
    (order : MemOrder) : Decidable (ReadSharedPre ks s c a l order) :=
  decidable_of_iff (Read3Pre (s.view c) a [l] ∧ ks.toK.SharedMutable l ∧
    isAtomicB (ks.SharedDiscipline l) = true ∧ ¬ ZeroAtomic ks l ∧ LoadOrderOK order)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, (isAtomicB_iff ks l).1 c, d, e⟩,
     fun ⟨a, b, c, d, e⟩ => ⟨a, b, (isAtomicB_iff ks l).2 c, d, e⟩⟩
```

###### `rmwOKB`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 46 à 53.

```lean
/-- The discipline acceptance of an RMW (C39), as a Boolean. -/
def rmwOKB (ks : KShared) (region : List Nat) (ord : Option MemOrder) (v : Nat) : Bool :=
  match region with
  | [l] =>
    (match ks.SharedDiscipline l with
      | some (.atomic sz _) => decide (sz ≠ 0)
      | _ => false) && decide (AnnotatedOK (.rmw v) ord)
  | _ => false
```

###### `instDecidableWriteDisciplineOK`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 72 à 77. Instance sans nom dans la source ; le titre est le nom que Lean lui donne.

```lean
/-- Decidability of the discipline acceptance of a concurrent `writeShared` (C35, C38–C40). -/
instance (ks : KShared) (region : List Nat) (ord : Option MemOrder) (kind : WriteKind) :
    Decidable (WriteDisciplineOK ks region ord kind) :=
  match kind with
  | .store => inferInstance
  | .rmw v => decidable_of_iff _ (rmwOKB_iff ks region ord v).symm
```

###### `instDecidableWriteSharedCPreOfDecidablePredNatSharedMutable`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 79 à 86. Instance sans nom dans la source ; le titre est le nom que Lean lui donne.

```lean
/-- Decidability of the preconditions of the concurrent `writeShared` (C35, C38–C40). -/
instance (ks : KShared) [DecidablePred ks.toK.SharedMutable] (s : SC) (c a : Nat)
    (region : List Nat) (ord : Option MemOrder) (kind : WriteKind) :
    Decidable (WriteSharedCPre ks s c a region ord kind) :=
  decidable_of_iff (WriteSharedPre ks.toK (s.view c) a region ∧
    WriteDisciplineOK ks region ord kind ∧
    (kind ≠ .store → ∀ l ∈ region, (s.view c).I l = .init))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩
```

###### `kernelStep?`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 95 à 116.

```lean
/-- The resulting state of an inherited operation executed by `c`, when the check finds its
preconditions (Spec 1 §60–§75; C2). -/
def kernelStep? : KernelOp → Nat → SC → Option SC
  | .derive src region m, c, s =>
    if DerivePre (s.view c) src region m then some (s.set (deriveEff (s.view c) src region m))
    else none
  | .release a, c, s =>
    if ReleasePre (s.view c) a then some (s.set (releaseEff (s.view c) a)) else none
  | .read a ls, c, s => if Read3Pre (s.view c) a ls then some (s.set (s.view c)) else none
  | .write a ls, c, s =>
    if Write3Pre (s.view c) a ls then some (s.set (write3Eff (s.view c) ls)) else none
  | .pin p, c, s => if PinPre (s.view c) p then some (s.set (pinEff (s.view c) p)) else none
  | .alloc pr ow ls, c, s =>
    if AllocStatic ks.toK (s.view c) pr ow ls ∧ ks.toK.Satisfiable pr ls (s.view c) then
      some (s.set (allocEff (s.view c) ow ls))
    else none
  | .transfer src dst, c, s =>
    if TransferPreC ks.toK s c src dst then some (transferEffC s c src dst) else none
  | .store a p, c, s => if StorePreC s c a p then some (storeEffC s c a p) else none
  | .enter ps ls, c, s => if EnterPreC s c ps ls then some (enterEffC s c ps ls) else none
  | .exit, c, s => if ExitPreC ks.toK s c then some (exitEffC s c) else none
  | _, _, _ => none
```

###### `refStep?`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 181 à 224.

```lean
/-- The resulting state of a request of context `c` with its observation, when the check finds
its preconditions. -/
def refStep? : (r : RefReq) → Nat → RefObs r → RefState → Option RefState
  | .kernel op, c, _, st => (kernelStep? ks op c st.1).map fun s' => (s', st.2.1, st.2.2)
  | .spawn ps ls, c, _, st =>
    if SpawnPre st.1 c ps ls then some (spawnEff st.1 c ps ls, st.2.1, st.2.2) else none
  | .terminate, c, _, st =>
    if TermPre ks.toK st.1 c then some (termEffC st.1 c, st.2.1, st.2.2) else none
  | .join d, c, _, st =>
    if st.1.Live c ∧ OptP (st.1.C[d]?) (fun x => x.life = .done) False then some st else none
  | .newMutex g, c, _, st =>
    if NewMutexPre ks.toK L st.2.2 st.1 st.2.1 c g then
      some (st.1, st.2.1 ++ [⟨g, none⟩], st.2.2)
    else none
  | .acquire i, c, _, st =>
    match st.2.1[i]? with
    | some e =>
      if EntryAuth L st.1 e (st.1.view c).top ∧
          DeriveSyncPre (libKC ks L) st.2.1 st.1 c e.guarded then
        some (deriveSyncEff st.1 c e.guarded,
          st.2.1.set i { e with grant := some st.1.A.length }, st.2.2)
      else none
    | none => none
  | .readShared a l ord, c, _, st => if ReadSharedPre ks st.1 c a l ord then some st else none
  | .writeShared a region ord kind, c, _, st =>
    if WriteSharedCPre ks st.1 c a region ord kind then
      some (writeSharedCEff st.1 c region, st.2.1, st.2.2)
    else none
  | .cas a l succ fail, c, br, st =>
    if CasOrdersOK succ fail then
      match br with
      | .success v =>
        if WriteSharedCPre ks st.1 c a [l] (some succ) (.rmw v) then
          some (writeSharedCEff st.1 c [l], st.2.1, st.2.2)
        else none
      | .failure _ => if ReadSharedPre ks st.1 c a l fail then some st else none
    else none
  | .deriveSync _, _, _, _ => none
  | .unlock _, _, _, _ => none
  | .resetLock _, _, _, _ => none
  | .spawnVal _ _ _, _, _, _ => none
  | .newArena _ _, _, _, _ => none
  | .issue _ _ _, _, _, _ => none
  | .reset _, _, _, _ => none
```

###### `refFail?`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 303 à 308.

```lean
/-- The `fail` of `alloc` (Spec 1 §71), as a Boolean; the check does not cover the `fail` of
`issue`. -/
def refFail? : (r : RefReq) → Nat → RefObs r → RefState → Bool
  | .kernel (.alloc pr ow ls), c, _, st =>
    decide (AllocStatic ks.toK (st.1.view c) pr ow ls ∧ ¬ ks.toK.Satisfiable pr ls (st.1.view c))
  | _, _, _, _ => false
```

###### `refIExec`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 323 à 328.

```lean
/-- The executable check of the reference instance. -/
def refIExec : IExec (refInterface ks L) where
  step? := refStep? ks L
  fail? := refFail? ks
  step?_sound := refStep?_sound ks L
  fail?_sound := refFail?_sound ks
```

###### `refPick`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 334 à 352.

```lean
/-- The observation a move supplies: the value `v` for a `readShared`; for a compare-and-exchange,
the success branch when `succ` holds, the failure branch otherwise, with the value `v`. -/
def refPick (v : Nat) (succ : Bool) : (r : RefReq) → RefObs r
  | .readShared .. => v
  | .cas .. => if succ then CasBranch.success v else CasBranch.failure v
  | .kernel _ => ()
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
  | .writeShared .. => ()
```

###### `mv`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 354 à 358.

```lean
/-- A move of context `c` supplying the value `v` (and the failure branch) where an observation is
needed. -/
def mv (ks : KShared) (L : MutexLayout) (c : Nat) (v : Nat := 0) (succ : Bool := false) :
    Move (refInterface ks L) :=
  ⟨c, refPick v succ⟩
```

##### `formal/Ern/ControlFlow/WitnessBase.lean`

###### `refFallible`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 27 à 29.

```lean
/-- The realization-fallible requests of the witnesses: `enterFrame`, `spawn` and by-value
`spawn` (B1.3.5; Spec 1 §72; C4, C5). -/
def refFallible (r : RefReq) : Prop := refKind r = .enter ∨ refKind r = .create
```

###### `instDecidablePredRefReqRefFallible`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 31 à 32. Instance sans nom dans la source ; le titre est le nom que Lean lui donne.

```lean
/-- Decidability of `refFallible` (B1.3.5). -/
instance : DecidablePred refFallible := fun r => by unfold refFallible; infer_instance
```

###### `availFor`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 34 à 40.

```lean
/-- Realization parameters where the realization of the fallible requests is available exactly for
the contexts satisfying `ok` (B1.3.5): availability is a parameter of the execution context. -/
def availFor (ks : KShared) (L : MutexLayout) (ok : Nat → Bool) :
    RealParams (refInterface ks L) where
  fallible := refFallible
  avail _ c _ := ok c = true
  fallible_kind _ h := h
```

###### `instDecidablePredReqRefInterfaceFallibleAvailFor`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 42 à 44. Instance sans nom dans la source ; le titre est le nom que Lean lui donne.

```lean
/-- Decidability of the fallible requests of `availFor` (B1.3.5). -/
instance (ok : Nat → Bool) : DecidablePred (availFor ks L ok).fallible :=
  fun r => inferInstanceAs (Decidable (refFallible r))
```

###### `instDecidableAvailAvailFor`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 46 à 48. Instance sans nom dans la source ; le titre est le nom que Lean lui donne.

```lean
/-- Decidability of the availability of `availFor` (B1.3.5). -/
instance (ok : Nat → Bool) : ∀ r c st, Decidable ((availFor ks L ok).avail r c st) :=
  fun _ c _ => inferInstanceAs (Decidable (ok c = true))
```

###### `availAll`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 50 à 52.

```lean
/-- Realization always available. -/
abbrev availAll (ks : KShared) (L : MutexLayout) : RealParams (refInterface ks L) :=
  availFor ks L fun _ => true
```

###### `rq`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 60 à 65.

```lean
/-- An operation with a fixed ordinary request, no written value, an optional binding of its
observation, and a failure handling (`trap` by default). -/
def rq (ks : KShared) (L : MutexLayout) (r : RefReq) (hr : refKind r = .plain := by rfl)
    (x : Option Nat := none) (h : Handler (refInterface ks L) := .trap) :
    Prog (refInterface ks L) :=
  .op (fun _ => ⟨r, hr⟩) (fun _ => 0) x h
```

###### `fr`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 67 à 71.

```lean
/-- A `frame` with a fixed entry request `enterFrame(ps, ls)` (Spec 1 §72). -/
def fr (ks : KShared) (L : MutexLayout) (ps : List Nat) (ls : LocalShape)
    (h : Handler (refInterface ks L)) (body : Prog (refInterface ks L)) :
    Prog (refInterface ks L) :=
  .frame (fun _ => ⟨.kernel (.enter ps ls), rfl⟩) h body
```

###### `sp`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 73 à 77.

```lean
/-- A `spawn` with a fixed creation request `spawn(ps, ls)` (C4). -/
def sp (ks : KShared) (L : MutexLayout) (ps : List Nat) (ls : LocalShape)
    (h : Handler (refInterface ks L)) (body : Prog (refInterface ks L)) (x : Option Nat := none) :
    Prog (refInterface ks L) :=
  .spawn (fun _ => ⟨.spawn ps ls, rfl⟩) h body x
```

###### `seqs`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 79 à 84.

```lean
/-- A sequence of programs. -/
def seqs (ks : KShared) (L : MutexLayout) : List (Prog (refInterface ks L)) →
    Prog (refInterface ks L)
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqs ks L ps)
```

###### `mvs`

`formal/Ern/ControlFlow/WitnessBase.lean`, lignes 86 à 88.

```lean
/-- `n` moves of context `c`, with the trivial observation. -/
def mvs (ks : KShared) (L : MutexLayout) (c n : Nat) : List (Move (refInterface ks L)) :=
  List.replicate n (mv ks L c)
```

##### `formal/Ern/ControlFlow/WitnessOutcomes.lean`

###### `W3.prog`

`formal/Ern/ControlFlow/WitnessOutcomes.lean`, lignes 147 à 154.

```lean
/-- The reference mutex of `WitnessMutex` (C13), a context created with an `Observe` authority over
the mutex value, which requests `acquire`; then the creator requests `acquire`. -/
def prog : Prog (refInterface kMutex mutexLayout) :=
  seqs kMutex mutexLayout [rq kMutex mutexLayout (.kernel (.derive 1 [3] .modify)),
    rq kMutex mutexLayout (.kernel (.store 2 1)), rq kMutex mutexLayout (.newMutex 2),
    rq kMutex mutexLayout (.kernel (.derive 0 [1, 2] .observe)),
    sp kMutex mutexLayout [3] [] .trap (rq kMutex mutexLayout (.acquire 0)),
    rq kMutex mutexLayout (.acquire 0)]
```

###### `W3.final`

`formal/Ern/ControlFlow/WitnessOutcomes.lean`, lignes 156 à 160.

```lean
/-- The configuration after a schedule. -/
def final (ms : List (Move (refInterface kMutex mutexLayout))) (pol : TrapPolicy) :
    Config (refInterface kMutex mutexLayout) :=
  (refIExec kMutex mutexLayout).final (availAll kMutex mutexLayout) pol
    (refInit kMutex mutexLayout mutexStatics prog) ms
```

###### `W3.setup`

`formal/Ern/ControlFlow/WitnessOutcomes.lean`, lignes 162 à 163.

```lean
/-- The creator builds the mutex, creates context 1 and reaches its `acquire`. -/
def setup : List (Move (refInterface kMutex mutexLayout)) := mvs kMutex mutexLayout 0 15
```

###### `kAlloc`

`formal/Ern/ControlFlow/WitnessOutcomes.lean`, lignes 257 à 261.

```lean
/-- A contract without `SharedMutable` leaf whose provider satisfies every request (`sat = true`)
or none (Spec 1 §71, §80): the test contract of `Corpus.MM23H`. -/
abbrev kAlloc (sat : Bool) : KShared :=
  { toK := Ern.Corpus.MM23H.KT {} false sat, SharedDiscipline := fun _ => none,
    CompositeContract := fun _ => none }
```

###### `W8.prog`

`formal/Ern/ControlFlow/WitnessOutcomes.lean`, lignes 447 à 453.

```lean
/-- A `frame` with one local, written, then an `alloc` that fails (the provider satisfies no
request), with the failure handling `h`. -/
def prog (h : Handler (refInterface (kAlloc false) mutexLayout)) :
    Prog (refInterface (kAlloc false) mutexLayout) :=
  fr (kAlloc false) mutexLayout [] [(none, 0)] (.cont .skip)
    (.seq (rq (kAlloc false) mutexLayout (.kernel (.write 1 [1])))
      (rq (kAlloc false) mutexLayout (.kernel (.alloc 1 1 [(none, 0)])) (h := h)))
```

###### `W8.init`

`formal/Ern/ControlFlow/WitnessOutcomes.lean`, lignes 455 à 458.

```lean
/-- The initial configuration. -/
def init (h : Handler (refInterface (kAlloc false) mutexLayout)) :
    Config (refInterface (kAlloc false) mutexLayout) :=
  refInit (kAlloc false) mutexLayout frameStatics (prog h)
```

###### `W8.final`

`formal/Ern/ControlFlow/WitnessOutcomes.lean`, lignes 460 à 464.

```lean
/-- The configuration after `n` steps of context 0. -/
def final (h : Handler (refInterface (kAlloc false) mutexLayout)) (n : Nat) (pol : TrapPolicy) :
    Config (refInterface (kAlloc false) mutexLayout) :=
  (refIExec (kAlloc false) mutexLayout).final (availAll (kAlloc false) mutexLayout) pol (init h)
    (mvs (kAlloc false) mutexLayout 0 n)
```

##### `formal/Ern/ControlFlow/WitnessParallel.lean`

###### `W9.statics`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 21 à 24.

```lean
/-- Statics (Spec 1 §47): the buffer (place 0) with two `Init` leaves (places 1 and 2); its root
authority 0 is held by frame 0. -/
def statics : Statics :=
  [((none, none, 0), false), ((some 0, none, 0), true), ((some 0, none, 0), true)]
```

###### `W9.body₁`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 26 à 28.

```lean
/-- The first created context writes its leaf through the authority it received. -/
def body₁ : Prog (refInterface kFrames mutexLayout) :=
  rq kFrames mutexLayout (.kernel (.write 1 [1]))
```

###### `W9.body₂`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 30 à 33.

```lean
/-- The second created context enters and exits a `frame`, whose failure handling is `trap`, then
writes its leaf. -/
def body₂ : Prog (refInterface kFrames mutexLayout) :=
  .seq (fr kFrames mutexLayout [] [] .trap .skip) (rq kFrames mutexLayout (.kernel (.write 2 [2])))
```

###### `W9.prog`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 35 à 44.

```lean
/-- The parent: one `Modify` authority by leaf (O1), one created context by leaf (C4), the `join`
of both (C8), then a write of the whole buffer through its root authority (O10). -/
def prog : Prog (refInterface kFrames mutexLayout) :=
  seqs kFrames mutexLayout [rq kFrames mutexLayout (.kernel (.derive 0 [1] .modify)),
    rq kFrames mutexLayout (.kernel (.derive 0 [2] .modify)),
    sp kFrames mutexLayout [1] [] .trap body₁ (some 0),
    sp kFrames mutexLayout [2] [] .trap body₂ (some 1),
    .op (fun env => ⟨.join (env 0), rfl⟩) (fun _ => 0) none .trap,
    .op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap,
    rq kFrames mutexLayout (.kernel (.write 0 [1, 2]))]
```

###### `W9.P₂`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 46 à 48.

```lean
/-- The realization of a frame entry is unavailable for context 2 only (B1.3.5). -/
abbrev P₂ : RealParams (refInterface kFrames mutexLayout) :=
  availFor kFrames mutexLayout fun c => c != 2
```

###### `W9.init`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 50 à 52.

```lean
/-- The initial configuration. -/
def init : Config (refInterface kFrames mutexLayout) :=
  refInit kFrames mutexLayout statics prog
```

###### `W9.toJoin`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 54 à 55.

```lean
/-- The parent creates both contexts and reaches its first `join`. -/
def toJoin : List (Move (refInterface kFrames mutexLayout)) := mvs kFrames mutexLayout 0 13
```

###### `W9.trap₂`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 57 à 58.

```lean
/-- Context 2 reaches its frame entry, whose realization fails: it traps. -/
def trap₂ : List (Move (refInterface kFrames mutexLayout)) := mvs kFrames mutexLayout 2 2
```

###### `W9.others`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 60 à 63.

```lean
/-- Context 1 writes and terminates (C7); the parent takes its first `join` and reaches the
second. -/
def others : List (Move (refInterface kFrames mutexLayout)) :=
  mvs kFrames mutexLayout 1 2 ++ mvs kFrames mutexLayout 0 3
```

###### `W9.final`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 65 à 68.

```lean
/-- The configuration after a schedule, context 2 failing its frame entry. -/
def final (ms : List (Move (refInterface kFrames mutexLayout))) (pol : TrapPolicy) :
    Config (refInterface kFrames mutexLayout) :=
  (refIExec kFrames mutexLayout).final P₂ pol init ms
```

###### `W9.twinSched`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 70 à 74.

```lean
/-- The schedule of the twin: no realization fails; both created contexts terminate, the parent
takes both `join`s and writes the buffer. -/
def twinSched : List (Move (refInterface kFrames mutexLayout)) :=
  toJoin ++ mvs kFrames mutexLayout 1 2 ++ mvs kFrames mutexLayout 2 7 ++
    mvs kFrames mutexLayout 0 6
```

###### `W9.twinFinal`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 76 à 78.

```lean
/-- The last configuration of the twin. -/
def twinFinal (pol : TrapPolicy) : Config (refInterface kFrames mutexLayout) :=
  (refIExec kFrames mutexLayout).final (availAll kFrames mutexLayout) pol init twinSched
```

##### `formal/Ern/ControlFlow/LocalSoundness.lean`

###### `writesOf`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 43 à 48.

```lean
/-- The leaves an operation step writes with the value kept beside it: the region of a concurrent
`writeShared`, the leaf of a successful compare-and-exchange (C39). -/
def writesOf : StepLabel (refInterface ks L) → List (Nat × Nat)
  | .op _ (.writeShared _ region _ _) _ w => region.map fun l => (l, w)
  | .op _ (.cas _ l _ _) (.success _) w => [(l, w)]
  | _ => []
```

###### `readOf`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 50 à 53.

```lean
/-- The leaf and the value a `readShared` step observes (C37). -/
def readOf : StepLabel (refInterface ks L) → Option (Nat × Nat)
  | .op _ (.readShared _ l _) v _ => some (l, v)
  | _ => none
```

###### `PriorWriteFrom`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 55 à 62.

```lean
/-- `PriorWrite` from the earlier writes `ws`. -/
def PriorWriteFrom (ws : List (Nat × Nat)) :
    List (StepLabel (refInterface ks L) × Config (refInterface ks L)) → Prop
  | [] => True
  | (l, _) :: tr =>
    (match readOf l with
      | some lv => lv ∈ ws
      | none => True) ∧ PriorWriteFrom (writesOf l ++ ws) tr
```

###### `instDecidablePriorWriteFrom`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 70 à 81.

```lean
/-- Decidability of `PriorWriteFrom` on a trace (device for B1.1.9). -/
instance instDecidablePriorWriteFrom : (ws : List (Nat × Nat)) →
    (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))) →
    Decidable (PriorWriteFrom ws tr)
  | _, [] => isTrue trivial
  | ws, (l, _) :: tr =>
    haveI := instDecidablePriorWriteFrom (writesOf l ++ ws) tr
    haveI : Decidable (match readOf l with
        | some lv => lv ∈ ws
        | none => True) := by
      cases readOf l <;> infer_instance
    inferInstanceAs (Decidable (_ ∧ _))
```

###### `instDecidablePriorWrite`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 83 à 85. Instance sans nom dans la source ; le titre est le nom que Lean lui donne.

```lean
/-- Decidability of `PriorWrite` on a trace (device for B1.1.9). -/
instance (tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))) :
    Decidable (PriorWrite tr) := by unfold PriorWrite; infer_instance
```

###### `W10.kA`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 110 à 112.

```lean
/-- The contract: the leaf `u` (place 0) is `SharedMutable`, of discipline `Atomic(4, 4)`. -/
abbrev kA : KShared := testKS [0] (fun l => if l = 0 then some (.atomic 4 4) else none)
  (fun _ => none)
```

###### `W10.statics`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 114 à 118.

```lean
/-- Statics (Spec 1 §47): `u` (place 0, `Init`); the buffer (place 1) with two `Init` leaves
(places 2 and 3). Root authorities 0 (of `u`) and 1 (of the buffer), held by frame 0. -/
def statics : Statics :=
  [((none, none, 0), true), ((none, none, 0), false), ((some 1, none, 0), true),
    ((some 1, none, 0), true)]
```

###### `W10.write`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 120 à 122.

```lean
/-- `writeShared(u, v)`: an atomic store on `u`; the written value is kept beside the step. -/
def write (v : Env → Nat) : Prog (refInterface kA mutexLayout) :=
  .op (fun _ => ⟨.writeShared 0 [0] (some .relaxed) .store, rfl⟩) v none .trap
```

###### `W10.read`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 124 à 126.

```lean
/-- `x := readShared(u)`: the observed value is bound to the variable `x`. -/
def read (x : Nat) : Prog (refInterface kA mutexLayout) :=
  .op (fun _ => ⟨.readShared 0 0 .relaxed, rfl⟩) (fun _ => 0) (some x) .trap
```

###### `W10.readBuf`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 128 à 130.

```lean
/-- `read` of the leaf of index `x` of the buffer, `x` being the value of the variable 0. -/
def readBuf : Prog (refInterface kA mutexLayout) :=
  .op (fun env => ⟨.kernel (.read 1 [2 + env 0]), rfl⟩) (fun _ => 0) none .trap
```

###### `W10.progA`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 132 à 135.

```lean
/-- Program (a): `writeShared(u, v); x := readShared(u); if x < 2 then read(buffer[x])`. -/
def progA (v : Nat) : Prog (refInterface kA mutexLayout) :=
  .seq (write fun _ => v)
    (.seq (read 0) (.ite (fun env => decide (env 0 < 2)) readBuf .skip))
```

###### `W10.progB`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 137 à 139.

```lean
/-- Program (b): the same without the test. -/
def progB (v : Nat) : Prog (refInterface kA mutexLayout) :=
  .seq (write fun _ => v) (.seq (read 0) readBuf)
```

###### `W10.progC`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 141 à 145.

```lean
/-- Program (c): `d := spawn(skip); writeShared(u, d); x := readShared(u); join(x)`. -/
def progC : Prog (refInterface kA mutexLayout) :=
  .seq (sp kA mutexLayout [] [] .trap .skip (some 0))
    (.seq (write fun env => env 0)
      (.seq (read 1) (.op (fun env => ⟨.join (env 1), rfl⟩) (fun _ => 0) none .trap)))
```

###### `W10.final`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 147 à 152.

```lean
/-- The configuration after a schedule of a program. -/
def final (p : Prog (refInterface kA mutexLayout))
    (ms : List (Move (refInterface kA mutexLayout))) (pol : TrapPolicy) :
    Config (refInterface kA mutexLayout) :=
  (refIExec kA mutexLayout).final (availAll kA mutexLayout) pol
    (refInit kA mutexLayout statics p) ms
```

###### `W10.trace`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 154 à 159.

```lean
/-- The trace of that run. -/
def trace (p : Prog (refInterface kA mutexLayout))
    (ms : List (Move (refInterface kA mutexLayout))) (pol : TrapPolicy) :
    List (StepLabel (refInterface kA mutexLayout) × Config (refInterface kA mutexLayout)) :=
  (refIExec kA mutexLayout).trace (availAll kA mutexLayout) pol
    (refInit kA mutexLayout statics p) ms
```

###### `W10.schedB`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 161 à 163.

```lean
/-- Context 0 writes, reads the value `x`, and reaches its next request. -/
def schedB (x : Nat) : List (Move (refInterface kA mutexLayout)) :=
  mvs kA mutexLayout 0 4 ++ [mv kA mutexLayout 0 x] ++ mvs kA mutexLayout 0 1
```

###### `W10.schedC`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 165 à 168.

```lean
/-- Context 0 creates context 1, writes its identity, reads the value `x`, and reaches its
`join`. -/
def schedC (x : Nat) : List (Move (refInterface kA mutexLayout)) :=
  mvs kA mutexLayout 0 7 ++ [mv kA mutexLayout 0 x] ++ mvs kA mutexLayout 0 1
```

###### `W10.afterSpawn`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 226 à 229.

```lean
/-- The moves of the creator between its `spawn` and its `join`, the read observing the written
value 1. -/
def afterSpawn : List (Move (refInterface kA mutexLayout)) :=
  List.replicate 7 (mv kA mutexLayout 0 1)
```

###### `W10.interleaving`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 231 à 236.

```lean
/-- The schedule where the two moves of the created context (its body, then `terminate`) come
after `i` and `j` of those moves of the creator. -/
def interleaving (i j : Nat) : List (Move (refInterface kA mutexLayout)) :=
  mvs kA mutexLayout 0 2 ++ afterSpawn.take i ++ [mv kA mutexLayout 1] ++
    (afterSpawn.drop i).take (j - i) ++ [mv kA mutexLayout 1] ++ afterSpawn.drop j ++
    [mv kA mutexLayout 0 1]
```

###### `W10.interleavings`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 238 à 241.

```lean
/-- The 36 complete interleavings of program (c) in which the read observes the written value. -/
def interleavings : List (List (Move (refInterface kA mutexLayout))) :=
  (List.range 8).flatMap fun i =>
    ((List.range 8).filter fun j => decide (i ≤ j)).map fun j => interleaving i j
```

###### `W10.interleavingOK`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 243 à 250.

```lean
/-- One interleaving is a run satisfying `PriorWrite` in which every scheduled request is taken and
both contexts finish. -/
def interleavingOK (pol : TrapPolicy) (ms : List (Move (refInterface kA mutexLayout))) : Bool :=
  (refIExec kA mutexLayout).ok (availAll kA mutexLayout) pol (refInit kA mutexLayout statics progC)
      ms &&
    decide (PriorWrite (trace progC ms pol)) &&
    decide ((final progC ms pol).status? 0 = some .finished) &&
    decide ((final progC ms pol).status? 1 = some .finished)
```

##### `formal/Ern/ControlFlow/WitnessGraphs.lean`

###### `W11.sched`

`formal/Ern/ControlFlow/WitnessGraphs.lean`, lignes 30 à 32.

```lean
/-- The schedule: the creator builds the mutex and creates context 1, which takes the mutex. -/
def sched : List (Move (refInterface kMutex mutexLayout)) :=
  W3.setup ++ [mv kMutex mutexLayout 1]
```

###### `W11.tr`

`formal/Ern/ControlFlow/WitnessGraphs.lean`, lignes 34 à 38.

```lean
/-- The trace of the pre-execution. -/
def tr : List (StepLabel (refInterface kMutex mutexLayout) ×
    Config (refInterface kMutex mutexLayout)) :=
  (refIExec kMutex mutexLayout).trace (availAll kMutex mutexLayout) .localStop
    (refInit kMutex mutexLayout mutexStatics W3.prog) sched
```

###### `W11.final`

`formal/Ern/ControlFlow/WitnessGraphs.lean`, lignes 40 à 41.

```lean
/-- Its last configuration. -/
def final : Config (refInterface kMutex mutexLayout) := W3.final sched .localStop
```

###### `W11.st₀`

`formal/Ern/ControlFlow/WitnessGraphs.lean`, lignes 43 à 44.

```lean
/-- The initial state (Spec 1 §47). -/
def st₀ : RefState := (SC.ofS3 (S3.init mutexStatics), [], [])
```

###### `W11.G`

`formal/Ern/ControlFlow/WitnessGraphs.lean`, lignes 46 à 57.

```lean
/-- The event graph: the events of the six operation steps, the marker `start(1)`, and a read of
the controller (unit 2) by context 0, after its `spawn`. With `fromAcq`, that read observes the
value 1 written by the `acquire` of context 1; otherwise, the value 0 written by `newMutex`. -/
def G (fromAcq : Bool) : ListGraph 8 Nat Nat Nat Unit where
  ev i := match i.val with
    | 0 => pureEv 0 0 | 1 => pureEv 0 1 | 2 => nmEv 0 2 | 3 => pureEv 0 3
    | 4 => lifeEv 0 4 0 (.spawn 1) | 5 => lifeEv 1 4 1 (.start 1) | 6 => acqEv 1 5 .acquire
    | _ => ⟨0, ⟨6, 0⟩,
        .marks (some (.atomic 2 .relaxed (.read (if fromAcq then 1 else 0)))) none⟩
  uRange _ := ⟨8, 8⟩
  rf := [(2, 6), (if fromAcq then (6, 7) else (2, 7))]
  mo := [(2, 6)]
```

###### `W11.K`

`formal/Ern/ControlFlow/WitnessGraphs.lean`, lignes 59 à 61.

```lean
/-- The correspondence: the events of the six steps and the marker `start(1)`; the eighth event is
the event of no step. -/
def K : StepEvents (Fin 8) := listK [0, 1, 2, 3, 4, 6] [(1, 5)] []
```

##### `formal/Ern/ControlFlow/Counterexamples.lean`

###### `noRealFail`

`formal/Ern/ControlFlow/Counterexamples.lean`, lignes 47 à 51.

```lean
/-- Realization parameters without any fallible request. -/
def noRealFail (I : OpInterface) : RealParams I where
  fallible _ := False
  avail _ _ _ := True
  fallible_kind _ h := h.elim
```

###### `exitFailsCfg`

`formal/Ern/ControlFlow/Counterexamples.lean`, lignes 61 à 63.

```lean
/-- Context 0 has completed the body of an entered `frame`: it is in front of the exit request. -/
def exitFailsCfg : Config exitFails :=
  ⟨(), [(0, ⟨.ret, [.frame], Env.empty, false⟩)]⟩
```

###### `staleThread`

`formal/Ern/ControlFlow/Counterexamples.lean`, lignes 148 à 149.

```lean
/-- The control state of context 0, which has finished. -/
def staleThread : Thread staleIdentity := ⟨.ret, [], Env.empty, false⟩
```

###### `staleCfg`

`formal/Ern/ControlFlow/Counterexamples.lean`, lignes 151 à 154.

```lean
/-- Context 0 has finished; context 1 is in front of a context creation. -/
def staleCfg : Config staleIdentity :=
  ⟨(), [(0, staleThread),
    (1, ⟨.run (.spawn (fun _ => ⟨ReqKind.create, rfl⟩) .trap .skip none), [], Env.empty, false⟩)]⟩
```

#### A.2.4 Fermeture : énoncés

Six énoncés entrent par la fermeture : une définition reproduite les utilise dans une preuve
qu'elle contient. Ils sont donnés dans la forme des énoncés.

| Énoncé | Définition reproduite qui l'utilise |
|---|---|
| `someTrapped_iff`, `trappedB_iff` | instance `Decidable cfg.SomeTrapped` (`Policy.lean`, ligne 91) |
| `isAtomicB_iff` | instance `Decidable (ReadSharedPre …)` (`RefExecutor.lean`, ligne 38) |
| `rmwOKB_iff` | instance `Decidable (WriteDisciplineOK …)` (`RefExecutor.lean`, ligne 72) |
| `refStep?_sound`, `refFail?_sound` | `refIExec` (`RefExecutor.lean`, ligne 323) |

##### `someTrapped_iff`

`formal/Ern/ControlFlow/Policy.lean`, lignes 71 à 73 (déclaration : jusqu'à la ligne 75). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- `SomeTrapped` read on the listed contexts. -/
theorem someTrapped_iff (cfg : Config I) : cfg.SomeTrapped ↔
    ∃ c ∈ cfg.threads.map (·.1), ∃ th, cfg.thr c = some th ∧ th.trapped = true :=
```

Sortie de `#check @Ern.ControlFlow.someTrapped_iff` :

```text
@someTrapped_iff : ∀ {I : OpInterface} (cfg : Config I),
  cfg.SomeTrapped ↔ ∃ c, c ∈ List.map (fun x => x.fst) cfg.threads ∧ ∃ th, cfg.thr c = some th ∧ th.trapped = true
```

##### `trappedB_iff`

`formal/Ern/ControlFlow/Policy.lean`, lignes 83 à 85 (déclaration : jusqu'à la ligne 89). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- `Config.trappedB` reads the trap of a context (B1.2.8). -/
theorem trappedB_iff (cfg : Config I) (c : Nat) :
    cfg.trappedB c = true ↔ ∃ th, cfg.thr c = some th ∧ th.trapped = true :=
```

Sortie de `#check @Ern.ControlFlow.trappedB_iff` :

```text
@trappedB_iff : ∀ {I : OpInterface} (cfg : Config I) (c : Nat),
  cfg.trappedB c = true ↔ ∃ th, cfg.thr c = some th ∧ th.trapped = true
```

##### `isAtomicB_iff`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 30 à 33 (déclaration : jusqu'à la ligne 36). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- `isAtomicB` reads the discipline `Atomic(size, align)` of a leaf (C35). -/
theorem isAtomicB_iff (ks : KShared) (l : Nat) :
    isAtomicB (ks.SharedDiscipline l) = true ↔
      ∃ sz al, ks.SharedDiscipline l = some (.atomic sz al) :=
```

Sortie de `#check @Ern.ControlFlow.isAtomicB_iff` :

```text
isAtomicB_iff : ∀ (ks : KShared) (l : Nat),
  isAtomicB (ks.SharedDiscipline l) = true ↔ ∃ sz al, ks.SharedDiscipline l = some (Discipline.atomic sz al)
```

##### `rmwOKB_iff`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 55 à 57 (déclaration : jusqu'à la ligne 70). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- `rmwOKB` reads the discipline acceptance of an RMW (C39). -/
theorem rmwOKB_iff (ks : KShared) (region : List Nat) (ord : Option MemOrder) (v : Nat) :
    WriteDisciplineOK ks region ord (.rmw v) ↔ rmwOKB ks region ord v = true :=
```

Sortie de `#check @Ern.ControlFlow.rmwOKB_iff` :

```text
rmwOKB_iff : ∀ (ks : KShared) (region : List Nat) (ord : Option MemOrder) (v : Nat),
  WriteDisciplineOK ks region ord (WriteKind.rmw v) ↔ rmwOKB ks region ord v = true
```

##### `refStep?_sound`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 226 à 228 (déclaration : jusqu'à la ligne 301). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- Every result of `refStep?` is a labelled step of the reference machine. -/
theorem refStep?_sound {r : RefReq} {c : Nat} {o : RefObs r} {st st' : RefState}
    (h : refStep? ks L r c o st = some st') : LStep ks L (refLabel r c o) st st' :=
```

Sortie de `#check @Ern.ControlFlow.refStep?_sound` :

```text
refStep?_sound : ∀ (ks : KShared) (L : MutexLayout) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 : (p : Nat) → (ls : LocalShape) → (s : S3) → Decidable (ks.Satisfiable p ls s)] {r : RefReq} {c : Nat}
  {o : RefObs r} {st st' : RefState}, refStep? ks L r c o st = some st' → LStep ks L (refLabel r c o) st st'
```

##### `refFail?_sound`

`formal/Ern/ControlFlow/RefExecutor.lean`, lignes 310 à 313 (déclaration : jusqu'à la ligne 321). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
omit [DecidablePred ks.toK.Pinned] in
/-- Every `true` of `refFail?` is a request of class `fail` (Spec 1 §58, §71). -/
theorem refFail?_sound {r : RefReq} {c : Nat} {o : RefObs r} {st : RefState}
    (h : refFail? ks r c o st = true) : refFail ks r c st :=
```

Sortie de `#check @Ern.ControlFlow.refFail?_sound` :

```text
refFail?_sound : ∀ (ks : KShared) [inst : DecidablePred ks.SharedMutable]
  [inst_1 : (p : Nat) → (ls : LocalShape) → (s : S3) → Decidable (ks.Satisfiable p ls s)] {r : RefReq} {c : Nat}
  {o : RefObs r} {st : RefState}, refFail? ks r c o st = true → refFail ks r c st
```

### A.3 Les quatorze énoncés

Dans l'ordre de la demande.

#### Énoncé 1

##### `kstep_ctl_state`

`formal/Ern/ControlFlow/Steps.lean`, lignes 51 à 56 (déclaration : jusqu'à la ligne 60). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.8**: a control step, that is a step that is not an operation step, leaves the state of
the interface unchanged. This covers the failure steps and the passage of a context to a trap
(B1.2.8). Fragment: every interface, every realization parameters; the statement does not read the
policy. -/
theorem kstep_ctl_state {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (hl : ¬ l.IsOp) : cfg'.st = cfg.st :=
```

Sortie de `#check @Ern.ControlFlow.kstep_ctl_state` :

```text
@kstep_ctl_state : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → ¬l.IsOp → cfg'.st = cfg.st
```

#### Énoncé 2

##### `proj_lrun`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 85 à 90 (déclaration : jusqu'à la ligne 104). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.8**: the projection of a run on the reference instance is a run of the reference
machine, `LRun ks L`. It does not depend on the realization parameters nor on the policy.
Fragment: every run, from every configuration, hence every pre-execution. -/
theorem proj_lrun {pol : TrapPolicy} {cfg cfg' : Config (refInterface ks L)}
    {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
    (h : Run P pol cfg tr cfg') : LRun ks L cfg.st (projLabels tr) cfg'.st :=
```

Sortie de `#check @Ern.ControlFlow.proj_lrun` :

```text
@proj_lrun : ∀ {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)} {pol : TrapPolicy}
  {cfg cfg' : Config (refInterface ks L)} {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))},
  Run P pol cfg tr cfg' → LRun ks L cfg.st (projLabels tr) cfg'.st
```

##### `proj_named`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 106 à 113 (déclaration : jusqu'à la ligne 137). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.1.8, B1.3.8: the named states of the projection of a run are those of its operation steps:
step `i` of the projection goes from named state `i` to named state `i + 1`. Fragment: every
run. -/
theorem proj_named {pol : TrapPolicy} {cfg cfg' : Config (refInterface ks L)}
    {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
    (h : Run P pol cfg tr cfg') :
    ∀ i lbl, (projLabels tr)[i]? = some lbl →
      LStep ks L lbl (namedStates cfg.st tr i) (namedStates cfg.st tr (i + 1)) :=
```

Sortie de `#check @Ern.ControlFlow.proj_named` :

```text
@proj_named : ∀ {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)} {pol : TrapPolicy}
  {cfg cfg' : Config (refInterface ks L)} {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))},
  Run P pol cfg tr cfg' →
    ∀ (i : Nat) (lbl : Label),
      (projLabels tr)[i]? = some lbl → LStep ks L lbl (namedStates cfg.st tr i) (namedStates cfg.st tr (i + 1))
```

#### Énoncé 3

##### `RealParams.classes`

`formal/Ern/ControlFlow/Interface.lean`, lignes 104 à 109 (déclaration : jusqu'à la ligne 119). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.2.4, B1.3.5: the four classes of a pending request in the control layer, `ok`, `fail`,
`reject` and "legal and not enabled", form a partition, when the two realization parameters are
decidable. Fragment: every interface, every request, context, observation and state. -/
theorem classes [DecidablePred P.fallible] [∀ r c st, Decidable (P.avail r c st)]
    (r : I.Req) (c : Nat) (o : I.Obs r) (st : I.State) :
    ExactlyOne4 (P.Ok r c o st) (P.Fail r c o st) (I.reject r c o st) (I.notEnabled r c o st) :=
```

Sortie de `#check @Ern.ControlFlow.RealParams.classes` :

```text
@RealParams.classes : ∀ {I : OpInterface} (P : RealParams I) [DecidablePred P.fallible]
  [(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)] (r : I.Req) (c : Nat) (o : I.Obs r)
  (st : I.State), ExactlyOne4 (P.Ok r c o st) (P.Fail r c o st) (I.reject r c o st) (I.notEnabled r c o st)
```

##### `refClasses`

`formal/Ern/ControlFlow/Reference.lean`, lignes 463 à 471 (déclaration : jusqu'à la ligne 571). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.2.4 on the reference machine**: for every request, requesting context, observation and
state, exactly one of the four classes applies: a successful step exists (`LStep`), `fail`,
`reject`, legal and not enabled. Existence comes from `requests_have_outcome`, `join_classes` and
`acquire_classes`; the exclusions are those of this module. Fragment: every state, every registry,
every contract `K_C`. -/
theorem refClasses (ks : KShared) (L : MutexLayout) (r : RefReq) (c : Nat) (o : RefObs r)
    (st : RefState) :
    ExactlyOne4 (∃ st', LStep ks L (refLabel r c o) st st') (refFail ks r c st)
      (refReject ks L r c o st) (refNotEnabled L r c st) :=
```

Sortie de `#check @Ern.ControlFlow.refClasses` :

```text
refClasses : ∀ (ks : KShared) (L : MutexLayout) (r : RefReq) (c : Nat) (o : RefObs r) (st : RefState),
  ExactlyOne4 (∃ st', LStep ks L (refLabel r c o) st st') (refFail ks r c st) (refReject ks L r c o st)
    (refNotEnabled L r c st)
```

#### Énoncé 4

##### `RealParams.reject_not_ok_fail`

`formal/Ern/ControlFlow/Interface.lean`, lignes 121 à 124 (déclaration : jusqu'à la ligne 129). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.3.5; Spec 1 §58: a request of class `reject` in the interface is neither `ok` nor `fail` in
the control layer, whatever the realization parameters. Fragment: every interface. -/
theorem reject_not_ok_fail {r : I.Req} {c : Nat} {o : I.Obs r} {st : I.State}
    (h : I.reject r c o st) : ¬ P.Ok r c o st ∧ ¬ P.Fail r c o st :=
```

Sortie de `#check @Ern.ControlFlow.RealParams.reject_not_ok_fail` :

```text
@RealParams.reject_not_ok_fail : ∀ {I : OpInterface} (P : RealParams I) {r : I.Req} {c : Nat} {o : I.Obs r}
  {st : I.State}, I.reject r c o st → ¬P.Ok r c o st ∧ ¬P.Fail r c o st
```

##### `reject_no_step`

`formal/Ern/ControlFlow/Steps.lean`, lignes 79 à 84 (déclaration : jusqu'à la ligne 86). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.5; Spec 1 §58**: a request of class `reject` in the interface has, whatever the
realization parameters, neither an operation step nor a failure step; in particular its context
does not pass to a trap. Fragment: every interface. -/
theorem reject_no_step {cfg : Config I} {c : Nat} {r : I.Req} {o : I.Obs r}
    (hr : I.reject r c o cfg.st) :
    (∀ w cfg', ¬ KStep P cfg (.op c r o w) cfg') ∧ ∀ cfg', ¬ KStep P cfg (.fail c r o) cfg' :=
```

Sortie de `#check @Ern.ControlFlow.reject_no_step` :

```text
@reject_no_step : ∀ {I : OpInterface} {P : RealParams I} {cfg : Config I} {c : Nat} {r : I.Req} {o : I.Obs r},
  I.reject r c o cfg.st →
    (∀ (w : Nat) (cfg' : Config I), ¬KStep P cfg (StepLabel.op c r o w) cfg') ∧
      ∀ (cfg' : Config I), ¬KStep P cfg (StepLabel.fail c r o) cfg'
```

#### Énoncé 5

##### `legalWait_no_step`

`formal/Ern/ControlFlow/Status.lean`, lignes 154 à 157 (déclaration : jusqu'à la ligne 164). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.1; C8, C16**: a context that waits legally has no kernel step, hence no step under
either reading of the scope of a trap. Fragment: every interface. -/
theorem legalWait_no_step {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (hw : cfg.LegalWait l.ctx) : False :=
```

Sortie de `#check @Ern.ControlFlow.legalWait_no_step` :

```text
@legalWait_no_step : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → cfg.LegalWait l.ctx → False
```

##### `kstep_other`

`formal/Ern/ControlFlow/Steps.lean`, lignes 125 à 131 (déclaration : jusqu'à la ligne 145). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.3**: a step of another context changes neither the control state nor the environment
of a context, unless the step creates a context to which the interface gives the identity of that
context. Fragment: every interface; the statement does not read the policy. -/
theorem kstep_other {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg') {d : Nat}
    (hd : d ≠ l.ctx)
    (hfresh : ∀ c r (o : I.Obs r) w, l = .op c r o w → I.kind r = .create → I.newCtx cfg.st ≠ d) :
    cfg'.thr d = cfg.thr d :=
```

Sortie de `#check @Ern.ControlFlow.kstep_other` :

```text
@kstep_other : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' →
    ∀ {d : Nat},
      d ≠ l.ctx →
        (∀ (c : Nat) (r : I.Req) (o : I.Obs r) (w : Nat),
            l = StepLabel.op c r o w → I.kind r = ReqKind.create → I.newCtx cfg.st ≠ d) →
          cfg'.thr d = cfg.thr d
```

##### `kstep_other_ref`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 320 à 328 (déclaration : jusqu'à la ligne 330). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.3 on the reference instance**: in a configuration satisfying `CtxInv`, hence in every
configuration of a pre-execution, a step of another context changes neither the control state nor
the environment of a context: the identity of a created context is not that of an existing one
(C4). Fragment: the reference instance, every realization parameters; the statement does not read
the policy. -/
theorem kstep_other_ref {cfg cfg' : Config (refInterface ks L)}
    {l : StepLabel (refInterface ks L)} (h : KStep P cfg l cfg') (hi : CtxInv cfg) {d : Nat}
    {th : Thread (refInterface ks L)} (hth : cfg.thr d = some th) (hd : d ≠ l.ctx) :
    cfg'.thr d = some th :=
```

Sortie de `#check @Ern.ControlFlow.kstep_other_ref` :

```text
@kstep_other_ref : ∀ {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)}
  {cfg cfg' : Config (refInterface ks L)} {l : StepLabel (refInterface ks L)},
  KStep P cfg l cfg' →
    CtxInv cfg → ∀ {d : Nat} {th : Thread (refInterface ks L)}, cfg.thr d = some th → d ≠ l.ctx → cfg'.thr d = some th
```

#### Énoncé 6

##### `kstep_fail_state`

`formal/Ern/ControlFlow/Steps.lean`, lignes 62 à 65 (déclaration : jusqu'à la ligne 66). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.7**: a failure step leaves the state of the interface unchanged: no step both changes
the state and takes the failure handling. Fragment: every interface. -/
theorem kstep_fail_state {cfg cfg' : Config I} {c : Nat} {r : I.Req} {o : I.Obs r}
    (h : KStep P cfg (.fail c r o) cfg') : cfg'.st = cfg.st :=
```

Sortie de `#check @Ern.ControlFlow.kstep_fail_state` :

```text
@kstep_fail_state : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {c : Nat} {r : I.Req} {o : I.Obs r},
  KStep P cfg (StepLabel.fail c r o) cfg' → cfg'.st = cfg.st
```

##### `kstep_changes_isOp`

`formal/Ern/ControlFlow/Steps.lean`, lignes 68 à 71 (déclaration : jusqu'à la ligne 75). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.3.7: a step that changes the state of the interface is an operation step, whose control
advances by the successful step and never by a failure handling. Fragment: every interface. -/
theorem kstep_changes_isOp {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (hne : cfg'.st ≠ cfg.st) : l.IsOp :=
```

Sortie de `#check @Ern.ControlFlow.kstep_changes_isOp` :

```text
@kstep_changes_isOp : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → cfg'.st ≠ cfg.st → l.IsOp
```

#### Énoncé 7

##### `head_status`

`formal/Ern/ControlFlow/Status.lean`, lignes 90 à 96 (déclaration : jusqu'à la ligne 119). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.2.5**: a control state that satisfies the second form rule has exactly one status: in
front of a control construct, in front of a request, finished, trapped. In front of a request, the
request has exactly one of the four classes at a fixed observation (`RealParams.classes`).
Fragment: every interface. -/
theorem head_status {th : Thread I} (hs : th.scoped = true) :
    ExactlyOne4 (th.head = .ctl) (∃ r h, th.head = .req r h) (th.head = .finished)
      (th.head = .trapped) :=
```

Sortie de `#check @Ern.ControlFlow.head_status` :

```text
@head_status : ∀ {I : OpInterface} {th : Thread I},
  th.scoped = true →
    ExactlyOne4 (th.head = Head.ctl) (∃ r h, th.head = Head.req r h) (th.head = Head.finished) (th.head = Head.trapped)
```

##### `noStepOf_iff`

`formal/Ern/ControlFlow/Status.lean`, lignes 205 à 212 (déclaration : jusqu'à la ligne 243). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.2.5**: for a context that has a control state satisfying the second form rule, "no step"
is equivalent to: finished, trapped, pending request of class `reject`, legal wait, or stopped by
the policy. Fragment: interfaces satisfying `OpInterface.Regular`, decidable realization
parameters; both readings of the scope of a trap. -/
theorem noStepOf_iff (hreg : I.Regular) {pol : TrapPolicy} {cfg : Config I} {c : Nat}
    {th : Thread I} (hth : cfg.thr c = some th) (hs : th.scoped = true) :
    (∀ l cfg', StepLabel.ctx l = c → ¬ Step P pol cfg l cfg') ↔
      cfg.Finished c ∨ cfg.Trapped c ∨ cfg.PendingReject c ∨ cfg.LegalWait c ∨ pol.Halts cfg :=
```

Sortie de `#check @Ern.ControlFlow.noStepOf_iff` :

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

#### Énoncé 8

##### `kstep_det`

`formal/Ern/ControlFlow/Steps.lean`, lignes 160 à 168 (déclaration : jusqu'à la ligne 209). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.1.7**: at a fixed configuration, context and observation, a context has at most one
successor, with one label, when the successful step of the interface is functional. The choice of
the context that steps, the value of the observation (C37, C39) and the step relation of the
interface are the sources of nondeterminism; the identity of a created context is determined by
the interface. Fragment: every interface with a functional step; the statement does not read the
policy. -/
theorem kstep_det (hf : I.StepFunctional) {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I}
    (h₁ : KStep P cfg l₁ cfg₁) (h₂ : KStep P cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx)
    (ho : l₁.reqObs = l₂.reqObs) : l₁ = l₂ ∧ cfg₁ = cfg₂ :=
```

Sortie de `#check @Ern.ControlFlow.kstep_det` :

```text
@kstep_det : ∀ {I : OpInterface} {P : RealParams I},
  I.StepFunctional →
    ∀ {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I},
      KStep P cfg l₁ cfg₁ → KStep P cfg l₂ cfg₂ → l₁.ctx = l₂.ctx → l₁.reqObs = l₂.reqObs → l₁ = l₂ ∧ cfg₁ = cfg₂
```

##### `kstep_same_req`

`formal/Ern/ControlFlow/Steps.lean`, lignes 211 à 216 (déclaration : jusqu'à la ligne 231). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.1.7: two steps of one context from one configuration concern the same request, or are the
same control step: the request a context issues is determined by its control state. Fragment:
every interface. -/
theorem kstep_same_req {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I}
    (h₁ : KStep P cfg l₁ cfg₁) (h₂ : KStep P cfg l₂ cfg₂) (hc : l₁.ctx = l₂.ctx) :
    l₁.reqObs.map (·.1) = l₂.reqObs.map (·.1) :=
```

Sortie de `#check @Ern.ControlFlow.kstep_same_req` :

```text
@kstep_same_req : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg₁ cfg₂ : Config I} {l₁ l₂ : StepLabel I},
  KStep P cfg l₁ cfg₁ →
    KStep P cfg l₂ cfg₂ →
      l₁.ctx = l₂.ctx → Option.map (fun x => x.fst) l₁.reqObs = Option.map (fun x => x.fst) l₂.reqObs
```

##### `lstep_det`

`formal/Ern/ControlFlow/Reference.lean`, lignes 585 à 589 (déclaration : jusqu'à la ligne 624). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.1.7 on the reference machine: at a fixed label, hence at a fixed requesting context and a
fixed observation (C37, C39), a successful step has one resulting state; fresh identities are
determined by the state (C4; Spec 1 §42). Fragment: every state, every registry. -/
theorem lstep_det {ks : KShared} {L : MutexLayout} {lbl : Label} {st st₁ st₂ : RefState}
    (h₁ : LStep ks L lbl st st₁) (h₂ : LStep ks L lbl st st₂) : st₁ = st₂ :=
```

Sortie de `#check @Ern.ControlFlow.lstep_det` :

```text
@lstep_det : ∀ {ks : KShared} {L : MutexLayout} {lbl : Label} {st st₁ st₂ : RefState},
  LStep ks L lbl st st₁ → LStep ks L lbl st st₂ → st₁ = st₂
```

##### `refInterface_stepFunctional`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 150 à 155 (déclaration : jusqu'à la ligne 156). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.1.7 on the reference instance: the successful step is functional (`lstep_det`), so a
context has at most one successor at a fixed configuration, context and observation
(`kstep_det`), with equality and no renaming: the identities the machine creates are determined by
its state. -/
theorem refInterface_stepFunctional (ks : KShared) (L : MutexLayout) :
    (refInterface ks L).StepFunctional :=
```

Sortie de `#check @Ern.ControlFlow.refInterface_stepFunctional` :

```text
refInterface_stepFunctional : ∀ (ks : KShared) (L : MutexLayout), (refInterface ks L).StepFunctional
```

#### Énoncé 9

##### `preExec_ctxInv`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 303 à 310 (déclaration : jusqu'à la ligne 318). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.1.3**: in every configuration of a pre-execution, the contexts that have a control state
are exactly those of `S_C`, and the number of entered `frame`s of a live context is the height of
its local stack minus one. No scope model is assumed: `frame` is neither a block nor an
invocation. Fragment: pre-executions of the reference instance, every realization parameters,
both readings of the scope of a trap. -/
theorem preExec_ctxInv {pol : TrapPolicy} {statics : Statics} {p : Prog (refInterface ks L)}
    {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
    {cfg : Config (refInterface ks L)} (h : PreExec P pol statics p tr cfg) : CtxInv cfg :=
```

Sortie de `#check @Ern.ControlFlow.preExec_ctxInv` :

```text
@preExec_ctxInv : ∀ {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)} {pol : TrapPolicy}
  {statics : Statics} {p : Prog (refInterface ks L)}
  {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))} {cfg : Config (refInterface ks L)},
  PreExec P pol statics p tr cfg → CtxInv cfg
```

##### `kstep_ctxInv`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 221 à 224 (déclaration : jusqu'à la ligne 301). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.1.3: every kernel step on the reference instance keeps `CtxInv`. -/
theorem kstep_ctxInv {cfg cfg' : Config (refInterface ks L)}
    {l : StepLabel (refInterface ks L)} (h : KStep P cfg l cfg') (hi : CtxInv cfg) :
    CtxInv cfg' :=
```

Sortie de `#check @Ern.ControlFlow.kstep_ctxInv` :

```text
@kstep_ctxInv : ∀ {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)}
  {cfg cfg' : Config (refInterface ks L)} {l : StepLabel (refInterface ks L)},
  KStep P cfg l cfg' → CtxInv cfg → CtxInv cfg'
```

##### `lstep_stk`

`formal/Ern/ControlFlow/ReferenceFrames.lean`, lignes 164 à 168 (déclaration : jusqu'à la ligne 233). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.1.3 on the reference machine**: the effect of a labelled step on the context list and on
the local stacks (Spec 1 §72, §73; C4–C7), by the role of its label. Fragment: every state, every
registry. -/
theorem lstep_stk {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : RefState}
    (h : LStep ks L lbl st st') : StkFacts lbl st st' :=
```

Sortie de `#check @Ern.ControlFlow.lstep_stk` :

```text
@lstep_stk : ∀ {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : RefState},
  LStep ks L lbl st st' → StkFacts lbl st st'
```

#### Énoncé 10

##### `trap_passage`

`formal/Ern/ControlFlow/Status.lean`, lignes 266 à 271 (déclaration : jusqu'à la ligne 332). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.2.8: under both readings, the context of a step has not trapped, and the passage of a
context to a trap leaves the state of the interface unchanged. Fragment: every interface, every
policy. -/
theorem trap_passage {pol : TrapPolicy} {cfg cfg' : Config I} {l : StepLabel I}
    (h : Step P pol cfg l cfg') :
    ¬ cfg.Trapped l.ctx ∧ (cfg'.Trapped l.ctx → cfg'.st = cfg.st) :=
```

Sortie de `#check @Ern.ControlFlow.trap_passage` :

```text
@trap_passage : ∀ {I : OpInterface} {P : RealParams I} {pol : TrapPolicy} {cfg cfg' : Config I} {l : StepLabel I},
  Step P pol cfg l cfg' → ¬cfg.Trapped l.ctx ∧ (cfg'.Trapped l.ctx → cfg'.st = cfg.st)
```

##### `trapped_no_step`

`formal/Ern/ControlFlow/Status.lean`, lignes 139 à 142 (déclaration : jusqu'à la ligne 145). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.2.8**: a trapped context has no kernel step, hence no step under either reading of the
scope of a trap. Fragment: every interface. -/
theorem trapped_no_step {cfg cfg' : Config I} {l : StepLabel I} (h : KStep P cfg l cfg')
    (ht : cfg.Trapped l.ctx) : False :=
```

Sortie de `#check @Ern.ControlFlow.trapped_no_step` :

```text
@trapped_no_step : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  KStep P cfg l cfg' → cfg.Trapped l.ctx → False
```

##### `trapped_stays`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 358 à 367 (déclaration : jusqu'à la ligne 395). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.2.8; C7: along a run from a configuration satisfying `CtxInv` in which context `d` has
trapped, `d` takes no step, keeps its control state, and keeps its lifecycle state in `S_C`
(`lstep_life`): only `terminate` requested by `d` would change it. Fragment: the reference
instance, both readings of the scope of a trap. -/
theorem trapped_stays {pol : TrapPolicy} {cfg cfg' : Config (refInterface ks L)}
    {tr : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
    (h : Run P pol cfg tr cfg') (hi : CtxInv cfg) {d : Nat} {th : Thread (refInterface ks L)}
    (hth : cfg.thr d = some th) (ht : th.trapped = true) :
    (∀ x ∈ tr, x.1.ctx ≠ d) ∧ cfg'.thr d = some th ∧
      lifeOf cfg'.st.1 d = lifeOf cfg.st.1 d :=
```

Sortie de `#check @Ern.ControlFlow.trapped_stays` :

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

##### `trap_terminal`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 397 à 410 (déclaration : jusqu'à la ligne 475). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.2.8; C7, C8**: in a pre-execution, under both readings of the scope of a trap, when a
step makes context `c` trap: the step leaves the state unchanged; along every continuation, `c`
never steps again and stays trapped; its lifecycle state in `S_C` stays `live`, since a trap is not
a `terminate` (C7); and no `join` that targets `c`, by any context, is of class `ok` in the
configuration reached (C8: a completed target is required). Fragment: pre-executions of the
reference instance, every realization parameters, every policy. -/
theorem trap_terminal {pol : TrapPolicy} {statics : Statics} {p : Prog (refInterface ks L)}
    {tr₁ tr₂ : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
    {cfg₁ cfg₂ cfg₃ : Config (refInterface ks L)} {l : StepLabel (refInterface ks L)}
    (h₁ : PreExec P pol statics p tr₁ cfg₁) (hs : Step P pol cfg₁ l cfg₂)
    (ht : cfg₂.Trapped l.ctx) (h₂ : Run P pol cfg₂ tr₂ cfg₃) :
    cfg₂.st = cfg₁.st ∧ (∀ x ∈ tr₂, x.1.ctx ≠ l.ctx) ∧ cfg₃.Trapped l.ctx ∧
      lifeOf cfg₃.st.1 l.ctx = some .live ∧
      ∀ c' : Nat, ¬ P.Ok (.join l.ctx) c' () cfg₃.st :=
```

Sortie de `#check @Ern.ControlFlow.trap_terminal` :

```text
@trap_terminal : ∀ {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)} {pol : TrapPolicy}
  {statics : Statics} {p : Prog (refInterface ks L)}
  {tr₁ tr₂ : List (StepLabel (refInterface ks L) × Config (refInterface ks L))}
  {cfg₁ cfg₂ cfg₃ : Config (refInterface ks L)} {l : StepLabel (refInterface ks L)},
  PreExec P pol statics p tr₁ cfg₁ →
    Step P pol cfg₁ l cfg₂ →
      cfg₂.Trapped l.ctx →
        Run P pol cfg₂ tr₂ cfg₃ →
          cfg₂.st = cfg₁.st ∧
            (∀ (x : StepLabel (refInterface ks L) × Config (refInterface ks L)), x ∈ tr₂ → x.fst.ctx ≠ l.ctx) ∧
              cfg₃.Trapped l.ctx ∧
                lifeOf cfg₃.st.fst l.ctx = some Life.live ∧ ∀ (c' : Nat), ¬P.Ok (RefReq.join l.ctx) c' () cfg₃.st
```

#### Énoncé 11

##### `globalStop_no_step`

`formal/Ern/ControlFlow/Status.lean`, lignes 249 à 252 (déclaration : jusqu'à la ligne 253). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.2.8, reading `globalStop`**: a configuration where a context has trapped has no step.
This statement needs that reading. -/
theorem globalStop_no_step {cfg cfg' : Config I} {l : StepLabel I} (ht : cfg.SomeTrapped) :
    ¬ Step P .globalStop cfg l cfg' :=
```

Sortie de `#check @Ern.ControlFlow.globalStop_no_step` :

```text
@globalStop_no_step : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  cfg.SomeTrapped → ¬Step P TrapPolicy.globalStop cfg l cfg'
```

##### `localStop_step_iff`

`formal/Ern/ControlFlow/Status.lean`, lignes 255 à 259 (déclaration : jusqu'à la ligne 260). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.2.8, reading `localStop`**: the steps are those of the kernel step relation; in
particular the steps of the contexts that have not trapped are unchanged. This statement needs
that reading. -/
theorem localStop_step_iff {cfg cfg' : Config I} {l : StepLabel I} :
    Step P .localStop cfg l cfg' ↔ KStep P cfg l cfg' :=
```

Sortie de `#check @Ern.ControlFlow.localStop_step_iff` :

```text
@localStop_step_iff : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {l : StepLabel I},
  Step P TrapPolicy.localStop cfg l cfg' ↔ KStep P cfg l cfg'
```

##### `run_no_create`

`formal/Ern/ControlFlow/Status.lean`, lignes 384 à 391 (déclaration : jusqu'à la ligne 396). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.2.8**: on the runs that create no context, from a configuration with one context, the
two readings of the scope of a trap have the same steps: a run under one is a run under the other,
and from its last configuration a step under one is a step under the other. Fragment: every
interface. -/
theorem run_no_create {pol₁ : TrapPolicy} (pol₂ : TrapPolicy) {cfg cfg' : Config I}
    {tr : List (StepLabel I × Config I)} {c₀ : Nat} (hk : cfg.threads.map (·.1) = [c₀])
    (h : Run P pol₁ cfg tr cfg') (hn : NoCreate tr) :
    Run P pol₂ cfg tr cfg' ∧ cfg'.threads.map (·.1) = [c₀] :=
```

Sortie de `#check @Ern.ControlFlow.run_no_create` :

```text
@run_no_create : ∀ {I : OpInterface} {P : RealParams I} {pol₁ : TrapPolicy} (pol₂ : TrapPolicy) {cfg cfg' : Config I}
  {tr : List (StepLabel I × Config I)} {c₀ : Nat},
  List.map (fun x => x.fst) cfg.threads = [c₀] →
    Run P pol₁ cfg tr cfg' → NoCreate tr → Run P pol₂ cfg tr cfg' ∧ List.map (fun x => x.fst) cfg'.threads = [c₀]
```

##### `policies_agree_no_create`

`formal/Ern/ControlFlow/Status.lean`, lignes 398 à 403 (déclaration : jusqu'à la ligne 405). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.2.8: after a run that creates no context, from the initial configuration of a program, the
steps under the two readings of the scope of a trap coincide. Fragment: every interface. -/
theorem policies_agree_no_create {pol : TrapPolicy} {st : I.State} {c₀ : Nat} {p : Prog I}
    {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)} {l : StepLabel I}
    (h : Run P pol (Config.init st c₀ p) tr cfg) (hn : NoCreate tr) :
    Step P .globalStop cfg l cfg' ↔ Step P .localStop cfg l cfg' :=
```

Sortie de `#check @Ern.ControlFlow.policies_agree_no_create` :

```text
@policies_agree_no_create : ∀ {I : OpInterface} {P : RealParams I} {pol : TrapPolicy} {st : I.State} {c₀ : Nat}
  {p : Prog I} {cfg cfg' : Config I} {tr : List (StepLabel I × Config I)} {l : StepLabel I},
  Run P pol (Config.init st c₀ p) tr cfg →
    NoCreate tr → (Step P TrapPolicy.globalStop cfg l cfg' ↔ Step P TrapPolicy.localStop cfg l cfg')
```

#### Énoncé 12

##### `witness_w11`

`formal/Ern/ControlFlow/WitnessGraphs.lean`, lignes 65 à 86 (déclaration : jusqu'à la ligne 112). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **Witness W11** (B1.1.8, B1.3.1; C16, C26, C34). Expected: a pre-execution may correspond to two
distinct admissible graphs, since the graph is not a function of the trace (C26, C31); a graph may
hold an event of a context that waits legally which is the event of no step (C16, C26). Obtained:

1. the schedule is a pre-execution whose projection is the six labels of the construction of the
   mutex, of the `spawn` and of the `acquire` of context 1;
2. both graphs give an execution of it: `EventConsistent`, finite causal past, `Corresponds`;
3. the graphs differ: in the first the read of context 0 has its `rf` source in the `acquire` of
   context 1, in the second it does not;
4. in the last configuration context 0 waits legally, the eighth event is an atomic access of
   context 0, and it is neither the event of a step nor a lifecycle marker. -/
theorem witness_w11 :
    PreExec (availAll kMutex mutexLayout) .localStop mutexStatics W3.prog W11.tr W11.final ∧
    projLabels W11.tr = [.kernel 0 (.derive 1 [3] .modify), .kernel 0 (.store 2 1), .newMutex 0 2,
      .kernel 0 (.derive 0 [1, 2] .observe), .spawn 0 [3] [], .acquire 1 0] ∧
    IsExecution W11.st₀ W11.tr (W11.G true).toGraph W11.K ∧
    IsExecution W11.st₀ W11.tr (W11.G false).toGraph W11.K ∧
    (W11.G true).toGraph.rf 6 7 ∧ ¬ (W11.G false).toGraph.rf 6 7 ∧
    W11.final.LegalWait 0 ∧
    (W11.G true).toGraph.ctx 7 = 0 ∧ (W11.G true).toGraph.Atomic 7 ∧
    (∀ i, W11.K.ev i ≠ some 7) ∧ (∀ c, W11.K.start c ≠ some 7) ∧
    (∀ c, W11.K.complete c ≠ some 7) :=
```

Sortie de `#check @Ern.ControlFlow.witness_w11` :

```text
witness_w11 : PreExec (availAll kMutex mutexLayout) TrapPolicy.localStop mutexStatics W3.prog W11.tr W11.final ∧
  projLabels W11.tr =
      [Label.kernel 0 (KernelOp.derive 1 [3] Mode.modify), Label.kernel 0 (KernelOp.store 2 1), Label.newMutex 0 2,
        Label.kernel 0 (KernelOp.derive 0 [1, 2] Mode.observe), Label.spawn 0 [3] [], Label.acquire 1 0] ∧
    IsExecution W11.st₀ W11.tr (W11.G true).toGraph W11.K ∧
      IsExecution W11.st₀ W11.tr (W11.G false).toGraph W11.K ∧
        (W11.G true).toGraph.rf 6 7 ∧
          ¬(W11.G false).toGraph.rf 6 7 ∧
            W11.final.LegalWait 0 ∧
              (W11.G true).toGraph.ctx 7 = 0 ∧
                (W11.G true).toGraph.Atomic 7 ∧
                  (∀ (i : Nat), W11.K.ev i ≠ some 7) ∧
                    (∀ (c : Nat), W11.K.start c ≠ some 7) ∧ ∀ (c : Nat), W11.K.complete c ≠ some 7
```

#### Énoncé 13

##### `noStep_cases`

`formal/Ern/ControlFlow/Status.lean`, lignes 484 à 495 (déclaration : jusqu'à la ligne 534). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.2.5, B1.3.9**: a configuration without a step, whose control states satisfy the second
form rule, is in exactly one of four situations: stopped by the policy; not stopped, with a pending
request of class `reject`; deadlock; not stopped, with every context finished or trapped. The
fourth situation is stated with "not stopped by the policy": without it, it would also hold of a
configuration stopped by the policy whose only context has trapped. Fragment: interfaces
satisfying `OpInterface.Regular`, decidable realization parameters; both readings of the scope of
a trap; closed model (C10). -/
theorem noStep_cases [DecidablePred P.fallible] [∀ r c st, Decidable (P.avail r c st)]
    (hreg : I.Regular) {pol : TrapPolicy} {cfg : Config I} (hsc : cfg.Scoped)
    (hno : cfg.NoStep P pol) :
    ExactlyOne4 (pol.Halts cfg) (¬ pol.Halts cfg ∧ ∃ c, cfg.PendingReject c)
      (cfg.Deadlock P pol) (¬ pol.Halts cfg ∧ cfg.AllEnded) :=
```

Sortie de `#check @Ern.ControlFlow.noStep_cases` :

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

#### Énoncé 14

##### `fail_step_origin`

`formal/Ern/ControlFlow/Steps.lean`, lignes 98 à 103 (déclaration : jusqu'à la ligne 104). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.4, B1.3.5**: a failure step exists only for a request of class `fail` in the interface
or for a realization-fallible request, which is a frame entry or a context creation. Fragment:
every interface. -/
theorem fail_step_origin {cfg cfg' : Config I} {c : Nat} {r : I.Req} {o : I.Obs r}
    (h : KStep P cfg (.fail c r o) cfg') :
    I.fail r c o cfg.st ∨ (P.fallible r ∧ (I.kind r = .enter ∨ I.kind r = .create)) :=
```

Sortie de `#check @Ern.ControlFlow.fail_step_origin` :

```text
@fail_step_origin : ∀ {I : OpInterface} {P : RealParams I} {cfg cfg' : Config I} {c : Nat} {r : I.Req} {o : I.Obs r},
  KStep P cfg (StepLabel.fail c r o) cfg' →
    I.fail r c o cfg.st ∨ P.fallible r ∧ (I.kind r = ReqKind.enter ∨ I.kind r = ReqKind.create)
```

##### `fail_step_ref`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 498 à 506 (déclaration : jusqu'à la ligne 514). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.4, B1.3.5 on the reference machine**: a failure step concerns `alloc` or `issue` (Spec
1 §58, §71, §77.4), or, by a realization failure, `enterFrame`, `spawn` or by-value `spawn`
(Spec 1 §72; C4, C5), and no other request. Fragment: the reference instance, every realization
parameters. -/
theorem fail_step_ref {cfg cfg' : Config (refInterface ks L)} {c : Nat} {r : RefReq}
    {o : RefObs r} (h : KStep P cfg (.fail c r o) cfg') :
    (∃ pr ow ls, r = .kernel (.alloc pr ow ls)) ∨ (∃ i region dst, r = .issue i region dst) ∨
    (∃ ps ls, r = .kernel (.enter ps ls)) ∨ (∃ ps ls, r = .spawn ps ls) ∨
    (∃ ps ls vs, r = .spawnVal ps ls vs) :=
```

Sortie de `#check @Ern.ControlFlow.fail_step_ref` :

```text
@fail_step_ref : ∀ {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)}
  {cfg cfg' : Config (refInterface ks L)} {c : Nat} {r : RefReq} {o : RefObs r},
  KStep P cfg (StepLabel.fail c r o) cfg' →
    (∃ pr ow ls, r = RefReq.kernel (KernelOp.alloc pr ow ls)) ∨
      (∃ i region dst, r = RefReq.issue i region dst) ∨
        (∃ ps ls, r = RefReq.kernel (KernelOp.enter ps ls)) ∨
          (∃ ps ls, r = RefReq.spawn ps ls) ∨ ∃ ps ls vs, r = RefReq.spawnVal ps ls vs
```

##### `refFail_iff`

`formal/Ern/ControlFlow/Reference.lean`, lignes 679 à 686 (déclaration : jusqu'à la ligne 697). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- Spec 1 §58, §71, §77.4 (B1.3.4): the class `fail` of the reference instance is the `fail` of
`alloc` or of `issue`, and of no other request. -/
theorem refFail_iff {ks : KShared} {r : RefReq} {c : Nat} {st : RefState} :
    refFail ks r c st ↔
      (∃ pr ow ls, r = .kernel (.alloc pr ow ls) ∧
        opStepC ks.toK (.alloc pr ow ls) c st.1 .fail) ∨
      (∃ i region dst, r = .issue i region dst ∧
        IssueStepC ks.toK st.1 st.2.2 c i region dst .fail) :=
```

Sortie de `#check @Ern.ControlFlow.refFail_iff` :

```text
@refFail_iff : ∀ {ks : KShared} {r : RefReq} {c : Nat} {st : RefState},
  refFail ks r c st ↔
    (∃ pr ow ls,
        r = RefReq.kernel (KernelOp.alloc pr ow ls) ∧ opStepC ks.toK (KernelOp.alloc pr ow ls) c st.fst Outcome3.fail) ∨
      ∃ i region dst, r = RefReq.issue i region dst ∧ IssueStepC ks.toK st.fst st.snd.snd c i region dst Outcome3.fail
```

#### Autres énoncés demandés

##### `refInterface_regular`

`formal/Ern/ControlFlow/Reference.lean`, lignes 668 à 671 (déclaration : jusqu'à la ligne 677). Texte source, jusqu'au `where` qui ouvre la preuve :

```lean
/-- The reference instance satisfies the further conditions `OpInterface.Regular`: enabledness
does not read the observation (C8, C16), and `exitFrame` and `terminate` have no `fail` (Spec 1
§58, §73; C7). -/
theorem refInterface_regular (ks : KShared) (L : MutexLayout) : (refInterface ks L).Regular where
```

Sortie de `#check @Ern.ControlFlow.refInterface_regular` :

```text
refInterface_regular : ∀ (ks : KShared) (L : MutexLayout), (refInterface ks L).Regular
```

##### `legalWait_not_pendingReject`

`formal/Ern/ControlFlow/Status.lean`, lignes 423 à 427 (déclaration : jusqu'à la ligne 437). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.2.5: a context that waits legally has no pending request of class `reject`: the two
statuses of a blocked context exclude each other. Fragment: interfaces whose requests have an
observation (`OpInterface.Regular`). -/
theorem legalWait_not_pendingReject (hreg : I.Regular) {cfg : Config I} {c : Nat}
    (hw : cfg.LegalWait c) : ¬ cfg.PendingReject c :=
```

Sortie de `#check @Ern.ControlFlow.legalWait_not_pendingReject` :

```text
@legalWait_not_pendingReject : ∀ {I : OpInterface},
  I.Regular → ∀ {cfg : Config I} {c : Nat}, cfg.LegalWait c → ¬cfg.PendingReject c
```

##### `pendingReject_iff_exists`

`formal/Ern/ControlFlow/RefExec.lean`, lignes 332 à 337 (déclaration : jusqu'à la ligne 339). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.2.4, B1.2.5 on the reference instance: a context has a pending request of class `reject`,
whatever observation is supplied, exactly when it is in front of a request that some observation
makes `reject`: the class `reject` does not read the observation (`refReject_obs`). The two
readings of "a pending request of class `reject`" coincide on this instance. -/
theorem pendingReject_iff_exists {cfg : Config (refInterface ks L)} {c : Nat} :
    cfg.PendingReject c ↔ ∃ r, cfg.Fronts c r ∧ ∃ o, refReject ks L r c o cfg.st :=
```

Sortie de `#check @Ern.ControlFlow.pendingReject_iff_exists` :

```text
@pendingReject_iff_exists : ∀ {ks : KShared} {L : MutexLayout} {cfg : Config (refInterface ks L)} {c : Nat},
  cfg.PendingReject c ↔ ∃ r, cfg.Fronts c r ∧ ∃ o, refReject ks L r c o cfg.st
```

##### `refReject_obs`

`formal/Ern/ControlFlow/Reference.lean`, lignes 573 à 578 (déclaration : jusqu'à la ligne 581). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- B1.2.4 on the reference machine: the class `reject` of a request does not depend on the
observation supplied to its step: the observed value of a `readShared` is not read by its
preconditions (C37), and the two branches of a compare-and-exchange are rejected together
(`casStep_reject_branch`, C39). Fragment: every state, every registry. -/
theorem refReject_obs {ks : KShared} {L : MutexLayout} {r : RefReq} {c : Nat} (o o' : RefObs r)
    {st : RefState} (h : refReject ks L r c o st) : refReject ks L r c o' st :=
```

Sortie de `#check @Ern.ControlFlow.refReject_obs` :

```text
@refReject_obs : ∀ {ks : KShared} {L : MutexLayout} {r : RefReq} {c : Nat} (o o' : RefObs r) {st : RefState},
  refReject ks L r c o st → refReject ks L r c o' st
```

### A.4 Contre-exemples

Dans l'ordre de la demande. Les définitions `exitFails`, `staleIdentity` et celles que ces énoncés
utilisent sont en A.2.

##### `exitFails_counterexample`

`formal/Ern/ControlFlow/Counterexamples.lean`, lignes 65 à 76 (déclaration : jusqu'à la ligne 122). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.2.5, B1.3.9 without `OpInterface.Regular`**: on `exitFails`, the configuration
`exitFailsCfg` satisfies the second form rule and has no step under either reading of the scope
of a trap, yet its context is not finished, not trapped, not in front of a request of class
`reject`, not waiting legally, and the configuration is not stopped by the policy; it is in none
of the four situations of `noStep_cases`. The interface does not satisfy `Regular`: its frame
exit is of class `fail`, and no construct has a failure handling for it. -/
theorem exitFails_counterexample (pol : TrapPolicy) :
    exitFailsCfg.Scoped ∧ exitFailsCfg.NoStep (noRealFail exitFails) pol ∧
    ¬ exitFailsCfg.Finished 0 ∧ ¬ exitFailsCfg.Trapped 0 ∧ ¬ exitFailsCfg.PendingReject 0 ∧
    ¬ exitFailsCfg.LegalWait 0 ∧ ¬ pol.Halts exitFailsCfg ∧
    ¬ exitFailsCfg.Deadlock (noRealFail exitFails) pol ∧ ¬ exitFailsCfg.AllEnded ∧
    ¬ exitFails.Regular :=
```

Sortie de `#check @Ern.ControlFlow.exitFails_counterexample` :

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

##### `staleIdentity_counterexample`

`formal/Ern/ControlFlow/Counterexamples.lean`, lignes 156 à 162 (déclaration : jusqu'à la ligne 167). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.3 without the premise of `kstep_other`**: on `staleIdentity`, a step of context 1, the
creation of a context to which the interface gives the identity 0, changes the control state of
context 0. -/
theorem staleIdentity_counterexample :
    ∃ cfg' : Config staleIdentity,
      KStep (noRealFail staleIdentity) staleCfg (.op 1 ReqKind.create () 0) cfg' ∧
      staleCfg.thr 0 = some staleThread ∧ cfg'.thr 0 ≠ some staleThread :=
```

Sortie de `#check @Ern.ControlFlow.staleIdentity_counterexample` :

```text
staleIdentity_counterexample : ∃ cfg',
  KStep (noRealFail staleIdentity) staleCfg (StepLabel.op 1 ReqKind.create () 0) cfg' ∧
    staleCfg.thr 0 = some staleThread ∧ cfg'.thr 0 ≠ some staleThread
```

##### `witness_w8_overlap`

`formal/Ern/ControlFlow/WitnessOutcomes.lean`, lignes 514 à 521 (déclaration : jusqu'à la ligne 531). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **B1.3.9, the four situations of a configuration without a step**: the last configuration of
`witness_w8`, under the reading `globalStop`, is both stopped by the policy and such that every
context is finished or trapped. The fourth situation of `noStep_cases` is therefore stated with
"not stopped by the policy": read without it, the four situations would not exclude one
another. -/
theorem witness_w8_overlap :
    TrapPolicy.globalStop.Halts (W8.final .trap 5 .localStop) ∧
    (W8.final .trap 5 .localStop).AllEnded :=
```

Sortie de `#check @Ern.ControlFlow.witness_w8_overlap` :

```text
witness_w8_overlap : TrapPolicy.globalStop.Halts (W8.final Handler.trap 5 TrapPolicy.localStop) ∧
  (W8.final Handler.trap 5 TrapPolicy.localStop).AllEnded
```

### A.5 H3 et W9

Dans l'ordre de la demande. Les programmes, ordonnancements et configurations de `W9` et de `W10`
sont en A.2.3.

#### H3

##### `soundAll_a`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 484 à 490 (déclaration : jusqu'à la ligne 507). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **Program (a) under `SoundAll`** (B1.1.9; Spec 1 §4, §66). For every written value `v`, no
pre-execution of program (a), whatever the value its `readShared` observes, reaches a pending
request of class `reject`: the test `x < 2` on the observed natural number is a complete bounds
check before the read of the buffer. The statement needs no event graph. Fragment: program (a) on
the reference instance, every realization parameters, both readings of the scope of a trap. -/
theorem soundAll_a (v : Nat) (P : RealParams (refInterface W10.kA mutexLayout)) (pol : TrapPolicy) :
    SoundAll P pol W10.statics (W10.progA v) :=
```

Sortie de `#check @Ern.ControlFlow.soundAll_a` :

```text
soundAll_a : ∀ (v : Nat) (P : RealParams (refInterface W10.kA mutexLayout)) (pol : TrapPolicy),
  SoundAll P pol W10.statics (W10.progA v)
```

##### `soundPriorWrite_c`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 837 à 846 (déclaration : jusqu'à la ligne 858). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **Program (c) under `SoundPriorWrite`** (B1.1.9; C4, C7, C8). No pre-execution of program (c)
in which each value observed by a `readShared` was written by an earlier step on the same leaf
reaches a pending request of class `reject`: the read observes the identity of the created
context, which the execution knows, so the `join` is legal (C8), in both orders of the write and of
the `terminate` of the created context. Over all pre-executions the statement fails
(`witness_w10_c`). This rests on the order of the trace, not on a memory order (C26): it is the
intermediate device, not the formulation on executions. Fragment: program (c) on the reference
instance, every realization parameters, both readings of the scope of a trap. -/
theorem soundPriorWrite_c (P : RealParams (refInterface W10.kA mutexLayout)) (pol : TrapPolicy) :
    SoundPriorWrite P pol W10.statics W10.progC :=
```

Sortie de `#check @Ern.ControlFlow.soundPriorWrite_c` :

```text
soundPriorWrite_c : ∀ (P : RealParams (refInterface W10.kA mutexLayout)) (pol : TrapPolicy),
  SoundPriorWrite P pol W10.statics W10.progC
```

##### `SoundAll.priorWrite`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 100 à 103 (déclaration : jusqu'à la ligne 104). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- `SoundAll` implies `SoundPriorWrite`: the second ranges over fewer pre-executions. -/
theorem SoundAll.priorWrite {P : RealParams (refInterface ks L)} {pol : TrapPolicy}
    {statics : Statics} {p : Prog (refInterface ks L)} (h : SoundAll P pol statics p) :
    SoundPriorWrite P pol statics p :=
```

Sortie de `#check @Ern.ControlFlow.SoundAll.priorWrite` :

```text
@SoundAll.priorWrite : ∀ {ks : KShared} {L : MutexLayout} {P : RealParams (refInterface ks L)} {pol : TrapPolicy}
  {statics : Statics} {p : Prog (refInterface ks L)}, SoundAll P pol statics p → SoundPriorWrite P pol statics p
```

##### `witness_w10_b`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 172 à 182 (déclaration : jusqu'à la ligne 193). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **Witness W10 (b)** (Spec 1 §66; B1.1.9). Program (b) with `v = 5`, the read observing the
written value 5. Expected: `SoundAll` and `SoundPriorWrite` both fail: the value is really written
by an earlier step on the same leaf, and the leaf of index 5 of the buffer does not exist, so the
`read` is `reject` (Spec 1 §66.1). Obtained: a pre-execution satisfying `PriorWrite` that reaches a
pending request of class `reject`. Twin: `soundAll_a`. Fragment: both readings of the scope of a
trap. -/
theorem witness_w10_b (pol : TrapPolicy) :
    PriorWrite (W10.trace (W10.progB 5) (W10.schedB 5) pol) ∧
    (W10.final (W10.progB 5) (W10.schedB 5) pol).PendingReject 0 ∧
    ¬ SoundPriorWrite (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5) ∧
    ¬ SoundAll (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5) :=
```

Sortie de `#check @Ern.ControlFlow.witness_w10_b` :

```text
witness_w10_b : ∀ (pol : TrapPolicy),
  PriorWrite (W10.trace (W10.progB 5) (W10.schedB 5) pol) ∧
    (W10.final (W10.progB 5) (W10.schedB 5) pol).PendingReject 0 ∧
      ¬SoundPriorWrite (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5) ∧
        ¬SoundAll (availAll W10.kA mutexLayout) pol W10.statics (W10.progB 5)
```

##### `witness_w10_c`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 195 à 206 (déclaration : jusqu'à la ligne 220). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **Witness W10 (c), negative part** (C8; B1.1.9). Program (c), the read observing the value 9,
which no step wrote. Expected: `SoundAll` fails: `join(9)` targets an identifier unknown to the
execution, `reject` (C8); the pre-execution is outside the domain of `SoundPriorWrite`. Obtained: a
pre-execution that reaches a pending request of class `reject` and does not satisfy `PriorWrite`.
With the written value observed instead, the `join` is not `reject` (second part). Fragment: both
readings of the scope of a trap. -/
theorem witness_w10_c (pol : TrapPolicy) :
    (W10.final W10.progC (W10.schedC 9) pol).PendingReject 0 ∧
    ¬ PriorWrite (W10.trace W10.progC (W10.schedC 9) pol) ∧
    ¬ SoundAll (availAll W10.kA mutexLayout) pol W10.statics W10.progC ∧
    PriorWrite (W10.trace W10.progC (W10.schedC 1) pol) ∧
    (W10.final W10.progC (W10.schedC 1) pol).LegalWait 0 :=
```

Sortie de `#check @Ern.ControlFlow.witness_w10_c` :

```text
witness_w10_c : ∀ (pol : TrapPolicy),
  (W10.final W10.progC (W10.schedC 9) pol).PendingReject 0 ∧
    ¬PriorWrite (W10.trace W10.progC (W10.schedC 9) pol) ∧
      ¬SoundAll (availAll W10.kA mutexLayout) pol W10.statics W10.progC ∧
        PriorWrite (W10.trace W10.progC (W10.schedC 1) pol) ∧ (W10.final W10.progC (W10.schedC 1) pol).LegalWait 0
```

##### `witness_w10_c_domain`

`formal/Ern/ControlFlow/LocalSoundness.lean`, lignes 254 à 262 (déclaration : jusqu'à la ligne 263). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **Non-vacuity of `SoundPriorWrite` on program (c)** (B1.1.9; C7, C8). Each of the 36 complete
interleavings of program (c) in which the read observes the written value is a pre-execution
satisfying `PriorWrite`, in which every request is taken when its context is scheduled, the `join`
included, and both contexts finish: the domain over which `soundPriorWrite_c` ranges holds complete
pre-executions, in both orders of the write and of the `terminate`. A witness, not the general
statement. Fragment: both readings of the scope of a trap. -/
theorem witness_w10_c_domain (pol : TrapPolicy) :
    W10.interleavings.length = 36 ∧
    W10.interleavings.all (W10.interleavingOK pol) = true :=
```

Sortie de `#check @Ern.ControlFlow.witness_w10_c_domain` :

```text
witness_w10_c_domain : ∀ (pol : TrapPolicy),
  W10.interleavings.length = 36 ∧ W10.interleavings.all (W10.interleavingOK pol) = true
```

#### W9

##### `witness_w9_local`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 82 à 100 (déclaration : jusqu'à la ligne 132). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **Witness W9, reading `localStop`** (B1.2.8, B1.3.9; C7, C8). Context 2 traps; the others go
on: context 1 terminates, the parent takes its first `join` and requests the second. Expected: the
trapped context stays live in `S_C` (a trap is not a `terminate`, C7), so the `join` that targets
it is never enabled (C8): the parent waits legally and the last configuration is a deadlock, not a
stop by the policy. Obtained: the schedule is a run; in its last configuration the parent waits
legally, context 1 has finished, context 2 has trapped and is live, the root authority of the
buffer has no effective mode on the leaf of context 2 (its `Modify` authority stays active: no
cleanup, B1.2.8; Spec 1 §43), and the configuration is a `Deadlock` not stopped by the policy. This statement needs the reading `localStop`. Twin:
`witness_w9_twin`. -/
theorem witness_w9_local :
    (refIExec kFrames mutexLayout).ok W9.P₂ .localStop W9.init
      (W9.toJoin ++ W9.trap₂ ++ W9.others) = true ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).LegalWait 0 ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Finished 1 ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Trapped 2 ∧
    lifeOf (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).st.1 2 = some .live ∧
    effective (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).st.1.flat 0 2 = none ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Deadlock W9.P₂ .localStop ∧
    ¬ TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop) :=
```

Sortie de `#check @Ern.ControlFlow.witness_w9_local` :

```text
witness_w9_local : (refIExec kFrames mutexLayout).ok W9.P₂ TrapPolicy.localStop W9.init
      (W9.toJoin ++ W9.trap₂ ++ W9.others) =
    true ∧
  (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop).LegalWait 0 ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop).Finished 1 ∧
      (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop).Trapped 2 ∧
        lifeOf (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop).st.fst 2 = some Life.live ∧
          effective (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop).st.fst.flat 0 2 = none ∧
            Config.Deadlock W9.P₂ TrapPolicy.localStop
                (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop) ∧
              ¬TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop)
```

##### `witness_w9_global`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 161 à 173 (déclaration : jusqu'à la ligne 181). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **Witness W9, reading `globalStop`** (B1.2.8, B1.3.9). The same program; context 2 traps while
context 1 has not yet run and the parent waits for it. Expected: a stop by the policy; no step
after the trap; this is not a deadlock. Obtained: the schedule to the trap is a run; its last
configuration is stopped by the policy, has no step, and is not a `Deadlock`, although the parent
waits legally and context 1 is in front of a request. This statement needs the reading
`globalStop`. Under `localStop` the same schedule continues (`witness_w9_local`). -/
theorem witness_w9_global :
    (refIExec kFrames mutexLayout).ok W9.P₂ .globalStop W9.init (W9.toJoin ++ W9.trap₂) = true ∧
    TrapPolicy.globalStop.Halts (W9.final (W9.toJoin ++ W9.trap₂) .globalStop) ∧
    (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).NoStep W9.P₂ .globalStop ∧
    ¬ (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).Deadlock W9.P₂ .globalStop ∧
    (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).LegalWait 0 ∧
    (W9.final (W9.toJoin ++ W9.trap₂) .globalStop).front? 1 = some (.kernel (.write 1 [1])) :=
```

Sortie de `#check @Ern.ControlFlow.witness_w9_global` :

```text
witness_w9_global : (refIExec kFrames mutexLayout).ok W9.P₂ TrapPolicy.globalStop W9.init (W9.toJoin ++ W9.trap₂) =
    true ∧
  TrapPolicy.globalStop.Halts (W9.final (W9.toJoin ++ W9.trap₂) TrapPolicy.globalStop) ∧
    Config.NoStep W9.P₂ TrapPolicy.globalStop (W9.final (W9.toJoin ++ W9.trap₂) TrapPolicy.globalStop) ∧
      ¬Config.Deadlock W9.P₂ TrapPolicy.globalStop (W9.final (W9.toJoin ++ W9.trap₂) TrapPolicy.globalStop) ∧
        (W9.final (W9.toJoin ++ W9.trap₂) TrapPolicy.globalStop).LegalWait 0 ∧
          (W9.final (W9.toJoin ++ W9.trap₂) TrapPolicy.globalStop).front? 1 =
            some (RefReq.kernel (KernelOp.write 1 [1]))
```

##### `witness_w9_situations`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 134 à 149 (déclaration : jusqu'à la ligne 159). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **The four situations on W9** (B1.2.5, B1.3.9). The last configuration of `witness_w9_local`
satisfies the hypotheses of `noStep_cases` together: the reference instance satisfies
`OpInterface.Regular`, the program satisfies the second form rule, the realization parameters are
decidable, and the configuration has no step. Of the four situations it is in the third,
`Deadlock`, and in none of the three others. -/
theorem witness_w9_situations :
    W9.prog.wf [] = true ∧
    (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Scoped ∧
    ExactlyOne4
      (TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop))
      (¬ TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop) ∧
        ∃ c, (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).PendingReject c)
      ((W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).Deadlock W9.P₂ .localStop)
      (¬ TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop) ∧
        (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).AllEnded) ∧
    ¬ (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) .localStop).AllEnded :=
```

Sortie de `#check @Ern.ControlFlow.witness_w9_situations` :

```text
witness_w9_situations : W9.prog.wf [] = true ∧
  (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop).Scoped ∧
    ExactlyOne4 (TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop))
        (¬TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop) ∧
          ∃ c, (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop).PendingReject c)
        (Config.Deadlock W9.P₂ TrapPolicy.localStop
          (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop))
        (¬TrapPolicy.localStop.Halts (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop) ∧
          (W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop).AllEnded) ∧
      ¬(W9.final (W9.toJoin ++ W9.trap₂ ++ W9.others) TrapPolicy.localStop).AllEnded
```

##### `witness_w9_twin`

`formal/Ern/ControlFlow/WitnessParallel.lean`, lignes 183 à 193 (déclaration : jusqu'à la ligne 194). Texte source, jusqu'au `:=` qui ouvre la preuve :

```lean
/-- **Twin of W9** (C7, C8; Spec 1 §67). No realization fails: both created contexts terminate
(C7), both `join`s take their operation step (C8), and the parent writes the buffer through its
root authority, whose effective `Modify` right is back (Spec 1 §43, §73). Obtained: the schedule is
a run and every context has finished. Fragment: both readings of the scope of a trap. -/
theorem witness_w9_twin (pol : TrapPolicy) :
    (refIExec kFrames mutexLayout).ok (availAll kFrames mutexLayout) pol W9.init W9.twinSched =
      true ∧
    (W9.twinFinal pol).status? 0 = some .finished ∧ (W9.twinFinal pol).status? 1 = some .finished ∧
    (W9.twinFinal pol).status? 2 = some .finished ∧ (W9.twinFinal pol).st.1.I 1 = .init ∧
    lifeOf (W9.twinFinal pol).st.1 1 = some .done ∧
    lifeOf (W9.twinFinal pol).st.1 2 = some .done :=
```

Sortie de `#check @Ern.ControlFlow.witness_w9_twin` :

```text
witness_w9_twin : ∀ (pol : TrapPolicy),
  (refIExec kFrames mutexLayout).ok (availAll kFrames mutexLayout) pol W9.init W9.twinSched = true ∧
    (W9.twinFinal pol).status? 0 = some HeadKind.finished ∧
      (W9.twinFinal pol).status? 1 = some HeadKind.finished ∧
        (W9.twinFinal pol).status? 2 = some HeadKind.finished ∧
          (W9.twinFinal pol).st.fst.I 1 = InitSt.init ∧
            lifeOf (W9.twinFinal pol).st.fst 1 = some Life.done ∧ lifeOf (W9.twinFinal pol).st.fst 2 = some Life.done
```

### A.6 Écarts constatés

Ni le rapport ni le Lean ne sont corrigés ici.

Périmètre de la comparaison : les énoncés de A.3 à A.5 et les définitions de A.2, dans leur forme
reproduite, contre le résumé et les sections 3 à 7. Les phrases du rapport qui portent sur des
théorèmes non reproduits ne sont pas comparées : W1 à W8 hors `witness_w8_overlap`, les lemmes de
`Scope.lean` et de `Behavior.lean`, `IExec.run_sound`.

#### A.6.1 Texte source et signature élaborée

Binders non implicites que la signature élaborée porte et que le texte source ne montre pas. Ils
viennent d'une ligne `variable` (A.2.1). Relevé mécanique : binders explicites et d'instance du
type élaboré, comparés à ceux de la signature source.

| Énoncé | Binders ajoutés | Ligne `variable` |
|---|---|---|
| `RealParams.classes` | `(P : RealParams I)`, explicite | `Interface.lean`, ligne 91 |
| `RealParams.reject_not_ok_fail` | `(P : RealParams I)`, explicite | `Interface.lean`, ligne 91 |
| `noStepOf_iff` | deux instances : `[DecidablePred P.fallible]` et la décidabilité de `P.avail` | `Status.lean`, ligne 180 |
| `refStep?_sound` (A.2.4) | `(ks : KShared) (L : MutexLayout)`, explicites, et trois instances de décidabilité | `RefExecutor.lean`, lignes 92 et 93 |
| `refFail?_sound` (A.2.4) | `(ks : KShared)`, explicite, et deux instances de décidabilité | `RefExecutor.lean`, lignes 92 et 93, moins l'instance retirée par `omit` à la ligne 310 |

Les autres binders ajoutés sont implicites : `{I}`, `{P}`, `{ks}`, `{L}`.

Différences d'affichage relevées à la lecture des 57 paires. Elles ne changent pas le terme :

- un constructeur écrit avec un point initial est affiché avec son type : `.op c r o w` devient
  `StepLabel.op c r o w`, `.globalStop` devient `TrapPolicy.globalStop`, `.live` devient
  `Life.live` ;
- `(·.1)` est affiché `fun x => x.fst` ; `.1` et `.2.2` sont affichés `.fst` et `.snd.snd` ;
- `cfg.threads.map (·.1)` est affiché `List.map (fun x => x.fst) cfg.threads` ; `cfg.NoStep P pol`
  est affiché `Config.NoStep P pol cfg`, de même `Config.Deadlock` ; `StepLabel.ctx l` est affiché
  `l.ctx` ;
- `∀ x ∈ tr, p` est affiché `∀ (x : …), x ∈ tr → p` ; `∃ c ∈ l, p` est affiché `∃ c, c ∈ l ∧ p` ;
- une hypothèse nommée `(h : A)` est affichée comme une flèche `A →` ; les types des variables
  liées par `∀` sont affichés ; celui d'une variable liée par `∃` est omis
  (`∃ cfg' : Config staleIdentity,` devient `∃ cfg',`) ;
  `[∀ r c st, Decidable (P.avail r c st)]` est affiché
  `[(r : I.Req) → (c : Nat) → (st : I.State) → Decidable (P.avail r c st)]` ;
- `l₁.reqObs.map (·.1)` est affiché `Option.map (fun x => x.fst) l₁.reqObs` (`kstep_same_req`) ;
- des parenthèses redondantes sont omises : autour du second membre de la disjonction de
  `fail_step_origin`, autour du dernier membre de celles de `fail_step_ref` et de `refFail_iff` ;
- `¬ x` est affiché `¬x` ; les coupures de ligne et l'indentation des conjonctions diffèrent ;
- les instances de `refStep?_sound` et de `refFail?_sound` sont affichées avec un nom : `[inst :
  …]`, `[inst_1 : …]`, `[inst_2 : …]` ;
- `ks.toK.Pinned`, `ks.toK.SharedMutable` et `ks.toK.Satisfiable` sont affichés `ks.Pinned`,
  `ks.SharedMutable` et `ks.Satisfiable` (`refStep?_sound`, `refFail?_sound`) ;
- un énoncé déclaré sous `namespace RealParams` est affiché avec ce préfixe : `classes` est
  `RealParams.classes`, `reject_not_ok_fail` est `RealParams.reject_not_ok_fail` ;
- la sortie omet le `@` quand la constante n'a pas de binder implicite en tête : `refClasses`,
  `refInterface_stepFunctional`, `refInterface_regular`, `soundAll_a`, `soundPriorWrite_c`, les
  témoins et les contre-exemples, et quatre énoncés de A.2.4.

Aucune autre différence n'a été relevée à cette lecture.

#### A.6.2 Phrases du rapport et énoncés

1. **`kstep_other_ref`.**
   - Rapport, résumé : « avec une prémisse de fraîcheur ; sans prémisse sur l'instance de
     référence ». §4, Énoncé 5 : « Sur l'instance de référence, `kstep_other_ref` n'a pas cette
     prémisse : elle vient de l'énoncé 9 (`CtxInv`), donc vaut dans toute configuration d'une
     pré-exécution. »
   - Énoncé : `(h : KStep P cfg l cfg') (hi : CtxInv cfg)`, `(hth : cfg.thr d = some th)`,
     `(hd : d ≠ l.ctx)`, conclusion `cfg'.thr d = some th`.
   - Écart : hypothèses non mentionnées. `CtxInv cfg` est dite au §4, pas au résumé.
     `cfg.thr d = some th` n'est dite nulle part : l'énoncé ne dit rien d'un contexte sans état de
     contrôle, alors que `kstep_other` conclut `cfg'.thr d = cfg.thr d` pour tout `d`.

2. **`noStepOf_iff`.**
   - Rapport, §4, Énoncé 7 : « Seconde phrase : `noStepOf_iff`, sous `OpInterface.Regular`, règle
     de forme 2, paramètres décidables. » Résumé : « sous `OpInterface.Regular` ».
   - Énoncé : `(hreg : I.Regular)`, `(hth : cfg.thr c = some th)`, `(hs : th.scoped = true)`.
   - Écart : hypothèse non mentionnée, `cfg.thr c = some th`. L'équivalence porte sur un contexte
     qui a un état de contrôle. La règle de forme 2 est demandée de cet état seul (`th.scoped`),
     non de la configuration (`cfg.Scoped`). Le résumé ne nomme que `Regular`.

3. **`trapped_stays`, `trap_terminal`.**
   - Rapport, §4, ligne 10 du tableau : fragment « les deux politiques », pour `trap_passage`,
     `trapped_no_step`, `trapped_stays`, `trap_terminal`. Le tableau de H6 (§6) classe les quatre
     « indépendante ».
   - Énoncés : `trapped_stays` porte sur `refInterface ks L`, avec `(h : Run P pol cfg tr cfg')`,
     `(hi : CtxInv cfg)`, `(hth : cfg.thr d = some th)`, `(ht : th.trapped = true)` ;
     `trap_terminal` commence par `(h₁ : PreExec P pol statics p tr₁ cfg₁)`.
   - Écart : fragment plus étroit que la colonne ne le dit. `trap_passage` et `trapped_no_step`
     valent pour toute interface. `trapped_stays` vaut sur l'instance de référence, sous
     `CtxInv cfg`. `trap_terminal` vaut sur les pré-exécutions de l'instance de référence.

4. **`run_no_create`, `policies_agree_no_create`.**
   - Rapport, §4, ligne 11 du tableau : fragment « toute interface ». §6, H6 : « Mêmes pas sans
     création de contexte | `run_no_create` | indépendante ».
   - Énoncés : `run_no_create` a l'hypothèse `(hk : cfg.threads.map (·.1) = [c₀])` et la conclusion
     `Run P pol₂ cfg tr cfg' ∧ cfg'.threads.map (·.1) = [c₀]` ; `policies_agree_no_create` a
     l'hypothèse `(h : Run P pol (Config.init st c₀ p) tr cfg)`.
   - Écart : hypothèse non mentionnée. La configuration de départ a un seul contexte
     (`run_no_create`) ou est la configuration initiale d'un programme
     (`policies_agree_no_create`). `run_no_create` conclut que la même suite est un `Run` sous
     l'autre politique et que la configuration atteinte a encore un seul contexte. L'égalité des
     pas depuis la dernière configuration est la conclusion de `policies_agree_no_create`. La
     docstring de `run_no_create` annonce les deux.

5. **`witness_w11`.**
   - Rapport, §4, ligne 12 du tableau : « une pré-exécution ». §5, W11 : « Le huitième événement
     est une lecture atomique du contrôleur par le contexte 0 : il n'est l'événement d'aucun pas
     ni un marqueur. Les graphes diffèrent par la source `rf` de cette lecture (l'`acquire` du
     contexte 1, ou l'écriture de `newMutex`) et par la valeur lue. »
   - Énoncé : `PreExec (availAll kMutex mutexLayout) .localStop mutexStatics W3.prog W11.tr
     W11.final` ; `(W11.G true).toGraph.rf 6 7 ∧ ¬ (W11.G false).toGraph.rf 6 7` ;
     `(W11.G true).toGraph.ctx 7 = 0 ∧ (W11.G true).toGraph.Atomic 7`.
   - Écart : fragment plus étroit, non mentionné : la politique `localStop` et les paramètres
     `availAll` sont fixés. L'énoncé donne `rf 6 7` dans le premier graphe et sa négation dans le
     second. La source `rf` dans le second graphe, les valeurs lues et le fait que l'événement est
     une lecture du contrôleur sont dans la définition `W11.G` (A.2.3), pas dans l'énoncé. Le
     contexte et l'atomicité du huitième événement sont énoncés pour `W11.G true` seulement.

6. **`witness_w9_situations`.**
   - Rapport, §4, Énoncé 13 : « `witness_w9_situations` l'applique à la configuration finale de W9
     sous `localStop`, qui tombe dans la troisième situation et dans aucune autre. »
   - Énoncé : `W9.prog.wf [] = true ∧ (…).Scoped ∧ ExactlyOne4 … ∧ ¬ (…).AllEnded`.
   - Écart : l'énoncé ne dit pas laquelle des quatre situations tient. `Deadlock` est un conjoint
     de `witness_w9_local`, pas de `witness_w9_situations`. La docstring porte la même phrase que
     le rapport.

7. **`exitFails_counterexample`, les quatre situations.**
   - Rapport, §7, P1 : « sa configuration n'est dans aucune des quatre situations de l'énoncé 13
     (`exitFails_counterexample`) ».
   - Énoncé : `¬ exitFailsCfg.PendingReject 0`, `¬ pol.Halts exitFailsCfg`,
     `¬ exitFailsCfg.Deadlock (noRealFail exitFails) pol`, `¬ exitFailsCfg.AllEnded`.
   - Écart : la deuxième situation de `noStep_cases` est `¬ pol.Halts cfg ∧ ∃ c,
     cfg.PendingReject c`. L'énoncé nie `PendingReject` pour le contexte 0 seulement. Que
     `exitFailsCfg` n'ait que le contexte 0 est dans sa définition (A.2.3), pas dans l'énoncé. La
     docstring porte la même phrase que le rapport.

8. **`exitFails_counterexample`, la nécessité de `Regular`.**
   - Rapport, §3, D1 : « `exitFails_counterexample` montre qu'elle est nécessaire. »
   - Énoncé : dernier conjoint `¬ exitFails.Regular`.
   - Écart : l'énoncé donne une interface qui ne satisfait pas `Regular` et sur laquelle les
     conclusions échouent. Il ne porte que sur la condition `exit_noFail`. Le §7 (P1) le dit :
     « La nécessité de `notEnabled_obs` et d'`obsInhabited` n'a pas de contre-exemple ».

9. **`witness_w8_overlap`.**
   - Rapport, §7, P2 : « Exemple : W8 sous `globalStop`. »
   - Énoncé : `TrapPolicy.globalStop.Halts (W8.final .trap 5 .localStop) ∧
     (W8.final .trap 5 .localStop).AllEnded`.
   - Écart : la configuration de l'énoncé est celle que l'exécuteur calcule sous `localStop`
     (troisième argument de `W8.final`, A.2.3). `globalStop` n'apparaît que dans `Halts`.

10. **`witness_w10_c_domain`.**
    - Rapport, §6, H3 : « Les 36 entrelacements complets où la lecture observe la valeur écrite
      sont des pré-exécutions qui satisfont `PriorWrite` et où les deux contextes finissent. »
    - Énoncé : `W10.interleavings.length = 36 ∧ W10.interleavings.all (W10.interleavingOK pol) =
      true`.
    - Écart : l'énoncé est un test booléen. `W10.interleavingOK` (A.2.3) teste
      `(refIExec …).ok … = true`, `decide (PriorWrite …)` et les deux statuts `finished`.
      `PreExec` n'y apparaît pas : le passage de `ok` à une pré-exécution est un lemme à part, non
      reproduit. Que la liste contienne tous les entrelacements complets, sans répétition, n'est
      pas énoncé. La docstring porte la même phrase que le rapport.

11. **`witness_w9_local`, `witness_w9_twin`.**
    - Rapport, §5, W9 : « le parent prend son premier `join` et attend légalement le second » ;
      « Sous `localStop`, le témoin établit aussi que l'autorité racine du tampon n'a plus de mode
      effectif sur la feuille du contexte 2 : son autorité `Modify` reste active (aucun
      nettoyage). » ; jumeau : « les deux `join` réussissent ; le parent écrit le tampon ».
    - Énoncés : `witness_w9_local` a les conjoints `(…).LegalWait 0` et
      `effective (…).st.1.flat 0 2 = none` ; `witness_w9_twin` a les trois `status? … = some
      .finished`, `(W9.twinFinal pol).st.1.I 1 = .init` et les deux `lifeOf … = some .done`.
    - Écart : la requête sur laquelle le parent attend n'est pas énoncée. « son autorité `Modify`
      reste active » n'est pas un conjoint. Le succès des deux `join` et l'écriture du tampon ne
      sont pas des conjoints du jumeau. Dans `witness_w9_local`, `witness_w9_global` et
      `witness_w9_twin`, le premier conjoint est `(refIExec …).ok … = true`, non un `Run`.

12. **`KStep`.**
    - Rapport, §3, D5, D6 : « La prémisse du pas d'opération est la classe `ok` de D3, pas
      l'existence d'un pas de l'interface. »
    - Définition, constructeur `op` : `I.step r c o cfg.st st' → (¬ P.fallible r ∨ P.avail r c
      cfg.st) → …`.
    - Écart : forme différente. Le constructeur ne nomme pas `RealParams.Ok`. Il porte ses deux
      composants, avec l'état successeur `st'` qui sert à `cfg.afterOk`. Le constructeur `fail`
      nomme `P.Fail`.

13. **Énoncé 4.**
    - Rapport, résumé : « Prouvés tels qu'écrits | 1, 2, 3, 4, 6, 9, 10, 11, 14 ».
    - Énoncés : `RealParams.reject_not_ok_fail` conclut `¬ P.Ok r c o st ∧ ¬ P.Fail r c o st` ;
      `reject_no_step` conclut qu'il n'y a ni pas `.op` ni pas `.fail`.
    - Écart : forme différente de l'énoncé demandé (« est de classe `reject` dans D3 … ni pas
      d'échec ni passage en `trap` »). Le Lean n'a pas de classe `reject` propre à D3 : les quatre
      classes de `RealParams.classes` sont `P.Ok`, `P.Fail`, `I.reject`, `I.notEnabled`. « Ni
      passage en `trap` » n'est pas un conjoint ; la docstring de `reject_no_step` le donne comme
      conséquence.

14. **`preExec_ctxInv`.**
    - Rapport, §6, H6 : « Ses `frame` ouverts restent ouverts | `preExec_ctxInv`, W8 |
      indépendante ».
    - Énoncé : `(h : PreExec P pol statics p tr cfg) : CtxInv cfg`. Le champ `frames` de `CtxInv`
      (A.2.2) est `∀ c th, cfg.thr c = some th → cfg.st.1.Live c → openFrames th.kont + 1 =
      (cfg.st.1.stk c).length`.
    - Écart : l'énoncé est un invariant de chaque configuration. Il ne parle pas d'un contexte en
      `trap` et ne dit pas que quelque chose reste. La phrase du rapport en est une conséquence,
      avec `trapped_stays` et `trap_terminal` ; elle n'est pas énoncée à part.

#### A.6.3 Noms

Le rapport écrit sans leur préfixe des noms qui ne se résolvent pas sous cette forme dans
`Ern.ControlFlow`. Relevé mécanique sur les 315 identifiants entre accents graves des sections 1
à 10.

| Écrit dans le rapport | Nom Lean |
|---|---|
| `Regular` | `OpInterface.Regular` |
| `PendingReject`, `LegalWait`, `NoStep`, `Deadlock` | `Config.PendingReject`, `Config.LegalWait`, `Config.NoStep`, `Config.Deadlock` |
| `Fronts`, `Finished`, `Trapped`, `AllEnded`, `SomeTrapped` | `Config.Fronts`, `Config.Finished`, `Config.Trapped`, `Config.AllEnded`, `Config.SomeTrapped` |
| `InitialFinished`, `AllFinished` (non reproduits) | `Config.InitialFinished`, `Config.AllFinished` |
| `sWT`, `sTW` (non reproduits) | `W10.sWT`, `W10.sTW` |

Les autres identifiants non résolus sont des noms de champs ou de constructeurs écrits sans leur
type (`classes`, `exit_noFail`, `globalStop`, …), des noms de la référence écrits sans leur espace
de noms (`EventConsistent`, `RfWF`, …) et des mots des specs (`reject`, `trap`, …).

#### A.6.4 Docstring d'une définition et énoncés

Ce constat ne relève d'aucun des deux critères ci-dessus. Il est donné parce qu'il touche la
lecture des énoncés.

- Docstring de `IExec.final` (A.2.3) : « A witness always states `IExec.ok` beside it. » Quand
  l'exécuteur ne suit pas l'ordonnancement, `IExec.final` rend la configuration de départ et
  `IExec.trace` la liste vide ; `PriorWrite []` est vrai par définition.
- `witness_w10_b` : conjoints sur `W10.trace` et `W10.final` de l'ordonnancement `W10.schedB 5`,
  sans conjoint `IExec.ok`. Ses conjoints `¬ SoundPriorWrite …` et `¬ SoundAll …` ne dépendent
  pas de l'exécuteur.
- `witness_w10_c` : conjoints sur `W10.trace` et `W10.final` des ordonnancements `W10.schedC 9`
  et `W10.schedC 1`, sans conjoint `IExec.ok`. Pour `W10.schedC 9`, le conjoint
  `¬ PriorWrite (W10.trace …)` exclut la trace vide. Pour `W10.schedC 1`, le conjoint
  `PriorWrite (W10.trace …)` vaut aussi de la trace vide. Son conjoint `¬ SoundAll …` ne dépend
  pas de l'exécuteur.
- `witness_w8_overlap` et `witness_w9_situations` portent sur `W8.final` et `W9.final` sans
  conjoint `IExec.ok` ; pour le second, ce conjoint est dans `witness_w9_local`, sur le même
  ordonnancement.
