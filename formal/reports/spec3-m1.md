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
