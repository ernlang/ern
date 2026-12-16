# Spec 3, bloc B4 — invocations et contrats d'interface : rapport de formalisation exploratoire

Passe unique, livrée le 2026-12-16. Branche locale `formal/spec3-b4`.

| Repère | Valeur |
|---|---|
| Base de confiance `S` | `436141f84bf418cf7c130e614abd7ac333d8e680` |
| `T4` (pointe de `formal/spec3-b3`) | `73709d355651b4b919ed4e5e704637badaba7c7c`, arbre `3ed7d588bf6bd740a2b6a66f99b99aef5e968428` |
| Tête de code | `554aae2d0a25de9353293740dd59053aebde574a`, arbre `87c93bab4d0828336026e80f9e3dab84bf77cacb` |
| Commits de rapport antérieurs | `5561ecfe985e35dd9d3563e87e95e2c4969d8316` (première version de ce rapport) |

Aucun merge, push, PR ni étiquette. Ce rapport est commité après la tête de code, en deux commits qui ne touchent que ce fichier.

Livrables hors dépôt :
- `~/Downloads/spec3-b4.patch` : SHA-256 `cb71b3ae9b71a31f0195481f9853af845001979ae661aa415df82e95316528ca`.
- `~/Downloads/spec3-b4.exactdiff.tsv` (sortie finale) : SHA-256 `a56ed7107bbbdbd378fbcb39d9abdb441926ac9c6864531f47a0496be3f64451`, 14 012 lignes.
- `~/Downloads/spec3-b4.exactdiff-initial.tsv` : la sortie initiale (S contre `T4`), conservée à part, SHA-256 `6836481ac3a16172d5aca0aa4ac7f9a96033218005a3b1a3cba260bb3d7f7c09`.

Le brief et les sept pièces jointes restent hors dépôt.

Conventions du rapport :
- Les étiquettes A1 à F7 sont locales au brief. Les identifiants E385+ et A424+ sont ceux de la section 5.
- Statuts : `proved`, `refuted`, `partial`, `open`, `blocking`.
- Classes : général, conditionnel, instance (par calcul), test borné.
- Niveaux des témoins : 1 élaboration, 2 discipline de protocole, 3 noyau, 4 contrat.

## 1. Tâche 0

| Contrôle | Attendu | Obtenu |
|---|---|---|
| Sept empreintes SHA-256 des pièces | celles du brief | conformes, toutes les sept |
| `git cat-file -t S` | `commit` | `commit` |
| `git rev-parse formal/spec3-b3` | `73709d35…` | `73709d355651b4b919ed4e5e704637badaba7c7c` |
| `git rev-parse formal/spec3-b3^{tree}` | `3ed7d588…` | `3ed7d588bf6bd740a2b6a66f99b99aef5e968428` |
| `git rev-parse 5364d5b…^{tree}` | `732d0b34…` | `732d0b348e910d3041ac43d3c3fb0f1521a0b827` |
| `merge-base --is-ancestor S 5364d5b` | code 0 | 0 |
| `merge-base --is-ancestor ef3dd0a 5364d5b` | code 0 | 0 |
| `merge-base --is-ancestor 5364d5b formal/spec3-b3` | code 0 | 0 |
| `git diff --name-status 5364d5b formal/spec3-b3` | lignes sous `formal/reports/` seulement | `A formal/reports/spec3-b3.md` |
| `git status --porcelain` | aucun fichier suivi modifié | aucun ; voir l'inventaire sous le tableau |
| `git switch -c formal/spec3-b4 formal/spec3-b3` | branche créée, même pointe | créée à `73709d3` |
| `cat formal/lean-toolchain` | `leanprover/lean4:v4.35.0` | identique |
| `lake build` | succès, 289 jobs, aucun avertissement | succès, 289 jobs, 0 avertissement |
| SHA-256 du script de comparaison | `428bff4b…` | `428bff4b952d53f2ef990d7d1eb506afa1ad10ae238ec7e5d9168fd99fdb4490` |
| Comparaison exacte S contre `T4` | code 0 ; N 12 458 ; M, Mt, A, R vides ; U 15 017 ; externes 0/0/0 ; 2 768 avec `Classical.choice` ; 15 origines | code 0 ; N 12 458 (6 729 hors auxiliaires) ; M, Mt, A, R 0 ; U 15 017 (9 701) ; externes 0/0/0 ; 2 768 ; 15 origines |
| Sortie de la comparaison initiale | — | 12 490 lignes, SHA-256 `6836481a…`, identique à celui de la livraison précédente ; durée 2 min 33 |
| Deux fichiers Lean joints, élaborés hors dépôt | 15 théorèmes (11 et 4), sous `[propext, Quot.sound]` | 15 théorèmes, tous `[propext, Quot.sound]` ; 0,72 s et 1,34 s |

Inventaire des fichiers non suivis, jamais touchés : `formal/reports/spec1-archivage.md`, `spec1-dn001.md`, `spec1-gai.md` et `spec1-stability.md`.

Aucun cas d'arrêt et aucun des trois écarts admis. Une copie de travail détachée de `S` (`git worktree add --detach`, hors dépôt) a servi de base, construite par `lake build` ; elle est retirée à la fin de la passe.

## 2. État Git et build

### 2.1 Commits

Les 17 commits de `T4..554aae2`, dans l'ordre. Un module compilant par commit ; les deux `fix` corrigent des modules déjà commités sur cette branche (section 12).

| Commit | Objet |
|---|---|
| `2e707e4` | `Observe.lean` (A1) |
| `d956d57` | `RefWitnesses.lean` (A2) |
| `e8e0f68` | `EntryWitnesses.lean` (A3, A4) |
| `c799ee0` | `EntryWitnesses.lean` : `fail` défini, limite du runner, lectures avant/après O7 |
| `869c507` | `Plan.lean` (B1) |
| `6810ea5` | `PlanFacts.lean` (B2, D1, D2) |
| `f30cd43` | `Isolation.lean` (C3, D3) |
| `67e5c73` | `Reservation.lean` (B3) |
| `ea1fdc4` | `Entry.lean` (B5, B6, D3 étape 1) |
| `c821e68` | `Route.lean` (E2) |
| `033ced2` | `Contract.lean` (F1, F2) |
| `2cacf51` | fix : prémisse d'écriture partagée, progrès séparé de `Satisfies`, docstrings, retrait d'un énoncé |
| `a1c47f3` | `PlanDisc.lean` (D2 : correction de la décision) |
| `c9ab06c` | fix : espaces d'identités séparés dans `PStep.usesR` |
| `f6b3cdb` | `KernelWitnesses.lean` |
| `2046ba9` | `PlanWitnesses.lean` |
| `554aae2` | `CaseWitnesses.lean` |

Les messages suivent Conventional Commits, en anglais, sans `Co-Authored-By`. Le hook du dépôt ajoute des lignes `Entire-Checkpoint`.

### 2.2 Les trois `git diff` de l'audit

`git diff --name-status 436141f84bf418cf7c130e614abd7ac333d8e680 554aae2` : 193 lignes, soit 192 `A` et 1 `M` (`M formal/Ern.lean`). Toutes les lignes `A` sont sous `formal/Ern/ControlFlow/` ou `formal/reports/`. Le filtre suivant ne rend aucune ligne :

```
git diff --name-status 436141f84bf418cf7c130e614abd7ac333d8e680 HEAD \
  | grep -v -E '^(A\s+formal/(Ern/ControlFlow|reports)/|M\s+formal/Ern\.lean$)'
```

`git diff --name-status 73709d3 554aae2` :

```
M	formal/Ern.lean
A	formal/Ern/ControlFlow/B4/CaseWitnesses.lean
A	formal/Ern/ControlFlow/B4/Contract.lean
A	formal/Ern/ControlFlow/B4/Entry.lean
A	formal/Ern/ControlFlow/B4/EntryWitnesses.lean
A	formal/Ern/ControlFlow/B4/Isolation.lean
A	formal/Ern/ControlFlow/B4/KernelWitnesses.lean
A	formal/Ern/ControlFlow/B4/Observe.lean
A	formal/Ern/ControlFlow/B4/Plan.lean
A	formal/Ern/ControlFlow/B4/PlanDisc.lean
A	formal/Ern/ControlFlow/B4/PlanFacts.lean
A	formal/Ern/ControlFlow/B4/PlanWitnesses.lean
A	formal/Ern/ControlFlow/B4/RefWitnesses.lean
A	formal/Ern/ControlFlow/B4/Reservation.lean
A	formal/Ern/ControlFlow/B4/Route.lean
```

`git diff 73709d3 554aae2 -- formal/Ern.lean` (lignes modifiées) : 14 lignes `+import Ern.ControlFlow.B4.<Module>`, pour les modules Observe, RefWitnesses, EntryWitnesses, Plan, PlanFacts, Isolation, Reservation, Entry, Route, Contract, PlanDisc, KernelWitnesses, PlanWitnesses et CaseWitnesses. Aucune ligne supprimée.

`git status --porcelain` à la tête de code : les quatre rapports `spec1-*.md` non suivis, et ce rapport avant son commit.

### 2.3 Build

`lake build` complet à la tête de code : 303 jobs, succès, 0 avertissement, 0 erreur. Contrôles textuels :
- la grep d'AGENTS (`sorry|admit|native_decide|axiom`) ne rend rien ;
- `grep -rn 'noncomputable' formal/Ern/ControlFlow/` ne rend rien.

`set_option` :
- aucun `maxHeartbeats` ni `synthInstance.*` ;
- chaque module ouvre par `set_option autoImplicit false` au niveau du fichier, comme les modules `ControlFlow` antérieurs (les vingt de `B3/` aussi). Ce n'est pas une des options visées par la règle du brief.

### 2.4 Durées d'élaboration

Chaque module élaboré seul (`lake env lean Ern/ControlFlow/B4/<M>.lean`, dépendances construites). Chacun compile aussi seul par `lake build Ern.ControlFlow.B4.<M>`. Les modules d'énoncés généraux (Plan, PlanFacts, PlanDisc, Isolation, Reservation, Entry, Route, Contract) n'importent ni `Ern.Corpus.Runner` ni une base de témoins.

| Module | Rôle | Importe | Durée |
|---|---|---|---|
| `Observe` | A1 | `ControlFlow.UnitKernelWitnesses` (exécuteur) | 0,63 s |
| `RefWitnesses` | A2 | `Observe` | 2,18 s |
| `EntryWitnesses` | A3, A4 | `RefWitnesses` | 1,21 s |
| `Plan` | B1 | rien | 0,87 s |
| `PlanFacts` | B2, D1, D2 | `Plan` | 0,67 s |
| `PlanDisc` | D2 | `PlanFacts` | 0,45 s |
| `Isolation` | C3, D3 | `MemoryModel.Access.Main` | 0,60 s |
| `Reservation` | B3 | `Isolation` | 0,57 s |
| `Entry` | B5, B6 | `Isolation` | 0,44 s |
| `Route` | E2 | `MemoryModel.Access.Main` | 0,44 s |
| `Contract` | F1, F2 | `Reservation` | 0,49 s |
| `KernelWitnesses` | témoins des énoncés généraux | `Observe`, `Contract`, `Entry`, `Route` | 0,77 s |
| `PlanWitnesses` | B7, B8, D2–D3 | `PlanDisc`, `KernelWitnesses` | 1,84 s |
| `CaseWitnesses` | F4, C3, D4, B4-T12 | `PlanWitnesses` | 0,70 s |

## 3. Audit

### 3.1 Comparaison exacte S contre `554aae2`

Script inchangé (SHA-256 `428bff4b…`), lancé depuis `formal/` de la tête :

```
lake env lean --run <scratchpad>/exactdiff.lean <base>/formal <head>/formal --lists
```

Code de sortie 0, durée 2 min 31. Lignes de synthèse, telles quelles :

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

Contrôle explicite des compteurs, chacun conforme :
- M, Mt, A et R sont à 0.
- U vaut 15 017, soit toutes les déclarations `Ern.*` de la base. U est strict : 0 identité seulement au renommage près.
- 0 déclaration a changé de module.
- Constantes externes : 0 modifiée, 0 seulement dans la tête, 0 seulement dans la base.
- 0 axiome hors de l'ensemble admis, 0 porteur externe employé directement, 0 désaccord entre les deux calculs d'axiomes.
- N passe de 12 458 à `T4` à 13 980, soit +1 522. Les 1 522 déclarations nouvelles sont toutes dans les modules `Ern.ControlFlow.B4.*`.
- Le nombre de déclarations N, M ou A dépendant de `Classical.choice` reste 2 768 : aucune déclaration de B4 n'en dépend.
- Les quinze origines sont exactement celles de `T4` (comparaison des lignes `origin` des deux sorties) :

```
Ern.ConcurrencyModel.acquire_classes
Ern.ConcurrencyModel.loss_marker_modify
Ern.ConcurrencyModel.newMutex_outcomes
Ern.ConcurrencyModel.no_race
Ern.ConcurrencyModel.pair_confined
Ern.ConcurrencyModel.pair_exclusive
Ern.ConcurrencyModel.requests_have_outcome
Ern.ConcurrencyModel.resetLock_outcomes
Ern.ConcurrencyModel.unlock_outcomes
Ern.ConcurrencyModel.witness_s8_twin
Ern.ConcurrencyModel.Events.instDecidableRelFinMoToGraph
Ern.ConcurrencyModel.Events.instDecidableRelFinRfToGraph
Ern.ConcurrencyModel.Events.Graph.instDecidableConflictOfDecidableEq
Ern.ConcurrencyModel.Events.Graph.instDecidableEventConsistent
Ern.ConcurrencyModel.Events.Graph.instDecidableRelHB
```

Aucune origine nouvelle n'apparaît, donc aucune n'est à signaler.

Module d'attribution des déclarations déjà N à `T4`, contrôlé par jointure des colonnes 2 (nom) et 3 (module) des lignes N des deux sorties :

```
awk -F'\t' '$1=="N"{print $2"\t"$3}' spec3-b4.exactdiff-initial.tsv | sort > n-t4.txt
awk -F'\t' '$1=="N"{print $2"\t"$3}' spec3-b4.exactdiff.tsv | sort > n-head.txt
join -t$'\t' n-t4.txt n-head.txt | awk -F'\t' '$2!=$3' | wc -l   # 0
join -t$'\t' -v1 n-t4.txt n-head.txt | wc -l                      # 0
```

Les 12 458 déclarations N de la sortie initiale sont toutes N dans la sortie finale, avec le même module. Aucun auxiliaire n'a changé de module d'attribution.

### 3.2 Axiomes des théorèmes nouveaux

`collectAxioms` (la fonction de `#print axioms`) pour chacun des 122 théorèmes écrits depuis `T4` est lu dans la colonne 6 de la sortie finale. Résultat : 118 théorèmes sous `[propext, Quot.sound]`, 4 sous `[propext]`, aucun autre axiome, aucun `Classical.choice`.

Les 148 définitions numérotées se répartissent ainsi : 72 sans axiome, 46 sous `[propext]` et 30 sous `[propext, Quot.sound]`.

Pendant la passe, `#print axioms` a été lancé à part sur `resvOneStep_refuted`, `rr_isolation` et `rf_frame` : `[propext, Quot.sound]` pour chacun.

| Id | Théorème | Axiomes |
|---|---|---|
| A424 | `B4.observe_cons` | propext, Quot.sound |
| A425 | `B4.observe_ne_limit` | propext, Quot.sound |
| A426 | `B4.observe_accepted` | propext, Quot.sound |
| A427 | `B4.accepted_observe` | propext, Quot.sound |
| A428 | `B4.observe_stopped` | propext, Quot.sound |
| A429 | `B4.W.framing_witness_rejected_at_entry` | propext, Quot.sound |
| A430 | `B4.W.origin_exercisable_during_the_invocation` | propext, Quot.sound |
| A431 | `B4.W.origin_and_modify_derivative_not_yielded_together` | propext, Quot.sound |
| A432 | `B4.W.value_parameter_and_result_by_transfer` | propext, Quot.sound |
| A433 | `B4.W.entry_accepted_for_several_local_shapes` | propext, Quot.sound |
| A434 | `B4.W.result_authority_reaches_the_transferred_result` | propext, Quot.sound |
| A435 | `B4.W.result_depending_on_the_caller` | propext, Quot.sound |
| A436 | `B4.W.receiver_acquires_a_dependency` | propext, Quot.sound |
| A437 | `B4.W.reanchoring_stops_at_the_place_held_origin` | propext, Quot.sound |
| A438 | `B4.W.nested_invocations` | propext, Quot.sound |
| A439 | `B4.W.observe_derivative_held_until_the_invocation` | propext, Quot.sound |
| A440 | `B4.W.later_argument_keeps_an_observe_derivative` | propext, Quot.sound |
| A441 | `B4.W.result_destination_not_reserved_by_the_kernel` | propext, Quot.sound |
| A442 | `B4.W.release_through_a_place_held_source` | propext, Quot.sound |
| A443 | `B4.W.origin_after_exit_is_the_place_held_origin` | propext, Quot.sound |
| A444 | `B4.W.q7o_candidate_not_reached` | propext, Quot.sound |
| A445 | `B4.W.q7o_rejected_by_origin_protection` | propext, Quot.sound |
| A446 | `B4.W.q7o_accepted_without_t` | propext, Quot.sound |
| A447 | `B4.W.q7c_entry_effect` | propext, Quot.sound |
| A448 | `B4.W.q7c_no_single_provider` | propext, Quot.sound |
| A449 | `B4.W.q7c_entry_checks` | propext, Quot.sound |
| A450 | `B4.W.q7c_after_release` | propext, Quot.sound |
| A451 | `B4.W.anch_readings` | propext, Quot.sound |
| A452 | `B4.W.dep_readings` | propext, Quot.sound |
| A453 | `B4.W.held_readings` | propext, Quot.sound |
| A454 | `B4.W.observe_fail` | propext, Quot.sound |
| A455 | `B4.W.observe_limit` | propext, Quot.sound |
| A456 | `B4.phase1_reparam` | propext, Quot.sound |
| A457 | `B4.releases_anon` | propext |
| A458 | `B4.modifies_anon` | propext |
| A459 | `B4.prePlan_reparam` | propext, Quot.sound |
| A460 | `B4.calleePlan_deliver` | propext, Quot.sound |
| A461 | `B4.calleePlan_no_deliver` | propext, Quot.sound |
| A462 | `B4.callStep_eq` | propext, Quot.sound |
| A463 | `B4.elabCall_ends` | propext, Quot.sound |
| A464 | `B4.step_old` | propext, Quot.sound |
| A465 | `B4.mode_le_ancs` | propext, Quot.sound |
| A466 | `B4.no_effective_modify` | propext, Quot.sound |
| A467 | `B4.no_modify_right` | propext, Quot.sound |
| A468 | `B4.resv_step` | propext, Quot.sound |
| A469 | `B4.resv_after` | propext, Quot.sound |
| A470 | `B4.ResvRun.preserve` | propext, Quot.sound |
| A471 | `B4.entry_params` | propext, Quot.sound |
| A472 | `B4.rinv_enter` | propext, Quot.sound |
| A473 | `B4.entry_old_agree` | propext, Quot.sound |
| A474 | `B4.effective_none_of_modify_desc` | propext, Quot.sound |
| A475 | `B4.rinv_effective` | propext, Quot.sound |
| A476 | `B4.rinv_exclusive` | propext, Quot.sound |
| A477 | `B4.rinv_grounds` | propext, Quot.sound |
| A478 | `B4.rinv_holder` | propext |
| A479 | `B4.endUse_chain` | propext, Quot.sound |
| A480 | `B4.free_chain` | propext, Quot.sound |
| A481 | `B4.Shrink.org` | propext, Quot.sound |
| A482 | `B4.Shrink.ancs` | propext, Quot.sound |
| A483 | `B4.shrink_map` | propext, Quot.sound |
| A484 | `B4.shrink_rfl` | propext, Quot.sound |
| A485 | `B4.Shrink.trans` | propext |
| A486 | `B4.rinv_shrink` | propext, Quot.sound |
| A487 | `B4.exit_ancs_sub` | propext, Quot.sound |
| A488 | `B4.ancs_append_lt` | propext, Quot.sound |
| A489 | `B4.rinv_extend` | propext, Quot.sound |
| A490 | `B4.rinv_step` | propext, Quot.sound |
| A491 | `B4.rinv_leaf` | propext, Quot.sound |
| A492 | `B4.usable_of_rinv` | propext, Quot.sound |
| A493 | `B4.init_step` | propext, Quot.sound |
| A494 | `B4.NoUseRun.preserve` | propext, Quot.sound |
| A495 | `B4.deliver_step` | propext, Quot.sound |
| A496 | `B4.resultDiscB_sound` | propext, Quot.sound |
| A497 | `B4.KW.inv_of` | propext, Quot.sound |
| A498 | `B4.KW.obsCoverB_sound` | propext, Quot.sound |
| A499 | `B4.KW.rinvB_sound` | propext, Quot.sound |
| A500 | `B4.KW.nolentB_sound` | propext, Quot.sound |
| A501 | `B4.KW.resvOneStep_refuted` | propext, Quot.sound |
| A502 | `B4.KW.rv0_exit_ends` | propext, Quot.sound |
| A503 | `B4.KW.resv_interval` | propext, Quot.sound |
| A504 | `B4.KW.resv_twin` | propext, Quot.sound |
| A505 | `B4.KW.rr_enter` | propext, Quot.sound |
| A506 | `B4.KW.rr_enter_twin` | propext, Quot.sound |
| A507 | `B4.KW.rr_entry_params` | propext, Quot.sound |
| A508 | `B4.KW.rr_isolation` | propext, Quot.sound |
| A509 | `B4.KW.rr_twin` | propext, Quot.sound |
| A510 | `B4.KW.rf_frame` | propext, Quot.sound |
| A511 | `B4.KW.rf_twin` | propext, Quot.sound |
| A512 | `B4.KW.rt_route` | propext, Quot.sound |
| A513 | `B4.KW.rt_blocked` | propext, Quot.sound |
| A514 | `B4.PW.b44_push_len` | propext, Quot.sound |
| A515 | `B4.PW.b44_mut_g` | propext, Quot.sound |
| A516 | `B4.PW.b44_move_g` | propext, Quot.sound |
| A517 | `B4.PW.b44_move_h` | propext, Quot.sound |
| A518 | `B4.PW.b44_push_pop` | propext, Quot.sound |
| A519 | `B4.PW.b44_read_bump` | propext, Quot.sound |
| A520 | `B4.PW.b44_copy_bump` | propext, Quot.sound |
| A521 | `B4.PW.b44_fail_move` | propext, Quot.sound |
| A522 | `B4.PW.b44_fail_transform` | propext, Quot.sound |
| A523 | `B4.PW.b44_fail_after_result` | propext, Quot.sound |
| A524 | `B4.PW.mutG_disc_b` | propext, Quot.sound |
| A525 | `B4.PW.mutG_disc` | propext, Quot.sound |
| A526 | `B4.PW.mutG_isolation` | propext, Quot.sound |
| A527 | `B4.PW.disc_good` | propext, Quot.sound |
| A528 | `B4.PW.disc_write_endUse` | propext, Quot.sound |
| A529 | `B4.PW.disc_derive` | propext, Quot.sound |
| A530 | `B4.PW.disc_yield` | propext, Quot.sound |
| A531 | `B4.PW.disc_after` | propext, Quot.sound |
| A532 | `B4.PW.disc_route` | propext, Quot.sound |
| A533 | `B4.routeEx_exercisable` | propext, Quot.sound |
| A534 | `B4.not_exercisable_of_frame` | propext, Quot.sound |
| A535 | `B4.fp_sub_ancs` | propext, Quot.sound |
| A536 | `B4.nolent_no_chain` | propext, Quot.sound |
| A537 | `B4.nolent_no_use` | propext, Quot.sound |
| A538 | `B4.step_len` | propext, Quot.sound |
| A539 | `B4.nolent_step` | propext, Quot.sound |
| A540 | `B4.FrameRun.preserve` | propext, Quot.sound |
| A541 | `B4.CW.recursion_bounded` | propext, Quot.sound |
| A542 | `B4.CW.yielded_not_returned` | propext, Quot.sound |
| A543 | `B4.CW.protection_restored` | propext, Quot.sound |
| A544 | `B4.CW.exit_pinned` | propext, Quot.sound |
| A545 | `B4.CW.disc_release` | propext, Quot.sound |

### 3.3 Décomptes

Commande :

```
awk -F'\t' '$1=="N" && $3 ~ /^Ern\.ControlFlow\.B4\./ {print $4, $5}' ~/Downloads/spec3-b4.exactdiff.tsv | sort | uniq -c
```

Sortie :

```
  76 ctor user
 214 def aux
 482 def user
  28 induct user
  30 rec user
 404 thm aux
 288 thm user
```

| Décompte | Nombre |
|---|---|
| Déclarations nouvelles de B4, auxiliaires compris | 1 522 |
| Définitions numérotées E385–E532 (`def`, `abbrev`, `structure`, `inductive`, `instance` écrits) | 148 |
| Théorèmes écrits A424–A545 | 122 |
| Déclarations de théorème totales (`thm`, utilisateur et auxiliaires) | 692 |
| Théorèmes engendrés non auxiliaires (`sizeOf_spec` 59, `inj` 43, `injEq` 43, `eq` 7, `eq_def` 5, `brecOn` 4, `ofNat_ctorIdx` 2, projections de `RInv` 3) | 166 |
| Auxiliaires (`aux`, définitions 214 et théorèmes 404) | 618 |
| Instances engendrées par `deriving DecidableEq, Repr`, non numérotées | 50 |

## 4. Décisions de lecture

Chaque décision prend la lecture la plus conservatrice et ne change aucun verdict noyau.

| # | Point non tranché | Lecture retenue | Ce qu'elle exclut |
|---|---|---|---|
| R1 | A1 : « limite du runner » | Un élément sans rendu noyau (`render = none`) arrête l'observation en `limit n`. `observeR` est paramétré par le rendu. `obs` rend tout et n'atteint jamais `limit` (A425). | Une limite confondue avec un verdict du noyau |
| R2 | A1 : « premier pas non `ok` » | `Obs.stopped n v` : `n` est l'indice du pas dans la liste observée, `v ∈ {reject, fail}` (A428). | Un booléen seul |
| R3 | B1 : préparation de `CopyValue` | Lecture O9 du footprint par la source, à la position de l'opérande. Installation par écriture des feuilles du local frais par sa racine (4ᵉ colonne de la table de B4.4). | Une copie supposée sans pas noyau |
| R4 | B1 : ordre des cédés en O6 | Paramètres dans l'ordre de la signature, puis exigences implicites dans l'ordre déclaré, puis `r`. Locaux : ceux des paramètres par valeur dans l'ordre de la signature, puis le schéma privé. | Tout ordre dépendant des noms |
| R5 | B1 : arête interrompue | `elabFail` libère, dans l'ordre textuel, toutes les réservations vivantes du site, `Observe` comprises. B4.4 ne fixe pas d'ordre ; l'ordre textuel est celui des autres phases. | La libération des seules réservations remplacées |
| R6 | B1 : identités fraîches des sous-plans | Numérotées depuis le début du sous-plan (`Arg.env`). Les désignations du site restent relatives au fragment englobant. | Des identités fournies |
| R7 | D1 : suffixe de B2 | La machine structurée de B2 n'est pas raccordée. Les fermetures sont données comme les opérations qu'elle produit (`Callee.closings`). | Toute affirmation sur la machine de B2 elle-même |
| R8 | B1 : erreurs de formation | Table des paramètres non bijective, mode de l'opérande différent de la signature, référence hors domaine : l'élaboration rend `none`. | Une valeur par défaut sur un indice hors domaine |
| R9 | F2 : « ni cédée ni prêtée » | Non cédée : toujours détenue par la frame `f` du caller. Non prêtée : aucun descendant actif ne couvre une feuille de son footprint (`RInv` sur chaque feuille ; `NoLent`, E528). | Les autorités racines, `Observe` ou détenues par une place (hors du cas traité) |
| R10 | F1 : « pas rejetés compris » | Les exécutions arrêtées par un pas non `ok` appartiennent à l'ensemble quantifié et passent par une relation d'arrêt (`stopRel`). Le progrès est un prédicat séparé (`Progress`, E527). | Un contrat qui exigerait qu'aucun pas ne soit rejeté |
| R11 | B3 : « écriture partagée sous son contrat » | La prémisse exclut seulement une écriture partagée **de `l`**. Dans la preuve de A468, elle ne sert qu'à la projection `I l` (S1 §68 met la feuille à `Init`). Aucun énoncé séparé n'est donné sans elle. | L'exclusion de toute écriture partagée |
| R12 | D2 : identités nommées par une opération | Autorités et places sont comparées séparément (`KOp.auths`, `KOp.places`), car le noyau a deux espaces d'identités. | Qu'une place de même numéro que `r` compte comme un usage de `r` |
| R13 | B8 : encodage des lignes de B4.4 | Voir le détail sous le tableau. | — |
| R14 | B7 : moment de l'issue de `fallible()` | Avant le premier pas de son sous-plan (`k = 0`). Le cas `k = 1` est donné à part (A523, B4-T26). | — |
| R15 | F4 : famille de reborrows | Profondeur `n` : dérivée `Modify` fraîche de l'autorité courante sur la feuille 0, O6 sans local privé, famille de profondeur `n−1`, O7, puis écriture par l'autorité courante (le droit est retrouvé). | — |

Détail de R13, l'encodage des lignes de B4.4 :
- Un appel interne rend une valeur dans un temporaire du caller, passé au site externe en `MoveValue`.
- `len()` rend une copie.
- Les mutateurs internes (`h`, `pop`, `bump`) prennent leur argument en `ModifyAccess`.
- Le receveur d'une méthode est le premier opérande.

## 5. Définitions E385 et suivantes

### 5.1 Décisions de représentation

Chacune ne change aucun verdict.

- **`Obs`** (E385) : inductif à trois constructeurs. `fail` et `reject` sont les deux valeurs de `Verdict` de l'exécuteur.
- **Plans** (`Plan.lean`) :
  - `KOp ι` est paramétré par le type des identités. `PStep` porte une opération, sa phase (`Phase`) et ses témoins déclarés (`AWit`, un par demande).
  - `Item`, `Arg`, `Operand`, `Site` et `Callee` sont mutuellement inductifs.
  - Les identités fraîches sont calculées par un compteur (`Ctx`), jamais fournies.
  - L'élaboration (`elabCall`, `elabItems`) est une fonction à carburant : carburant épuisé, elle rend `none`, sans valeur par défaut.
  - Le seul `getD` est la liste des feuilles de destination d'un callee sans résultat (`[]`). Elle n'est lue par aucun pas, `r` étant alors absente.
- **Propriétés du noyau** (`Isolation`, `Reservation`, `Contract`) :
  - les invariants (`RInv`, `ObsCover`, `NoLent`) sont des propositions sur `S3` ;
  - les intervalles (`ResvRun`, `NoUseRun`, `FrameRun`) sont des inductifs de pas acceptés, dont chaque maillon porte sa condition de protocole.
- **`ResultDisc`** (E470) : proposition sur une liste de `PStep`. `resultDiscB` (E471) en est une décision booléenne, correcte par A496. La complétude n'est pas prouvée.
- **`RouteEx`** (E522) : proposition récursive sur la chaîne, décidable par l'instance `instDecidableLinkOK` (E521) et `decRouteEx` (E523).
- **Décisions des témoins.** `rinvB`, `obsCoverB` et `nolentB` (E481–E483) sont des décisions bornées par `List.range` : `RInv.noDesc` quantifie sur toutes les identités. Leurs corrections sont A498 à A500.

### 5.2 Prémisses nommées et leur témoin d'habitation

Les témoins sont non triviaux : plan non vide, site à argument, corps non vide.

| Prémisse | Employée par | Témoin |
|---|---|---|
| `DDSound k` (S, B2) | A470, A494, A540 | `KD.ddSound KB : DDSound kB` (contrat de test de B2), employé par A503, A508, A510, A526. Habitation héritée de S et vide de contenu pour ce contrat : `KD.ddSound` se prouve par `fun _ _ h => h.elim`, car `KD.toK` pose `DeclaredDisjoint := fun _ _ => False` (`Corpus/Runner.lean`). |
| `KInv s`, `HeldAnchored s` (S) | A466–A470, A492–A494, A536–A540 | `inv_of` (A497) : tout état atteint par une séquence acceptée les satisfait (`reachable_inv`, S1 §57). Employé sur des états après entrée et écritures. |
| `ObsCover s o l` (E472) | A466, A467, A469, A470 | A503 : `obsCoverB_sound` (A498) sur l'état après `enter [] [lf, lf]; derive 0 [0] observe` |
| `ResvRun` (E473) | A470 | A503 : intervalle `enter [] [lf]`, écriture du local privé `2`, `exit` (frame détentrice vivante, non courante) |
| `RInv s r l f` (E475) | A472, A490–A495, A536 | A505 et A508 sur `rr` ; A526 sur le plan élaboré `f(mut x, g(x))` (`rinvB_sound`, A499) |
| `NoUseRun` (E480) | A494 | A508 : `write 3 [2]; read 3 [2]` ; A526 : `read 5 [0]; write 7 [4]` |
| `NoLent s g f` (E528) | A536, A537, A539, A540 | A510 (`nolentB_sound`, A500) |
| `FrameRun` (E529) | A540 | A510 |
| `ResultDisc` (E470) | aucune (prédicat de discipline) | A525 sur le plan élaboré (`deliver = true`) ; A527 |
| `RouteEx` (E522) | A533 | A512 : route `[2, 1]` |
| Pas accepté `enter ps ls` | A471, A472 | A505, A507 |

Trois propositions sont des énoncés et non des prémisses : `ResvOneStep` (E485, réfuté), `EntryLocalSchemaIndependence` (E474, `open` pour moitié) et `Recursion` (E532, `open`).

`Contract`, `Satisfies` et `Progress` ne sont prémisses d'aucun énoncé. Aucun contrat concret satisfait n'est construit (F1 `partial`).

### 5.3 Clauses gelées non représentées

Pour chaque contrôle ou prédicat de protocole, la docstring liste ces clauses.

| Prédicat | Non représenté |
|---|---|
| `Plan` (élaboration) | modèle de types de Spec 4 (copie admissible, représentation, `EndAdmissible`), supports de `Flow0` au-delà des réservations, machine de scopes de B2 (R7), issues internes au corps |
| `PStep.usesR`, `ResultDisc` | footprints autres que `D` connus seulement par les témoins déclarés, O5 vers une autre ancre, pins, effets des contextes distants (B7), correspondance entre témoins déclarés et réels |
| `RInv` | contenu de `l` (modèle de B1), ancres `D` de la destination, ownership, pins |
| `KUseR` / `KUse` | usages qui gardent l'invariant ; O5 citant `r` comme ancre ; pins |
| `ObsCover`, `ResvRun` | contenu de `l`, autres feuilles, stockage possédé par l'unité de `l` |
| `RouteEx` | modes effectifs sur les feuilles de la requête elle-même (S1 §60–§75, contrôlés par le pas) ; `ReborrowBinding`, `ReturnRoute` (E1) |
| `NoLent`, `FrameRun` | autorités racines, `Observe`, détenues par une place ; O5, ownership, pins, administration, effets implicites |
| `Contract` | relations de ressources des paramètres, exigences globales et implicites, éligibilité (à encoder dans les relations d'un contrat concret) |

### 5.4 Table des identifiants

Les numéros suivent l'ordre des lots. Chaque module est rangé au lot de son objet principal, puis numéroté dans l'ordre de ses déclarations :

| Lot | Modules, dans l'ordre |
|---|---|
| A | `Observe`, `RefWitnesses`, `EntryWitnesses` |
| B | `Plan`, `PlanFacts`, `Reservation`, `Entry` |
| C | `Isolation` |
| D | `PlanDisc`, `KernelWitnesses`, `PlanWitnesses` |
| E | `Route` |
| F | `Contract`, `CaseWitnesses` |

Ce n'est pas l'ordre d'import de la section 2.4. Les deux modules de témoins transverses sont rangés au lot D, celui de D2 et D3.

Définitions :

| Id | Genre | Nom | Module |
|---|---|---|---|
| E385 | inductive | `Obs` | Observe |
| E386 | def | `Obs.succ` | Observe |
| E387 | def | `observeR` | Observe |
| E388 | def | `observe` | Observe |
| E389 | abbrev | `obs` | Observe |
| E390 | def | `q7o` | RefWitnesses |
| E391 | def | `q7c` | RefWitnesses |
| E392 | def | `call` | RefWitnesses |
| E393 | def | `dep` | RefWitnesses |
| E394 | def | `depLocal` | RefWitnesses |
| E395 | def | `recv` | RefWitnesses |
| E396 | def | `recvOld` | RefWitnesses |
| E397 | def | `anch` | RefWitnesses |
| E398 | def | `nestYield` | RefWitnesses |
| E399 | def | `resv1` | RefWitnesses |
| E400 | def | `kept` | RefWitnesses |
| E401 | def | `held` | RefWitnesses |
| E402 | def | `anchP` | RefWitnesses |
| E403 | def | `originAfter` | RefWitnesses |
| E404 | abbrev | `q7oS` | EntryWitnesses |
| E405 | abbrev | `q7cPre` | EntryWitnesses |
| E406 | abbrev | `q7cS` | EntryWitnesses |
| E407 | abbrev | `q7cR` | EntryWitnesses |
| E408 | def | `rdA` | EntryWitnesses |
| E409 | def | `twoIssues` | EntryWitnesses |
| E410 | inductive | `KMode` | Plan |
| E411 | inductive | `PMode` | Plan |
| E412 | def | `PMode.reserves` | Plan |
| E413 | def | `PMode.replaces` | Plan |
| E414 | def | `PMode.byValue` | Plan |
| E415 | inductive | `Ref` | Plan |
| E416 | inductive | `KOp` | Plan |
| E417 | inductive | `Phase` | Plan |
| E418 | structure | `AWit` | Plan |
| E419 | structure | `PStep` | Plan |
| E420 | structure | `Desig` | Plan |
| E421 | structure | `Impl` | Plan |
| E422 | inductive | `Item` | Plan |
| E423 | inductive | `Arg` | Plan |
| E424 | inductive | `Operand` | Plan |
| E425 | inductive | `Site` | Plan |
| E426 | inductive | `Callee` | Plan |
| E427 | structure | `Env` | Plan |
| E428 | def | `Env.top` | Plan |
| E429 | def | `Env.ref` | Plan |
| E430 | def | `omap` | Plan |
| E431 | def | `KOp.inst` | Plan |
| E432 | def | `AWit.inst` | Plan |
| E433 | def | `PStep.inst` | Plan |
| E434 | structure | `Ctx` | Plan |
| E435 | def | `rootCount` | Plan |
| E436 | def | `Ctx.next` | Plan |
| E437 | def | `Ctx.run` | Plan |
| E438 | def | `rootTable` | Plan |
| E439 | def | `shiftShape` | Plan |
| E440 | def | `under` | Plan |
| E441 | def | `leavesOf` | Plan |
| E442 | structure | `OInfo` | Plan |
| E443 | def | `Desig.res` | Plan |
| E444 | def | `Arg.parts` | Plan |
| E445 | def | `Arg.env` | Plan |
| E446 | def | `operandStep` | Plan |
| E447 | def | `phase1` | Plan |
| E448 | def | `releases` | Plan |
| E449 | def | `modifies` | Plan |
| E450 | def | `implicits` | Plan |
| E451 | def | `resultStep` | Plan |
| E452 | def | `alook` | Plan |
| E453 | def | `byParam` | Plan |
| E454 | def | `yielded` | Plan |
| E455 | def | `paramTable` | Plan |
| E456 | def | `layout` | Plan |
| E457 | def | `installs` | Plan |
| E458 | def | `calleePlan` | Plan |
| E459 | def | `prePlan` | Plan |
| E460 | def | `callStep` | Plan |
| E461 | def | `itemsWith` | Plan |
| E462 | def | `elabCall` | Plan |
| E463 | def | `elabItems` | Plan |
| E464 | def | `elabFail` | Plan |
| E465 | def | `Operand.reparam` | PlanFacts |
| E466 | def | `OInfo.anon` | PlanFacts |
| E467 | def | `KOp.auths` | PlanFacts |
| E468 | def | `KOp.places` | PlanFacts |
| E469 | def | `PStep.usesR` | PlanFacts |
| E470 | def | `ResultDisc` | PlanFacts |
| E471 | def | `resultDiscB` | PlanFacts |
| E472 | def | `ObsCover` | Reservation |
| E473 | inductive | `ResvRun` | Reservation |
| E474 | def | `EntryLocalSchemaIndependence` | Entry |
| E475 | structure | `RInv` | Isolation |
| E476 | def | `Shrink` | Isolation |
| E477 | def | `KUseR` | Isolation |
| E478 | def | `KUseL` | Isolation |
| E479 | def | `KUse` | Isolation |
| E480 | inductive | `NoUseRun` | Isolation |
| E481 | def | `obsCoverB` | KernelWitnesses |
| E482 | def | `rinvB` | KernelWitnesses |
| E483 | def | `nolentB` | KernelWitnesses |
| E484 | def | `rv0` | KernelWitnesses |
| E485 | def | `ResvOneStep` | KernelWitnesses |
| E486 | def | `rv` | KernelWitnesses |
| E487 | def | `rr0` | KernelWitnesses |
| E488 | def | `rr` | KernelWitnesses |
| E489 | def | `rf` | KernelWitnesses |
| E490 | def | `rt` | KernelWitnesses |
| E491 | def | `toMode` | PlanWitnesses |
| E492 | def | `toOp` | PlanWitnesses |
| E493 | def | `render` | PlanWitnesses |
| E494 | def | `pre` | PlanWitnesses |
| E495 | def | `e0` | PlanWitnesses |
| E496 | def | `c0` | PlanWitnesses |
| E497 | def | `obsP` | PlanWitnesses |
| E498 | def | `after` | PlanWitnesses |
| E499 | def | `dx` | PlanWitnesses |
| E500 | def | `w1` | PlanWitnesses |
| E501 | def | `gCallee` | PlanWitnesses |
| E502 | def | `hCallee` | PlanWitnesses |
| E503 | def | `inner` | PlanWitnesses |
| E504 | def | `outer` | PlanWitnesses |
| E505 | def | `shp` | PlanWitnesses |
| E506 | def | `fCallee` | PlanWitnesses |
| E507 | def | `wx` | PlanWitnesses |
| E508 | def | `planOf` | PlanWitnesses |
| E509 | def | `fallCallee` | PlanWitnesses |
| E510 | def | `tSite` | PlanWitnesses |
| E511 | def | `tCallee` | PlanWitnesses |
| E512 | def | `opsMove` | PlanWitnesses |
| E513 | def | `opsTransform` | PlanWitnesses |
| E514 | abbrev | `planMutG` | PlanWitnesses |
| E515 | def | `pfxK` | PlanWitnesses |
| E516 | def | `pfx` | PlanWitnesses |
| E517 | def | `wP` | PlanWitnesses |
| E518 | def | `dlv` | PlanWitnesses |
| E519 | def | `both` | PlanWitnesses |
| E520 | def | `LinkOK` | Route |
| E521 | instance | `instDecidableLinkOK` | Route |
| E522 | def | `RouteEx` | Route |
| E523 | instance | `decRouteEx` | Route |
| E524 | inductive | `ORun` | Contract |
| E525 | structure | `Contract` | Contract |
| E526 | def | `Satisfies` | Contract |
| E527 | def | `Progress` | Contract |
| E528 | def | `NoLent` | Contract |
| E529 | inductive | `FrameRun` | Contract |
| E530 | def | `rp` | CaseWitnesses |
| E531 | def | `fam` | CaseWitnesses |
| E532 | def | `Recursion` | CaseWitnesses |

Énoncés, même ordre (énoncés élaborés en 6.2) :

| Id | Énoncé | Module |
|---|---|---|
| A424 | `observe_cons` | Observe |
| A425 | `observe_ne_limit` | Observe |
| A426 | `observe_accepted` | Observe |
| A427 | `accepted_observe` | Observe |
| A428 | `observe_stopped` | Observe |
| A429 | `framing_witness_rejected_at_entry` | RefWitnesses |
| A430 | `origin_exercisable_during_the_invocation` | RefWitnesses |
| A431 | `origin_and_modify_derivative_not_yielded_together` | RefWitnesses |
| A432 | `value_parameter_and_result_by_transfer` | RefWitnesses |
| A433 | `entry_accepted_for_several_local_shapes` | RefWitnesses |
| A434 | `result_authority_reaches_the_transferred_result` | RefWitnesses |
| A435 | `result_depending_on_the_caller` | RefWitnesses |
| A436 | `receiver_acquires_a_dependency` | RefWitnesses |
| A437 | `reanchoring_stops_at_the_place_held_origin` | RefWitnesses |
| A438 | `nested_invocations` | RefWitnesses |
| A439 | `observe_derivative_held_until_the_invocation` | RefWitnesses |
| A440 | `later_argument_keeps_an_observe_derivative` | RefWitnesses |
| A441 | `result_destination_not_reserved_by_the_kernel` | RefWitnesses |
| A442 | `release_through_a_place_held_source` | RefWitnesses |
| A443 | `origin_after_exit_is_the_place_held_origin` | RefWitnesses |
| A444 | `q7o_candidate_not_reached` | EntryWitnesses |
| A445 | `q7o_rejected_by_origin_protection` | EntryWitnesses |
| A446 | `q7o_accepted_without_t` | EntryWitnesses |
| A447 | `q7c_entry_effect` | EntryWitnesses |
| A448 | `q7c_no_single_provider` | EntryWitnesses |
| A449 | `q7c_entry_checks` | EntryWitnesses |
| A450 | `q7c_after_release` | EntryWitnesses |
| A451 | `anch_readings` | EntryWitnesses |
| A452 | `dep_readings` | EntryWitnesses |
| A453 | `held_readings` | EntryWitnesses |
| A454 | `observe_fail` | EntryWitnesses |
| A455 | `observe_limit` | EntryWitnesses |
| A456 | `phase1_reparam` | PlanFacts |
| A457 | `releases_anon` | PlanFacts |
| A458 | `modifies_anon` | PlanFacts |
| A459 | `prePlan_reparam` | PlanFacts |
| A460 | `calleePlan_deliver` | PlanFacts |
| A461 | `calleePlan_no_deliver` | PlanFacts |
| A462 | `callStep_eq` | PlanFacts |
| A463 | `elabCall_ends` | PlanFacts |
| A464 | `step_old` | Reservation |
| A465 | `mode_le_ancs` | Reservation |
| A466 | `no_effective_modify` | Reservation |
| A467 | `no_modify_right` | Reservation |
| A468 | `resv_step` | Reservation |
| A469 | `resv_after` | Reservation |
| A470 | `ResvRun.preserve` | Reservation |
| A471 | `entry_params` | Entry |
| A472 | `rinv_enter` | Entry |
| A473 | `entry_old_agree` | Entry |
| A474 | `effective_none_of_modify_desc` | Isolation |
| A475 | `rinv_effective` | Isolation |
| A476 | `rinv_exclusive` | Isolation |
| A477 | `rinv_grounds` | Isolation |
| A478 | `rinv_holder` | Isolation |
| A479 | `endUse_chain` | Isolation |
| A480 | `free_chain` | Isolation |
| A481 | `Shrink.org` | Isolation |
| A482 | `Shrink.ancs` | Isolation |
| A483 | `shrink_map` | Isolation |
| A484 | `shrink_rfl` | Isolation |
| A485 | `Shrink.trans` | Isolation |
| A486 | `rinv_shrink` | Isolation |
| A487 | `exit_ancs_sub` | Isolation |
| A488 | `ancs_append_lt` | Isolation |
| A489 | `rinv_extend` | Isolation |
| A490 | `rinv_step` | Isolation |
| A491 | `rinv_leaf` | Isolation |
| A492 | `usable_of_rinv` | Isolation |
| A493 | `init_step` | Isolation |
| A494 | `NoUseRun.preserve` | Isolation |
| A495 | `deliver_step` | Isolation |
| A496 | `resultDiscB_sound` | PlanDisc |
| A497 | `inv_of` | KernelWitnesses |
| A498 | `obsCoverB_sound` | KernelWitnesses |
| A499 | `rinvB_sound` | KernelWitnesses |
| A500 | `nolentB_sound` | KernelWitnesses |
| A501 | `resvOneStep_refuted` | KernelWitnesses |
| A502 | `rv0_exit_ends` | KernelWitnesses |
| A503 | `resv_interval` | KernelWitnesses |
| A504 | `resv_twin` | KernelWitnesses |
| A505 | `rr_enter` | KernelWitnesses |
| A506 | `rr_enter_twin` | KernelWitnesses |
| A507 | `rr_entry_params` | KernelWitnesses |
| A508 | `rr_isolation` | KernelWitnesses |
| A509 | `rr_twin` | KernelWitnesses |
| A510 | `rf_frame` | KernelWitnesses |
| A511 | `rf_twin` | KernelWitnesses |
| A512 | `rt_route` | KernelWitnesses |
| A513 | `rt_blocked` | KernelWitnesses |
| A514 | `b44_push_len` | PlanWitnesses |
| A515 | `b44_mut_g` | PlanWitnesses |
| A516 | `b44_move_g` | PlanWitnesses |
| A517 | `b44_move_h` | PlanWitnesses |
| A518 | `b44_push_pop` | PlanWitnesses |
| A519 | `b44_read_bump` | PlanWitnesses |
| A520 | `b44_copy_bump` | PlanWitnesses |
| A521 | `b44_fail_move` | PlanWitnesses |
| A522 | `b44_fail_transform` | PlanWitnesses |
| A523 | `b44_fail_after_result` | PlanWitnesses |
| A524 | `mutG_disc_b` | PlanWitnesses |
| A525 | `mutG_disc` | PlanWitnesses |
| A526 | `mutG_isolation` | PlanWitnesses |
| A527 | `disc_good` | PlanWitnesses |
| A528 | `disc_write_endUse` | PlanWitnesses |
| A529 | `disc_derive` | PlanWitnesses |
| A530 | `disc_yield` | PlanWitnesses |
| A531 | `disc_after` | PlanWitnesses |
| A532 | `disc_route` | PlanWitnesses |
| A533 | `routeEx_exercisable` | Route |
| A534 | `not_exercisable_of_frame` | Contract |
| A535 | `fp_sub_ancs` | Contract |
| A536 | `nolent_no_chain` | Contract |
| A537 | `nolent_no_use` | Contract |
| A538 | `step_len` | Contract |
| A539 | `nolent_step` | Contract |
| A540 | `FrameRun.preserve` | Contract |
| A541 | `recursion_bounded` | CaseWitnesses |
| A542 | `yielded_not_returned` | CaseWitnesses |
| A543 | `protection_restored` | CaseWitnesses |
| A544 | `exit_pinned` | CaseWitnesses |
| A545 | `disc_release` | CaseWitnesses |

### 5.5 Signatures élaborées

Sortie de `PrettyPrinter.ppSignature` sur chaque constante, avec les constructeurs des inductifs (outil hors dépôt). `B4.` abrège `Ern.ControlFlow.B4.` et `Access.` abrège `Ern.MemoryModel.Access.`.

```lean
-- E385 · Observe
B4.Obs : Type
  | B4.Obs.accepted (n : Nat) : B4.Obs
  | B4.Obs.stopped (n : Nat) (v : Ern.Corpus.Verdict) : B4.Obs
  | B4.Obs.limit (n : Nat) : B4.Obs

-- E386 · Observe
B4.Obs.succ : B4.Obs → B4.Obs

-- E387 · Observe
B4.observeR (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  {α : Type} (render : α → Option Ern.Corpus.Op) (L : Arena.LState) :
  List α → B4.Obs

-- E388 · Observe
B4.observe (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (L : Arena.LState) (os : List Ern.Corpus.Op) : B4.Obs

-- E389 · Observe
B4.obs (os : List Ern.Corpus.Op) : B4.Obs

-- E390 · RefWitnesses
B4.W.q7o : List Ern.Corpus.Op

-- E391 · RefWitnesses
B4.W.q7c : List Ern.Corpus.Op

-- E392 · RefWitnesses
B4.W.call : List Ern.Corpus.Op

-- E393 · RefWitnesses
B4.W.dep : List Ern.Corpus.Op

-- E394 · RefWitnesses
B4.W.depLocal : List Ern.Corpus.Op

-- E395 · RefWitnesses
B4.W.recv : List Ern.Corpus.Op

-- E396 · RefWitnesses
B4.W.recvOld : List Ern.Corpus.Op

-- E397 · RefWitnesses
B4.W.anch : List Ern.Corpus.Op

-- E398 · RefWitnesses
B4.W.nestYield : List Ern.Corpus.Op

-- E399 · RefWitnesses
B4.W.resv1 : List Ern.Corpus.Op

-- E400 · RefWitnesses
B4.W.kept : List Ern.Corpus.Op

-- E401 · RefWitnesses
B4.W.held : List Ern.Corpus.Op

-- E402 · RefWitnesses
B4.W.anchP : List Ern.Corpus.Op

-- E403 · RefWitnesses
B4.W.originAfter (os : List Ern.Corpus.Op) (a : Nat) : Option (Option Nat)

-- E404 · EntryWitnesses
B4.W.q7oS : Access.S3

-- E405 · EntryWitnesses
B4.W.q7cPre : Access.S3

-- E406 · EntryWitnesses
B4.W.q7cS : Access.S3

-- E407 · EntryWitnesses
B4.W.q7cR : Access.S3

-- E408 · EntryWitnesses
B4.W.rdA (s : Access.S3) (a : Nat) :
  Option (Option Nat × Access.Holder × Bool)

-- E409 · EntryWitnesses
B4.W.twoIssues : List Ern.Corpus.Op

-- E410 · Plan
B4.KMode : Type
  | B4.KMode.observe : B4.KMode
  | B4.KMode.modify : B4.KMode

-- E411 · Plan
B4.PMode : Type
  | B4.PMode.observeAccess : B4.PMode
  | B4.PMode.modifyAccess : B4.PMode
  | B4.PMode.moveValue : B4.PMode
  | B4.PMode.copyValue : B4.PMode

-- E412 · Plan
B4.PMode.reserves : B4.PMode → Bool

-- E413 · Plan
B4.PMode.replaces : B4.PMode → Bool

-- E414 · Plan
B4.PMode.byValue : B4.PMode → Bool

-- E415 · Plan
B4.Ref : Type
  | B4.Ref.abs (n : Nat) : B4.Ref
  | B4.Ref.fresh (k : Nat) : B4.Ref
  | B4.Ref.param (i : Nat) : B4.Ref
  | B4.Ref.loc (j : Nat) : B4.Ref
  | B4.Ref.root (j : Nat) : B4.Ref
  | B4.Ref.res : B4.Ref
  | B4.Ref.dest : B4.Ref

-- E416 · Plan
B4.KOp (α : Type) : Type
  | B4.KOp.derive {α : Type} (src : α) (region : List α)
  (m : B4.KMode) : B4.KOp α
  | B4.KOp.split {α : Type} (src : α) (rs : List (List α)) : B4.KOp α
  | B4.KOp.release {α : Type} (a : α) : B4.KOp α
  | B4.KOp.transfer {α : Type} (src dst : α) : B4.KOp α
  | B4.KOp.depend {α : Type} (q x : α) : B4.KOp α
  | B4.KOp.enter {α : Type} (ps : List α) (ls : List (Option Nat × Nat)) :
  B4.KOp α
  | B4.KOp.exit {α : Type} : B4.KOp α
  | B4.KOp.read {α : Type} (a : α) (ls : List α) : B4.KOp α
  | B4.KOp.write {α : Type} (a : α) (ls : List α) : B4.KOp α
  | B4.KOp.writeShared {α : Type} (a : α) (ls : List α) : B4.KOp α
  | B4.KOp.pin {α : Type} (p : α) : B4.KOp α
  | B4.KOp.unpin {α : Type} (o : Nat) : B4.KOp α
  | B4.KOp.endUse {α : Type} (p : α) : B4.KOp α
  | B4.KOp.free {α : Type} (p a : α) : B4.KOp α
  | B4.KOp.alloc {α : Type} (pr ow : α) (ls : List (Option Nat × Nat)) :
  B4.KOp α
  | B4.KOp.store {α : Type} (a p : α) : B4.KOp α

-- E417 · Plan
B4.Phase : Type
  | B4.Phase.operand (i : Nat) : B4.Phase
  | B4.Phase.release (i : Nat) : B4.Phase
  | B4.Phase.modify (i : Nat) : B4.Phase
  | B4.Phase.implicit (j : Nat) : B4.Phase
  | B4.Phase.result : B4.Phase
  | B4.Phase.entry : B4.Phase
  | B4.Phase.install (i : Nat) : B4.Phase
  | B4.Phase.body : B4.Phase
  | B4.Phase.close : B4.Phase
  | B4.Phase.deliver : B4.Phase
  | B4.Phase.exit : B4.Phase
  | B4.Phase.recover : B4.Phase

-- E418 · Plan
B4.AWit (α : Type) : Type
  | B4.AWit.mk {α : Type} (auth : α) (route : List α) (mode : B4.KMode)
  (fp : List α) : B4.AWit α

-- E419 · Plan
B4.PStep (α : Type) : Type
  | B4.PStep.mk {α : Type} (op : B4.KOp α)
  (phase : B4.Phase) (wit : List (B4.AWit α)) :
  B4.PStep α

-- E420 · Plan
B4.Desig : Type
  | B4.Desig.mk (place : B4.Ref) (fp : List B4.Ref)
  (src : B4.Ref) (route : List B4.Ref) : B4.Desig

-- E421 · Plan
B4.Impl : Type
  | B4.Impl.mk (src : B4.Ref) (fp : List B4.Ref)
  (mode : B4.KMode) (route : List B4.Ref) : B4.Impl

-- E422 · Plan
B4.Item : Type
  | B4.Item.step (s : B4.PStep B4.Ref) :
  B4.Item
  | B4.Item.call (site : B4.Site) (callee : B4.Callee) :
  B4.Item

-- E423 · Plan
B4.Arg : Type
  | B4.Arg.desig (d : B4.Desig) : B4.Arg
  | B4.Arg.sub (items : List B4.Item) (d : B4.Desig) :
  B4.Arg

-- E424 · Plan
B4.Operand : Type
  | B4.Operand.mk (param : Nat) (mode : B4.PMode)
  (arg : B4.Arg) : B4.Operand

-- E425 · Plan
B4.Site : Type
  | B4.Site.mk (ops : List B4.Operand)
  (impl : List B4.Impl) (dest : Option B4.Desig) :
  B4.Site

-- E426 · Plan
B4.Callee : Type
  | B4.Callee.mk (sig : List (B4.PMode × List (Option Nat × Nat)))
  (locals : List (Option Nat × Nat)) (body : List B4.Item)
  (closings : List (B4.PStep B4.Ref))
  (result : Option (B4.Ref × B4.Ref)) : B4.Callee

-- E427 · Plan
B4.Env : Type
  | B4.Env.mk (base : Nat) (params : List (Option Nat)) (loc0 nloc : Nat)
  (roots : List (Option Nat)) (res dest : Option Nat) (dfp : List Nat) : B4.Env

-- E428 · Plan
B4.Env.top (base : Nat) : B4.Env

-- E429 · Plan
B4.Env.ref (e : B4.Env) : B4.Ref → Option Nat

-- E430 · Plan
B4.omap {α β : Type} (f : α → Option β) : List α → Option (List β)

-- E431 · Plan
B4.KOp.inst (f : B4.Ref → Option Nat) :
  B4.KOp B4.Ref → Option (B4.KOp Nat)

-- E432 · Plan
B4.AWit.inst (f : B4.Ref → Option Nat)
  (w : B4.AWit B4.Ref) : Option (B4.AWit Nat)

-- E433 · Plan
B4.PStep.inst (f : B4.Ref → Option Nat)
  (s : B4.PStep B4.Ref) : Option (B4.PStep Nat)

-- E434 · Plan
B4.Ctx : Type
  | B4.Ctx.mk (nA nP nF : Nat) : B4.Ctx

-- E435 · Plan
B4.rootCount (ls : List (Option Nat × Nat)) : Nat

-- E436 · Plan
B4.Ctx.next (c : B4.Ctx) :
  B4.KOp Nat → B4.Ctx

-- E437 · Plan
B4.Ctx.run (c : B4.Ctx) :
  List (B4.PStep Nat) → B4.Ctx

-- E438 · Plan
B4.rootTable (nA : Nat) : List (Option Nat × Nat) → Nat → List (Option Nat)

-- E439 · Plan
B4.shiftShape (n : Nat) (ls : List (Option Nat × Nat)) : List (Option Nat × Nat)

-- E440 · Plan
B4.under (ls : List (Option Nat × Nat)) (p0 : Nat) : Nat → Nat → Nat → Bool

-- E441 · Plan
B4.leavesOf (ls : List (Option Nat × Nat)) (p0 j : Nat) : List Nat

-- E442 · Plan
B4.OInfo : Type
  | B4.OInfo.mk (idx param : Nat) (mode : B4.PMode) (place : Nat)
  (fp : List Nat) (src : Nat) (route : List Nat) (resv : Option Nat) : B4.OInfo

-- E443 · Plan
B4.Desig.res (e : B4.Env) (d : B4.Desig) :
  Option (Nat × List Nat × Nat × List Nat)

-- E444 · Plan
B4.Arg.parts :
  B4.Arg → List B4.Item × B4.Desig

-- E445 · Plan
B4.Arg.env (e : B4.Env) (c : B4.Ctx) :
  B4.Arg → B4.Env

-- E446 · Plan
B4.operandStep (i : Nat) (md : B4.PMode) (src : Nat)
  (fp rt : List Nat) : B4.PStep Nat

-- E447 · Plan
B4.phase1
  (items :
    B4.Env →
      B4.Ctx →
        List B4.Item →
          Option (List (B4.PStep Nat) × B4.Ctx))
  (e : B4.Env) :
  B4.Ctx →
    Nat →
      List B4.Operand →
        Option
          (List (B4.PStep Nat) ×
            B4.Ctx × List B4.OInfo)

-- E448 · Plan
B4.releases : List B4.OInfo → List (B4.PStep Nat)

-- E449 · Plan
B4.modifies :
  B4.Ctx →
    List B4.OInfo →
      List (B4.PStep Nat) × B4.Ctx × List (Nat × Nat)

-- E450 · Plan
B4.implicits (e : B4.Env) :
  B4.Ctx →
    Nat →
      List B4.Impl →
        Option (List (B4.PStep Nat) × B4.Ctx × List Nat)

-- E451 · Plan
B4.resultStep (e : B4.Env) (c : B4.Ctx) :
  Option B4.Desig →
    Option
      (List (B4.PStep Nat) × B4.Ctx × Option (Nat × Nat × List Nat))

-- E452 · Plan
B4.alook (k : Nat) : List (Nat × Nat) → Option Nat

-- E453 · Plan
B4.byParam (i : Nat) :
  List B4.OInfo → Option B4.OInfo

-- E454 · Plan
B4.yielded (mods : List (Nat × Nat)) (o : B4.OInfo) :
  Option (Option Nat)

-- E455 · Plan
B4.paramTable (sig : List (B4.PMode × List (Option Nat × Nat)))
  (infos : List B4.OInfo) (mods : List (Nat × Nat)) : Option (List (Option Nat))

-- E456 · Plan
B4.layout (n : Nat) :
  Nat →
    List (B4.PMode × List (Option Nat × Nat)) →
      List (Option Nat × Nat) × List (Option Nat)

-- E457 · Plan
B4.installs (ls : List (Option Nat × Nat)) (p0 : Nat)
  (roots offs : List (Option Nat)) (mods : List (Nat × Nat)) :
  List B4.OInfo → Option (List (B4.PStep Nat))

-- E458 · Plan
B4.calleePlan
  (items :
    B4.Env →
      B4.Ctx →
        List B4.Item →
          Option (List (B4.PStep Nat) × B4.Ctx))
  (e : B4.Env) (c : B4.Ctx) (body : List B4.Item)
  (cl : List (B4.PStep B4.Ref))
  (result : Option (B4.Ref × B4.Ref)) (deliver : Bool) :
  Option (List (B4.PStep Nat) × B4.Ctx)

-- E459 · Plan
B4.prePlan
  (items :
    B4.Env →
      B4.Ctx →
        List B4.Item →
          Option (List (B4.PStep Nat) × B4.Ctx))
  (e : B4.Env) (c : B4.Ctx) (ops : List B4.Operand)
  (impl : List B4.Impl) (dest : Option B4.Desig) :
  Option
    (List (B4.PStep Nat) ×
      B4.Ctx ×
        List B4.OInfo × List (Nat × Nat) × List Nat × Option (Nat × Nat × List Nat))

-- E460 · Plan
B4.callStep
  (items :
    B4.Env →
      B4.Ctx →
        List B4.Item →
          Option (List (B4.PStep Nat) × B4.Ctx))
  (e : B4.Env) (c : B4.Ctx) :
  B4.Site →
    B4.Callee →
      Option (List (B4.PStep Nat) × B4.Ctx)

-- E461 · Plan
B4.itemsWith
  (call :
    B4.Env →
      B4.Ctx →
        B4.Site →
          B4.Callee →
            Option (List (B4.PStep Nat) × B4.Ctx))
  (e : B4.Env) :
  B4.Ctx →
    List B4.Item →
      Option (List (B4.PStep Nat) × B4.Ctx)

-- E462 · Plan
B4.elabCall :
  Nat →
    B4.Env →
      B4.Ctx →
        B4.Site →
          B4.Callee →
            Option (List (B4.PStep Nat) × B4.Ctx)

-- E463 · Plan
B4.elabItems (n : Nat) :
  B4.Env →
    B4.Ctx →
      List B4.Item →
        Option (List (B4.PStep Nat) × B4.Ctx)

-- E464 · Plan
B4.elabFail (n : Nat) (e : B4.Env) (c : B4.Ctx)
  (ops : List B4.Operand) (i k : Nat) : Option (List (B4.PStep Nat))

-- E465 · PlanFacts
B4.Operand.reparam (σ : Nat → Nat) :
  B4.Operand → B4.Operand

-- E466 · PlanFacts
B4.OInfo.anon (o : B4.OInfo) : B4.OInfo

-- E467 · PlanFacts
B4.KOp.auths : B4.KOp Nat → List Nat

-- E468 · PlanFacts
B4.KOp.places : B4.KOp Nat → List Nat

-- E469 · PlanFacts
B4.PStep.usesR (r D : Nat) (dfp : List Nat) (s : B4.PStep Nat) :
  Bool

-- E470 · PlanFacts
B4.ResultDisc (r D : Nat) (dfp : List Nat) (deliver : Bool)
  (seg : List (B4.PStep Nat)) : Prop

-- E471 · PlanFacts
B4.resultDiscB (r D : Nat) (dfp : List Nat) (deliver : Bool)
  (seg : List (B4.PStep Nat)) : Bool

-- E472 · Reservation
B4.ObsCover (s : Access.S3) (o l : Nat) : Prop

-- E473 · Reservation
B4.ResvRun (k : Access.K) (o l : Nat) :
  Access.S3 →
    List Access.KernelOp → Access.S3 → Prop
  | B4.ResvRun.nil {k : Access.K} {o l : Nat}
  (s : Access.S3) : B4.ResvRun k o l s [] s
  | B4.ResvRun.cons {k : Access.K} {o l : Nat}
  {s t u : Access.S3} {op : Access.KernelOp}
  {ops : List Access.KernelOp} :
  Access.KernelOp.Step k op s (Access.Outcome3.ok t) →
    (∀ (a : Nat) (ls : List Nat), op = Access.KernelOp.writeShared a ls → ¬l ∈ ls) →
      B4.ObsCover t o l →
        B4.ResvRun k o l t ops u → B4.ResvRun k o l s (op :: ops) u

-- E474 · Entry
B4.EntryLocalSchemaIndependence : Prop

-- E475 · Isolation
B4.RInv (s : Access.S3) (r l f : Nat) : Prop
  | B4.RInv.mk {s : Access.S3} {r l f : Nat}
  (auth :
    ∃ y,
      s.A[r]? = some y ∧
        y.active = true ∧
          y.mode = Access.Mode.modify ∧
            y.origin ≠ none ∧ l ∈ y.footprint ∧ y.holder = Access.Holder.frame f)
  (noDesc :
    ∀ (j : Nat) (z : Access.Authority),
      s.A[j]? = some z → z.active = true → l ∈ z.footprint → r ∈ s.ancs j → False)
  (live : f ∈ s.F) : B4.RInv s r l f

-- E476 · Isolation
B4.Shrink (s s' : Access.S3) : Prop

-- E477 · Isolation
B4.KUseR (s : Access.S3) (r f : Nat) :
  Access.KernelOp → Prop

-- E478 · Isolation
B4.KUseL (s : Access.S3) (r l : Nat) :
  Access.KernelOp → Prop

-- E479 · Isolation
B4.KUse (s : Access.S3) (r l f : Nat)
  (op : Access.KernelOp) : Prop

-- E480 · Isolation
B4.NoUseRun (k : Access.K) (r l f : Nat) :
  Access.S3 →
    List Access.KernelOp → Access.S3 → Prop
  | B4.NoUseRun.nil {k : Access.K} {r l f : Nat}
  (s : Access.S3) : B4.NoUseRun k r l f s [] s
  | B4.NoUseRun.cons {k : Access.K} {r l f : Nat}
  {s t u : Access.S3} {op : Access.KernelOp}
  {ops : List Access.KernelOp} :
  Access.KernelOp.Step k op s (Access.Outcome3.ok t) →
    ¬B4.KUse s r l f op →
      B4.NoUseRun k r l f t ops u →
        B4.NoUseRun k r l f s (op :: ops) u

-- E481 · KernelWitnesses
B4.KW.obsCoverB (s : Access.S3) (o l : Nat) : Bool

-- E482 · KernelWitnesses
B4.KW.rinvB (s : Access.S3) (r l f : Nat) : Bool

-- E483 · KernelWitnesses
B4.KW.nolentB (s : Access.S3) (g f : Nat) : Bool

-- E484 · KernelWitnesses
B4.KW.rv0 : List Ern.Corpus.Op

-- E485 · KernelWitnesses
B4.KW.ResvOneStep : Prop

-- E486 · KernelWitnesses
B4.KW.rv : List Ern.Corpus.Op

-- E487 · KernelWitnesses
B4.KW.rr0 : List Ern.Corpus.Op

-- E488 · KernelWitnesses
B4.KW.rr : List Ern.Corpus.Op

-- E489 · KernelWitnesses
B4.KW.rf : List Ern.Corpus.Op

-- E490 · KernelWitnesses
B4.KW.rt : List Ern.Corpus.Op

-- E491 · PlanWitnesses
B4.PW.toMode : B4.KMode → Access.Mode

-- E492 · PlanWitnesses
B4.PW.toOp : B4.KOp Nat → Ern.Corpus.Op

-- E493 · PlanWitnesses
B4.PW.render (s : B4.PStep Nat) : Option Ern.Corpus.Op

-- E494 · PlanWitnesses
B4.PW.pre : List Ern.Corpus.Op

-- E495 · PlanWitnesses
B4.PW.e0 : B4.Env

-- E496 · PlanWitnesses
B4.PW.c0 : B4.Ctx

-- E497 · PlanWitnesses
B4.PW.obsP (plan : List (B4.PStep Nat)) : B4.Obs

-- E498 · PlanWitnesses
B4.PW.after (plan : List (B4.PStep Nat)) : Access.S3

-- E499 · PlanWitnesses
B4.PW.dx (n : Nat) : B4.Desig

-- E500 · PlanWitnesses
B4.PW.w1 (m : B4.KMode) (a : B4.Ref)
  (l : List B4.Ref) : List (B4.AWit B4.Ref)

-- E501 · PlanWitnesses
B4.PW.gCallee : B4.Callee

-- E502 · PlanWitnesses
B4.PW.hCallee : B4.Callee

-- E503 · PlanWitnesses
B4.PW.inner (md : B4.PMode) : B4.Site

-- E504 · PlanWitnesses
B4.PW.outer (m0 m1 sm : B4.PMode) (c : B4.Callee) :
  B4.Site

-- E505 · PlanWitnesses
B4.PW.shp (m : B4.PMode) : List (Option Nat × Nat)

-- E506 · PlanWitnesses
B4.PW.fCallee (m0 m1 : B4.PMode)
  (body : List B4.Item) : B4.Callee

-- E507 · PlanWitnesses
B4.PW.wx : List B4.Item

-- E508 · PlanWitnesses
B4.PW.planOf (m0 m1 sm : B4.PMode) (c : B4.Callee)
  (body : List B4.Item) : Option (List (B4.PStep Nat))

-- E509 · PlanWitnesses
B4.PW.fallCallee : B4.Callee

-- E510 · PlanWitnesses
B4.PW.tSite : B4.Site

-- E511 · PlanWitnesses
B4.PW.tCallee : B4.Callee

-- E512 · PlanWitnesses
B4.PW.opsMove : List B4.Operand

-- E513 · PlanWitnesses
B4.PW.opsTransform : List B4.Operand

-- E514 · PlanWitnesses
B4.PW.planMutG : Option (List (B4.PStep Nat))

-- E515 · PlanWitnesses
B4.PW.pfxK : List (B4.KOp Nat)

-- E516 · PlanWitnesses
B4.PW.pfx : List Ern.Corpus.Op

-- E517 · PlanWitnesses
B4.PW.wP : B4.PStep Nat

-- E518 · PlanWitnesses
B4.PW.dlv : B4.PStep Nat

-- E519 · PlanWitnesses
B4.PW.both (seg : List (B4.PStep Nat)) :
  B4.Obs × Bool

-- E520 · Route
B4.LinkOK (s : Access.S3) (m : Access.Mode)
  (b : Nat) : Access.Holder → Prop

-- E521 · Route
B4.instDecidableLinkOK (s : Access.S3)
  (m : Access.Mode) (b : Nat) (h : Access.Holder) :
  Decidable (B4.LinkOK s m b h)

-- E522 · Route
B4.RouteEx (s : Access.S3) (m : Access.Mode) :
  List Nat → Prop

-- E523 · Route
B4.decRouteEx (s : Access.S3) (m : Access.Mode)
  (r : List Nat) : Decidable (B4.RouteEx s m r)

-- E524 · Contract
B4.ORun (k : Access.K) :
  Access.S3 →
    List Access.KernelOp → Access.S3 → Prop
  | B4.ORun.nil {k : Access.K} (s : Access.S3) :
  B4.ORun k s [] s
  | B4.ORun.cons {k : Access.K} {s t u : Access.S3}
  {op : Access.KernelOp} {ops : List Access.KernelOp} :
  Access.KernelOp.Step k op s (Access.Outcome3.ok t) →
    B4.ORun k t ops u → B4.ORun k s (op :: ops) u

-- E525 · Contract
B4.Contract : Type
  | B4.Contract.mk (pre : Access.S3 → Prop)
  (prefixRel : Access.S3 → Access.S3 → Prop)
  (stopRel :
    Access.S3 →
      Access.S3 → Access.Outcome3 Access.S3 → Prop)
  (post : Bool → Access.S3 → Access.S3 → Prop) :
  B4.Contract

-- E526 · Contract
B4.Satisfies (k : Access.K) (c : B4.Contract)
  (body : List Access.KernelOp) (issue : Bool) : Prop

-- E527 · Contract
B4.Progress (k : Access.K) (c : B4.Contract)
  (body : List Access.KernelOp) : Prop

-- E528 · Contract
B4.NoLent (s : Access.S3) (g f : Nat) : Prop

-- E529 · Contract
B4.FrameRun (k : Access.K) (f : Nat) :
  Access.S3 →
    List Access.KernelOp → Access.S3 → Prop
  | B4.FrameRun.nil {k : Access.K} {f : Nat}
  (s : Access.S3) : B4.FrameRun k f s [] s
  | B4.FrameRun.cons {k : Access.K} {f : Nat}
  {s t u : Access.S3} {op : Access.KernelOp}
  {ops : List Access.KernelOp} :
  Access.KernelOp.Step k op s (Access.Outcome3.ok t) →
    f ≠ s.top →
      B4.FrameRun k f t ops u → B4.FrameRun k f s (op :: ops) u

-- E530 · CaseWitnesses
B4.CW.rp : List Ern.Corpus.Op

-- E531 · CaseWitnesses
B4.CW.fam : Nat → Nat → List Ern.Corpus.Op

-- E532 · CaseWitnesses
B4.CW.Recursion : Prop

```

## 6. Obligations A1–F7

Les prémisses noyau nommées sont :
- `DDSound k` ;
- `KInv s` (= `WF3 ∧ Inv3 ∧ AnchorOrderHeld ∧ NoOrphan`) ;
- `HeldAnchored s` ;
- les hypothèses propres de chaque énoncé (signatures en 6.2).

Dans les témoins, `KInv` et `HeldAnchored` sont obtenus par `reachable_inv` (S1 §57) sur l'état atteint, jamais décidés.

### 6.1 Table

| Obl. | Énoncé élaboré (Id) | Source | Statut | Prémisses | Classe |
|---|---|---|---|---|---|
| A1 | `observeR`/`obs` : plus long préfixe accepté et verdict du pas suivant ; `accepted`, `stopped n reject`, `stopped n fail` et `limit` distingués (A424–A428) ; `fail` défini (A454) ; limite (A455) | B4.10, S1 §58 | `proved` | aucune | général (sur l'exécuteur) + instance |
| A2 | Les quinze théorèmes joints, chaque négatif sous la forme `obs … = .stopped n .reject` (A429–A443) | annexe 1 | `proved` | — | instance |
| A3 | Voir le détail sous la table | CF-T47, B4-O06 | `proved` | — | instance |
| A4 | Origine, détenteur et `D` des survivants avant et après O7 (A451–A453) | B4.6, B4.10 | `proved` | — | instance |
| B1 | Voir le détail sous la table | B4.4, B4.5 | `partial` | — | définitions |
| B2 | Changer l'association arguments → paramètres laisse égaux les pas et les compteurs des phases 1 à 5 (A456–A459) | B4-O01, B4.4 | `proved` | modes et sous-plans fixés | général (élaboration) |
| B3a | Forme à un pas, conclusion d'utilisabilité : tout pas accepté depuis un état où `o` couvre `l`, autre qu'une écriture partagée de `l`, laisse `l` utilisable (`ResvOneStep`, E485). Contre-exemple : l'O7 de la frame détentrice (A501). Les deux autres conclusions, `I l` inchangé et aucune `Modify` nouvelle couvrant `l`, valent à un pas (A468). | B4.4, B4-O05 | `refuted` | `KInv` | général |
| B3b | Voir le détail sous la table | B4.4, B4-O05 | `proved` | `DDSound`, `KInv`, `HeldAnchored`, `ObsCover` | général + instance |
| B4 | Dérivation `Modify` rejetée après libération, à cause d'un descendant d'un argument ultérieur ; acceptée une fois ce descendant libéré (A440) | P08 | `proved` | — | instance |
| B5 | Voir le détail sous la table | O6.1–O6.4, B4-O02/O03 | `proved` | entrée acceptée | général + instance |
| B6 | Voir le détail sous la table | B4.3 | `partial` | — | général |
| B7 | `f(move x, fallible())` : `x` reste `Init`, la réservation est libérée par un O3 accepté, pas d'O6 (A521). `f(transform(move x), fallible())` : `x` `Moved`, la consommation demeure (A522). Après un arrêt, aucun pas n'est observé (R2). | CF-T15, B4-O15 | `proved` | — | instance (niveaux 1 et 3) |
| B8 | Les 9 lignes de l'annexe 1 : plan élaboré, puis verdict (A514–A522, section 8) | B4.4 | `proved` | — | instance (niveaux 1 et 3) |
| C1 | Énoncé conditionnel, section 15.1 | B4-O04 | `open` | — | conditionnel |
| C2 | Voir le détail sous la table | B4-O04 | `partial` | — | instance |
| C3 | Voir le détail sous la table | B4-O07, CF-T07/T08 | `partial` | `I2` (via `KInv`) | général + instance |
| C4 | Énoncés en 15.1 | B4-O08/O09, B4-T09/T19 | `open` | — | instance + conditionnel |
| D1 | Aucune opération entre l'O4 final et O7 ; sans livraison, aucun O4 vers `D` (A460–A463) | B4.6 | `proved` | — | général (élaboration) |
| D2 | `ResultDisc` (E470), `resultDiscB` (E471) et sa correction (A496). Témoins niveau 2 contre niveau 3 : A524–A532, A545. Le lien général entre effets déclarés et effets réels (D3, F3) est `open` (section 11). | B4.6 | `partial` | — | définitions + instance |
| D3 | Voir le détail sous la table | B4.6, B4-O10 | `partial` | `DDSound`, `KInv`, `HeldAnchored`, `RInv` | général + instance |
| D4 | Voir le détail sous la table | O7, CF-T09/T57, B4-T23 | `partial` | — | instance |
| D5 | `x = f(x)` : énoncé en 15.1 | CF-T43/T59, B4-T14 | `open` | — | instance |
| D6 | Obligations transportées : énoncé et obstacle en 15.1 | B4-O11, B4-T11/T21 | `open` | — | instance |
| E1 | `ReborrowBinding`, `ReturnRoute`, `EndWitness` : en 15.1 | B4.7 | `open` | — | définitions |
| E2 | `RouteEx` décidable ; `routeEx_exercisable` (A533). Instances : route `[2, 1]`, d'où `ExercisableAt 2 modify` (A512) ; dans le même état, `[2]` et `[2, 0]` bloquées (A513) | B4.7 | `proved` | — | général + instance (niveaux 2 et 3) |
| E3 | Voir le détail sous la table | B4-O14 | `partial` | — | instance |
| E4 | Voir le détail sous la table | B4-O12, CF-T52, B4-T15/T20 | `partial` | — | instance |
| E5 | Arène : énoncé en 15.1. A454 (même région émise deux fois : `fail` ; après `reset` : accepté) n'est pas le scénario demandé. | B4-T16 | `open` | — | instance |
| F1 | `Contract` (E525), `Satisfies` (E526) sur toutes les exécutions, préfixes non terminés et arrêts compris (R10), `Progress` (E527). Aucun contrat concret montré satisfait. | B4.3 | `partial` | — | définitions |
| F2 | Voir le détail sous la table | B4.8, B4-O19 | `partial` | `DDSound`, `KInv`, `HeldAnchored`, `NoLent`, `g < \|A\|` | général par cas + instance |
| F3 | Composition : énoncé en 15.1 | B4.8 | `open` | — | conditionnel |
| F4 | Voir le détail sous la table | CF-T10, B4-T10 | `partial` | — | test borné + instance |
| F5 | Compatibilité des contrats : en 15.1 | B4-O13, B4-T17, CF-T44 | `open` | — | instance |
| F6 | Globals et opérateurs : en 15.1 | CF-T44/T45/T58 | `open` | — | instance |
| F7 | Bilan des B4-O, CF-T, B4-T et lignes de B3.12.1 (sections 9 et 15). Aucune preuve n'est déchargée par une ligne de bilan. | B4.10 | `proved` (bilan complet) | — | bilan |

**A3, en détail.**
- `q7o` : l'état candidat d'O6 diffère de l'état atteint (A444). Avec `t`, l'entrée est rejetée par O6.3 (A445) ; sans `t`, elle est acceptée (A446).
- `q7c` : effet d'entrée (A447). Aucune autorité exerçable ne fournit seule le mode effectif sur les feuilles 2 et 3 (A448). O6.3 et O6.4 sur l'état complet (A449). `ExercisableAt o` est lu dans les deux modes, avant et après l'O3 de `q′`, sur les feuilles 6 et 7 (A450).

**B1, en détail.** Construit dans `Plan.lean` :
- syntaxe, compteurs frais, phases 1 à 7 ;
- `AuthorityWitness` par demande, O4 compris des deux côtés ;
- `elabCall` et `elabFail`, avec les réservations tracées sur les arêtes normales et interrompues.

Non construits : modèle de types de Spec 4, supports de `Flow0` au-delà des réservations.

**B3b, en détail.** Forme sur l'intervalle de réservation, frames imbriquées comprises (A470) :
- `KInv` est conservé, `l` utilisable, `I l` inchangé ;
- aucune autorité n'a d'effet `Modify` sur `l` ;
- toute `Modify` active couvrant `l` l'était déjà.

Lemmes : forme à un pas sous couverture conservée (A468, A469) ; mode propre et mode effectif (A465–A467).

Instances et contre-épreuves :
- intervalle avec une frame détentrice vivante et non courante (A503) ;
- lecteur temporaire admis (A439) ;
- écriture ordinaire de la feuille réservée refusée (A504, A439).

Non faits : écriture partagée admise, stockage possédé non figé, footprint vide. Le contrat de test `kB` ne déclare aucune feuille `SharedMutable`.

**B5, en détail.** Général (A471) : après une entrée acceptée, chaque cédée garde identité, mode, footprint et origine, et a pour détenteur la nouvelle frame. L'origine directe d'un paramètre `Modify` n'est exerçable dans aucun mode. Instances : A507 ; B4-T01 (A431) ; B4-T02 (A445, A446).

**B6, en détail.** Énoncé `EntryLocalSchemaIndependence` (E474, texte en 15.1).
- Prouvé (A473) : les états résultants coïncident sur autorités, places, `I`, `D` et `dead` préexistants, et sur la pile.
- Ouverts : l'équivalence des verdicts, le corollaire sur les plans et la comparaison des rôles à renommage près.

**C2, en détail.** Instances :
- deux arguments par valeur successifs, le second sur l'état laissé par le premier (A516) ;
- appel par valeur avec résultat (A432).

Non faits : agrégat portant une autorité stockée, CF-T13/CF-T14, B4-T07, défaut d'ancrage, `V` non vide avec `HXfer`. L'obstacle de ce dernier est en 15.1.

**C3, en détail.**
- Général (A474) : tant qu'une dérivée `Modify` active couvre une feuille, le mode effectif de son ancêtre sur cette feuille est absent. Statut `proved`.
- Instance : accès rétabli après une fin légale (A543).
- Non fait : une fin anticipée qui abandonne une dépendance.

**D3, en détail.**

| Temps | Énoncé | Id |
|---|---|---|
| 1. Invariant | `rinv_step` sur les 16 opérations hors usage de `r` | A490 |
| | Changement de détenteur à l'O6 initial | A472 |
| | O7 imbriqués et réancrages | A487, A490 |
| | Propre O7 : un usage (`KUseR .exit`) qui clôt l'intervalle | — |
| 2. Exclusivité par feuille | | A476, A477 |
| 3. Fins structurelles | `endUse` et `free` exercent `r` par leur chaîne | A479, A480 |
| 4. Conclusion | invariants, `RInv`, `I l` et utilisabilité conservés sur toute exécution qui n'emploie pas `r` | A494 |
| | État entre l'O4 final et O7 | A495 |

- Projections prouvées : utilisabilité, initialisation, droits.
- Non prouvées : contenu, ancres de `D`, ownership, pins.
- Contre-épreuves : A528–A532.

**D4, en détail.**
- Sortie sans transfert acceptée par le noyau (A432).
- Réancrage au premier origin survivant détenu par une place (A437, A443).
- O7 rejeté quand une feuille mourante est épinglée (A544).
- Une fermeture qui échoue empêche la livraison : seulement la structure de `calleePlan` (A460), sans instance.

**E3, en détail.**
- Faits : résultat (A434), receveur (A436), source détenue par une place (A442), réancrage (A437).
- Non faits : détenteur déplacé après le retour, source terminée, route bloquée puis rétablie, deux issues, paramètre stocké survivant.

**E4, en détail.**
- Faits : dépendance acquise par un receveur, lue avant et après O7 (A436, A452) ; dépendance vers un local du callee rejetée (A435).
- Non faits : borne à alternatives, négatif O5.3.

**F2, en détail.**
- Prouvé : `nolent_no_use` (A537), qui couvre les 16 opérations, et `FrameRun.preserve` (A540), qui conserve invariants, `NoLent`, footprint, `I` et utilisabilité. Instance A510, jumeau A511.
- Restreint aux autorités dérivées `Modify` détenues par une frame (R9).

**F4, en détail.**
- `Recursion` (E532), pour tout `n` : `open`.
- Test borné `n < 7` (A541).
- Négatif « cédé tel quel non rendu », avec son jumeau (A542).

Bilan sur 35 lignes (B3 compte pour deux) :

| Statut | Nombre | Lignes |
|---|---|---|
| `proved` | 13 | A1–A4, B2, B3b, B4, B5, B7, B8, D1, E2, F7 |
| `partial` | 12 | B1, B6, C2, C3, D2, D3, D4, E3, E4, F1, F2, F4 |
| `refuted` | 1 | B3a |
| `open` | 9 | C1, C4, D5, D6, E1, E5, F3, F5, F6 |
| `blocking` | 0 | — |

Les neuf cibles générales :

| Cible | Statut |
|---|---|
| B2 | `proved` |
| B3 | intervalle `proved` ; forme à un pas `refuted` |
| B5 | `proved` |
| B6 | `partial` |
| C3 | général `proved` |
| D1 | `proved` |
| D3 | `partial` (projections listées) |
| E2 | `proved` |
| F4 | général `open`, test borné |

### 6.2 Énoncés élaborés des théorèmes

Sortie de `PrettyPrinter.ppSignature`, mêmes abréviations qu'en 5.5.

```lean
-- A424 · Observe
B4.observe_cons (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (L : Arena.LState) (o : Ern.Corpus.Op) (os : List Ern.Corpus.Op) :
  B4.observe k L (o :: os) =
    match Ern.Corpus.lstep k L o with
    | Access.Outcome3.ok L' => (B4.observe k L' os).succ
    | Access.Outcome3.reject =>
      B4.Obs.stopped 0 Ern.Corpus.Verdict.reject
    | Access.Outcome3.fail =>
      B4.Obs.stopped 0 Ern.Corpus.Verdict.fail

-- A425 · Observe
B4.observe_ne_limit (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (L : Arena.LState) (os : List Ern.Corpus.Op) (n : Nat) :
  B4.observe k L os ≠ B4.Obs.limit n

-- A426 · Observe
B4.observe_accepted (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (L : Arena.LState) (os : List Ern.Corpus.Op) (n : Nat)
  (h : B4.observe k L os = B4.Obs.accepted n) :
  (Ern.Corpus.lrun k L os).isSome = true ∧ n = os.length

-- A427 · Observe
B4.accepted_observe (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (L : Arena.LState) (os : List Ern.Corpus.Op)
  (h : (Ern.Corpus.lrun k L os).isSome = true) :
  B4.observe k L os = B4.Obs.accepted os.length

-- A428 · Observe
B4.observe_stopped (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (L : Arena.LState) (os : List Ern.Corpus.Op) (n : Nat) (v : Ern.Corpus.Verdict)
  (h : B4.observe k L os = B4.Obs.stopped n v) :
  ∃ o L',
    os[n]? = some o ∧
      Ern.Corpus.lrun k L (List.take n os) = some L' ∧
        Ern.Corpus.verdictOf (Ern.Corpus.lstep k L' o) = v ∧
          (v = Ern.Corpus.Verdict.reject ∨ v = Ern.Corpus.Verdict.fail)

-- A429 · RefWitnesses
B4.W.framing_witness_rejected_at_entry :
  B4.obs B4.W.q7o = B4.Obs.accepted 8 ∧
    B4.obs (B4.W.q7o ++ [Ern.Corpus.Op.enter [4, 5, 7] []]) =
        B4.Obs.stopped 8 Ern.Corpus.Verdict.reject ∧
      B4.obs (B4.W.q7o ++ [Ern.Corpus.Op.enter [4, 5] []]) =
        B4.Obs.accepted 9

-- A430 · RefWitnesses
B4.W.origin_exercisable_during_the_invocation :
  B4.obs B4.W.q7c = B4.Obs.accepted 9 ∧
    B4.obs (B4.W.q7c ++ [Ern.Corpus.Op.write 3 [7]]) =
        B4.Obs.stopped 9 Ern.Corpus.Verdict.reject ∧
      B4.obs
            (B4.W.q7c ++ [Ern.Corpus.Op.release 6, Ern.Corpus.Op.write 3 [7]]) =
          B4.Obs.accepted 11 ∧
        B4.obs
              (B4.W.q7c ++ [Ern.Corpus.Op.release 6, Ern.Corpus.Op.write 3 [6]]) =
            B4.Obs.stopped 10 Ern.Corpus.Verdict.reject ∧
          B4.obs
                (B4.W.q7c ++ [Ern.Corpus.Op.release 6, Ern.Corpus.Op.write 4 [6]]) =
              B4.Obs.accepted 11 ∧
            B4.obs
                (B4.W.q7c ++
                  [Ern.Corpus.Op.release 6, Ern.Corpus.Op.write 3 [7], Ern.Corpus.Op.exit]) =
              B4.Obs.accepted 12

-- A431 · RefWitnesses
B4.W.origin_and_modify_derivative_not_yielded_together :
  B4.obs
        [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf],
          Ern.Corpus.Op.derive 0 [0] Access.Mode.modify,
          Ern.Corpus.Op.derive 1 [0] Access.Mode.modify] =
      B4.Obs.accepted 3 ∧
    B4.obs
          [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf],
            Ern.Corpus.Op.derive 0 [0] Access.Mode.modify,
            Ern.Corpus.Op.derive 1 [0] Access.Mode.modify,
            Ern.Corpus.Op.enter [1, 2] []] =
        B4.Obs.stopped 3 Ern.Corpus.Verdict.reject ∧
      B4.obs
            [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf],
              Ern.Corpus.Op.derive 0 [0] Access.Mode.modify,
              Ern.Corpus.Op.derive 1 [0] Access.Mode.modify,
              Ern.Corpus.Op.enter [2] []] =
          B4.Obs.accepted 4 ∧
        B4.obs
            [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf],
              Ern.Corpus.Op.derive 0 [0] Access.Mode.modify,
              Ern.Corpus.Op.derive 1 [0] Access.Mode.observe,
              Ern.Corpus.Op.enter [1, 2] []] =
          B4.Obs.accepted 4

-- A432 · RefWitnesses
B4.W.value_parameter_and_result_by_transfer :
  B4.obs
        (B4.W.call ++
          [Ern.Corpus.Op.transfer 3 1, Ern.Corpus.Op.exit, Ern.Corpus.Op.read 1 [1]]) =
      B4.Obs.accepted 11 ∧
    B4.obs
          (B4.W.call ++ [Ern.Corpus.Op.transfer 3 1, Ern.Corpus.Op.exit]) =
        B4.Obs.accepted 10 ∧
      B4.obs
            (B4.W.call ++
              [Ern.Corpus.Op.transfer 3 1, Ern.Corpus.Op.exit, Ern.Corpus.Op.read 0 [0]]) =
          B4.Obs.stopped 10 Ern.Corpus.Verdict.reject ∧
        B4.obs
              (B4.W.call ++
                [Ern.Corpus.Op.transfer 3 1, Ern.Corpus.Op.exit, Ern.Corpus.Op.write 0 [0],
                  Ern.Corpus.Op.read 0 [0]]) =
            B4.Obs.accepted 12 ∧
          B4.obs (B4.W.call ++ [Ern.Corpus.Op.exit]) =
            B4.Obs.accepted 9

-- A433 · RefWitnesses
B4.W.entry_accepted_for_several_local_shapes :
  B4.obs
        (List.take 4 B4.W.call ++ [Ern.Corpus.Op.enter [2, 3] []]) =
      B4.Obs.accepted 5 ∧
    B4.obs
        (List.take 4 B4.W.call ++
          [Ern.Corpus.Op.enter [2, 3]
              [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.pt 2,
                Ern.ControlFlow.B2.Lot14.pt 2, Ern.ControlFlow.B2.Lot14.lf,
                Ern.ControlFlow.B2.Lot14.lf]]) =
      B4.Obs.accepted 5

-- A434 · RefWitnesses
B4.W.result_authority_reaches_the_transferred_result :
  B4.obs
        (B4.W.call ++ [Ern.Corpus.Op.transfer 3 1, Ern.Corpus.Op.write 3 [1]]) =
      B4.Obs.accepted 10 ∧
    B4.obs
          (B4.W.call ++ [Ern.Corpus.Op.transfer 3 1, Ern.Corpus.Op.endUse 1]) =
        B4.Obs.accepted 10 ∧
      B4.obs
            (B4.W.call ++ [Ern.Corpus.Op.transfer 3 1, Ern.Corpus.Op.release 3]) =
          B4.Obs.accepted 10 ∧
        B4.obs
              (B4.W.call ++
                [Ern.Corpus.Op.transfer 3 1, Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 3 [1]]) =
            B4.Obs.stopped 10 Ern.Corpus.Verdict.reject ∧
          B4.obs
                (B4.W.call ++
                  [Ern.Corpus.Op.transfer 3 1, Ern.Corpus.Op.release 3, Ern.Corpus.Op.endUse 1]) =
              B4.Obs.stopped 10 Ern.Corpus.Verdict.reject ∧
            B4.obs
                (B4.W.call ++
                  [Ern.Corpus.Op.transfer 3 1, Ern.Corpus.Op.release 3, Ern.Corpus.Op.exit,
                    Ern.Corpus.Op.read 1 [1]]) =
              B4.Obs.accepted 12

-- A435 · RefWitnesses
B4.W.result_depending_on_the_caller :
  B4.obs B4.W.dep = B4.Obs.accepted 9 ∧
    B4.obs (B4.W.dep ++ [Ern.Corpus.Op.write 0 [0]]) =
        B4.Obs.stopped 9 Ern.Corpus.Verdict.reject ∧
      B4.obs (B4.W.dep ++ [Ern.Corpus.Op.read 5 [0]]) =
          B4.Obs.accepted 10 ∧
        B4.obs
              (B4.W.dep ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.write 0 [0]]) =
            B4.Obs.accepted 11 ∧
          B4.obs B4.W.depLocal = B4.Obs.accepted 6 ∧
            B4.obs (B4.W.depLocal ++ [Ern.Corpus.Op.transfer 2 0]) =
              B4.Obs.stopped 6 Ern.Corpus.Verdict.reject

-- A436 · RefWitnesses
B4.W.receiver_acquires_a_dependency :
  B4.obs B4.W.recv = B4.Obs.accepted 8 ∧
    B4.obs (B4.W.recv ++ [Ern.Corpus.Op.write 0 [0]]) =
        B4.Obs.stopped 8 Ern.Corpus.Verdict.reject ∧
      B4.obs
            (B4.W.recv ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.write 0 [0]]) =
          B4.Obs.accepted 10 ∧
        B4.obs B4.W.recvOld = B4.Obs.accepted 8 ∧
          B4.obs (B4.W.recvOld ++ [Ern.Corpus.Op.store 5 0]) =
            B4.Obs.stopped 8 Ern.Corpus.Verdict.reject

-- A437 · RefWitnesses
B4.W.reanchoring_stops_at_the_place_held_origin :
  B4.obs B4.W.anch = B4.Obs.accepted 11 ∧
    B4.obs (B4.W.anch ++ [Ern.Corpus.Op.release 3]) =
        B4.Obs.stopped 11 Ern.Corpus.Verdict.reject ∧
      B4.obs
          (B4.W.anch ++
            [Ern.Corpus.Op.release 7, Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 0 [0]]) =
        B4.Obs.accepted 14

-- A438 · RefWitnesses
B4.W.nested_invocations :
  B4.obs
        [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf],
          Ern.Corpus.Op.derive 0 [0] Access.Mode.modify, Ern.Corpus.Op.enter [1] [],
          Ern.Corpus.Op.derive 1 [0] Access.Mode.modify, Ern.Corpus.Op.enter [2] [],
          Ern.Corpus.Op.write 2 [0], Ern.Corpus.Op.exit, Ern.Corpus.Op.write 1 [0],
          Ern.Corpus.Op.exit, Ern.Corpus.Op.write 0 [0]] =
      B4.Obs.accepted 10 ∧
    B4.obs B4.W.nestYield = B4.Obs.accepted 5 ∧
      B4.obs (B4.W.nestYield ++ [Ern.Corpus.Op.write 1 [0]]) =
          B4.Obs.stopped 5 Ern.Corpus.Verdict.reject ∧
        B4.obs
            (B4.W.nestYield ++ [Ern.Corpus.Op.exit, Ern.Corpus.Op.write 0 [0]]) =
          B4.Obs.accepted 7

-- A439 · RefWitnesses
B4.W.observe_derivative_held_until_the_invocation :
  B4.obs
        [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf], Ern.Corpus.Op.write 0 [0],
          Ern.Corpus.Op.derive 0 [0] Access.Mode.observe,
          Ern.Corpus.Op.derive 0 [0] Access.Mode.observe,
          Ern.Corpus.Op.enter [2] [], Ern.Corpus.Op.read 2 [0], Ern.Corpus.Op.exit,
          Ern.Corpus.Op.release 1, Ern.Corpus.Op.derive 0 [0] Access.Mode.modify,
          Ern.Corpus.Op.enter [3] [], Ern.Corpus.Op.write 3 [0], Ern.Corpus.Op.exit,
          Ern.Corpus.Op.write 0 [0]] =
      B4.Obs.accepted 13 ∧
    B4.obs
          [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.lf],
            Ern.Corpus.Op.write 0 [0],
            Ern.Corpus.Op.derive 0 [0] Access.Mode.observe,
            Ern.Corpus.Op.derive 0 [0] Access.Mode.observe,
            Ern.Corpus.Op.enter [3] [], Ern.Corpus.Op.read 3 [0], Ern.Corpus.Op.exit,
            Ern.Corpus.Op.release 2, Ern.Corpus.Op.derive 0 [0] Access.Mode.modify,
            Ern.Corpus.Op.enter [4] [Ern.ControlFlow.B2.Lot14.lf], Ern.Corpus.Op.transfer 0 2,
            Ern.Corpus.Op.exit] =
        B4.Obs.accepted 12 ∧
      B4.obs B4.W.resv1 = B4.Obs.accepted 3 ∧
        B4.obs
              (B4.W.resv1 ++
                [Ern.Corpus.Op.derive 0 [0] Access.Mode.modify]) =
            B4.Obs.stopped 3 Ern.Corpus.Verdict.reject ∧
          B4.obs (B4.W.resv1 ++ [Ern.Corpus.Op.write 0 [0]]) =
              B4.Obs.stopped 3 Ern.Corpus.Verdict.reject ∧
            B4.obs (B4.W.resv1 ++ [Ern.Corpus.Op.endUse 0]) =
                B4.Obs.stopped 3 Ern.Corpus.Verdict.reject ∧
              B4.obs
                    [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf],
                      Ern.Corpus.Op.write 0 [0],
                      Ern.Corpus.Op.derive 0 [0] Access.Mode.modify] =
                  B4.Obs.accepted 3 ∧
                B4.obs
                    [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf],
                      Ern.Corpus.Op.write 0 [0],
                      Ern.Corpus.Op.derive 0 [0] Access.Mode.modify,
                      Ern.Corpus.Op.derive 0 [0] Access.Mode.observe] =
                  B4.Obs.stopped 3 Ern.Corpus.Verdict.reject

-- A440 · RefWitnesses
B4.W.later_argument_keeps_an_observe_derivative :
  B4.obs B4.W.kept = B4.Obs.accepted 11 ∧
    B4.obs
          (B4.W.kept ++
            [Ern.Corpus.Op.derive 0 [0] Access.Mode.modify]) =
        B4.Obs.stopped 11 Ern.Corpus.Verdict.reject ∧
      B4.obs
          (B4.W.kept ++
            [Ern.Corpus.Op.release 6,
              Ern.Corpus.Op.derive 0 [0] Access.Mode.modify]) =
        B4.Obs.accepted 13

-- A441 · RefWitnesses
B4.W.result_destination_not_reserved_by_the_kernel :
  B4.obs (B4.W.call ++ [Ern.Corpus.Op.write 3 [1]]) =
      B4.Obs.accepted 9 ∧
    B4.obs
          (B4.W.call ++ [Ern.Corpus.Op.write 3 [1], Ern.Corpus.Op.transfer 3 1]) =
        B4.Obs.stopped 9 Ern.Corpus.Verdict.reject ∧
      B4.obs
          (B4.W.call ++
            [Ern.Corpus.Op.write 3 [1], Ern.Corpus.Op.endUse 1, Ern.Corpus.Op.transfer 3 1,
              Ern.Corpus.Op.exit, Ern.Corpus.Op.read 1 [1]]) =
        B4.Obs.accepted 13

-- A442 · RefWitnesses
B4.W.release_through_a_place_held_source :
  B4.obs B4.W.held = B4.Obs.accepted 10 ∧
    B4.obs
          (B4.W.held ++ [Ern.Corpus.Op.release 6, Ern.Corpus.Op.write 0 [0]]) =
        B4.Obs.accepted 12 ∧
      B4.obs
            (B4.W.held ++
              [Ern.Corpus.Op.derive 2 [2] Access.Mode.observe]) =
          B4.Obs.accepted 11 ∧
        B4.obs
              (B4.W.held ++
                [Ern.Corpus.Op.derive 2 [2] Access.Mode.observe,
                  Ern.Corpus.Op.release 6]) =
            B4.Obs.stopped 11 Ern.Corpus.Verdict.reject ∧
          B4.obs
              (B4.W.held ++
                [Ern.Corpus.Op.derive 2 [2] Access.Mode.observe,
                  Ern.Corpus.Op.release 7, Ern.Corpus.Op.release 6]) =
            B4.Obs.accepted 13

-- A443 · RefWitnesses
B4.W.origin_after_exit_is_the_place_held_origin :
  B4.obs B4.W.anchP = B4.Obs.accepted 10 ∧
    B4.obs B4.W.anch = B4.Obs.accepted 11 ∧
      B4.W.originAfter B4.W.anchP 7 = some (some 4) ∧
        B4.W.originAfter B4.W.anch 7 = some (some 3)

-- A444 · EntryWitnesses
B4.W.q7o_candidate_not_reached :
  Ern.Corpus.verdictOf
        (Ern.Corpus.lstep Ern.ControlFlow.B2.Lot14.kB
          (Ern.Corpus.final Ern.ControlFlow.B2.Lot14.kB [] B4.W.q7o)
          (Ern.Corpus.Op.enter [4, 5, 7] [])) =
      Ern.Corpus.Verdict.reject ∧
    List.length (Access.enterEff B4.W.q7oS [4, 5, 7] []).F = 3 ∧
      List.length B4.W.q7oS.F = 2

-- A445 · EntryWitnesses
B4.W.q7o_rejected_by_origin_protection :
  B4.W.q7oS.F ≠ [] ∧
    (∀ (a : Nat),
        a ∈ [4, 5, 7] →
          Access.OptP B4.W.q7oS.A[a]?
            (fun y =>
              y.active = true ∧
                y.holder = Access.Holder.frame B4.W.q7oS.top ∧
                  y.origin ≠ none)
            False) ∧
      Access.ShapeOK B4.W.q7oS.P.length
          (Access.LocalShape.toShape []) ∧
        Access.AnchorOrderHeld
            (Access.enterEff B4.W.q7oS [4, 5, 7] []) ∧
          (Access.enterEff B4.W.q7oS [4, 5, 7] []).ExercisableAt 7
              Access.Mode.modify ∧
            (Access.enterEff B4.W.q7oS [4, 5, 7] []).ExercisableAt 6
                Access.Mode.modify ∧
              Access.effective
                    (Access.enterEff B4.W.q7oS [4, 5, 7] []) 6 3 =
                  some Access.Mode.modify ∧
                (Access.enterEff B4.W.q7oS [4, 5, 7]
                        []).ExercisableAt
                    3 Access.Mode.observe ∧
                  (Access.enterEff B4.W.q7oS [4, 5, 7]
                          []).ExercisableAt
                      3 Access.Mode.modify ∧
                    ¬Access.ParamOriginHidden
                          (Access.enterEff B4.W.q7oS [4, 5, 7] [])
                          4 ∧
                      Access.ParamOriginHidden
                          (Access.enterEff B4.W.q7oS [4, 5, 7] [])
                          5 ∧
                        Access.ParamOriginHidden
                            (Access.enterEff B4.W.q7oS [4, 5, 7] [])
                            7 ∧
                          ¬Access.EnterPre B4.W.q7oS [4, 5, 7] []

-- A446 · EntryWitnesses
B4.W.q7o_accepted_without_t :
  ¬(Access.enterEff B4.W.q7oS [4, 5] []).ExercisableAt 6
        Access.Mode.observe ∧
    Access.effective
          (Access.enterEff B4.W.q7oS [4, 5] []) 5 3 =
        none ∧
      ¬(Access.enterEff B4.W.q7oS [4, 5] []).ExercisableAt 3
            Access.Mode.observe ∧
        ¬(Access.enterEff B4.W.q7oS [4, 5] []).ExercisableAt 3
              Access.Mode.modify ∧
          Access.ParamOriginHidden
              (Access.enterEff B4.W.q7oS [4, 5] []) 4 ∧
            Access.ParamOriginHidden
                (Access.enterEff B4.W.q7oS [4, 5] []) 5 ∧
              Access.EnterPre B4.W.q7oS [4, 5] []

-- A447 · EntryWitnesses
B4.W.q7c_entry_effect :
  Access.EnterPre B4.W.q7cPre [4, 5, 7] [] ∧
    B4.W.q7cS.A =
        (Access.enterEff B4.W.q7cPre [4, 5, 7] []).A ∧
      B4.W.q7cS.F =
        (Access.enterEff B4.W.q7cPre [4, 5, 7] []).F

-- A448 · EntryWitnesses
B4.W.q7c_no_single_provider :
  Access.footprint B4.W.q7cS.P 1 = [2, 3] ∧
    B4.W.q7cS.afp 5 = [2, 3] ∧
      B4.W.q7cS.afp 6 = [2] ∧
        Access.effective B4.W.q7cS 5 2 = none ∧
          Access.effective B4.W.q7cS 5 3 =
              some Access.Mode.modify ∧
            Access.effective B4.W.q7cS 6 2 =
                some Access.Mode.modify ∧
              Access.effective B4.W.q7cS 6 3 = none ∧
                (∀ (m : Access.Mode),
                    m ∈ [Access.Mode.observe, Access.Mode.modify] →
                      ∀ (b : Nat),
                        b ∈ List.range B4.W.q7cS.A.length →
                          ¬(B4.W.q7cS.ExercisableAt b m ∧
                              ∀ (l : Nat),
                                l ∈ Access.footprint B4.W.q7cS.P 1 →
                                  Access.Allows
                                    (Access.effective B4.W.q7cS b l)
                                    m)) ∧
                  ¬B4.W.q7cS.ExercisableAt 3 Access.Mode.observe ∧
                    ¬B4.W.q7cS.ExercisableAt 3 Access.Mode.modify

-- A449 · EntryWitnesses
B4.W.q7c_entry_checks :
  B4.W.q7cS.org 4 = some 3 ∧
    B4.W.q7cS.org 5 = some 1 ∧
      B4.W.q7cS.org 7 = some 2 ∧
        Access.ParamOriginHidden B4.W.q7cS 4 ∧
          Access.ParamOriginHidden B4.W.q7cS 5 ∧
            Access.ParamOriginHidden B4.W.q7cS 7 ∧
              Access.AnchorOrderHeld B4.W.q7cS

-- A450 · EntryWitnesses
B4.W.q7c_after_release :
  Access.effective B4.W.q7cR 5 2 =
      some Access.Mode.modify ∧
    Access.effective B4.W.q7cR 5 3 =
        some Access.Mode.modify ∧
      B4.W.q7cR.ExercisableAt 3 Access.Mode.observe ∧
        B4.W.q7cR.ExercisableAt 3 Access.Mode.modify ∧
          Access.effective B4.W.q7cR 3 7 =
              some Access.Mode.modify ∧
            Access.effective B4.W.q7cR 3 6 = none ∧
              Access.effective B4.W.q7cR 4 6 =
                some Access.Mode.modify

-- A451 · EntryWitnesses
B4.W.anch_readings :
  B4.W.rdA (Ern.ControlFlow.B2.Lot14.st B4.W.anchP) 7 =
      some (some 4, Access.Holder.place 2, true) ∧
    B4.W.rdA (Ern.ControlFlow.B2.Lot14.st B4.W.anch) 7 =
        some (some 3, Access.Holder.place 2, true) ∧
      (Ern.ControlFlow.B2.Lot14.st B4.W.anchP).D 1 = [3] ∧
        (Ern.ControlFlow.B2.Lot14.st B4.W.anch).D 1 = [3] ∧
          (Ern.ControlFlow.B2.Lot14.st B4.W.anchP).D 2 = [7] ∧
            (Ern.ControlFlow.B2.Lot14.st B4.W.anch).D 2 = [7] ∧
              B4.W.rdA (Ern.ControlFlow.B2.Lot14.st B4.W.anchP) 4 =
                  some (some 3, Access.Holder.frame 2, true) ∧
                B4.W.rdA (Ern.ControlFlow.B2.Lot14.st B4.W.anch) 4 =
                    some (some 3, Access.Holder.frame 2, false) ∧
                  B4.W.rdA (Ern.ControlFlow.B2.Lot14.st B4.W.anch)
                      3 =
                    some (some 0, Access.Holder.place 1, true)

-- A452 · EntryWitnesses
B4.W.dep_readings :
  B4.W.rdA (Ern.ControlFlow.B2.Lot14.st (List.take 8 B4.W.dep)) 5 =
      some (some 2, Access.Holder.place 1, true) ∧
    B4.W.rdA (Ern.ControlFlow.B2.Lot14.st B4.W.dep) 5 =
        some (some 0, Access.Holder.place 1, true) ∧
      (Ern.ControlFlow.B2.Lot14.st (List.take 8 B4.W.dep)).D 1 = [5] ∧
        (Ern.ControlFlow.B2.Lot14.st B4.W.dep).D 1 = [5]

-- A453 · EntryWitnesses
B4.W.held_readings :
  B4.W.rdA (Ern.ControlFlow.B2.Lot14.st (List.take 9 B4.W.held)) 6 =
      some (some 4, Access.Holder.place 1, true) ∧
    B4.W.rdA (Ern.ControlFlow.B2.Lot14.st B4.W.held) 6 =
        some (some 0, Access.Holder.place 1, true) ∧
      (Ern.ControlFlow.B2.Lot14.st (List.take 9 B4.W.held)).D 1 = [6] ∧
        (Ern.ControlFlow.B2.Lot14.st B4.W.held).D 1 = [6] ∧
          (Ern.ControlFlow.B2.Lot14.st (List.take 9 B4.W.held)).D 2 = [3] ∧
            (Ern.ControlFlow.B2.Lot14.st B4.W.held).D 2 = [3] ∧
              B4.W.rdA
                    (Ern.ControlFlow.B2.Lot14.st (List.take 9 B4.W.held)) 3 =
                  some (some 1, Access.Holder.place 2, true) ∧
                B4.W.rdA (Ern.ControlFlow.B2.Lot14.st B4.W.held) 3 =
                  some (some 1, Access.Holder.place 2, true)

-- A454 · EntryWitnesses
B4.W.observe_fail :
  B4.obs B4.W.twoIssues =
      B4.Obs.stopped 6 Ern.Corpus.Verdict.fail ∧
    B4.obs
        (List.take 6 B4.W.twoIssues ++
          [Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.reset 0, Ern.Corpus.Op.issue 0 [5] 3]) =
      B4.Obs.accepted 9

-- A455 · EntryWitnesses
B4.W.observe_limit :
  B4.observeR Ern.ControlFlow.B2.Lot14.kB (fun o => o)
      (Arena.LState.init [])
      [some (Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf]), none, some Ern.Corpus.Op.exit] =
    B4.Obs.limit 1

-- A456 · PlanFacts
B4.phase1_reparam
  (items :
    B4.Env →
      B4.Ctx →
        List B4.Item →
          Option (List (B4.PStep Nat) × B4.Ctx))
  (e : B4.Env) (σ : Nat → Nat) (ops : List B4.Operand)
  (c : B4.Ctx) (i : Nat) :
  Option.map (fun r => (r.fst, r.snd.fst, List.map B4.OInfo.anon r.snd.snd))
      (B4.phase1 items e c i
        (List.map (B4.Operand.reparam σ) ops)) =
    Option.map (fun r => (r.fst, r.snd.fst, List.map B4.OInfo.anon r.snd.snd))
      (B4.phase1 items e c i ops)

-- A457 · PlanFacts
B4.releases_anon (infos : List B4.OInfo) :
  B4.releases (List.map B4.OInfo.anon infos) =
    B4.releases infos

-- A458 · PlanFacts
B4.modifies_anon (infos : List B4.OInfo)
  (c : B4.Ctx) :
  B4.modifies c (List.map B4.OInfo.anon infos) =
    B4.modifies c infos

-- A459 · PlanFacts
B4.prePlan_reparam
  (items :
    B4.Env →
      B4.Ctx →
        List B4.Item →
          Option (List (B4.PStep Nat) × B4.Ctx))
  (e : B4.Env) (c : B4.Ctx) (σ : Nat → Nat)
  (ops : List B4.Operand) (impl : List B4.Impl)
  (dest : Option B4.Desig) :
  Option.map (fun r => (r.fst, r.snd.fst))
      (B4.prePlan items e c (List.map (B4.Operand.reparam σ) ops)
        impl dest) =
    Option.map (fun r => (r.fst, r.snd.fst)) (B4.prePlan items e c ops impl dest)

-- A460 · PlanFacts
B4.calleePlan_deliver
  {items :
    B4.Env →
      B4.Ctx →
        List B4.Item →
          Option (List (B4.PStep Nat) × B4.Ctx)}
  {e : B4.Env} {c c' : B4.Ctx} {body : List B4.Item}
  {cl : List (B4.PStep B4.Ref)} {pR aR : B4.Ref}
  {p : List (B4.PStep Nat)}
  (h : B4.calleePlan items e c body cl (some (pR, aR)) true = some (p, c')) :
  ∃ pre x D w,
    e.dest = some D ∧
      p =
        pre ++
          [{ op := B4.KOp.transfer x D, phase := B4.Phase.deliver,
              wit := w },
            { op := B4.KOp.exit, phase := B4.Phase.exit,
              wit := [] }]

-- A461 · PlanFacts
B4.calleePlan_no_deliver
  {items :
    B4.Env →
      B4.Ctx →
        List B4.Item →
          Option (List (B4.PStep Nat) × B4.Ctx)}
  {e : B4.Env} {c c' : B4.Ctx} {body : List B4.Item}
  {cl : List (B4.PStep B4.Ref)}
  {result : Option (B4.Ref × B4.Ref)}
  {p : List (B4.PStep Nat)}
  (h : B4.calleePlan items e c body cl result false = some (p, c')) :
  ∃ b k c1,
    items e c body = some (b, c1) ∧
      p =
          b ++ k ++
            [{ op := B4.KOp.exit, phase := B4.Phase.exit,
                wit := [] }] ∧
        Option.map (fun x => x.fst)
            (items
              { base := c1.nA, params := e.params, loc0 := e.loc0, nloc := e.nloc, roots := e.roots,
                res := e.res, dest := e.dest, dfp := e.dfp }
              c1 (List.map B4.Item.step cl)) =
          some k

-- A462 · PlanFacts
B4.callStep_eq
  {items :
    B4.Env →
      B4.Ctx →
        List B4.Item →
          Option (List (B4.PStep Nat) × B4.Ctx)}
  {e : B4.Env} {c c' : B4.Ctx}
  {ops : List B4.Operand} {impl : List B4.Impl}
  {dest : Option B4.Desig}
  {sig : List (B4.PMode × List (Option Nat × Nat))} {locs : List (Option Nat × Nat)}
  {body : List B4.Item}
  {cl : List (B4.PStep B4.Ref)}
  {result : Option (B4.Ref × B4.Ref)}
  {p : List (B4.PStep Nat)}
  (h :
    B4.callStep items e c (B4.Site.mk ops impl dest)
        (B4.Callee.mk sig locs body cl result) =
      some (p, c')) :
  ∃ pre eC c6 cp,
    p = pre ++ cp ∧ B4.calleePlan items eC c6 body cl result true = some (cp, c')

-- A463 · PlanFacts
B4.elabCall_ends {n : Nat} {e : B4.Env}
  {c c' : B4.Ctx} {ops : List B4.Operand}
  {impl : List B4.Impl} {dest : Option B4.Desig}
  {sig : List (B4.PMode × List (Option Nat × Nat))} {locs : List (Option Nat × Nat)}
  {body : List B4.Item}
  {cl : List (B4.PStep B4.Ref)} {pR aR : B4.Ref}
  {p : List (B4.PStep Nat)}
  (h :
    B4.elabCall n e c (B4.Site.mk ops impl dest)
        (B4.Callee.mk sig locs body cl (some (pR, aR))) =
      some (p, c')) :
  ∃ pre x D w,
    p =
      pre ++
        [{ op := B4.KOp.transfer x D, phase := B4.Phase.deliver,
            wit := w },
          { op := B4.KOp.exit, phase := B4.Phase.exit, wit := [] }]

-- A464 · Reservation
B4.step_old {k : Access.K} {s s' : Access.S3}
  {op : Access.KernelOp}
  (hop : Access.KernelOp.Step k op s (Access.Outcome3.ok s'))
  {b : Nat} {z' : Access.Authority} (hz : s'.A[b]? = some z')
  (hb : b < s.A.length) :
  ∃ z,
    s.A[b]? = some z ∧
      z'.mode = z.mode ∧ z'.footprint = z.footprint ∧ (z'.active = true → z.active = true)

-- A465 · Reservation
B4.mode_le_ancs {s : Access.S3} (h2 : Access.I2 s)
  (n j : Nat) :
  j < n →
    ∀ {z : Access.Authority} {o : Nat} {y : Access.Authority},
      s.A[j]? = some z → o ∈ s.ancs j → s.A[o]? = some y → z.mode.le y.mode

-- A466 · Reservation
B4.no_effective_modify {s : Access.S3} {o l : Nat}
  (h1 : Access.I1 s) (h2 : Access.I2 s)
  (hc : B4.ObsCover s o l) (b : Nat) :
  Access.effective s b l ≠ some Access.Mode.modify

-- A467 · Reservation
B4.no_modify_right {s : Access.S3} {o l : Nat}
  (h1 : Access.I1 s) (h2 : Access.I2 s)
  (hc : B4.ObsCover s o l) {q : Nat}
  (hq : l ∈ Access.footprint s.P q) :
  ¬Access.HasRight s Access.Mode.modify q

-- A468 · Reservation
B4.resv_step {k : Access.K} {s s' : Access.S3}
  {op : Access.KernelOp} {o l : Nat} (hinv : Access.KInv s)
  (hc : B4.ObsCover s o l)
  (hop : Access.KernelOp.Step k op s (Access.Outcome3.ok s'))
  (hw :
    ∀ (a : Nat) (ls : List Nat), op = Access.KernelOp.writeShared a ls → ¬l ∈ ls) :
  s'.I l = s.I l ∧
    ∀ (b : Nat) (z' : Access.Authority),
      s'.A[b]? = some z' →
        z'.active = true →
          z'.mode = Access.Mode.modify →
            l ∈ z'.footprint →
              ∃ z,
                s.A[b]? = some z ∧
                  z.active = true ∧ z.mode = Access.Mode.modify ∧ l ∈ z.footprint

-- A469 · Reservation
B4.resv_after {s : Access.S3} {o l : Nat}
  (hinv : Access.KInv s) (hc : B4.ObsCover s o l) :
  s.Usable l ∧
    ∀ (b : Nat), Access.effective s b l ≠ some Access.Mode.modify

-- A470 · Reservation
B4.ResvRun.preserve {k : Access.K} {o l : Nat}
  {s s' : Access.S3} {ops : List Access.KernelOp}
  (hdd : Access.DDSound k) (hrun : B4.ResvRun k o l s ops s')
  (hinv : Access.KInv s) (hh : Access.HeldAnchored s)
  (hc : B4.ObsCover s o l) :
  Access.KInv s' ∧
    s'.Usable l ∧
      s'.I l = s.I l ∧
        (∀ (b : Nat),
            Access.effective s' b l ≠ some Access.Mode.modify) ∧
          ∀ (b : Nat) (z' : Access.Authority),
            s'.A[b]? = some z' →
              z'.active = true →
                z'.mode = Access.Mode.modify →
                  l ∈ z'.footprint →
                    ∃ z,
                      s.A[b]? = some z ∧
                        z.active = true ∧
                          z.mode = Access.Mode.modify ∧ l ∈ z.footprint

-- A471 · Entry
B4.entry_params {k : Access.K} {s s' : Access.S3}
  {ps : List Nat} {ls : Access.LocalShape}
  (hop :
    Access.KernelOp.Step k (Access.KernelOp.enter ps ls) s
      (Access.Outcome3.ok s'))
  {p : Nat} (hp : p ∈ ps) :
  ∃ y y',
    s.A[p]? = some y ∧
      s'.A[p]? = some y' ∧
        y'.mode = y.mode ∧
          y'.footprint = y.footprint ∧
            y'.origin = y.origin ∧
              y'.active = true ∧
                y.holder = Access.Holder.frame s.top ∧
                  y'.holder = Access.Holder.frame s.nF ∧
                    s'.top = s.nF ∧
                      (y'.mode = Access.Mode.modify →
                        ∀ (o : Nat),
                          y'.origin = some o →
                            ¬s'.ExercisableAt o Access.Mode.observe ∧
                              ¬s'.ExercisableAt o Access.Mode.modify)

-- A472 · Entry
B4.rinv_enter {k : Access.K} {s s' : Access.S3}
  {ps : List Nat} {ls : Access.LocalShape} {r l : Nat}
  (h : B4.RInv s r l s.top)
  (hop :
    Access.KernelOp.Step k (Access.KernelOp.enter ps ls) s
      (Access.Outcome3.ok s'))
  (hr : r ∈ ps) : B4.RInv s' r l s.nF

-- A473 · Entry
B4.entry_old_agree (s : Access.S3) (ps : List Nat)
  (ls ls' : Access.LocalShape) :
  (∀ (j : Nat),
      j < s.A.length →
        (Access.enterEff s ps ls).A[j]? =
          (Access.enterEff s ps ls').A[j]?) ∧
    (∀ (q : Nat),
        q < s.P.length →
          (Access.enterEff s ps ls).P[q]? =
              (Access.enterEff s ps ls').P[q]? ∧
            (Access.enterEff s ps ls).I q =
                (Access.enterEff s ps ls').I q ∧
              (Access.enterEff s ps ls).D q =
                  (Access.enterEff s ps ls').D q ∧
                (Access.enterEff s ps ls).dead q =
                  (Access.enterEff s ps ls').dead q) ∧
      (Access.enterEff s ps ls).F = (Access.enterEff s ps ls').F

-- A474 · Isolation
B4.effective_none_of_modify_desc {s : Access.S3} {a j p : Nat}
  {y : Access.Authority} (hj : s.A[j]? = some y) (hy : y.active = true)
  (hm : y.mode = Access.Mode.modify) (hp : p ∈ y.footprint) (ha : a ∈ s.ancs j) :
  Access.effective s a p = none

-- A475 · Isolation
B4.rinv_effective {s : Access.S3} {r l f : Nat}
  (h : B4.RInv s r l f) :
  Access.effective s r l = some Access.Mode.modify

-- A476 · Isolation
B4.rinv_exclusive {s : Access.S3} {r l f b : Nat}
  (h1 : Access.I1 s) (h : B4.RInv s r l f) (hb : b ≠ r) :
  Access.effective s b l = none

-- A477 · Isolation
B4.rinv_grounds {s : Access.S3} {r l f : Nat}
  (h1 : Access.I1 s) (h : B4.RInv s r l f)
  {m : Access.Mode} {q g : Nat} (hg : Access.Grounds s m q g)
  (hl : l ∈ Access.footprint s.P q) : g = r

-- A478 · Isolation
B4.rinv_holder {s : Access.S3} {r l f : Nat}
  (h : B4.RInv s r l f) :
  ∃ y,
    s.A[r]? = some y ∧
      y.active = true ∧
        y.origin ≠ none ∧ l ∈ y.footprint ∧ y.holder = Access.Holder.frame f

-- A479 · Isolation
B4.endUse_chain {k : Access.K} {s : Access.S3}
  {r l f p : Nat} (h : B4.RInv s r l f)
  (hpre : Access.EndUsePre k s p) (hl : Access.EndingLeaf s p l) :
  ∃ g,
    Access.Grounds s Access.Mode.modify p g ∧
      Access.RightChain s g r

-- A480 · Isolation
B4.free_chain {k : Access.K} {s : Access.S3}
  {r l f p a : Nat} (h : B4.RInv s r l f)
  (hpre : Access.FreePre k s p a) (hl : Access.FreedLeaf s p l) :
  ∃ g,
    Access.Grounds s Access.Mode.modify p g ∧
      Access.RightChain s g r

-- A481 · Isolation
B4.Shrink.org {s s' : Access.S3}
  (h : B4.Shrink s s') : s'.org = s.org

-- A482 · Isolation
B4.Shrink.ancs {s s' : Access.S3}
  (h : B4.Shrink s s') : s'.ancs = s.ancs

-- A483 · Isolation
B4.shrink_map {s s' : Access.S3}
  (g : Access.Authority → Access.Authority)
  (hA : s'.A = List.map g s.A)
  (hg :
    ∀ (z : Access.Authority),
      (g z).mode = z.mode ∧
        (g z).footprint = z.footprint ∧
          (g z).origin = z.origin ∧ ((g z).active = true → z.active = true)) :
  B4.Shrink s s'

-- A484 · Isolation
B4.shrink_rfl {s s' : Access.S3} (hA : s'.A = s.A) :
  B4.Shrink s s'

-- A485 · Isolation
B4.Shrink.trans {s t u : Access.S3}
  (h₁ : B4.Shrink s t) (h₂ : B4.Shrink t u) :
  B4.Shrink s u

-- A486 · Isolation
B4.rinv_shrink {s s' : Access.S3} {r l f : Nat}
  (h : B4.RInv s r l f) (hs : B4.Shrink s s')
  (hr :
    ∃ y', s'.A[r]? = some y' ∧ y'.active = true ∧ y'.holder = Access.Holder.frame f)
  (hF : f ∈ s'.F) : B4.RInv s' r l f

-- A487 · Isolation
B4.exit_ancs_sub {s : Access.S3} (hw : Access.WF3 s)
  (n x : Nat) : x < n → ∀ (w : Nat), w ∈ (Access.exitEff s).ancs x → w ∈ s.ancs x

-- A488 · Isolation
B4.ancs_append_lt {s s' : Access.S3}
  {B : List Access.Authority} (hA : s'.A = s.A ++ B) {j : Nat}
  (hj : j < s.A.length) : s'.ancs j = s.ancs j

-- A489 · Isolation
B4.rinv_extend {s s' : Access.S3} {r l f : Nat}
  (h : B4.RInv s r l f) {B : List Access.Authority}
  (hA : s'.A = s.A ++ B) (hF : f ∈ s'.F)
  (hB :
    ∀ (z : Access.Authority),
      z ∈ B →
        z.origin = none ∨
          ∃ src y,
            z.origin = some src ∧
              src ≠ r ∧
                s.A[src]? = some y ∧ y.active = true ∧ (l ∈ z.footprint → l ∈ y.footprint)) :
  B4.RInv s' r l f

-- A490 · Isolation
B4.rinv_step {k : Access.K} {s s' : Access.S3}
  {op : Access.KernelOp} {r l f : Nat} (hw : Access.WF3 s)
  (h : B4.RInv s r l f)
  (hop : Access.KernelOp.Step k op s (Access.Outcome3.ok s'))
  (hn : ¬B4.KUseR s r f op) : B4.RInv s' r l f

-- A491 · Isolation
B4.rinv_leaf {s : Access.S3} {r l f : Nat}
  (hw : Access.WF3 s) (h : B4.RInv s r l f) :
  l < s.P.length ∧ l ∈ Access.footprint s.P l

-- A492 · Isolation
B4.usable_of_rinv {s : Access.S3} {r l f : Nat}
  (hinv : Access.KInv s) (h : B4.RInv s r l f) : s.Usable l

-- A493 · Isolation
B4.init_step {k : Access.K} {s s' : Access.S3}
  {op : Access.KernelOp} {r l f : Nat} (hinv : Access.KInv s)
  (h : B4.RInv s r l f)
  (hop : Access.KernelOp.Step k op s (Access.Outcome3.ok s'))
  (hn : ¬B4.KUse s r l f op) : s'.I l = s.I l

-- A494 · Isolation
B4.NoUseRun.preserve {k : Access.K} {r l f : Nat}
  {s s' : Access.S3} {ops : List Access.KernelOp}
  (hdd : Access.DDSound k) (hrun : B4.NoUseRun k r l f s ops s')
  (hinv : Access.KInv s) (hh : Access.HeldAnchored s)
  (h : B4.RInv s r l f) :
  Access.KInv s' ∧
    Access.HeldAnchored s' ∧
      B4.RInv s' r l f ∧ s'.I l = s.I l ∧ s'.Usable l

-- A495 · Isolation
B4.deliver_step {k : Access.K} {s s' : Access.S3}
  {r l f src dst : Nat} (hw : Access.WF3 s) (h : B4.RInv s r l f)
  (hop :
    Access.KernelOp.Step k (Access.KernelOp.transfer src dst) s
      (Access.Outcome3.ok s'))
  (hl : l ∈ Access.footprint s.P dst) :
  B4.RInv s' r l f ∧ s'.I l = Access.InitSt.init

-- A496 · PlanDisc
B4.resultDiscB_sound {r D : Nat} {dfp : List Nat} {deliver : Bool}
  {seg : List (B4.PStep Nat)}
  (h : B4.resultDiscB r D dfp deliver seg = true) :
  B4.ResultDisc r D dfp deliver seg

-- A497 · KernelWitnesses
B4.KW.inv_of {os : List Ern.Corpus.Op} {n : Nat}
  (h : B4.obs os = B4.Obs.accepted n) :
  Access.KInv (Ern.ControlFlow.B2.Lot14.st os) ∧
    Access.HeldAnchored (Ern.ControlFlow.B2.Lot14.st os)

-- A498 · KernelWitnesses
B4.KW.obsCoverB_sound {s : Access.S3} {o l : Nat}
  (h : B4.KW.obsCoverB s o l = true) : B4.ObsCover s o l

-- A499 · KernelWitnesses
B4.KW.rinvB_sound {s : Access.S3} {r l f : Nat}
  (h : B4.KW.rinvB s r l f = true) : B4.RInv s r l f

-- A500 · KernelWitnesses
B4.KW.nolentB_sound {s : Access.S3} {g f : Nat}
  (h : B4.KW.nolentB s g f = true) : B4.NoLent s g f

-- A501 · KernelWitnesses
B4.KW.resvOneStep_refuted : ¬B4.KW.ResvOneStep

-- A502 · KernelWitnesses
B4.KW.rv0_exit_ends :
  B4.KW.obsCoverB
      (Access.exitEff (Ern.ControlFlow.B2.Lot14.st B4.KW.rv0)) 1 0 =
    false

-- A503 · KernelWitnesses
B4.KW.resv_interval :
  have s := Ern.ControlFlow.B2.Lot14.st B4.KW.rv;
  have t1 := Access.enterEff s [] [Ern.ControlFlow.B2.Lot14.lf];
  have t2 := Access.write3Eff t1 [2];
  have t3 := Access.exitEff t2;
  Access.KInv t3 ∧
    t3.Usable 0 ∧
      t3.I 0 = s.I 0 ∧
        (∀ (b : Nat),
            Access.effective t3 b 0 ≠ some Access.Mode.modify) ∧
          ∀ (b : Nat) (z' : Access.Authority),
            t3.A[b]? = some z' →
              z'.active = true →
                z'.mode = Access.Mode.modify →
                  0 ∈ z'.footprint →
                    ∃ z,
                      s.A[b]? = some z ∧
                        z.active = true ∧
                          z.mode = Access.Mode.modify ∧ 0 ∈ z.footprint

-- A504 · KernelWitnesses
B4.KW.resv_twin :
  ¬Access.Write3Pre (Ern.ControlFlow.B2.Lot14.st B4.KW.rv) 0 [0]

-- A505 · KernelWitnesses
B4.KW.rr_enter :
  B4.RInv
    (Access.enterEff (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0) [2]
      [Ern.ControlFlow.B2.Lot14.lf])
    2 0 (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0).nF

-- A506 · KernelWitnesses
B4.KW.rr_enter_twin :
  ¬Access.EnterPre (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0) [0]
      [Ern.ControlFlow.B2.Lot14.lf]

-- A507 · KernelWitnesses
B4.KW.rr_entry_params :
  ∃ y y',
    (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0).A[2]? = some y ∧
      (Access.enterEff (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0) [2]
                [Ern.ControlFlow.B2.Lot14.lf]).A[2]? =
          some y' ∧
        y'.mode = y.mode ∧
          y'.footprint = y.footprint ∧
            y'.origin = y.origin ∧
              y'.active = true ∧
                y.holder =
                    Access.Holder.frame
                      (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0).top ∧
                  y'.holder =
                      Access.Holder.frame
                        (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0).nF ∧
                    (Access.enterEff
                            (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0) [2]
                            [Ern.ControlFlow.B2.Lot14.lf]).top =
                        (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0).nF ∧
                      (y'.mode = Access.Mode.modify →
                        ∀ (o : Nat),
                          y'.origin = some o →
                            ¬(Access.enterEff
                                      (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0) [2]
                                      [Ern.ControlFlow.B2.Lot14.lf]).ExercisableAt
                                  o Access.Mode.observe ∧
                              ¬(Access.enterEff
                                      (Ern.ControlFlow.B2.Lot14.st B4.KW.rr0) [2]
                                      [Ern.ControlFlow.B2.Lot14.lf]).ExercisableAt
                                  o Access.Mode.modify)

-- A508 · KernelWitnesses
B4.KW.rr_isolation :
  have s := Ern.ControlFlow.B2.Lot14.st B4.KW.rr;
  have s' := Access.write3Eff s [2];
  Access.KInv s' ∧
    Access.HeldAnchored s' ∧
      B4.RInv s' 2 0 2 ∧ s'.I 0 = s.I 0 ∧ s'.Usable 0

-- A509 · KernelWitnesses
B4.KW.rr_twin :
  ¬Access.Write3Pre (Ern.ControlFlow.B2.Lot14.st B4.KW.rr) 0 [0]

-- A510 · KernelWitnesses
B4.KW.rf_frame :
  have s := Ern.ControlFlow.B2.Lot14.st B4.KW.rf;
  have s' := Access.write3Eff s [2];
  Access.KInv s' ∧
    Access.HeldAnchored s' ∧
      B4.NoLent s' 2 1 ∧
        s'.afp 2 = s.afp 2 ∧ ∀ (l : Nat), l ∈ s.afp 2 → s'.I l = s.I l ∧ s'.Usable l

-- A511 · KernelWitnesses
B4.KW.rf_twin :
  ¬Access.Write3Pre (Ern.ControlFlow.B2.Lot14.st B4.KW.rf) 2 [1]

-- A512 · KernelWitnesses
B4.KW.rt_route :
  (Ern.ControlFlow.B2.Lot14.st B4.KW.rt).ExercisableAt 2
    Access.Mode.modify

-- A513 · KernelWitnesses
B4.KW.rt_blocked :
  ¬B4.RouteEx (Ern.ControlFlow.B2.Lot14.st B4.KW.rt)
        Access.Mode.modify [2] ∧
    ¬B4.RouteEx (Ern.ControlFlow.B2.Lot14.st B4.KW.rt)
        Access.Mode.modify [2, 0]

-- A514 · PlanWitnesses
B4.PW.b44_push_len :
  Option.map B4.PW.obsP
      (B4.PW.planOf B4.PMode.modifyAccess
        B4.PMode.copyValue B4.PMode.observeAccess
        B4.PW.gCallee B4.PW.wx) =
    some (B4.Obs.accepted 15)

-- A515 · PlanWitnesses
B4.PW.b44_mut_g :
  Option.map B4.PW.obsP
      (B4.PW.planOf B4.PMode.modifyAccess
        B4.PMode.moveValue B4.PMode.observeAccess
        B4.PW.gCallee B4.PW.wx) =
    some (B4.Obs.accepted 17)

-- A516 · PlanWitnesses
B4.PW.b44_move_g :
  Option.map (fun p => (B4.PW.obsP p, (B4.PW.after p).I 0))
      (B4.PW.planOf B4.PMode.moveValue
        B4.PMode.moveValue B4.PMode.observeAccess
        B4.PW.gCallee []) =
    some (B4.Obs.accepted 17, Access.InitSt.moved)

-- A517 · PlanWitnesses
B4.PW.b44_move_h :
  Option.map (fun p => (B4.PW.obsP p, Option.map (fun s => (s.op, s.phase)) p[3]?))
      (B4.PW.planOf B4.PMode.moveValue
        B4.PMode.moveValue B4.PMode.modifyAccess
        B4.PW.hCallee []) =
    some
      (B4.Obs.stopped 3 Ern.Corpus.Verdict.reject,
        some
          (B4.KOp.derive 0 [0] B4.KMode.modify,
            B4.Phase.modify 0))

-- A518 · PlanWitnesses
B4.PW.b44_push_pop :
  Option.map (fun p => (B4.PW.obsP p, Option.map (fun s => (s.op, s.phase)) p[3]?))
      (B4.PW.planOf B4.PMode.modifyAccess
        B4.PMode.moveValue B4.PMode.modifyAccess
        B4.PW.hCallee B4.PW.wx) =
    some
      (B4.Obs.stopped 3 Ern.Corpus.Verdict.reject,
        some
          (B4.KOp.derive 0 [0] B4.KMode.modify,
            B4.Phase.modify 0))

-- A519 · PlanWitnesses
B4.PW.b44_read_bump :
  Option.map (fun p => (B4.PW.obsP p, Option.map (fun s => (s.op, s.phase)) p[3]?))
      (B4.PW.planOf B4.PMode.observeAccess
        B4.PMode.moveValue B4.PMode.modifyAccess
        B4.PW.hCallee []) =
    some
      (B4.Obs.stopped 3 Ern.Corpus.Verdict.reject,
        some
          (B4.KOp.derive 0 [0] B4.KMode.modify,
            B4.Phase.modify 0))

-- A520 · PlanWitnesses
B4.PW.b44_copy_bump :
  Option.map (fun p => (B4.PW.obsP p, Option.map (fun x => x.op) p[0]?))
      (B4.PW.planOf B4.PMode.copyValue
        B4.PMode.moveValue B4.PMode.modifyAccess
        B4.PW.hCallee []) =
    some (B4.Obs.accepted 17, some (B4.KOp.read 0 [0]))

-- A521 · PlanWitnesses
B4.PW.b44_fail_move :
  Option.map
      (fun p =>
        (List.map (fun x => x.op) p, B4.PW.obsP p,
          (B4.PW.after p).I 0,
          Option.map (fun x => x.active) (B4.PW.after p).A[4]?))
      (B4.elabFail 3 B4.PW.e0 B4.PW.c0
        B4.PW.opsMove 1 0) =
    some
      ([B4.KOp.derive 0 [0] B4.KMode.observe,
          B4.KOp.release 4],
        B4.Obs.accepted 2, Access.InitSt.init, some false)

-- A522 · PlanWitnesses
B4.PW.b44_fail_transform :
  Option.map
      (fun p =>
        (B4.PW.obsP p, (B4.PW.after p).I 0,
          Option.map (fun x => x.active) (B4.PW.after p).A[8]?,
          Option.map (fun x => x.op) p.getLast?))
      (B4.elabFail 3 B4.PW.e0 B4.PW.c0
        B4.PW.opsTransform 1 0) =
    some
      (B4.Obs.accepted 10, Access.InitSt.moved, some false,
        some (B4.KOp.release 8))

-- A523 · PlanWitnesses
B4.PW.b44_fail_after_result :
  Option.map
      (fun p =>
        (List.map (fun x => x.op) p, B4.PW.obsP p,
          Option.map (fun x => x.active) (B4.PW.after p).A[5]?))
      (B4.elabFail 3 B4.PW.e0 B4.PW.c0
        B4.PW.opsMove 1 1) =
    some
      ([B4.KOp.derive 0 [0] B4.KMode.observe,
          B4.KOp.derive 2 [2] B4.KMode.modify,
          B4.KOp.release 4],
        B4.Obs.accepted 3, some true)

-- A524 · PlanWitnesses
B4.PW.mutG_disc_b :
  Option.map
      (fun p =>
        (B4.resultDiscB 6 2 [2] true (List.take 3 (List.drop 4 p)),
          List.map (fun x => x.op) (List.take 6 p), Option.map (fun x => x.op) p[7]?))
      B4.PW.planMutG =
    some
      (true,
        B4.PW.pfxK ++
          [B4.KOp.read 5 [0], B4.KOp.write 7 [4]],
        some B4.KOp.exit)

-- A525 · PlanWitnesses
B4.PW.mutG_disc (p : List (B4.PStep Nat)) :
  B4.PW.planMutG = some p →
    B4.ResultDisc 6 2 [2] true (List.take 3 (List.drop 4 p))

-- A526 · PlanWitnesses
B4.PW.mutG_isolation :
  have s := Ern.ControlFlow.B2.Lot14.st (B4.PW.pre ++ B4.PW.pfx);
  have s' := Access.write3Eff s [4];
  Access.KInv s' ∧
    Access.HeldAnchored s' ∧
      B4.RInv s' 6 2 2 ∧ s'.I 2 = s.I 2 ∧ s'.Usable 2

-- A527 · PlanWitnesses
B4.PW.disc_good :
  B4.PW.both [B4.PW.wP, B4.PW.dlv] =
    (B4.Obs.accepted 6, true)

-- A528 · PlanWitnesses
B4.PW.disc_write_endUse :
  B4.PW.both
      [{ op := B4.KOp.write 2 [0], phase := B4.Phase.body,
          wit := [{ auth := 2, route := [], mode := B4.KMode.modify, fp := [0] }] },
        { op := B4.KOp.endUse 0, phase := B4.Phase.body,
          wit := [{ auth := 2, route := [], mode := B4.KMode.modify, fp := [0] }] },
        B4.PW.wP, B4.PW.dlv] =
    (B4.Obs.accepted 8, false)

-- A529 · PlanWitnesses
B4.PW.disc_derive :
  B4.PW.both
      [{ op := B4.KOp.derive 2 [0] B4.KMode.observe,
          phase := B4.Phase.body,
          wit :=
            [{ auth := 2, route := [], mode := B4.KMode.observe, fp := [0] }] },
        { op := B4.KOp.release 4, phase := B4.Phase.body,
          wit :=
            [{ auth := 4, route := [], mode := B4.KMode.observe, fp := [0] }] },
        B4.PW.wP, B4.PW.dlv] =
    (B4.Obs.accepted 8, false)

-- A530 · PlanWitnesses
B4.PW.disc_yield :
  B4.PW.both
      [{ op := B4.KOp.enter [2] [], phase := B4.Phase.body,
          wit := [] },
        { op := B4.KOp.exit, phase := B4.Phase.body, wit := [] },
        B4.PW.wP, B4.PW.dlv] =
    (B4.Obs.stopped 6 Ern.Corpus.Verdict.reject, false)

-- A531 · PlanWitnesses
B4.PW.disc_after :
  B4.PW.both
      [B4.PW.wP, B4.PW.dlv,
        { op := B4.KOp.write 2 [0], phase := B4.Phase.body,
          wit :=
            [{ auth := 2, route := [], mode := B4.KMode.modify, fp := [0] }] }] =
    (B4.Obs.accepted 7, false)

-- A532 · PlanWitnesses
B4.PW.disc_route :
  B4.PW.both
      [B4.PW.wP,
        { op := B4.KOp.read 3 [2], phase := B4.Phase.body,
          wit :=
            [{ auth := 3, route := [2], mode := B4.KMode.observe, fp := [2] }] },
        B4.PW.dlv] =
    (B4.Obs.accepted 7, false)

-- A533 · Route
B4.routeEx_exercisable {s : Access.S3}
  {m : Access.Mode} {a : Nat} {rest : List Nat} :
  B4.RouteEx s m (a :: rest) → s.ExercisableAt a m

-- A534 · Contract
B4.not_exercisable_of_frame {s : Access.S3} {g f : Nat}
  {y : Access.Authority} (hy : s.A[g]? = some y)
  (hh : y.holder = Access.Holder.frame f) (hf : f ≠ s.top)
  {m : Access.Mode} : ¬s.ExercisableAt g m

-- A535 · Contract
B4.fp_sub_ancs {s : Access.S3} (h2 : Access.I2 s)
  (n j : Nat) :
  j < n →
    ∀ {z : Access.Authority} {o : Nat} {y : Access.Authority},
      s.A[j]? = some z →
        o ∈ s.ancs j → s.A[o]? = some y → ∀ (l : Nat), l ∈ z.footprint → l ∈ y.footprint

-- A536 · Contract
B4.nolent_no_chain {s : Access.S3} {g f l : Nat}
  (hinv : Access.KInv s) (h : B4.RInv s g l f)
  (hn : B4.NoLent s g f) (hf : f ≠ s.top) {p g' : Nat}
  (hg : Access.Grounds s Access.Mode.modify p g')
  (hp : p < s.P.length) (hc : Access.RightChain s g' g) : False

-- A537 · Contract
B4.nolent_no_use {k : Access.K} {s s' : Access.S3}
  {op : Access.KernelOp} {g f : Nat} (hinv : Access.KInv s)
  (hn : B4.NoLent s g f) (hf : f ≠ s.top)
  (hop : Access.KernelOp.Step k op s (Access.Outcome3.ok s'))
  (l : Nat) : l ∈ s.afp g → ¬B4.KUse s g l f op

-- A538 · Contract
B4.step_len {k : Access.K} {s s' : Access.S3}
  {op : Access.KernelOp}
  (hop : Access.KernelOp.Step k op s (Access.Outcome3.ok s')) :
  s.A.length ≤ s'.A.length

-- A539 · Contract
B4.nolent_step {k : Access.K} {s s' : Access.S3}
  {op : Access.KernelOp} {g f : Nat} (hinv : Access.KInv s)
  (hn : B4.NoLent s g f) (hg : g < s.A.length) (hf : f ≠ s.top)
  (hop : Access.KernelOp.Step k op s (Access.Outcome3.ok s')) :
  B4.NoLent s' g f ∧
    s'.afp g = s.afp g ∧ g < s'.A.length ∧ ∀ (l : Nat), l ∈ s.afp g → s'.I l = s.I l

-- A540 · Contract
B4.FrameRun.preserve {k : Access.K} {f g : Nat}
  {s s' : Access.S3} {ops : List Access.KernelOp}
  (hdd : Access.DDSound k) (hrun : B4.FrameRun k f s ops s')
  (hinv : Access.KInv s) (hh : Access.HeldAnchored s)
  (hn : B4.NoLent s g f) (hg : g < s.A.length) :
  Access.KInv s' ∧
    Access.HeldAnchored s' ∧
      B4.NoLent s' g f ∧
        s'.afp g = s.afp g ∧ ∀ (l : Nat), l ∈ s.afp g → s'.I l = s.I l ∧ s'.Usable l

-- A541 · CaseWitnesses
B4.CW.recursion_bounded (n : Nat) :
  n < 7 →
    B4.obs (B4.CW.rp ++ B4.CW.fam n 1) =
      B4.Obs.accepted
        (B4.CW.rp ++ B4.CW.fam n 1).length

-- A542 · CaseWitnesses
B4.CW.yielded_not_returned :
  B4.obs
        (B4.CW.rp ++
          [Ern.Corpus.Op.enter [1] [], Ern.Corpus.Op.exit, Ern.Corpus.Op.write 1 [0]]) =
      B4.Obs.stopped 5 Ern.Corpus.Verdict.reject ∧
    B4.obs
        (B4.CW.rp ++ [Ern.Corpus.Op.enter [1] [], Ern.Corpus.Op.exit]) =
      B4.Obs.accepted 5

-- A543 · CaseWitnesses
B4.CW.protection_restored :
  B4.obs
        (B4.CW.rp ++
          [Ern.Corpus.Op.derive 1 [0] Access.Mode.modify,
            Ern.Corpus.Op.write 1 [0]]) =
      B4.Obs.stopped 4 Ern.Corpus.Verdict.reject ∧
    B4.obs
        (B4.CW.rp ++
          [Ern.Corpus.Op.derive 1 [0] Access.Mode.modify, Ern.Corpus.Op.release 2,
            Ern.Corpus.Op.write 1 [0]]) =
      B4.Obs.accepted 6

-- A544 · CaseWitnesses
B4.CW.exit_pinned :
  B4.obs
        [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf], Ern.Corpus.Op.write 0 [0],
          Ern.Corpus.Op.pin 0, Ern.Corpus.Op.exit] =
      B4.Obs.stopped 3 Ern.Corpus.Verdict.reject ∧
    B4.obs
        [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf], Ern.Corpus.Op.write 0 [0],
          Ern.Corpus.Op.exit] =
      B4.Obs.accepted 3

-- A545 · CaseWitnesses
B4.CW.disc_release :
  B4.PW.both
      [{ op := B4.KOp.release 2, phase := B4.Phase.body,
          wit := [{ auth := 2, route := [], mode := B4.KMode.modify, fp := [0] }] },
        B4.PW.wP, B4.PW.dlv] =
    (B4.Obs.stopped 5 Ern.Corpus.Verdict.reject, false)

```

## 7. Indépendance de l'élaboration

**Contrôle demandé au cadre fixé** : aucune fonction d'élaboration ou de substitution ne mentionne, dans sa fermeture de dépendances, un pas du noyau, une de ses préconditions ou le jugement de B3.

Méthode : un script hors dépôt (`tools/closure.lean`) charge l'environnement de `Ern.ControlFlow.B4.PlanDisc`. Il parcourt transitivement les constantes référencées par le type et la valeur des racines `elabCall`, `elabItems`, `elabFail`, `calleePlan`, `callStep`, `prePlan`, `ResultDisc`, `resultDiscB` et `PStep.inst`. Résultat :
- 641 constantes dans la fermeture ;
- 235 constantes `Ern.*`, toutes sous `Ern.ControlFlow.B4` ;
- 0 constante sous `Ern.MemoryModel` (pas `KernelOp.Step`, ni `Guarded`, ni préconditions) ;
- 0 constante sous `Ern.ControlFlow.B3` ;
- 0 constante dont le nom contient `judge` ou `Judged`.

E1 n'est pas défini (statut `open`) : aucune fonction de substitution n'est à contrôler.

**Fermeture des imports des modules d'élaboration** :
- `Plan.lean` n'importe rien, hors préambule Lean.
- `PlanFacts.lean` importe `Plan`.
- `PlanDisc.lean` importe `PlanFacts`.

Aucun module du noyau, de B3 ou de l'exécuteur n'est dans cette fermeture.

`judge`, `Judged`, `TransferSound` (E379) et `ComposeB3` (E380) ne sont prémisses d'aucun énoncé de cette passe. `SafeAccepted` et `ScopeClosed` n'apparaissent pas. Contrôle sur tous les modules de B4 :

```
grep -rnwE 'SafeAccepted|ScopeClosed|judge|Judged|TransferSound|ComposeB3' formal/Ern/ControlFlow/B4/   # aucune ligne
grep -rn '^import' formal/Ern/ControlFlow/B4/*.lean | grep -c B3                                            # 0
```

## 8. Annexe 1

### 8.1 Les quinze théorèmes joints (A2, `RefWitnesses.lean`)

Même nom que le fichier joint. Chaque négatif est renforcé selon A1 (préfixe `ok`, premier pas non `ok`, verdict). Tous les verdicts de l'annexe 1 du brief sont reproduits ; les énoncés exacts sont en 6.2.

| Théorème | Verdicts obtenus | Id |
|---|---|---|
| `framing_witness_rejected_at_entry` | préparation acceptée ; entrée cédant `p,q,t` `stopped … reject` ; `p,q` acceptée | A429 |
| `origin_exercisable_during_the_invocation` | conformes | A430 |
| `origin_and_modify_derivative_not_yielded_together` | conformes | A431 |
| `value_parameter_and_result_by_transfer` | conformes | A432 |
| `entry_accepted_for_several_local_shapes` | conformes | A433 |
| `result_authority_reaches_the_transferred_result` | conformes | A434 |
| `result_depending_on_the_caller` | conformes | A435 |
| `receiver_acquires_a_dependency` | conformes | A436 |
| `reanchoring_stops_at_the_place_held_origin` | `accepted 11` ; `release 3` : `stopped 11 reject` ; après `release 7` : `accepted 14` | A437 |
| `nested_invocations` | `accepted 10` ; `nestYield` `accepted 5` ; usage après la sortie interne `stopped 5 reject` | A438 |
| `observe_derivative_held_until_the_invocation` | conformes | A439 |
| `later_argument_keeps_an_observe_derivative` | `accepted 11` ; `stopped 11 reject` ; `accepted 13` | A440 |
| `result_destination_not_reserved_by_the_kernel` | conformes | A441 |
| `release_through_a_place_held_source` | conformes | A442 |
| `origin_after_exit_is_the_place_held_origin` | origine de 7 : 4 avant O7, 3 après | A443 |

### 8.2 Les expressions de B4.4 (B8)

Préfixe du caller : `[enter [] [lf,lf,lf,lf], write 0 [0], write 1 [1]]`. `x = 0` et `1` sont `Init` ; `2` et `3` sont libres.

Chaque plan est calculé par `elabCall 3` ou `elabFail 3` (niveau 1), rendu pas à pas, puis observé (niveau 3). Les plans élaborés sont donnés sous le tableau ; l'énoncé de chaque ligne fixe le premier pas discriminant.

| Expression | Attendu | Obtenu | Pas discriminant | Id |
|---|---|---|---|---|
| `list.push(list.len())` | accepté | `accepted 15` | — | A514 |
| `f(mut x, g(x))` | accepté | `accepted 17` | — | A515 |
| `f(move x, g(x))` | accepté | `accepted 17`, `I 0 = Moved` | — | A516 |
| `f(move x, h(mut x))` | refusé | `stopped 3 reject` | pas 3 = `derive 0 [0] Modify`, phase `modify 0` de `h` | A517 |
| `v.push(v.pop())` | refusé | `stopped 3 reject` | O1 `Modify` du receveur de `pop` | A518 |
| `f(i, bump(mut i))`, lecture | refusé | `stopped 3 reject` | O1 `Modify` de l'argument de `bump` | A519 |
| `f(i, bump(mut i))`, copie | accepté | `accepted 17` | pas 0 = `read 0 [0]` | A520 |
| `f(move x, fallible())` | arête d'échec avant O6 | `accepted 2` (`derive 0 [0] Observe`, `release 4`) | `x` `Init`, réservation inactive | A521 |
| `f(transform(move x), fallible())` | arête d'échec avant O6 | `accepted 10`, dernier pas `release 8` | `x` `Moved`, réservation inactive | A522 |

Les neuf verdicts obtenus sont ceux de la conception, et aucune définition n'a été ajustée à un verdict.

Plans élaborés, rendus par `#eval` (outil hors dépôt) : un pas par ligne, `indice: opération  [phase]`. Les phases d'un sous-plan sont relatives à son site.

**list.push(list.len())**

```
0: derive 0 [0] .observe  [operand 0]
1: derive 0 [0] .observe  [operand 0]
2: derive 2 [2] .modify  [result]
3: enter [5, 6] [(none, 0)]  [entry]
4: read 5 [0]  [body]
5: write 7 [4]  [body]
6: transfer 4 2  [deliver]
7: exit  [exit]
8: read 2 [2]  [operand 1]
9: release 4  [release 0]
10: derive 0 [0] .modify  [modify 0]
11: enter [8] [(none, 0)]  [entry]
12: write 9 [5]  [install 1]
13: write 8 [0]  [body]
14: exit  [exit]
```

**f(mut x, g(x))**

```
0: derive 0 [0] .observe  [operand 0]
1: derive 0 [0] .observe  [operand 0]
2: derive 2 [2] .modify  [result]
3: enter [5, 6] [(none, 0)]  [entry]
4: read 5 [0]  [body]
5: write 7 [4]  [body]
6: transfer 4 2  [deliver]
7: exit  [exit]
8: derive 2 [2] .observe  [operand 1]
9: release 4  [release 0]
10: release 8  [release 1]
11: derive 0 [0] .modify  [modify 0]
12: derive 2 [2] .modify  [modify 1]
13: enter [9, 10] [(none, 0)]  [entry]
14: transfer 2 5  [install 1]
15: write 9 [0]  [body]
16: exit  [exit]
```

**f(move x, g(x))**

```
0: derive 0 [0] .observe  [operand 0]
1: derive 0 [0] .observe  [operand 0]
2: derive 2 [2] .modify  [result]
3: enter [5, 6] [(none, 0)]  [entry]
4: read 5 [0]  [body]
5: write 7 [4]  [body]
6: transfer 4 2  [deliver]
7: exit  [exit]
8: derive 2 [2] .observe  [operand 1]
9: release 4  [release 0]
10: release 8  [release 1]
11: derive 0 [0] .modify  [modify 0]
12: derive 2 [2] .modify  [modify 1]
13: enter [9, 10] [(none, 0), (none, 0)]  [entry]
14: transfer 0 5  [install 0]
15: transfer 2 6  [install 1]
16: exit  [exit]
```

**f(move x, h(mut x))**

```
0: derive 0 [0] .observe  [operand 0]
1: derive 0 [0] .observe  [operand 0]
2: release 5  [release 0]
3: derive 0 [0] .modify  [modify 0]
4: derive 2 [2] .modify  [result]
5: enter [6, 7] [(none, 0)]  [entry]
6: write 6 [0]  [body]
7: write 8 [4]  [body]
8: transfer 4 2  [deliver]
9: exit  [exit]
10: derive 2 [2] .observe  [operand 1]
11: release 4  [release 0]
12: release 9  [release 1]
13: derive 0 [0] .modify  [modify 0]
14: derive 2 [2] .modify  [modify 1]
15: enter [10, 11] [(none, 0), (none, 0)]  [entry]
16: transfer 0 5  [install 0]
17: transfer 2 6  [install 1]
18: exit  [exit]
```

**v.push(v.pop())**

```
0: derive 0 [0] .observe  [operand 0]
1: derive 0 [0] .observe  [operand 0]
2: release 5  [release 0]
3: derive 0 [0] .modify  [modify 0]
4: derive 2 [2] .modify  [result]
5: enter [6, 7] [(none, 0)]  [entry]
6: write 6 [0]  [body]
7: write 8 [4]  [body]
8: transfer 4 2  [deliver]
9: exit  [exit]
10: derive 2 [2] .observe  [operand 1]
11: release 4  [release 0]
12: release 9  [release 1]
13: derive 0 [0] .modify  [modify 0]
14: derive 2 [2] .modify  [modify 1]
15: enter [10, 11] [(none, 0)]  [entry]
16: transfer 2 5  [install 1]
17: write 10 [0]  [body]
18: exit  [exit]
```

**f(i, bump(mut i)), lecture**

```
0: derive 0 [0] .observe  [operand 0]
1: derive 0 [0] .observe  [operand 0]
2: release 5  [release 0]
3: derive 0 [0] .modify  [modify 0]
4: derive 2 [2] .modify  [result]
5: enter [6, 7] [(none, 0)]  [entry]
6: write 6 [0]  [body]
7: write 8 [4]  [body]
8: transfer 4 2  [deliver]
9: exit  [exit]
10: derive 2 [2] .observe  [operand 1]
11: release 9  [release 1]
12: derive 2 [2] .modify  [modify 1]
13: enter [4, 10] [(none, 0)]  [entry]
14: transfer 2 5  [install 1]
15: exit  [exit]
```

**f(i, bump(mut i)), copie**

```
0: read 0 [0]  [operand 0]
1: derive 0 [0] .observe  [operand 0]
2: release 4  [release 0]
3: derive 0 [0] .modify  [modify 0]
4: derive 2 [2] .modify  [result]
5: enter [5, 6] [(none, 0)]  [entry]
6: write 5 [0]  [body]
7: write 7 [4]  [body]
8: transfer 4 2  [deliver]
9: exit  [exit]
10: derive 2 [2] .observe  [operand 1]
11: release 8  [release 1]
12: derive 2 [2] .modify  [modify 1]
13: enter [9] [(none, 0), (none, 0)]  [entry]
14: write 10 [5]  [install 0]
15: transfer 2 6  [install 1]
16: exit  [exit]
```

**f(move x, fallible())**

```
0: derive 0 [0] .observe  [operand 0]
1: release 4  [recover]
```

**f(transform(move x), fallible())**

```
0: derive 0 [0] .observe  [operand 0]
1: release 4  [release 0]
2: derive 0 [0] .modify  [modify 0]
3: derive 2 [2] .modify  [result]
4: enter [5, 6] [(none, 0)]  [entry]
5: transfer 0 4  [install 0]
6: transfer 4 2  [deliver]
7: exit  [exit]
8: derive 2 [2] .observe  [operand 0]
9: release 8  [recover]
```

Pendant la mise au point, deux témoins ont été reconstruits, sans toucher à aucune définition :
- La route de `disc_route` lisait d'abord une feuille non initialisée.
- La 9ᵉ ligne visait d'abord une destination `Init`, rejetée par `dstNotInit`. Le préfixe a reçu quatre locaux.

## 9. Corpus

Exercé par :
- **E** : élaboration ;
- **P** : discipline de protocole ;
- **G** : énoncé général du noyau ;
- **K** : témoin noyau seulement ;
- **I(x)** : interface future nommée `x`.

### 9.1 Les vingt et un cas CF-T

| Cas | Refus (Id) | Jumeau accepté (Id) | Niveau | Exercé par | Statut |
|---|---|---|---|---|---|
| CF-T07 | Accès incompatible sous descendant actif (A474) | Accès rétabli après fin légale (A543) | 3 | G, K | `proved` |
| CF-T08 | — | Origine exerçable pendant l'invocation sur région disjointe (A430) | 3 | K | `partial` (libération anticipée avec dépendance non faite) |
| CF-T09 | — | Réancrage au premier origin survivant (A437, A443) | 3 | K | `proved` (instance) |
| CF-T10 | Paramètre cédé tel quel non rendu (A542) | Famille bornée `n < 7` (A541) | 3 | K | `partial` |
| CF-T11 | Contraste CF-T12 (A435) | Retour dépendant du caller accepté (A435) | 3 | K | `proved` (instance) |
| CF-T12 | Dépendance vers un local du callee rejetée au transfert (A435) | Retour dépendant du caller (A435) | 3 | K | `proved` (instance) |
| CF-T13 | — | — | 3 | I(modèle de stockage possédé épinglé) | `open` |
| CF-T14 | — | — | 3 | idem | `open` |
| CF-T15 | — | Effets déjà commis conservés, réservation libérée (A521, A522) | 1 et 3 | E, K | `proved` (instance) |
| CF-T40 | — | — | — | I(B7) | `open`, receveur B7 |
| CF-T43 | — | — | 1 | I(remplacement B3.3.2) | `open` |
| CF-T44 | — | — | 4 | I(contrats compatibles, F5) | `open` |
| CF-T45 | — | — | 3 | I(droit d'administration, F6) | `open` |
| CF-T47 | Entrée avec `t` rejetée par O6.3 (A445) | Sans `t` acceptée (A446) ; `q7c` (A447–A450) | 3 | K | `proved` (instance) |
| CF-T49 | — | — | — | I(B7) | `open`, receveur B7 |
| CF-T52 | Dépendance vers un local du callee (A435) | Dépendance acquise par le receveur, lue avant et après O7 (A436, A452) | 3 | K | `partial` |
| CF-T55 | Autorité et dérivée `Modify` cédées ensemble (A431) ; cédé tel quel non rendu (A542) | Dérivée seule (A431) | 3 | K | `proved` (instance) |
| CF-T56 | — | Paramètre dérivé reçu, cédé à nouveau (A438) | 3 | K | `proved` (instance) |
| CF-T57 | Libération de l'origin survivant tant que `b` vit (A437) | Réancrage au premier origin survivant (A437) | 3 | K | `proved` (instance) |
| CF-T58 | — | — | 3 | I(globals, F6) | `open` |
| CF-T59 | Transfert vers une destination `Init` rejeté (A441) | Destination `Uninit` (A432) | 3 | K | `proved` (instance) |

### 9.2 Les cas B4-T01 à B4-T24

| Cas | Refus (Id) | Jumeau (Id) | Niveau | Exercé par | Statut |
|---|---|---|---|---|---|
| T01 | Autorité et dérivée cédées ensemble (A431) | Dérivée seule (A431) | 3 | G (A471), K | `proved` |
| T02 | Contrôle par paramètre (A445) | État complet d'O6 (A446) | 3 | K | `proved` |
| T03 | `Modify` pris d'abord, puis la dérivation `Observe` de la lecture imbriquée : `stopped 3 reject` (A439, dernière conjonction) | Réservation, lecture imbriquée, puis `Modify` : `accepted 13` (A439, première conjonction) ; plan élaboré `list.push(list.len())` (A514) | 1 et 3 | E, K | `proved` |
| T04 | — | — | 1 | I(désignations indexées) | `open` |
| T05 | Lecture réservée confondue avec une copie (A519) | Plan de copie (A520) | 1 et 3 | E, K | `proved` |
| T06 | — | — | 3 | — | `open` |
| T07 | — | — | 3 | I(source partielle) | `open` |
| T08 | — | — | 3 | I(C1) | `open` |
| T09 | — | — | 3 | I(`ProviderOK`, C4) | `open` |
| T10 | — | Famille noyau à une autorité fraîche par niveau, bornée à `n < 7` (A541) | 1 et 3 | K, test borné | `partial` |
| T11 | — | — | — | I(`EndAdmissible`) | `open` |
| T12 | O3 individuel de `r` (A545 : discipline fausse ; noyau `stopped 5 reject` à l'O4 final) | `r` éteinte par O7 (A527) | 2 et 3 | P, K | `proved` |
| T13 | — | — | 1 | — | `open` |
| T14 | — | — | 3 | I(remplacement B3.3.2) | `open` |
| T15 | — | — | 3 | I(borne déclarée) | `open` |
| T16 | — | — | 3 | — | `open` |
| T17 | — | — | 4 | I(F5) | `open` |
| T18 | — | — | 3 | I(contenu de B1) | `open` |
| T19 | — | — | 3 | I(C4) | `open` |
| T20 | — | — | 3 | I(faits possibles) | `open` |
| T21 | — | — | — | I(`EndAdmissible`) | `open` |
| T22 | — | — | 1 | — | `open` |
| T23 | — | Livraison après toutes les fermetures (structure de `calleePlan`, A460) | 1 | E | `partial` |
| T24 | — | — | — | I(B7) | `open`, receveur B7 |

Notes sur les colonnes :
- T03 : le refus est au niveau 3 ; l'élaboration de B4.4 ne produit pas ce plan.
- T05 : le refus est la ligne « lecture » (`stopped 3 reject`) ; la ligne « copie » est son jumeau.
- T10 : l'élaboration calcule les identités par un compteur (`Ctx`), mais aucun théorème n'en prouve l'injectivité entre activations, et aucun refus n'est exhibé. A542 (cédé tel quel non rendu) relève de F4, pas de T10.

### 9.3 Cas nouveaux

| Cas | Refus ou constat | Jumeau | Niveau | Id |
|---|---|---|---|---|
| B4-T25 | Forme à un pas de la réservation sans prémisse sur l'état d'après : `enter [] [lf]; derive 0 [0] observe`, puis O7 sans O3. L'O7 est accepté et `l` devient inutilisable. | `resv_after` sous couverture conservée (A469) ; `resv_interval` (A503) | 3 | A501, A502 |
| B4-T26 | Issue d'un argument après la dérivation de l'autorité de résultat de son sous-appel (`k = 1`) : `elabFail` ne libère que les réservations du site ; l'autorité de résultat 5 reste active. | Issue avant le premier pas (A521) | 1 et 3 | A523 |
| B4-T27 | `r` sur la route déclarée d'une autre demande : le noyau accepte (`accepted 7`), la discipline refuse. | `disc_good` | 2 et 3 | A532, A527 |
| B4-T28 | Routes désignées `[2]` et `[2, 0]` bloquées alors que `2` est exerçable. | Route `[2, 1]` | 2 et 3 | A513, A512 |
| B4-T29 | Usage de `r` après l'O4 final : le noyau accepte (`accepted 7`), la discipline refuse. | `disc_good` | 2 et 3 | A531, A527 |

## 10. Écarts noyau/protocole

Plans que le noyau accepte et qu'une discipline de B4 refuse :

| Plan | Noyau (A1) | Discipline en cause | Id |
|---|---|---|---|
| Écrire `D` par `r`, terminer `D`, O4 final | `accepted 8` | `ResultDisc` (usage de `r` avant l'O4 final) | A528 |
| Dérivation depuis `r` | `accepted 8` | `ResultDisc` | A529 |
| Usage de `r` après l'O4 final | `accepted 7` | `ResultDisc` | A531 |
| `r` sur une route déclarée | `accepted 7` | `ResultDisc` (l'exécuteur ne lit pas les routes) | A532 |
| Route désignée `[2]` ou `[2, 0]` | `ExercisableAt 2 modify` vrai dans l'état (A512) ; aucun pas observé | `RouteEx` | A513 |
| Sortie sans transfert du résultat | acceptée | livraison (D1, D4) | A432 |

Jumeaux acceptés par les deux :
- pour `ResultDisc`, `disc_good` (A527 : `accepted 6`, discipline vraie) ;
- pour `RouteEx`, la route `[2, 1]` (A512).

Plans que les deux refusent, le noyau au pas attendu :
- `r` cédée à un sous-appel : l'O7 du sous-appel éteint `r` et l'O4 final est `stopped 6 reject` (A530).
- O3 individuel de `r` : `stopped 5 reject` à l'O4 final (A545).
- Lignes refusées de B8 : A517 à A519.

Une forme d'énoncé admise par la conception échoue sur le noyau : la réservation à un pas ne survit pas à l'O7 de sa frame (B4-T25). C'est une extinction structurelle, distincte de la stabilité tant que la réservation vit (A470).

## 11. Raccordements

### 11.1 Théorèmes de S réutilisés

Réutilisés sans modification ; leurs axiomes sont dans ceux des énoncés de la section 3.2.

- **Pas et préservation** : `KernelOp.Step`, `Guarded.ok_iff`, `op_preserves`, `op_preserves_heldAnchored`, `reachable_inv` (S1 §57).
- **Lemmes de cadre** : `enter_root_fp_ge`, `exists_mem_footprint`, et les lemmes de `Access/Lemmas.lean`, `Preserve/Frames.lean`, `Preserve/Alloc.lean`.
- **Exécuteur** : `Ern.Corpus.Runner` (`lstep`, `final`, `runsTo`).

Énoncés élaborés et axiomes (`collectAxioms`) des constantes de S et de B2 employées par les énoncés et témoins de B4 ; `Lot14.` abrège `Ern.ControlFlow.B2.Lot14.`. `Lot14.kinv`, `Lot14.st` et `KD.ddSound` sont employés par `inv_of` (A497), et `reachable_kinv` par `Lot14.kinv`.

```lean
-- Lot14.KB · (some Ern.ControlFlow.UnitKernelWitnesses) · axioms []
Lot14.KB : Ern.Corpus.KD

-- Lot14.kB · (some Ern.ControlFlow.UnitKernelWitnesses) · axioms []
Lot14.kB : K

-- Lot14.st · (some Ern.ControlFlow.UnitKernelWitnesses) · axioms [propext, Quot.sound]
Lot14.st (os : List Ern.Corpus.Op) : S3

-- Lot14.kinv · (some Ern.ControlFlow.UnitKernelWitnesses) · axioms [propext, Quot.sound]
Lot14.kinv {os : List Ern.Corpus.Op}
  (h : Ern.Corpus.Runs Lot14.kB [] os) : KInv (Lot14.st os)

-- Lot14.lf · (some Ern.ControlFlow.UnitKernelWitnesses) · axioms []
Lot14.lf : Option Nat × Nat

-- Lot14.pt · (some Ern.ControlFlow.UnitKernelWitnesses) · axioms []
Lot14.pt (p : Nat) : Option Nat × Nat

-- Ern.Corpus.KD.ddSound · (some Ern.Corpus.Runner) · axioms []
Ern.Corpus.KD.ddSound (d : Ern.Corpus.KD) : DDSound d.toK

-- Access.reachable_inv · (some Access.Main) · axioms [propext, Quot.sound]
Access.reachable_inv {k : K} {statics : Statics} {s : S3} (hdd : DDSound k)
  (hst : StaticsOK statics) (h : Reachable k statics s) : KInv s ∧ KAux s ∧ HeldAnchored s

-- Access.op_preserves · (some Access.Main) · axioms [propext, Quot.sound]
Access.op_preserves {k : K} {op : KernelOp} {s s' : S3} (hdd : DDSound k)
  (hinv : KInv s) (hheld : HeldAnchored s) (h : KernelOp.Step k op s (Outcome3.ok s')) : KInv s'

-- Access.op_preserves_heldAnchored · (some Access.Main) · axioms [propext, Quot.sound]
Access.op_preserves_heldAnchored {k : K} {op : KernelOp} {s s' : S3} (hw : WF3 s)
  (hh : HeldAnchored s) (h : KernelOp.Step k op s (Outcome3.ok s')) : HeldAnchored s'

-- Access.Guarded.ok_iff · (some Access.Lemmas) · axioms []
Access.Guarded.ok_iff {σ : Type} {Pre : Prop} {eff s' : σ} :
  Guarded Pre eff (Outcome3.ok s') ↔ Pre ∧ s' = eff

-- Access.enter_root_fp_ge · (some Access.Preserve.Frames) · axioms [propext, Quot.sound]
Access.enter_root_fp_ge {s : S3} {ls : LocalShape} {i l : Nat}
  (h : l ∈ footprint (enterP s ls) (s.P.length + i)) : s.P.length ≤ l

-- Access.exists_mem_footprint · (some Access.Lemmas) · axioms [propext, Quot.sound]
Access.exists_mem_footprint {s : S3} (hw : WF3 s) (n q : Nat) :
  s.P.length - q < n → q < s.P.length → ∃ l, l ∈ footprint s.P q

-- Access.reachable_kinv · (some Access.Main) · axioms [propext, Quot.sound]
Access.reachable_kinv {k : K} {statics : Statics} {s : S3} (hdd : DDSound k)
  (hst : StaticsOK statics) (h : Reachable k statics s) : KInv s
```

S1 §21 (stabilité sous observation) n'est pas employé. Il porte sur l'observation, pas sur un pas noyau arbitraire sous réservation ; la réservation est prouvée directement.

### 11.2 Raccordements à B1, B2 et B3

| Bloc | Raccordé | Non raccordé |
|---|---|---|
| B2 | `kB`, `KD.ddSound KB`, `st`, `kinv`, `lf`, `pt` (`ControlFlow.B2.Lot14`, dans `UnitKernelWitnesses`) | la machine structurée des scopes, remplacée par les opérations qu'elle produit (R7) ; `ProviderOK` (C4) |
| B3 | rien ; `B3.5.1` (`StructuralOrExplicit`) n'est cité que dans la docstring de `ResultDisc` | aucun jugement, aucune décision, aucune composition |
| B1 | rien | le modèle de contenu (`V`, `StoredInv`, `HXfer`), d'où C2 et B4-T18 |

Pour B1, les lectures de valeur relèvent de l'ordre des opérations dans le plan, qui fait foi.

### 11.3 Pont D2 vers D3

Raccordé sur une instance : A524 à A526 montrent, sur le même plan élaboré `f(mut x, g(x))`, `ResultDisc` et une exécution `NoUseRun` des pas rendus, avec `RInv 6 2 2`.

Pont général `open`. Énoncé : pour tout plan élaboré `p` d'un appel livrant vers `D` par `r` :
- si `ResultDisc r D dfp true seg(p)`,
- si le rendu des pas de `seg(p)` avant l'O4 final est une exécution acceptée depuis l'état après l'O6,
- et si les témoins déclarés coïncident avec les autorités réelles de chaque pas,

alors cette exécution est une `NoUseRun r l f` pour toute feuille `l ∈ dfp`.

Obstacle : la correspondance « témoins déclarés = réels » n'est pas définie. Receveur : B4.

## 12. Énoncés retirés, révisés ou affaiblis

Tous les retraits sont faits par un nouveau commit, sans réécriture d'historique.

### 12.1 `enterPre_head_indep` (retiré, `ea1fdc4` → `2cacf51`)

Texte exact :

```lean
/-- The first three conjuncts of `EnterPre` do not depend on the private locals beyond their
well-formedness (S1 §72.1, §72.2; B4.3). -/
theorem enterPre_head_indep (s : S3) (ps : List Nat) (ls ls' : LocalShape)
    (h' : ShapeOK s.P.length ls'.toShape) (h : EnterPre s ps ls) :
    s.F ≠ [] ∧ (∀ a ∈ ps, OptP (s.A[a]?) (fun y => y.active = true ∧ y.holder = .frame s.top ∧
      y.origin ≠ none) False) ∧ ShapeOK s.P.length ls'.toShape :=
  ⟨h.callerLive, h.params, h'⟩
```

Raison : la troisième conjonction était la prémisse `h'`, et les deux autres des projections de `EnterPre`. Une prémisse égalait la conclusion.

### 12.2 Prémisse d'écriture partagée de `resv_step` et `ResvRun` (révisée, `67e5c73` → `2cacf51`)

Ancien texte :

```lean
(hw : ∀ a ls, op ≠ .writeShared a ls)
```

Nouveau texte :

```lean
(hw : ∀ a ls, op = .writeShared a ls → l ∉ ls)
```

L'ancienne prémisse excluait toute écriture partagée ; la nouvelle n'exclut que celle de `l` (R11). La prémisse est affaiblie, donc l'énoncé est plus général, et la conclusion est inchangée.

### 12.3 `Satisfies` (révisé, `033ced2` → `2cacf51`)

Ancien texte :

```lean
def Satisfies (k : K) (c : Contract) (body : List KernelOp) (issue : Bool) : Prop :=
  ∀ s, c.pre s → (∀ n s', ORun k s (body.take n) s' → c.prefixRel s s' ∧
    ∀ op, body[n]? = some op → ∃ s'', op.Step k s' (.ok s'')) ∧
    ∀ s', ORun k s body s' → c.post issue s s'
```

Raison : cette version exigeait qu'aucun pas ne soit rejeté, contrairement à « pas rejetés compris » (F1). Remplacée par le champ `stopRel` du contrat et le prédicat séparé `Progress` (R10 ; textes en 6.2 et 5.5).

### 12.4 `KOp.names` (remplacé, `6810ea5` → `c9ab06c`)

Ancien texte :

```lean
def KOp.names : KOp Nat → List Nat
  | .derive s r _ => s :: r
  | .split s rs => s :: rs.flatten
  | .release a => [a]
  | .transfer s d => [s, d]
  | .depend q x => [q, x]
  | .enter ps _ => ps
  | .exit => []
  | .read a ls => a :: ls
  | .write a ls => a :: ls
  | .writeShared a ls => a :: ls
  | .pin p => [p]
  | .unpin _ => []
  | .endUse p => [p]
  | .free p a => [p, a]
  | .alloc pr ow _ => [pr, ow]
  | .store a p => [a, p]
```

`usesR` testait alors `s.op.names.any (fun x => x == r || x == D || dfp.contains x)`.

Raison : cette version confondait les identités d'autorités et de places, si bien qu'une place de même numéro que `r` comptait comme un usage. Remplacée par `KOp.auths` et `KOp.places` (R12).

### 12.5 Étiquettes du brief dans des docstrings (`2cacf51`)

Des mentions « (C3) », « (D2) », « D3 étape n », « (E2) », « (F1) » et « (F2) » ont été retirées. Les docstrings ne citent qu'une clause gelée ou une section B4.x.

## 13. Constats sur specs gelées

Aucun constat ne bloque. Deux passages, avec leur exemple :

- **S1 §72.3 (`ParamOriginHidden`) et §72.4.** Ils sont évalués sur l'état résultant de l'entrée (`enterEff`), qui dépend du schéma de locaux privés. L'égalité des verdicts d'O6 pour deux schémas n'est donc pas syntaxique.
  - Exemple : deux schémas `[lf]` et `[lf, lf]` donnent des états résultants de longueurs de `P` différentes. A473 montre seulement leur accord sur les identités préexistantes.
- **S1 §68.** L'écriture partagée met à `Init` une feuille `SharedMutable` écrite par une autorité exerçable en `Observe`. Elle peut donc changer `I l` sous une réservation `Observe` de `l`.
  - Exemple : avec `kB` modifié pour déclarer `l` `SharedMutable`, une `writeShared o [l]` sur `l` `Uninit` passerait `l` à `Init`. Ce cas n'a pas été exécuté : `kB` ne déclare aucune feuille `SharedMutable`.

## 14. Constats

### 14.1 Bloquant une règle du document joint

Un seul constat.

1. **Forme à un pas de la propriété de réservation de B4.4 : réfutée (B4-T25).** L'O7 de la frame détentrice éteint la couverture et rend `l` inutilisable. Énoncé réfuté (E485) et réfutation (A501) :

   ```lean
   def ResvOneStep : Prop :=
     ∀ (k : K) (s s' : S3) (op : KernelOp) (o l : Nat), KInv s → ObsCover s o l →
       op.Step k s (.ok s') → (∀ a ls, op = .writeShared a ls → l ∉ ls) → s'.Usable l

   theorem resvOneStep_refuted : ¬ ResvOneStep
   ```

   Contre-exemple : `kB`, l'état de `[enter [] [lf], derive 0 [0] observe]`, `op = exit`, `o = 1`, `l = 0`.

   - B4.4 tient sur l'intervalle de réservation, où la couverture vit : A470.
   - La prémisse nécessaire est `ObsCover` à chaque état de l'intervalle. B4.4 la prévoit implicitement (« tant que la réservation vit ») ; l'énoncé à un pas ne la prévoit pas.
   - Sous cette prémisse, la conclusion d'utilisabilité découle de la couverture (A469). Le contenu propre de A470 est `I l` inchangé et l'absence de `Modify`.

### 14.2 Limites non bloquantes

1. L'exécuteur ne vérifie pas les routes (B4-T27). La route désignée est un contrôle de B4 (E2).
2. `RInv.noDesc` n'est pas décidable tel quel. Les témoins passent par des décisions bornées et leurs corrections (A498–A500).
3. La complétude de `resultDiscB` n'est pas prouvée, seulement sa correction (A496).
4. Le contrat de test `kB` ne déclare ni `SharedMutable` ni pin statique. Les contre-épreuves d'écriture partagée en dépendent.
5. Le modèle de contenu de B1 n'est pas raccordé. Les lectures de valeur relèvent de l'ordre du plan.
6. Défaut corrigé dans la passe : `PStep.usesR` confondait deux espaces d'identités (12.4).
7. **Arête interrompue après la dérivation d'une autorité de résultat d'un sous-appel (B4-T26).**
   - La décision [D] de B4.4 (ligne de `Flow0`) ne parle que des réservations. Elle les déclare demandées jusqu'au yield, jusqu'à leur O3 de protocole ou jusqu'au traitement prévu sur l'arête interrompue. Elle ne dit rien de l'autorité de résultat d'un sous-appel interrompu.
   - `elabFail` (R5) traite donc les seules réservations du site. L'autorité de résultat déjà dérivée reste active : A523, `k = 1`, autorité 5.
   - C'est une limite de cette élaboration, non une contradiction. Le sort de cette autorité relève des issues (B5).
8. **Alternative de conception rencontrée.** `elabFail` pourrait aussi libérer les autorités de résultat dérivées par les sous-appels interrompus avant leur O6. Elle n'est pas retenue : B4.4 ne la prévoit pas, et une libération ajoutée serait une politique.

## 15. Ce que le travail n'établit pas

### 15.1 Énoncés non prouvés, tels quels, avec obstacle et receveur

- **B6, première moitié.**
  - Énoncé (`EntryLocalSchemaIndependence`, E474), tel qu'écrit :

    ```lean
    def EntryLocalSchemaIndependence : Prop :=
      ∀ (s : S3) (ps : List Nat) (ls ls' : LocalShape), KInv s → ShapeOK s.P.length ls.toShape →
        ShapeOK s.P.length ls'.toShape →
        (EnterPre s ps ls ↔ EnterPre s ps ls') ∧
          (∀ j, j < s.A.length → (enterEff s ps ls).A[j]? = (enterEff s ps ls').A[j]?) ∧
          (∀ q, q < s.P.length → (enterEff s ps ls).P[q]? = (enterEff s ps ls').P[q]? ∧
            (enterEff s ps ls).I q = (enterEff s ps ls').I q ∧
            (enterEff s ps ls).D q = (enterEff s ps ls').D q ∧
            (enterEff s ps ls).dead q = (enterEff s ps ls').dead q) ∧
          (enterEff s ps ls).F = (enterEff s ps ls').F
    ```

    Les quatre dernières conjonctions sont prouvées sans prémisse (A473). La première, l'équivalence des verdicts, est `open`.
  - Obstacle : `originHidden` et `anchorOrderHeld` lisent `enterEff`. Il faut deux transports entre les états résultants :
    - `ExercisableAt` d'une autorité ancienne. Une racine nouvelle ne fonde aucune place ancienne, car son footprint est au-delà de `|P|` (`enter_root_fp_ge`) et le footprint d'une place ancienne est non vide (`exists_mem_footprint`).
    - `EffAnchorOK` sur les places anciennes.
  - Le corollaire sur les plans et la comparaison des rôles à renommage près ne sont pas écrits. Receveur : B4.
- **F4, général.**
  - Énoncé (`Recursion`, E532), tel qu'écrit. Chaque niveau se termine par `write a [0]` après son `exit` : l'activation retrouve son droit.

    ```lean
    def rp : List Op := [.enter [] [lf], .write 0 [0], .derive 0 [0] .modify]
    
    def fam : Nat → Nat → List Op
      | 0, _ => []
      | n + 1, a => [.derive a [0] .modify, .enter [a + 1] []] ++ fam n (a + 1) ++ [.exit, .write a [0]]
    
    def Recursion : Prop := ∀ n, obs (rp ++ fam n 1) = .accepted (rp ++ fam n 1).length
    ```
  - Obstacle : un invariant de forme de l'état après chaque niveau, qui transporte les préconditions d'O7 (pins, réancrage, descendants inactifs). Il n'est pas écrit. Receveur : B4.
- **C1.**
  - Énoncé : soit `s` atteint, une entrée `enter ps ls` acceptée vers `s₁`, et `q` un local frais de même forme que la source `x`. Supposons, sur `s₁` :
    - `x` `Init` sur tout son footprint et utilisable ;
    - aucune feuille in-place de `x` épinglée ;
    - aucun descendant actif couvrant `x` hors des cédées ;
    - les ancres de `x` admissibles depuis la frame du callee (O4.6, O4.7).

    Alors `transfer x q` est accepté depuis `s₁`, `x` devient `Moved` et `q` `Init`, et détenteurs, propriété et ancres sont transportés position par position. Les prémisses n'incluent pas le succès du transfert.
  - Obstacle : le transport position par position demande la correspondance de `transfer3Eff` sur des formes à plusieurs feuilles, et les préconditions d'O4 sur l'état issu de `enter`. Non écrits. Receveur : B4.
- **C4.**
  - Énoncés : `ProviderOK` (B2) établi par une entrée réelle suivie de l'initialisation, puis une allocation O14. `ProviderOK` du caller faux dans la frame du callee et rétabli au retour, par instance et par énoncé conditionnel.
  - Obstacle : le `ProviderOK` de B2 n'est pas raccordé aux états `S3` de l'exécuteur dans cette passe. Receveur : B4 ; B3 référence (B2-R02).
- **D5.**
  - Énoncé : `x = f(x)` élaboré par place distincte chez le caller, puis remplacement selon B3.3.2 ; refus de `x` comme destination directe ; refus d'un résultat dépendant d'un stockage que la fin de l'ancien contenu détruit.
  - Obstacle : le remplacement de B3.3.2 n'est pas raccordé à l'élaboration. Receveur : B4.
- **D6.**
  - Énoncé : une obligation de terminaison suit sa valeur à travers les transferts entrant et final, y compris pour une valeur de taille nulle.
  - Obstacle : `EndAdmissible` n'a pas d'instance exploitable sur l'exécuteur de S1. Receveurs : B3 référence et Spec 4 (ligne B2-R08/EX-22).
- **E1.**
  - Énoncé : `ReborrowBinding`, `ReturnRoute` et `EndWitness` comme fonctions sur une structure statique d'entrées de détenteur, indexées par issue. Résolution finie et unique, erreur de formation sur cycle ou ambiguïté, transport par la correspondance positionnelle d'O4.
  - Non défini. Receveur : B4.
- **E5.**
  - Énoncé : deux émissions O18 vivantes par deux appels successifs en `mut` sur la valeur d'arène ; contraste avec `reset`.
  - Obstacle : les sites d'appel d'arène ne sont pas dans l'élaboration (`newArena`, `issue` non produits par `Plan`). Receveur : B4.
- **F3.**
  - Énoncé : si le site est élaboré, que ses obligations côté caller sont établies jusqu'à l'état installé et que le corps satisfait son contrat (`Satisfies`), alors les pas du prologue et de l'épilogue sont acceptés et l'état du caller après le retour satisfait la relation de l'issue.
  - Obstacle : C1, le pont D2→D3 (11.3) et un contrat concret satisfait. Receveurs : B4, B8.
- **F5, F6.**
  - Énoncés du brief (substitution refusée pour effet caché ; autorité de base transmise à travers deux appels ; opérateur sur poignées).
  - Non abordés. Receveur : B4.
- **D3.**
  - Rien sur le contenu des feuilles de `D`, ses ancres, l'ownership (un transfert d'un conteneur qui posséderait `D` n'est pas un usage de `r`) ni les pins.
  - Les pas distants vont à B7.
- **F2.**
  - Rien au-delà des autorités dérivées `Modify` détenues par une frame.

Aucun résultat ne vaut hors du fragment séquentiel. Aucun test séquentiel n'acquitte une garantie de B7 ni le raffinement de C5. Aucune fin de validité n'est déduite de `Moved` ou d'un O12 sur la place principale.

### 15.2 État des obligations B4-O01 à B4-O20

| Obligation | Ce que la passe établit | Statut | Receveur du reste |
|---|---|---|---|
| B4-O01 | B2 (A456–A459) | `proved` (phases 1–5) | B3 référence (renommage admissible) |
| B4-O02 | B5 (A471, A507) | `proved` | — |
| B4-O03 | B5 ; B6 seconde moitié (A473) | `partial` | B4 (équivalence des verdicts) |
| B4-O04 | C2 partiel (A432, A516) | `partial` | B4 (C1) ; B1/Spec 4 (contenu) |
| B4-O05 | B3b (A468–A470) ; B3a réfuté (A501) | `partial` | — |
| B4-O06 | A3 (A444–A450) | `proved` | — |
| B4-O07 | C3 (A474, A543) | `partial` | B4 (fin anticipée avec dépendance) |
| B4-O08 | — | `open` | B4 (C4) ; B3 référence (B2-R02) |
| B4-O09 | — | `open` | B4 (C4) |
| B4-O10 | D1, D3 (A460–A463, A494, A495) | `partial` (projections listées) | B7 (pas distants) ; B3 référence (contenu) |
| B4-O11 | — | `open` | B3 référence, Spec 4 (`EndAdmissible`) |
| B4-O12 | E4 partiel | `partial` | B4 (borne à alternatives) |
| B4-O13 | F4 test borné ; F5 ouvert | `partial` | B4 ; B6 (éligibilité) |
| B4-O14 | E2 (A533), E3 partiel | `partial` | B4 (E1) ; B3 référence |
| B4-O15 | B7 (A521, A522), constat A523 | `partial` | B5 (issues, nettoyage du sous-plan) |
| B4-O16 | — | `open` | B3 référence, Spec 4, B8 |
| B4-O17 | — | `open` | B3 référence, B7, B8 |
| B4-O18 | — | `open` | B7 |
| B4-O19 | F2 par cas (A537, A540) | `partial` | B4 (F3) ; B8 |
| B4-O20 | — | `open` | B8, réalisation (obligations de réalisation conservées) |

B4-O16 et B4-O17, au point de requête : aucune de ces composantes n'est représentée.
- `StoredInv` (`VInvO`, `StoredRepr`, `StoredUnique`, `HolderInit`) ;
- `HXfer` et `NoUncoveredAt` ;
- la mort effective (seule l'utilisabilité de S1 §40 est lue) ;
- `ValidityOnce.ends`, `Touches` et `IdsBound` ;
- l'historique d'éligibilité.

Aucune fin de validité n'est déduite de `Moved` : A516 lit `I 0 = Moved` et rien d'autre.

Concurrence : B4-O18, CF-T40, CF-T49 et B4-T24 sont `open`, receveur B7. Aucune instance n'a été exprimée sur la machine concurrente de la référence.

### 15.3 Les quinze lignes de B3.12.1

Aucune n'est déchargée.

| Ligne | Contribution de B4 | État |
|---|---|---|
| L1/P26/B1-R01/B2-R01 | fraîcheur calculée (B1), B2, D1 | pas d'alpha-commutation ni de `ControlFrameCoherence` : reste |
| L2–L3/F3 | réservations (B3b), interruption (B7) | `Flow0` non prouvé : reste |
| L4/F2 | rien | reste |
| L5/F1 | D3 et F2, prémisses établies indépendamment | simulation à faire : reste |
| B2-R03/H20 | fermetures données comme opérations (R7) | machine de B2 non raccordée : reste |
| B2-H16 | A452 (lecture de `D`) | reste |
| B2-H17/A150/A160 | C3 | rien sur la réutilisation : reste |
| B2-R08/EX-22 | rien (D6 `open`) | reste |
| B2-R02 | rien (C4 `open`) | reste |
| L6/B1-R02 | rien | reste |
| L7/B1-R03 | rien | reste |
| B1-R04/R05/B2-R04/R05/R06 | invocation, arguments, résultat, reborrow (B1, B5, D1, D3, E2) ; issue de préparation (B7) | `partial` ; B5/B6/B7 inchangés |
| L8/B1-R06–08/B2-R07/H19 | rien | B7 |
| F3/B1-R09/R10/B2-R09 | rien | B8 |
| L9/P31/P35–37 | rien ; E380 n'est employé nulle part | reste |
