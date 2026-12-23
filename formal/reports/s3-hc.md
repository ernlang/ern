# Spec 3 · Cas adverses S3-HC-01 à S3-HC-16

Rapport du 23 décembre 2026. Passe exploratoire. Les faits de machine sont jugés sur `specs/ERN_Memory_Model_Specification_v0.1.md` (S1) et `specs/ERN_Concurrency_Model_Specification_v0.1.md` (S2). La candidate S3 v0.5.1 n'est pas validée : ses clauses (`B…`) nomment seulement ce qu'un prédicat exploratoire code. Aucun énoncé ne dit que S3 admet ou refuse un plan.

« La confrontation » désigne `ERN_Spec_3_Cas_horribles_Confrontation_v0.2.md`, pièce hors dépôt, empreinte `704e1ba3…`.

## 1. Résultat

Les dix-sept cibles principales sont énoncées et prouvées. Chaque verdict obtenu est celui que prévoyait le brief. Aucun `MISMATCH`, aucune cible `non énoncé`. La fiche 15 est `partiel`, comme le brief le demande : ses trois projections ne se raccordent pas.

| Sort | Fiches | Cibles principales | État des cibles |
|---|---|---|---|
| Maintenues (8) | 02, 05, 07, 08, 09, 10, 13, 14 | `HC02`, `HC05`, `HC07`, `HC08`, `HC09`, `HC10`, `HC13`, `HC14` | prouvé |
| Courtes (6) | 01, 04, 11, 12, 15, 16 | `HC01`, `HC04`, `HC11`, `HC12A`, `HC15`, `HC16` | prouvé ; 15 : `partiel` |
| Lecture (2) | 03, 06 | `HC03`, `HC06` (faits de machine et limite de projection) | prouvé ; le point propre à S3 n'a pas de cible |
| Ligne 12b | seconde ligne de la fiche 12 | `HC12B` | prouvé |

Bilan : 16 fiches sur 16, chacune comptée une fois. La ligne 12b n'ajoute pas de fiche.

« Prouvé » porte sur l'énoncé écrit : des scripts, états, programmes jouets et graphes nommés. Aucune cible principale ne quantifie sur les programmes possibles.

## 2. Contrôles préalables

| Contrôle | Valeur obtenue |
|---|---|
| Branche courante au départ | `formal/spec3-b7`, `git status --porcelain` vide |
| `BASE` | `9e550c35cb08610691174ffd2f041e8fa20e7765`, conforme |
| Arbre `formal/Ern/ControlFlow` | `b4c16a75ed1b927f9934279a8b63b9d28e301de3`, conforme |
| Liste triée de ses fichiers | `adddba4eced3696beffdd9455a77df8260c064dbe9d0c949c0bb9eb0a392f720`, 256 lignes, conforme |
| S1, blob de `BASE` | `12fe3f8019c4ef3367c4d1a39aff9bca3711a0f46a931d98941bd4db9fc68e9a`, conforme |
| S2, blob de `BASE` | `19e576ea3bfcdc23657e55ad30e011b30417dc43a2e25de3e9244927167b823d`, conforme |
| `concurrency-model-v0.1^{commit}` | `436141f84bf418cf7c130e614abd7ac333d8e680`, conforme |
| Diff de l'étiquette à `BASE` sur `specs/`, `MemoryModel/`, `ConcurrencyModel/` | vide, conforme |
| Huit pièces jointes | empreintes conformes au brief |
| Branche `formal/s3-hc` | n'existait pas ; créée depuis `BASE` dans le worktree `.claude/worktrees/s3-hc` |
| `lake build` de la base, à froid | succès, 374 tâches, aucun avertissement |

Aucun problème préexistant n'a été relevé dans la base. Aucun conflit entre le brief et `AGENTS.md`, `CLAUDE.md` ou `formal/DESIGN.md`. Aucun contrôle distant n'a été fait.

## 3. Méthode

**Natures.** A : verdict de la machine héritée sur un préfixe atteint. B : valeur d'un prédicat ou d'un calculateur exploratoire existant, nommé dans la docstring. C : lecture de clause, sans énoncé Lean, au §5.

**Un contexte.** `B4.obs` rend `.accepted n` ou `.stopped n v`. Toute projection de l'état final est accompagnée, dans le même énoncé, du succès de son préfixe exact.

**Plusieurs contextes.** Un état de mutex est atteint par une `EncapsulatedTrace` depuis `(m0, [], [])` sous `kMutex`. Une sonde refusée ne prolonge aucune trace. Les états `spawnCreate …` cités dans 12A et 13 sont des états internes du pas de C5 : aucune atteinte n'est affirmée pour eux. La fiche 14 emploie `B7.Wit.obs` et `finS`, sous la même règle de préfixe.

**Cause d'un refus.** Une liste de champs fautifs par structure de précondition. Un théorème d'équivalence prouve que la liste est vide exactement quand la précondition tient. « Seul » signifie que la liste a ce seul élément.

| Structure | Liste | Structure | Liste |
|---|---|---|---|
| `DerivePre` (S1 §60) | `deriveFails` | `ResetPre` (S1 §78) | `resetFails` |
| `ReleasePre` (S1 §62) | `releaseFails` | `TermPre` (C7) | `termFails` |
| `Read3Pre` (S1 §66) | `readFails` | `SpawnValPre` (C4, C5) | `spawnValFails` |
| `ExitPre` (S1 §73) | `exitFails` | `ValTransferPre` (C5) | `transferFails` |
| `IssueStatic` (S1 §77) | `issueFails` | | |

Une conjonction de préconditions n'ordonne pas ses champs : une liste donne tous les champs en échec, pas le premier.

## 4. Cibles

### `S3HC` · un contexte

#### `HC01` · S3-HC-01 · prouvé

| | |
|---|---|
| Théorème | `HC01` |
| Clauses | S1 §§63, 66 ; B2.4.2, B3.6.2 à B3.6.4 |
| A, prévu et obtenu | sans l'appel, lecture de x acceptée (3 pas) ; après l'appel (11 pas), x `Moved`, résultat `Init`, lecture `reject`, `init` seul ; nouveau `Modify` accepté (12) |
| B, par `JCtx.jstep`, `JS.join`, `JCtx.sat`, `judge` | arrivée du transfert {`pMoved`}, court-circuit {`pInit`}, jonction {`pInit`, `pMoved`}, demande `nInit` non satisfaite, graphe refusé |
| Jumeau | A : x réécrit puis lu, 13 pas. B : écriture sur la seule arête consommée, jonction {`pInit`}, demande satisfaite, graphe accepté |

#### `HC02` · S3-HC-02 · prouvé

| | |
|---|---|
| Théorèmes | `HC02`, `HC02_twin` |
| Clauses | S1 §§63, 66, 67, 70, 71 ; B2.5 à B2.8, B5.6 |
| B, par la machine de portée de l'instance de référence | filtre `onError` : journal `alloc`, `transfer 2 → 4`, `free 4` ; b `Moved` ; lecture de progression en tête, `reject`, `init` seul ; aucun pas du contexte 0 |
| Établissement du refus | issue `reject` de l'interface de référence et `readFails`, équivalente à `Read3Pre`. Le calculateur n'est pas invoqué comme preuve du refus |
| Jumeau | filtre `always` : l'action rend b `Init` ; deux tours, racines fraîches 4 puis 5 pour t ; test faux, `.brk`, contexte terminé |

#### `HC03` · S3-HC-03 · prouvé

| | |
|---|---|
| Théorème | `HC03` |
| Clauses | S1 §§62, 63, 69 |
| A, prévu et obtenu | `n3` 6 pas, `r3` 7 pas ; même table d'autorités ; a `Moved`, b et D `Init` ; les deux ordres de fin acceptés dans chaque plan (8 et 9 pas) |
| Jumeau | aucun rejet ; les deux ordres se servent de contraste |

#### `HC05` · S3-HC-05 · prouvé

| | |
|---|---|
| Théorèmes | `HC05`, `HC05_edges`, `HC05_handled` |
| Clauses | S1 §§43, 60, 62.2, 72, 73 ; B5.3.2, B5.5.1, B5.5.3 |
| A, prévu et obtenu | dans G, O3 de b accepté, O3 de a `reject` avant et après, `holderRight` seul ; après la sortie, O3 de a accepté ; remplacement `Modify` `reject` tant que a est active (`modeOK` et `exclusive`) |
| A, limite | la sortie de G demandée avec b active est acceptée et finit b |
| B, par `dueKeys`, `edgeWs`, `edgeOrder`, `desigDisc` | arête de G : retrait dû [b], 24 pas acceptés ; arête de F sur propagation : [a], 31 pas acceptés |
| B, traitement local | a encore active au retour (26 pas) ; `desigDisc` vrai, `edgeOrder` faux ; unique remplacement, 28 pas |
| Jumeau | O3 de a après la sortie de G ; `Modify` accepté après O3 de a |

#### `HC06` · S3-HC-06 · prouvé

| | |
|---|---|
| Théorème | `HC06` |
| Clauses | S1 §§66, 74, 75 ; B4.3, B6.12, B6.13 |
| A, prévu et obtenu | les deux appelés passent (8 et 10 pas), mêmes autorités, même initialisation de X ; obligations d'épingle : aucune, puis une inactive. Une épingle laissée active ne bloque pas le retour (9 pas) |
| B, par `prefixEffects` et `effOf` | même liste d'effets pour les deux corps, une lecture par le paramètre 0 ; `effOf` ne rend rien pour `pin` et `unpin`, dans tout état du parcours |
| Portée | limite de la projection : `Eff` n'a que `read`, `write`, `consume` |

#### `HC07` · S3-HC-07 · prouvé

| | |
|---|---|
| Théorèmes | `HC07`, `HC07_second_callee`, `HC07_between`, `HC07_dependency`, `HC07_kept_observation` |
| Clauses | S1 §§36, 43, 60, 62 à 64, 67, 69, 73, 76 à 78 |
| A, deux appels | premier : 19 pas, bloc 13 sur l, origine `internal` 6, détenteur D1 ; réservation 8 et paramètre 9 inactifs. Second : 31 pas, bloc 20 sur r, bloc 13 intact. Lectures, fins et O19 : 38 pas |
| A, second appelé (27 pas) | réémettre l : `fail`, conditions statiques toutes vraies, l non disponible ; O19 : `reject`, `noCover` et `noDeps` ; fin de A, lecture et écriture de l : `reject` |
| A, destination de sa propre émission | l : `dstRight` et `dstNotIn` ; r disponible : `dstNotIn` seul |
| A, appelant (19 pas) | O19 `reject`, puis accepté après la fin de D1 ; écriture du texte observé et fin de A `reject` ; écriture de la feuille de A acceptée |
| A, dépendance | 20 pas, D1 ancré sur la racine 0 de A ; second appel accepté (32) ; fin de A `reject` |
| Jumeau croisé | observation de A conservée : réservations acceptées (22), remplacement `reject` sur `modeOK` et `exclusive`, accepté après libération (24) |

#### `HC08` · S3-HC-08 · prouvé

| | |
|---|---|
| Théorèmes | `HC08`, `HC08_twins`, `HC08_earlier` |
| Clauses | S1 §§60, 62, 63, 66, 72.3, 73 ; B4.4.2, B4.6.1 à B4.6.3 |
| A, prévu et obtenu | entrée (11), mouvement de X (12), D dans la frame 2, `AnchorOrder` et `AnchorOrderHeld` vrais ; livraison (13) ; sortie `reject` avec ou sans livraison, `origins` seul |
| B, par `touchesD` | faux sur `.transfer 0 3`, vrai sur la livraison |
| Jumeaux | sans mouvement : 15 pas. Restitution avant livraison : 16. Restitution après livraison : 16, et la docstring dit que ce succès ne vaut pas admission |
| Branches antérieures | sans u : dérivation de r acceptée (8), entrée `reject`. Réservation gardée à la place de m : entrée acceptée (9), mouvement `reject` |

#### `HC09` · S3-HC-09 · prouvé

| | |
|---|---|
| Théorèmes | `HC09`, `HC09_twin` |
| Clauses | S1 §§63, 66, 67, 69, 73 ; B3.7.3, B5.1.4, B5.6.4, B6.8 |
| A, prévu et obtenu | script à trois activations : 21 pas ; sortie du client : 22 |
| B, par `dutyRun`, `retAlt`, `noAbandon` | opérations des événements égales au script ; correspondance de chaque transfert égale à celle de S1 §63.2 ; une seule localisation de δ après chaque transfert qui le porte : 8, 18, 21, 11, 16, 4 ; rien sur l'ancien receveur ; places mourantes 0 à 5 ; aucun acquittement ; `noAbandon` faux |
| Jumeau | extraction et terminateur : 31 puis 32 pas ; δ en 22 avant l'acquittement ; liste des acquittements [1] ; `noAbandon` vrai. Le rattachement de l'acquittement au pas du terminateur est un contrat fourni par le test |

#### `HC10` · S3-HC-10 · prouvé

| | |
|---|---|
| Théorème | `HC10` |
| Clauses | S1 §§62.3, 62.4, 63, 64, 69, 73.4 |
| A, prévu et obtenu | après la sortie (18), la vue a pour origine h (5) et le diagnostic est ancré sur h. O3 de h `reject` : `noActiveDesc` et `anchors` (20) ; vue libérée, `anchors` seul (21) ; diagnostic fini, `noActiveDesc` seul (21) |
| Jumeau | 23 pas ; variante de neutralité, 24 pas |

### `S3HCC` · plusieurs contextes

#### `HC04` · S3-HC-04 · prouvé

| | |
|---|---|
| Théorème | `HC04` |
| Clauses | S2 C37 à C40 ; S1 §§66, 67 ; B1.4.6 à B1.4.8 |
| A, ordres | `relaxed` / `acquire` légal ; `relaxed` / `release` illégal |
| B, par `EObs` | (1, faux) : contrat faible seulement ; (1, vrai) et (0, faux) : les deux contrats. `EObs` ignore les ordres |
| A, lecture différée | x `Uninit` : `reject`, `init` seul |
| Jumeau | x écrit puis lu, 3 pas |

#### `HC11` · S3-HC-11 · prouvé

| | |
|---|---|
| Théorèmes | `HC11`, `HC11_marks` ; atteinte : `HC11_free`, `HC11_acquired`, `HC11_released` |
| Clauses | S2 C12 à C18, C22, C48 ; S1 §§43, 62 |
| A, après `acquire` | grant 3 actif et vide, observation vraie ; C18.1 à C18.4 énoncées une à une ; `resetLock` `ok` et admis |
| A, après O3 du grant | entrée `some 3`, 3 inactif, observation fausse ; `acquire` légal, sans issue ni pas ; `resetLock` `ok` et admis |
| A, mutex libre | observation fausse |
| B, par l'instance `Toy.TI` | marques inscrites 1 puis 2 : journal 2, 1 ; inscrites 2 puis 1 : journal 1, 2 |

#### `HC12A` · S3-HC-12, ligne 12a · prouvé

| | |
|---|---|
| Théorème | `HC12A` ; atteinte : `HC12_free` |
| Clauses | S2 C5, C12, C13.5 ; S1 §63.4 ; B7.33 |
| A, prévu et obtenu | depuis `mG`, `SpawnValPre` tient et le pas est admis |
| B, par `r1mSpawnVal` et ses parties | `r1mTransfers` vrai ; `ownedLeaves` de la destination [3] ; `KeptOver` vrai ; `r1mSpawnVal` faux |
| Jumeau | depuis `m2` : pas admis, `r1mSpawnVal` vrai |

#### `HC12B` · S3-HC-12, ligne 12b · prouvé

| | |
|---|---|
| Théorèmes | `HC12B`, `HC12B_released_after`, `HC12B_released_before`, `HC12B_independent_root` |
| Clauses | S2 C5, C7 ; S1 §§60, 62, 63.4, 73.4 ; B7.33 |
| A et B, prévu et obtenu | `SpawnValPre` tient, pas admis jusqu'à `z` ; `r1mSpawnVal` vrai |
| Chaîne visible dans l'énoncé | grant 3 actif, dérivé, vide, tenu par la frame 0 ; origine 2 tenue par le slot déplacé (5) ; 1, racine de T, tenue par la destination (4) ; T dans la frame 1, seule feuille possédée ; `z.flat.ancs 3 = [2, 1]` |
| A, C7 | `reject`, `origins` seul |
| Jumeaux | O3 après cession : `TermPre` tient. O3 avant préparation : pas admis, `r1mSpawnVal` vrai, `TermPre` tient ; aucune acquisition énoncée |
| Sonde négative | dérivée vide de la racine 0 depuis `m2` : trace jusqu'à la dérivation, puis jusqu'à l'image ; `r1mSpawnVal` vrai ; chaîne [0] ; `TermPre` tient |

#### `HC13` · S3-HC-13 · prouvé

| | |
|---|---|
| Théorèmes | `HC13`, `HC13_kept_observation`, `HC13_twin` ; atteinte : `HC13_acquired`, `HC13_reach`, `HC13_recovered` |
| Clauses | S2 C4, C5, C7, C8, C16, C18, C22 ; S1 §§62, 63.1, 63.4, 72, 73.4 ; B7.33 |
| A, prévu et obtenu | `x6` atteint, grant 4 actif sur [3], tenu par la frame 1, pile de Q [2, 1] ; `SpawnValPre` tient, trace prolongée jusqu'à `x7` ; T dans la frame 3, contrôleur en 6, grant actif, deux ordres d'ancres vrais ; C7 `reject`, `origins` seul |
| B, par `ForeignOver`, `r1mTransfers`, `KeptOver`, `r1mSpawnVal` | vrai, faux, faux, faux. Le contrôle après cession dans le créateur ne détecte rien |
| Observation conservée | état atteint ; C5 `reject`, `transfers` seul ; dans l'unique transfert, `srcRight` et `noOutsideDerived` |
| Jumeau | sortie, O3 du grant, fin, `join`, `resetLock`, mouvement, puis fin du nouveau contexte exécutée comme un pas ; tous admis ; `r1mSpawnVal` vrai |

#### `HC14` · S3-HC-14 · prouvé

| | |
|---|---|
| Théorèmes | `HC14`, `HC14_twin` |
| Clauses | S1 §§60, 62.3, 62.4, 64, 66, 67, 73.4 ; S2 C4, C7, C8 ; B7.2.1 à B7.2.5, B7.35 |
| A, prévu et obtenu | après l'appel (13), D ancré sur d (3), O5 ne nommant que 5. Cession directe (14) : d tenu par la frame 3, D encore ancré sur d. Trois prolongements : écriture (15) ; O3 de d refusé, `anchors` seul ; fin (15), D réancré sur 1 |
| B, par `NoBlockingAnchor` | faux sur d avant la cession et sur l'image |
| Jumeau | réemprunt frais 8 : vrai avant cession et sur l'image, où il reste faux sur d ; suite complète, 21 pas |

#### `HC15` · S3-HC-15 · partiel

| | |
|---|---|
| Théorèmes | `HC15`, `HC15_blocked_is_stable`, `HC15_trap`, `HC15_twin` |
| Clauses | S1 §§70 à 73 ; S2 C8 par renvoi ; B5.6.2, B5.7.1, non-activation de B7.14 |
| B, 15.1, par `Toy.TI` | B a écrit sa marque 2 et attend `blocked 5`, non activée ; A seule action restante, marque absente ; aucun pas du contexte 0 ; son état de contrôle est constant sur toute suite ; il existe une suite où l'autre contexte finit, la marque 2 restant unique |
| 15.2 | renvoi à `witness_wait_class`, autre programme, non recompté |
| B, 15.3 | trap : B non conclue, A à exécuter, marque absente, aucun pas d'aucun contexte, alors que l'autre est activable |
| Jumeau | B conclut (marque 3), A écrit sa marque une fois, unité libérée, contexte terminé |
| Non raccordé | reprise de la même action, annulation de B7.16 à B7.18, signal et observation de S, livraison, cause physique du trap |

#### `HC16` · S3-HC-16 · prouvé

| | |
|---|---|
| Théorèmes | `HC16`, `HC16_twin`, `HC16_marks` ; exécutions : `HC16_run`, `HC16_twin_run` |
| Clauses | S2 C27, C30, C32, C43 à C47, C51 point 2(d) ; S1 §68 |
| A, dans les deux variantes | `EncapRun`, `Corresponds`, `EventConsistent`, et `Domain` : X (3) initialisée et `Synchronized` ; a et b observations de même origine, a active aux deux écritures ; deux O11 sans annotation ; `ConflictPair`, `¬ ExclusivePair` ; capacités et mode utilisés `Observe` ; deux événements d'écriture distincts, même plage ; complétion de Q, `join` et leur `sw` ; liste complète des arêtes `sw` |
| A, W avant J | ni `HB 4 5` ni `HB 5 4` ; `SyncOrdered` réfuté par cette paire |
| A, J avant W | `po 4 7`, `SW 7 8`, `po 8 9`, donc `HB 4 9` ; `SyncOrdered` tient, toutes les paires quantifiées étant contrôlées |
| B, par `Toy.TI` | J puis W inscrites : exécution W, J ; et inversement |

## 5. Ce qui reste en lecture de clause

Aucune déduction nouvelle : chaque ligne renvoie à la confrontation.

| Fiche | Point sans cible Lean | Confrontation |
|---|---|---|
| 01 | résumé de l'appel : `jstep` sur `.exit` éteint la projection locale, l'arrivée est calculée sur le transfert seul | §5.2 |
| 02 | `continue outer` : le programme déplace l'inscription vers un bloc explicite et ne le représente pas | §5.3 |
| 03 | rang d'occurrence de B3.5.5, calculé par aucun module de H7 | §5.2 |
| 04 | raccord des trois branches à la fermeture ; origine de la force | §5.2 |
| 05 | étiquette retrait ou remplacement d'un O3 ; §62.5 | §5.3 |
| 06 | conformité d'un corps à son interface | §5.2 |
| 07 | présomption de S1 §33 et obligation de S1 §25, au niveau du contrat ; corps de parseur, issue d'erreur, `try` ; B4-T16 garde son statut | §2 |
| 08 | survie de D exigée par B4.6.1 étape 2 ; ordre livraison puis restitution, étape 4 ; condition de résultat de S1 §73.2, partiellement représentée | §3.1 |
| 09 | `EndAdmissible` ; T2 ; preuve du vrai terminateur | §5.3 |
| 10 | autres captures ; ordre d'entrée à la fermeture consommée ; §62.5 | §3.2 |
| 11 | exclusion de la récupération du premier état (B7.21) ; raccord des marques aux opérations ; C48 sous OB-C05 | §4.2 |
| 12 | refus de 12b par B7.33 | §4.2 |
| 13 | sélection du préfixe par un programme S3 ; protocole au contrôleur déplacé, `kMutex` ne classant que la place 2 ; B7-T71 garde son statut | §4.3 |
| 14 | provenance et calendrier de la promesse ; `r1a2Site` ; jumeau par fin de D avant la cession | §3.3 |
| 15 | raccord des trois projections ; combinaison d'une fermeture et d'un `join` | §5.2, §5.3 |
| 16 | raccord de l'ordre LIFO au graphe ; `HandoffOrdered`, `LifetimeOrdered`, S1 §68.3 ; OB-C20 et OB-C24 restent ouverts | §5.3 |

12B est une divergence historique connue entre `r1mSpawnVal` et la v0.5.1, pas un défaut constaté ici : le prédicat cherche une feuille couverte et le grant est vide.

## 6. Montages, numéros et aides

**Repris sans changement de `s3-hc-preparation*.lean` et `s3-hc-temoins*.lean`** : les scripts et états de 01 (partie A), 03, 05 (partie A), 07, 08, 10, 12, 13 et 14 pour les noms partagés ; dans 14, `fresh` est seulement factorisé par le préfixe `reborrow`. Leurs numéros valent donc.

**Écrits pour cette passe** :

- 01, partie B : deux graphes de jugement, sans et avec l'écriture sur l'arête consommée.
- 02 : le programme de portée. t a pour racine 4, puis 5.
- 05, partie B : un script à deux activations avec ses plans d'arête. a vaut 6 et b vaut 12, au lieu de 2 et 5 dans la partie A.
- 06 : la réservation de X et sa fin précèdent le `Modify`. Les pas passent à 8, 10 et 9.
- 07 : la variante à dépendance, 20 pas.
- 08 : la branche à réservation gardée. C'est une mutation de l'ordre de B4.4.2, et la docstring la nomme ainsi.
- 09 : le script, ses événements et leurs correspondances.
- 11 et 12B : les états `e1` à `e3r` et leurs traces, reconstruits depuis `WitnessMutex`. Rien ne vient de `formal/s2-hc`.
- 13 : les traces et leurs étiquettes `l5`, `l6`, `lw`. Les états `y1` à `y4` des pièces jointes s'appellent ici `w1` à `w4`. Le jumeau est prolongé jusqu'à la fin exécutée du nouveau contexte.
- 15 et 16 : tout.

**Aides de test.** Les listes de champs du §3 avec leurs équivalences ; `failing`, partagée par les deux modules ; `au` et `auC`, qui lisent une autorité ; la tactique `encap`, qui prouve `EncapStep` ; la tactique `steps16` ; `pending`, qui lit les actions restantes ; `marks` et `marksRun` ; `corrAt` et `corrOK`, qui comparent une correspondance fournie à celle de S1 §63.2 ; `Domain`, qui réunit les conditions de non-vacuité de 16 pour que les deux variantes aient littéralement les mêmes. Aucune de ces définitions ne décide une admission S3. Les observations de 11 et de 12B sont écrites en ligne, sans définition nommée.

**Choix de représentation.** Les refus de C7 et de C5 sont énoncés sur `TermStep` et `SpawnValStep`. Dans 14, le refus de `B7.Wit.obs` est `refused`, précondition fausse, et non `unsupported`.

## 7. Écarts avec le §6 du brief

Aucun verdict prévu n'est démenti. Quatre précisions :

1. **05, raccord des deux arêtes.** Le brief prévoyait deux projections séparées, à défaut de raccord des états. Ici l'exécution de l'arête de F commence par celle de l'arête de G : `(top5 ++ opsA (elabEdge eF)).take 24 = inG ++ opsA (elabEdge eG)`. Ce raccord vaut par construction du plan de F. Les deux projections restent séparées, car `IEdge` ne porte qu'une activation.
2. **07, destination de sa propre émission.** Le `reject` prévu par §77.2 est obtenu dans les deux cas, pour des champs différents, tous deux issus de §77.2. Pour l, couvert par le bloc vivant, `dstRight` et `dstNotIn` échouent. Pour r, `dstNotIn` seul échoue : r isole la condition d'auto-blocage.
3. **14, création de d.** La fiche créait d par O2. `B7/Run.lean` ne distribue pas O2 : d est créé par O1, et la docstring le dit.
4. **15, stabilité.** 15.1 demandait la conservation pendant les pas de l'autre contexte. `HC15_blocked_is_stable` la donne pour toute suite partant de la coupe, ce qui contient la demande.

Aucune clause gelée ambiguë ou muette n'a été rencontrée. Aucun problème de spécification n'est relevé par cette passe.

## 8. Axiomes

Relevé par `collectAxioms` sur tous les théorèmes des deux modules, auxiliaires compris, dans un fichier hors dépôt. Plafond : `propext`, `Classical.choice`, `Quot.sound`. Aucune dépendance hors plafond.

| Déclarations | Axiomes |
|---|---|
| `S3HC.failing_nil` | `propext` |
| `S3HC` : `HC01`, `HC03`, `HC05*`, `HC06`, `HC07*`, `HC08*`, `HC09*`, `HC10`, et les six équivalences `…Fails_nil` | `propext`, `Quot.sound` |
| `S3HCC` : `HC04`, `HC11_*`, `HC12*`, `HC13*`, `HC14*`, `HC15*`, `HC16_run`, `HC16_twin_run`, `HC16_marks`, et les trois équivalences `…Fails_nil` | `propext`, `Quot.sound` |
| `S3HC.HC02`, `S3HC.HC02_twin`, `S3HCC.HC11`, `S3HCC.HC16`, `S3HCC.HC16_twin` | les trois |

Les lemmes engendrés par Lean (équations, projections de constructeurs, `congr_simp`) restent dans `propext`, `Quot.sound`.

Provenance de `Classical.choice`, toujours importée :

| Déclaration | Transporté par | Module |
|---|---|---|
| `HC02`, `HC02_twin` | `ScopeRefW.RI`, `ScopeRefW.run_facts`, et `ScopeRefW.rejected` pour `HC02` | `Ern.ControlFlow.ScopeRefWitnesses` |
| `HC11` | `acquire_classes` | `Ern.ConcurrencyModel.Outcomes` |
| `HC16`, `HC16_twin` | instances de décidabilité de `HB`, `rf`, `mo` et `EventConsistent` | `Ern.ConcurrencyModel.EventDecide` |

## 9. Vérifications

| Contrôle | Résultat |
|---|---|
| `lake build` dans `formal/`, arbre des deux commits de tests | succès, 376 tâches, aucun avertissement. Construction incrémentale sur la base construite à froid au §2 |
| Recherche de `sorry`, `admit`, `native_decide`, `axiom` | aucune ligne |
| Lignes de plus de 100 caractères, `#print`, `#eval`, `noncomputable` dans les deux modules | aucun |
| `git diff --check` contre `BASE`, après les deux commits de tests | aucun défaut |
| Mutations | 17 sur 17 fausses, par une preuve de la négation |

Chaque mutation reprend l'énoncé entier, change un seul sous-verdict et prouve la négation de la conjonction obtenue, contre les modules compilés :

| Cible | Sous-verdict muté |
|---|---|
| `HC01` | la jonction satisfait `nInit` |
| `HC02` | aucun champ fautif à la lecture de progression |
| `HC03` | ordre « t, puis U » de `r3` rejeté |
| `HC05` | O3 de a dans G échoue sur `noActiveDesc` |
| `HC06` | le corps à épingle extrait aussi une écriture |
| `HC07` | bloc 13 inactif après le second appel |
| `HC08` | sortie rejetée sur `anchors` |
| `HC09` | `noAbandon` vrai à la fin de `ignored` |
| `HC10` | vue libérée, échec sur `noActiveDesc` |
| `HC04` | (1, faux) sous le contrat fort |
| `HC11` | observation vraie après O3 du grant |
| `HC12A` | `r1mSpawnVal` vrai |
| `HC12B` | `r1mSpawnVal` faux |
| `HC13` | `KeptOver` vrai sur l'image finale |
| `HC14` | O3 de d accepté dans l'enfant |
| `HC15` | un pas du contexte 0 existe à la coupe |
| `HC16` | `SyncOrdered` tient avec W avant J |

Les contrôles `git` qui portent sur le commit de ce rapport figurent dans le compte rendu externe.

## 10. Commits

| Commit | Contenu |
|---|---|
| `9e550c35cb08610691174ffd2f041e8fa20e7765` | base, `formal/spec3-b7` |
| `651417bf069dfe0946f24c8164af8a8e047de63a` | `formal/Ern/Corpus/S3HC.lean` et son import |
| `2438b1b9db1a1dd09697fbe1534c96957216436c` | `formal/Ern/Corpus/S3HCC.lean` et son import |

Un crochet local ajoute une ligne `Entire-Checkpoint` aux messages. Aucun `push`, aucune demande de fusion, aucune étiquette.
