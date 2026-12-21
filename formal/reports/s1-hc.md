# Spec 1 · Cas adverses S1-HC-01 à S1-HC-13

Rapport du 21 décembre 2026. Passe exploratoire sur `specs/ERN_Memory_Model_Specification_v0.1.md` (S1), modules de test seulement.

## 1. Résultat

Les treize cas sont énoncés et prouvés, en quinze cibles principales. Chaque verdict obtenu est celui de la clause citée. Aucun `MISMATCH`, aucun état `partiel`, aucune cible `non énoncé`.

| Cas | Cibles | État |
|---|---|---|
| S1-HC-01 | `S1HC.HC01` | prouvé |
| S1-HC-02 | `S1HC.HC02`, `S1HCR.HC02R` | prouvé |
| S1-HC-03 | `S1HC.HC03` | prouvé |
| S1-HC-04 | `S1HC.HC04` | prouvé |
| S1-HC-05 | `S1HC.HC05` | prouvé |
| S1-HC-06 | `S1HC.HC06` | prouvé |
| S1-HC-07 | `S1HC.HC07` | prouvé |
| S1-HC-08 | `S1HC.HC08` | prouvé |
| S1-HC-09 | `S1HC.HC09` | prouvé |
| S1-HC-10 | `S1HC.HC10` | prouvé |
| S1-HC-11 | `S1HC.HC11` | prouvé |
| S1-HC-12 | `S1HCR.HC12a`, `S1HCR.HC12b` | prouvé |
| S1-HC-13 | `S1HC.HC13` | prouvé |

Bilan : 13 cas sur 13, avec 02 et 12 comptés une fois chacun.

« Prouvé » porte sur les énoncés écrits : des trajets, états, arguments et contrats de test nommés. Aucun énoncé ne quantifie sur les continuations ni sur tous les états atteignables. Les résultats de `S1HCR` valent en plus pour les placements et les obligations de test fixés dans le module.

## 2. Contrôles préalables

| Contrôle | Valeur obtenue |
|---|---|
| Branche courante au départ | `formal/spec3-b7`, `git status --porcelain` vide |
| `BASE` | `4a820ca9a164e69fc21ccc79e277181558f0543b` (`main` local) |
| S1, blob de `BASE` et fichier de travail | `12fe3f8019c4ef3367c4d1a39aff9bca3711a0f46a931d98941bd4db9fc68e9a`, conforme |
| Pièces jointes | les quatre empreintes sont conformes à celles du brief |
| `memory-model-v0.1^{commit}` | `d0c2d87a1744795c5e4ff4473eedd91352b331c6`, conforme |
| Sept modules du corpus nommés au §4 du brief | identiques entre l'étiquette et `BASE` |
| `MemoryModel/` entre l'étiquette et `BASE` | ajout de `Stability.lean` ; docstring de `WriteSharedPre` seule modifiée dans `Access/Ops.lean` |
| `Corpus/` entre l'étiquette et `BASE`, hors ces sept modules | ajout de `Stability.lean` et de cinq modules `Concurrency*.lean` |
| `lake build` de la base, à froid | succès, 120 tâches, aucun avertissement, aucune erreur |

Les écarts entre l'étiquette et `BASE` ne touchent aucune définition utilisée ici. Aucun problème préexistant relevé. Aucun contrôle distant n'a été fait.

La branche `formal/s1-hc` a été créée depuis `BASE` dans un worktree distinct, `.claude/worktrees/s1-hc`. Aucune branche de ce nom n'existait.

## 3. Méthode

**Atteignabilité.** Chaque théorème qui lit un état porte dans son énoncé l'atteignabilité de cet état par le script exact : `Run` pour 01, `RunsTo` pour le noyau et l'arène. Pour le raffinement, `Ran` et `LRan` réunissent le succès de `srun` ou `lsrun` et `Sim` ou `LSim`, sous les mêmes paramètres.

**Verdicts `ok`.** Le verdict `ok` d'un pas testé est énoncé sur la relation du pas, depuis l'état atteint. Pour 04, 05, 06, 09, 10 et 11, ces relations sont réunies dans un théorème `…_step`. Les étapes de montage et la plupart des jumeaux sont portés par `RunsTo` ou `Runs`, qui exigent que chaque étape soit `ok`.

**Cause d'un refus.** Pour chaque structure de préconditions, une proposition `…Diag` reprend un à un tous les champs, sans supposer la précondition refusée. Un champ est affirmé par défaut et nié quand son drapeau vaut `false`. Par exemple, `EndUseDiag K3 s 1 (keptDesc := false)` prouve les cinq autres champs et la négation de `keptDesc`. Un théorème `…_iff_diag` par structure prouve que celle-ci équivaut à la conjonction de ces champs.

| Structure | Champs | Diagnostic |
|---|---|---|
| `DerivePre` (§60) | 8 | `DeriveDiag` |
| `SplitPre` (§61) | 6 | `SplitDiag` |
| `ReleasePre` (§62) | 5 | `ReleaseDiag` |
| `TransferPre` (§63) | 15 | `TransferDiag` |
| `Read3Pre` (§66) | 5 | `ReadDiag` |
| `Write3Pre` (§67) | 5 | `WriteDiag` |
| `EndUsePre` (§69) | 6 | `EndUseDiag` |
| `FreePre` (§70) | 8 | `FreeDiag` |
| `AllocStatic` (§71) | 8 | `AllocDiag` |
| `ExitPre` (§73) | 5 | `ExitDiag` |
| `UnpinPre` (§75) | 4 | `UnpinDiag` |
| `ResetPre` (§78) | 4 | `ResetDiag` |

Dans les tableaux du §4, « autres champs » désigne tous les champs de la structure qui ne sont pas niés. Ils sont prouvés vrais dans le même énoncé. Plusieurs champs en défaut dans une conjonction n'imposent aucun ordre normatif.

**Contrats de test.** `contracts_ddSound` établit `DDSound` pour `Kcap`, `K0`, `K3` et `K4` ; `KT.ddSound` le fait pour `K5`.

| Contrat | Ce que le test accorde | Cas |
|---|---|---|
| `Kcap` | `Satisfiable` tant que l'état a moins de trois places | 02 |
| `K0` | rien, toute allocation satisfaisable | 05 à 11, 13 |
| `K3` | place 2 désallouable par l'autorité 7 | 03 |
| `K4` | obligations 0 et 1 acquittées, place 3 désallouable par 7 | 04 |
| `K5` (`MM23H`) | rien, toute allocation satisfaisable | 12 |

La justification de ces accords par une implémentation (§82.4, §82.6) est hors des tests.

**Contrôle négatif.** Hors dépôt, six énoncés volontairement faux ont été soumis à Lean : un diagnostic sans champ nié, un diagnostic niant le mauvais champ, un O12 déclaré `ok`, des octets écrits déclarés non initialisés, un diagnostic de lecture sans champ nié et un trajet contenant la demande en échec. Les six sont rejetés.

## 4. Cibles

### `S1HC.HC01`

| | |
|---|---|
| Parent | S1-HC-01, mort sélective à base commune |
| Théorèmes | `HC01`, `HC01_cause`, `HC01_noBytes`, `HC01_run` |
| Clauses | §9, §13, §15.1, §17 |
| Prévu | provenance 0 : `ok []` avant libération, `ub` après ; provenance 1 : `ok []` après |
| Obtenu | identique |
| Établi | les deux préfixes ; 1 vivante, base 96, taille 0 ; conditions spatiale, d'octets et d'autorité, obligations de lecture, encore vraies pour 0 après sa mort |
| Nié | vivacité de l'allocation 0, donc `CanRead` |
| Jumeau | lecture de provenance 1 au même état |
| État | prouvé |

`HC01_noBytes` prouve la vacuité de la condition d'octets à longueur nulle pour toute allocation et tout décalage.

### `S1HC.HC02`

| | |
|---|---|
| Parent | S1-HC-02, forme vide et capacité |
| Théorèmes | `HC02`, `HC02_leaf`, `HC02_fail` |
| Clauses | §58, §71 |
| Prévu | forme vide `reject` avant et après saturation ; une feuille `ok`, puis `fail` après saturation |
| Obtenu | identique ; le `reject` ne dépend pas de `Satisfiable`, vrai dans le premier état et faux dans le second |
| Établi | autres champs, dont `shapeOK` ; feuille neuve `Uninit`, racine `Modify` sans origine détenue par 1 ; `AllocStatic` pour la demande en `fail` |
| Nié | `nonempty` et `oneRoot` pour la forme vide ; `Satisfiable` pour la feuille après saturation ; tout pas `ok` de cette demande |
| Jumeau | la forme à une feuille aux mêmes états |
| État | prouvé |

### `S1HCR.HC02R`

| | |
|---|---|
| Parent | S1-HC-02, cible de raffinement |
| Théorème | `HC02R` |
| Clauses | §58, §71, §82.4 |
| Prévu | première demande réalisée par une création brute de taille 0 ; seconde demande `fail`, sans opération brute |
| Obtenu | identique |
| Établi | `Ran` avant et après la première allocation ; création brute exécutée, allocation vivante de taille 0 ; `AllocStatic` de la seconde demande ; `Repr` conservée par `r6_alloc_fail` |
| Nié | `Satisfiable` ; tout pas `ok` de la seconde demande |
| Jumeau | la première demande, sous le même contrat `Kcap` et les mêmes paramètres `π7` |
| État | prouvé |

### `S1HC.HC03`

| | |
|---|---|
| Parent | S1-HC-03, descendant vide survivant |
| Théorèmes | `HC03`, `HC03_twins`, `HC03_covering`, `HC03_after` |
| Clauses | §62, §69.2 et §70.3 (dernières phrases) |
| Prévu | O12(P) et O13(Q) `reject` avec la dérivée vide, puis avec la dérivée couvrante ; O13(Q) `reject` après O12(P) |
| Obtenu | identique |
| Établi | autres champs ; après O12(P), P utilisable et `Uninit`, Q inutilisable, sa racine inactive |
| Nié | dérivée vide : `keptDesc` seul pour les deux pas. Dérivée couvrante : `access` et `keptDesc` pour O12, `right` et `access` pour O13. Après O12 : `right` et `access` |
| Jumeaux | après O3 de la dérivée, et sans dérivée : O12 et O13 `ok` |
| État | prouvé |

Avec la dérivée couvrante, `keptDesc` tient pour O13 parce que `freeS` désactive aussi cette dérivée ; l'effet de O12 la laisse active. Les deux faits sont dans `HC03_covering`.

### `S1HC.HC04`

| | |
|---|---|
| Parent | S1-HC-04, double épingle et transfert du propriétaire |
| Théorèmes | `HC04`, `HC04_step`, `HC04_one`, `HC04_twins`, `HC04_unpin`, `HC04_pinned` |
| Clauses | §63.5, §70.4, §74, §75 |
| Prévu | O4 `ok` ; O13(Q) `reject` tant qu'une obligation reste ; second O16 `reject` ; O4 `reject` si la feuille de X est épinglée |
| Obtenu | identique |
| Établi | autres champs ; Q à Y, racine active détenue par Y, f épinglée |
| Nié | `notPinned` seul pour les trois O13 (deux obligations, 0 seule, 1 seule) et pour O4 ; `active` seul pour le second O16 |
| Jumeaux | O13 `ok` après les deux O16, dans les deux ordres ; premier O16 `ok` ; O4 sans l'épingle de X `ok` |
| État | prouvé |

### `S1HC.HC05`

| | |
|---|---|
| Parent | S1-HC-05, dépendance transportée avant restitution |
| Théorèmes | `HC05`, `HC05_step`, `HC05_after` |
| Clauses | §62.3, §62.4, §63, §64, §65, §67, §69 |
| Prévu | h passe de `D(D)` à `D(E)` et reste détenue par H ; O3(h) et l'écriture de X `reject` ; les deux `ok` après O12(E) |
| Obtenu | identique |
| Établi | autres champs ; après restitution, h inactive, absente de `D(H)`, H `Init` |
| Nié | `anchors` seul pour O3 ; `effectiveModify` et `exclusive` pour l'écriture |
| Jumeau | O12(E), O3(h), écriture de X |
| État | prouvé |

Trois choses sont à distinguer. La vue envisagée est la valeur D, conçue comme construite sur l'observation h. Sa dépendance déclarée est l'ancre posée par O5, et elle seule est dans le modèle. Sa justification externe, c'est-à-dire la réalité de la dépendance (§64.2) et le devoir de l'interface de la déclarer (§64, dernier paragraphe), n'est ni représentée ni testée. Le refus de O3 ne prouve donc pas que la dépendance était nécessaire.

### `S1HC.HC06`

| | |
|---|---|
| Parent | S1-HC-06, déplacement entre deux champs |
| Théorèmes | `HC06`, `HC06_step`, `HC06_twin`, `HC06_stored` |
| Clauses | §63.2, §63.3, §63 (effet `ok`), §65, §66.1, §67 |
| Prévu | O4 de a vers b `ok` ; lecture de b `ok`, de a `reject` ; O4 de U vers V `reject`, puis `ok` après réécriture de a |
| Obtenu | identique |
| Établi | autres champs ; a `Moved`, b `Init`, Q à U ; après le transfert entier, Q à V et sa racine détenue par V |
| Nié | `init` seul pour la lecture ; `srcInit` seul pour le transfert |
| Jumeau | `HC06_twin`, complet et sans autorité rangée |
| État | prouvé |

`HC06_stored` est la branche distincte : l'observation rangée dans b est, après le transfert, détenue par le second champ de V, présente dans ses ancres et absente de celles du premier.

### `S1HC.HC07`

| | |
|---|---|
| Parent | S1-HC-07, bloc vide actif pendant le `reset` |
| Théorèmes | `HC07`, `HC07_first`, `HC07_twin`, `HC07_issue`, `HC07_derive`, `HC07_endUse` |
| Clauses | §60, §69.2, §76, §77, §78 |
| Prévu | O19 `reject` avec le bloc couvrant, `ok` avec le bloc vide ; ensuite, émission `ok`, dérivation sur la feuille `reject`, O12 de l'arène `reject` |
| Obtenu | identique |
| Établi | autres champs ; `issued` vide après O19, bloc vide actif et détenu par 2 |
| Nié | contrat `ResetPre` : `noCover` et `noDeps`. Calcul `ResetD` : première dérivation, `modeOK` et `exclusive`. Dérivation depuis le bloc vide : `within` et `modeOK`. O12 : `keptDesc` seul |
| Jumeaux | fin de la valeur du bloc puis O19 ; dérivation de la région vide ; fin du détenteur du bloc vide puis O12 |
| État | prouvé |

Le contrat et le calcul sont diagnostiqués séparément. `HC07` traite `ResetPre` sur l'entrée existante. `HC07_first` montre que le calcul dérivé s'arrête à son premier pas, O1 de l'autorité interne, avant le contrôle de §78.3.

### `S1HC.HC08`

| | |
|---|---|
| Parent | S1-HC-08, réémission après écriture facultative |
| Théorème | `HC08` |
| Clauses | §66.1, §66.2, §69, §78, §86 |
| Prévu | sans écriture, lecture par le nouveau bloc `reject` ; avec écriture, `ok` par le nouveau bloc et `reject` par l'ancien |
| Obtenu | identique |
| Établi | autres champs, dont `init` pour l'ancien bloc ; feuille `Uninit` ou `Init` selon la branche |
| Nié | `init` seul sans écriture ; `exercisable` et `effectivePresent` pour l'ancien bloc |
| Jumeau | lecture par le nouveau bloc après écriture |
| État | prouvé |

### `S1HC.HC09`

| | |
|---|---|
| Parent | S1-HC-09, propriétaire déplacé vers une frame plus courte |
| Théorèmes | `HC09`, `HC09_step`, `HC09_return` |
| Clauses | §43, §63, §72, §73.4 |
| Prévu | O4 `ok` dans les trois montages ; O7 `reject` avec dérivée, vide ou couvrante, et `ok` sans |
| Obtenu | identique |
| Établi | autres champs ; la dérivée survivrait (`Survives`), sa chaîne d'origines est `[2]`, elle n'est l'ancre d'aucune place |
| Nié | `origins` seul ; `firstSurv` ne trouve aucune origine survivante |
| Jumeaux | sans dérivée ; retour de la locale vers P puis O7, `ok` dans les deux variantes, racine de Q détenue par P, P `Init`, dérivée active |
| État | prouvé |

### `S1HC.HC10`

| | |
|---|---|
| Parent | S1-HC-10, autorité survivante et mode de l'origine |
| Théorèmes | `HC10`, `HC10_step`, `HC10_covering`, `HC10_unstored` |
| Clauses | §43, §60, §62, §65, §66, §67, §72, §73.4 |
| Prévu | variante vide : 0 effectif en `Modify`, écriture `ok` ; variante couvrante : 0 effectif en `Observe`, lecture `ok`, écriture `reject` |
| Obtenu | identique |
| Établi | autres champs ; 2 inactive ; 4 active en `Observe`, d'origine 0, détenue par 1 et dans ses ancres |
| Nié | `effectiveModify` et `exclusive` pour l'écriture de la variante couvrante |
| Jumeaux | O3(4) par le détenteur, puis `Modify` et écriture `ok` ; sans rangement, 4 inactive et écriture `ok` dans les deux variantes |
| État | prouvé |

La conclusion porte sur la première origine survivante des chaînes testées. La chaîne `[2, 0]` de l'autorité 4 avant O7 est énoncée dans `HC10`, pour la variante vide.

### `S1HC.HC11`

| | |
|---|---|
| Parent | S1-HC-11, régions vides et recouvrement |
| Théorèmes | `HC11`, `HC11_step`, `HC11_write`, `HC11_release` |
| Clauses | §43, §61.3, §62.3, §67 |
| Prévu | `[[], [a]]`, `[[], [], [a]]`, `[[a], [b]]` `ok` ; `[[a], [a]]` `reject` ; écriture de b par p `ok`, de a `reject` ; O3(p) `reject` avec le seul enfant vide |
| Obtenu | identique |
| Établi | autres champs ; une identité neuve par région, avec son empreinte et l'origine 1 |
| Nié | `disjoint` seul pour O2 ; `effectiveModify` et `exclusive` pour l'écriture ; `noActiveDesc` seul pour O3 |
| Jumeaux | les autres listes ; les écritures de a et b après restitution de l'enfant couvrant ; O3(p) après celle de l'enfant vide |
| État | prouvé |

### `S1HCR.HC12a`

| | |
|---|---|
| Parent | S1-HC-12, référence vide à travers le `reset` |
| Théorèmes | `HC12a`, `HC12a_covering` |
| Clauses | §76, §77, §78, §82.1 à §82.3, §82.7 |
| Prévu | O19 `ok` sans opération brute ; référence inchangée ; aucun droit créé sur la feuille ; O19 `reject` avec un bloc couvrant |
| Obtenu | identique |
| Établi | `LRan` avant et après O19 ; état brut identique ; de part et d'autre, bloc 6 actif détenu par 2, ancre effective 5, adresse décodée égale à la base de son allocation vivante, provenance de chacun des 8 octets |
| Nié | dérivation sur la feuille : `within` et `modeOK`. O19 couvrant : `noCover` et `noDeps` |
| Jumeau | `HC12a` et `HC12a_covering` l'un pour l'autre |
| État | prouvé |

`reset_no_access` n'est pas utilisé : il exige la couverture d'une feuille et ne dit rien du bloc vide.

### `S1HCR.HC12b`

| | |
|---|---|
| Parent | S1-HC-12, réémission et octets |
| Théorèmes | `HC12b`, `HC12b_unwritten`, `HC12b_keeps`, `HC12b_layout` |
| Clauses | §66, §78, §82.1 à §82.3, §86 |
| Prévu | octets et provenances inchangés à la fin du premier usage, après O19 et après réémission ; lecture par le nouveau bloc `ok` si la feuille a été écrite, `reject` sinon |
| Obtenu | identique |
| Établi | `LRan` aux trois points des deux branches ; longueur 8, allocation distincte de celles de 0, 1, 2 et 3. Branche écrite : `Init`, octets `wv 5` sans provenance, lecture brute `ok` rendant ces octets. Branche non écrite : `Uninit`, 8 octets non initialisés |
| Nié | `exercisable` et `effectivePresent` pour l'ancien bloc ; `init` seul pour le nouveau bloc sans écriture |
| Jumeau | lecture par le nouveau bloc ; la branche écrite pour la branche non écrite |
| État | prouvé |

`HC12b_keeps` applique `issue_keeps_bytes` à la région `[5]` dans les deux branches. Aucun verdict de lecture brute n'est déduit du refus de la branche non écrite.

### `S1HC.HC13`

| | |
|---|---|
| Parent | S1-HC-13, cycle de propriété indirect |
| Théorème | `HC13` |
| Clauses | §63.8, §63.9 |
| Prévu | O4 de X vers Q2 `reject` par §63.9 seul ; O4 de X vers Z `ok` |
| Obtenu | identique |
| Établi | `TransferPre637` (§63.1 à §63.7), `NoLocalSelfLock` (§63.8) ; Q2 utilisable avant le pas |
| Nié | `(transferEff s 1 4).Usable 4` |
| Jumeau | O4 de X vers Z au même état |
| État | prouvé |

L'état `transferEff s 1 4` sert au contrôle de §63.9. Il n'est pas compté comme atteint. Le cycle direct reste dans `MM3H.H13`.

## 5. Renumérotations et choix de représentation

Les places et autorités suivent les scripts joints ou les montages du brief, sauf les points suivants.

- **04, feuille de X épinglée.** Le montage complet `p4` est repris, avec une troisième épingle sur X (obligation 2), au lieu du script court. Le jumeau est ainsi la même suite sans cette seule épingle.
- **04, second O16.** Il est testé sur l'obligation 0, après O4.
- **06, branche avec autorité rangée.** L'observation porte sur la place 0 et reçoit l'identité 4.
- **08 et 12b.** Ancien bloc 5, enregistrement du `reset` 6, nouveau bloc 7.
- **09.** Le paramètre passé à l'appelé est l'autorité 4 avec dérivée, 3 sans dérivée.
- **11.** Structure 0, feuilles a = 1 et b = 2, parent p = autorité 1.
- **12a.** Identités du brief : bloc 6, autorité interne 5, feuille 6, destination 2. `π5` est fixé sur les places de `l5`, égales à celles du trajet utilisé ; cette égalité est prouvée dans `HC12a`.
- **12b.** Un seul `π8` pour les deux variantes ; l'égalité de leurs places finales est prouvée dans `HC12b_layout`.

Les propositions `…Diag`, `Ran` et `LRan` sont des définitions de test. Aucune définition n'est ajoutée au modèle.

## 6. Écarts avec le brief et problèmes de texte

Aucun écart de verdict ni de diagnostic avec le §6 du brief. Le brief laissait ouverts les champs en défaut du premier pas de `ResetD` dans 07 : ce sont `modeOK` (§60.2) et `exclusive` (§60.3).

Aucune clause ambiguë, contradictoire ou muette n'a arrêté un cas. Aucun conflit relevé entre le brief et `AGENTS.md`, `CLAUDE.md` ou `formal/DESIGN.md`. La limite d'axiomes du brief est plus stricte que celle d'`AGENTS.md`, et elle est respectée.

## 7. Non couvert

- Clauses que le modèle ne représente pas, d'après ses propres notes : réalité d'une dépendance déclarée (§64.2), contrats d'abstraction de §62.5, clause de résultat de §73.2, contrats de type et de stockage de §66.3 et §67.3, clauses d'abstraction de §78.1 et §78.3.
- Justification des contrats de test par une implémentation (§82.4, §82.6).
- Continuations au-delà des scripts nommés, en particulier après O12(P) dans 03 et pour le bloc vide après O19 dans 07 et 12a.
- Placements, tailles, encodages et obligations de lecture autres que ceux de `piOf`, `obR` et `obW`. L'adresse 88 observée dans 12a est propre à ce placement.
- Contenu typé des octets relus et concurrence.

## 8. Passages de S1 concernés et fichiers modifiés

| Partie testée | Passages |
|---|---|
| Machine mémoire | §9, §13, §15.1, §17 |
| Origines et mode effectif | §43 |
| Issues | §58 |
| Opérations du noyau | §60 à §67, §69 à §75 |
| Arène | §76, §77, §78 |
| Raffinement | §82.1 à §82.4, §82.7, §86 |

Aucune règle nouvelle n'est formalisée : ces passages l'étaient déjà dans le modèle, et les cas les exercent.

Fichiers : `formal/Ern/Corpus/S1HC.lean` et `formal/Ern/Corpus/S1HCR.lean` ajoutés, leurs deux imports dans `formal/Ern.lean`, et ce rapport.

## 9. Contrôles avant le commit du rapport

| Contrôle | Résultat |
|---|---|
| `lake build` dans `formal/` | succès, 122 tâches, aucun avertissement |
| `grep` d'`AGENTS.md` | aucune sortie |
| Lignes de plus de 100 caractères dans les deux modules | aucune |
| Théorèmes nouveaux | 65 écrits (56 dans `S1HC`, 9 dans `S1HCR`) et 11 constantes engendrées par Lean (7 pour les instances de `Kcap`, 4 pour la preuve de `HC09_step`) |
| `#print axioms` | 76 sorties pour 76 constantes, aucune dépendance hors `propext` et `Quot.sound` |

| Commit | Identifiant |
|---|---|
| Base | `4a820ca9a164e69fc21ccc79e277181558f0543b` |
| Cas 01 à 11 et 13 | `fc93eae3506b1504e5d5d9389b17b40a5b5f3432` |
| Raffinement de 02 et 12 | `64e5e9010bd9ed4f0e5061d35ee20b341ecf19c2` |

## Annexe · Axiomes par théorème

**Aucun axiome** : `S1HC.HC01_noBytes`, `S1HC.contracts_ddSound` et les 7 constantes internes `S1HC.inst…Kcap._proof_1`.

**`propext` seul** : les 2 constantes internes `S1HC.HC09_step._simp_1_1` et `S1HC.HC09_step._simp_1_2`.

**`propext` et `Quot.sound`**, dans `S1HC` :

- `HC01`, `HC01_cause`, `HC01_run`
- `HC02`, `HC02_fail`, `HC02_leaf`
- `HC03`, `HC03_after`, `HC03_covering`, `HC03_twins`
- `HC04`, `HC04_one`, `HC04_pinned`, `HC04_step`, `HC04_twins`, `HC04_unpin`
- `HC05`, `HC05_after`, `HC05_step`
- `HC06`, `HC06_step`, `HC06_stored`, `HC06_twin`
- `HC07`, `HC07_derive`, `HC07_endUse`, `HC07_first`, `HC07_issue`, `HC07_twin`
- `HC08`
- `HC09`, `HC09_return`, `HC09_step`
- `HC10`, `HC10_covering`, `HC10_step`, `HC10_unstored`
- `HC11`, `HC11_release`, `HC11_step`, `HC11_write`
- `HC13`
- `allocStatic_iff_diag`, `derivePre_iff_diag`, `endUsePre_iff_diag`, `exitPre_iff_diag`, `freePre_iff_diag`, `read3Pre_iff_diag`, `releasePre_iff_diag`, `resetPre_iff_diag`, `splitPre_iff_diag`, `transferPre_iff_diag`, `unpinPre_iff_diag`, `write3Pre_iff_diag`
- constantes engendrées `Ern.Corpus.RunsTo.congr_simp` et `Ern.Corpus.final.congr_simp`

**`propext` et `Quot.sound`**, dans `S1HCR` :

- `HC02R`, `HC12a`, `HC12a_covering`, `HC12b`, `HC12b_keeps`, `HC12b_layout`, `HC12b_unwritten`, `ran`, `lran`
