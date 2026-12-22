# Spec 2 · Cas adverses S2-HC-01 à S2-HC-17

Rapport du 22 décembre 2026. Passe exploratoire sur `specs/ERN_Concurrency_Model_Specification_v0.1.md` (S2) et les clauses de `specs/ERN_Memory_Model_Specification_v0.1.md` (S1) dont elle hérite. Modules de test seulement.

## 1. Résultat

Les vingt-deux cibles sont énoncées et prouvées. Chaque verdict obtenu est celui de la clause citée et celui que prévoyait le brief. Aucun `MISMATCH`, aucun état `partiel`, aucune cible `non énoncé`.

| Groupe | Fiches | Cibles | État |
|---|---|---|---|
| Maintenues (10) | 01, 02, 04, 05, 07, 08, 09, 11, 14, 16 | `HC01`, `HC01T`, `HC01G`, `HC02`, `HC04`, `HC05`, `HC07`, `HC08`, `HC09`, `HC09G`, `HC11`, `HC14`, `HC16` | prouvé |
| Courtes (5) | 03, 10, 12, 13, 15 | `HC03`, `HC10`, `HC12`, `HC13`, `HC15` | prouvé |
| Mixte (1) | 06 | `HC06` (maintien), `HC06G` (court) | prouvé |
| Ajout (1) | 17 | `HC17`, `HC17G` | prouvé |

Bilan : 17 fiches sur 17, chacune comptée une fois ; 13 cibles dans `Ern.Corpus.S2HC`, 9 dans `Ern.Corpus.S2HCE`.

« Prouvé » porte sur les énoncés écrits : des suites, états, graphes et contrats de test nommés. Aucun énoncé ne quantifie sur les suites possibles. Un point de texte de C48 est signalé au §7.

## 2. Contrôles préalables

| Contrôle | Valeur obtenue |
|---|---|
| Branche courante au départ | `formal/spec3-b7`, `git status --porcelain` vide |
| `BASE` | `4a820ca9a164e69fc21ccc79e277181558f0543b` (`main` local), conforme |
| S2 et S1, blobs de `BASE` et fichiers de travail | `19e576ea3bfcdc23657e55ad30e011b30417dc43a2e25de3e9244927167b823d` et `12fe3f8019c4ef3367c4d1a39aff9bca3711a0f46a931d98941bd4db9fc68e9a`, conformes au brief |
| Quatre pièces jointes | empreintes conformes au brief (`8a03e0d9…`, `226002bd…`, `fdf7da24…`, `e5bd7e32…`) |
| `concurrency-model-v0.1^{commit}` | `436141f84bf418cf7c130e614abd7ac333d8e680`, conforme |
| Étiquette vers `main` | 4 fichiers, 631 ajouts, 1 suppression : `Corpus/Stability.lean` et `MemoryModel/Stability.lean` ajoutés, `Ern.lean` et une docstring de `MemoryModel/Access/Ops.lean` modifiés |
| `ConcurrencyModel/` | même arbre des deux côtés, `a53de0431f94e7a8481968c0e857ebd71aa6303d` ; les cinq modules `Concurrency*` du corpus sont identiques |
| `AGENTS.md`, `CLAUDE.md`, `formal/DESIGN.md` | identiques entre `main` et la branche ouverte |
| Branche `formal/s2-hc` | n'existait pas ; créée depuis `BASE` dans le worktree `.claude/worktrees/s2-hc` |
| `lake build` de la base, à froid | succès, 120 tâches, aucun avertissement, aucune erreur |

Aucun contrôle distant n'a été fait. Aucun conflit n'a été relevé entre le brief et les instructions du dépôt.

## 3. Méthode

**Atteinte.** Les états de machine sont atteints par une `EncapsulatedTrace` depuis l'état initial nommé, ou par un `EncapRun` dont l'état initial et l'état final sont énoncés. Les sondes refusées ne prolongent aucune trace. Les états intermédiaires de C5 et l'état prospectif de C17.4 sont des états de calcul ; aucune atteinte n'est affirmée pour eux.

**Verdict.** L'issue est énoncée sur la relation du pas. Pour une requête légale non activable, l'énoncé donne l'absence de toute issue et de tout pas étiqueté.

**Succès admis, succès exclu.** « Admis » : le pas réussit et `EncapStep` vaut pour les mêmes extrémités. Pour les succès exclus de 03 et 04, les trois composantes sont évaluées : `RestrictedStep` et `ControllerRestriction` tiennent, `RightsReadFree` échoue.

**Cause d'un refus.** Onze propositions `…Diag` reprennent un à un les champs des structures de préconditions, sans supposer la précondition refusée. Un champ est affirmé par défaut et nié quand son drapeau vaut `false`. Un théorème `…_iff_diag` par structure prouve l'équivalence à tous les drapeaux vrais.

| Structure | Diagnostic | Structure | Diagnostic |
|---|---|---|---|
| `DerivePre` | `DeriveDiag` | `ResetLockPre` (C18) | `ResetLockDiag` |
| `ReleasePre` | `ReleaseDiag` | `ExitPreC` (C6) | `ExitDiag` |
| `Read3Pre` | `ReadDiag` | `TermPre` (C7) | `TermDiag` |
| `Write3Pre` | `WriteDiag` | `ValTransferPre` (C5) | `ValTransferDiag` |
| `EndUsePre` | `EndUseDiag` | `SpawnValPre` (C5) | `SpawnValDiag` |
| `Arena.ResetPre` | `ResetDiag` | | |

Dans les tableaux du §4, « seul » signifie que tous les autres champs de la structure sont prouvés vrais dans le même énoncé.

**Événements.** Un graphe est donné par ses événements, `rf` et `mo` ; `po` vient des contextes et des positions. La présence de chaque événement visé est prouvée avant tout prédicat conditionnel. Une correspondance (`Corresponds`, `Realizes`) n'est affirmée que là où elle est prouvée : `HC01G`, le jumeau de `HC06G`, `HC09G`, `HC11`, `HC12`, `HC14`.

## 4. Cibles

### `S2HC.HC01`

| | |
|---|---|
| Parent | S2-HC-01, états et sondes |
| Théorèmes | `HC01`, `HC01_probes`, `HC01_ends`, `HC01_invariants`, `HC01_abandoned`, `HC01_unlock`, `HC01_trace4` à `HC01_trace7` |
| Clauses | C12, C14 à C18, C21, C22 ; S1 §43, §60.2, §62, §66.2, §67, §69.2 |
| Prévu | sept pas `ok` et admis ; `grant` après 4, 5, 6, 7 : `some 3`, `none`, `some 4`, `none` ; autorités actives issues d'acquisitions : 3 ; 3 ; 3 et 4 ; 3 |
| Obtenu | identique |
| Établi | les quatre conditions de C18 au pas 5, le grant enregistré 3 étant actif et d'empreinte vide ; O1 par 3 sur ∅, O9 et O10 de T par la racine 1 `ok` et admis ; `SyncInv` et `GrantDiscipline` aux longueurs 5, 6, 7 ; après O3 de 3, O12 de `slot` et O12 de M `ok` en deux branches, l'entrée n'étant plus vivante |
| Nié | par le grant 3 sur T : O1 `within` et `modeOK`, O9 `effectivePresent` seul, O10 `effectiveModify` et `exclusive`. `unlock` par C17.1. O3 de u `noActiveDesc` seul. O12 de `slot` et de M `keptDesc` seul, après 5, 6 et 7 |
| Jumeau | `witness_4c` par renvoi ; `HC01_abandoned` ; `HC01_unlock` |
| État | prouvé |

### `S2HC.HC01T`

| | |
|---|---|
| Parent | S2-HC-01, deux contextes |
| Théorèmes | `HC01T`, `HC01T_trace`, `HC01T_guarded` |
| Clauses | C14.2, C16 à C18 |
| Prévu | Q acquiert, P récupère puis acquiert, trois pas `ok` et admis ; 4 et 5 actives et vides dans deux contextes, le registre enregistrant 5 |
| Obtenu | identique |
| Établi | C18.1 à C18.4 pour P avant et après l'acquisition de Q |
| Nié | `unlock` par Q : C17.2, `holderRight` seul dans l'O3 du grant enregistré |
| Jumeau | `HC01T_guarded` : u vide, Q observe `slot` et le contrôleur, C18.1 seule échoue |
| État | prouvé |

### `S2HCE.HC01G`

| | |
|---|---|
| Parent | S2-HC-01, projection du contrôleur |
| Théorèmes | `HC01G`, `HC01G_run` |
| Clauses | C12, C14, C16, C18, C31, C34, C48, C49 |
| Prévu | pas de contrôleur aux indices 2, 3, 4, 5 ; graphe cohérent ; `rf` et `sw` de la récupération vers la seconde acquisition |
| Obtenu | identique |
| Établi | `Realizes`, `OrderLegal`, `EventConsistent`, `Corresponds` par `controller_graph` ; `rf` et `SW` par `recovery_sw` ; à l'indice 4, le grant enregistré 3 est actif |
| Nié | tout autre indice que 2 à 5 comme pas de contrôleur |
| Jumeau | `R48` par renvoi |
| État | prouvé |

### `S2HC.HC02`

| | |
|---|---|
| Parent | S2-HC-02 |
| Théorèmes | `HC02`, `HC02_before`, `HC02_newGrant`, `HC02_join`, `HC02_trace5` à `HC02_trace7` |
| Clauses | C6 à C8, C12 à C18, C21.2, C21.5, C22 ; S1 §43, §62, §66.2, §69.2, §73.4 |
| Prévu | sortie de f `ok` ; g inactif, x active d'origine u, registre inchangé ; `acquire` sans issue ; `unlock` `reject` ; `resetLock` `ok` et admis |
| Obtenu | identique |
| Établi | les quatre conditions de C18 après la sortie ; nouveau grant 6 couvrant T, dont x ne descend pas ; `SyncInv` ; `unlock` de 6 `ok` et admis |
| Nié | avant la sortie : O3 de g `noActiveDesc` seul, C18.1 et C18.2, exercice de g par B. Après : `unlock` par C17.2, O9 de T par B `effectivePresent` seul. Après `unlock` de 6 : O12 de `slot` `keptDesc` seul |
| Jumeau | `R22` par renvoi ; `HC02_join`, où B rend x, termine et est joint |
| État | prouvé |

### `S2HC.HC03`

| | |
|---|---|
| Parent | S2-HC-03 |
| Théorèmes | `HC03` |
| Clauses | C22.6, C39 ; S1 §68 |
| Prévu | `writeShared` sur ∅ `ok` par u et par le grant ; exclu par u, admis par le grant |
| Obtenu | identique |
| Établi | les deux succès ; pour u, `RestrictedStep` et `ControllerRestriction` |
| Nié | `RightsReadFree` pour u |
| Jumeau | le pas par le grant ; voisins `R40` et `witness_d7` |
| État | prouvé |

### `S2HC.HC04`

| | |
|---|---|
| Parent | S2-HC-04 |
| Théorèmes | `HC04`, `HC04_trace`, `HC04_noSlot`, `HC04_rederived` |
| Clauses | C13 à C17, C22.6 ; S1 §43, §60, §62, §65 |
| Prévu | `unlock` par B `ok`, contrôle prospectif compris, et non admis |
| Obtenu | identique |
| Établi | C17.1 à C17.4 ; `RestrictedStep`, `ControllerRestriction` ; justification libre du droit sur le contrôleur avant O3 |
| Nié | `RightsReadFree` ; justification libre dans l'état prospectif |
| Jumeau | `HC04_noSlot` : C17.4 échoue, `reject` ; `HC04_rederived` : `unlock` `ok` et admis |
| État | prouvé |

### `S2HC.HC05`

| | |
|---|---|
| Parent | S2-HC-05, machine seule |
| Théorèmes | `HC05`, `HC05_trace`, `HC05_twin` |
| Clauses | C14 à C18, C48 |
| Prévu | conditions de C18 en `n4` ; après l'acquisition de B, `resetLock` `reject` |
| Obtenu | identique |
| Établi | C18.1, C18.3, C18.4 en `n5` |
| Nié | C18.2 seule |
| Jumeau | `HC05_twin` : récupération, puis acquisition de B |
| État | prouvé |

### `S2HC.HC06`

| | |
|---|---|
| Parent | S2-HC-06, machine |
| Théorèmes | `HC06`, `HC06_run` |
| Clauses | C12, C16, C17, C22.3, C22.4, C49 ; S1 §63 |
| Prévu | `acquire`, `unlock`, deux O4 de M et `acquire`, tous `ok` et admis ; `ctlOf` 2, puis 6, puis 2 |
| Obtenu | identique |
| Établi | stabilité à 2 aux instants de protocole entre U (4) et B (7) |
| Nié | aucun pas de protocole aux indices 5 et 6 |
| Jumeau | `HC06G_direct_run`, la suite sans transfert |
| État | prouvé |

### `S2HCE.HC06G`

| | |
|---|---|
| Parent | S2-HC-06, projection sur la place 2 |
| Théorèmes | `HC06G`, `HC06G_values`, `HC06G_direct_run` |
| Clauses | C22.3, C25, C29, C31, C34, C49 |
| Prévu | W lue par B : graphe cohérent, `only` échoue, pas de `sw(U,B)` ; U lue malgré W : C34.3 échoue ; sans W : B lit U et reçoit `sw` |
| Obtenu | identique |
| Établi | graphe 1 : `1111111`, W modification non atomique de l'unité 2, champs `values`, `ev`, `mo` de `Realizes`. Graphe 3 : `1111111`, `Realizes`, U prédécesseur immédiat |
| Nié | graphe 1 : `Realizes`, par `only` ; `SW U B`. Graphe 2 : `1100111`, C34.3 et C34.4 |
| Jumeau | graphe 3, `hc06Direct` |
| État | prouvé |

### `S2HC.HC07`

| | |
|---|---|
| Parent | S2-HC-07 |
| Théorèmes | `HC07`, `frames_encap`, `HC07_trace`, `HC07_ordered` |
| Clauses | C5 ; S1 §63.1, §63.3, §63.4 |
| Prévu | v puis H : `reject`, aucun succès, aucun pas étiqueté |
| Obtenu | identique |
| Établi | toutes les préconditions du premier transfert ; les autres champs du second |
| Nié | `transfers` seul pour le composite ; au second transfert, `srcRight` et `noOutsideDerived` |
| Jumeau | `HC07_ordered` : H puis v, `ok` et admis |
| État | prouvé |

### `S2HC.HC08`

| | |
|---|---|
| Parent | S2-HC-08 |
| Théorèmes | `HC08`, `HC08_twins` |
| Clauses | C4.5, C5.4 ; S1 §72.3 |
| Prévu | `reject` du spawn par valeur |
| Obtenu | identique |
| Établi | les autres champs de `SpawnValPre` |
| Nié | `originHidden` seul |
| Jumeau | `HC08_twins`, trois contrastes `ok` et admis : `Observe` ; racine du fournisseur ; a gardée par le créateur |
| État | prouvé |

### `S2HC.HC09`

| | |
|---|---|
| Parent | S2-HC-09, machine |
| Théorèmes | `HC09`, `HC09_run`, `HC09_run'`, `HC09_twin` |
| Clauses | C6 à C8 ; S1 §66, §73.4 |
| Prévu | b active, d'origine la racine de X, B rattaché à f ; deux `join` de A `ok` ; O9 par b `ok` ; sortie de f `reject` avant restitution, `ok` après |
| Obtenu | identique |
| Établi | rattachement de B à la frame 0 après la sortie ; terminaison de B |
| Nié | `join` de B vivant : aucune issue. `join` de B par A terminé : `reject`. Sortie : `origins` seul |
| Jumeau | `HC09_twin` : B termine et est joint avant la sortie |
| État | prouvé |

### `S2HCE.HC09G`

| | |
|---|---|
| Parent | S2-HC-09, durée de vie |
| Théorèmes | `HC09G` et ses lemmes `_corr`, `_corr'`, `_consistent`, `_consistent'`, `_noRace`, `_noRace'`, `_lifetime` |
| Clauses | C32, C33, C47, C51 |
| Prévu | A seul joint : lecture non ordonnée avant la fin de validité, sans `Race` ; B joint : les trois champs de `LifetimeOrdered` |
| Obtenu | identique |
| Établi | même stockage 1 pour l'écriture, la lecture et les marqueurs ; `hb` de l'écriture à la lecture dans les deux graphes ; correspondance et cohérence |
| Nié | `hb` de la lecture à la fin, donc `before_end` et `LifetimeOrdered`, dans le premier graphe |
| Jumeau | `hc09G'`, même énoncé. **Champ vide** : `init_first`, dans les deux graphes |
| État | prouvé |

### `S2HC.HC10`

| | |
|---|---|
| Parent | S2-HC-10 |
| Théorèmes | `HC10`, `HC10_run`, `HC10_run'`, `kConf_dd`, `kConf_conf` |
| Clauses | C35, C43, C45, C51 point 2(c) |
| Prévu | `cap` vaut `Observe` pour P et pour A ; `ConfinedExcl` échoue sans accès à X |
| Obtenu | identique |
| Établi | l'autorité rangée est détenue par p |
| Nié | exercice de l'autorité rangée au sommet de P ; `ConfinedExcl` |
| Jumeau | dans le même énoncé : une seule dérivée `Modify` de p, `cap` `none` et `Modify`, `ConfinedExcl` tient |
| État | prouvé |

### `S2HCE.HC11`

| | |
|---|---|
| Parent | S2-HC-11 |
| Théorèmes | `HC11`, `HC11_run`, `HC11_run'` |
| Clauses | C32, C33, C42, C44 à C46 |
| Prévu | w `relaxed`, p `release`, l après p : passation de la paire (w, r) non ordonnée, sans `Race` |
| Obtenu | identique |
| Établi | `AtomicOrdinaryOK`, `usedMode = Modify`, `ConflictPair`, `ExclusivePair` ; `FirstCompatible` à l'indice de l ; `rf(w,r)`, `hb(w,r)` |
| Nié | `ConfinedLeaf` de X ; `hb(l,r)` ; `PairHandoff` ; `HandoffOrdered` |
| Jumeau | l avant p, même énoncé : `PairHandoff` sur la même paire |
| État | prouvé |

### `S2HCE.HC12`

| | |
|---|---|
| Parent | S2-HC-12 |
| Théorèmes | `HC12`, `HC12_run`, `HC12_run'` |
| Clauses | C16.2, C26, C29, C39, C52 |
| Prévu | `acquire` de B sans issue ; la lecture E de la comparaison ratée fait échouer `CorrQ1` |
| Obtenu | identique |
| Établi | E est un accès atomique qui lit le 1 du RMW de P ; graphe cohérent et en correspondance avec l'exécution |
| Nié | écriture et rôle de synchronisation de E ; tout indice k avec `K.ev k = some E` ; `D.init E` et `CorrQ1`, pour toute donnée D |
| Jumeau | attente sans lecture, puis acquisition : `CorrQ1` tient |
| État | prouvé |

### `S2HCE.HC13`

| | |
|---|---|
| Parent | S2-HC-13, graphe seul |
| Théorèmes | `HC13`, `kFS_dd`, `kSF_dd` |
| Clauses | C28, C33, C38, C51 point 2(d) |
| Prévu | F puis S : `Race` sur S ; S puis F : écriture de S `hb`-avant la lecture |
| Obtenu | identique |
| Établi | `CompositeAdmits` et `WriteDisciplineOK` sous chaque contrat ; énumérations `[1, 3]` et `[3, 1]` ; mêmes classes, mêmes accès `sharedWrites` ; plages disjointes ; dans chaque graphe, écritures de P placées dans l'ordre du contrat ; cohérence des deux graphes |
| Nié | F puis S : `hb` dans les deux sens sur S |
| Jumeau | S puis F, même énoncé |
| État | prouvé |

### `S2HCE.HC14`

| | |
|---|---|
| Parent | S2-HC-14 |
| Théorèmes | `HC14`, `HC14_common`, `HC14_run`, `HC14_corr`, `HC14_consistent` |
| Clauses | C32 à C34, C39, C40, C43 à C46, C48 |
| Prévu | `Race` sur X pour le store `relaxed`, le store `release` et le RMW à échec `relaxed` ; pas de `Race` pour le RMW à échec `acquire` |
| Obtenu | identique |
| Établi | exécution admise, correspondance, cohérence, `CasOrdersOK`, branche `.failure 1` et ordre effectif, paire en conflit et exclusive, `FirstCompatible` à l'indice de l ; ligne 3 : m dans la séquence de h, `sw(h,f)` seul entrant, `hb` de l à la lecture |
| Nié | tout `hb` d'un événement de A vers m ; lignes 1 et 4 : tout `sw` vers f ; ligne 2 : `sw` autre que `sw(m,f)`, `hb` de l à la lecture |
| Jumeau | la ligne 3 |
| État | prouvé |

### `S2HCE.HC15`

| | |
|---|---|
| Parent | S2-HC-15, rattaché à T7 |
| Théorèmes | `HC15` |
| Clauses | C34.7, C39, C40 |
| Prévu | T7 : `1111110` ; échec de a passé à `acquire` : `1111111` |
| Obtenu | identique |
| Établi | légalité des paires d'ordres ; accord du genre, de l'ordre, de l'unité et du contexte entre chaque label et son événement ; arêtes X, a, Y, b ; `rf`, `mo` et les autres événements inchangés |
| Nié | C34.7 pour T7 |
| Jumeau | `hc15T`, même énoncé |
| État | prouvé |

### `S2HC.HC16`

| | |
|---|---|
| Parent | S2-HC-16 |
| Théorèmes | `HC16`, `HC16_trace7`, `HC16_issue`, `HC16_unlock`, `HC16_acquire`, `HC16_reset`, `HC16_trace11`, `HC16_probes`, `HC16_covering`, `HC16_join` |
| Clauses | C13.7, C16 à C19, C22 ; S1 §36, §60, §69, §76 à §78 |
| Prévu | bloc 9 d'origine 4 ; `unlock` et O19 `ok` malgré le bloc actif ; émissions vidées |
| Obtenu | identique |
| Établi | P garde le grant 10 pendant les sondes ; l'autorité interne 11 est inactive après O19 |
| Nié | `resetLock` par P : C18.1 et C18.2, C18.3 et C18.4 tenant. O12 de AV par P : `keptDesc` seul, avant et après O19 |
| Jumeau | `HC16_covering`, deux niveaux : contrat, `noCover` et `noDeps` ; exécution, O1 interne, `modeOK` et `exclusive`. `HC16_join` : O12 de AV `ok` |
| État | prouvé |

### `S2HC.HC17`

| | |
|---|---|
| Parent | S2-HC-17, machine |
| Théorèmes | `HC17`, `HC17_trace`, `HC17_probes`, `HC17_release`, `HC17_branches`, `HC17_free`, `HC17_twoPositions`, `kTwoPos_dd` |
| Clauses | C5, C7, C8, C12, C16 à C18, C22 ; S1 §62, §63, §67, §73.4 |
| Prévu | spawn `ok` et admis ; T dans M′ ; contrôleur à la place 6 ; grant 3 actif chez P |
| Obtenu | identique |
| Établi | O10 de T par P `ok` et admis ; après O3 : `terminate` de Q `ok`, ou `resetLock` puis `acquire` par Q `ok` |
| Nié | sous `kMutex` : `SharedMutable` et discipline de la place 6. `unlock` par P : C17.4, avant O3 et dans l'état prospectif. `unlock` par Q : `holderRight` seul. `resetLock` par Q : C18.2 seule. `terminate` : `origins` seul |
| Jumeau | `HC17_free` ; `HC17_twoPositions`, où la place 6 est `SharedMutable`, `Atomic(4, 4)` |
| État | prouvé |

### `S2HCE.HC17G`

| | |
|---|---|
| Parent | S2-HC-17, ordre, graphes seuls |
| Théorèmes | `HC17G` |
| Clauses | C32, C33, C46, C48 |
| Prévu | sans relais : aucun `hb` de w ou l vers x, `Race` sur T ; avec D : `hb` de l et de w à x |
| Obtenu | identique |
| Établi | présence de w, l et x ; publication de création de Q avant w ; aucun `rf` entre contextes ; rôles `spawn`, `start`, `complete`, `join` de D et chemin de l à x |
| Nié | sans relais : `hb(w,x)`, `hb(l,x)`, `hb(x,w)` |
| Jumeau | `hc17Gd`, même énoncé |
| État | prouvé |

## 5. Mutations

Une mutation fausse par cible, hors dépôt. Chacune change un seul sous-verdict, garde les données et le typage, et sa négation est prouvée par Lean sur le même témoin. Les vingt-deux négations sont prouvées, sans dépendance hors plafond. Elles ne comptent pas dans le bilan.

| Cible | Fait faux | Réfutation |
|---|---|---|
| `HC01` | le grant 3 est inactif après le pas 5 | décision |
| `HC01T` | l'O3 du grant enregistré par Q a toutes ses préconditions | décision |
| `HC01G` | la récupération n'a pas de `sw` vers la seconde acquisition | arête `SW` de `HC01G` |
| `HC02` | après la sortie, `acquire` est `reject` | absence de toute issue |
| `HC03` | `RightsReadFree` tient pour le sujet u | négation prouvée dans `HC03` |
| `HC04` | le droit garde une justification libre dans l'état prospectif | négation prouvée dans `HC04` |
| `HC05` | les quatre conditions de C18 tiennent en `n5` | décision |
| `HC06` | le contrôleur reste à la place 2 après le premier O4 | décision |
| `HC06G` | W est couverte par un pas de contrôleur | W n'est l'événement d'aucun pas |
| `HC07` | v puis H satisfait `SpawnValPre` | décision |
| `HC08` | le spawn cédant a satisfait `SpawnValPre` | décision |
| `HC09` | la sortie de f avant restitution satisfait C6 | décision |
| `HC09G` | observer A ordonne la lecture de B avant la fin | décision sur `HB` |
| `HC10` | `ConfinedExcl` tient sur la première suite | négation prouvée dans `HC10` |
| `HC11` | l est `hb`-avant r | décision sur `HB` |
| `HC12` | il existe des données pour lesquelles `CorrQ1` tient avec E | négation pour toute donnée |
| `HC13` | F puis S n'a pas de `Race` sur S | décision sur `Race` |
| `HC14` | avec l'échec `relaxed`, f reçoit `sw` de h | décision sur `SW` |
| `HC15` | le graphe reste refusé après le seul changement de l'ordre d'échec de a | sept contrôles vrais |
| `HC16` | O19 désactive le bloc 9 | décision |
| `HC17` | le contrôleur reste à la place 2 après le spawn | décision |
| `HC17G` | sans relais, l est `hb`-avant x | décision sur `HB` |

## 6. Contrats, numérotation, représentation

**Contrats de test.** Chaque contrat local garde les autres choix de `testKS` et son `DDSound` est établi par `testKS_dd`. Un contrat accorde les classes qu'il nomme ; qu'une implémentation les mérite est hors des tests.

| Contrat | Ce qu'il accorde | Cibles |
|---|---|---|
| `kMutex`, `kFrames`, `kAtomic` | contrats existants, inchangés | 01 à 05, 07 à 09, 11, 12, 14 à 17 |
| `kTwoPos` (local) | places 2 et 6 `SharedMutable`, `Atomic(4, 4)` | 06, 17 |
| `kConf` (local) | place 0 seule `SharedMutable`, `Confined` | 10 |
| `kFS`, `kSF` (locaux) | classes de `kAtomic` ; composite sur les feuilles 1 et 3, énuméré `[1, 3]` ou `[3, 1]` | 13 |

**Numérotation.** Les numéros sont des positions dans les listes de l'état.

- Les états `t1` à `t3` du contraste de 10 dans l'annexe du brief s'appellent ici `u1` à `u3` : `t3` désigne déjà un état de `HC01T`.
- En 04, le grant de B est l'autorité 5, les deux observations étant 3 et 4. Il est 4 dans `witness_3c` et `witness_3d`, qui n'ont qu'une observation.
- Dans un graphe, le numéro d'événement diffère de l'indice du pas dès la première création de contexte, qui donne deux événements. `K.ev` fait le lien là où une correspondance est affirmée.
- Unités : X = 1 et F = 2 en 11 ; F = 1 et S = 3 en 13 ; F = 1 et X = 5 en 14 ; les unités 0 et 1 de T7 sont les feuilles 1 et 2 de `kAtomic` en 15 ; le contrôleur déplacé est l'unité 6 en `HC17G`.

**Représentation.**

- En 11 et 14, les écritures initiales des unités atomiques sont des événements hors pas (C31). En 09, l'écriture de X par O10 est un événement de pas.
- En `HC06G`, W est une écriture ordinaire de l'unité 2. Une écriture `.plain` sur des octets qui se chevauchent ne serait pas une modification de l'unité.
- En `HC17G`, le marqueur de gain est un événement distinct, placé après le RMW dans le même pas.
- En 14, les quatre lignes sont une famille indexée par `Fin 4` ; `HC14_common` porte ce qui leur est commun.
- En 13, les deux accès du store composite sont deux événements du même pas. `StepEvents` n'en désignant qu'un, aucune correspondance n'est affirmée.

## 7. Écarts et points de texte

**Écarts avec le §6 du brief.** Aucun verdict ne diffère. Quatre précisions :

- `HC02`, après la sortie de f. Le brief annonce `reject` par C17.2. L'O3 du grant enregistré échoue sur `active` et aussi sur `holderRight`, la frame f étant morte. Dans l'abandon de 01, `active` échoue seul.
- `HC12`. `D.init E = false` et `¬ CorrQ1` sont prouvés pour toute donnée `D`, et non pour une seule.
- `HC13`. `sharedWrites` donne la même liste sous les deux contrats, F puis S. L'ordre du contrat est dans `CompositeContract` et dans les positions des événements de chaque graphe ; le modèle ne le tire pas de `sharedWrites`.
- `HC01_ends` prouve en plus que l'O3 du grant et les deux O12 qui le suivent sont admis ; `HC01_probes` fait de même pour l'O1 par 3 sur ∅.

**Point de texte : C48, récupération.** Aucune clause n'a bloqué une cible, mais `HC01` donne un exemple concret d'une phrase dont la portée n'est pas fixée.

- Passage : « A successful `resetLock` must have a linearization point at which **all** applicable C18 preconditions hold, and it must not overwrite a successful acquisition already linearized. »
- Exemple : dans `HC01`, l'`acquire` du pas 4 est réussi et son grant 3 est encore enregistré et actif quand `resetLock` réussit au pas 5. C18 l'autorise, l'empreinte de 3 étant vide, et précise qu'il n'y a pas de « new prerequisite that the recorded grant first be `none` ».
- Question laissée ouverte : la phrase de C48 vise-t-elle seulement une acquisition concurrente survenue après le contrôle de C18, ou aussi l'acquisition du grant enregistré ? Dans le second cas, C18 donnerait `ok` à un pas que la réalisation de référence ne pourrait pas publier.
- Traitement : aucune interprétation n'est choisie. Les verdicts de `HC01` reposent sur C18 seul. La docstring de `HC01G` dit que la projection n'établit pas cette condition, qui relève d'`OB-C05`.

## 8. Axiomes

`#print axioms`, lancé sur chacune des 502 constantes des deux modules, et l'inventaire par l'environnement (`collectAxioms`) donnent le même résultat, toujours un sous-ensemble du plafond `propext`, `Classical.choice`, `Quot.sound`.

| Dépendances | Constantes | dont théorèmes écrits |
|---|---|---|
| aucune | 65 | 3 |
| `propext` | 93 | 1 |
| `propext`, `Quot.sound` | 254 | 85 |
| `propext`, `Classical.choice`, `Quot.sound` | 90 | 17 |

`S2HC` n'emploie `Classical.choice` nulle part. Dans `S2HCE`, 17 théorèmes et 73 constantes engendrées par leurs preuves l'emploient, toujours par un résultat du modèle, jamais par un argument local.

| Résultat importé | Origine dans le modèle | Théorèmes affectés |
|---|---|---|
| `controller_graph` | `grant_invariant`, par `Classical.byContradiction` | `HC01G` |
| `realizes_of_check`, `rcheck` | ordre sur `Fin` de la bibliothèque standard | `HC06G` |
| `t7_verdict` | instances de décision ci-dessous | `HC15` |
| décision de `rf` et `mo` d'un `ListGraph` | ordre sur `Fin` de la bibliothèque standard | les seize autres que `HC01G` |
| décision de `HB`, `Race`, `EventConsistent` et de ses conjoints | `Closure.closed_or_cnt`, par `Classical.propDecidable` | `HC06G`, `HC09G` et ses lemmes `_consistent`, `_noRace`, `_lifetime`, `HC11` à `HC15`, `HC14_common`, `HC14_consistent`, `HC17G` |
| décision du chevauchement de plages | `Range.inter_iff`, par `Classical.propDecidable` | `HC13` ; aussi par `Race` |

La liste complète est en annexe.

## 9. Non couvert

- **C48 pour 01.** Rien ne justifie la publication de la récupération, le grant enregistré étant encore actif (`OB-C05`).
- **Contrôleur déplacé, 06 et 17.** `kTwoPos` accorde la classe de la place 6. Ni le déplacement physique d'un contrôleur, occupé ou libre, ni la conservation de ses publications ne sont établis. W est une hypothèse sur la réalisation d'O4 ; les accès de copie aux places 2 et 6 relèvent d'`OB-C20`.
- **05.** La phase de contrôle d'une récupération pendante n'a pas d'étiquette publique. L'ordre abstrait du jumeau n'établit pas la condition d'environnement de C48.
- **11.** Le jumeau affirme `PairHandoff` pour une paire, pas `HandoffOrdered`.
- **12.** `CorrQ1` porte sur les accès du graphe ; un accès réel absent du graphe lui échappe. La valeur attendue 0 est une donnée du cas.
- **13, `HC17G`.** Graphes seuls, sans correspondance avec une exécution. `HC17G` ne prouve pas que l est la première perte de P, ni que l'écriture et l'O3 de `HC17`, deux branches, se suivent.
- **14.** La source de f est donnée par le graphe ; le pas de machine ne la nomme pas. L'échec `release` est un refus statique de C40, sans graphe ici.
- **15.** Les labels sont rapprochés des événements de T7 un à un, sans correspondance d'exécution.
- **S1 §62.5** n'est pas représenté par `ReleasePre` ; aucun O3 ne le teste.

## 10. Contrôles et commits

Ces contrôles portent sur le commit `b49a97b088dd640c2d019891d4122f0bd2ea753e`. La première version de ce rapport, `55c205373352a4d8a84066910131cefdb6fde5e0`, annonçait à tort une commande `grep` sans sortie.

| Contrôle | Résultat |
|---|---|
| `lake build` dans `formal/` | `Build completed successfully (122 jobs).`, aucun avertissement |
| Commande `grep` d'`AGENTS.md` | aucune sortie. Aux commits `41a7513f` et `55c20537`, elle imprimait une ligne, `S2HCE.lean:686` : le mot « admit » dans la prose de la docstring de `HC13`. Aucune preuve n'était en cause ; le mot est remplacé dans `b49a97b0` |
| Lignes de plus de 100 caractères, espaces en fin de ligne, `#eval`, `#print`, `noncomputable` dans les deux modules | aucun |
| Inventaire et `#print axioms` | §8, aucun dépassement du plafond |
| Mutations | 22 négations prouvées sur 22 |

| Commit | Identifiant |
|---|---|
| Base | `4a820ca9a164e69fc21ccc79e277181558f0543b` |
| Machine et interface | `e6d8a64a4ff8a950f67147975ad96e769ef761ba` |
| Graphes d'événements | `41a7513f49a859331c64bd40f95346b2f8e0df9e` |
| Rapport, première version | `55c205373352a4d8a84066910131cefdb6fde5e0` |
| Correction de la docstring de `HC13` | `b49a97b088dd640c2d019891d4122f0bd2ea753e` |

Le brief prévoyait trois commits. Le commit du rapport ne devant pas être amendé, la correction et cette version du rapport en ajoutent deux.

Les commits portent la ligne `Entire-Checkpoint` ajoutée par les hooks du dépôt.

## Annexe · Axiomes par déclaration

Noms relatifs à `Ern.Corpus.S2HC` ou `Ern.Corpus.S2HCE`. Les constantes engendrées sont données après leur déclaration parente.

### `S2HC`, théorèmes

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 3 | `kConf_dd`, `kTwoPos_dd`, `no` |
| `propext` | 1 | `kConf_conf` |
| `propext`, `Quot.sound` | 73 | `HC01`, `HC01T`, `HC01T_guarded`, `HC01T_trace`, `HC01_abandoned`, `HC01_ends`, `HC01_invariants`, `HC01_probes`, `HC01_trace4`, `HC01_trace5`, `HC01_trace6`, `HC01_trace7`, `HC01_unlock`, `HC02`, `HC02_before`, `HC02_join`, `HC02_newGrant`, `HC02_trace5`, `HC02_trace6`, `HC02_trace7`, `HC03`, `HC04`, `HC04_noSlot`, `HC04_rederived`, `HC04_trace`, `HC05`, `HC05_trace`, `HC05_twin`, `HC06`, `HC06_run`, `HC07`, `HC07_ordered`, `HC07_trace`, `HC08`, `HC08_twins`, `HC09`, `HC09_run`, `HC09_run'`, `HC09_twin`, `HC10`, `HC10_run`, `HC10_run'`, `HC16`, `HC16_acquire`, `HC16_covering`, `HC16_issue`, `HC16_join`, `HC16_probes`, `HC16_reset`, `HC16_trace7`, `HC16_trace11`, `HC16_unlock`, `HC17`, `HC17_branches`, `HC17_free`, `HC17_probes`, `HC17_release`, `HC17_trace`, `HC17_twoPositions`, `acquire_blocked`, `derivePre_iff_diag`, `endUsePre_iff_diag`, `exitPre_iff_diag`, `frames_encap`, `read3Pre_iff_diag`, `releasePre_iff_diag`, `resetLockPre_iff_diag`, `resetPre_iff_diag`, `spawnValPre_iff_diag`, `spawnVal_blocked`, `termPre_iff_diag`, `valTransferPre_iff_diag`, `write3Pre_iff_diag` |

### `S2HC`, définitions, abréviations et instances

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 23 | `framesL`, `hc01L4`, `hc01TL`, `hc02L`, `hc04L`, `hc05L`, `hc06L`, `hc09L`, `hc09L'`, `hc10L`, `hc10L'`, `hc16L`, `hc17FreeL`, `hc17L`, `kConf`, `kTwoPos`, `kf`, `km`, `ls2`, `lsM`, `reg10`, `regG2`, `tacticDecide_encap` |
| `propext` | 1 | `activeFrom` |
| `propext`, `Quot.sound` | 85 | `DeriveDiag`, `EndUseDiag`, `ExitDiag`, `ReadDiag`, `ReleaseDiag`, `ResetDiag`, `ResetLockDiag`, `SpawnValDiag`, `TermDiag`, `ValTransferDiag`, `WriteDiag`, `a1`, `a1ar`, `a2`, `a3`, `a4`, `a4ar`, `a5`, `a6`, `b2`, `b3`, `b4`, `b5`, `b6`, `b7`, `b8`, `b9`, `b10`, `c3`, `c4`, `c5`, `c6`, `c7`, `c8`, `d3`, `e1`, `e2`, `e3`, `e3r`, `e4`, `e5`, `g4`, `g5`, `h5`, `h5o`, `h5p`, `hc06σ`, `hc09σ`, `hc09σ'`, `hc10σ`, `hc10σ'`, `instDecidableDeriveDiag`, `instDecidableSpawnValDiagOfDecidablePredNatPinned`, `instDecidableValTransferDiagOfDecidablePredNatPinned`, `k1`, `k2`, `q1`, `q2`, `q3`, `q4`, `q5`, `q6`, `q7`, `q10`, `q11`, `q11'`, `q12`, `q12'`, `t3`, `t4`, `t5`, `t6`, `tw3`, `tw4`, `u1`, `u2`, `u3`, `w0`, `w1`, `w1w`, `w2`, `z5`, `z6`, `z7`, `z8` |

### `S2HC`, constantes engendrées

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 8 | `_aux_Ern_Corpus_S2HC___macroRules_Ern_Corpus_S2HC_tacticDecide_encap_1` ; `Ern.ConcurrencyModel.testKS` : `eq_1` ; `hc06σ` : `match_1` ; `hc09σ` : `match_1` ; `hc09σ'` : `match_1` ; `hc10σ` : `match_1` ; `hc10σ'` : `match_1` ; `no` : `match_1_1` |
| `propext` | 5 | `HC06_run` : `match_1_1` ; `HC09_run` : `match_1_1` ; `HC09_run'` : `match_1_1` ; `HC10_run` : `match_1_1` ; `HC10_run'` : `match_1_1` |
| `propext`, `Quot.sound` | 35 | `HC01T` : `match_1_1` ; `HC01_abandoned` : `match_1_1` ; `HC01_probes` : `match_1_1` ; `HC02` : `match_1_1` ; `HC02_before` : `match_1_1`, `match_1_3` ; `HC05` : `match_1_1` ; `HC10` : `_proof_1_1` ; `HC16_probes` : `match_1_1` ; `HC17_probes` : `match_1_1`, `match_1_3`, `match_1_5` ; `acquire_blocked` : `match_1_1` ; `derivePre_iff_diag` : `match_1_1`, `match_1_3` ; `endUsePre_iff_diag` : `match_1_1`, `match_1_3` ; `exitPre_iff_diag` : `match_1_1`, `match_1_3` ; `read3Pre_iff_diag` : `match_1_1`, `match_1_3` ; `releasePre_iff_diag` : `match_1_1`, `match_1_3` ; `resetLockPre_iff_diag` : `match_1_1`, `match_1_3` ; `resetPre_iff_diag` : `match_1_1`, `match_1_3` ; `spawnValPre_iff_diag` : `match_1_1`, `match_1_3` ; `termPre_iff_diag` : `match_1_1`, `match_1_3` ; `valTransferPre_iff_diag` : `match_1_1`, `match_1_3` ; `write3Pre_iff_diag` : `match_1_1`, `match_1_3` |

### `S2HCE`, théorèmes

| Dépendances | Nombre | Déclarations |
|---|---|---|
| `propext`, `Quot.sound` | 12 | `HC01G_run`, `HC06G_direct_run`, `HC09G_corr`, `HC09G_corr'`, `HC11_run`, `HC11_run'`, `HC12_run`, `HC12_run'`, `HC14_corr`, `HC14_run`, `kFS_dd`, `kSF_dd` |
| `propext`, `Classical.choice`, `Quot.sound` | 17 | `HC01G`, `HC06G`, `HC06G_values`, `HC09G`, `HC09G_consistent`, `HC09G_consistent'`, `HC09G_lifetime`, `HC09G_noRace`, `HC09G_noRace'`, `HC11`, `HC12`, `HC13`, `HC14`, `HC14_common`, `HC14_consistent`, `HC15`, `HC17G` |

### `S2HCE`, définitions, abréviations et instances

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 18 | `hc01L6`, `hc06Copy`, `hc06dL`, `hc09G`, `hc09G'`, `hc11Ev`, `hc11L`, `hc11L'`, `hc11P`, `hc11x`, `hc11y`, `hc12L`, `hc12L'`, `hc13Ev`, `hc13G`, `hc14x`, `hc14y`, `hc17Ctl` |
| `propext` | 24 | `hc06Direct`, `hc06G`, `hc06K`, `hc09D`, `hc09D'`, `hc09K`, `hc09K'`, `hc11G`, `hc11G'`, `hc11K`, `hc12G`, `hc12G'`, `hc12K`, `hc12K'`, `hc13FS`, `hc13SF`, `hc14G`, `hc14K`, `hc14L`, `hc14f`, `hc14m`, `hc15T`, `hc17G`, `hc17Gd` |
| `propext`, `Quot.sound` | 30 | `CasFailAgrees`, `hc01σ`, `hc06d6`, `hc06dσ`, `hc11s1`, `hc11s2`, `hc11s3`, `hc11s4`, `hc11s5`, `hc11s6`, `hc11t5`, `hc11t6`, `hc11σ`, `hc11σ'`, `hc12s6`, `hc12s7`, `hc12s8`, `hc12σ`, `hc14s1`, `hc14s2`, `hc14s3`, `hc14s4`, `hc14s5`, `hc14s6`, `hc14s7`, `hc14s8`, `hc14s9`, `hc14σ`, `kFS`, `kSF` |

### `S2HCE`, constantes engendrées

| Dépendances | Nombre | Déclarations |
|---|---|---|
| aucune | 13 | `hc01σ` : `match_1` ; `hc06Direct` : `match_1` ; `hc06G` : `match_1` ; `hc06K` : `match_1` ; `hc09G` : `match_1` ; `hc09G'` : `match_1` ; `hc11Ev` : `match_1` ; `hc11G` : `match_1` ; `hc12G` : `match_1` ; `hc12σ` : `match_1` ; `hc14G` : `match_1` ; `hc14σ` : `match_1` ; `hc17Gd` : `match_1` |
| `propext` | 62 | `HC01G_run` : `match_1_1` ; `HC06G` : `_proof_1_8`, `match_1_1` ; `HC06G_direct_run` : `match_1_1` ; `HC09G` : `_proof_1_1`, `_proof_1_2`, `_proof_1_3`, `_proof_1_4`, `_proof_1_7`, `_proof_1_8`, `_proof_1_9`, `_proof_1_10`, `_proof_1_11`, `_proof_1_12` ; `HC09G_corr` : `_proof_1_1` ; `HC09G_corr'` : `_proof_1_1` ; `HC11` : `_proof_1_3`, `_proof_1_10` ; `HC11_run` : `match_1_1` ; `HC11_run'` : `match_1_1` ; `HC12` : `_proof_1_4`, `_proof_1_5`, `_proof_1_8`, `_proof_1_9`, `match_1_1` ; `HC12_run` : `match_1_1` ; `HC12_run'` : `match_1_1` ; `HC13` : `_proof_1_2`, `_proof_1_8` ; `HC14_common` : `_proof_1_3`, `_proof_1_5`, `_proof_1_7`, `_proof_1_9`, `match_1_1` ; `HC14_consistent` : `match_1_1` ; `HC14_corr` : `_proof_1_3`, `_proof_1_5`, `_proof_1_7`, `_proof_1_9`, `match_1_1` ; `HC14_run` : `match_1_1`, `match_1_3`, `match_1_5` ; `HC15` : `_proof_1_1`, `_proof_1_3`, `_proof_1_5` ; `HC17G` : `_proof_1_2`, `_proof_1_10` ; `hc06Direct` : `_proof_1` ; `hc06G` : `_proof_1` ; `hc09K` : `_proof_1` ; `hc09K'` : `_proof_1` ; `hc11G` : `_proof_1` ; `hc12G` : `_proof_1` ; `hc12G'` : `_proof_1` ; `hc14G` : `_proof_1` ; `hc14f` : `match_1` ; `hc14m` : `match_1` ; `hc15T` : `_proof_1`, `_proof_2`, `_proof_3` ; `hc17Gd` : `_proof_1` |
| `propext`, `Quot.sound` | 19 | `HC01G` : `_proof_1_1`, `match_1_2` ; `HC06G` : `_proof_1_6`, `_proof_1_9`, `match_1_3` ; `HC06G_values` : `match_1_1` ; `HC09G_corr` : `_proof_1_2` ; `HC09G_corr'` : `_proof_1_2` ; `HC11` : `_proof_1_4`, `_proof_1_6`, `_proof_1_11` ; `HC12` : `_proof_1_3`, `_proof_1_6`, `_proof_1_10`, `_proof_1_13` ; `HC14_corr` : `_proof_1_4`, `_proof_1_6`, `_proof_1_8`, `_proof_1_10` |
| `propext`, `Classical.choice`, `Quot.sound` | 73 | `HC06G` : `_proof_1_5`, `_proof_1_7`, `_proof_1_10`, `_proof_1_11`, `_proof_1_12`, `_proof_1_13` ; `HC09G` : `_proof_1_5`, `_proof_1_6`, `_proof_1_13`, `_proof_1_14` ; `HC09G_consistent` : `_proof_1_1` ; `HC09G_consistent'` : `_proof_1_1` ; `HC09G_lifetime` : `_proof_1_1`, `_proof_1_2`, `_proof_1_3` ; `HC09G_noRace` : `_proof_1_1` ; `HC09G_noRace'` : `_proof_1_1` ; `HC11` : `_proof_1_1`, `_proof_1_2`, `_proof_1_5`, `_proof_1_7`, `_proof_1_8`, `_proof_1_9`, `_proof_1_12` ; `HC12` : `_proof_1_7`, `_proof_1_11`, `_proof_1_12` ; `HC13` : `_proof_1_1`, `_proof_1_3`, `_proof_1_4`, `_proof_1_5`, `_proof_1_6`, `_proof_1_7`, `_proof_1_9`, `_proof_1_10`, `_proof_1_11` ; `HC14` : `_proof_1_1`, `_proof_1_2`, `_proof_1_3`, `_proof_1_4`, `_proof_1_5`, `_proof_1_6`, `_proof_1_7`, `_proof_1_8`, `_proof_1_9`, `_proof_1_10`, `_proof_1_11`, `_proof_1_12` ; `HC14_common` : `_proof_1_4`, `_proof_1_6`, `_proof_1_8`, `_proof_1_10` ; `HC14_consistent` : `_proof_1_3`, `_proof_1_4`, `_proof_1_5`, `_proof_1_6` ; `HC15` : `_proof_1_2`, `_proof_1_4`, `_proof_1_6` ; `HC17G` : `_proof_1_1`, `_proof_1_3`, `_proof_1_4`, `_proof_1_5`, `_proof_1_6`, `_proof_1_7`, `_proof_1_8`, `_proof_1_9`, `_proof_1_11`, `_proof_1_12`, `_proof_1_13`, `_proof_1_14`, `_proof_1_15`, `_proof_1_16` |
