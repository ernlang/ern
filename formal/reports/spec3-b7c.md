# Spec 3, bloc B7 — complément de la formalisation exploratoire (étape 5/8, reprise)

Ce rapport accompagne la livraison complémentaire de B7 sur la branche `formal/spec3-b7`. Il suit
le premier rapport (`formal/reports/spec3-b7.md`, inchangé) et en reprend les quinze sections.

| Objet | Valeur |
|---|---|
| Base de confiance `S` | `436141f84bf418cf7c130e614abd7ac333d8e680`, arbre `87f37732…` |
| Départ `T7` | `61281bbc…` |
| Tête de code de la première livraison `H7` | `127411b14c987094f6f3f15dd406bd38fae549d2`, arbre `c18cd472572b221a14a6e7533ec7c9d8883febd9` |
| Premier rapport `R7` | `e7749975a8d82dca61ee327ba96ec893e031b951`, arbre `c7ad18652006c6614f3471563801157a619985e0` |
| Tête de code du complément `H7c` | `dc74c86f688ad22a7d3f046051b584224745ae69`, arbre `519977c50515a3c303dc7f27f17c4db4f32a4858` |
| Correctif `~/Downloads/spec3-b7c.patch` | SHA-256 `baf33d28645a471e80cd57d030c89aa69078e728d3fc992577cf3c5f5c5d7b12`, 8 597 628 octets |
| Comparaison initiale `~/Downloads/spec3-b7c.exactdiff-initial.tsv` | SHA-256 `7c3ea44b7e938c592110a8a858cb9aefd1d1c48a890dfc8abe1e4d5c46f7bf45`, 20 592 lignes |
| Comparaison finale `~/Downloads/spec3-b7c.exactdiff.tsv` | SHA-256 `b10db91226e22555831879d2dd52d310a0cd2ca334464154a767076d0ae31b61`, 21 360 lignes |

Statuts employés : proved, refuted, partial, open, blocking. Un reste ouvert nomme son obstacle et
son destinataire. Les destinataires suivent la règle 1 du brief complémentaire :

- **reste local** : « Spec 3, reconstruction de référence, B7 », puis la famille, l'identifiant, le
  sous-but et la clause (cadrage §§8.3 et 9.2, étape globale 6, sous réserve de validation
  normative) ;
- **contrat externe** : l'interface de l'annexe C de la conception (EX) avec son statut et sa
  Spec, ou la frontière exacte de la Spec 2, dans l'un de ses deux registres, nommé : `External
  Contracts and Proof Boundaries` ou `Internal Verification Targets` ;
- **composition** : B8/F12 ;
- **lacune de conception** : l'audit B8 (cadrage §9.2, étape 4), troisième liste, à titre de
  proposition. Ce complément n'en propose aucune.

Bilan des vingt-quatre obligations :

| Statut | Avant (premier rapport) | Après (ce complément) |
|---|---|---|
| proved | 1 | 1 |
| refuted | 0 | 0 |
| partial | 10 | 16 |
| open | 13 | 7 |
| blocking | 0 | 0 |

Passent de open à partial : F8.4, F9.4, F10.1, F10.3, F10.4 et F10.5. Pour F10.4 et F10.5, le
passage repose sur des théorèmes de la base cités et vérifiés à `H7c`, sans déclaration nouvelle ;
leurs instances B7 restent à construire. Aucune obligation ne change autrement de statut. Le
détail est au §6.

## 1. Tâche 0 de reprise

Exécutée le 2026-12-19 avant toute écriture de code, Git à la racine du dépôt et Lake dans
`formal/`. Les résultats sont consignés dans le journal `~/Downloads/spec3-b7c-work/ledger.md`.

### 1.1 Paquet

| Contrôle | Résultat |
|---|---|
| ZIP du paquet | SHA-256 `3a8897629d5f3c8eec83651ce7a89cd7718c02ee596ace07130ba0e310d0ec64`, conforme |
| Extraction | dossier neuf `~/Downloads/spec3-b7c-work/paquet.8K6wmAyj/ERN_B7_Etape_5c/` |
| Empreintes directes | manifeste `2d1a68d4…`, brief complémentaire `8fb938c0…`, brief d'exécution `a433eefb…`, conformes |
| Manifeste | treize fichiers et le manifeste, toutes empreintes conformes ; aucun fichier en plus |
| Copie dans le dépôt | aucune |

### 1.2 Dépôt

| Contrôle | Résultat |
|---|---|
| Branche | `formal/spec3-b7` |
| Départ | `R7 = e7749975…`, arbre `c7ad1865…`, fils direct de `H7 = 127411b1…` (arbre `c18cd472…`) |
| Empreinte du premier rapport | SHA-256 `85b3229d…`, conforme |
| `T7` ancêtre de `R7` | oui (code 0) ; `T7..H7` : vingt et un commits |
| Arbre de `S` | `87f37732…` |
| `specs/` | identique à `S` |
| Fichiers non suivis | les quatre rapports `formal/reports/spec1-archivage.md`, `spec1-dn001.md`, `spec1-gai.md`, `spec1-stability.md` ; inventoriés, non touchés |
| Derniers identifiants | E1194 et A944 ; les nouveaux commencent à E1195 et A945, les cas à B7-T98 |
| Build de `R7` | 368 jobs, aucun avertissement ; build incrémental, tout en cache (0,27 s) |
| Build de `S` | copie de travail détachée neuve `~/Downloads/spec3-b7c-work/base-S`, 118 jobs, succès, 3 min 15 s |
| Contrôles de l'étape 6 | `b7-controles-etape6.lean` : code 0, quatre théorèmes `[propext, Quot.sound]` |
| Cinq évaluations et sondes de l'annexe C1 | sorties identiques à l'annexe ; `controle_inverse_et_transfert` et `emitted_reverse` : `[propext, Quot.sound]` |

### 1.3 Comparaison initiale

`S → R7` avec `--lists`, depuis le `formal/` de la copie de `H7` validée : code 0, 20 592 lignes,
SHA-256 `7c3ea44b…7bf45`, identique octet à octet (`cmp`) à `~/Downloads/spec3-b7.exactdiff.tsv`.
Compteurs : constantes 80 989 → 101 549 ; déclarations `Ern.*` 15 017 → 35 577 ; N 20 560
(11 304) ; M, Mt, A et R vides ; U 15 017 (9 701), strict ; modules changés 0 ; externes 0 ; 2 768
dépendances à `Classical.choice` ; quinze origines.

`S → T7`, copie construite neuve : code 0, 18 709 lignes, SHA-256 `1e7b99c7…`, conforme.

### 1.4 Rejeux

- `replay/seq1.lean` : les cinq séquences exactes de `B7W1` (`retained`, `leftover`, `gated`,
  `posted`, `ungated` avec leur suffixe) sont égales, étiquette par étiquette (`rfl`), aux séquences
  du module `WitEvents`. Code 0. Un contre-test croisé échoue comme attendu.
- `replay/seq2.lean` : le préfixe de quinze requêtes de `B7W2` est égal à `delegate15`. Code 0.
- `replay/annex.lean` : neuf séquences de l'étape 6 (`w1owned`, `w1mail`, `sameFrame`, `aggPre`,
  `stored`, `sC5pre`, `carried`, `reborrowed`, `owner`) sont égales aux séquences des modules
  `WitAnnex` et `WitEvents`. Code 0, 12 s. Les cinq évaluations de l'annexe C1 y donnent les sorties
  attendues.

Les fichiers de rejeu chargent les témoins externes ; aucun module livré ne les charge.

## 2. État Git et build

### 2.1 Commits

`R7..H7c`, dans l'ordre, tous sans ligne `Co-Authored-By`, avec la ligne `Entire-Checkpoint` posée
par le hook :

| Commit | Arbre | Message |
|---|---|---|
| `a4b1bc1b08bfeea3cfdb9c81fd7db28d23fb32b1` | `4be0fcdd6c1112d9ec1802289416128e35705eb3` | feat(control-flow): add the B7 reference event realization and its generator |
| `d771289d1e8c70593b59191d8ac548838b8e77a3` | `b24f81edc7f648a0ed2f0a06343a00a3a058e89d` | test(control-flow): add the event-level diagnostics of the B7 negatives and their twins |
| `0f1618a9d58cc5f8cc014d400382148cd007f2bb` | `8d43843951dcde2137fbbd42428b983caebae333` | test(control-flow): re-derive R1-M and the phase machine on the hand-written B7 trajectories |
| `7efc576966402d435955281ae853560295b08f76` | `4e8b31c50876697a6fbb05e2b6894327f3a18418` | test(control-flow): check B7 site structures, entry summaries and promised ends against the state |
| `49a544cc9c6bf7d3924c79216c094a084af28246` | `b074183a72f0240a3a949c4af24b71feb23d5eab` | feat(control-flow): prove that the frame counter never decreases along a B7 run |
| `cc85a9b73f2aeffe442fc18106a6d49cd26740e5` | `c01eea9e035fd23544a854af082d06972edda31b` | test(control-flow): cover every B7 plan pre-state against its declared structure and bind entry checks to the site run |
| `c2ec011ee7174d9dd700b0d54be23ca74f5145bc` | `7a7e12a576fcdc9b5bb50962f432fd82f881a2b0` | test(control-flow): state H-HeadLink at a state and evaluate it on the B7 witnesses |
| `dc74c86f688ad22a7d3f046051b584224745ae69` | `519977c50515a3c303dc7f27f17c4db4f32a4858` | test(control-flow): show the owner alone refused by the base under a stored right |

Chaque commit a été construit avant d'être créé : `lake build` sans avertissement, grep AGENTS vide,
aucun `noncomputable`, aucun identifiant interdit, aucune constante hors B7 (`foreign.lean`).

### 2.2 Périmètres

- `git diff --name-status R7 H7c` : `M formal/Ern.lean` ; `A` pour six modules nouveaux sous
  `formal/Ern/ControlFlow/B7/` : `FrameCounter`, `Gen`, `HeadLink`, `WitAnnex`, `WitEnv`,
  `WitEvents`. Le diff de `formal/Ern.lean` n'ajoute que leurs six lignes `import`. Les treize
  modules de `H7` et `formal/reports/spec3-b7.md` sont inchangés.
- `git diff --name-status T7 H7c` : vingt `A` (les dix-neuf modules B7 et le premier rapport) et
  `M formal/Ern.lean`. Rien d'autre.
- `git diff --name-status S H7c` : 267 `A` et un `M` (`formal/Ern.lean`).
- `R7` et `S` sont ancêtres de `H7c`.

### 2.3 Build

| Build | Résultat |
|---|---|
| Dépôt, à `H7c` | `lake build` : 374 jobs, succès, aucun avertissement |
| AGENTS | `grep -rnE '\b(sorry\|admit\|native_decide)\b\|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .` dans `formal/` : vide |
| `noncomputable` sous `B7/` | vide |
| Identifiants interdits dans les modules nouveaux | aucun F-id, B7-T, CF-T, B7W1/B7W2, E/A, numéro d'étape ni mention du brief |
| `maxHeartbeats`, `synthInstance` | aucun emploi |

Durée d'élaboration de chaque module nouveau, relevée au build à froid (§3.6) : `FrameCounter`
1,3 s ; `Gen` 2,3 s ; `WitEvents` 16 s ; `WitEnv` 2,8 s ; `WitAnnex` 7,2 s ; `HeadLink` 2,3 s.

### 2.4 Correctif et build à froid

- Correctif : `git diff --binary S H7c > ~/Downloads/spec3-b7c.patch`, SHA-256
  `baf33d28645a471e80cd57d030c89aa69078e728d3fc992577cf3c5f5c5d7b12`, 8 597 628 octets.
- Copie de travail détachée neuve à `S` : `~/Downloads/spec3-b7c-work/cold-S`, sans `.lake`.
  `git apply --index` du correctif : succès, deux avertissements d'espaces finaux dans
  `formal/reports/spec3-b4.md` (fichier antérieur à `T7`).
- `git write-tree` de l'index corrigé : `519977c50515a3c303dc7f27f17c4db4f32a4858`, égal à l'arbre de
  `H7c`. `git diff --exit-code` : l'arbre de travail est égal à l'index.
- Build à froid dans `cold-S/formal`, `.lake` absent au départ : 374 jobs, succès, aucun
  avertissement (`grep -ci warning` : 0), 7 min 57 s (journal `logs/cold-build.log`).

## 3. Audit

### 3.1 Comparaison finale `S → H7c`

Commande, depuis le `formal/` du dépôt à `H7c` :
`lake env lean --run ~/Downloads/spec3-b7c-work/tools/exactdiff.lean ~/Downloads/spec3-b7c-work/base-S/formal . --lists`.
Code 0, 4 min 15 s. Lignes de synthèse, telles quelles :

```text
constants: base 80989, head 102314; declarations Ern.*: base 15017, head 36342
N: 21325 (not auxiliary: 11587)
M: 0 (not auxiliary: 0)
Mt: 0 (not auxiliary: 0)
A: 0 (not auxiliary: 0)
U: 15017 (not auxiliary: 9701)
R: 0 (not auxiliary: 0)
U identical up to bound names or binder annotations only: 0
declarations whose module changed: 0
external constants: changed 0, only in head 0, only in base 0
N, M, A with an axiom outside the allowed set: 0 #[]
N, M, A using an external carrier directly: 0 #[]
N, M, A where the two axiom computations disagree: 0 #[]
N, M, A depending on Classical.choice: 2769
origins (U declarations carrying Classical.choice, used directly by N, M, A): 18 (not auxiliary: 18)
```

Par rapport à `S → R7`, N gagne exactement 765 déclarations (283 hors auxiliaires), toutes dans les
six modules nouveaux. Aucun changement d'attribution de module.

### 3.2 Comparaisons `H7 → H7c` et `T7 → H7c`

Même outil, mêmes options, sorties hors dépôt `logs/exactdiff-H7-H7c.tsv` (785 lignes, SHA-256
`f0ed25ff6f87fcd86aee9260e620ad5f47e53ffc6871f8cf0da36b40d6c89aab`, 37 s) et
`logs/exactdiff-T7-H7c.tsv` (2 668 lignes, SHA-256
`f868e5508a067195706509a7f6ebb7f3fe13a74e2a46885a5b5297ad95eea8a4`, 51 s). Code 0 pour les deux.

`H7 → H7c` (base : copie `H7-formal`) :

```text
constants: base 101549, head 102314; declarations Ern.*: base 35577, head 36342
N: 765 (not auxiliary: 283)
M: 0 (not auxiliary: 0)
Mt: 0 (not auxiliary: 0)
A: 0 (not auxiliary: 0)
U: 35577 (not auxiliary: 21005)
R: 0 (not auxiliary: 0)
U identical up to bound names or binder annotations only: 0
declarations whose module changed: 0
external constants: changed 0, only in head 0, only in base 0
N, M, A with an axiom outside the allowed set: 0 #[]
N, M, A using an external carrier directly: 0 #[]
N, M, A where the two axiom computations disagree: 0 #[]
N, M, A depending on Classical.choice: 1
origins (U declarations carrying Classical.choice, used directly by N, M, A): 3 (not auxiliary: 3)
```

Les 765 N sont tous dans `Ern.ControlFlow.B7.*` : `Gen` 279, `WitEvents` 281, `WitAnnex` 103,
`WitEnv` 72, `HeadLink` 19, `FrameCounter` 11. La seule dépendance à `Classical.choice` est
`gen_erase`, origines au §3.3.

`T7 → H7c` (base : copie `T7-formal`) :

```text
constants: base 99666, head 102314; declarations Ern.*: base 33694, head 36342
N: 2648 (not auxiliary: 1333)
M: 0 (not auxiliary: 0)
Mt: 0 (not auxiliary: 0)
A: 0 (not auxiliary: 0)
U: 33694 (not auxiliary: 19955)
R: 0 (not auxiliary: 0)
U identical up to bound names or binder annotations only: 0
declarations whose module changed: 0
external constants: changed 0, only in head 0, only in base 0
N, M, A with an axiom outside the allowed set: 0 #[]
N, M, A using an external carrier directly: 0 #[]
N, M, A where the two axiom computations disagree: 0 #[]
N, M, A depending on Classical.choice: 1
origins (U declarations carrying Classical.choice, used directly by N, M, A): 3 (not auxiliary: 3)
```

N = 2 648 (1 333) = 1 883 (1 050) + 765 (283). Contrôle par ensembles (`comm` sur les noms) :
l'ensemble N de `T7 → H7c` est exactement l'union des N de `S → R7` privés de ceux de `S → T7`
(1 883 noms) et des N de `H7 → H7c`. De même, N de `S → H7c` moins N de `S → R7` est exactement N
de `H7 → H7c`, et aucun N de `S → R7` ne manque à `S → H7c`.

Attendus du brief : tous atteints (M, Mt, A, R vides ; U stricts 15 017 (9 701), 35 577 (21 005),
33 694 (19 955) ; externes 0 ; aucun N présumé hors B7).

### 3.3 `Classical.choice`

Une seule déclaration nouvelle en dépend : `Ern.ControlFlow.B7.Gen.gen_erase`. Ses trois origines
sont les trois origines nouvelles de la comparaison, toutes déclarations de `S` qui portent déjà
`Classical.choice` à `S` :

- `Ern.ConcurrencyModel.Events.Graph.erasePure_consistent_iff` (`EventErasure`) ;
- `Ern.ConcurrencyModel.Events.Graph.erasePure_finiteCausalPast` (`EventFinitePast`) ;
- `Ern.ConcurrencyModel.Events.Graph.erasePure_hb_iff` (`EventErasure`).

Les quinze origines de la livraison précédente sont inchangées. L'instance `Decidable` de
`Graph.Conflict` dans `S` porte aussi `Classical.choice` (par `Range.inter_iff`) : `ungated_transfer`
ne l'emploie pas et donne le conflit par un témoin explicite.

### 3.4 Axiomes

Outil `~/Downloads/spec3-b7c-work/tools/axsweep.lean` (`collectAxioms` sur chaque constante de
théorème des modules `Ern.ControlFlow.B7.*`, privées comprises), sortie
`logs/axsweep.tsv`.

- 563 déclarations de théorème au total sous `B7/`, dont les 123 théorèmes écrits de `H7`
  (décompte : `grep -cE "^(private |protected )?theorem "` sur les treize modules) et 132 théorèmes
  écrits nouveaux (88 `Gen`, 26 `WitEvents`, 8 `WitAnnex`, 3 `WitEnv`, 6 `FrameCounter`, 1
  `HeadLink`). Les autres sont des auxiliaires engendrés (équations, projections des dix champs de
  `Negative`, injectivités).
- Aucune ne dépend d'un axiome hors `propext`, `Classical.choice`, `Quot.sound`.
- Une seule dépend de `Classical.choice` : `gen_erase`, origines au §3.3.
- Rapprochement avec le comparateur : pour les 181 déclarations de théorème des six modules, la
  colonne `axioms (collectAxioms)` de `logs/exactdiff-H7-H7c.tsv` donne la même liste que
  `axsweep` (181 égales, 0 différente) ; « two axiom computations disagree » vaut 0.

Décomptes des nouveautés : 13 groupes de définitions numérotés (E1195 à E1207), 132 théorèmes écrits
répartis en 25 groupes (A945 à A969), 181 déclarations de théorème dans les six modules (sortie
d'`axsweep`), donc 49 auxiliaires.

### 3.5 Fermetures de dépendances

Outil `~/Downloads/spec3-b7c-work/tools/closure.lean`, racines : les 277 théorèmes publics non
engendrés des dix-neuf modules B7 (liste `logs/closure-roots.txt`, issue d'`axsweep`). Sortie
`logs/closure.out` (130 389 lignes), 10,8 s.

- Aucune racine manquante.
- Aucune fermeture n'atteint `sorryAx` ni `Lean.ofReduceBool`.
- Aucune n'atteint `Ern.Corpus` ni `Ern.ControlFlow.B3`.
- Une seule atteint `Init.Classical` : `gen_erase`.
- Les fermetures atteignent `Ern.MemoryModel` et `Ern.ConcurrencyModel`, couche sur laquelle B7 est
  construit.
- Contrôles : `EnvAt`, `r1a1Site`, `r1a2Site`, `headLink`, `r1mC5`, `r1mT`, `r1mO4`, `a1` et
  `why` sont des fonctions à valeur `Bool` ou `Option`, calculées par le noyau dans les théorèmes
  (`decide +kernel`). Leur fermeture de constantes (3 136 constantes, `tools/genindep.lean`, code 0,
  `logs/genindep.log`) ne contient ni `HandoffOrdered`, ni `LifetimeOrdered`, ni
  `SafeConcurrentTrace`, ni `EncapsulatedTrace`, ni `EncapRun`.

### 3.6 Ce que le script ne voit pas

- Les équations de filtrage engendrées dans un module B7 pour un filtrage de la base : un premier
  état de `FrameCounter` dépliait `releaseEff` puis `split`, ce qui créait
  `_private.Ern.ControlFlow.B7.FrameCounter.0.Ern.MemoryModel.Access.releaseEff.match_1.{eq_1, eq_2, splitter}`,
  attribués à B7 mais nommés dans l'espace de la base. Le contrôle `foreign.lean` les a signalés ;
  ils ont été remplacés par `delta` puis une analyse de cas sur le discriminant dans deux lemmes
  B7 (`storeEff_nF`, `releaseEff_nF`). À `H7c`, `foreign.lean` ne trouve aucune constante hors B7
  dans les six modules nouveaux.
- Les avertissements d'espaces finaux de `git apply` portent sur `formal/reports/spec3-b4.md`, fichier
  antérieur à `T7` ; `git diff --check` est vide pour les six modules nouveaux.

## 4. Décisions de lecture

Les décisions DL1 à DL12 du premier rapport restent en vigueur, sans révision. S'ajoutent :

| Id | Lecture retenue | Ce qu'elle exclut |
|---|---|---|
| DL13 | Réalisation de référence `R0` (`Gen.real`) : un bloc d'événements par pas, en trois zones : `pre` (accès du pas avant sa synchronisation, dont les écritures de construction et la perte), un événement représentant (rôle de synchronisation pour `spawn`, `start`, `complete`, `join`), `post`. Les accès lisent les feuilles de l'étiquette ; `lay` donne la plage d'octets de chaque feuille (`⟨l, 1⟩` dans les témoins). | Les événements atomiques, de mutex et de `writeShared` : leur pas est un marqueur pur (fragment `InFrag`). Donc ni `rf` ni `mo`. |
| DL14 | Le générateur numérote les événements par pas puis position, `po` par contexte et indice ; `sw` de `spawn` vers `start` et de `complete` vers `join` (C32). | Toute autre source de `sw`. |
| DL15 | Les séquences exactes de `B7W1` et `B7W2` sont rejouées comme requêtes écrites à la main sur `step7` avec le contrôle d'encapsulation (`chk`) ; les variantes émises restent à part. | La confusion des deux. |
| DL16 | R1-M sur les séquences d'origine : lanceur de base `runB` (`step7` sans contrôle d'encapsulation), comme le `run` du paquet. | — |
| DL17 | Règle 5 (`EnvAt`) : feuilles d'une place = son footprint (S1 §40) ; sous-places = sa fermeture possédée `owned` (B7.33) ; autorité déclarée = autorité active de même footprint et même holder (place, ou frame notée `none`) ; toute autorité active tenue par une place doit être déclarée ; seules les références `Ref.pre` sont admises. | Les autorités inactives déclarées ; les identités futures écrites comme `pre`. |
| DL18 | R1-A.1 lu sur le site (`r1a1Site`) : `needs` résolu par la table du plan exécuté, `R1A1At` évalué sur l'état juste après l'item de lancement. Le contexte enfant est désigné par le témoin. | Un résumé fourni à part ; le contrôle pur sur le plan, qui reste dû. |
| DL19 | R1-A.2 à la cession (`r1a2Site`) : la seule clause directe de S1 §62.3–4 (`ReleasePre.anchors`) pour chaque paramètre à fin promise, juste après le lancement. | Les ancres transitives et les réancrages ultérieurs. |
| DL20 | `H-HeadLink` à un état (`headLink`) : frame courante de chaque contexte, autorités actives dérivées tenues par elle, feuilles sans frame sans contrainte. | Les frames suspendues. |

## 5. Définitions E1195 et suivantes, et théorèmes A945 et suivants

Les signatures élaborées complètes sont à l'annexe A, produites par
`~/Downloads/spec3-b7c-work/tools/sigs.lean`. Espaces de noms : `Ern.ControlFlow.B7.Gen`,
`…B7.WitEvents`, `…B7.WitAnnex`, `…B7.WitEnv` ; `FrameCounter` et `headLink` dans
`Ern.ControlFlow.B7` ; `head_link_on_the_witnesses` dans `…B7.WitAnnex`.

### 5.1 Définitions

| Id | Module | Définitions |
|---|---|---|
| E1195 | Gen | réalisation `R0` : `At`, `Ev`, `mk`, `acc`, `sy`, `accs`, `begins`, `ends`, `structure Blk`, `Blk.raw`, `accBlk`, `real (lay) (s s' : SC) : Label → Blk`, `InFrag : Label → Bool` |
| E1196 | Gen | générateur : `num`, `blk`, `evs`, `graph (lay σ lbls att) : ListGraph (evs …).length Nat Nat Nat Nat` |
| E1197 | Gen | attributs : `syncOf`, `accOf`, `Plain`, `isCre`, `PreOK`, `RepOK`, `PostOK`, `OLt`, `PostShape` |
| E1198 | Gen | faits de trace : `CreMono`, `JoinAfter`, `After`, `TermLast` |
| E1199 | Gen | projection `proj (lay σ lbls att) : StepEvents (Fin (evs …).length)` |
| E1200 | WitEvents | `chk`, `labs`, `quietB`, `QuietFrom`, `linkB`, `pathB`, `sts`, `σw`, `lay`, `noAtt`, `Ew`, `Gw`, `Kw` |
| E1201 | WitEvents | `structure Negative rs i j r x y` (dix champs : `run`, `pair`, `excl`, `notConfined`, `first`, `left`, `right`, `loss`, `noHb`, `notOrdered`) |
| E1202 | WitEvents | séquences exactes `K`, `owner`, `retained`, `leftover`, `twoWitnesses`, `gated`, `ungated`, `mailbox`, `posted`, `lentByHandle`, `delegate15`, leurs suffixes `retainedX`, `leftoverX`, `gatedX`, `postedX`, `ungatedX`, les accès `wr`, `rd`, et les jumeaux `retainedT`, `leftoverT`, `delegate15T` |
| E1203 | WitAnnex | `runB`, `obs`, `fin`, `anchored`, `r1mC5`, `r1mT`, `r1mO4`, `a1`, `c5`, `why`, `itemReq` |
| E1204 | WitAnnex | séquences `w1owned`, `w1mail`, `sameFrame`, `aggPre`, `stored`, `sC5pre`, `carried`, `reborrowed`, `sameLocals`, `returned`, `bothReturned`, `noParam` |
| E1205 | WitEnv | `sameSet`, `holderRef`, `placeAt`, `authAt`, `EnvAt (s : S3) (e : Env) : Bool`, `envM1`, `envSr` |
| E1206 | WitEnv | `res`, `lastTbl`, `launchState`, `siteRun`, `needsRes`, `endsRes`, `NoBlockingAnchor` et son instance `Decidable`, `r1a1Site`, `r1a2Site`, `sNE`, `depIns` |
| E1207 | HeadLink | `headLink (s : SC) : Bool` |

Ce que les contrôles ne représentent pas :

- `real` : les pas atomiques, de mutex et `writeShared` (marqueur pur) ; aucune valeur, aucun `rf`.
- `EnvAt` : les modes et les suspensions, que R2 ignore aussi ; la correspondance du résultat de R2
  avec `Reached` (F8.2 (iii)).
- `r1a1Site` : le préfixe de l'enfant avant sa première synchronisation, les ressources créées par
  l'enfant, C22 par maillon.
- `r1a2Site` : les ancres transitives, les réancrages, §62.1, §62.2 et §62.5 au point de fin.
- `headLink` : les frames suspendues et l'invariant auxiliaire de reprise.

Habitation conjointe des prémisses : `CreMono`, `JoinAfter`, `After` et `TermLast` sont établies
sur toute `EncapRun` (`creMono_of_run`, `joinAfter_of_run`, `after_of_run`, `termLast_of_run`), et
les témoins de `WitEvents` en fournissent des exécutions concrètes (`chk_encapRun`).

### 5.2 Théorèmes

| Id | Module | Théorèmes, puis supports |
|---|---|---|
| A945 | Gen | supports de forme et d'ordre : `plain_mk`, `plain_acc`, `plain_sy`, `plain_val`, `accBlk_ok`, `accs_ok`, `begins_ok`, `ends_ok`, `quiet_ok`, `mapc_ok`, `real_ok`, `mem_num`, `getElem_mem_num`, `num_sorted`, `range_sorted`, `mem_evs`, `evs_sorted`, `idx_lt`, `origin_inj`, `blk_ok`, `raw_zone`, `raw_ok`, `ev_at`, `acc?_of`, `sync?_of`, `acc?_eq`, `sync?_eq`, `ev_plain`, `not_atomic`, `unitOf_none`, `rf_false`, `mo_false`, `eco_false`, `sw_fwd`, `posw_lt`, `hb_lt` |
| A946 | Gen | `gen_consistent` ; `gen_rfWF`, `gen_moTotal`, `gen_rmwAtomic`, `gen_coherence`, `gen_hbIrrefl`, `gen_noThinAirERN`, `gen_scConsistent` |
| A947 | Gen | `gen_orderLegal`, `gen_finitePast` |
| A948 | Gen | `run_consistent` ; `lstep_create`, `lstep_terminate_done`, `creMono_of_run`, `joinAfter_of_run`, `after_of_run`, `termLast_of_run` |
| A949 | Gen | `gen_corresponds`, `run_corresponds` ; `real_shape`, `role_pos`, `blk_shape`, `raw_rep`, `raw_post`, `post_role_unique`, `accBlk_rep_ctx`, `real_rep_ctx`, `real_rep_spawn`, `isCre_of_creates`, `creates_of`, `find_of`, `blk_rep`, `proj_ev`, `proj_start`, `proj_complete`, `ev_origin`, `start_sync`, `complete_sync`, `ev_rep`, `ev_of`, `ev_ctx`, `role_spawn`, `role_start`, `role_complete`, `role_join` |
| A950 | Gen | `pre_hb_child`, `proj_total` ; `mem_evs_at`, `real_pre_ctx`, `real_cre_post`, `acc_rep_iff` |
| A951 | Gen | `gen_erase` |
| A952 | WitEvents | `no_hb_of_quiet`, `negative_of`, `pairHandoff_of`, `handoffOrdered_of_list` ; `chk_head`, `chk_encapRun`, `step_mono`, `hb_quiet`, `posw_of_link`, `hb_of_path`, `run_of`, `hb_of_steps` |
| A953 | WitEvents | `retained_negative`, `leftover_negative`, `gated_negative`, `posted_negative`, `delegate15_negative` |
| A954 | WitEvents | `retained_twin`, `leftover_twin`, `gated_twin`, `delegate15_twin` |
| A955 | WitEvents | `ungated_transfer` |
| A956 | WitEvents | `corrQ4_gen`, `stepOrders_gen`, `corrQ1_fails_on_ungated` ; `proj_none` |
| A957 | WitAnnex | `r1m_refuses_the_moves_under_a_foreign_derivative` |
| A958 | WitAnnex | `r1m_and_the_entry_test_are_independent` |
| A959 | WitAnnex | `r1m_leaves_the_place_held_case_to_the_base` |
| A960 | WitAnnex | `posted_is_accepted_only_under_the_access_of_the_worker` |
| A961 | WitAnnex | `mailbox_in_four_situations` |
| A962 | WitAnnex | `reverse_order_and_transport` |
| A963 | WitAnnex | `emitted_reverse` |
| A964 | WitAnnex | `stored_owner_alone_is_refused_by_the_base` |
| A965 | WitEnv | `sibling_structures_emit_the_same_plans` |
| A966 | WitEnv | `witness_structures_against_their_states` |
| A967 | WitEnv | `entry_summary_and_promised_ends_read_from_the_site` |
| A968 | FrameCounter | `lstep_nF_le`, `run_nF_mono` ; `storeEff_nF`, `releaseEff_nF`, `opStepC_nF_le`, `transfersEff_nF` |
| A969 | HeadLink | `head_link_on_the_witnesses` |

Les identifiants A945 à A969 couvrent les 132 théorèmes écrits (contrôle par script sur l'annexe A).

## 6. Obligations

### 6.1 Bilan initial, recopié sans changement

Texte du premier rapport (en-tête), tel quel :

> Statuts : `proved`, `refuted`, `partial`, `open`, `blocking`, au sens du brief. Bilan des
> vingt-quatre obligations F8.1–F11.5 :
>
> | Statut | Nombre | Obligations |
> |---|---|---|
> | proved | 1 | F9.1 |
> | partial | 10 | F8.1, F8.2, F8.3, F8.5, F8.7, F9.2, F9.5, F9.6, F10.2, F11.5 |
> | open | 13 | F8.4, F8.6, F8.8, F9.3, F9.4, F10.1, F10.3, F10.4, F10.5, F11.1, F11.2, F11.3, F11.4 |
> | refuted | 0 | — |
> | blocking | 0 | — |
>
> Cibles séparées (§6.2) :
>
> | Cible | Statut |
> |---|---|
> | F9.a | refuted, témoins exacts |
> | F9.b | partial |
> | F9.c | open |
> | F9.d | partial |
> | lemme de route | open |
> | premier lemme du handle | open |
> | second lemme du handle | open |
> | énoncé naïf du handle | refuted |

Puis le texte intégral du §6 du premier rapport (« 6.1 F8.1 à F11.5 » et « 6.2 Cibles séparées »),
recopié ligne à ligne en citation ; ses titres gardent leur numérotation d'origine. Contrôle
mécanique : les lignes citées, préfixe « > » retiré, sont égales aux lignes 659 à 924 de `formal/reports/spec3-b7.md`.

> ### 6.1 F8.1 à F11.5
>
> Nature du résultat : noyau, élaboration, discipline, correspondance, réalisation ou composition.
> Classe : cible universelle (U), résultat conditionnel (C), instance calculée (I) ou recherche
> bornée (B).
>
> **F8.1 — Élaborateur de site de lancement (B7.1, B7.3, B7.4). Statut : partial.**
>
> - *Énoncé élaboré.* `elabSite (s : Site) : Plan := prelude s ++ [launchItem s] ++ witnessEnds s`.
> - *Établi :*
>   - `mem_elabSite` : tout item vient de l'évaluation, des marques `admission` et `commitBegin`, des
>     retraits, des acquisitions, du lancement ou des fins de témoins ;
>   - (i) les rôles sont produits depuis l'opération et l'occurrence (`elab_reserve`, `elab_finish`,
>     `elab_witness`). Une réservation est l'O1 `Observe` `.derive o.prov o.fp .observe` de
>     l'occurrence `k.occ`, indexée `⟨s.proto, s.act, k.occ⟩` ;
>   - (iii) `End7` n'a que les quatre fins, et `elab_finish` lie `replace` à un retrait, `yield` à
>     `observeAccess` ;
>   - (v) l'indexation par protocole, activation et occurrence. L'autorité fraîche est `resRef` ;
>   - (ii), partiellement : `Ref.res_made` et `Ref.res_beyond` établissent la résolution sans défaut.
>     Sur les plans émis des témoins, `launch_items` fixe l'indice du lancement.
> - *Non établi :*
>   - (ii) sur tout préfixe exécuté ;
>   - (iv) la non-réutilisation d'une réservation comme fournisseur ou ancre ;
>   - les huit familles de B6.15.2 ;
>   - Transferability et Shareability (C9, S1 §29) ;
>   - la cohérence à la publication.
> - *Sites élaborés par les témoins :*
>   - opérandes nommés en positions `ObserveAccess`, `ModifyAccess` et `MoveValue` ;
>   - C4 (sans paire) et C5 ;
>   - une et deux sources par valeur ;
>   - source propriétaire d'une allocation possédée ;
>   - autorité stockée, déclarée dans l'environnement avec un holder place.
> - *Non élaborés :* receveur (`recv` vaut toujours `none`), copie, accès implicites (`impl` vide),
>   production imbriquée, environnement capturant B6, agrégat à champs frères, liste de remplacement
>   vide, dépendance, devoir et pin. Les dépendances des témoins sont des requêtes déclarées, hors
>   site.
> - *Résumé d'entrée :* le champ `needs` des sites de témoins est vide. R1-A.1 est lu par `R1A1At`
>   avec des besoins donnés à part.
> - *Régression :* `observe_reservation_of_the_owner_blocks_a_modify_of_its_storage`, sur plan émis.
> - *Nature :* élaboration. *Classe :* U partielle et I.
>
> **F8.2 — Projection R2 (B7.3, B7.6). Statut : partial.**
>
> - *Établi :*
>   - (i) point fixe : `r2_spec`, clôture, contient `L0`, minimalité. La terminaison vient de la
>     définition par carburant ;
>   - (ii) `r2_witness` : ajouter un témoin tenu par une frame ne change pas `r2`.
> - *Non établi :*
>   - (iii) la couverture de `cap` de l'enfant par la projection de plan. Côté état, `cap_covered`
>     donne `cap s reg c l ≠ none → ∃ a, Reached s c a ∧ l ∈ s.flat.afp a`. La correspondance de
>     `Reached` avec `r2` et `spawnValEff` reste ouverte ;
>   - (iv) et (v), ni énoncés ni prouvés.
> - *Instances sur plans émis :* `gated` contre `ungated`, `H` puis `X` contre `X` puis `H`, les trois
>   formes d'emprunt préexistant, le recouvrement direct, et le holder qui expose une origine.
>   `gated` est obtenu par l'élaborateur retiré `elabRetired`, déclaré incorrect.
> - *Non construit :* le refus d'O6.3.
> - *Nature :* élaboration et noyau. *Classe :* U et I.
>
> **F8.3 — R1-A.1, droits entrants (B7.2.2). Statut : partial.**
>
> - *Établi :*
>   - (ii) stabilité, `cap_stable` :
>     `DDSound ks.toK → StaticsOK statics → EncapsulatedTrace … (SC.ofS3 (S3.init statics), [], []) lbls st → EncapsulatedTrace … st seg st' → (∀ lbl ∈ seg, lbl.requester ≠ c) → ∀ l, capRank (cap st.1 st.2.1 c l) ≤ capRank (cap st'.1 st'.2.1 c l)`.
>     La preuve procède par `local_loss` et induction sur le segment. Les prémisses sont habitées
>     par `stability_after_reborrowed` ;
>   - (iii) pont vers l'exercice : `exercisable_of_capAttr` (`s.stk c = [f] → CapAttr s reg c a m →
>     (s.view c).ExercisableAt a m`), et `entry_exercisable` et `entry_exercisable4` sur l'état
>     d'entrée de C5 et de C4.
> - *Non établi :*
>   - le contrôle pur sur le plan. `R1A1At` est un test d'état (DL11) ;
>   - (i) l'adéquation et sa réciproque ;
>   - (iv) les maxima multiples ;
>   - (v) la distinction des ressources créées par le corps.
> - *Instances :* les cinq régressions B7W2 de F8.3.
> - *Recherche bornée :* non redérivée, rejouée en tâche 0 seulement (§1.4).
> - *Nature :* noyau et discipline. *Classe :* C et I.
>
> **F8.4 — R1-A.2 et P4 (B7.2.1, B7.2.3). Statut : open.**
>
> - *Obstacle :* ni `AvailableAnchor`, ni R1-A.2, ni la dérivation de §62.1–5 au point de fin ne sont
>   posés.
> - *Redérivé au noyau seulement :*
>   - `dependency_on_the_parameter_blocks_its_release_only` ;
>   - `dependency_taken_by_a_third_context_blocks_the_release` ;
>   - `dependency_taken_by_identity_blocks_the_release_of_the_handle` ;
>   - la première sonde, `release_of_the_parameter_under_a_kept_observation`.
> - *Receveur :* les étapes suivantes du processus B7.
>
> **F8.5 — R1-M (B7.33, B7.30–32, B7.2.4). Statut : partial.**
>
> - *Contrôle posé :* `r1mSpawnVal`, `r1mTransfers` et `r1mAt` (DL10).
> - *Établi :*
>   - (iii) `r1m_reads_activity`. Si deux états ne diffèrent que par des champs d'autorité autres
>     que `active`, `origin`, `holder` et `footprint`, avec mêmes frames et même pile de `c`,
>     `ForeignOver` se transporte : le mode effectif n'est pas lu ;
>   - (iv) le tableau des trajectoires (§8), sur plans émis ;
>   - (ii) instances : `stored_right_does_not_follow_a_moved_owner` (refus C5 et O4, ordres d'ancres
>     sur l'image candidate) et la variante « C5 et holder transporté »
>     (`holder_moved_with_its_owner` : deux ordres, ancres vraies, `cap` `Modify`, R1-M passe).
> - *Non établi :*
>   - (i) la correspondance de la fermeture avec la propriété réelle ;
>   - la variante « O4 et holder transporté » ;
>   - la distinction §63.6 / §63.7 pour O4 ;
>   - (v) le déplacement accepté vers la même frame ou une ancêtre, non exhibé.
> - *Nature :* discipline. *Classe :* contrôle pur, C et I.
>
> **F8.6 — Admission et engagement (B7.4, B7.7–8). Statut : open.**
>
> `abortPlan_spec` fixe la forme du plan d'abandon : O3 des réservations dont l'occurrence précède
> `j`, en ordre inverse. Rien n'est établi sur les états :
>
> - ni l'interférence légale entre deux opérations ;
> - ni le résultat de retrait de B5 ;
> - ni les cas CF-T31, CF-T38, B7-T01, B7-T07 et B7-T08.
>
> *Obstacle :* aucune représentation des préparations récupérables, de l'interface de lancement ni du
> résultat de retrait de B5 n'est posée. *Receveur :* les étapes suivantes du processus B7.
>
> **F8.7 — Succès de référence en un pas (B7.5 ; C4, C5). Statut : partial.**
>
> - *Établi :*
>   - `phases_iff` : `phases k s c ps ls vs = .ok fin ↔ SpawnValPre k s c ps ls vs ∧ fin = spawnValEff s c ps ls vs`, dans les deux sens, pour tout état ;
>   - `phases4_iff`, son analogue pour C4 avec `SpawnPre` et `spawnEff` ;
>   - `phases_error` : un échec implique `¬SpawnValPre` ;
>   - chaque contrôle est relié à son champ de `SpawnValPre` (`createPhase_ok`, `transferPhase_ok`,
>     `selfLockChecks_ok`, `valTransfersPre_split`) ;
>   - C22 est tenu à part dans le lanceur (`EncOK`) et R1-M à part (`R1M`). Tous deux restent hors
>     de l'équivalence.
> - *Non établi :*
>   - l'inexerçabilité de l'origine depuis la nouvelle frame ;
>   - la mise à jour de `V`, `StoredInv`, et le transport des registres et des devoirs ;
>   - la caractérisation, par `PhaseFail`, de la première phase en défaut. `phases_error` ne dit que
>     l'échec.
> - *Régression :* `moved_environment_exposes_the_origin_of_a_parameter`, voir l'écart au §10.
> - *Nature :* noyau et correspondance. *Classe :* U et C.
>
> **F8.8 — Préfixes d'échec, d'annulation et d'arrêt (B7.7–8). Statut : open.**
>
> Rien n'est construit : ni rollback, ni snapshot, ni préfixe d'arrêt global. *Obstacle :* la
> relation sur les préfixes d'événements d'un pas composé (C28) demande la réalisation de F10.1,
> non construite, et F8.6. *Receveur :* les étapes suivantes du processus B7.
>
> **F9.1 — Réfutations dans la livraison, F9.a (B7.30–32). Statut : proved (instances).**
>
> - *`movedOwner` et `movedByCall`,* sur plans émis : tous les pas réussissent (15 et 12). Le
>   worker écrit `H` après le déplacement. Pour `movedByCall`, la sortie de la frame appelée est
>   ensuite refusée. On établit `pf … 3 = some 3`, `ancF … 3 2 = false` et
>   `anch … = true`, plus l'`EncapsulatedTrace` de l'exécution prolongée de l'écriture.
> - *`posted`,* idem : lecture du worker en 25 pas, `pf … 6 = some 3`, `ancF … 3 2 = false`, ancres
>   et encapsulation.
> - *`access_to_a_local_is_not_stored_above_its_frame`.*
> - *Domaine :* états internes atteignables depuis `f0`, registres vides, C10 hors domaine.
> - *Écart sur `posted` :* §10.
> - *Nature :* noyau. *Classe :* I.
>
> **F9.2 — `H-FrameHistory`, F9.b (B7.33). Statut : partial.**
>
> - *Établi :*
>   - `frame_history_state` (`frames.Nodup`, `getLast? (stk W) = some w0`, `g ∉ stk W`, `w0 < g`,
>     `f ∈ stk W ⊢ ¬ancestorC g f`) ;
>   - `frame_history_run`, sur tout `LRun` depuis `S3.init` sous `DDSound` et `StaticsOK` ;
>   - `lstep_initial` : la frame initiale d'un contexte vivant avant et après un pas est inchangée.
> - *Ouvert :*
>   - le lien historique « entrée après la création de W ⇒ identité > w0 » (DL12) : monotonie de
>     `nF` et fraîcheur des frames nouvelles, par `LStep` ;
>   - sa composition sur les préfixes.
> - *Nature :* noyau. *Classe :* U partielle.
>
> **F9.3 — Lemme de route (B7.33 ; S1 §43, §44). Statut : open.**
>
> Non énoncé. *Obstacle :* le lien entre feuille couverte et ancre effective, et la composition de
> §44 le long d'une chaîne de holders, ne sont pas posés. *Receveur :* les étapes suivantes du processus B7.
>
> **F9.4 — `H-HeadLink`, F9.c (B7.33). Statut : open.**
>
> Ni l'examen par famille, ni l'invariant de reprise, ni l'instance mutex n'ont été faits.
> *Obstacle :* le brief place F9.2 et F9.3 avant F9.4 ; F9.2 n'est que partiel et F9.3 est ouvert.
> *Receveur :* les étapes suivantes du processus B7.
>
> **F9.5 — Les trois pools, F9.d (B7.34–37). Statut : partial.**
>
> - *Instances :*
>   - configuration 1 : `posted` admise par le noyau et refusée par R1-M
>     (`posted_is_refused_by_r1m`) ;
>   - cession directe `d_i` et réemprunt `r_i` : `kept_origin_of_the_parameter_is_no_obstacle` ;
>   - sortie interdite et survie valide : `creating_frame_does_not_exit_…` et `child_survives_…`.
> - *Non établi :* configurations 2 et 3, protocole de B7.35, NNE, réutilisation de pile et worker
>   physique.
>
> **F9.6 — Handle minimal H1–H5 (B7.38–40). Statut : partial.**
>
> - *Construit :* le handle (`lentByHandle` : `d0` stockée par O8 dans la place du handle, `d1`
>   cédée), et les contre-exemples de l'énoncé naïf avec leurs jumeaux. Voir `view_left…`,
>   `dependency_left…`, `dependency_taken_by_identity…`, `delegate_that_released…`, et les deuxième
>   et troisième sondes.
> - *Non établi :*
>   - H1–H5 comme contrats purs ;
>   - le terminator `join(end self)` ;
>   - le premier et le second lemme.
> - *Nature :* noyau. *Classe :* I.
>
> **F10.1 — Réalisation et générateur (B7.23–25). Statut : open.**
>
> Aucune réalisation à plusieurs événements par pas. *Obstacle :* les effets physiques de chaque
> opération du fragment, leur ordre interne et leur projection vers les événements de la base ne sont
> pas fixés. *Receveur :* les étapes suivantes du processus B7.
>
> **F10.2 — Négatifs et jumeaux (B7.26–29). Statut : partial.**
>
> - *Établi :* l'encapsulation propre de `posted`, `retained`, `leftover` et `gated`, et du délégué
>   (`runs_of_the_negatives_are_encapsulated_traces`). Pour tout script, `encap` donne
>   l'`EncapsulatedTrace` du préfixe accepté.
> - *Ouvert :* événements, `FirstCompatible`, `hb` et `HandoffOrdered`.
> - *Écart :* les séquences sont celles des plans émis, pas les séquences exactes de `B7W1` (§10).
>
> **F10.3, F10.4, F10.5 — Chaînes d'ordre, mutex, atomiques. Statut : open.**
>
> Non abordées. *Obstacle :* le brief place F10.1 avant F10.2 à F10.5, et F10.1 est ouvert. Les
> instances mutex et atomiques de la machine de référence n'ont pas été construites dans cette passe.
> *Receveur :* les étapes suivantes du processus B7.
>
> **F11.1 — Attente et non-activation. Statut : open.**
>
> Seule instance observée : un `join` sur une tâche vivante non terminée rend `wait`
> (`observed_completion_does_not_give_the_release`). La conservation de la requête et de la
> continuation n'est pas établie. *Obstacle :* le lanceur s'arrête à la première non-activation et ne
> modélise ni la requête pendante ni sa reprise. *Receveur :* les étapes suivantes du processus B7.
>
> **F11.2, F11.3, F11.4 — Statut : open.**
>
> Non abordées. *Obstacles :*
>
> - F11.2 : aucun signal d'annulation n'est représenté ;
> - F11.3 : ni `OutstandingUse` ni le transport des devoirs ne sont représentés ;
> - F11.4 : les objets du domaine indépendant de B1 P35 ne sont pas raccordés.
>
> *Receveur :* les étapes suivantes du processus B7.
>
> **F11.5 — Bilan (B7.41, annexes A et D). Statut : partial.**
>
> Le bilan figure aux §11 et §15. Il n'exerce pas CF-T28 à CF-T30, et la plupart des lignes de
> B7.41 ne reçoivent aucune contribution.
>
> ### 6.2 Cibles séparées
>
> - **F9.a — refuted.** L'énoncé « exercice courant sur une leaf ⇒ ascendance de sa place, dans tout
>   état interne atteignable » est réfuté par trois témoins exacts du §6.1 F9.1 : `movedOwner`,
>   `movedByCall` et `posted`.
> - **F9.b — partial.** Voir F9.2.
> - **F9.c — open.** Voir F9.4, obstacle et receveur compris.
> - **F9.d — partial.** Voir F9.5.
> - **Lemme de route — open.** Voir F9.3, obstacle et receveur compris.
> - **Premier lemme du handle — open.** *Obstacle :* H1 à H5 et le terminator `join(end self)` ne
>   sont pas posés. *Receveur :* les étapes suivantes du processus B7.
> - **Second lemme du handle — open.** *Obstacle :* il se pose sous la correspondance événementielle
>   de F10, ouverte. *Receveur :* les étapes suivantes du processus B7.
> - **Énoncé naïf du handle — refuted.** L'énoncé est : « dans tout état où C8 de la tâche réussit,
>   l'O3 de `d0` a un pas `ok` ». Contre-exemples :
>   - `view_left_in_the_storage_of_the_creator` ;
>   - `dependency_left_in_the_storage_of_the_creator` ;
>   - `dependency_taken_by_identity_blocks_the_release_of_the_handle` ;
>   - `observed_completion_does_not_give_the_release` ;
>   - `release_of_the_handle_from_a_nested_frame` ;
>   - `release_of_the_handle_under_an_observation_of_its_holder`.
>
>   Chacun a son jumeau dans le même théorème.

Écarts entre ce bilan et la colonne « Acquis » du brief complémentaire : aucun sur les statuts.
Deux obstacles du premier rapport sont faux et rectifiés au §13 (F9.4 ; F10.3 à F10.5).

### 6.2 Bilan cumulé

Pour chaque obligation : statut avant et après, ce que le complément établit (avec théorèmes et
module), puis chaque reste avec son destinataire et sa clause. Les énoncés élaborés sont à
l'annexe A ; les cibles hors dépôt, dans `~/Downloads/spec3-b7c-work/targets/targets.lean` (code 0,
journal `logs/targets.log`).

Abréviations des destinataires :

- **L** : « Spec 3, reconstruction de référence, B7 », suivi de l'obligation, du sous-but et de la
  clause (cadrage §§8.3 et 9.2, étape globale 6, sous réserve de validation normative) ;
- **S2-E** : Spec 2, registre `External Contracts and Proof Boundaries` ;
- **S2-I** : Spec 2, registre `Internal Verification Targets` ;
- **EX-nn** : interface de l'annexe C de la conception, avec ses Specs et son statut.

| Obligation | Avant | Après |
|---|---|---|
| F8.1 | partial | partial |
| F8.2 | partial | partial |
| F8.3 | partial | partial |
| F8.4 | open | partial |
| F8.5 | partial | partial |
| F8.6 | open | open |
| F8.7 | partial | partial |
| F8.8 | open | open |
| F9.1 | proved | proved |
| F9.2 | partial | partial |
| F9.3 | open | open |
| F9.4 | open | partial |
| F9.5 | partial | partial |
| F9.6 | partial | partial |
| F10.1 | open | partial |
| F10.2 | partial | partial |
| F10.3 | open | partial |
| F10.4 | open | partial |
| F10.5 | open | partial |
| F11.1 | open | open |
| F11.2 | open | open |
| F11.3 | open | open |
| F11.4 | open | open |
| F11.5 | partial | partial |

#### Lot C1 — Événements et synchronisation

**F10.1 — Réalisation et générateur. open → partial.** Nature : réalisation et correspondance.
Classe : U sous prémisses, et I.

- *(a) Réalisation bornée.* `Gen.real lay s s' : Label → Blk` (E1195), un bloc par pas : zone `pre`,
  représentant, zone `post` (DL13). O9 et O10 : un accès par feuille ; O4 : lectures des feuilles de
  la source, écritures des feuilles de la destination, marqueur de perte ; O8 : écritures du
  holder, marqueur ; O6, O14 et O7, O13 : marqueur et événements de validité ; C4 et C5 :
  validité des nouveaux locaux, lectures et écritures de construction de chaque transfert, marqueur
  de perte, `spawn(c)`, puis `start(c)` de l'enfant ; C7 : marqueur, fins de validité,
  `complete(c)` ; C8 : `join(d)`. Les tentatives sans pas réussi sont des lectures déclarées
  (`att`) ajoutées après le pas (`blk`). Bornes : `InFrag` exclut `writeShared`, les atomiques et le
  mutex, réalisés par un marqueur pur ; aucune valeur, aucun `rf`, aucun `mo` ; les octets sont
  donnés par `lay`.
- *(b) Générateur.* `evs`, `graph` (E1196) : numérotation par pas puis position (`origin = ⟨i, p⟩`,
  carte de provenance), `po` par contexte et indice, `sw` de `spawn` à `start` et de `complete` à
  `join` (C32). `origin_inj`, `evs_sorted`, `mem_evs` : la carte est injective et ordonnée.
- *(c) Cohérence, chaque condition à part, pour tout graphe engendré.* `gen_rfWF`, `gen_moTotal`,
  `gen_rmwAtomic`, `gen_coherence`, `gen_hbIrrefl`, `gen_noThinAirERN`, `gen_scConsistent`, puis
  `gen_consistent`, sous `CreMono` et `JoinAfter` ; `gen_orderLegal` et `gen_finitePast` sans
  prémisse. `run_consistent` : les trois sur toute `EncapRun`, prémisses déchargées par
  `creMono_of_run` et `joinAfter_of_run`. Aucun filtrage par la conclusion. Non-vacuité des
  conditions `rf`, `mo`, RMW : vacuité assumée, le fragment n'a ni lecture de valeur ni atomique.
- *(d) Projection et correspondance.* `proj` (E1199) : un représentant par pas, `start` et
  `complete` séparés. `gen_corresponds` (K1–K4) sous `CreMono`, `After`, `TermLast` ;
  `run_corresponds` sur toute `EncapRun` ; `proj_total`. Domaine : `corrQ4_gen` pour tout graphe
  engendré ; `stepOrders_gen` vrai par vacuité (aucun événement atomique) ; `corrQ1_fails_on_ungated`
  : la lecture physique du transfert de `ungated` (événement 10) n'est l'image d'aucun pas, donc
  `CorrQ1` échoue pour toute donnée d'accès. Ce que la projection perd : tout accès autre que le
  premier d'un pas composé, les événements de validité, les marqueurs non représentants, les
  tentatives.
- *(e) Ordre interne.* `pre_hb_child` : tout événement de la zone `pre` d'un pas de création est
  `hb`-avant tout événement de l'enfant. `ungated_transfer` : lecture 10 `po`-avant la perte 12,
  écriture de construction 11 `po`-avant `spawn` 13, perte et lecture `hb`-avant l'écriture 15 de
  l'enfant, `r = i = 6`.
- *(f) Effacement.* `gen_erase` : `erasePure` du graphe engendré est cohérent, de passé causal fini,
  et `hb` y coïncide avec `hb` sur les événements non purs, sous `CreMono` et `JoinAfter`.
- *(g) Non-vacuité.* Pour chaque paire visée en F10.2, les deux événements existent (`left`,
  `right`, `loss` de `Negative` ; premiers conjoints des jumeaux).
- *Restes.*
  - Réalisation de `writeShared`, des atomiques et du mutex ; valeurs et `rf` contraint ; une
    tentative qui lit un contrôleur. Maillon manquant : R0 ne construit aucun événement de
    contrôleur ; la base en donne le contrat relationnel, `Realizes` (`ConcurrencyModel.Controller`),
    que rien ne relie au générateur. Destinataires : S2-E `OB-C05` et `OB-C20` ; S2-I
    `OB-C26` pour `EventConsistent` avec unités atomiques ; EX-19 (Specs 8, 10, 11, 13, ouvert).
  - Justification par la réalisation de la classification pure des marqueurs : S2-E `OB-C19`.
    Volet abstrait de l'effacement : établi sur le fragment par `gen_erase`, S2-I `OB-C19`.

**F10.2 — Négatifs et jumeaux. partial → partial.** Nature : correspondance. Classe : I.

- *Séquences exactes (DL15), rejouées étiquette par étiquette (§1.4).* `Negative rs i j r x y`
  (E1201) rassemble : exécution acceptée, `ConflictPair`, `ExclusivePair`, feuille non confinée,
  `FirstCompatible … r`, existence des trois événements, absence de `hb` de la perte vers `j`,
  `¬ HandoffOrdered`.

  | Négatif | Paire (i, j) | `r` | Théorème |
  |---|---|---|---|
  | `retained` | (7, 9), écriture puis lecture de la feuille 3 | 8 | `retained_negative` |
  | `leftover` | (7, 9) | 8 | `leftover_negative` |
  | `gated` | (8, 10) | 9 | `gated_negative` |
  | `posted` | (10, 14), feuille 6 | 11, dérivation `Observe` avant O8 et O3 | `posted_negative` |
  | délégué, préfixe de quinze requêtes | (9, 14) | 10 | `delegate15_negative` |

  Pour `posted`, la première perte pertinente est déterminée sur l'exécution : la dérivation
  `Observe` du pas 11, avant l'O3. Le défaut de `hb` est prouvé par `no_hb_of_quiet` : aucune
  arête ne sort du contexte de la perte après elle.
- *`ungated`.* Accès physique du transfert, paire, `r = i`, ordre interne : `ungated_transfer`
  (voir F10.1 (e)).
- *Jumeaux.* `retained_twin`, `leftover_twin`, `gated_twin` (sur `ungated`), `delegate15_twin` :
  exécution acceptée, paire, `FirstCompatible`, `hb` de la perte vers la lecture ou l'écriture,
  puis `HandoffOrdered` complet. La complétude vient de `handoffOrdered_of_list` : `PairCheck`
  décidé établit que la liste donnée contient toutes les paires en conflit de l'exécution.
- *Restes.*
  - `HandoffOrdered` sur les plans admis, en universel. Obstacle : il faut l'ordre réel sur toutes
    les paires d'un plan émis et un pont de correspondance justifié ; le fragment n'a pas le mutex.
    Destinataire : L, F10.2, C46 ; S2-I `OB-C25`.
  - B7-T97, jumeau événementiel de `posted` : ouvert. Obstacle constaté : sur la séquence d'origine,
    le contexte 2 ne termine pas et le contexte 0 ne sort pas de sa frame après le composite ; aucune
    synchronisation justifiée n'ordonne la perte avant la lecture. Destinataire : L, F10.2, C46 ;
    S2-I `OB-C25`.
  - Variantes émises : toujours couvertes par `runs_of_the_negatives_are_encapsulated_traces`
    (C51.1) seulement ; aucun énoncé d'événements sur les plans émis.

**F10.3 — Chaînes d'ordre. open → partial.** Nature : correspondance. Classe : U sous prémisses,
et I.

- *Transmission.* `pre_hb_child` (U, sous `CreMono`, `After`, `TermLast`).
- *Restitution.* Instances : chemins `complete(2)`, `join(2)` dans `delegate15_twin`, `start` dans
  `retained_twin` et `leftover_twin` (`hb_of_steps`, `hb_of_path`).
- *Restes.*
  - Mutex : ligne non construite ; le fragment réalise le mutex en marqueur. Destinataires : S2-I
    `OB-C04` et `OB-C05` (volet abstrait), S2-E `OB-C05`.
  - Validité et `VSource` confronté à `fixS`, `SrcStep`, `InitEligible`, `SrcInit`, `Justified`,
    `SyncCorr`. Ces six définitions existent dans `Ern.ControlFlow.SyncSource` (bloc B1), sur les
    exécutions `ObsRec` du modèle d'évaluation de B1. `VSource` n'est défini par aucun module du
    dépôt (`grep -rn` sur `formal/Ern` ; `#check_failure VSource`). Maillon manquant : un pont des
    exécutions du lanceur B7 (`Rec7`) vers les `ObsRec` de B1, puis la définition de `VSource`.
    Instanciation de `PC` d'`Accepted` et lien vers `SyncOrdered` : non posés. Destinataires : L,
    F10.3, B7.26–29 ; S2-I `OB-C11` et `OB-C25`.

**F10.4 — Mutex. open → partial.** Nature : noyau, par la base. Classe : U. Aucune déclaration
nouvelle.

- *Établi par la base, cité et vérifié à `H7c`* (`targets.lean`, `#check` et `#print axioms`) :

  | Sous-but | Théorème de la base | Axiomes |
  |---|---|---|
  | C13, création et invariants | `newMutex_establishes` | `[propext, Quot.sound]` |
  | C15, `deriveSync` | `deriveSync_outcomes` | `[propext, Quot.sound]` |
  | C16, trois classes | `acquire_classes` | `[propext, Classical.choice, Quot.sound]` |
  | C17 | `unlock_outcomes` | `[propext, Classical.choice, Quot.sound]` |
  | C18 | `resetLock_outcomes` | `[propext, Classical.choice, Quot.sound]` |
  | C12, C16–C18, grant gardé hors protocole | `grant_keep` | `[propext, Quot.sound]` |
  | C48, C49, `sw` et `LockOrder` | `lock_order_direct`, `acquire_rf_source`, `acquire_sw`, `rf_no_between` | `[propext]` ou `[propext, Quot.sound]` |

  Les trois `Classical.choice` sont ceux de la base (origines de la comparaison initiale) ; aucune
  déclaration B7 ne les emploie.
- *Restes.* Les onze conditions de C13 une à une, C14, C12 et C21, C17 dans ses deux états, CF-T36
  à trois niveaux, C18 avec un grant inactif enregistré, grant abandonné, grant vivant après
  mouvement, chaîne et contrôleur (C22.6), interruption de C48 sur un graphe engendré.
  - *Maillon manquant pour les instances B7 :* le lanceur n'a aucune requête de mutex. `Req` n'a
    que `k`, `spawn`, `spawnVal`, `term` et `join`, et `step7` garde le registre de synchronisation
    (`step7_sound`). Les témoins de la base (`WitnessMutex`, `WitnessLock`) portent sur `LStep`
    directement ; ils n'ont pas été raccordés aux trajectoires B7.
  - *Volet graphe :* le générateur réalise les pas de mutex par un marqueur pur ; ni contrôleur, ni
    publication, ni `LockEdge`.
  - *Destinataires :* L, F10.4, C13–C18, C21, C22.6, C48 ; S2-I `OB-C04` et `OB-C05` ; S2-E
    `OB-C05` et `OB-C08` ; EX-16 (Specs 4, 10, ouvert).

**F10.5 — Atomiques et CAS. open → partial.** Nature : noyau, par la base. Classe : U. Aucune
déclaration nouvelle.

- *Établi par la base, cité et vérifié à `H7c`* (`targets.lean`, `#check` et `#print axioms`) :

  | Sous-but | Théorème de la base | Axiomes |
  |---|---|---|
  | table de C40, décidable et exhaustive | `order_rows`, `rows_agree_orderOK` | `[propext]` |
  | refus hors table | `order_out_of_row_rejected`, `atomic_order_rejected` | `[propext, Quot.sound]` |
  | indépendance des deux ordres du CAS | `cas_orders_independent` | `[propext]` |
  | succès du CAS et du `writeShared` atomique par O11 | `cas_success_conservative`, `atomic_success_is_o11`, `writeShared_conservative` | `[propext, Quot.sound]` |
  | échec du CAS par l'observation `readShared` (C37) | `cas_failure_case` | `[propext, Quot.sound]` |
  | C37, `readShared` | `readShared_case` | `[propext, Quot.sound]` |
  | store composite et régions mixtes (C38) | `multi_atomic_rejected`, `mixed_rejected` | `[propext, Quot.sound]` |

- *Restes.* O9 et O10 sous C42 (la règle est posée dans la base, `OrdinaryAtomicOK` de
  `SafeTrace`, sans instance B7 ni théorème cité ici) ; store vide ; feuille atomique de taille
  nulle ; `Confined` ; `rf` contraint par le modèle ; contrat de C34 distinct de la causalité
  finie.
  - *Maillon manquant pour les instances B7 :* le lanceur n'a aucune requête atomique ni
    `readShared`, et ne dispatche pas `writeShared` (`kDispatched` le rend `unsupported`).
  - *Volet graphe :* le fragment ne réalise aucun atomique ; `stepOrders_gen` est vrai par vacuité.
  - *Destinataires :* L, F10.5, C35–C42 ; S2-I `OB-C23` et `OB-C28` ; S2-E `OB-C28` ; EX-23 (Specs
    4, 10, ouvert).

#### Lot C2 — Contrôles de la discipline

**F8.1 — Élaborateur de site. partial → partial.**

- *Apport.* Règle 4 : `entry_summary_and_promised_ends_read_from_the_site` exerce un site dont
  `needs` et `ends` sont non vides (`sNE`), avec le résumé lu depuis le site et la table du plan
  exécuté ; `launchIdx` = [5], `endsRes` = `some [4]`. Règle 5 :
  `witness_structures_against_their_states` (24 conjoints, §8) ;
  `sibling_structures_emit_the_same_plans` : les structures corrigées émettent les mêmes plans.
- *Restes.* (ii) sur tout préfixe exécuté ; (iv) ; les huit familles de B6.15.2 ; sites non
  élaborés (receveur, copie, implicites, production imbriquée, environnement capturant, agrégat à
  champs frères, liste de remplacement vide, dépendance, devoir, pin). Obstacle : l'élaborateur ne
  représente pas ces formes. Destinataires : L, F8.1, B7.1, B7.3, B7.4 ; Transferability et
  Shareability : S2-E `OB-C07`, EX-01 (Spec 4, ouvert) ; résumé de signature : EX-21 (Specs 4, 6,
  9, ouvert).

**F8.2 — Projection R2. partial → partial.**

- *Apport.* `EnvAt` (E1205), contrôle décidable de la structure déclarée contre l'état (règle 5),
  sur tous les pré-états des plans émis des témoins. Trois écarts constatés (§14).
- *Restes.* (ii) ; (iii) couverture `cap s′ reg c l ≠ none ⇒ l` dans la projection ; (iv) ; (v).
  Obstacle de (iii) : la correspondance de `Reached` avec `r2` et `spawnValEff` n'est pas prouvée ;
  `EnvAt` en donne la prémisse d'interface, pas la conclusion. Destinataires : L, F8.2, B7.3 « R2 »,
  B7.6 ; S2-E `OB-C09` pour le passage par valeur.

**F8.3 — R1-A.1. partial → partial.**

- *Apport.* `r1a1Site pre ins s c` (E1206) lit `needs` sur le site via la table du plan exécuté, à
  l'état qui suit l'item de lancement. Contraste discriminant (B7-T99) : `[(P 1, Modify)]` passe,
  `[(P 2, Observe)]` refuse.
- *Restes.* Contrôle pur sur le plan seul : non défini (`r1a1Plan`, nom provisoire, échoue à
  l'élaboration). Maillon manquant : une projection des fournisseurs calculée sur le plan sans
  exécution. (i), (iv), (v) ;
  recherche bornée non redérivée dans les modules. Destinataires : L, F8.3, B7.2.2 ; EX-21.

**F8.4 — R1-A.2 et P4. open → partial.** Nature : noyau et contrôle. Classe : I.

- *Apport.* `NoBlockingAnchor` : clause directe de S1 §62.3–4 (`ReleasePre.anchors`) ;
  `r1a2Site pre ins s` : pour chaque fin promise du site, aucun ancrage direct bloquant juste après
  le lancement. `entry_summary_and_promised_ends_read_from_the_site` : sans dépendance, passe ;
  avec la dépendance prise avant le lancement (`depIns`), refuse ; sans fin promise, passe. Au
  noyau, l'O3 du paramètre par l'enfant est refusé (8, `refused`) et la fin par C7 reste acceptée
  (10, `done`).
- *Restes.* `AvailableAnchor`, nom de la conception, n'est défini par aucun module du dépôt
  (`grep -rn` sur `formal/Ern` ; `#check_failure`).
  Maillon manquant : l'inventaire des autorités actives des frames ascendantes comme contrôle pur.
  Ancres transitives, réancrages, §62.1, §62.2 et §62.5 au point de fin, B7-T12 et sa fin O13.
  Destinataires : L, F8.4, B7.2.1, B7.2.3, S1 §62 ; EX-03 (Specs 4, 6, ouvert).

**F8.5 — R1-M. partial → partial.**

- *Apport.* R1-M sur les séquences d'origine, lanceur `runB` (DL16) : les quatre théorèmes de
  l'annexe C1 à l'identique (§10) ; le tableau à quatre lignes de `posted` et les cinq évaluations
  (`mailbox_in_four_situations`) ; jumeaux de `movedOwner` et `movedByCall` ; « O4 et holder
  transporté » (`aggPre`, B7-T95) ; O4 dans la frame de la source (`sameFrame`, B7-T96) ; contraste
  `stored`, `X` seul, refusé par la base (`stored_owner_alone_is_refused_by_the_base`). Plan émis :
  `emitted_reverse` lie l'item 10 du plan, résolu par la table, au C5 `[(2, 6), (1, 5)]` et au
  test R1-M.
- *Restes.* (i) correspondance de la fermeture avec la propriété réelle ; §63.6 distinct de §63.7 ;
  lien universel plan-occurrence-état. Obstacle : aucune lecture de la propriété réelle hors
  `owned`. Destinataires : L, F8.5, B7.33, B7.2.4 ; raffinement C5 : S2-E `OB-C09`.

**F8.7 — Succès de référence. partial → partial.**

- *Apport.* `why` code le premier contrôle en défaut (E1203) ; `originHidden` (4) établi sur la
  séquence d'origine de `posted` après l'O3 du worker
  (`posted_is_accepted_only_under_the_access_of_the_worker`), et succès (0) avec `dH` chez le worker.
- *Restes.* Lien de chaque constructeur de `PhaseFail` à sa clause de `SpawnValPre` ; `V`,
  `StoredInv`, registres et devoirs. Destinataires : L, F8.7, B7.5 ; S2-I `OB-C14` ; S2-E `OB-C09`.

**F9.6 — Handle H1–H5. partial → partial.** Rien de nouveau. Restes : H1–H5 comme contrats purs,
terminator, premier et second lemme. Obstacle : H1–H5 ne sont pas posés comme contrôles.
Destinataires : L, F9.6, B7.38–40 ; EX-22 (Specs 4, 6, 10, à arbitrer) ; S2-I `OB-C25` pour le
second lemme.

#### Lot C3 — Admission, préfixes, attente et annulation

Aucune de ces obligations ne change de statut. Dans la colonne « Énoncé tenté », les noms
`PlanAdmissible`, `RestoreSnapshot`, `WaitProtocol`, `CancelSignal` et `IndependentInv` sont des
noms provisoires forgés pour la tentative : leur échec d'élaboration ne montre que l'absence d'une
définition de ce nom. `OutstandingUse` est le nom de la conception ; aucun module du dépôt ne le
définit (`grep -rn` sur `formal/Ern`). Le contenu de chaque ligne est la colonne « Maillon
manquant ».

| Obligation | Énoncé tenté | Diagnostic | Maillon manquant | Destinataire |
|---|---|---|---|---|
| F8.6 | `fun (s : SC) (p : Plan) => PlanAdmissible s p` | identifiant inconnu | admissibilité d'un plan sur un état sous réservations ; `CommitBegin` lu sur l'état | L, F8.6, B7.4, B7.7–8 ; S2-E `OB-C09` |
| F8.8 | `fun (s : SC) (p : Plan) => RestoreSnapshot s p` | identifiant inconnu | restauration d'un préfixe d'échec | L, F8.8, B7.7–8 ; S2-E `OB-C09` |
| F11.1 | `WaitProtocol` | identifiant inconnu | conservation de la requête et de la continuation ; le lanceur s'arrête à `wait` | L, F11.1, B7.14–15, C8 ; mutex seul : S2-E `OB-C05`, `OB-C08`, EX-16 |
| F11.2 | `CancelSignal` | identifiant inconnu | signal d'annulation sur une activation | L, F11.2, B7.16–18 ; S2-E `OB-C09` |
| F11.3 | `OutstandingUse` | identifiant inconnu | suivi des usages en cours et transport des devoirs ; `NormalTerminal` existe dans `Ern.ControlFlow.Boot`, sur les configurations de l'interface sûre, sans raccord au lanceur B7 | L, F11.3, B7.11–13 ; un receveur par conclusion de B6.17.5, non déterminé ici |
| F11.4 | `fun (s : SC) => IndependentInv s` | identifiant inconnu | invariant commun du domaine indépendant de B1 P35–P38 | L, F11.4, B7.1 ; composition : B8/F12 et S2-E `OB-C24` |

#### Lot C4 — Frames et pools

**F9.1 — proved → proved.** Inchangé. La trajectoire `posted` d'origine s'ajoute sous F8.5 et
F10.2.

**F9.2 — `H-FrameHistory`. partial → partial.**

- *Apport.* `lstep_nF_le` : pour les seize constructeurs de `LStep`, `nF` ne décroît pas (C3 ;
  S1 §49.1). `run_nF_mono` : sur toute suite de pas étiquetés, `(σ i).1.nF ≤ (σ j).1.nF` pour
  `i ≤ j ≤ |lbls|`. Classe : U.
- *Reste.* `FreshAfter` (élaboré, non prouvé) : une frame présente en `j` et absente en `i` a une
  identité au moins `(σ i).1.nF`. Maillon manquant : un pas n'ajoute aucune frame autre que le
  compteur de sa source. Puis « entrée après la création de W ⇒ identité > w0 » et l'énoncé de
  F9.b sur les préfixes. Destinataire : L, F9.2, B7.33 ; reparenting : S2-I `OB-C13`.

**F9.3 — Lemme de route. open → open.**

- *Énoncé élaboré.* `RouteOneLink` (un seul maillon) : sous `AnchorOrderHeldC`, une autorité de
  tête tenue par la frame `f` et un maillon tenu par une place `q` dans `RightChain` ; la frame de
  `q` est égale ou ancêtre de celle d'une feuille couverte.
- *Obstacle.* L'invariant `AnchorOrderHeldC` n'est pas établi sur les états atteignables du
  lanceur, et la composition de S1 §44 le long d'une chaîne n'est pas posée. Destinataire : L,
  F9.3, B7.33, S1 §43–44.

**F9.4 — `H-HeadLink`. open → partial.** Nature : discipline. Classe : I.

- *Apport.* `headLink (s : SC) : Bool` (E1207, DL20). `head_link_on_the_witnesses` : faux sur les
  états atteints par cinq mouvements que la base accepte et que R1-M refuse (`movedOwner`,
  `movedByCall`, mailbox C5 avec `dB`, `carried`, `posted` émis) ; vrai sur neuf états du domaine
  (jumeaux après O3, `noParam`, O4 `sameFrame`, O4 `aggPre`, site 1 de la boîte, release 7,
  `storedP` avec `sS`, `owned1`).
- *Reste.* `HeadLinkOnR1MRuns` (élaboré, non prouvé) : sur toute exécution dont chaque O4 et chaque
  C5 passe R1-M (`R1MStep`), `headLink` vrai à l'état initial l'est à chaque état. Obstacle :
  l'examen par famille de transitions n'est pas fait ; il ne dépend pas de F9.3. Instance mutex
  B7-T71 : non construite. Destinataire : L, F9.4, B7.33.

**F9.5 — Pools. partial → partial.** Rien de nouveau. Restes : configurations 2 et 3, B7.35, NNE,
ECS, erreur de worker, annulation du caller. Destinataires : L, F9.5, B7.34–37 ; EX-04 (Spec 4,
ouvert) ; EX-14 (Specs 4, 10, ouvert).

**F11.5 — Bilan. partial → partial.** Le bilan cumulé est au §11 (133 lignes) et au §15 (lignes de
B7.41). Destinataire de l'enregistrement : étape 8 de B7 ; cohérence globale : audit B8.

### 6.3 Cibles séparées

| Cible | Avant | Après | Apport | Reste et destinataire |
|---|---|---|---|---|
| F9.a | refuted | refuted | témoins de l'origine rejoués (`r1m_refuses_the_moves_under_a_foreign_derivative`) | — |
| F9.b | partial | partial | `run_nF_mono` | `FreshAfter` ; L, F9.2, B7.33 |
| F9.c | open | partial | `headLink`, `head_link_on_the_witnesses` | `HeadLinkOnR1MRuns` ; L, F9.4, B7.33 |
| F9.d | partial | partial | — | voir F9.5 |
| lemme de route | open | open | `RouteOneLink` élaboré | L, F9.3, S1 §43–44 |
| premier lemme du handle | open | open | — | H1–H5 non posés ; L, F9.6, B7.38–40 ; EX-22 |
| second lemme du handle | open | open | le générateur existe sur le fragment | sous F10 ; S2-I `OB-C25` |
| énoncé naïf du handle | refuted | refuted | — | — |

## 7. Indépendance

- *Imports.* `Gen` importe quatre modules de la base (`Correspondence`, `EventDecide`,
  `EventFinitePast`, `EventErasure`) ; `WitEvents` importe `Gen`, `Run` et deux modules de témoins
  de la base (`WitnessSafeExec`, `WitnessFrames`) ; `WitAnnex` importe `WitEvents`, `R1M`, `Phases`
  et `WitControls` ; `WitEnv` importe `WitControls` ; `FrameCounter` importe `FrameHistory` ;
  `HeadLink` importe `WitAnnex`. Les fermetures (§3.5) n'atteignent ni `Ern.Corpus` ni
  `Ern.ControlFlow.B3`.
- *Le générateur ne lit aucune conclusion de C51.* `Gen.real`, `blk`, `evs`, `graph` et `proj` ne
  dépendent que de l'étiquette, des états avant et après, de `lay` et des tentatives déclarées. La
  fermeture de constantes de ces cinq définitions (914 constantes, `tools/genindep.lean`, code 0,
  `logs/genindep.log`) ne contient ni `HandoffOrdered`, ni `LifetimeOrdered`, ni
  `SafeConcurrentTrace`, ni `EncapsulatedTrace`, ni `EncapRun`. `EncapRun` n'apparaît qu'en prémisse de
  `run_consistent` et `run_corresponds`, pour décharger `CreMono`, `JoinAfter`, `After`,
  `TermLast`. `HandoffOrdered` n'est ni condition de génération, ni condition d'admission.
- *Contrôles.* `EnvAt`, `r1a1Site`, `r1a2Site`, `headLink`, `r1mC5`, `r1mT`, `r1mO4`, `a1`,
  `why` sont des fonctions totales et décidables ; aucune n'est définie par la conclusion qu'elle
  sert à tester, et leur fermeture n'atteint aucune conclusion de C51 (§3.5). `EnvAt` et `headLink`
  lisent un état ; `r1mC5`, `r1mT`, `r1mO4`, `a1`, `why`, `r1a1Site` et `r1a2Site` exécutent une
  séquence ou un plan pour atteindre l'état qu'ils lisent : ce ne sont pas des contrôles purs sur le
  plan (§14). `headLink` n'entre dans aucune définition d'admission.
- *Fichiers externes.* Aucun module livré ne charge `b7-temoins-etape2.lean`,
  `b7-temoins-etape3.lean` ni `b7-controles-etape6.lean`. Les séquences de ces fichiers sont
  réécrites dans les modules et comparées hors dépôt (§1.4).

## 8. Noyau et discipline

Verdicts calculés depuis `f0`, registres vides. Lanceurs : `runS` (plans émis) et `runB` (séquences
d'origine, DL16). `(n, true)` : `n` requêtes acceptées ; `(n, false)` : refus à l'indice `n`.

**Trajectoires de F8.5, complétées de leurs jumeaux.**

| Trajectoire | Lanceur | Noyau | R1-M | Jumeau, même niveau | Théorème |
|---|---|---|---|---|---|
| `movedOwner` (C5, worker écrit `H`) | `runB` | (9, true) | refus (`r1mC5` faux) | O3 du worker avant C5 : (9, true), R1-M passe | `r1m_refuses_the_moves_under_a_foreign_derivative` |
| `movedByCall` (O4 vers frame appelée) | `runB` | (10, true) | refus (`r1mO4` faux) | après O3 du worker : (11, true), R1-M passe | idem |
| boîte, C5 de `X` avec `dB` | `runB` | (10, true) | refus (`r1mC5`, `r1mT` faux) | après O3 de `dH` : refus au noyau (10, false) ; voir les quatre lignes | idem |
| `retained`, `leftover` | `runB` | accepté (H7, `WitRights`) | refus | sans la dérivée gardée : R1-M passe | `r1m_and_the_entry_test_are_independent` |
| `carried` | `runB` | (8, true) | refus | `a1` passe | idem |
| `storedC5` (`sC5pre`) | `runB` | (15, true) | passe | `a1` échoue avec `Observe H`, passe sans | idem |
| `reborrowed` | `runB` | (11, true) | passe | `a1` passe | idem |
| `stored`, `X` et `P` par C5 | `runB` | `why` = 0 | passe, deux ordres | `X` seul : `why` = 5 (`anchorOrder`) | `r1m_leaves_the_place_held_case_to_the_base` |
| `aggPre`, O4 de l'agrégat | `runB` | (10, true), ancres tenues | passe | `stored`, `X` seul par O4 : (10, false), ordres faux sur l'image | idem ; `stored_owner_alone_is_refused_by_the_base` |
| `sameFrame`, O4 dans la frame de la source | `runB` | (9, true) | passe | `movedByCall` | `r1m_leaves_the_place_held_case_to_the_base` |
| holder transporté, plan émis `[1, 0]` | `runS` | lancement à l'item 10, (14, `done`) | passe sur les paires lues dans la requête résolue | ordre `[0, 1]` (`holder_moved_with_its_owner`, H7) | `emitted_reverse` |
| `posted`, plan émis | `runS` | accepté | refus (H7) | après `R 1 release 7`, `r1mTransfers` passe, `KeptOver` refuse | `posted_is_refused_by_r1m` (H7) |

**`posted` : les quatre lignes de l'annexe C1** (`mailbox_in_four_situations`,
`posted_is_accepted_only_under_the_access_of_the_worker`), sur la séquence d'origine `w1mail` :

| Situation | C5 | R1-M | Résultat obtenu |
|---|---|---|---|
| Le worker garde `dH` ; `X` avec `dB` | accepté | refus au transfert | (10, true) ; `r1mT` faux |
| Le worker relâche `dH`, termine, est joint ; `X` avec `dB` | refus final `originHidden` | passe | (12, true) ; `why` = 4 ; `r1mC5` vrai |
| Même restitution ; `X` seul, `dB` gardée | accepté | refus après cessions | `why` = 0 ; `r1mT` vrai ; `r1mC5` faux |
| Même restitution ; `dB` relâchée ; `X` seul | accepté | passe | (14, true) ; `why` = 0 ; `r1mC5` vrai ; puis (17, true), `a1` vrai |

**R1-M sur plans émis et sur séquences d'origine.** Les deux lanceurs donnent les mêmes refus sur
les trajectoires communes : `movedOwner`, `posted`, `retained`, `carried` refusés ; `storedC5`,
`reborrowed` passent. Le premier point discriminant reste la dérivée étrangère active sur la
fermeture possédée (DL10). Aucun faux positif constaté.

**R2 et règle 5 (élaboration).** `EnvAt` est évalué sur chaque pré-état des plans émis des témoins
(`witness_structures_against_their_states`). Il est vrai pour `ownerP`/`envXH`, `storedP`/`envS`,
`rbP`/`envR`, `kdP`/`envK`, `lpP`/`envL`, `wP`/`envW`, `lentP`/`envLt`, `handleP`/`envH`,
`slotP`/`envSl`, `owned1`/`envO` (avant et après écriture), `ownerP` avec dérivation `Modify` sous
`envXH`, `envC` et l'environnement de `sLo`, `ownerP` avec dérivation `Observe`, et la boîte après
le site 1 sous `envM`. Il est faux dans trois cas, constats sur les témoins de la première
livraison (§14) :

| Pré-état et structure | `EnvAt` | Cause | Jumeau vrai |
|---|---|---|---|
| `mailP`, `envM` | faux | l'autorité 7 déclarée est créée par le plan du site : identité future écrite comme `pre` | `envM1` ; même plan (`sibling_structures_emit_the_same_plans`) |
| `storedP` puis `release 5`, `envS` | faux | autorité inactive déclarée | `storedP`, `envS` ; `envSr` ; même plan |
| boîte après le site 1 puis `release 7`, `envM` | faux | autorité inactive déclarée | boîte après le site 1, `envM` |

Contrastes supplémentaires : `storedP` sous `envSr` est faux (l'autorité stockée active n'y est pas
déclarée) ; l'autorité stockée déclarée tenue par une frame est fausse.

**R1-A.1, lu sur le site.** `r1a1Site lpP [] (sNE [(P 1, Modify)] [0]) 1` = `some true` ;
`[(P 2, Observe)]` donne `some false`. Premier point discriminant : le couple exigé n'est pas
permis par `cap` de l'enfant. Le résumé est un champ du site, résolu par la table du plan exécuté,
non une donnée passée à part.

**R1-A.2, clause directe.** `r1a2Site` sans dépendance : `some true` ; avec `depIns` (dépendance
`depend 2 4` insérée avant le lancement) : `some false` ; sans fin promise : `some true`. Au noyau :
O3 du paramètre par l'enfant refusé (8, `refused`), C7 accepté (10, `done`). Écart : omission des
ancres transitives (sens sûr non prouvé).

**`H-HeadLink`.** Voir F9.4 ; les cinq états faux sont exactement des trajectoires refusées par
R1-M, les neuf vrais des trajectoires qui le passent.

**H1–H5, P4.** Non posés (F9.6, F8.4).

## 9. Événements

**Réalisation retenue** : R0 (DL13, F10.1). Bornes : fragment `InFrag` ; mutex, atomiques et
`writeShared` en marqueur pur ; ni valeur, ni `rf`, ni `mo`. Couche à plusieurs événements par
pas : elle ajoute à `StepEvents` les accès secondaires des pas composés, les écritures de
construction, les marqueurs de perte non représentants, les événements de validité et les
tentatives ; `proj` n'en garde qu'un représentant par pas (`corrQ1_fails_on_ungated`).

Graphes engendrés : `Gw rs = (graph lay (σw rs) (labs rs) noAtt).toGraph`, avec `lay l = ⟨l, 1⟩` et
sans tentative. Événements de synchronisation : C32 seulement (DL14). Aucune arête ajoutée.

| Graphe | Paire (accès, feuille) | Événements | `FirstCompatible` | `hb` perte → j | `HandoffOrdered` | Non-vacuité |
|---|---|---|---|---|---|---|
| `retainedX` | (7, 9), écriture puis lecture, feuille 3 | présents | `r` = 8 | non (`no_hb_of_quiet`) | faux | `left`, `right`, `loss` |
| `leftoverX` | (7, 9), écriture puis lecture, feuille 3 | présents | `r` = 8 | non | faux | idem |
| `gatedX` | (8, 10), écriture puis lecture, feuille 3 | présents | `r` = 9 | non | faux | idem |
| `postedX` | (10, 14), écriture puis lecture, feuille 6 | présents | `r` = 11 | non | faux | idem |
| `delegate15` | (9, 14), deux écritures, feuille 1 | présents | `r` = 10 | non | faux | idem |
| `retainedT` | (6, 9) et (4, 9) | présents | `r` = 8 | oui, par `start` | vrai, liste complète par `PairCheck` | premier conjoint |
| `leftoverT` | (4, 6) | présents | `r` = 5 | oui | vrai | idem |
| `ungatedX` | (4, 7) ; transfert physique 10–15 | présents | `r` = 6 ; `r = i` pour la lecture physique | oui | vrai | idem ; `ungated_transfer` |
| `delegate15T` | (9, 16) et quatre autres | présents | `r` = 10 | oui (par `complete(2)`, `join(2)`) | vrai | idem |

Les paires de cette table sont celles de `ConflictPair` de la base, donc représentées par la
projection. La paire physique de `ungated` (lecture 10, écriture 15) n'est pas représentée : sa
lecture est hors de l'image de `proj`, d'où l'échec de `CorrQ1` ; elle est traitée sur le graphe
complet (`ungated_transfer`). Résultats par vacuité, signalés : `stepOrders_gen` (aucun atomique) ;
les conditions `rf`, `mo`, RMW, coherence et SC de `gen_consistent` (aucun `rf`, aucun `mo`).
Prédicats de C51 exercés : `ConflictPair`, `ExclusivePair`, `FirstCompatible`, `HandoffOrdered`.
Non exercés : `LifetimeOrdered`, `SafeConcurrentTrace`.

## 10. Annexe 1 et annexe C1

Comparaisons mécaniques hors dépôt : `~/Downloads/spec3-b7c-work/tools/annexcmp.py`, sortie
`report/annex1cmp.md`, et `diff` des sorties d'évaluation (§1.4). Distinction des natures :

- **Théorème** : énoncé décidé par le noyau dans un module livré.
- **Calcul externe** : `#eval` dans un fichier hors dépôt.
- **Instance redérivée** : même attente, prouvée dans un module livré sur une séquence ou un plan
  différent.
- **Recherche bornée** : énumération finie hors dépôt.

**Annexe 1, trente-huit théorèmes.** Le script lit les noms des deux tableaux de l'annexe 1 du brief
d'exécution (19 + 19), vérifie que chacun est un `theorem` des fichiers de rejeu `seq1.lean` et
`seq2.lean`, et lit le module de redérivation au §10.1 du premier rapport :

- 38 sur 38 sont des théorèmes des fichiers joints, rejoués sur la base au code 0 (§1.4) : la
  pièce jointe tient sur son propre lanceur ;
- 37 sur 38 ont un module de redérivation dans le premier rapport ; le trente-huitième,
  `no_single_step_of_the_creator_breaks_the_access_of_the_new_context`, est la recherche bornée
  non redérivée (module « — ») ;
- la comparaison verdict par verdict entre la pièce jointe et la redérivation n'est pas mécanique :
  les lanceurs diffèrent (plans émis, comptes décalés). Les écarts (a) à (f) du premier rapport
  restent ceux de la lecture.

**Recherches bornées (4) et sondes (3).** Inchangées depuis le premier rapport ; les recherches ne
sont pas redérivées.

**Annexe C1.**

| Attente | Nature | Attendu | Obtenu | Concordance |
|---|---|---|---|---|
| `r1m_refuses_the_moves_under_a_foreign_derivative` | théorème | énoncé du paquet | énoncé identique, `[propext, Quot.sound]` | mécanique (texte normalisé égal) |
| `r1m_and_the_entry_test_are_independent` | théorème | idem | idem | mécanique |
| `r1m_leaves_the_place_held_case_to_the_base` | théorème | idem | idem | mécanique |
| `posted_is_accepted_only_under_the_access_of_the_worker` | théorème | idem | idem | mécanique |
| évaluation 1 | calcul externe et théorème | `((12, true), some 4, some true)` | identique | `diff` vide ; conjoint de `mailbox_in_four_situations` |
| évaluation 2 | idem | `(some 0, some false)` | identique | idem |
| évaluation 3 | idem | `((14, true), some 0, some true)` | identique | idem |
| évaluation 4 | idem | `((17, true), some true)` | identique | idem |
| évaluation 5 | idem | `((12, true), some true)` | identique | idem |
| `controle_inverse_et_transfert` | calcul externe et théorème | `[propext, Quot.sound]` | identique ; redérivé `reverse_order_and_transport` | énoncé identique |
| `emitted_reverse` | théorème | `[propext, Quot.sound]` | identique ; renforcé : les paires sont lues dans la requête résolue de l'item 10 | énoncé élargi, voir §13 |
| `posted`, quatre lignes | théorème | tableau | §8 | lecture, ligne par ligne |

## 11. Corpus

Cent trente-trois lignes : les 118 initiales (23 CF-T, les trois cas de compatibilité CF-T28–30,
six contrastes B6, B7-T01–86), les onze identifiants B7-T87–97, puis quatre ajouts B7-T98–101.
B7-T87–90 sont les quatre cas nouveaux du premier rapport, renommés (§13).

- *Statut* : « exercé » (au moins un énoncé de la livraison porte sur le cas), « non exercé »,
  « cible ouverte ». Une ligne ne vaut pas une preuve distincte : plusieurs lignes renvoient au même
  théorème.
- *Receveur* : pour un cas non exercé, la règle 1 donne le receveur local, l'obligation dont il
  dépend quand un brief la nomme, et la clause de l'annexe A de la conception. Pour B7-T01–60, la
  table de la proposition v0.1 n'est pas jointe ; la clause n'est pas restituée.
- *Variantes et recouvrements* : B7-T91–96 sont exercés par les quatre théorèmes de l'annexe C1 et
  par `mailbox_in_four_situations`, qui recouvrent aussi B7-T61–63 ; B7-T87 recouvre la variante
  émise de B7-T94.

Décompte : 42 lignes exercées avant et après ; 10 lignes nouvellement exercées (B7-T91–96,
B7-T98–101) ; B7-T97 cible ouverte ; 80 lignes non exercées. L'obligation dont dépend un cas est
lue dans les lignes F8.1 à F11.4 des deux briefs, intervalles « X à Y » développés. Parmi les 80,
cinq ne sont nommées par aucune : CF-T27, CF-T28–30 (receveur EX-15) et B7-T17. Pour elles, le
receveur est local et la cible est la clause de l'annexe A de la conception (ou la table v0.1).

| Cas | Avant (premier rapport) | Statut avant | Apport du complément | Statut après | Receveur et clause |
|---|---|---|---|---|---|
| CF-T18 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T18 · dépend de F10.4 · C16–C18,C22,C48–C49. |
| CF-T21 | noyau ; `borrow_of_the_source_…` : l'accès `Modify` sur `H` avec `H` déplacé par valeur est refusé au composite | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · CF-T21 · dépend de F8.2 · C4/C5. |
| CF-T22 | noyau et élaboration ; `order_of_the_transfers_…`, `explicit_order_…` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · CF-T22 · dépend de F8.2 · C5, O4, OB-C09. |
| CF-T23 | noyau ; `child_survives_…`, `creating_frame_does_not_exit_…` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · CF-T23 · dépend de F9.5 · C6/C7/C9, O7. |
| CF-T24 | noyau seulement ; `release_alone_gives_the_right_back` ; niveau événements ouvert | exercé | événements : cinq négatifs exacts et quatre jumeaux `HandoffOrdered` (`WitEvents`) ; `HandoffOrdered` sur plans admis ouvert | exercé | Spec 3, reconstruction de référence, B7 · F10.2 · C46 ; cible interne S2 `OB-C25` |
| CF-T25 | noyau ; `observed_completion_does_not_give_the_release` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · CF-T25 · dépend de F9.6 · C6–C8,C46–C47,C51. |
| CF-T26 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T26 · dépend de F9.5, F10.3 · S1 §§13,17,83 ; C27–C29,C50–C51. |
| CF-T27 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T27 · C5,C27–C29,C47,C51. |
| CF-T28 | non exercé (compatibilité) | non exercé | inchangé ; aucune sémantique de reprise introduite | non exercé | EX-15 (Spec 6 principale, avec 4 ; 10, 13), validé pour le report · S1 §43, C43, C51 ; futur mécanisme. |
| CF-T29 | non exercé (compatibilité) | non exercé | inchangé ; aucune sémantique de reprise introduite | non exercé | EX-15 (Spec 6 principale, avec 4 ; 10, 13), validé pour le report · O7/O12/O15/O16, C51. |
| CF-T30 | non exercé (compatibilité) | non exercé | inchangé ; aucune sémantique de reprise introduite | non exercé | EX-15 (Spec 6 principale, avec 4 ; 10, 13), validé pour le report · C3/C9/C43–C51, OB-C07/24. |
| CF-T31 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T31 · dépend de F8.6, F11.2 · C5, OB-C09 ; S1 §58. |
| CF-T32 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T32 · dépend de F8.8, F11.2 · C5, O4/O7/O12, OB-C09. |
| CF-T33 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T33 · dépend de F11.2 · O7/O12/O15/O16, C7, OB-C09. |
| CF-T34 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T34 · dépend de F11.2 · C6/C7,C45–C47,C51. |
| CF-T35 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T35 · dépend de F11.1 · C8,C16,C26,C45. |
| CF-T36 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T36 · dépend de F10.4 · C18,C48–C49,C51. |
| CF-T38 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T38 · dépend de F8.6 · B7.42–45 |
| CF-T40 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T40 · dépend de F9.5 · B7.42–45 |
| CF-T41 | noyau ; worker hors ascendance : F9.1 | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · CF-T41 · dépend de F9.1 · B7.42–45 |
| CF-T42 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T42 · dépend de F9.5 · B7.42–45 |
| CF-T46 | noyau ; `join` d'une cible vivante rend `wait` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · CF-T46 · dépend de F11.1 · B7.42–45 |
| CF-T49 | noyau ; `handle_keeps_the_loan_…`, `without_the_handle_…` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · CF-T49 · dépend de F9.6 · B7.42–45 |
| CF-T51 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T51 · dépend de F10.5 · B7.42–45 |
| CF-T60 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T60 · dépend de F8.8, F11.2 · B7.42–45 |
| CF-T61 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · CF-T61 · dépend de F11.3 · B7.42–45 |
| B6-T15 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B6-T15 · dépend de F10.5 · Block B7 ; Open B7 |
| B6-T61 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B6-T61 · dépend de F10.4 · Block B7 ; Open B7 |
| B6-T64 | noyau ; comme CF-T21 | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B6-T64 · dépend de F8.2 · Block B7 ; Open B7 |
| B6-T65 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B6-T65 · dépend de F11.4 · F3 ; Uninstantiated F3, B7 |
| B6-T66 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B6-T66 · dépend de F10.4 · Block B7 ; Open B7 |
| B6-T67 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B6-T67 · dépend de F11.2 · Block B7 ; Open B7 |
| B7-T01 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T01 · dépend de F8.6 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T02 | non exercé (F8.1 (iv) ouvert) | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T02 · dépend de F8.1 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T03 | non exercé séparément | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T03 · dépend de F8.2 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T04 | non exercé comme contraste ; la machine des phases place Yield après Transfer par construction | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T04 · dépend de F8.7 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T05 | noyau ; `moved_environment_…`, écart (b) | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T05 · dépend de F8.7 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T06 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T06 · dépend de F8.5, F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T07 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T07 · dépend de F8.6 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T08 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T08 · dépend de F8.6 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T09 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T09 · dépend de F8.8 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T10 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T10 · dépend de F8.7 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T11 | noyau seulement ; l'ancrage par identité d'un tiers est accepté : `dependency_taken_by_a_third_context_…` ; P4 ouvert | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T11 · dépend de F8.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T12 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T12 · dépend de F8.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T13 | non exercé séparément | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T13 · dépend de F8.2, F8.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T14 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T14 · dépend de F11.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T15 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T15 · dépend de F11.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T16 | noyau ; deuxième sonde | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T16 · dépend de F8.3 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T17 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T17 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T18 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T18 · dépend de F10.3 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T19 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T19 · dépend de F10.3 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T20 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T20 · dépend de F11.3 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T21 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T21 · dépend de F11.2 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T22 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T22 · dépend de F11.2 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T23 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T23 · dépend de F11.2 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T24 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T24 · dépend de F11.2 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T25 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T25 · dépend de F11.2 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T26 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T26 · dépend de F9.6, F11.3 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T27 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T27 · dépend de F11.1 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T28 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T28 · dépend de F11.2 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T29 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T29 · dépend de F11.2 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T30 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T30 · dépend de F8.8 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T31 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T31 · dépend de F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T32 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T32 · dépend de F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T33 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T33 · dépend de F10.4, F11.1 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T34 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T34 · dépend de F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T35 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T35 · dépend de F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T36 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T36 · dépend de F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T37 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T37 · dépend de F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T38 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T38 · dépend de F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T39 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T39 · dépend de F10.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T40 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T40 · dépend de F10.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T41 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T41 · dépend de F10.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T42 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T42 · dépend de F10.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T43 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T43 · dépend de F10.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T44 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T44 · dépend de F10.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T45 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T45 · dépend de F10.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T46 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T46 · dépend de F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T47 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T47 · dépend de F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T48 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T48 · dépend de F10.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T49 | réalisation ; encapsulation seulement ; événements ouverts | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T49 · dépend de F10.2 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T50 | réalisation ; non exercé ; `ungated` au noyau seulement | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T50 · dépend de F10.2 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T51 | noyau ; `kept_origin_of_the_parameter_is_no_obstacle` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T51 · dépend de F9.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T52 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T52 · dépend de F9.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T53 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T53 · dépend de F9.5, F10.3 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T54 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T54 · dépend de F9.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T55 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T55 · dépend de F9.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T56 | noyau ; `movedOwner`, `movedByCall` (F9.1) | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T56 · dépend de F9.1 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T57 | noyau ; `posted` et `access_to_a_local_is_not_stored_above_its_frame` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T57 · dépend de F9.1 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T58 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T58 · dépend de F8.4 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T59 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T59 · dépend de F9.5 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T60 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T60 · dépend de F11.3 · table B7.45 de la proposition v0.1 (B7.42–45) |
| B7-T61 | noyau `ok` ; discipline : refus ; `moved_by_call_is_refused_by_r1m` | exercé | séquence d'origine : `r1m_refuses_the_moves_under_a_foreign_derivative` (base `ok`, R1-M refuse l'O4) ; `headLink` faux | exercé | Spec 3, reconstruction de référence, B7 · B7-T61 · dépend de F8.5, F9.1 · §63.4, §63.5 ; R1-M |
| B7-T62 | discipline ; partiel : R1-M passe après l'O3 du worker (`moved_by_call_is_refused_by_r1m`), sans restitution observée par `join` | exercé | jumeau après O3 du worker : base `ok`, R1-M passe ; `headLink` vrai | exercé | Spec 3, reconstruction de référence, B7 · B7-T62 · dépend de F8.5 · C8, C46 |
| B7-T63 | noyau `ok` ; discipline : refus ; `owner_is_moved_while_…` et R1-M sur `sX` | exercé | séquence d'origine : C5 de `X` refusé par R1-M avec la dérivée gardée, jumeau sans dérivée passe (`r1m_and_the_entry_test_are_independent`) | exercé | Spec 3, reconstruction de référence, B7 · B7-T63 · dépend de F8.5 · C5 ; R1-M |
| B7-T64 | noyau : `terminate` refusé ; `owner_is_moved_while_…` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T64 · dépend de F8.5 · C7 |
| B7-T65 | élaboration ; le plan émis ne crée pas de témoin distinct ; l'élaborateur retiré oui (`gated`) | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T65 · dépend de F8.2 · C44, C46 ; R2 |
| B7-T66 | accepté ; `without_a_separate_witness_…` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T66 · dépend de F8.2 · C5, phase 2 |
| B7-T67 | noyau, second transfert refusé ; `order_of_the_transfers_…` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T67 · dépend de F8.2 · C5, phase 2 ; §63.1 |
| B7-T68 | noyau : refus ; `handle_keeps_the_loan_…` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T68 · dépend de F9.6 · §43 |
| B7-T69 | accepté ; partiel : écriture après l'O3 de `d0` par le créateur ; pas de terminator `join(end self)` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T69 · dépend de F9.6 · C8, C47, H1–H5 |
| B7-T70 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T70 · dépend de F10.4 · C18.1 |
| B7-T71 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T71 · dépend de F8.5, F9.4 · C13.5 ; R1-M |
| B7-T72 | noyau `ok` ; discipline : R1-A.1 faux ; `stored_right_delays_…` | exercé | R1-A.1 sur la séquence d'origine : `r1m_and_the_entry_test_are_independent` (refus avec `Observe` sur `H`, passe avec `Modify` sur `X`) ; contrôle pur sur le plan ouvert | exercé | Spec 3, reconstruction de référence, B7 · B7-T72 · dépend de F8.3 · §43, C43 |
| B7-T73 | accepté, R1-A.1 vrai ; `stored_right_delays_…` (O3 d'abord) | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T73 · dépend de F8.3 · C4/C5 |
| B7-T74 | non exercé séparément | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T74 · dépend de F8.3, F9.5 · §43, C46 |
| B7-T75 | accepté ; `kept_origin_of_the_parameter_is_no_obstacle` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T75 · dépend de F8.3, F9.5 · C5, C43 |
| B7-T76 | noyau : O3 refusé ; `observed_completion_…` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T76 · dépend de F9.6 · §62.3, C7/C8 |
| B7-T77 | accepté ; `observed_completion_…`, après terminaison du délégué et les deux observations | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T77 · dépend de F9.6 · C47, H1–H5 |
| B7-T78 | noyau `ok` ; `derivative_of_the_parameter_…`, `capability_in_the_final_state_…` ; R1-A.1 lu par `cap` | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T78 · dépend de F8.3 · §43, C43 ; R1-A.1 |
| B7-T79 | partiel : accès après l'O3 du créateur, mais après la cession | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T79 · dépend de F8.3 · C4 |
| B7-T80 | noyau : O3 refusé ; `dependency_on_the_parameter_…` ; R1-A.2 ouvert | exercé | clause directe de R1-A.2 à la cession lue sur le site : refus avec la dépendance, passe sans ; O3 refusé au noyau, C7 accepté (`entry_summary_and_promised_ends_read_from_the_site`) ; ancres transitives et §62.1–5 ouverts | exercé | Spec 3, reconstruction de référence, B7 · B7-T80 · dépend de F8.4 · §62, §64 ; R1-A.2 |
| B7-T81 | noyau `ok` ; `dependency_taken_by_a_third_context_…` ; P4 ouvert | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T81 · dépend de F8.4 · §64 ; P4 |
| B7-T82 | noyau `ok` ; discipline : refus ; `kept_origin_over_carried_…`, R1-M sur `sC` | exercé | R1-M refuse `carried` sur la séquence d'origine ; `headLink` faux sur son état (`head_link_on_the_witnesses`) | exercé | Spec 3, reconstruction de référence, B7 · B7-T82 · dépend de F8.5 · C7 ; R1-M |
| B7-T83 | noyau : O3 refusé ; `view_left_…` ; H2 ouvert | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T83 · dépend de F9.6 · §62.3, §73.4 ; H2 |
| B7-T84 | non exercé | non exercé | inchangé | non exercé | Spec 3, reconstruction de référence, B7 · B7-T84 · dépend de F9.6 · C8, C47 |
| B7-T85 | noyau `ok` ; `delegate_that_released_…` ; H1 ouvert | exercé | négatif exact `delegate15_negative` (paire (9, 14), r = 10) et jumeau `delegate15_twin` (cinq paires ordonnées) ; H1 ouvert | exercé | Spec 3, reconstruction de référence, B7 · B7-T85 · dépend de F9.6, F10.2 · C46, C47 ; H1 |
| B7-T86 | noyau `ok` ; `dependency_taken_by_identity_…` ; H3 ouvert | exercé | inchangé | exercé | Spec 3, reconstruction de référence, B7 · B7-T86 · dépend de F8.4, F9.6 · §64 ; H3 |
| B7-T87 | discipline ; `r1mTransfers` passe, `KeptOver` refuse | exercé | inchangé sur plan émis (`posted_is_refused_by_r1m`) ; la situation d'origine correspondante est B7-T93, son contraste positif B7-T94 (`mailbox_in_four_situations`) | exercé | Spec 3, reconstruction de référence, B7 · F8.5 · B7.33 ; C5, S1 §63 |
| B7-T88 | discipline : passe ; R1-M accepte le transport du holder avec son propriétaire | exercé | séquences d'origine : `r1m_leaves_the_place_held_case_to_the_base`, `reverse_order_and_transport` ; plan émis : `emitted_reverse`, paires lues dans la requête résolue de l'item 10 ; contraste `stored`, `X` seul : `why` = 5 (`anchorOrder`) | exercé | Spec 3, reconstruction de référence, B7 · F8.5 · B7.33 ; C5, S1 §63 |
| B7-T89 | noyau ; capacités de l'enfant | exercé | sans la dérivée gardée, l'enfant lit `H` : jumeau `retained_twin` (paires (4, 9), (6, 9) ordonnées) | exercé | Spec 3, reconstruction de référence, B7 · F8.5 · B7.33 ; C5, S1 §63 |
| B7-T90 | élaboration ; indices de lancement dans les plans émis | exercé | inchangé ; s'ajoutent `launchIdx` = [10] (`emitted_reverse`) et [5] (`entry_summary_and_promised_ends_read_from_the_site`) | exercé | Spec 3, reconstruction de référence, B7 · F8.1 · B7.4 |
| B7-T91 | — (nouveau) | — | variante de `movedOwner`, O3 du worker avant C5 : base `ok`, R1-M passe (`r1m_refuses_the_moves_under_a_foreign_derivative`, quatrième conjoint) | exercé | Spec 3, reconstruction de référence, B7 · F8.5 · B7.33 ; C5, S1 §63 |
| B7-T92 | — (nouveau) | — | `why` = 4 (`originHidden`), R1-M passe (`mailbox_in_four_situations`, troisième conjoint ; `posted_is_accepted_only_under_the_access_of_the_worker`) | exercé | Spec 3, reconstruction de référence, B7 · F8.7 · B7.5 ; C5 |
| B7-T93 | — (nouveau) | — | `why` = 0 (phases réussies), `r1mT` passe, `r1mC5` refuse après cessions (`mailbox_in_four_situations`) | exercé | Spec 3, reconstruction de référence, B7 · F8.5 · B7.33 ; C5, S1 §63 |
| B7-T94 | — (nouveau) | — | C5 accepté (14 requêtes), `why` = 0, R1-M passe ; puis écriture, dérivation et stockage de l'enfant : dix-sept requêtes, `a1` vrai (`mailbox_in_four_situations`) | exercé | Spec 3, reconstruction de référence, B7 · F8.5 · B7.33 ; C5, S1 §63 |
| B7-T95 | — (nouveau) | — | `aggPre` : O4 accepté (10), `anchored` vrai, R1-M passe ; contraste `stored_owner_alone_is_refused_by_the_base` | exercé | Spec 3, reconstruction de référence, B7 · F8.5 · B7.33 ; C5, S1 §63 |
| B7-T96 | — (nouveau) | — | `sameFrame` : O4 accepté, R1-M passe, ordres tenus ; contraste `movedByCall` refusé par R1-M | exercé | Spec 3, reconstruction de référence, B7 · F8.5 · B7.33 ; C5, S1 §63 |
| B7-T97 | — (nouveau) | — | ouvert : le contexte 2 ne termine pas et le contexte 0 ne sort pas de sa frame après le composite ; aucun jumeau événementiel construit | cible ouverte | Spec 3, reconstruction de référence, B7 · F10.2 · C46 ; cible interne S2 `OB-C25` |
| B7-T98 | — (nouveau) | — | règle 5 : la structure du premier site de la boîte déclare l'autorité 7 que son plan crée ; `EnvAt` faux, jumeau `envM1` vrai et même plan (`witness_structures_against_their_states`, `sibling_structures_emit_the_same_plans`) | exercé | Spec 3, reconstruction de référence, B7 · F8.2 · B7.3 « R2 » |
| B7-T99 | — (nouveau) | — | R1-A.1 lu sur le site par la table du plan : `needs` = [(X, Modify)] passe, [(P2, Observe)] refuse (`entry_summary_and_promised_ends_read_from_the_site`) | exercé | Spec 3, reconstruction de référence, B7 · F8.3 · B7.2.2 |
| B7-T100 | — (nouveau) | — | clause directe de R1-A.2 à la cession : dépendance prise avant le lancement, refus ; sans dépendance ou sans fin promise, passe ; O3 de l'enfant refusé, C7 accepté | exercé | Spec 3, reconstruction de référence, B7 · F8.4 · B7.2.3 ; S1 §62.3, §62.4 |
| B7-T101 | — (nouveau) | — | `headLink` faux sur les états de cinq mouvements acceptés par la base et refusés par R1-M, vrai sur neuf états du domaine (`head_link_on_the_witnesses`) | exercé | Spec 3, reconstruction de référence, B7 · F9.4 · B7.33 |

## 12. Raccordements aux blocs antérieurs

Théorèmes de la base employés directement par les valeurs des déclarations des six modules
nouveaux. Liste produite par `~/Downloads/spec3-b7c-work/tools/baseuse.lean` (code 0), sortie
`logs/baseuse.tsv` : 37 théorèmes, dont trois portent `Classical.choice` (les origines du §3.3).

| Module de la base | Théorèmes |
|---|---|
| `ConcurrencyModel.SafeTrace` | `AccessData.init_writes`, `ConflictPair.left`, `ctxAt_eq` |
| `ConcurrencyModel.Correspondence` | `Corresponds.spawnRole`, `Corresponds.start`, `Corresponds.startFrom`, `encapRun_C_mono`, `encapRun_done_stays`, `lstep_join`, `not_live_of_done`, `not_live_of_ge`, `spawn_C` |
| `ConcurrencyModel.EventGraph` | `Event.mk.injEq`, `Origin.mk.inj`, `Origin.mk.injEq`, `SyncRole.{complete, join, spawn, start}.inj` |
| `ConcurrencyModel.EventErasure` | `Graph.erasePure_consistent_iff`, `Graph.erasePure_hb_iff` |
| `ConcurrencyModel.EventFinitePast` | `Graph.erasePure_finiteCausalPast`, `Graph.finiteCausalPast_of_finite` |
| `ConcurrencyModel.LossMarker` | `FirstCompatible.unique` |
| `ConcurrencyModel.WitnessSafeExec` | `conflictPair_of`, `forall_conflictPairs`, `mem_stepAcc` |
| `ConcurrencyModel.Preservation` | `PreservationAux.viewOp_FnF` |
| `ConcurrencyModel.Outcomes` | `lstep_live` |
| `ConcurrencyModel.Atomic` | `cas_ok_cases`, `writeSharedC_ok_kernel` |
| `ConcurrencyModel.Library` | `issueStepC_ok`, `newArenaStepC_ok`, `resetStepC_ok` |
| `ConcurrencyModel.Ancestry` | `termEffC_C_get` |
| `ConcurrencyModel.FrameAncestry` | `transfersEff_C` |
| `MemoryModel.Access.Lemmas` | `Guarded.ok_iff` |

**Correspondances construites.** `run_consistent`, `run_corresponds` : toute `EncapRun` de la base
engendre un graphe cohérent et une projection qui satisfait `Corresponds`. `lstep_nF_le` sur les
seize constructeurs de `LStep`. Aucun théorème des blocs B1 à B6 n'est employé directement.

**Ce qui ne se raccorde pas.** `AccessData` de la base ne couvre pas les accès secondaires d'un pas
composé (`corrQ1_fails_on_ungated`). Les objets de B1 (`V`, `StoredInv`) restent inemployés.

## 13. Énoncés retirés, révisés ou affaiblis, et rectifications du premier rapport

**Rectifications du premier rapport** (`formal/reports/spec3-b7.md`, inchangé dans le dépôt) :

1. *§9, dernière phrase.* Texte : « Seule l'encapsulation C44–C46 des négatifs est établie
   (F10.2). » L'encapsulation relève de C22 et C51.1 (`EncapsulatedTrace`), non de C44–C46, qui
   portent sur le handoff. Lecture rectifiée : seule l'encapsulation (C22, C51.1) des négatifs était
   établie.
2. *Destinataires.* Le premier rapport donne pour receveur « les étapes suivantes du processus B7 ».
   Ces mentions sont remplacées par les destinataires de la règle 1, au §6.2 de ce rapport.
3. *Identifiants des quatre cas nouveaux.* Les lignes « `posted` après `R 1 release 7` »,
   « `holder_moved_with_its_owner` », « `capabilities_of_retained` » et « `launch_items` » sont
   B7-T87, B7-T88, B7-T89 et B7-T90.
4. *Obstacle de F10.3 à F10.5.* Texte : « le brief place F10.1 avant F10.2 à F10.5, et F10.1 est
   ouvert ». Le brief demande au contraire F10.4 et la première partie de F10.5 sans attendre F10.1.
   L'obstacle était faux. Obstacles rectifiés au §6.2.
5. *Obstacle de F9.4.* Texte : « le brief place F9.2 et F9.3 avant F9.4 ». L'examen par famille et
   l'instance mutex ne dépendent pas de F9.3. Obstacle rectifié au §6.2.
6. *Règle 5, témoins de la première livraison.* Trois structures déclarées ne correspondent pas à
   leur état (§8, §14). Les verdicts du noyau ne changent pas : la structure ne sert qu'à R2. Les
   jumeaux corrigés émettent les mêmes plans (`sibling_structures_emit_the_same_plans`).

**Énoncés de ce complément.**

- `emitted_reverse` : la sonde du paquet donne les paires à R1-M. L'énoncé livré lit d'abord la
  requête de l'item 10 résolue par la table du plan (`instReq`), constate qu'elle vaut le C5 attendu,
  puis passe ses paires à R1-M. Renforcement, non affaiblissement.
- `NoBlockingAnchor` : posé sur les seuls ancrages directs ; sa docstring le dit. Aucun énoncé ne
  l'utilise comme R1-A.2 complet.
- `FrameCounter` : une première version créait des équations de filtrage de la base dans le module
  (§3.6) ; remplacée avant commit de code final par des lemmes B7 sur `storeEff` et `releaseEff`.
  Énoncés inchangés.

Aucun énoncé de la base n'a été modifié. Aucun théorème n'a été affaibli pour obtenir une preuve.

## 14. Constats

**Sur les spécifications gelées.** Aucun.

**Constats qui bloquent une règle de la conception.** Aucun. Aucune obligation n'est réfutée.

**Constats sur les témoins de la première livraison (règle 5).**

- `mailSite1` déclare l'autorité 7 que son propre plan crée : une identité future est écrite comme
  `Ref.pre`. `EnvAt mailP envM` est faux ; `envM1`, sans cette autorité, est vrai et émet le même
  plan.
- `storedP` suivi de `release 5` sous `envS`, et la boîte après le site 1 suivie de `release 7`
  sous `envM` : une autorité inactive est déclarée.

**Limites non bloquantes.**

- Le fragment de R0 exclut mutex, atomiques et `writeShared` ; les verdicts qui en dépendent sont
  vacuement vrais (§9).
- `proj` garde un représentant par pas ; les paires physiques secondaires ne sont pas dans le
  domaine de `CorrQ1`.
- `r1a1Site` et `r1a2Site` exécutent le plan pour lire l'état ; ce ne sont pas des contrôles purs
  sur le plan.
- Le lanceur B7 n'a aucune requête de mutex ni d'atomique et ne dispatche pas `writeShared` ;
  F10.4 et F10.5 ne s'instancient pas sur ses trajectoires sans l'étendre.
- Alternative de conception rencontrée : pour `posted`, la première perte pertinente est une
  dérivation `Observe` antérieure à l'O3 (`r` = 11).

## 15. Ce que le travail n'établit pas

- **Événements.** Ni mutex, ni atomiques, ni `writeShared` réalisés ; `HandoffOrdered` sur les plans
  admis non prouvé en universel ; B7-T97 ouvert ; `LifetimeOrdered` et `SafeConcurrentTrace` non
  exercés.
- **Contrôles.** Ni contrôle pur R1-A.1 sur le plan, ni P4 (`AvailableAnchor`), ni ancres
  transitives de R1-A.2, ni H1–H5.
- **Universels non prouvés.** `FreshAfter`, `HeadLinkOnR1MRuns`, `RouteOneLink`, couverture de R2
  (F8.2 (iii)), correspondance de la fermeture R1-M (F8.5 (i)).
- **Admission, préfixes, attente, annulation, devoirs, domaine indépendant.** Rien (F8.6, F8.8,
  F11.1–F11.4).
- **Mutex et atomiques côté B7.** Aucune instance sur les trajectoires du lanceur : il n'a pas de
  requête de mutex ni d'atomique ; F10.4 et F10.5 ne sont partiels que par les théorèmes cités de
  la base.

**Lignes de B7.41.** Texte et colonnes hérités inchangés. Contributions cumulées :

| Ligne | Avant | Après |
|---|---|---|
| B1-R06–08 | aucune | `pre_hb_child` et les jumeaux : instances de `SyncOrdered` côté événements, sans `PC` ni `V` |
| B2-R07 | `cap_covered` | inchangé |
| B3.12.1 | témoins au noyau avec interférence | `run_nF_mono` (identités de frames) ; inchangé sinon |
| B4.9–11 | aucune | règle 4 sur un site à `needs` et `ends` non vides ; `EnvAt` |
| B5.11 | `abortPlan_spec` | inchangé |
| B6.15–18 | aucune | aucune |

Les statuts hérités restent inchangés : bloc B5, 6 `proved` et 12 `partial` ; bloc B6, 6 `proved`
et 24 `partial`.

**Familles F8 à F11.**

| Famille | Avant | Après |
|---|---|---|
| F8 | 5 partial, 3 open | 6 partial, 2 open |
| F9 | 1 proved, 3 partial, 2 open | 1 proved, 4 partial, 1 open |
| F10 | 1 partial, 4 open | 5 partial, 0 open |
| F11 | 1 partial, 4 open | 1 partial, 4 open |

**`OB-C24`.** Non traité ; aucun résultat sur la sûreté des traces de code sûr. Destinataire :
S2-E `OB-C24`, B8/F12.

### Contrôles non réalisés

- Aucune comparaison mécanique, verdict par verdict, entre les trente-huit théorèmes joints et
  leurs redérivations (§10) ; seules la présence et la tenue des énoncés joints sont mécaniques.
- Les quatre recherches bornées de `B7W2` ne sont pas redérivées dans les modules.
- Les rejeux `seq1.lean` et `seq2.lean` ont tourné après le commit `d771289d`, `annex.lean` après
  `0f1618a9`, non à `H7c` ; leurs dépendances (base et `WitEvents`) sont inchangées depuis.
- Le build du dépôt à `H7c` est incrémental ; le build à froid porte sur la copie de `S` corrigée
  par le correctif.
- Les fermetures de dépendances portent sur les 277 théorèmes publics non engendrés des modules B7,
  pas sur les auxiliaires.
- Les énoncés `FreshAfter`, `HeadLinkOnR1MRuns`, `RouteOneLink` sont élaborés hors dépôt ; ils ne
  sont ni prouvés ni réfutés.
- Aucune instance B7 de F10.4 ni de F10.5. Les théorèmes de la base cités sont vérifiés par `#check`
  et `#print axioms` à `H7c` ; leur rattachement à chaque sous-but est une lecture de leurs énoncés
  (`logs/targets.log`) et de leurs docstrings, non un contrôle mécanique.
- Aucun contrôle de `maxHeartbeats` ou `synthInstance` autre que l'absence de leur emploi.

## Annexe A — énoncés élaborés

Signatures produites par `~/Downloads/spec3-b7c-work/tools/sigs.lean` à `H7c` (`pp` de Lean, tous
paramètres visibles), regroupées par module. Les 132 théorèmes écrits, les dix projections de
`Negative` et les définitions.

#### `Ern.ControlFlow.B7.Gen`

- def `Ern.ControlFlow.B7.Gen.At` : `Type`
- def `Ern.ControlFlow.B7.Gen.Ev` : `Type`
- def `Ern.ControlFlow.B7.Gen.mk` : `Ern.ControlFlow.B7.Gen.At`
- def `Ern.ControlFlow.B7.Gen.acc` : `Ern.ConcurrencyModel.Events.Range → Ern.ConcurrencyModel.Events.Kind → Ern.ControlFlow.B7.Gen.At`
- def `Ern.ControlFlow.B7.Gen.sy` : `Ern.ConcurrencyModel.Events.SyncRole Nat → Ern.ControlFlow.B7.Gen.At`
- def `Ern.ControlFlow.B7.Gen.accs` : `(Nat → Ern.ConcurrencyModel.Events.Range) → Ern.ConcurrencyModel.Events.Kind → List Nat → List Ern.ControlFlow.B7.Gen.At`
- def `Ern.ControlFlow.B7.Gen.begins` : `Ern.ConcurrencyModel.SC → Ern.ConcurrencyModel.SC → List Ern.ControlFlow.B7.Gen.At`
- def `Ern.ControlFlow.B7.Gen.ends` : `Ern.ConcurrencyModel.SC → Ern.ConcurrencyModel.SC → List Ern.ControlFlow.B7.Gen.At`
- inductive `Ern.ControlFlow.B7.Gen.Blk` : `Type`
- def `Ern.ControlFlow.B7.Gen.Blk.pre` : `Ern.ControlFlow.B7.Gen.Blk → List (Nat × Ern.ControlFlow.B7.Gen.At)`
- def `Ern.ControlFlow.B7.Gen.Blk.rep` : `Ern.ControlFlow.B7.Gen.Blk → Nat × Ern.ControlFlow.B7.Gen.At`
- def `Ern.ControlFlow.B7.Gen.Blk.post` : `Ern.ControlFlow.B7.Gen.Blk → List (Nat × Ern.ControlFlow.B7.Gen.At)`
- def `Ern.ControlFlow.B7.Gen.Blk.raw` : `Ern.ControlFlow.B7.Gen.Blk → List (Nat × Ern.ControlFlow.B7.Gen.At)`
- def `Ern.ControlFlow.B7.Gen.accBlk` : `Nat → List Ern.ControlFlow.B7.Gen.At → List Ern.ControlFlow.B7.Gen.At → Ern.ControlFlow.B7.Gen.Blk`
- def `Ern.ControlFlow.B7.Gen.real` : `(Nat → Ern.ConcurrencyModel.Events.Range) →   Ern.ConcurrencyModel.SC → Ern.ConcurrencyModel.SC → Ern.ConcurrencyModel.Label → Ern.ControlFlow.B7.Gen.Blk`
- def `Ern.ControlFlow.B7.Gen.InFrag` : `Ern.ConcurrencyModel.Label → Bool`
- def `Ern.ControlFlow.B7.Gen.num` : `Nat → Nat → List (Nat × Ern.ControlFlow.B7.Gen.At) → List Ern.ControlFlow.B7.Gen.Ev`
- def `Ern.ControlFlow.B7.Gen.blk` : `(Nat → Ern.ConcurrencyModel.Events.Range) →   (Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg) →     List Ern.ConcurrencyModel.Label →       (Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)) → Nat → Ern.ControlFlow.B7.Gen.Blk`
- def `Ern.ControlFlow.B7.Gen.evs` : `(Nat → Ern.ConcurrencyModel.Events.Range) →   (Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg) →     List Ern.ConcurrencyModel.Label →       (Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)) → List Ern.ControlFlow.B7.Gen.Ev`
- def `Ern.ControlFlow.B7.Gen.graph` : `(lay : Nat → Ern.ConcurrencyModel.Events.Range) →   (σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg) →     (lbls : List Ern.ConcurrencyModel.Label) →       (att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)) →         Ern.ConcurrencyModel.Events.ListGraph (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length Nat Nat Nat Nat`
- def `Ern.ControlFlow.B7.Gen.syncOf` : `Ern.ControlFlow.B7.Gen.At → Option (Ern.ConcurrencyModel.Events.SyncRole Nat)`
- def `Ern.ControlFlow.B7.Gen.accOf` : `Ern.ControlFlow.B7.Gen.At → Option (Ern.ConcurrencyModel.Events.Acc Nat Nat)`
- def `Ern.ControlFlow.B7.Gen.Plain` : `Ern.ControlFlow.B7.Gen.At → Prop`
- def `Ern.ControlFlow.B7.Gen.isCre` : `Ern.ConcurrencyModel.Label → Bool`
- def `Ern.ControlFlow.B7.Gen.PreOK` : `Nat × Ern.ControlFlow.B7.Gen.At → Prop`
- def `Ern.ControlFlow.B7.Gen.RepOK` : `Ern.ConcurrencyModel.SC → Ern.ConcurrencyModel.Label → Nat × Ern.ControlFlow.B7.Gen.At → Prop`
- def `Ern.ControlFlow.B7.Gen.PostOK` : `Ern.ConcurrencyModel.SC → Ern.ConcurrencyModel.Label → Nat × Ern.ControlFlow.B7.Gen.At → Prop`
- theorem `Ern.ControlFlow.B7.Gen.plain_mk` : `Ern.ControlFlow.B7.Gen.Plain Ern.ControlFlow.B7.Gen.mk`
- theorem `Ern.ControlFlow.B7.Gen.plain_acc` : `∀ (r : Ern.ConcurrencyModel.Events.Range) (k : Ern.ConcurrencyModel.Events.Kind),   Ern.ControlFlow.B7.Gen.Plain (Ern.ControlFlow.B7.Gen.acc r k)`
- theorem `Ern.ControlFlow.B7.Gen.plain_sy` : `∀ (x : Ern.ConcurrencyModel.Events.SyncRole Nat), Ern.ControlFlow.B7.Gen.Plain (Ern.ControlFlow.B7.Gen.sy x)`
- theorem `Ern.ControlFlow.B7.Gen.plain_val` : `∀ (v : Ern.ConcurrencyModel.Events.Validity Nat),   Ern.ControlFlow.B7.Gen.Plain (Ern.ConcurrencyModel.Events.Attrs.validity v)`
- theorem `Ern.ControlFlow.B7.Gen.accBlk_ok` : `∀ {c : Nat} {as rest : List Ern.ControlFlow.B7.Gen.At},   (∀ (a : Ern.ControlFlow.B7.Gen.At),       a ∈ as → Ern.ControlFlow.B7.Gen.syncOf a = none ∧ Ern.ControlFlow.B7.Gen.Plain a) →     (∀ (a : Ern.ControlFlow.B7.Gen.At),         a ∈ rest → Ern.ControlFlow.B7.Gen.syncOf a = none ∧ Ern.ControlFlow.B7.Gen.Plain a) →       (Ern.ControlFlow.B7.Gen.accBlk c as rest).pre = [] ∧         Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.accBlk c as rest).rep.snd = none ∧           Ern.ControlFlow.B7.Gen.Plain (Ern.ControlFlow.B7.Gen.accBlk c as rest).rep.snd ∧             ∀ (x : Nat × Ern.ControlFlow.B7.Gen.At),               x ∈ (Ern.ControlFlow.B7.Gen.accBlk c as rest).post →                 Ern.ControlFlow.B7.Gen.syncOf x.snd = none ∧ Ern.ControlFlow.B7.Gen.Plain x.snd`
- theorem `Ern.ControlFlow.B7.Gen.accs_ok` : `∀ (lay : Nat → Ern.ConcurrencyModel.Events.Range) (k : Ern.ConcurrencyModel.Events.Kind) (ls : List Nat)   (a : Ern.ControlFlow.B7.Gen.At),   a ∈ Ern.ControlFlow.B7.Gen.accs lay k ls → Ern.ControlFlow.B7.Gen.syncOf a = none ∧ Ern.ControlFlow.B7.Gen.Plain a`
- theorem `Ern.ControlFlow.B7.Gen.begins_ok` : `∀ (s s' : Ern.ConcurrencyModel.SC) (a : Ern.ControlFlow.B7.Gen.At),   a ∈ Ern.ControlFlow.B7.Gen.begins s s' → Ern.ControlFlow.B7.Gen.syncOf a = none ∧ Ern.ControlFlow.B7.Gen.Plain a`
- theorem `Ern.ControlFlow.B7.Gen.ends_ok` : `∀ (s s' : Ern.ConcurrencyModel.SC) (a : Ern.ControlFlow.B7.Gen.At),   a ∈ Ern.ControlFlow.B7.Gen.ends s s' → Ern.ControlFlow.B7.Gen.syncOf a = none ∧ Ern.ControlFlow.B7.Gen.Plain a`
- theorem `Ern.ControlFlow.B7.Gen.quiet_ok` : `∀ {s : Ern.ConcurrencyModel.SC} {l : Ern.ConcurrencyModel.Label} {b : Ern.ControlFlow.B7.Gen.Blk},   (∀ (x : Nat × Ern.ControlFlow.B7.Gen.At), x ∈ b.pre → Ern.ControlFlow.B7.Gen.PreOK x) →     Ern.ControlFlow.B7.Gen.syncOf b.rep.snd = none ∧ Ern.ControlFlow.B7.Gen.Plain b.rep.snd →       (∀ (x : Nat × Ern.ControlFlow.B7.Gen.At),           x ∈ b.post → Ern.ControlFlow.B7.Gen.syncOf x.snd = none ∧ Ern.ControlFlow.B7.Gen.Plain x.snd) →         (∀ (x : Nat × Ern.ControlFlow.B7.Gen.At), x ∈ b.pre → Ern.ControlFlow.B7.Gen.PreOK x) ∧           Ern.ControlFlow.B7.Gen.RepOK s l b.rep ∧             ∀ (x : Nat × Ern.ControlFlow.B7.Gen.At), x ∈ b.post → Ern.ControlFlow.B7.Gen.PostOK s l x`
- theorem `Ern.ControlFlow.B7.Gen.mapc_ok` : `∀ {c : Nat} {l : List Ern.ControlFlow.B7.Gen.At},   (∀ (a : Ern.ControlFlow.B7.Gen.At), a ∈ l → Ern.ControlFlow.B7.Gen.syncOf a = none ∧ Ern.ControlFlow.B7.Gen.Plain a) →     ∀ (x : Nat × Ern.ControlFlow.B7.Gen.At),       x ∈ List.map (fun x => (c, x)) l → Ern.ControlFlow.B7.Gen.syncOf x.snd = none ∧ Ern.ControlFlow.B7.Gen.Plain x.snd`
- theorem `Ern.ControlFlow.B7.Gen.real_ok` : `∀ (lay : Nat → Ern.ConcurrencyModel.Events.Range) (s s' : Ern.ConcurrencyModel.SC) (l : Ern.ConcurrencyModel.Label),   (∀ (x : Nat × Ern.ControlFlow.B7.Gen.At),       x ∈ (Ern.ControlFlow.B7.Gen.real lay s s' l).pre → Ern.ControlFlow.B7.Gen.PreOK x) ∧     Ern.ControlFlow.B7.Gen.RepOK s l (Ern.ControlFlow.B7.Gen.real lay s s' l).rep ∧       ∀ (x : Nat × Ern.ControlFlow.B7.Gen.At),         x ∈ (Ern.ControlFlow.B7.Gen.real lay s s' l).post → Ern.ControlFlow.B7.Gen.PostOK s l x`
- def `Ern.ControlFlow.B7.Gen.OLt` : `Ern.ConcurrencyModel.Events.Origin → Ern.ConcurrencyModel.Events.Origin → Prop`
- theorem `Ern.ControlFlow.B7.Gen.mem_num` : `∀ {i p : Nat} {l : List (Nat × Ern.ControlFlow.B7.Gen.At)} {e : Ern.ControlFlow.B7.Gen.Ev},   e ∈ Ern.ControlFlow.B7.Gen.num i p l →     ∃ q h, e = { ctx := l[q].fst, origin := { step := i, pos := p + q }, attrs := l[q].snd }`
- theorem `Ern.ControlFlow.B7.Gen.getElem_mem_num` : `∀ {i p : Nat} {l : List (Nat × Ern.ControlFlow.B7.Gen.At)} (q : Nat) (h : q < l.length),   { ctx := l[q].fst, origin := { step := i, pos := p + q }, attrs := l[q].snd } ∈ Ern.ControlFlow.B7.Gen.num i p l`
- theorem `Ern.ControlFlow.B7.Gen.num_sorted` : `∀ (i p : Nat) (l : List (Nat × Ern.ControlFlow.B7.Gen.At)),   List.Pairwise (fun a b => Ern.ControlFlow.B7.Gen.OLt a.origin b.origin) (Ern.ControlFlow.B7.Gen.num i p l)`
- theorem `Ern.ControlFlow.B7.Gen.range_sorted` : `∀ (n : Nat), List.Pairwise (fun x1 x2 => x1 < x2) (List.range n)`
- theorem `Ern.ControlFlow.B7.Gen.mem_evs` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   {e : Ern.ControlFlow.B7.Gen.Ev},   e ∈ Ern.ControlFlow.B7.Gen.evs lay σ lbls att →     ∃ i,       i < lbls.length ∧         ∃ q hq,           e =             { ctx := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q].fst, origin := { step := i, pos := q },               attrs := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q].snd }`
- theorem `Ern.ControlFlow.B7.Gen.evs_sorted` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   List.Pairwise (fun a b => Ern.ControlFlow.B7.Gen.OLt a.origin b.origin) (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)`
- theorem `Ern.ControlFlow.B7.Gen.idx_lt` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   {a b : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},   Ern.ControlFlow.B7.Gen.OLt (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].origin       (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑b].origin →     a < b`
- theorem `Ern.ControlFlow.B7.Gen.origin_inj` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   {a b : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},   (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].origin = (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑b].origin →     a = b`
- def `Ern.ControlFlow.B7.Gen.CreMono` : `(Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg) →   List Ern.ConcurrencyModel.Label → Prop`
- def `Ern.ControlFlow.B7.Gen.JoinAfter` : `List Ern.ConcurrencyModel.Label → Prop`
- def `Ern.ControlFlow.B7.Gen.After` : `(Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg) →   List Ern.ConcurrencyModel.Label → Prop`
- def `Ern.ControlFlow.B7.Gen.TermLast` : `List Ern.ConcurrencyModel.Label → Prop`
- theorem `Ern.ControlFlow.B7.Gen.blk_ok` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i : Nat}   (hi : i < lbls.length),   (∀ (x : Nat × Ern.ControlFlow.B7.Gen.At),       x ∈ (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre → Ern.ControlFlow.B7.Gen.PreOK x) ∧     Ern.ControlFlow.B7.Gen.RepOK (σ i).fst lbls[i] (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).rep ∧       ∀ (x : Nat × Ern.ControlFlow.B7.Gen.At),         x ∈ (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).post → Ern.ControlFlow.B7.Gen.PostOK (σ i).fst lbls[i] x`
- theorem `Ern.ControlFlow.B7.Gen.raw_zone` : `∀ (b : Ern.ControlFlow.B7.Gen.Blk) (q : Nat) (h : q < b.raw.length),   b.raw[q] ∈ b.pre ∧ q < b.pre.length ∨ b.raw[q] = b.rep ∧ q = b.pre.length ∨ b.raw[q] ∈ b.post ∧ b.pre.length < q`
- theorem `Ern.ControlFlow.B7.Gen.raw_ok` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i : Nat}   (hi : i < lbls.length) {q : Nat} (hq : q < (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw.length),   Ern.ControlFlow.B7.Gen.Plain (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q].snd ∧     ∀ (r : Ern.ConcurrencyModel.Events.SyncRole Nat),       Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q].snd = some r →         Ern.ControlFlow.B7.Gen.isCre lbls[i] = true ∧             r = Ern.ConcurrencyModel.Events.SyncRole.spawn (σ i).fst.C.length ∧               q = (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre.length ∨           Ern.ControlFlow.B7.Gen.isCre lbls[i] = true ∧               r = Ern.ConcurrencyModel.Events.SyncRole.start (σ i).fst.C.length ∧                 (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q].fst = (σ i).fst.C.length ∧                   (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre.length < q ∨             (∃ c d,                 lbls[i] = Ern.ConcurrencyModel.Label.join c d ∧                   r = Ern.ConcurrencyModel.Events.SyncRole.join d ∧                     q = (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre.length) ∨               ∃ c,                 lbls[i] = Ern.ConcurrencyModel.Label.terminate c ∧                   r = Ern.ConcurrencyModel.Events.SyncRole.complete c ∧                     (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q].fst = c ∧                       (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre.length < q`
- theorem `Ern.ControlFlow.B7.Gen.ev_at` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   (a : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   ∃ i x q hq,     (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a] =       { ctx := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q].fst, origin := { step := i, pos := q },         attrs := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q].snd }`
- theorem `Ern.ControlFlow.B7.Gen.acc?_of` : `∀ {E : Type} (G : Ern.ConcurrencyModel.Events.Graph E Nat Nat Nat Nat) (e : E) (x : Ern.ControlFlow.B7.Gen.At),   (G.ev e).attrs = x → G.acc? e = Ern.ControlFlow.B7.Gen.accOf x`
- theorem `Ern.ControlFlow.B7.Gen.sync?_of` : `∀ {E : Type} (G : Ern.ConcurrencyModel.Events.Graph E Nat Nat Nat Nat) (e : E) (x : Ern.ControlFlow.B7.Gen.At),   (G.ev e).attrs = x → G.sync? e = Ern.ControlFlow.B7.Gen.syncOf x`
- theorem `Ern.ControlFlow.B7.Gen.acc?_eq` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   (a : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.acc? a =     Ern.ControlFlow.B7.Gen.accOf (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].attrs`
- theorem `Ern.ControlFlow.B7.Gen.sync?_eq` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   (a : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.sync? a =     Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].attrs`
- theorem `Ern.ControlFlow.B7.Gen.ev_plain` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   (a : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   Ern.ControlFlow.B7.Gen.Plain (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].attrs`
- theorem `Ern.ControlFlow.B7.Gen.not_atomic` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   (a : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length) {u : Nat} {o : Ern.ConcurrencyModel.MemOrder}   {k : Ern.ConcurrencyModel.Events.UKind Nat},   (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.acc? a ≠ some (Ern.ConcurrencyModel.Events.Acc.atomic u o k)`
- theorem `Ern.ControlFlow.B7.Gen.unitOf_none` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   (a : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.unitOf a = none`
- theorem `Ern.ControlFlow.B7.Gen.rf_false` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   (a b : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   ¬(Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.rf a b`
- theorem `Ern.ControlFlow.B7.Gen.mo_false` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   (a b : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   ¬(Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.mo a b`
- theorem `Ern.ControlFlow.B7.Gen.eco_false` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   (a b : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   ¬(Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.ECO a b`
- theorem `Ern.ControlFlow.B7.Gen.sw_fwd` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ControlFlow.B7.Gen.CreMono σ lbls →     Ern.ControlFlow.B7.Gen.JoinAfter lbls →       ∀ {a b : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},         (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.SW a b → a < b`
- theorem `Ern.ControlFlow.B7.Gen.posw_lt` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ControlFlow.B7.Gen.CreMono σ lbls →     Ern.ControlFlow.B7.Gen.JoinAfter lbls →       ∀ {a b : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},         (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.PoSw a b → a < b`
- theorem `Ern.ControlFlow.B7.Gen.hb_lt` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ControlFlow.B7.Gen.CreMono σ lbls →     Ern.ControlFlow.B7.Gen.JoinAfter lbls →       ∀ {a b : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},         (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.HB a b → a < b`
- theorem `Ern.ControlFlow.B7.Gen.gen_rfWF` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.RfWF`
- theorem `Ern.ControlFlow.B7.Gen.gen_moTotal` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.MoTotal`
- theorem `Ern.ControlFlow.B7.Gen.gen_rmwAtomic` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.RmwAtomic`
- theorem `Ern.ControlFlow.B7.Gen.gen_coherence` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ControlFlow.B7.Gen.CreMono σ lbls →     Ern.ControlFlow.B7.Gen.JoinAfter lbls → (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.Coherence`
- theorem `Ern.ControlFlow.B7.Gen.gen_hbIrrefl` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ControlFlow.B7.Gen.CreMono σ lbls →     Ern.ControlFlow.B7.Gen.JoinAfter lbls → (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.HbIrrefl`
- theorem `Ern.ControlFlow.B7.Gen.gen_noThinAirERN` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ControlFlow.B7.Gen.CreMono σ lbls →     Ern.ControlFlow.B7.Gen.JoinAfter lbls → (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.NoThinAirERN`
- theorem `Ern.ControlFlow.B7.Gen.gen_scConsistent` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.SCConsistent`
- theorem `Ern.ControlFlow.B7.Gen.gen_consistent` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ControlFlow.B7.Gen.CreMono σ lbls →     Ern.ControlFlow.B7.Gen.JoinAfter lbls → (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.EventConsistent`
- theorem `Ern.ControlFlow.B7.Gen.gen_orderLegal` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.OrderLegal`
- theorem `Ern.ControlFlow.B7.Gen.gen_finitePast` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.FiniteCausalPast`
- theorem `Ern.ControlFlow.B7.Gen.lstep_create` : `∀ {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout} {lbl : Ern.ConcurrencyModel.Label}   {st st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg},   Ern.ConcurrencyModel.LStep ks L lbl st st' →     Ern.ControlFlow.B7.Gen.isCre lbl = true → st'.fst.C.length = st.fst.C.length + 1`
- theorem `Ern.ControlFlow.B7.Gen.lstep_terminate_done` : `∀ {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout} {c : Nat}   {st st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg},   Ern.ConcurrencyModel.LStep ks L (Ern.ConcurrencyModel.Label.terminate c) st st' →     Ern.ConcurrencyModel.lifeOf st'.fst c = some Ern.ConcurrencyModel.Life.done`
- theorem `Ern.ControlFlow.B7.Gen.creMono_of_run` : `∀ {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label},   Ern.ConcurrencyModel.EncapRun pm ks L σ lbls → Ern.ControlFlow.B7.Gen.CreMono σ lbls`
- theorem `Ern.ControlFlow.B7.Gen.joinAfter_of_run` : `∀ {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label},   Ern.ConcurrencyModel.EncapRun pm ks L σ lbls → Ern.ControlFlow.B7.Gen.JoinAfter lbls`
- theorem `Ern.ControlFlow.B7.Gen.after_of_run` : `∀ {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label},   Ern.ConcurrencyModel.EncapRun pm ks L σ lbls → Ern.ControlFlow.B7.Gen.After σ lbls`
- theorem `Ern.ControlFlow.B7.Gen.termLast_of_run` : `∀ {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label},   Ern.ConcurrencyModel.EncapRun pm ks L σ lbls → Ern.ControlFlow.B7.Gen.TermLast lbls`
- theorem `Ern.ControlFlow.B7.Gen.run_consistent` : `∀ {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label},   Ern.ConcurrencyModel.EncapRun pm ks L σ lbls →     ∀ (lay : Nat → Ern.ConcurrencyModel.Events.Range) (att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)),       (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.EventConsistent ∧         (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.OrderLegal ∧           (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.FiniteCausalPast`
- def `Ern.ControlFlow.B7.Gen.PostShape` : `List (Nat × Ern.ControlFlow.B7.Gen.At) → Prop`
- theorem `Ern.ControlFlow.B7.Gen.real_shape` : `∀ (lay : Nat → Ern.ConcurrencyModel.Events.Range) (s s' : Ern.ConcurrencyModel.SC) (l : Ern.ConcurrencyModel.Label),   Ern.ControlFlow.B7.Gen.PostShape (Ern.ControlFlow.B7.Gen.real lay s s' l).post`
- theorem `Ern.ControlFlow.B7.Gen.role_pos` : `∀ {A B : List (Nat × Ern.ControlFlow.B7.Gen.At)} {y : Nat × Ern.ControlFlow.B7.Gen.At},   (∀ (x : Nat × Ern.ControlFlow.B7.Gen.At), x ∈ A → Ern.ControlFlow.B7.Gen.syncOf x.snd = none) →     (∀ (x : Nat × Ern.ControlFlow.B7.Gen.At), x ∈ B → Ern.ControlFlow.B7.Gen.syncOf x.snd = none) →       ∀ {q : Nat} (hq : q < (A ++ y :: B).length),         Ern.ControlFlow.B7.Gen.syncOf (A ++ y :: B)[q].snd ≠ none → q = A.length`
- theorem `Ern.ControlFlow.B7.Gen.blk_shape` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} (i : Nat),   i < lbls.length → Ern.ControlFlow.B7.Gen.PostShape (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).post`
- theorem `Ern.ControlFlow.B7.Gen.raw_rep` : `∀ (b : Ern.ControlFlow.B7.Gen.Blk) (h : b.pre.length < b.raw.length), b.raw[b.pre.length] = b.rep`
- theorem `Ern.ControlFlow.B7.Gen.raw_post` : `∀ (b : Ern.ControlFlow.B7.Gen.Blk) (q : Nat) (hq : q < b.raw.length),   b.pre.length < q → ∃ h, b.raw[q] = b.post[q - b.pre.length - 1]`
- theorem `Ern.ControlFlow.B7.Gen.post_role_unique` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i : Nat},   i < lbls.length →     ∀ {q1 q2 : Nat} (h1 : q1 < (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw.length)       (h2 : q2 < (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw.length),       (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre.length < q1 →         (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre.length < q2 →           Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q1].snd ≠ none →             Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q2].snd ≠ none → q1 = q2`
- theorem `Ern.ControlFlow.B7.Gen.accBlk_rep_ctx` : `∀ (c : Nat) (as rest : List Ern.ControlFlow.B7.Gen.At), (Ern.ControlFlow.B7.Gen.accBlk c as rest).rep.fst = c`
- theorem `Ern.ControlFlow.B7.Gen.real_rep_ctx` : `∀ (lay : Nat → Ern.ConcurrencyModel.Events.Range) (s s' : Ern.ConcurrencyModel.SC) (l : Ern.ConcurrencyModel.Label),   (Ern.ControlFlow.B7.Gen.real lay s s' l).rep.fst = l.requester`
- theorem `Ern.ControlFlow.B7.Gen.real_rep_spawn` : `∀ (lay : Nat → Ern.ConcurrencyModel.Events.Range) (s s' : Ern.ConcurrencyModel.SC) {l : Ern.ConcurrencyModel.Label},   Ern.ControlFlow.B7.Gen.isCre l = true →     (Ern.ControlFlow.B7.Gen.real lay s s' l).rep.snd =       Ern.ControlFlow.B7.Gen.sy (Ern.ConcurrencyModel.Events.SyncRole.spawn s.C.length)`
- theorem `Ern.ControlFlow.B7.Gen.isCre_of_creates` : `∀ {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {s c : Nat},   Ern.ConcurrencyModel.Creates σ lbls s c → ∃ hs, Ern.ControlFlow.B7.Gen.isCre lbls[s] = true ∧ c = (σ s).fst.C.length`
- theorem `Ern.ControlFlow.B7.Gen.creates_of` : `∀ {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {s : Nat} (hs : s < lbls.length),   Ern.ControlFlow.B7.Gen.isCre lbls[s] = true → Ern.ConcurrencyModel.Creates σ lbls s (σ s).fst.C.length`
- def `Ern.ControlFlow.B7.Gen.proj` : `(lay : Nat → Ern.ConcurrencyModel.Events.Range) →   (σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg) →     (lbls : List Ern.ConcurrencyModel.Label) →       (att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)) →         Ern.ConcurrencyModel.StepEvents (Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length)`
- theorem `Ern.ControlFlow.B7.Gen.find_of` : `∀ {n : Nat} {p : Fin n → Bool} {a : Fin n},   p a = true → (∀ (b : Fin n), p b = true → b = a) → List.find? p (List.finRange n) = some a`
- theorem `Ern.ControlFlow.B7.Gen.blk_rep` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i : Nat}   (hi : i < lbls.length),   (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).rep =     (Ern.ControlFlow.B7.Gen.real lay (σ i).fst (σ (i + 1)).fst lbls[i]).rep`
- theorem `Ern.ControlFlow.B7.Gen.proj_ev` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} (i : Nat),   (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).ev i =     List.find?       (fun a =>         decide           ((Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].origin =             { step := i, pos := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre.length }))       (List.finRange (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length)`
- theorem `Ern.ControlFlow.B7.Gen.proj_start` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} (c : Nat),   (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).start c =     List.find?       (fun a =>         decide           (Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].attrs =             some (Ern.ConcurrencyModel.Events.SyncRole.start c)))       (List.finRange (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length)`
- theorem `Ern.ControlFlow.B7.Gen.proj_complete` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} (c : Nat),   (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).complete c =     List.find?       (fun a =>         decide           (Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].attrs =             some (Ern.ConcurrencyModel.Events.SyncRole.complete c)))       (List.finRange (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length)`
- theorem `Ern.ControlFlow.B7.Gen.ev_origin` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i : Nat}   {e : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},   (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).ev i = some e →     (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].origin =       { step := i, pos := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre.length }`
- theorem `Ern.ControlFlow.B7.Gen.start_sync` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {c : Nat}   {x : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},   (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).start c = some x →     Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑x].attrs =       some (Ern.ConcurrencyModel.Events.SyncRole.start c)`
- theorem `Ern.ControlFlow.B7.Gen.complete_sync` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {c : Nat}   {x : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},   (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).complete c = some x →     Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑x].attrs =       some (Ern.ConcurrencyModel.Events.SyncRole.complete c)`
- theorem `Ern.ControlFlow.B7.Gen.ev_rep` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i : Nat}   {e : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},   (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).ev i = some e →     ∃ x,       (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e] =         { ctx := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).rep.fst,           origin := { step := i, pos := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre.length },           attrs := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).rep.snd }`
- theorem `Ern.ControlFlow.B7.Gen.ev_of` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i : Nat}   {e : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},   (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].origin =       { step := i, pos := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).pre.length } →     (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).ev i = some e`
- theorem `Ern.ControlFlow.B7.Gen.ev_ctx` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i : Nat}   (hi : i < lbls.length) {e : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},   (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).ev i = some e →     (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].ctx = lbls[i].requester`
- theorem `Ern.ControlFlow.B7.Gen.role_spawn` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   {e : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length} {c : Nat},   Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].attrs =       some (Ern.ConcurrencyModel.Events.SyncRole.spawn c) →     ∃ s hs,       Ern.ControlFlow.B7.Gen.isCre lbls[s] = true ∧         c = (σ s).fst.C.length ∧           (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].origin =             { step := s, pos := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att s).pre.length }`
- theorem `Ern.ControlFlow.B7.Gen.role_start` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   {e : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length} {c : Nat},   Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].attrs =       some (Ern.ConcurrencyModel.Events.SyncRole.start c) →     ∃ s hs q hq,       Ern.ControlFlow.B7.Gen.isCre lbls[s] = true ∧         c = (σ s).fst.C.length ∧           (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].ctx = c ∧             (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].origin = { step := s, pos := q } ∧               (Ern.ControlFlow.B7.Gen.blk lay σ lbls att s).pre.length < q ∧                 Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.blk lay σ lbls att s).raw[q].snd ≠ none`
- theorem `Ern.ControlFlow.B7.Gen.role_complete` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   {e : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length} {c : Nat},   Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].attrs =       some (Ern.ConcurrencyModel.Events.SyncRole.complete c) →     ∃ t ht q hq,       lbls[t] = Ern.ConcurrencyModel.Label.terminate c ∧         (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].ctx = c ∧           (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].origin = { step := t, pos := q } ∧             (Ern.ControlFlow.B7.Gen.blk lay σ lbls att t).pre.length < q ∧               Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.blk lay σ lbls att t).raw[q].snd ≠ none`
- theorem `Ern.ControlFlow.B7.Gen.role_join` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   {e : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length} {d : Nat},   Ern.ControlFlow.B7.Gen.syncOf (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].attrs =       some (Ern.ConcurrencyModel.Events.SyncRole.join d) →     ∃ q hq,       (∃ c, lbls[q] = Ern.ConcurrencyModel.Label.join c d) ∧         (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑e].origin =           { step := q, pos := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att q).pre.length }`
- theorem `Ern.ControlFlow.B7.Gen.gen_corresponds` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ControlFlow.B7.Gen.CreMono σ lbls →     Ern.ControlFlow.B7.Gen.After σ lbls →       Ern.ControlFlow.B7.Gen.TermLast lbls →         Ern.ConcurrencyModel.Corresponds (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph σ lbls           (Ern.ControlFlow.B7.Gen.proj lay σ lbls att)`
- theorem `Ern.ControlFlow.B7.Gen.run_corresponds` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout},   Ern.ConcurrencyModel.EncapRun pm ks L σ lbls →     Ern.ConcurrencyModel.Corresponds (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph σ lbls       (Ern.ControlFlow.B7.Gen.proj lay σ lbls att)`
- theorem `Ern.ControlFlow.B7.Gen.mem_evs_at` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i q : Nat},   i < lbls.length →     ∀ (hq : q < (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw.length),       ∃ a,         (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a] =           { ctx := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q].fst, origin := { step := i, pos := q },             attrs := (Ern.ControlFlow.B7.Gen.blk lay σ lbls att i).raw[q].snd }`
- theorem `Ern.ControlFlow.B7.Gen.proj_total` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i : Nat},   i < lbls.length → ∃ e, (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).ev i = some e`
- theorem `Ern.ControlFlow.B7.Gen.real_pre_ctx` : `∀ (lay : Nat → Ern.ConcurrencyModel.Events.Range) (s s' : Ern.ConcurrencyModel.SC) (l : Ern.ConcurrencyModel.Label)   (x : Nat × Ern.ControlFlow.B7.Gen.At), x ∈ (Ern.ControlFlow.B7.Gen.real lay s s' l).pre → x.fst = l.requester`
- theorem `Ern.ControlFlow.B7.Gen.real_cre_post` : `∀ (lay : Nat → Ern.ConcurrencyModel.Events.Range) (s s' : Ern.ConcurrencyModel.SC) {l : Ern.ConcurrencyModel.Label},   Ern.ControlFlow.B7.Gen.isCre l = true →     (Ern.ControlFlow.B7.Gen.real lay s s' l).post =       [(s.C.length, Ern.ControlFlow.B7.Gen.sy (Ern.ConcurrencyModel.Events.SyncRole.start s.C.length))]`
- theorem `Ern.ControlFlow.B7.Gen.pre_hb_child` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ControlFlow.B7.Gen.CreMono σ lbls →     Ern.ControlFlow.B7.Gen.After σ lbls →       Ern.ControlFlow.B7.Gen.TermLast lbls →         ∀ {s : Nat} (hs : s < lbls.length),           Ern.ControlFlow.B7.Gen.isCre lbls[s] = true →             ∀ {a : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length} {q : Nat},               (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].origin = { step := s, pos := q } →                 q < (Ern.ControlFlow.B7.Gen.blk lay σ lbls att s).pre.length →                   ∀ {j : Nat} (hj : j < lbls.length),                     lbls[j].requester = (σ s).fst.C.length →                       ∀ {d : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},                         (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).ev j = some d →                           (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.HB a d`
- theorem `Ern.ControlFlow.B7.Gen.acc_rep_iff` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   (a : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   (∃ i, (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).ev i = some a) ↔     (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].origin.pos =       (Ern.ControlFlow.B7.Gen.blk lay σ lbls att (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].origin.step).pre.length`
- theorem `Ern.ControlFlow.B7.Gen.gen_erase` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ControlFlow.B7.Gen.CreMono σ lbls →     Ern.ControlFlow.B7.Gen.JoinAfter lbls →       (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.erasePure.EventConsistent ∧         (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.erasePure.FiniteCausalPast ∧           ∀ (a b : { e // ¬(Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.Pure e }),             (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.erasePure.HB a b ↔               (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.HB a.val b.val`

#### `Ern.ControlFlow.B7.WitEvents`

- def `Ern.ControlFlow.B7.WitEvents.chk` : `Ern.ConcurrencyModel.SC → List (Nat × Ern.ControlFlow.B7.Req Nat) → Option (List Ern.ConcurrencyModel.SC)`
- def `Ern.ControlFlow.B7.WitEvents.labs` : `List (Nat × Ern.ControlFlow.B7.Req Nat) → List Ern.ConcurrencyModel.Label`
- theorem `Ern.ControlFlow.B7.WitEvents.chk_head` : `∀ {s : Ern.ConcurrencyModel.SC} {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {l : List Ern.ConcurrencyModel.SC},   Ern.ControlFlow.B7.WitEvents.chk s rs = some l → ∃ t, l = s :: t`
- theorem `Ern.ControlFlow.B7.WitEvents.chk_encapRun` : `∀ (pm : Ern.ConcurrencyModel.ProviderMeta) (rs : List (Nat × Ern.ControlFlow.B7.Req Nat)) (s : Ern.ConcurrencyModel.SC)   (l : List Ern.ConcurrencyModel.SC) (d : Ern.ConcurrencyModel.SC),   Ern.ControlFlow.B7.WitEvents.chk s rs = some l →     Ern.ConcurrencyModel.EncapRun pm Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout       (fun i => (l.getD i d, [], [])) (Ern.ControlFlow.B7.WitEvents.labs rs)`
- def `Ern.ControlFlow.B7.WitEvents.quietB` : `Ern.ControlFlow.B7.Gen.At → Bool`
- def `Ern.ControlFlow.B7.WitEvents.QuietFrom` : `List Ern.ControlFlow.B7.Gen.Ev → Nat → Nat → Prop`
- theorem `Ern.ControlFlow.B7.WitEvents.step_mono` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   {a b : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},   ↑a < ↑b →     (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].origin.step ≤       (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑b].origin.step`
- theorem `Ern.ControlFlow.B7.WitEvents.hb_quiet` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)}   {a b : Fin (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length},   Ern.ControlFlow.B7.WitEvents.QuietFrom (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)       (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].ctx (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].origin.step →     (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.HB a b →       (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑b].ctx = (Ern.ControlFlow.B7.Gen.evs lay σ lbls att)[↑a].ctx`
- def `Ern.ControlFlow.B7.WitEvents.linkB` : `List Ern.ControlFlow.B7.Gen.Ev → Nat → Nat → Bool`
- def `Ern.ControlFlow.B7.WitEvents.pathB` : `List Ern.ControlFlow.B7.Gen.Ev → Nat → List Nat → Nat → Bool`
- theorem `Ern.ControlFlow.B7.WitEvents.posw_of_link` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {a b : Nat}   (ha : a < (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length)   (hb : b < (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   Ern.ControlFlow.B7.WitEvents.linkB (Ern.ControlFlow.B7.Gen.evs lay σ lbls att) a b = true →     (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.PoSw ⟨a, ha⟩ ⟨b, hb⟩`
- theorem `Ern.ControlFlow.B7.WitEvents.hb_of_path` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} (ms : List Nat)   {a b : Nat} (ha : a < (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length)   (hb : b < (Ern.ControlFlow.B7.Gen.evs lay σ lbls att).length),   Ern.ControlFlow.B7.WitEvents.pathB (Ern.ControlFlow.B7.Gen.evs lay σ lbls att) a ms b = true →     (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph.HB ⟨a, ha⟩ ⟨b, hb⟩`
- def `Ern.ControlFlow.B7.WitEvents.sts` : `List (Nat × Ern.ControlFlow.B7.Req Nat) → List Ern.ConcurrencyModel.SC`
- def `Ern.ControlFlow.B7.WitEvents.σw` : `List (Nat × Ern.ControlFlow.B7.Req Nat) →   Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg`
- def `Ern.ControlFlow.B7.WitEvents.lay` : `Nat → Ern.ConcurrencyModel.Events.Range`
- def `Ern.ControlFlow.B7.WitEvents.noAtt` : `Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)`
- def `Ern.ControlFlow.B7.WitEvents.Ew` : `List (Nat × Ern.ControlFlow.B7.Req Nat) → List Ern.ControlFlow.B7.Gen.Ev`
- def `Ern.ControlFlow.B7.WitEvents.Gw` : `(rs : List (Nat × Ern.ControlFlow.B7.Req Nat)) →   Ern.ConcurrencyModel.Events.Graph     (Fin       (Ern.ControlFlow.B7.Gen.evs Ern.ControlFlow.B7.WitEvents.lay (Ern.ControlFlow.B7.WitEvents.σw rs)           (Ern.ControlFlow.B7.WitEvents.labs rs) Ern.ControlFlow.B7.WitEvents.noAtt).length)     Nat Nat Nat Nat`
- def `Ern.ControlFlow.B7.WitEvents.Kw` : `(rs : List (Nat × Ern.ControlFlow.B7.Req Nat)) →   Ern.ConcurrencyModel.StepEvents     (Fin       (Ern.ControlFlow.B7.Gen.evs Ern.ControlFlow.B7.WitEvents.lay (Ern.ControlFlow.B7.WitEvents.σw rs)           (Ern.ControlFlow.B7.WitEvents.labs rs) Ern.ControlFlow.B7.WitEvents.noAtt).length)`
- theorem `Ern.ControlFlow.B7.WitEvents.run_of` : `∀ (pm : Ern.ConcurrencyModel.ProviderMeta) {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)},   (Ern.ControlFlow.B7.WitEvents.chk Ern.ConcurrencyModel.f0 rs).isSome = true →     Ern.ConcurrencyModel.EncapRun pm Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout       (Ern.ControlFlow.B7.WitEvents.σw rs) (Ern.ControlFlow.B7.WitEvents.labs rs)`
- theorem `Ern.ControlFlow.B7.WitEvents.no_hb_of_quiet` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {r j : Nat},   r < (Ern.ControlFlow.B7.WitEvents.labs rs).length →     j < (Ern.ControlFlow.B7.WitEvents.labs rs).length →       Ern.ControlFlow.B7.WitEvents.QuietFrom (Ern.ControlFlow.B7.WitEvents.Ew rs)           (Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) r) r →         Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) j ≠             Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) r →           ∀             (b d :               Fin                 (Ern.ControlFlow.B7.Gen.evs Ern.ControlFlow.B7.WitEvents.lay (Ern.ControlFlow.B7.WitEvents.σw rs)                     (Ern.ControlFlow.B7.WitEvents.labs rs) Ern.ControlFlow.B7.WitEvents.noAtt).length),             (Ern.ControlFlow.B7.WitEvents.Kw rs).ev r = some b →               (Ern.ControlFlow.B7.WitEvents.Kw rs).ev j = some d → ¬(Ern.ControlFlow.B7.WitEvents.Gw rs).HB b d`
- inductive `Ern.ControlFlow.B7.WitEvents.Negative` : `List (Nat × Ern.ControlFlow.B7.Req Nat) →   Nat → Nat → Nat → Ern.ConcurrencyModel.LeafAccess → Ern.ConcurrencyModel.LeafAccess → Prop`
- theorem `Ern.ControlFlow.B7.WitEvents.Negative.run` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y →     (Ern.ControlFlow.B7.WitEvents.chk Ern.ConcurrencyModel.f0 rs).isSome = true`
- theorem `Ern.ControlFlow.B7.WitEvents.Negative.pair` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y →     Ern.ConcurrencyModel.ConflictPair Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout       Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw rs) (Ern.ControlFlow.B7.WitEvents.labs rs) i j x y`
- theorem `Ern.ControlFlow.B7.WitEvents.Negative.excl` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y →     Ern.ConcurrencyModel.ExclusivePair Ern.ConcurrencyModel.kFrames (Ern.ControlFlow.B7.WitEvents.σw rs)       (Ern.ControlFlow.B7.WitEvents.labs rs) i j x y`
- theorem `Ern.ControlFlow.B7.WitEvents.Negative.notConfined` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y →     ¬Ern.ConcurrencyModel.ConfinedLeaf Ern.ConcurrencyModel.kFrames x.leaf`
- theorem `Ern.ControlFlow.B7.WitEvents.Negative.first` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y →     Ern.ConcurrencyModel.FirstCompatible Ern.ConcurrencyModel.IncompatModify (Ern.ControlFlow.B7.WitEvents.σw rs) i       (Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) i) x.leaf       (Ern.ConcurrencyModel.usedMode Ern.ConcurrencyModel.kFrames (Ern.ControlFlow.B7.WitEvents.σw rs)         (Ern.ControlFlow.B7.WitEvents.labs rs) j y)       r`
- theorem `Ern.ControlFlow.B7.WitEvents.Negative.left` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y → ∃ a, (Ern.ControlFlow.B7.WitEvents.Kw rs).ev i = some a`
- theorem `Ern.ControlFlow.B7.WitEvents.Negative.right` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y → ∃ d, (Ern.ControlFlow.B7.WitEvents.Kw rs).ev j = some d`
- theorem `Ern.ControlFlow.B7.WitEvents.Negative.loss` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y → ∃ b, (Ern.ControlFlow.B7.WitEvents.Kw rs).ev r = some b`
- theorem `Ern.ControlFlow.B7.WitEvents.Negative.noHb` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y →     ∀       (b d :         Fin           (Ern.ControlFlow.B7.Gen.evs Ern.ControlFlow.B7.WitEvents.lay (Ern.ControlFlow.B7.WitEvents.σw rs)               (Ern.ControlFlow.B7.WitEvents.labs rs) Ern.ControlFlow.B7.WitEvents.noAtt).length),       (Ern.ControlFlow.B7.WitEvents.Kw rs).ev r = some b →         (Ern.ControlFlow.B7.WitEvents.Kw rs).ev j = some d → ¬(Ern.ControlFlow.B7.WitEvents.Gw rs).HB b d`
- theorem `Ern.ControlFlow.B7.WitEvents.Negative.notOrdered` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y →     ¬Ern.ConcurrencyModel.HandoffOrdered Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout         Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw rs) (Ern.ControlFlow.B7.WitEvents.labs rs)         (Ern.ControlFlow.B7.WitEvents.Gw rs) (Ern.ControlFlow.B7.WitEvents.Kw rs)`
- theorem `Ern.ControlFlow.B7.WitEvents.negative_of` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j r : Nat} {x y : Ern.ConcurrencyModel.LeafAccess},   (Ern.ControlFlow.B7.WitEvents.chk Ern.ConcurrencyModel.f0 rs).isSome = true →     i < j →       j < (Ern.ControlFlow.B7.WitEvents.labs rs).length →         x ∈             Ern.ConcurrencyModel.stepAcc Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout               Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw rs) (Ern.ControlFlow.B7.WitEvents.labs rs)               i →           y ∈               Ern.ConcurrencyModel.stepAcc Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout                 Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw rs)                 (Ern.ControlFlow.B7.WitEvents.labs rs) j →             x.leaf = y.leaf →               Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) i ≠                   Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) j →                 x.kind.Writes ∨ y.kind.Writes →                   x.order = none ∨ y.order = none →                     Ern.ConcurrencyModel.ExclusivePair Ern.ConcurrencyModel.kFrames (Ern.ControlFlow.B7.WitEvents.σw rs)                         (Ern.ControlFlow.B7.WitEvents.labs rs) i j x y →                       ¬Ern.ConcurrencyModel.ConfinedLeaf Ern.ConcurrencyModel.kFrames x.leaf →                         Ern.ConcurrencyModel.FirstCompatible Ern.ConcurrencyModel.IncompatModify                             (Ern.ControlFlow.B7.WitEvents.σw rs) i                             (Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) i) x.leaf                             (Ern.ConcurrencyModel.usedMode Ern.ConcurrencyModel.kFrames                               (Ern.ControlFlow.B7.WitEvents.σw rs) (Ern.ControlFlow.B7.WitEvents.labs rs) j y)                             r →                           r < j →                             Ern.ControlFlow.B7.WitEvents.QuietFrom (Ern.ControlFlow.B7.WitEvents.Ew rs)                                 (Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) r) r →                               Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) j ≠                                   Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) r →                                 Ern.ControlFlow.B7.WitEvents.Negative rs i j r x y`
- theorem `Ern.ControlFlow.B7.WitEvents.pairHandoff_of` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {i j : Nat} {x y : Ern.ConcurrencyModel.LeafAccess} (r kb kd : Nat),   Ern.ConcurrencyModel.FirstCompatible Ern.ConcurrencyModel.IncompatModify (Ern.ControlFlow.B7.WitEvents.σw rs) i       (Ern.ConcurrencyModel.ctxAt (Ern.ControlFlow.B7.WitEvents.labs rs) i) x.leaf       (Ern.ConcurrencyModel.usedMode Ern.ConcurrencyModel.kFrames (Ern.ControlFlow.B7.WitEvents.σw rs)         (Ern.ControlFlow.B7.WitEvents.labs rs) j y)       r →     r < j →       Option.map Fin.val ((Ern.ControlFlow.B7.WitEvents.Kw rs).ev r) = some kb →         Option.map Fin.val ((Ern.ControlFlow.B7.WitEvents.Kw rs).ev j) = some kd →           ∀ (ms : List Nat),             Ern.ControlFlow.B7.WitEvents.pathB (Ern.ControlFlow.B7.WitEvents.Ew rs) kb ms kd = true →               Ern.ConcurrencyModel.PairHandoff Ern.ConcurrencyModel.IncompatModify Ern.ConcurrencyModel.kFrames                 (Ern.ControlFlow.B7.WitEvents.σw rs) (Ern.ControlFlow.B7.WitEvents.labs rs)                 (Ern.ControlFlow.B7.WitEvents.Gw rs) (Ern.ControlFlow.B7.WitEvents.Kw rs) i j x y`
- theorem `Ern.ControlFlow.B7.WitEvents.hb_of_steps` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)} {r j : Nat} (kb kd : Nat),   Option.map Fin.val ((Ern.ControlFlow.B7.WitEvents.Kw rs).ev r) = some kb →     Option.map Fin.val ((Ern.ControlFlow.B7.WitEvents.Kw rs).ev j) = some kd →       ∀ (ms : List Nat),         Ern.ControlFlow.B7.WitEvents.pathB (Ern.ControlFlow.B7.WitEvents.Ew rs) kb ms kd = true →           ∃ b d,             (Ern.ControlFlow.B7.WitEvents.Kw rs).ev r = some b ∧               (Ern.ControlFlow.B7.WitEvents.Kw rs).ev j = some d ∧ (Ern.ControlFlow.B7.WitEvents.Gw rs).HB b d`
- theorem `Ern.ControlFlow.B7.WitEvents.handoffOrdered_of_list` : `∀ {rs : List (Nat × Ern.ControlFlow.B7.Req Nat)}   (ps : List (Nat × Nat × Ern.ConcurrencyModel.LeafAccess × Ern.ConcurrencyModel.LeafAccess)),   (Ern.ConcurrencyModel.PairCheck Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout       Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw rs) (Ern.ControlFlow.B7.WitEvents.labs rs)       fun i j x y => (i, j, x, y) ∈ ps) →     (∀ (q : Nat × Nat × Ern.ConcurrencyModel.LeafAccess × Ern.ConcurrencyModel.LeafAccess),         q ∈ ps →           Ern.ConcurrencyModel.ExclusivePair Ern.ConcurrencyModel.kFrames (Ern.ControlFlow.B7.WitEvents.σw rs)               (Ern.ControlFlow.B7.WitEvents.labs rs) q.fst q.snd.fst q.snd.snd.fst q.snd.snd.snd →             ¬Ern.ConcurrencyModel.ConfinedLeaf Ern.ConcurrencyModel.kFrames q.snd.snd.fst.leaf →               Ern.ConcurrencyModel.PairHandoff Ern.ConcurrencyModel.IncompatModify Ern.ConcurrencyModel.kFrames                 (Ern.ControlFlow.B7.WitEvents.σw rs) (Ern.ControlFlow.B7.WitEvents.labs rs)                 (Ern.ControlFlow.B7.WitEvents.Gw rs) (Ern.ControlFlow.B7.WitEvents.Kw rs) q.fst q.snd.fst q.snd.snd.fst                 q.snd.snd.snd) →       Ern.ConcurrencyModel.HandoffOrdered Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout         Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw rs) (Ern.ControlFlow.B7.WitEvents.labs rs)         (Ern.ControlFlow.B7.WitEvents.Gw rs) (Ern.ControlFlow.B7.WitEvents.Kw rs)`
- def `Ern.ControlFlow.B7.WitEvents.K` : `Nat → Ern.ControlFlow.B4.KOp Nat → Nat × Ern.ControlFlow.B7.Req Nat`
- def `Ern.ControlFlow.B7.WitEvents.owner` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.retained` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.leftover` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.twoWitnesses` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.gated` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.ungated` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.mailbox` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.posted` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.lentByHandle` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.delegate15` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.retainedX` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.leftoverX` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.gatedX` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.postedX` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.ungatedX` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.wr` : `Nat → Ern.ConcurrencyModel.LeafAccess`
- def `Ern.ControlFlow.B7.WitEvents.rd` : `Nat → Ern.ConcurrencyModel.LeafAccess`
- theorem `Ern.ControlFlow.B7.WitEvents.retained_negative` : `Ern.ControlFlow.B7.WitEvents.Negative Ern.ControlFlow.B7.WitEvents.retainedX 7 9 8 (Ern.ControlFlow.B7.WitEvents.wr 3)   (Ern.ControlFlow.B7.WitEvents.rd 3)`
- theorem `Ern.ControlFlow.B7.WitEvents.leftover_negative` : `Ern.ControlFlow.B7.WitEvents.Negative Ern.ControlFlow.B7.WitEvents.leftoverX 7 9 8 (Ern.ControlFlow.B7.WitEvents.wr 3)   (Ern.ControlFlow.B7.WitEvents.rd 3)`
- theorem `Ern.ControlFlow.B7.WitEvents.gated_negative` : `Ern.ControlFlow.B7.WitEvents.Negative Ern.ControlFlow.B7.WitEvents.gatedX 8 10 9 (Ern.ControlFlow.B7.WitEvents.wr 3)   (Ern.ControlFlow.B7.WitEvents.rd 3)`
- theorem `Ern.ControlFlow.B7.WitEvents.posted_negative` : `Ern.ControlFlow.B7.WitEvents.Negative Ern.ControlFlow.B7.WitEvents.postedX 10 14 11 (Ern.ControlFlow.B7.WitEvents.wr 6)   (Ern.ControlFlow.B7.WitEvents.rd 6)`
- theorem `Ern.ControlFlow.B7.WitEvents.delegate15_negative` : `Ern.ControlFlow.B7.WitEvents.Negative Ern.ControlFlow.B7.WitEvents.delegate15 9 14 10   (Ern.ControlFlow.B7.WitEvents.wr 1) (Ern.ControlFlow.B7.WitEvents.wr 1)`
- def `Ern.ControlFlow.B7.WitEvents.retainedT` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.leftoverT` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitEvents.delegate15T` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- theorem `Ern.ControlFlow.B7.WitEvents.retained_twin` : `(Ern.ControlFlow.B7.WitEvents.chk Ern.ConcurrencyModel.f0 Ern.ControlFlow.B7.WitEvents.retainedT).isSome = true ∧   Ern.ConcurrencyModel.ConflictPair Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout       Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.retainedT)       (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.retainedT) 6 9 (Ern.ControlFlow.B7.WitEvents.wr 3)       (Ern.ControlFlow.B7.WitEvents.rd 3) ∧     Ern.ConcurrencyModel.ExclusivePair Ern.ConcurrencyModel.kFrames         (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.retainedT)         (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.retainedT) 6 9         (Ern.ControlFlow.B7.WitEvents.wr 3) (Ern.ControlFlow.B7.WitEvents.rd 3) ∧       Ern.ConcurrencyModel.FirstCompatible Ern.ConcurrencyModel.IncompatModify           (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.retainedT) 6 0 3           Ern.MemoryModel.Access.Mode.observe 8 ∧         (∃ b d,             (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.retainedT).ev 8 = some b ∧               (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.retainedT).ev 9 = some d ∧                 (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.retainedT).HB b d) ∧           Ern.ConcurrencyModel.HandoffOrdered Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout             Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.retainedT)             (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.retainedT)             (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.retainedT)             (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.retainedT)`
- theorem `Ern.ControlFlow.B7.WitEvents.leftover_twin` : `(Ern.ControlFlow.B7.WitEvents.chk Ern.ConcurrencyModel.f0 Ern.ControlFlow.B7.WitEvents.leftoverT).isSome = true ∧   Ern.ConcurrencyModel.ConflictPair Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout       Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.leftoverT)       (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.leftoverT) 4 6 (Ern.ControlFlow.B7.WitEvents.wr 3)       (Ern.ControlFlow.B7.WitEvents.wr 3) ∧     Ern.ConcurrencyModel.ExclusivePair Ern.ConcurrencyModel.kFrames         (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.leftoverT)         (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.leftoverT) 4 6         (Ern.ControlFlow.B7.WitEvents.wr 3) (Ern.ControlFlow.B7.WitEvents.wr 3) ∧       Ern.ConcurrencyModel.FirstCompatible Ern.ConcurrencyModel.IncompatModify           (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.leftoverT) 4 0 3           Ern.MemoryModel.Access.Mode.modify 5 ∧         (∃ b d,             (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.leftoverT).ev 5 = some b ∧               (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.leftoverT).ev 6 = some d ∧                 (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.leftoverT).HB b d) ∧           Ern.ConcurrencyModel.HandoffOrdered Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout             Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.leftoverT)             (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.leftoverT)             (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.leftoverT)             (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.leftoverT)`
- theorem `Ern.ControlFlow.B7.WitEvents.gated_twin` : `(Ern.ControlFlow.B7.WitEvents.chk Ern.ConcurrencyModel.f0 Ern.ControlFlow.B7.WitEvents.ungatedX).isSome = true ∧   Ern.ConcurrencyModel.ConflictPair Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout       Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.ungatedX)       (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.ungatedX) 4 7 (Ern.ControlFlow.B7.WitEvents.wr 3)       (Ern.ControlFlow.B7.WitEvents.wr 3) ∧     Ern.ConcurrencyModel.ExclusivePair Ern.ConcurrencyModel.kFrames         (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.ungatedX)         (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.ungatedX) 4 7         (Ern.ControlFlow.B7.WitEvents.wr 3) (Ern.ControlFlow.B7.WitEvents.wr 3) ∧       Ern.ConcurrencyModel.FirstCompatible Ern.ConcurrencyModel.IncompatModify           (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.ungatedX) 4 0 3           Ern.MemoryModel.Access.Mode.modify 6 ∧         (∃ b d,             (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.ungatedX).ev 6 = some b ∧               (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.ungatedX).ev 7 = some d ∧                 (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.ungatedX).HB b d) ∧           Ern.ConcurrencyModel.HandoffOrdered Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout             Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.ungatedX)             (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.ungatedX)             (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.ungatedX)             (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.ungatedX)`
- theorem `Ern.ControlFlow.B7.WitEvents.delegate15_twin` : `(Ern.ControlFlow.B7.WitEvents.chk Ern.ConcurrencyModel.f0 Ern.ControlFlow.B7.WitEvents.delegate15T).isSome = true ∧   Ern.ConcurrencyModel.ConflictPair Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout       Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.delegate15T)       (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.delegate15T) 9 16       (Ern.ControlFlow.B7.WitEvents.wr 1) (Ern.ControlFlow.B7.WitEvents.wr 1) ∧     Ern.ConcurrencyModel.ExclusivePair Ern.ConcurrencyModel.kFrames         (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.delegate15T)         (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.delegate15T) 9 16         (Ern.ControlFlow.B7.WitEvents.wr 1) (Ern.ControlFlow.B7.WitEvents.wr 1) ∧       Ern.ConcurrencyModel.FirstCompatible Ern.ConcurrencyModel.IncompatModify           (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.delegate15T) 9 2 1           Ern.MemoryModel.Access.Mode.modify 10 ∧         (∃ b d,             (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.delegate15T).ev 10 = some b ∧               (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.delegate15T).ev 16 = some d ∧                 (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.delegate15T).HB b d) ∧           Ern.ConcurrencyModel.HandoffOrdered Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout             Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.delegate15T)             (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.delegate15T)             (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.delegate15T)             (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.delegate15T)`
- theorem `Ern.ControlFlow.B7.WitEvents.ungated_transfer` : `(Ern.ControlFlow.B7.WitEvents.chk Ern.ConcurrencyModel.f0 Ern.ControlFlow.B7.WitEvents.ungatedX).isSome = true ∧   Ern.ConcurrencyModel.stepAcc Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout         Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.ungatedX)         (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.ungatedX) 6 =       [] ∧     (∀ (j : Nat) (x y : Ern.ConcurrencyModel.LeafAccess),         ¬Ern.ConcurrencyModel.ConflictPair Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout             Ern.ConcurrencyModel.refOrders (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.ungatedX)             (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.ungatedX) 6 j x y) ∧       (Ern.ControlFlow.B7.WitEvents.Ew Ern.ControlFlow.B7.WitEvents.ungatedX)[10]? =           some             { ctx := 0, origin := { step := 6, pos := 1 },               attrs :=                 Ern.ControlFlow.B7.Gen.acc (Ern.ControlFlow.B7.WitEvents.lay 3)                   Ern.ConcurrencyModel.Events.Kind.read } ∧         (Ern.ControlFlow.B7.WitEvents.Ew Ern.ControlFlow.B7.WitEvents.ungatedX)[11]? =             some               { ctx := 0, origin := { step := 6, pos := 2 },                 attrs :=                   Ern.ControlFlow.B7.Gen.acc (Ern.ControlFlow.B7.WitEvents.lay 4)                     Ern.ConcurrencyModel.Events.Kind.write } ∧           (Ern.ControlFlow.B7.WitEvents.Ew Ern.ControlFlow.B7.WitEvents.ungatedX)[12]? =               some { ctx := 0, origin := { step := 6, pos := 3 }, attrs := Ern.ControlFlow.B7.Gen.mk } ∧             (Ern.ControlFlow.B7.WitEvents.Ew Ern.ControlFlow.B7.WitEvents.ungatedX)[15]? =                 some                   { ctx := 1, origin := { step := 7, pos := 0 },                     attrs :=                       Ern.ControlFlow.B7.Gen.acc (Ern.ControlFlow.B7.WitEvents.lay 3)                         Ern.ConcurrencyModel.Events.Kind.write } ∧               Option.map Fin.val ((Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.ungatedX).ev 6) =                   some 13 ∧                 Ern.ConcurrencyModel.FirstCompatible Ern.ConcurrencyModel.IncompatModify                     (Ern.ControlFlow.B7.WitEvents.σw Ern.ControlFlow.B7.WitEvents.ungatedX) 6 0 3                     Ern.MemoryModel.Access.Mode.modify 6 ∧                   (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.ungatedX).Conflict                       ⟨10, Ern.ControlFlow.B7.WitEvents.ungated_transfer._proof_1⟩                       ⟨15, Ern.ControlFlow.B7.WitEvents.ungated_transfer._proof_2⟩ ∧                     (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.ungatedX).po                         ⟨10, Ern.ControlFlow.B7.WitEvents.ungated_transfer._proof_1⟩                         ⟨12, Ern.ControlFlow.B7.WitEvents.ungated_transfer._proof_3⟩ ∧                       (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.ungatedX).po                           ⟨11, Ern.ControlFlow.B7.WitEvents.ungated_transfer._proof_4⟩                           ⟨13, Ern.ControlFlow.B7.WitEvents.ungated_transfer._proof_5⟩ ∧                         (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.ungatedX).HB                             ⟨12, Ern.ControlFlow.B7.WitEvents.ungated_transfer._proof_3⟩                             ⟨15, Ern.ControlFlow.B7.WitEvents.ungated_transfer._proof_2⟩ ∧                           (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.ungatedX).HB                             ⟨10, Ern.ControlFlow.B7.WitEvents.ungated_transfer._proof_1⟩                             ⟨15, Ern.ControlFlow.B7.WitEvents.ungated_transfer._proof_2⟩`
- theorem `Ern.ControlFlow.B7.WitEvents.proj_none` : `∀ {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)} {i : Nat},   lbls.length ≤ i → (Ern.ControlFlow.B7.Gen.proj lay σ lbls att).ev i = none`
- theorem `Ern.ControlFlow.B7.WitEvents.corrQ4_gen` : `∀ {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout} {R : Ern.ConcurrencyModel.CtlOrders}   {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ConcurrencyModel.CorrQ4 ks L R σ lbls (Ern.ControlFlow.B7.Gen.proj lay σ lbls att)`
- theorem `Ern.ControlFlow.B7.WitEvents.stepOrders_gen` : `∀ {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout} {R : Ern.ConcurrencyModel.CtlOrders}   {lay : Nat → Ern.ConcurrencyModel.Events.Range}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label} {att : Nat → List (Nat × Ern.ConcurrencyModel.Events.Range)},   Ern.ConcurrencyModel.StepOrders ks L R σ lbls (Ern.ControlFlow.B7.Gen.graph lay σ lbls att).toGraph     (Ern.ControlFlow.B7.Gen.proj lay σ lbls att)`
- theorem `Ern.ControlFlow.B7.WitEvents.corrQ1_fails_on_ungated` : `∀   (D :     Ern.ConcurrencyModel.AccessData (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.ungatedX)       (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.ungatedX)       (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.ungatedX)),   ¬Ern.ConcurrencyModel.CorrQ1 (Ern.ControlFlow.B7.WitEvents.Gw Ern.ControlFlow.B7.WitEvents.ungatedX)       (Ern.ControlFlow.B7.WitEvents.labs Ern.ControlFlow.B7.WitEvents.ungatedX)       (Ern.ControlFlow.B7.WitEvents.Kw Ern.ControlFlow.B7.WitEvents.ungatedX) D`

#### `Ern.ControlFlow.B7.WitAnnex`

- def `Ern.ControlFlow.B7.WitAnnex.runB` : `Ern.ConcurrencyModel.SC → List (Nat × Ern.ControlFlow.B7.Req Nat) → Nat → Nat × Option Ern.ConcurrencyModel.SC`
- def `Ern.ControlFlow.B7.WitAnnex.obs` : `List (Nat × Ern.ControlFlow.B7.Req Nat) → Nat × Bool`
- def `Ern.ControlFlow.B7.WitAnnex.fin` : `List (Nat × Ern.ControlFlow.B7.Req Nat) → Option Ern.ConcurrencyModel.SC`
- def `Ern.ControlFlow.B7.WitAnnex.anchored` : `List (Nat × Ern.ControlFlow.B7.Req Nat) → Option Bool`
- def `Ern.ControlFlow.B7.WitAnnex.r1mC5` : `List (Nat × Ern.ControlFlow.B7.Req Nat) →   Nat → List Nat → Ern.MemoryModel.Access.LocalShape → List (Nat × Nat) → Option Bool`
- def `Ern.ControlFlow.B7.WitAnnex.r1mT` : `List (Nat × Ern.ControlFlow.B7.Req Nat) → Nat → Ern.MemoryModel.Access.LocalShape → List (Nat × Nat) → Option Bool`
- def `Ern.ControlFlow.B7.WitAnnex.r1mO4` : `List (Nat × Ern.ControlFlow.B7.Req Nat) → Nat → Nat → Nat → Option Bool`
- def `Ern.ControlFlow.B7.WitAnnex.a1` : `List (Nat × Ern.ControlFlow.B7.Req Nat) → Nat → List (Nat × Ern.MemoryModel.Access.Mode) → Option Bool`
- def `Ern.ControlFlow.B7.WitAnnex.c5` : `List Nat → Ern.MemoryModel.Access.LocalShape → List (Nat × Nat) → Nat × Ern.ControlFlow.B7.Req Nat`
- def `Ern.ControlFlow.B7.WitAnnex.why` : `List (Nat × Ern.ControlFlow.B7.Req Nat) → List Nat → Ern.MemoryModel.Access.LocalShape → List (Nat × Nat) → Option Nat`
- def `Ern.ControlFlow.B7.WitAnnex.w1owned` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitAnnex.w1mail` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitAnnex.sameFrame` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitAnnex.aggPre` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitAnnex.stored` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitAnnex.sC5pre` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitAnnex.carried` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitAnnex.reborrowed` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- theorem `Ern.ControlFlow.B7.WitAnnex.r1m_refuses_the_moves_under_a_foreign_derivative` : `Ern.ControlFlow.B7.WitAnnex.obs       (Ern.ControlFlow.B7.WitAnnex.w1owned ++         [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.write 4 [3]),           Ern.ControlFlow.B7.WitAnnex.c5 [] [(none, 0)] [(1, 4)]]) =     (9, true) ∧   Ern.ControlFlow.B7.WitAnnex.r1mC5         (Ern.ControlFlow.B7.WitAnnex.w1owned ++ [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.write 4 [3])])         0 [] [(none, 0)] [(1, 4)] =       some false ∧     Ern.ControlFlow.B7.WitAnnex.obs           (Ern.ControlFlow.B7.WitAnnex.w1owned ++             [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 4),               Ern.ControlFlow.B7.WitAnnex.c5 [] [(none, 0)] [(1, 4)]]) =         (9, true) ∧       Ern.ControlFlow.B7.WitAnnex.r1mC5             (Ern.ControlFlow.B7.WitAnnex.w1owned ++               [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 4)])             0 [] [(none, 0)] [(1, 4)] =           some true ∧         Ern.ControlFlow.B7.WitAnnex.obs               (Ern.ControlFlow.B7.WitAnnex.w1owned ++                 [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),                   Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.enter [5] [(none, 0)]),                   Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 4)]) =             (10, true) ∧           Ern.ControlFlow.B7.WitAnnex.r1mO4                 (Ern.ControlFlow.B7.WitAnnex.w1owned ++                   [Ern.ControlFlow.B7.WitEvents.K 0                       (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),                     Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.enter [5] [(none, 0)])])                 0 1 4 =               some false ∧             Ern.ControlFlow.B7.WitAnnex.obs                   (Ern.ControlFlow.B7.WitAnnex.w1owned ++                     [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 4),                       Ern.ControlFlow.B7.WitEvents.K 0                         (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),                       Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.enter [5] [(none, 0)]),                       Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 4)]) =                 (11, true) ∧               Ern.ControlFlow.B7.WitAnnex.r1mO4                     (Ern.ControlFlow.B7.WitAnnex.w1owned ++                       [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 4),                         Ern.ControlFlow.B7.WitEvents.K 0                           (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),                         Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.enter [5] [(none, 0)])])                     0 1 4 =                   some true ∧                 Ern.ControlFlow.B7.WitAnnex.obs                       (Ern.ControlFlow.B7.WitAnnex.w1mail ++                         [Ern.ControlFlow.B7.WitAnnex.c5 [5] [(none, 0), (none, 0)] [(1, 5)]]) =                     (10, true) ∧                   Ern.ControlFlow.B7.WitAnnex.r1mC5 Ern.ControlFlow.B7.WitAnnex.w1mail 0 [5] [(none, 0), (none, 0)]                         [(1, 5)] =                       some false ∧                     Ern.ControlFlow.B7.WitAnnex.r1mT Ern.ControlFlow.B7.WitAnnex.w1mail 0 [(none, 0), (none, 0)]                           [(1, 5)] =                         some false ∧                       Ern.ControlFlow.B7.WitAnnex.obs                             (Ern.ControlFlow.B7.WitAnnex.w1mail ++                               [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 6),                                 Ern.ControlFlow.B7.WitAnnex.c5 [5] [(none, 0), (none, 0)] [(1, 5)]]) =                           (10, false) ∧                         Ern.ControlFlow.B7.WitAnnex.r1mC5                             (Ern.ControlFlow.B7.WitAnnex.w1mail ++                               [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 6)])                             0 [5] [(none, 0), (none, 0)] [(1, 5)] =                           some true`
- theorem `Ern.ControlFlow.B7.WitAnnex.r1m_and_the_entry_test_are_independent` : `Ern.ControlFlow.B7.WitAnnex.r1mC5       (Ern.ControlFlow.B7.WitEvents.owner ++         [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify)])       0 [] [(none, 0)] [(1, 4)] =     some false ∧   Ern.ControlFlow.B7.WitAnnex.r1mC5 Ern.ControlFlow.B7.WitEvents.owner 0 [] [(none, 0)] [(1, 4)] = some true ∧     Ern.ControlFlow.B7.WitAnnex.r1mC5           (Ern.ControlFlow.B7.WitEvents.owner ++             [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify)])           0 [] [(none, 0), (none, 0)] [(1, 4), (3, 5)] =         some false ∧       Ern.ControlFlow.B7.WitAnnex.r1mC5 Ern.ControlFlow.B7.WitEvents.owner 0 [] [(none, 0), (none, 0)]             [(1, 4), (3, 5)] =           some true ∧         Ern.ControlFlow.B7.WitAnnex.obs Ern.ControlFlow.B7.WitAnnex.carried = (8, true) ∧           Ern.ControlFlow.B7.WitAnnex.r1mC5 (List.take 7 Ern.ControlFlow.B7.WitAnnex.carried) 0 [5] [(none, 0)]                 [(1, 4)] =               some false ∧             Ern.ControlFlow.B7.WitAnnex.a1 Ern.ControlFlow.B7.WitAnnex.carried 1                   [(3, Ern.MemoryModel.Access.Mode.modify)] =                 some true ∧               Ern.ControlFlow.B7.WitAnnex.obs                     (Ern.ControlFlow.B7.WitAnnex.sC5pre ++ [Ern.ControlFlow.B7.WitAnnex.c5 [8] [(none, 0)] [(3, 5)]]) =                   (15, true) ∧                 Ern.ControlFlow.B7.WitAnnex.r1mC5 Ern.ControlFlow.B7.WitAnnex.sC5pre 0 [8] [(none, 0)] [(3, 5)] =                     some true ∧                   Ern.ControlFlow.B7.WitAnnex.a1                         (Ern.ControlFlow.B7.WitAnnex.sC5pre ++                           [Ern.ControlFlow.B7.WitAnnex.c5 [8] [(none, 0)] [(3, 5)]])                         1 [(1, Ern.MemoryModel.Access.Mode.modify), (4, Ern.MemoryModel.Access.Mode.observe)] =                       some false ∧                     Ern.ControlFlow.B7.WitAnnex.a1                           (Ern.ControlFlow.B7.WitAnnex.sC5pre ++                             [Ern.ControlFlow.B7.WitAnnex.c5 [8] [(none, 0)] [(3, 5)]])                           1 [(1, Ern.MemoryModel.Access.Mode.modify)] =                         some true ∧                       Ern.ControlFlow.B7.WitAnnex.obs Ern.ControlFlow.B7.WitAnnex.reborrowed = (11, true) ∧                         Ern.ControlFlow.B7.WitAnnex.r1mC5 (List.take 10 Ern.ControlFlow.B7.WitAnnex.reborrowed) 0 [6]                               [(none, 0)] [(2, 3)] =                             some true ∧                           Ern.ControlFlow.B7.WitAnnex.a1 Ern.ControlFlow.B7.WitAnnex.reborrowed 1                               [(1, Ern.MemoryModel.Access.Mode.modify)] =                             some true`
- theorem `Ern.ControlFlow.B7.WitAnnex.r1m_leaves_the_place_held_case_to_the_base` : `Ern.ControlFlow.B7.WitAnnex.r1mC5 Ern.ControlFlow.B7.WitAnnex.stored 0 [] [(none, 0), (none, 0)] [(1, 5), (2, 6)] =     some true ∧   Ern.ControlFlow.B7.WitAnnex.r1mC5 Ern.ControlFlow.B7.WitAnnex.stored 0 [] [(none, 0), (none, 0)] [(2, 6), (1, 5)] =       some true ∧     Ern.ControlFlow.B7.WitAnnex.r1mC5 Ern.ControlFlow.B7.WitAnnex.stored 0 [] [(none, 0)] [(1, 5)] = some true ∧       Ern.ControlFlow.B7.WitAnnex.why Ern.ControlFlow.B7.WitAnnex.stored [] [(none, 0)] [(1, 5)] = some 5 ∧         Ern.ControlFlow.B7.WitAnnex.why Ern.ControlFlow.B7.WitAnnex.stored [] [(none, 0), (none, 0)] [(1, 5), (2, 6)] =             some 0 ∧           Ern.ControlFlow.B7.WitAnnex.obs                 (Ern.ControlFlow.B7.WitAnnex.aggPre ++                   [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 6)]) =               (10, true) ∧             Ern.ControlFlow.B7.WitAnnex.r1mO4 Ern.ControlFlow.B7.WitAnnex.aggPre 0 1 6 = some true ∧               Ern.ControlFlow.B7.WitAnnex.obs                     (Ern.ControlFlow.B7.WitAnnex.sameFrame ++                       [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 3),                         Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.write 5 [4])]) =                   (9, true) ∧                 Ern.ControlFlow.B7.WitAnnex.r1mO4 Ern.ControlFlow.B7.WitAnnex.sameFrame 0 1 3 = some true ∧                   Ern.ControlFlow.B7.WitAnnex.anchored                       (Ern.ControlFlow.B7.WitAnnex.sameFrame ++                         [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 3)]) =                     some true`
- theorem `Ern.ControlFlow.B7.WitAnnex.posted_is_accepted_only_under_the_access_of_the_worker` : `Ern.ControlFlow.B7.WitAnnex.why Ern.ControlFlow.B7.WitAnnex.w1mail [5] [(none, 0), (none, 0)] [(1, 5)] = some 0 ∧   Ern.ControlFlow.B7.WitAnnex.why         (Ern.ControlFlow.B7.WitAnnex.w1mail ++ [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 6)])         [5] [(none, 0), (none, 0)] [(1, 5)] =       some 4 ∧     Ern.ControlFlow.B7.WitAnnex.why           (Ern.ControlFlow.B7.WitAnnex.w1mail ++ [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 6)])           [] [(none, 0)] [(1, 5)] =         some 0 ∧       Ern.ControlFlow.B7.WitAnnex.r1mC5             (Ern.ControlFlow.B7.WitAnnex.w1mail ++               [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 6)])             0 [] [(none, 0)] [(1, 5)] =           some false ∧         Ern.ControlFlow.B7.WitAnnex.why               (Ern.ControlFlow.B7.WitAnnex.w1mail ++                 [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 6),                   Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.release 5)])               [] [(none, 0)] [(1, 5)] =             some 0 ∧           Ern.ControlFlow.B7.WitAnnex.r1mC5               (Ern.ControlFlow.B7.WitAnnex.w1mail ++                 [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 6),                   Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.release 5)])               0 [] [(none, 0)] [(1, 5)] =             some true`
- theorem `Ern.ControlFlow.B7.WitAnnex.stored_owner_alone_is_refused_by_the_base` : `Ern.ControlFlow.B7.WitAnnex.obs       (Ern.ControlFlow.B7.WitAnnex.stored ++         [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),           Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.enter [6] [(none, 0)]),           Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 5)]) =     (10, false) ∧   Ern.ControlFlow.B7.WitAnnex.r1mO4         (Ern.ControlFlow.B7.WitAnnex.stored ++           [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),             Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.enter [6] [(none, 0)])])         0 1 5 =       some true ∧     Option.map           (fun s =>             (decide (Ern.ConcurrencyModel.AnchorOrderC (Ern.ConcurrencyModel.transferEffC s 0 1 5)),               decide (Ern.ConcurrencyModel.AnchorOrderHeldC (Ern.ConcurrencyModel.transferEffC s 0 1 5))))           (Ern.ControlFlow.B7.WitAnnex.fin             (Ern.ControlFlow.B7.WitAnnex.stored ++               [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),                 Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.enter [6] [(none, 0)])])) =         some (false, false) ∧       Option.map           (fun s =>             (decide (Ern.ConcurrencyModel.AnchorOrderC (Ern.ConcurrencyModel.spawnValEff s 0 [] [(none, 0)] [(1, 5)])),               decide                 (Ern.ConcurrencyModel.AnchorOrderHeldC (Ern.ConcurrencyModel.spawnValEff s 0 [] [(none, 0)] [(1, 5)]))))           (Ern.ControlFlow.B7.WitAnnex.fin Ern.ControlFlow.B7.WitAnnex.stored) =         some (false, false)`
- def `Ern.ControlFlow.B7.WitAnnex.sameLocals` : `Ern.MemoryModel.Access.LocalShape`
- def `Ern.ControlFlow.B7.WitAnnex.returned` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitAnnex.bothReturned` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- def `Ern.ControlFlow.B7.WitAnnex.noParam` : `List (Nat × Ern.ControlFlow.B7.Req Nat)`
- theorem `Ern.ControlFlow.B7.WitAnnex.mailbox_in_four_situations` : `Ern.ControlFlow.B7.WitAnnex.obs       (Ern.ControlFlow.B7.WitAnnex.w1mail ++         [Ern.ControlFlow.B7.WitAnnex.c5 [5] Ern.ControlFlow.B7.WitAnnex.sameLocals [(1, 5)]]) =     (10, true) ∧   Ern.ControlFlow.B7.WitAnnex.r1mT Ern.ControlFlow.B7.WitAnnex.w1mail 0 Ern.ControlFlow.B7.WitAnnex.sameLocals         [(1, 5)] =       some false ∧     (Ern.ControlFlow.B7.WitAnnex.obs Ern.ControlFlow.B7.WitAnnex.returned,           Ern.ControlFlow.B7.WitAnnex.why Ern.ControlFlow.B7.WitAnnex.returned [5]             Ern.ControlFlow.B7.WitAnnex.sameLocals [(1, 5)],           Ern.ControlFlow.B7.WitAnnex.r1mC5 Ern.ControlFlow.B7.WitAnnex.returned 0 [5]             Ern.ControlFlow.B7.WitAnnex.sameLocals [(1, 5)]) =         ((12, true), some 4, some true) ∧       (Ern.ControlFlow.B7.WitAnnex.why Ern.ControlFlow.B7.WitAnnex.returned [] Ern.ControlFlow.B7.WitAnnex.sameLocals               [(1, 5)],             Ern.ControlFlow.B7.WitAnnex.r1mC5 Ern.ControlFlow.B7.WitAnnex.returned 0 []               Ern.ControlFlow.B7.WitAnnex.sameLocals [(1, 5)]) =           (some 0, some false) ∧         Ern.ControlFlow.B7.WitAnnex.r1mT Ern.ControlFlow.B7.WitAnnex.returned 0 Ern.ControlFlow.B7.WitAnnex.sameLocals               [(1, 5)] =             some true ∧           (Ern.ControlFlow.B7.WitAnnex.obs Ern.ControlFlow.B7.WitAnnex.noParam,                 Ern.ControlFlow.B7.WitAnnex.why Ern.ControlFlow.B7.WitAnnex.bothReturned []                   Ern.ControlFlow.B7.WitAnnex.sameLocals [(1, 5)],                 Ern.ControlFlow.B7.WitAnnex.r1mC5 Ern.ControlFlow.B7.WitAnnex.bothReturned 0 []                   Ern.ControlFlow.B7.WitAnnex.sameLocals [(1, 5)]) =               ((14, true), some 0, some true) ∧             (Ern.ControlFlow.B7.WitAnnex.obs                     (Ern.ControlFlow.B7.WitAnnex.noParam ++                       [Ern.ControlFlow.B7.WitEvents.K 2 (Ern.ControlFlow.B4.KOp.write 8 [6]),                         Ern.ControlFlow.B7.WitEvents.K 2                           (Ern.ControlFlow.B4.KOp.derive 8 [6] Ern.ControlFlow.B4.KMode.observe),                         Ern.ControlFlow.B7.WitEvents.K 2 (Ern.ControlFlow.B4.KOp.store 9 4)]),                   Ern.ControlFlow.B7.WitAnnex.a1 Ern.ControlFlow.B7.WitAnnex.noParam 2                     [(4, Ern.MemoryModel.Access.Mode.modify)]) =                 ((17, true), some true) ∧               (Ern.ControlFlow.B7.WitAnnex.obs                     (Ern.ControlFlow.B7.WitAnnex.w1mail ++                       [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 6),                         Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.release 5),                         Ern.ControlFlow.B7.WitAnnex.c5 [] Ern.ControlFlow.B7.WitAnnex.sameLocals [(1, 5)]]),                   Ern.ControlFlow.B7.WitAnnex.r1mC5                     (Ern.ControlFlow.B7.WitAnnex.w1mail ++                       [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 6),                         Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.release 5)])                     0 [] Ern.ControlFlow.B7.WitAnnex.sameLocals [(1, 5)]) =                 ((12, true), some true)`
- theorem `Ern.ControlFlow.B7.WitAnnex.reverse_order_and_transport` : `Ern.ControlFlow.B7.WitAnnex.why Ern.ControlFlow.B7.WitAnnex.stored [] Ern.ControlFlow.B7.WitAnnex.sameLocals       [(2, 6), (1, 5)] =     some 0 ∧   Ern.ControlFlow.B7.WitAnnex.r1mT Ern.ControlFlow.B7.WitAnnex.returned 0 Ern.ControlFlow.B7.WitAnnex.sameLocals         [(1, 5)] =       some true ∧     Ern.ControlFlow.B7.WitAnnex.anchored         (Ern.ControlFlow.B7.WitAnnex.aggPre ++           [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 6)]) =       some true`
- def `Ern.ControlFlow.B7.WitAnnex.itemReq` : `Ern.ControlFlow.B7.Plan → Nat → Option (Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref)`
- theorem `Ern.ControlFlow.B7.WitAnnex.emitted_reverse` : `Ern.ControlFlow.B7.WitRights.launchIdx       (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [1, 0])) =     [10] ∧   (have sc :=         Ern.ControlFlow.B7.WitRights.storedP ++           [Ern.ControlFlow.B7.Wit.pl               (List.take 10 (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [1, 0])))];       (Ern.ControlFlow.B7.runS Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout true                 Ern.ConcurrencyModel.f0 sc).tbls.getLast?.bind         fun t =>         (Ern.ControlFlow.B7.WitAnnex.itemReq               (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [1, 0])) 10).bind           (Ern.ControlFlow.B7.instReq t (Ern.ControlFlow.B7.Wit.finS sc))) =       some (Ern.ControlFlow.B7.Req.spawnVal [] [(none, 0), (none, 0)] [(2, 6), (1, 5)]) ∧     Ern.ControlFlow.B7.Wit.obs           (Ern.ControlFlow.B7.WitRights.storedP ++             [Ern.ControlFlow.B7.Wit.pl                 (List.take 10 (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [1, 0])))]) =         (14, Ern.ControlFlow.B7.Q7.done) ∧       Ern.ControlFlow.B7.WitRights.r1m           (Ern.ControlFlow.B7.WitRights.storedP ++             [Ern.ControlFlow.B7.Wit.pl                 (List.take 10 (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [1, 0])))])           [] [(none, 0), (none, 0)] [(2, 6), (1, 5)] =         true`

#### `Ern.ControlFlow.B7.WitEnv`

- def `Ern.ControlFlow.B7.WitEnv.sameSet` : `List Ern.ControlFlow.B7.Ref → List Ern.ControlFlow.B7.Ref → Bool`
- def `Ern.ControlFlow.B7.WitEnv.holderRef` : `Ern.MemoryModel.Access.Holder → Option Ern.ControlFlow.B7.Ref`
- def `Ern.ControlFlow.B7.WitEnv.placeAt` : `Ern.MemoryModel.Access.S3 → Ern.ControlFlow.B7.SPlace → Bool`
- def `Ern.ControlFlow.B7.WitEnv.authAt` : `Ern.MemoryModel.Access.S3 → Ern.ControlFlow.B7.SAuth → Bool`
- def `Ern.ControlFlow.B7.WitEnv.EnvAt` : `Ern.MemoryModel.Access.S3 → Ern.ControlFlow.B7.Env → Bool`
- def `Ern.ControlFlow.B7.WitEnv.envM1` : `Ern.ControlFlow.B7.Env`
- def `Ern.ControlFlow.B7.WitEnv.envSr` : `Ern.ControlFlow.B7.Env`
- theorem `Ern.ControlFlow.B7.WitEnv.sibling_structures_emit_the_same_plans` : `Ern.ControlFlow.B7.elabSite       (have __src := Ern.ControlFlow.B7.WitFrames.mailSite1;       { proto := __src.proto, act := __src.act, recv := __src.recv, args := __src.args, impl := __src.impl,         locals := __src.locals, xorder := __src.xorder, needs := __src.needs, ends := __src.ends,         env := Ern.ControlFlow.B7.WitEnv.envM1 }) =     Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite1 ∧   Ern.ControlFlow.B7.elabSite         (have __src := Ern.ControlFlow.B7.WitFrames.mailSite2;         { proto := __src.proto, act := __src.act, recv := __src.recv, args := __src.args, impl := __src.impl,           locals := __src.locals, xorder := __src.xorder, needs := __src.needs, ends := __src.ends,           env := Ern.ControlFlow.B7.WitEnv.envM1 }) =       Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite2 ∧     Ern.ControlFlow.B7.elabSite           (have __src := Ern.ControlFlow.B7.WitRights.sS;           { proto := __src.proto, act := __src.act, recv := __src.recv, args := __src.args, impl := __src.impl,             locals := __src.locals, xorder := __src.xorder, needs := __src.needs, ends := __src.ends,             env := Ern.ControlFlow.B7.WitEnv.envSr }) =         Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS ∧       Ern.ControlFlow.B7.elabSite             (have __src := Ern.ControlFlow.B7.WitRights.sSc4;             { proto := __src.proto, act := __src.act, recv := __src.recv, args := __src.args, impl := __src.impl,               locals := __src.locals, xorder := __src.xorder, needs := __src.needs, ends := __src.ends,               env := Ern.ControlFlow.B7.WitEnv.envSr }) =           Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sSc4 ∧         Ern.ControlFlow.B7.elabSite             (Ern.ControlFlow.B7.Wit.site [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1] [0]               Ern.ControlFlow.B7.WitEnv.envSr) =           Ern.ControlFlow.B7.elabSite             (Ern.ControlFlow.B7.Wit.site [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1] [0]               Ern.ControlFlow.B7.WitRights.envS)`
- theorem `Ern.ControlFlow.B7.WitEnv.witness_structures_against_their_states` : `Ern.ControlFlow.B7.WitEnv.EnvAt (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.Wit.ownerP).flat       Ern.ControlFlow.B7.Wit.envXH =     true ∧   Ern.ControlFlow.B7.WitEnv.EnvAt (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitRights.storedP).flat         Ern.ControlFlow.B7.WitRights.envS =       true ∧     Ern.ControlFlow.B7.WitEnv.EnvAt (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitRights.rbP).flat           Ern.ControlFlow.B7.WitRights.envR =         true ∧       Ern.ControlFlow.B7.WitEnv.EnvAt (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitRights.kdP).flat             Ern.ControlFlow.B7.WitRights.envK =           true ∧         Ern.ControlFlow.B7.WitEnv.EnvAt (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitRights.lpP).flat               Ern.ControlFlow.B7.WitRights.envL =             true ∧           Ern.ControlFlow.B7.WitEnv.EnvAt (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitLaunch.wP).flat                 Ern.ControlFlow.B7.WitLaunch.envW =               true ∧             Ern.ControlFlow.B7.WitEnv.EnvAt (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitFrames.lentP).flat                   Ern.ControlFlow.B7.WitFrames.envLt =                 true ∧               Ern.ControlFlow.B7.WitEnv.EnvAt (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitFrames.handleP).flat                     Ern.ControlFlow.B7.WitFrames.envH =                   true ∧                 Ern.ControlFlow.B7.WitEnv.EnvAt (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitFrames.slotP).flat                       Ern.ControlFlow.B7.WitFrames.envSl =                     true ∧                   Ern.ControlFlow.B7.WitEnv.EnvAt (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitRights.owned1).flat                         Ern.ControlFlow.B7.WitRights.envO =                       true ∧                     Ern.ControlFlow.B7.WitEnv.EnvAt                           (Ern.ControlFlow.B7.Wit.finS                               (Ern.ControlFlow.B7.WitRights.owned1 ++                                 [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])])).flat                           Ern.ControlFlow.B7.WitRights.envO =                         true ∧                       Ern.ControlFlow.B7.WitEnv.EnvAt                             (Ern.ControlFlow.B7.Wit.finS                                 (Ern.ControlFlow.B7.Wit.ownerP ++                                   [Ern.ControlFlow.B7.Wit.R 0                                       (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify)])).flat                             Ern.ControlFlow.B7.Wit.envXH =                           true ∧                         Ern.ControlFlow.B7.WitEnv.EnvAt                               (Ern.ControlFlow.B7.Wit.finS                                   (Ern.ControlFlow.B7.Wit.ownerP ++                                     [Ern.ControlFlow.B7.Wit.R 0                                         (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify)])).flat                               Ern.ControlFlow.B7.WitRights.envC =                             true ∧                           Ern.ControlFlow.B7.WitEnv.EnvAt                                 (Ern.ControlFlow.B7.Wit.finS                                     (Ern.ControlFlow.B7.Wit.ownerP ++                                       [Ern.ControlFlow.B7.Wit.R 0                                           (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify)])).flat                                 Ern.ControlFlow.B7.WitRights.sLo.env =                               true ∧                             Ern.ControlFlow.B7.WitEnv.EnvAt                                   (Ern.ControlFlow.B7.Wit.finS                                       (Ern.ControlFlow.B7.Wit.ownerP ++                                         [Ern.ControlFlow.B7.Wit.R 0                                             (Ern.ControlFlow.B4.KOp.derive 3 [3]                                               Ern.ControlFlow.B4.KMode.observe)])).flat                                   Ern.ControlFlow.B7.Wit.envXH =                                 true ∧                               Ern.ControlFlow.B7.WitEnv.EnvAt                                     (Ern.ControlFlow.B7.Wit.finS                                         (Ern.ControlFlow.B7.WitFrames.mailP ++                                           [Ern.ControlFlow.B7.Wit.pl                                               (Ern.ControlFlow.B7.elabSite                                                 Ern.ControlFlow.B7.WitFrames.mailSite1)])).flat                                     Ern.ControlFlow.B7.WitFrames.envM =                                   true ∧                                 Ern.ControlFlow.B7.WitEnv.EnvAt                                       (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitFrames.mailP).flat                                       Ern.ControlFlow.B7.WitFrames.envM =                                     false ∧                                   Ern.ControlFlow.B7.WitEnv.EnvAt                                         (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitFrames.mailP).flat                                         Ern.ControlFlow.B7.WitEnv.envM1 =                                       true ∧                                     Ern.ControlFlow.B7.WitEnv.EnvAt                                           (Ern.ControlFlow.B7.Wit.finS                                               (Ern.ControlFlow.B7.WitRights.storedP ++                                                 [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 5)])).flat                                           Ern.ControlFlow.B7.WitRights.envS =                                         false ∧                                       Ern.ControlFlow.B7.WitEnv.EnvAt                                             (Ern.ControlFlow.B7.Wit.finS                                                 (Ern.ControlFlow.B7.WitRights.storedP ++                                                   [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 5)])).flat                                             Ern.ControlFlow.B7.WitEnv.envSr =                                           true ∧                                         Ern.ControlFlow.B7.WitEnv.EnvAt                                               (Ern.ControlFlow.B7.Wit.finS                                                   (Ern.ControlFlow.B7.WitFrames.mailP ++                                                     [Ern.ControlFlow.B7.Wit.pl                                                         (Ern.ControlFlow.B7.elabSite                                                           Ern.ControlFlow.B7.WitFrames.mailSite1),                                                       Ern.ControlFlow.B7.Wit.R 1                                                         (Ern.ControlFlow.B4.KOp.release 7)])).flat                                               Ern.ControlFlow.B7.WitFrames.envM =                                             false ∧                                           Ern.ControlFlow.B7.WitEnv.EnvAt                                                 (Ern.ControlFlow.B7.Wit.finS                                                     (Ern.ControlFlow.B7.WitFrames.mailP ++                                                       [Ern.ControlFlow.B7.Wit.pl                                                           (Ern.ControlFlow.B7.elabSite                                                             Ern.ControlFlow.B7.WitFrames.mailSite1),                                                         Ern.ControlFlow.B7.Wit.R 1                                                           (Ern.ControlFlow.B4.KOp.release 7)])).flat                                                 Ern.ControlFlow.B7.WitEnv.envM1 =                                               true ∧                                             Ern.ControlFlow.B7.WitEnv.EnvAt                                                   (Ern.ControlFlow.B7.Wit.finS                                                       Ern.ControlFlow.B7.WitRights.storedP).flat                                                   Ern.ControlFlow.B7.WitEnv.envSr =                                                 false ∧                                               Ern.ControlFlow.B7.WitEnv.EnvAt                                                   (Ern.ControlFlow.B7.Wit.finS                                                       Ern.ControlFlow.B7.WitRights.storedP).flat                                                   (have __src := Ern.ControlFlow.B7.WitEnv.envSr;                                                   { places := __src.places,                                                     auths :=                                                       Ern.ControlFlow.B7.WitEnv.envSr.auths ++                                                         [{ id := Ern.ControlFlow.B7.Wit.Au 5,                                                             fp := [Ern.ControlFlow.B7.Wit.P 4], holder := none }] }) =                                                 false`
- def `Ern.ControlFlow.B7.WitEnv.res` : `List Ern.ControlFlow.B7.Seg → Ern.ControlFlow.B7.Res7`
- def `Ern.ControlFlow.B7.WitEnv.lastTbl` : `List Ern.ControlFlow.B7.Seg → Option Ern.ControlFlow.B7.Tbl`
- def `Ern.ControlFlow.B7.WitEnv.launchState` : `List Ern.ControlFlow.B7.Seg → Ern.ControlFlow.B7.Plan → Option Ern.ConcurrencyModel.SC`
- def `Ern.ControlFlow.B7.WitEnv.siteRun` : `List Ern.ControlFlow.B7.Seg →   List (Nat × List (Nat × Ern.ControlFlow.B7.Req Nat)) → Ern.ControlFlow.B7.Site → List Ern.ControlFlow.B7.Seg`
- def `Ern.ControlFlow.B7.WitEnv.needsRes` : `Ern.ControlFlow.B7.Tbl → Ern.ControlFlow.B7.Site → Option (List (Nat × Ern.MemoryModel.Access.Mode))`
- def `Ern.ControlFlow.B7.WitEnv.endsRes` : `Ern.ControlFlow.B7.Tbl → Ern.ControlFlow.B7.Site → Option (List Nat)`
- def `Ern.ControlFlow.B7.WitEnv.NoBlockingAnchor` : `Ern.MemoryModel.Access.S3 → Nat → Prop`
- def `Ern.ControlFlow.B7.WitEnv.r1a1Site` : `List Ern.ControlFlow.B7.Seg →   List (Nat × List (Nat × Ern.ControlFlow.B7.Req Nat)) → Ern.ControlFlow.B7.Site → Nat → Option Bool`
- def `Ern.ControlFlow.B7.WitEnv.r1a2Site` : `List Ern.ControlFlow.B7.Seg →   List (Nat × List (Nat × Ern.ControlFlow.B7.Req Nat)) → Ern.ControlFlow.B7.Site → Option Bool`
- def `Ern.ControlFlow.B7.WitEnv.sNE` : `List (Ern.ControlFlow.B7.Ref × Ern.ControlFlow.B4.KMode) → List Nat → Ern.ControlFlow.B7.Site`
- def `Ern.ControlFlow.B7.WitEnv.depIns` : `List (Nat × List (Nat × Ern.ControlFlow.B7.Req Nat))`
- theorem `Ern.ControlFlow.B7.WitEnv.entry_summary_and_promised_ends_read_from_the_site` : `Ern.ControlFlow.B7.WitRights.launchIdx       (Ern.ControlFlow.B7.elabSite         (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 1, Ern.ControlFlow.B4.KMode.modify)] [0])) =     [5] ∧   ((Ern.ControlFlow.B7.WitEnv.lastTbl             (Ern.ControlFlow.B7.WitEnv.siteRun Ern.ControlFlow.B7.WitRights.lpP []               (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 1, Ern.ControlFlow.B4.KMode.modify)] [0]))).bind         fun t =>         Ern.ControlFlow.B7.WitEnv.endsRes t           (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 1, Ern.ControlFlow.B4.KMode.modify)] [0])) =       some [4] ∧     Ern.ControlFlow.B7.WitEnv.r1a1Site Ern.ControlFlow.B7.WitRights.lpP []           (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 1, Ern.ControlFlow.B4.KMode.modify)] [0]) 1 =         some true ∧       Ern.ControlFlow.B7.WitEnv.r1a1Site Ern.ControlFlow.B7.WitRights.lpP []             (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 2, Ern.ControlFlow.B4.KMode.observe)] [0]) 1 =           some false ∧         Ern.ControlFlow.B7.WitEnv.r1a2Site Ern.ControlFlow.B7.WitRights.lpP []               (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 1, Ern.ControlFlow.B4.KMode.modify)] [0]) =             some true ∧           Ern.ControlFlow.B7.WitEnv.r1a2Site Ern.ControlFlow.B7.WitRights.lpP Ern.ControlFlow.B7.WitEnv.depIns                 (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 1, Ern.ControlFlow.B4.KMode.modify)] [0]) =               some false ∧             Ern.ControlFlow.B7.WitEnv.r1a2Site Ern.ControlFlow.B7.WitRights.lpP Ern.ControlFlow.B7.WitEnv.depIns                   (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 1, Ern.ControlFlow.B4.KMode.modify)] []) =                 some true ∧               Ern.ControlFlow.B7.Wit.obs                     (Ern.ControlFlow.B7.WitEnv.siteRun Ern.ControlFlow.B7.WitRights.lpP []                         (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 1, Ern.ControlFlow.B4.KMode.modify)]                           [0]) ++                       [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 4 [1]),                         Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 4)]) =                   (9, Ern.ControlFlow.B7.Q7.done) ∧                 Ern.ControlFlow.B7.Wit.obs                       (Ern.ControlFlow.B7.WitEnv.siteRun Ern.ControlFlow.B7.WitRights.lpP                           Ern.ControlFlow.B7.WitEnv.depIns                           (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 1, Ern.ControlFlow.B4.KMode.modify)]                             [0]) ++                         [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 4)]) =                     (8, Ern.ControlFlow.B7.Q7.refused) ∧                   Ern.ControlFlow.B7.Wit.obs                       (Ern.ControlFlow.B7.WitEnv.siteRun Ern.ControlFlow.B7.WitRights.lpP                           Ern.ControlFlow.B7.WitEnv.depIns                           (Ern.ControlFlow.B7.WitEnv.sNE [(Ern.ControlFlow.B7.Wit.P 1, Ern.ControlFlow.B4.KMode.modify)]                             [0]) ++                         [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 4 [1]),                           Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term]) =                     (10, Ern.ControlFlow.B7.Q7.done)`

#### `Ern.ControlFlow.B7.FrameCounter`

- theorem `Ern.ControlFlow.B7.storeEff_nF` : `∀ (t : Ern.MemoryModel.Access.S3) (a p : Nat), (Ern.MemoryModel.Access.storeEff t a p).nF = t.nF`
- theorem `Ern.ControlFlow.B7.releaseEff_nF` : `∀ (t : Ern.MemoryModel.Access.S3) (a : Nat), (Ern.MemoryModel.Access.releaseEff t a).nF = t.nF`
- theorem `Ern.ControlFlow.B7.opStepC_nF_le` : `∀ {k : Ern.MemoryModel.Access.K} {op : Ern.MemoryModel.Access.KernelOp} {c : Nat} {s s' : Ern.ConcurrencyModel.SC},   Ern.ConcurrencyModel.opStepC k op c s (Ern.MemoryModel.Access.Outcome3.ok s') → s.nF ≤ s'.nF`
- theorem `Ern.ControlFlow.B7.transfersEff_nF` : `∀ (c : Nat) (t : Ern.ConcurrencyModel.SC) (vs : List (Nat × Nat)), (Ern.ConcurrencyModel.transfersEff c t vs).nF = t.nF`
- theorem `Ern.ControlFlow.B7.lstep_nF_le` : `∀ {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout} {lbl : Ern.ConcurrencyModel.Label}   {st st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg},   Ern.ConcurrencyModel.LStep ks L lbl st st' → st.fst.nF ≤ st'.fst.nF`
- theorem `Ern.ControlFlow.B7.run_nF_mono` : `∀ {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout}   {σ : Nat → Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}   {lbls : List Ern.ConcurrencyModel.Label},   (∀ (i : Nat) (hi : i < lbls.length), Ern.ConcurrencyModel.LStep ks L lbls[i] (σ i) (σ (i + 1))) →     ∀ {i j : Nat}, i ≤ j → j ≤ lbls.length → (σ i).fst.nF ≤ (σ j).fst.nF`

#### `Ern.ControlFlow.B7.HeadLink`

- def `Ern.ControlFlow.B7.headLink` : `Ern.ConcurrencyModel.SC → Bool`
- theorem `Ern.ControlFlow.B7.WitAnnex.head_link_on_the_witnesses` : `Option.map Ern.ControlFlow.B7.headLink       (Ern.ControlFlow.B7.WitAnnex.fin         (Ern.ControlFlow.B7.WitAnnex.w1owned ++           [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.write 4 [3]),             Ern.ControlFlow.B7.WitAnnex.c5 [] [(none, 0)] [(1, 4)]])) =     some false ∧   Option.map Ern.ControlFlow.B7.headLink         (Ern.ControlFlow.B7.WitAnnex.fin           (Ern.ControlFlow.B7.WitAnnex.w1owned ++             [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 4),               Ern.ControlFlow.B7.WitAnnex.c5 [] [(none, 0)] [(1, 4)]])) =       some true ∧     Option.map Ern.ControlFlow.B7.headLink           (Ern.ControlFlow.B7.WitAnnex.fin             (Ern.ControlFlow.B7.WitAnnex.w1owned ++               [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),                 Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.enter [5] [(none, 0)]),                 Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 4)])) =         some false ∧       Option.map Ern.ControlFlow.B7.headLink             (Ern.ControlFlow.B7.WitAnnex.fin               (Ern.ControlFlow.B7.WitAnnex.w1owned ++                 [Ern.ControlFlow.B7.WitEvents.K 1 (Ern.ControlFlow.B4.KOp.release 4),                   Ern.ControlFlow.B7.WitEvents.K 0                     (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),                   Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.enter [5] [(none, 0)]),                   Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 4)])) =           some true ∧         Option.map Ern.ControlFlow.B7.headLink               (Ern.ControlFlow.B7.WitAnnex.fin                 (Ern.ControlFlow.B7.WitAnnex.w1mail ++                   [Ern.ControlFlow.B7.WitAnnex.c5 [5] [(none, 0), (none, 0)] [(1, 5)]])) =             some false ∧           Option.map Ern.ControlFlow.B7.headLink (Ern.ControlFlow.B7.WitAnnex.fin Ern.ControlFlow.B7.WitAnnex.noParam) =               some true ∧             Option.map Ern.ControlFlow.B7.headLink                   (Ern.ControlFlow.B7.WitAnnex.fin Ern.ControlFlow.B7.WitAnnex.carried) =                 some false ∧               Option.map Ern.ControlFlow.B7.headLink                     (Ern.ControlFlow.B7.WitAnnex.fin                       (Ern.ControlFlow.B7.WitAnnex.sameFrame ++                         [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 3)])) =                   some true ∧                 Option.map Ern.ControlFlow.B7.headLink                       (Ern.ControlFlow.B7.WitAnnex.fin                         (Ern.ControlFlow.B7.WitAnnex.aggPre ++                           [Ern.ControlFlow.B7.WitEvents.K 0 (Ern.ControlFlow.B4.KOp.transfer 1 6)])) =                     some true ∧                   Ern.ControlFlow.B7.headLink                         (Ern.ControlFlow.B7.Wit.finS                           (Ern.ControlFlow.B7.WitFrames.mailP ++                             [Ern.ControlFlow.B7.Wit.pl                                 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite1),                               Ern.ControlFlow.B7.Wit.pl                                 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite2)])) =                       false ∧                     Ern.ControlFlow.B7.headLink                           (Ern.ControlFlow.B7.Wit.finS                             (Ern.ControlFlow.B7.WitFrames.mailP ++                               [Ern.ControlFlow.B7.Wit.pl                                   (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite1)])) =                         true ∧                       Ern.ControlFlow.B7.headLink                             (Ern.ControlFlow.B7.Wit.finS                               (Ern.ControlFlow.B7.WitFrames.mailP ++                                 [Ern.ControlFlow.B7.Wit.pl                                     (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite1),                                   Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 7)])) =                           true ∧                         Ern.ControlFlow.B7.headLink                               (Ern.ControlFlow.B7.Wit.finS                                 (Ern.ControlFlow.B7.WitRights.storedP ++                                   [Ern.ControlFlow.B7.Wit.pl                                       (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS)])) =                             true ∧                           Ern.ControlFlow.B7.headLink                               (Ern.ControlFlow.B7.Wit.finS Ern.ControlFlow.B7.WitRights.owned1) =                             true`

### Cibles élaborées hors dépôt (`targets/targets.lean`)

Texte du fichier à partir de `namespace B7CTargets` (code 0, journal `logs/targets.log`) :

```lean
namespace B7CTargets

/-! ### C4 -/

/-- F9.2 (F9.b, identity form): along a run of labelled steps, a frame present at `j` and absent at
`i` has an identity at least the counter of `i`. Proved part: `run_nF_mono`. Missing link: a step
adds no frame other than the counter of its source. -/
def FreshAfter : Prop :=
  ∀ (ks : KShared) (L : MutexLayout) (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label),
    (∀ i (hi : i < lbls.length), LStep ks L lbls[i] (σ i) (σ (i + 1))) →
    ∀ i j, i ≤ j → j ≤ lbls.length → ∀ f, f ∈ (σ j).1.frames → f ∉ (σ i).1.frames →
      (σ i).1.nF ≤ f

/-- R1-M at a labelled step (B7.33): every C5 passes `r1mSpawnVal`, every O4 `r1mAt` towards the
frame of its destination. -/
def R1MStep (s : SC) : Label → Prop
  | .spawnVal c ps ls vs => r1mSpawnVal s c ps ls vs
  | .kernel c (.transfer src dst) => OptP (s.flat.pframe dst) (fun fd => r1mAt s c src fd) True
  | _ => True

/-- F9.4 (F9.c): on every run from the initial state whose O4 and C5 pass R1-M, `headLink` holds at
every state. Instances: `head_link_on_the_witnesses`. -/
def HeadLinkOnR1MRuns : Prop :=
  ∀ (ks : KShared) (L : MutexLayout) (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label),
    (∀ i (hi : i < lbls.length), LStep ks L lbls[i] (σ i) (σ (i + 1)) ∧ R1MStep (σ i).1 lbls[i]) →
    headLink (σ 0).1 = true → ∀ i, i ≤ lbls.length → headLink (σ i).1 = true

/-- F9.3 (route lemma, single link): an exercise by a head authority held by the current frame `f`
of a context, then a link held by a place `q`: under `AnchorOrderHeldC`, the frame of `q` is equal
to or an ancestor of the frame of the place covered by the head authority. -/
def RouteOneLink : Prop :=
  ∀ (s : SC) (f a b : Nat) (ya yb : Authority) (q l : Nat),
    AnchorOrderHeldC s → s.A[a]? = some ya → ya.holder = .frame f →
    s.A[b]? = some yb → yb.holder = .place q → RightChain s.flat a b →
    l ∈ ya.footprint →
    OptP (s.flat.pframe q) (fun g => OptP (s.flat.pframe l) (fun h => s.ancestorC g h) True) True

end B7CTargets

/-! ### C1 — citations of the base for C40 (F10.5) -/
#check @order_rows
#check @order_out_of_row_rejected
#check @cas_orders_independent
#check @rows_agree_orderOK
#check @writeShared_conservative
#check @cas_success_conservative
#print axioms order_rows
#print axioms order_out_of_row_rejected
#print axioms cas_orders_independent
#print axioms rows_agree_orderOK
#print axioms writeShared_conservative
#print axioms cas_success_conservative

/-! ### C1 — citations of the base for the mutex (F10.4) and the atomics (F10.5), checked at the head -/
#check @newMutex_establishes
#check @deriveSync_outcomes
#check @acquire_classes
#check @unlock_outcomes
#check @resetLock_outcomes
#check @grant_keep
#check @lock_order_direct
#check @acquire_rf_source
#check @acquire_sw
#check @rf_no_between
#check @readShared_case
#check @atomic_success_is_o11
#check @atomic_order_rejected
#check @multi_atomic_rejected
#check @mixed_rejected
#check @cas_failure_case
#print axioms newMutex_establishes
#print axioms deriveSync_outcomes
#print axioms acquire_classes
#print axioms unlock_outcomes
#print axioms resetLock_outcomes
#print axioms grant_keep
#print axioms lock_order_direct
#print axioms acquire_rf_source
#print axioms acquire_sw
#print axioms rf_no_between
#print axioms readShared_case
#print axioms atomic_success_is_o11
#print axioms atomic_order_rejected
#print axioms multi_atomic_rejected
#print axioms mixed_rejected
#print axioms cas_failure_case

/-! ### Targets whose vocabulary is absent: attempted signatures
The names below are placeholders coined for the attempt, except `VSource`, `OutstandingUse` and
`AvailableAnchor`, which the design uses and which no module of the repository defines. -/
-- F8.3 pure check on the plan reading `needs` (B7.2.2): needs `r1a1Plan : Site → Bool`.
#check_failure (fun (s : Site) => r1a1Plan s)
-- F8.4 P4 (B7.2.1): needs `AvailableAnchor : SC → Nat → Nat → Prop`.
#check_failure (fun (s : SC) (c a : Nat) => AvailableAnchor s c a)
-- F11.1 (B7.14–15): needs `WaitProtocol`.
#check_failure WaitProtocol
-- F11.3 (B7.11–13): needs `OutstandingUse`.
#check_failure OutstandingUse
-- F10.3 (B7.26–29, validity row): needs `VSource` on the concurrent run.
#check_failure VSource
-- F11.2 (B7.16–18): needs a cancellation signal on an activation.
#check_failure CancelSignal
-- F8.6 (B7.4, B7.7–8): needs an admissibility predicate of a plan on a state with reservations.
#check_failure (fun (s : SC) (p : Plan) => PlanAdmissible s p)
-- F8.8 (B7.7–8): needs a snapshot restoration of a failed prefix.
#check_failure (fun (s : SC) (p : Plan) => RestoreSnapshot s p)
-- F11.4 (B1 P35–P38): needs the common invariant of the independent domain.
#check_failure (fun (s : SC) => IndependentInv s)
```
