# Spec 3, bloc B6 — valeurs appelables et captures : rapport de formalisation exploratoire

Passe unique, livrée le 2026-12-17. Branche locale `formal/spec3-b6`.

| Repère | Valeur |
|---|---|
| Base de confiance `S` | `436141f84bf418cf7c130e614abd7ac333d8e680`, arbre `87f377326ff353c6145d5a04598ebf68639361af` |
| `T6` (pointe de `formal/spec3-b5`) | `71e8cf931c7b6ef26380f0bf045f2c68c196ceb9`, arbre `aa1437a0cd892e8229af982c2721da179dce487b` |
| Tête de code | `ddef2a9de5e9e4418ec24b9d35dd721f7fa28084`, arbre `356e58dd9bf8caa084310533c6c21039ab07e464` |
| Commits de rapport antérieurs | `deb01ff9deca85c4ff156473593a967329daf429` (arbre `1de158f83938238709d7439476af9c6220b18ac4`), première version de ce rapport sur la branche, corrigée par le commit suivant. Hors branche, un premier commit de ce rapport, `7385a2990abbc0af81ef7eead1fbdb9b79ff13f5` (arbre `5361b24d210cfe92da6b3757b65b342409b50970`), posé sur `f0c41c99`, a été retiré par `git reset --soft` avant les huit commits de docstrings (section 13) ; jamais poussé, il ne reste qu'en objet non référencé |

Aucun merge, push, PR ni étiquette. Ce rapport est commité après la tête de code, dans des commits qui ne touchent que ce fichier ; le SHA du commit qui le contient dans cette version et celui de son arbre sont donnés dans le message final.

Livrables hors dépôt :
- `~/Downloads/spec3-b6.patch` (`git diff --binary S <tête de code>`) : SHA-256 `201af7158155b7e908e5af60ff2020523ff1921009443bd63b199ec534690cf4`, 7 698 673 octets. Appliqué par `git apply --index` sur un clone propre extrait à `S` : `git write-tree` rend `356e58dd9bf8caa084310533c6c21039ab07e464`, l'arbre de la tête de code ; deux avertissements d'espaces de fin de ligne, dans `formal/reports/spec3-b4.md` (fichier antérieur à `T6`, inchangé).
- `~/Downloads/spec3-b6.exactdiff.tsv` (sortie finale, `S` contre la tête de code) : SHA-256 `1e7b99c7b0e2c514afe06362ea2ea4314b71d3fb4a751c9aae26359c15053a28`, 18 709 lignes.
- `~/Downloads/spec3-b6.exactdiff-initial.tsv` (sortie initiale, `S` contre `T6`) : SHA-256 `d3663cb0a3ae55fe87debaf7fcd71f130686b4c02c7dd40b80994e22e5fe29c2`, 15 964 lignes.

Le brief et les onze pièces restent hors dépôt ; aucun des quatre fichiers Lean joints n'est copié ni importé : les vingt et un énoncés de `B6W1` et `B6W2` sont réécrits dans les modules de témoins, avec une docstring qui cite leur fichier et, pour `B6W1`, B6.18 (section 9.1).

Conventions du rapport :
- Les étiquettes A1 à F3 sont locales au brief. Les identifiants E755–E1169 (définitions) et A704–A865 (théorèmes écrits) sont ceux de la section 5.4. Les cas nouveaux sont B6-T71 à B6-T74.
- Statuts : `proved`, `refuted`, `partial`, `open`, `blocking`. Comme aux blocs B4 et B5, chaque ligne mesure la demande entière : une sous-exigence non remplie, ou remplie seulement par un mandataire listé comme limite, rend la ligne `partial`.
- Nature d'un résultat (brief, « Deux classements ») : noyau, élaboration, correspondance, contrat, composition. Niveau d'un refus : résolution et formation, discipline de plan, noyau, contrat, ressource, interface.
- Classes : général, conditionnel, instance par calcul, test borné.
- « Écrite à la main » qualifie une séquence d'opérations écrite directement (énoncés repris de l'annexe 1, lignes construites à la main) ; « élaborée » qualifie un plan produit par `elabLit6`, `elabLitInt`, `elabInvoke` ou `elabCall` du bloc B4.
- Abréviations dans les blocs Lean : `B6.` pour `Ern.ControlFlow.B6.`, `B6.W.` pour les témoins, `B5.`, `B4.`, `B2.` pour les blocs précédents, `CF.` pour `Ern.ControlFlow.`, `Access.` pour `Ern.MemoryModel.Access.`, `Arena.` pour `Ern.MemoryModel.Arena.`, `Corpus.` pour `Ern.Corpus.`.
- « Arrêt à n » désigne `stopped n reject` : n opérations acceptées, la suivante rejetée. « Accepté (n) » désigne `accepted n`.

## 1. Tâche 0

Exécutée le 2026-12-17 avant toute création de branche, sur `T6` en arbre de travail détaché. Toutes les lignes sont conformes ; aucun arrêt.

| Contrôle | Obtenu |
|---|---|
| Paquet | Le dossier `~/Downloads/ERN_B6_Etape_5/` était absent au départ ; il a été extrait de `~/Downloads/ERN_B6_Etape_5_paquet.zip`. `shasum -a 256 -c MANIFESTE-B6.sha256` : douze lignes `OK`. |
| Empreintes de contrôle données hors paquet | `MANIFESTE-B6.sha256` : `7bef0219d65994477784769f801ef470c4bb81aff8db316d7d64cee15fea1eaf` ; brief : `9046382a914be075e96b65b18cecd8835c566b0c474d56a377e07fd3a21af896`. Conformes. |
| SHA-256 des onze pièces | conformes au manifeste, sans normalisation (aucune copie CRLF/LF n'a été nécessaire) |
| `git cat-file -t S` | `commit` |
| `git rev-parse S^{tree}` | `87f377326ff353c6145d5a04598ebf68639361af` |
| `git rev-parse formal/spec3-b5` | `71e8cf931c7b6ef26380f0bf045f2c68c196ceb9` |
| `git rev-parse formal/spec3-b5^{tree}` | `aa1437a0cd892e8229af982c2721da179dce487b` |
| `git rev-parse 2646d22…^{tree}` | `a7f940131ab3b363635359959b3d6daed54edbfd` |
| Ascendances `S → 2646d22`, `2646d22 → formal/spec3-b5` | code 0, code 0 |
| `git diff --name-status 2646d22… formal/spec3-b5` | une ligne, `A formal/reports/spec3-b5.md` |
| SHA-256 de `formal/reports/spec3-b5.md` à la pointe | `e610104dc081af8085c05c811a733717cb66acde3f3aabf3550511087eda4907` |
| SHA-256 des trois specs à `S` | charte `b2e712e8…6d41`, modèle mémoire `12fe3f80…8e9a`, modèle de concurrence `19e576ea…823d` : conformes |
| `git status --porcelain` | aucun fichier suivi modifié ; quatre non suivis attendus sous `formal/reports/` (`spec1-archivage.md`, `spec1-dn001.md`, `spec1-gai.md`, `spec1-stability.md`) ; `.claude/worktrees/` existe et contient l'arbre `vibrant-rubin-4ba09b` (détaché, `83b7861`). Inventoriés, non touchés. |
| Position de travail | `git rev-parse --verify --quiet refs/heads/formal/spec3-b6` : rien, code 1. `git switch --detach formal/spec3-b5` : `HEAD` `71e8cf9`. |
| `formal/lean-toolchain` | `leanprover/lean4:v4.35.0` |
| `lake build` à `T6` | « Build completed successfully (330 jobs). », aucun avertissement (journal `logs/t6-build.log`, hors dépôt) |
| Derniers identifiants de `spec3-b5.md` | E754, A703 |
| Script de comparaison | extrait des lignes 305–489 du brief : 9 200 octets, SHA-256 `428bff4b952d53f2ef990d7d1eb506afa1ad10ae238ec7e5d9168fd99fdb4490`, conforme ; conservé hors dépôt, inchangé |
| Copie de `T6` | `formal/` construit copié hors dépôt avec `.lake` (343 Mo), sans les quatre fichiers non suivis ; contrôle de la copie contre `T6` par le script : code 0, N 0, U 30 949 (18 483), M, Mt, A, R vides |
| Base `S` | `git worktree add --detach` hors dépôt, `lake build` : 118 jobs, aucun avertissement, 3 min 13 s ; arbre retiré à la fin de l'audit (`git worktree remove --force`) |
| Rejeu des quatre fichiers Lean joints | élaborés hors dépôt par `lake env lean` depuis `formal/` de `T6` : vingt-neuf `#print axioms` (B6W1 8, B6W2 13, B5W4 3, B5W5 5), tous `[propext, Quot.sound]` sauf `B5W4.elaborated_edge_fails_the_witness_correspondence` : `[propext]`. Durées 5,3 s, 6,3 s, 1,7 s, 3,8 s. |
| Comparaison exacte initiale, `S` contre `T6` | code 0, 154 s ; N 15 932 (8 782) ; M, Mt, A, R vides ; U 15 017 (9 701) ; U strict (0 écart de liaison) ; aucun module déplacé ; externes 0/0/0 ; 2 768 déclarations avec `Classical.choice` ; quinze origines ; 15 964 lignes ; SHA-256 `d3663cb0…e29c2`, égal à l'attendu |
| Branche | `git switch -c formal/spec3-b6 71e8cf931c7b6ef26380f0bf045f2c68c196ceb9` ; `HEAD` `71e8cf9`, arbre `aa1437a0…`, état suivi propre (les quatre non suivis seulement) |

Écarts de transport des pièces : aucun.

Note d'historique local : trois commits de début de campagne comportaient une ligne d'import mal formée (concaténation de noms par le shell) ; ils ont été retirés par `git reset --mixed` vers `965fa8e` puis refaits avant tout autre travail. Ils n'ont jamais été poussés ; seuls des objets non référencés en restent. De même pour le premier commit de rapport `7385a299` (en-tête).

## 2. État Git et build

Tête de code, arbre, SHA-256 du correctif et des deux sorties de comparaison : en tête du rapport.

### 2.1 Commits

Quarante commits de code depuis `T6`. Chacun compile ; un module par commit, sauf trois : `df66194d` (le type des vues de `SymPlan` et leur calcul dans `Run` changent ensemble), `1f021f20` (changement de signature de `Prov.capture`, `allowed`, `prefixOK` et `retOnlyOK`, qui ne compile pas module par module) et `ee1f283a` (renommage de deux auxiliaires de témoins en conflit à l'import racine). Les huit derniers (`c10fd66a` à `ddef2a9d`) ne changent que des docstrings et des titres de section (section 13).

| Commit | Message | Fichiers |
|---|---|---|
| `965fa8e81cfbe61f2a8a67c69841d49b43d540b0` | feat(control-flow): resolve the B6 captures of a construction site | Ern.lean Resolve.lean |
| `28b2c4a91f511622c0e401b54d016360807b18f4` | feat(control-flow): add B6 symbolic plans with derived roles | Ern.lean SymPlan.lean |
| `709388a467c0e7ef3eaf84702ea7c74ca168d80e` | feat(control-flow): elaborate B6 aggregate literals with five initializers | Ern.lean Literal.lean |
| `9d063baee8a411bb82ae5bc476b9c2aaeca6cecc` | feat(control-flow): instantiate B6 plans by the identities the kernel creates | Ern.lean Adapter.lean |
| `dd808d7c462766c9dd8ac627ace33a8c3ee9f192` | feat(control-flow): read B6 plan traces on the executor | Ern.lean Run.lean |
| `df66194d5639aa48d75ddf2910ea167e482aaeb2` | feat(control-flow): project the leaves of each place in B6 views | Run.lean SymPlan.lean |
| `4265507ef83e4d1dcf3e87da2e0eb91f316e7f6c` | feat(control-flow): check B6 witnesses and own storage on projected traces | Ern.lean OwnStore.lean |
| `157dd73476ecd5d4fd6b63312e49adb66c6e40c7` | fix(control-flow): no own storage is due after a withdrawal or another refusal | OwnStore.lean |
| `eadc5a735b5e3b29caab094e5ee10c01f3fc4fe7` | feat(control-flow): keep a B6 observation reservation due until its own storage | Ern.lean OwnStoreKernel.lean |
| `395aa95a29f065be0cc6c6a50f75c0a220bd3f76` | test(control-flow): add B6 witness helpers | Ern.lean WBase.lean |
| `8b37c73b588f61d45d1a0faddd04e56b8e12d7ca` | test(control-flow): name the B6 view helpers as plain functions | WBase.lean |
| `3959e3b2a82756223bd8d1229e3a543104bff78c` | test(control-flow): witness the B6 common construction on elaborated plans | Ern.lean LitWitnesses.lean |
| `5d73456f9cf688a0702c74c86ef36c2ad9786e7e` | test(control-flow): witness the interruption of a B6 literal by a failing call | Ern.lean InterruptWitnesses.lean |
| `da367acf31d349cc23c03048bedfeacbff883c47` | feat(control-flow): elaborate a B6 invocation as a B4 call with the environment as receiver | Ern.lean Invoke.lean |
| `75d3bddb38323cf279426e0d44995b0fecfcfd2d` | test(control-flow): witness B6 invocations on elaborated B4 call plans | Ern.lean InvokeWitnesses.lean |
| `9d38229485c2b801e8dd7dec043fc9ebc540d7a3` | feat(control-flow): read the retained accesses of a B6 call plan at the contract level | Ern.lean Escape.lean |
| `fbf13b875c298f101eeb323b66df9b3d209fc3b2` | test(control-flow): witness B6 escape and delivered results | Ern.lean EscapeWitnesses.lean |
| `e89a1063cacb36207589c93d2d783fa6f6778eae` | feat(control-flow): define B6 environment integrity and its preservation along a run | Ern.lean Integrity.lean |
| `2f41ed6bd425514a913ed49f64438a7a622e3510` | feat(control-flow): carry B6 termination duties as plan data | Ern.lean Duty.lean |
| `84ee0c421bc28bca93dfa4cbc0f5ec191f1f6e78` | test(control-flow): witness B6 integrity, duties and deferred actions | Ern.lean DutyWitnesses.lean |
| `50f52ab90f64ca9267060ec1541934b1cd689bd4` | feat(control-flow): compare B6 resolved interfaces up to role renaming and check prefix effects | Ern.lean Iface.lean |
| `ed4a246aae3a6ba7419a9ac82ee56a996c3dd839` | fix(control-flow): keep the B6 interface proofs free of classical choice | Iface.lean |
| `c4bdb464f577eba45003d0d1cc7994e1dc9ea0fc` | feat(control-flow): check the B6 association between code and state in a function table | Ern.lean Table.lean |
| `5d4e809429d9ce94c3590890a4cea4b8970416e6` | test(control-flow): witness B6 interfaces, eligibility, prefix effects, globals and function tables | Ern.lean IfaceWitnesses.lean |
| `1f021f207a7c506f9bd656b257fed3b8ce785a9d` | fix(control-flow): name the outer authority in B6 provenance and allow receiver effects on declared captures only | Escape.lean EscapeWitnesses.lean Iface.lean IfaceWitnesses.lean |
| `ee1f283a7384658893604625a63b81d0e07a07c4` | fix(control-flow): rename B6 witness helpers that clashed in the root import | InterruptWitnesses.lean LitWitnesses.lean |
| `9f7c58e6159e0ee8237fca72cab87e7ca9add0b1` | feat(control-flow): state the B6 composition on raw prefixes with independent interference | Ern.lean Compose.lean |
| `0928bfc4e6d25eb566e2a03ea284d67b9f6945d1` | test(control-flow): instantiate the B6 composition, its refusal on a rejected plan and integrity along a body | Ern.lean ComposeWitnesses.lean |
| `3f7131f44cfdccc0641957b1ddd62b3412fea5f3` | feat(control-flow): compute the B6 information made available to block B7 | Ern.lean Export.lean |
| `f6476468e7f6824d7af99097a463602da29aa754` | test(control-flow): witness the B6 information for B7 and the compatibility rows of suspended computations | Ern.lean ExportWitnesses.lean |
| `102c58ce5cf764ec8abffde7240df994409b9cea` | test(control-flow): select the B6 deferred close on the closing machine of B2 and B5 | Ern.lean DeferWitnesses.lean |
| `f0c41c99420899267050520a837ab9bcdf671ddc` | fix(control-flow): unfold the B5 discipline functions by their definitions in the B6 own storage lift | OwnStore.lean |
| `c10fd66a494425d39ce0afe00f98905b8d731ad6` | docs(control-flow): cite design sections and joined files instead of local labels in B6 Resolve | Resolve.lean |
| `1599afcfb186614f61c819ec16a16ae99b99daa9` | docs(control-flow): cite design sections and joined files instead of local labels in B6 LitWitnesses | LitWitnesses.lean |
| `df18e1c3c9ea6136ebc361bc7bbf3190cf3da478` | docs(control-flow): cite design sections and joined files instead of local labels in B6 InvokeWitnesses | InvokeWitnesses.lean |
| `5c8942c95a6ef28bf25a2b18b87b17af77ccbad8` | docs(control-flow): cite design sections and joined files instead of local labels in B6 EscapeWitnesses | EscapeWitnesses.lean |
| `3f0e9292cfb4055c52a5bdc6608c47f15228e8bb` | docs(control-flow): cite design sections and joined files instead of local labels in B6 DutyWitnesses | DutyWitnesses.lean |
| `9d9e353dd1fbae354b4670fcbfe097629fe6472d` | docs(control-flow): cite design sections and joined files instead of local labels in B6 IfaceWitnesses | IfaceWitnesses.lean |
| `7fc1e03b3038f8e50b51faf7189653df9ce8d922` | docs(control-flow): cite design sections and joined files instead of local labels in B6 ComposeWitnesses | ComposeWitnesses.lean |
| `ddef2a9de5e9e4418ec24b9d35dd721f7fa28084` | docs(control-flow): cite design sections and joined files instead of local labels in B6 DeferWitnesses | DeferWitnesses.lean |

### 2.2 Les trois `git diff` de l'audit

Exécutés avec le SHA explicite de la tête de code, arbre de travail sans fichier suivi modifié (non suivis : les quatre fichiers `spec1-*.md` et ce rapport avant son commit) :

```
$ git diff --name-status 436141f84bf418cf7c130e614abd7ac333d8e680 ddef2a9de5e9e4418ec24b9d35dd721f7fa28084 | cut -f1 | sort | uniq -c
 246 A
   1 M
$ git diff --name-status 436141f84bf418cf7c130e614abd7ac333d8e680 ddef2a9de5e9e4418ec24b9d35dd721f7fa28084 | grep -v "^A	formal/Ern/ControlFlow/\|^A	formal/reports/"
M	formal/Ern.lean
$ git diff --name-status 71e8cf931c7b6ef26380f0bf045f2c68c196ceb9 ddef2a9de5e9e4418ec24b9d35dd721f7fa28084
M	formal/Ern.lean
A	formal/Ern/ControlFlow/B6/Adapter.lean
A	formal/Ern/ControlFlow/B6/Compose.lean
A	formal/Ern/ControlFlow/B6/ComposeWitnesses.lean
A	formal/Ern/ControlFlow/B6/DeferWitnesses.lean
A	formal/Ern/ControlFlow/B6/Duty.lean
A	formal/Ern/ControlFlow/B6/DutyWitnesses.lean
A	formal/Ern/ControlFlow/B6/Escape.lean
A	formal/Ern/ControlFlow/B6/EscapeWitnesses.lean
A	formal/Ern/ControlFlow/B6/Export.lean
A	formal/Ern/ControlFlow/B6/ExportWitnesses.lean
A	formal/Ern/ControlFlow/B6/Iface.lean
A	formal/Ern/ControlFlow/B6/IfaceWitnesses.lean
A	formal/Ern/ControlFlow/B6/Integrity.lean
A	formal/Ern/ControlFlow/B6/InterruptWitnesses.lean
A	formal/Ern/ControlFlow/B6/Invoke.lean
A	formal/Ern/ControlFlow/B6/InvokeWitnesses.lean
A	formal/Ern/ControlFlow/B6/LitWitnesses.lean
A	formal/Ern/ControlFlow/B6/Literal.lean
A	formal/Ern/ControlFlow/B6/OwnStore.lean
A	formal/Ern/ControlFlow/B6/OwnStoreKernel.lean
A	formal/Ern/ControlFlow/B6/Resolve.lean
A	formal/Ern/ControlFlow/B6/Run.lean
A	formal/Ern/ControlFlow/B6/SymPlan.lean
A	formal/Ern/ControlFlow/B6/Table.lean
A	formal/Ern/ControlFlow/B6/WBase.lean
$ git diff 71e8cf931c7b6ef26380f0bf045f2c68c196ceb9 ddef2a9de5e9e4418ec24b9d35dd721f7fa28084 -- formal/Ern.lean | grep '^[+-]' | grep -v '^+++\|^---'
+import Ern.ControlFlow.B6.Resolve
+import Ern.ControlFlow.B6.SymPlan
+import Ern.ControlFlow.B6.Literal
+import Ern.ControlFlow.B6.Adapter
+import Ern.ControlFlow.B6.Run
+import Ern.ControlFlow.B6.OwnStore
+import Ern.ControlFlow.B6.OwnStoreKernel
+import Ern.ControlFlow.B6.WBase
+import Ern.ControlFlow.B6.LitWitnesses
+import Ern.ControlFlow.B6.InterruptWitnesses
+import Ern.ControlFlow.B6.Invoke
+import Ern.ControlFlow.B6.InvokeWitnesses
+import Ern.ControlFlow.B6.Escape
+import Ern.ControlFlow.B6.EscapeWitnesses
+import Ern.ControlFlow.B6.Integrity
+import Ern.ControlFlow.B6.Duty
+import Ern.ControlFlow.B6.DutyWitnesses
+import Ern.ControlFlow.B6.Iface
+import Ern.ControlFlow.B6.Table
+import Ern.ControlFlow.B6.IfaceWitnesses
+import Ern.ControlFlow.B6.Compose
+import Ern.ControlFlow.B6.ComposeWitnesses
+import Ern.ControlFlow.B6.Export
+import Ern.ControlFlow.B6.ExportWitnesses
+import Ern.ControlFlow.B6.DeferWitnesses
```

Seules des lignes `import` sont ajoutées à `formal/Ern.lean` ; aucun autre fichier présent à `T6` n'est modifié.

### 2.3 Build et contrôles de source

- `lake build` dans `formal/` à la tête de code `ddef2a9d`, après suppression des artefacts des modules B6 et de `Ern` : « Build completed successfully (355 jobs). », aucun avertissement (`grep -ci warning` du journal : 0).
- `grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .` à la racine : aucune sortie (code 1).
- `grep -rn 'noncomputable' formal/Ern/ControlFlow/` : aucune sortie (code 1).
- `set_option maxHeartbeats` et `set_option synthInstance.*` : aucun emploi dans les modules B6 (`grep -rn "maxHeartbeats\|synthInstance" formal/Ern/ControlFlow/B6/` : aucune sortie).
- Chaque module nouveau se compile seul : `lake env lean` de chacun des vingt-cinq fichiers à la tête de code (2.4), sans erreur ni avertissement. Pendant la campagne, chaque module ajouté par l'outil de commit hors dépôt a été construit par `lake build Ern.ControlFlow.B6.<Module>` avant son commit, de même que les huit modules touchés par les commits de docstrings.
- Le correctif contient deux avertissements `git apply` d'espaces de fin de ligne, dans `formal/reports/spec3-b4.md` (fichier du bloc B4, antérieur à `T6`, inchangé ici).

### 2.4 Durées d'élaboration

`/usr/bin/time -p lake env lean <fichier>` depuis `formal/`, à la tête de code, un module à la fois, après le build complet (secondes réelles, chargement des imports compris). Aucune erreur, aucun avertissement.

| Module | Durée (s) | Module | Durée (s) |
|---|---|---|---|
| `Resolve` | 0,48 | `EscapeWitnesses` | 7,96 |
| `SymPlan` | 0,63 | `Integrity` | 0,46 |
| `Literal` | 0,50 | `Duty` | 0,44 |
| `Adapter` | 0,59 | `DutyWitnesses` | 4,28 |
| `Run` | 0,46 | `DeferWitnesses` | 0,42 |
| `OwnStore` | 0,58 | `Iface` | 0,59 |
| `OwnStoreKernel` | 0,42 | `Table` | 0,41 |
| `WBase` | 0,42 | `IfaceWitnesses` | 2,60 |
| `LitWitnesses` | 3,77 | `Compose` | 0,44 |
| `InterruptWitnesses` | 2,90 | `ComposeWitnesses` | 1,61 |
| `Invoke` | 0,39 | `Export` | 0,42 |
| `InvokeWitnesses` | 8,70 | `ExportWitnesses` | 2,10 |
| `Escape` | 0,46 |  | |

Aucun emploi de `maxHeartbeats` ni de `synthInstance`. Une première mesure, avant les commits de docstrings, donnait des durées du même ordre (`InvokeWitnesses` 7,3 s, `EscapeWitnesses` 6,7 s) ; l'écart vient de la charge de la machine, les modules n'ayant changé que par leurs docstrings.

## 3. Audit

### 3.1 Comparaison exacte `S` contre la tête de code

Commande, depuis `formal/` de la tête de code `ddef2a9d`, base construite hors dépôt (arbre de travail détaché de `S`, recréé pour ce passage, `lake build` : 118 jobs, aucun avertissement, 3 min 20 s) :

```
lake env lean --run <hors dépôt>/exactdiff.lean <hors dépôt>/base-S/formal . --lists > ~/Downloads/spec3-b6.exactdiff.tsv
```

Code de sortie 0, 194,0 s réelles ; sortie de 18 709 lignes, identique octet pour octet à celle du même contrôle sur `f0c41c99`, avant les commits de docstrings (167,5 s). Lignes de synthèse, telles quelles :

```
constants: base 80989, head 99666; declarations Ern.*: base 15017, head 33694
N: 18677 (not auxiliary: 10254)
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

Lignes de synthèse de la sortie initiale (`S` contre `T6`, tâche 0), telles quelles :

```
constants: base 80989, head 96921; declarations Ern.*: base 15017, head 30949
N: 15932 (not auxiliary: 8782)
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

Contrôle explicite des compteurs : M, Mt, A, R vides ; toute déclaration de la base est U, et U est strict (0 identité seulement au renommage des liaisons près) ; aucun module déplacé ; les trois compteurs externes sont nuls. N passe de 15 932 (8 782) à 18 677 (10 254) : 2 745 déclarations nouvelles (1 472 hors auxiliaires), toutes attribuées à un module `Ern.ControlFlow.B6.*` (3.2). Le nombre de déclarations dépendant de `Classical.choice` est inchangé (2 768) : aucune déclaration B6 n'en dépend.

### 3.2 Contrôle direct du delta depuis `T6`

Même script, base égale à la copie construite de `T6` (tâche 0), tête égale à la tête de code ; sortie non livrée.

```
constants: base 96921, head 99666; declarations Ern.*: base 30949, head 33694
N: 2745 (not auxiliary: 1472)
M: 0 (not auxiliary: 0)
Mt: 0 (not auxiliary: 0)
A: 0 (not auxiliary: 0)
U: 30949 (not auxiliary: 18483)
R: 0 (not auxiliary: 0)
U identical up to bound names or binder annotations only: 0
declarations whose module changed: 0
external constants: changed 0, only in head 0, only in base 0
axiom constants present in the head environment: #[isScalarObj, lcAny, lcCast, lcErased, lcProof, lcUnreachable, lcVoid, propext, sorryAx, Classical.choice, Quot.lcInv, Quot.sound]
N, M, A with an axiom outside the allowed set: 0 #[]
N, M, A using an external carrier directly: 0 #[]
N, M, A where the two axiom computations disagree: 0 #[]
N, M, A depending on Classical.choice: 0
origins (U declarations carrying Classical.choice, used directly by N, M, A): 0 (not auxiliary: 0)
```

Code de sortie 0, 40,8 s réelles (sortie identique octet pour octet à celle obtenue sur `f0c41c99`). M, Mt, A, R vides ; U strict égal à 30 949 (18 483 hors auxiliaires), somme de N et U de la comparaison initiale ; externes 0/0/0 ; aucun module déplacé. Les 2 745 déclarations N sont toutes attribuées à un module `Ern.ControlFlow.B6.*` (`awk -F'\t' '$1=="N" {print $3}' | grep -vc '^Ern.ControlFlow.B6\.'` : 0).

**Écart trouvé puis corrigé.** Le premier passage de ce contrôle, sur la tête `102c58ce`, donnait `M: 3` et `U: 30946 (18480)` : `Ern.ControlFlow.B5.dueOK.eq_def`, `Ern.ControlFlow.B5.desigFrom.eq_def` et `Ern.ControlFlow.B5.acquisitions.eq_def`, lemmes d'équation réalisés à la demande à `T6` dans des modules du bloc B5. Comparaison des deux contenus (outil hors dépôt `eqdiff.lean`) : types égaux, valeurs différentes ; à `T6` les valeurs emploient les splitters privés `_private.Ern.ControlFlow.B5.PlanKernel.0.….match_n.splitter` (et `_private.Ern.ControlFlow.B5.Withdrawal.0.…` pour `acquisitions`), à la tête ceux de `_private.Ern.ControlFlow.B6.OwnStore.0.…`. Générateur : les `simp` qui dépliaient `dueOK`, `acquisitions` et `desigFrom` dans les lemmes `dueOK6_lift`, `acquisitions6_lift`, `desigFrom6_lift` de `B6.OwnStore`, dont la clôture d'imports ne contient, du bloc B5, que `B5.Discipline` (où ces fonctions sont définies) : ces lemmes d'équation y étaient donc réalisés à nouveau ; dans l'environnement réunissant tous les modules, ce contenu remplaçait celui de `T6` sous le même nom. Aucun énoncé ne changeait. Correctif `f0c41c99` : trois lemmes privés `dueOK_cons`, `acquisitions_cons`, `desigFrom_cons`, prouvés par `rfl`, déplient ces fonctions par leur définition ; plus aucun lemme d'équation du bloc B5 n'est réalisé dans les modules B6. Le contrôle relancé sur `f0c41c99`, puis sur `ddef2a9d`, donne la sortie ci-dessus. La comparaison finale contre `S` (3.1) a été relancée sur `ddef2a9d`.

Déclarations N au nom hors de l'espace `Ern.ControlFlow.B6`, toutes attribuées à un module B6 (auxiliaires engendrés à la demande, signalés à part) : douze.

| Nom | Module | Sorte | Classe |
|---|---|---|---|
| `Ern.ControlFlow.B4.Ctx.next._sparseCasesOn_1.else_eq` | `B6.Adapter` | thm | aux |
| `Ern.ControlFlow.B4.Ctx.next.eq_1` … `eq_5` (5) | `B6.Adapter` | thm | aux |
| `Ern.ControlFlow.B4.omap.eq_1`, `eq_2` | `B6.Adapter` | thm | aux |
| `Ern.ControlFlow.B4.omap.eq_def` | `B6.Adapter` | thm | utilisateur |
| `Ern.ControlFlow.B5.desigDisc.eq_1` | `B6.OwnStore` | thm | aux |
| `Ern.MemoryModel.Access.KernelOp.match_on_same_ctor._@…`, `….het._@…` (2) | `B6.ComposeWitnesses` | def | aux |

Les dix premiers viennent de `simp` sur `Ctx.next`, `omap` et `desigDisc` ; aucun n'existait à `T6` (sinon ils seraient M ou U). Les deux derniers sont engendrés par `deriving instance DecidableEq for KernelOp` dans `ComposeWitnesses` (module de témoins). Un bloc ultérieur qui réaliserait les mêmes lemmes d'équation dans un module ne les important pas reproduirait l'écart ci-dessus.

### 3.3 Origines de `Classical.choice`

Les quinze origines de la sortie finale sont identiques, ligne à ligne, aux quinze de la sortie initiale (`diff` des lignes `origin` : vide). Aucune n'est nouvelle. Toutes sont hors auxiliaires :

| Origine | Module |
|---|---|
| `Ern.ConcurrencyModel.acquire_classes` | `Ern.ConcurrencyModel.Outcomes` |
| `Ern.ConcurrencyModel.loss_marker_modify` | `Ern.ConcurrencyModel.LossMarker` |
| `Ern.ConcurrencyModel.newMutex_outcomes` | `Ern.ConcurrencyModel.Outcomes` |
| `Ern.ConcurrencyModel.no_race` | `Ern.ConcurrencyModel.SafeTrace` |
| `Ern.ConcurrencyModel.pair_confined` | `Ern.ConcurrencyModel.SafeTrace` |
| `Ern.ConcurrencyModel.pair_exclusive` | `Ern.ConcurrencyModel.SafeTrace` |
| `Ern.ConcurrencyModel.requests_have_outcome` | `Ern.ConcurrencyModel.Outcomes` |
| `Ern.ConcurrencyModel.resetLock_outcomes` | `Ern.ConcurrencyModel.Outcomes` |
| `Ern.ConcurrencyModel.unlock_outcomes` | `Ern.ConcurrencyModel.Outcomes` |
| `Ern.ConcurrencyModel.witness_s8_twin` | `Ern.ConcurrencyModel.WitnessSafeShared` |
| `Ern.ConcurrencyModel.Events.instDecidableRelFinMoToGraph` | `Ern.ConcurrencyModel.EventDecide` |
| `Ern.ConcurrencyModel.Events.instDecidableRelFinRfToGraph` | `Ern.ConcurrencyModel.EventDecide` |
| `Ern.ConcurrencyModel.Events.Graph.instDecidableConflictOfDecidableEq` | `Ern.ConcurrencyModel.EventDecide` |
| `Ern.ConcurrencyModel.Events.Graph.instDecidableEventConsistent` | `Ern.ConcurrencyModel.EventDecide` |
| `Ern.ConcurrencyModel.Events.Graph.instDecidableRelHB` | `Ern.ConcurrencyModel.EventDecide` |

Dans le contrôle direct depuis `T6`, aucune déclaration N ne dépend de `Classical.choice` (0 origine).

Contrôle demandé sur le graphe cumulatif (outil hors dépôt `closures.lean`, calcul distinct du script) : `collectAxioms` sur les 2 745 constantes des modules B6, auxiliaires compris, ne rencontre `Classical.choice` pour aucune ; la recherche d'un chemin vers `Classical.choice` restreint aux constantes N de la sortie finale (les constantes inchangées de `S` supprimées) n'en trouve aucun. La lecture des noms N depuis la sortie TSV en retrouve 18 660 sur 18 677 (dix-sept noms privés ou hygiéniques ne se relisent pas par `String.toName`) ; le résultat ne dépend pas de ce défaut puisque aucune constante B6 n'atteint `Classical.choice` par quelque chemin que ce soit.

Pendant le lot E, des preuves de `Iface` atteignaient `Classical.choice` par les instances `ReflBEq`/`EquivBEq` de `Nat` (via `Std.LawfulBEqOrd`) qu'emploient des lemmes de bibliothèque sur `==` ; elles ont été réécrites par des inductions locales (`ed4a246a`). Dans `ComposeWitnesses`, un `omega` introduisait `Classical.choice` ; il a été remplacé par `Nat.not_lt` avant le commit.

### 3.4 Axiomes des théorèmes nouveaux

`collectAxioms` (la fonction de `#print axioms`) sur les 162 théorèmes écrits A704–A865 : 126 `[propext, Quot.sound]`, 32 `[propext]`, 4 sans axiome ; aucun `Classical.choice`. Calcul (`closures.lean`) exécuté sur `f0c41c99` puis relancé sur `ddef2a9d` : sorties identiques. La table complète figure en 6.2 avec chaque énoncé. Sur l'ensemble des 352 théorèmes non internes des modules B6 (écrits et engendrés, noms privés exclus) : 134 `[propext, Quot.sound]`, 83 `[propext]`, 135 sans axiome (calcul exécuté sur `f0c41c99` ; les constantes sont identiques à la tête, 3.1 et 3.2).

### 3.5 Fermetures de dépendances

Calcul distinct du script (outil hors dépôt `closures.lean`, même définition des constantes employées que le script, parcours de la clôture complète de chaque constante, `env.getModuleIdxFor?` pour le module).

Contrôles purs, élaborateurs et disciplines, au niveau des constantes (toutes leurs constantes, auxiliaires compris) :

```
pure Resolve: constants 234, reaching MemoryModel/Corpus/B3: 0 []
pure SymPlan: constants 421, reaching MemoryModel/Corpus/B3: 0 []
pure Literal: constants 140, reaching MemoryModel/Corpus/B3: 0 []
pure OwnStore: constants 232, reaching MemoryModel/Corpus/B3: 0 []
pure Invoke: constants 6, reaching MemoryModel/Corpus/B3: 0 []
pure Escape: constants 116, reaching MemoryModel/Corpus/B3: 0 []
pure Duty: constants 51, reaching MemoryModel/Corpus/B3: 0 []
pure Iface: constants 183, reaching MemoryModel/Corpus/B3: 0 []
pure Table: constants 29, reaching MemoryModel/Corpus/B3: 0 []
```

« B3 » désigne les modules `Ern.ControlFlow.B3.*`, qui portent le jugement du bloc B3. Imports transitifs des mêmes modules et des autres modules d'énoncés (calcul sur les lignes `import` des sources) :

| Module | Modules `Ern.*` importés transitivement | dont `MemoryModel`, `Corpus`, `B3` | Préfixes |
|---|---|---|---|
| `Resolve` | 0 | 0 | — |
| `SymPlan` | 1 | 0 | `B4` |
| `Literal` | 3 | 0 | `B4`, `B6` |
| `OwnStore` | 6 | 0 | `B4`, `B5`, `B6` |
| `Invoke` | 2 | 0 | `B4`, `B6` |
| `Escape` | 1 | 0 | `B4` |
| `Duty` | 2 | 0 | `B4`, `B5` |
| `Iface` | 3 | 0 | `B4`, `B6` |
| `Table` | 0 | 0 | — |
| `Adapter` (adaptateur) | 21 | 12 | `B4`, `B5`, `B6`, `MemoryModel.Access` |
| `OwnStoreKernel` (noyau) | 22 | 12 | `B4`, `B5`, `B6`, `MemoryModel.Access` |
| `Integrity` (noyau) | 16 | 12 | `B4`, `B5`, `MemoryModel.Access` |
| `Compose` (noyau) | 16 | 12 | `B4`, `B5`, `MemoryModel.Access` |
| `Export` (projections d'état) | 5 | 1 | `B4`, `B6`, `MemoryModel.Access` (`Basic`) |
| `Run` (lecteur de traces, côté témoins) | 35 | 14 | dont `Corpus.Runner`, `MemoryModel.Arena`, `UnitKernelWitnesses` |

Les adaptateurs (`Adapter`), les preuves sur le noyau (`OwnStoreKernel`, `Integrity`, `Compose`) et `Export` citent le noyau par construction : ils n'appartiennent pas à la classe des contrôles purs. Aucun module d'énoncés généraux n'importe `Ern.Corpus.Runner` ni une base de témoins ; `Run`, qui importe l'exécuteur pour lire les traces, contient deux lemmes de pont (`lstep_kop`, `runS_srun`) et n'est importé par aucun module d'énoncés généraux (il est importé par `WBase`, base de témoins).

Modules transitivement employés, au niveau des constantes, par chaque théorème écrit : colonne « Modules » de la table 6.2 (préfixes de modules, `Ern.ControlFlow.B6` pour les modules B6, etc.).

### 3.6 Ce que le script ne voit pas

Docstrings, attributs, notations et priorités d'instances : la seule modification d'un fichier présent à `T6` est l'ajout de lignes `import` à `formal/Ern.lean` (2.2) ; aucun fichier de la base, des jalons ou des blocs B1 à B5 n'est touché (`git diff --name-status 71e8cf9… HEAD` : `M formal/Ern.lean` et des `A`). Aucune notation, aucun attribut et aucune instance écrite n'est déclarée dans les modules B6 ; les instances présentes sont engendrées par les clauses `deriving DecidableEq, Repr` de types B6 et par `deriving instance DecidableEq for KernelOp` dans le module de témoins `ComposeWitnesses` (priorité par défaut ; elle est visible des seuls modules qui importent `ComposeWitnesses`, c'est-à-dire `ExportWitnesses` et la racine `Ern`). Commande : `grep -rnE '^(@\[|attribute|notation|infix|macro|syntax|instance|deriving instance)' formal/Ern/ControlFlow/B6/` ; sortie : trois lignes, `ComposeWitnesses.lean:24:deriving instance DecidableEq for KernelOp`, et deux lignes de docstrings (`Resolve.lean:26`, « notation (B6.2.4)… » ; `DutyWitnesses.lean:28`, « instance. -/ »).

### 3.7 Décomptes

Commande :

```
awk -F'\t' '$1=="N" && $3 ~ /^Ern\.ControlFlow\.B6\./ {print $4, $5}' ~/Downloads/spec3-b6.exactdiff.tsv | sort | uniq -c
```

Sortie :

```
  86 ctor user
 340 def aux
 945 def user
  43 induct user
  43 rec user
 933 thm aux
 355 thm user
```

| Décompte | Nombre |
|---|---|
| Déclarations nouvelles des modules B6, auxiliaires compris | 2 745 |
| Définitions numérotées E755–E1169 (`def`, `abbrev`, `structure`, `inductive` écrits) | 415 |
| Théorèmes écrits A704–A865 (dont trois privés) | 162 |
| Déclarations de théorème totales (`thm`, utilisateur 355 et auxiliaires 933) | 1 288 |
| Théorèmes engendrés non auxiliaires (`sizeOf_spec` 75, `inj` 49, `injEq` 49, `eq_def` 7, `ofNat_ctorIdx` 6, `brecOn` 2, projections propositionnelles de `F1Prem` 4, `congr_simp` 1) | 193 |
| Auxiliaires (`aux` : définitions 340, théorèmes 933) | 1 273 |

Les définitions et théorèmes écrits sont comptés sur les sources (mot-clé en tête de ligne hors commentaires, outil hors dépôt `decls.py`) et chacun est retrouvé dans l'environnement (`sigs.lean` : 577 entrées, aucune manquante) ; les théorèmes engendrés non auxiliaires sont la différence entre les `thm user` de la sortie et cette liste.

## 4. Décisions de lecture

Chaque choix que le brief ne fixait pas, la lecture retenue et ce qu'elle exclut. Aucune ne change un verdict du noyau ; celles qui pourraient changer l'ensemble des programmes acceptés par un contrôle sont signalées aussi en 14.

1. **Ordre structurel des observations implicites** (A1 ; B6.2.2 [P]). Les instances de binding extérieur en portée d'un site sont données dans une liste `Site.scope`, ordre structurel déterministe déclaré comme représentant ; il est transporté par renommage (`resolve_rename`, A715). Exclut : tout tri d'identifiants dynamiques bruts, tout ordre par première occurrence dans le corps (énoncé retiré).
2. **Activation d'une instance** : `BInst = (decl, act)`, deux entiers ; deux activations du même site sont deux instances différentes. Exclut : toute structure des activations au-delà de leur distinction.
3. **Copie admissible** : le champ de copie est une lecture de la source et une écriture du champ ; l'éligibilité à la copie est une donnée (Spec 4). Exclut : toute copie implicite à la capture (énoncé retiré).
4. **Ordre des O8 sous permutation de deux champs `&x`** : l'élaborateur place les O8 dans l'ordre des champs du schéma permuté ; la séquence écrite à la main `exchanged` de l'annexe 1 les place dans l'ordre des acquisitions. La commutation (A757) compare donc le plan élaboré au plan élaboré permuté, et la séquence écrite à la main reste un point de comparaison (A756).
5. **Deux espaces d'identités** : `SRef` distingue la `i`-ième autorité et la `i`-ième place créées par un pas (S1 §39, §42). Exclut : toute dépendance d'un contrôle à une coïncidence numérique entre place et autorité.
6. **Jeton d'O13** : le second opérande de `free` n'est lu ni comme désignation ni comme témoin (S1 §70.2). Exclut : la lecture de B5W5 (`deallocation_authority_is_read_as_a_designation`).
7. **Invocation = appel du bloc B4** avec l'environnement entier en premier opérande receveur, dans l'un de trois modes ; aucune élaboration propre aux closures (`elabInvoke_eq`, A770). Exclut : invocation par projections ou par partition de l'environnement (énoncé retiré).
8. **`CanInvoke`** est écrit comme conjonction nommée de contrôles existants (formation du site et du corps, existence du plan B4) ; il n'est prémisse d'aucun énoncé.
9. **Provenance** : une autorité employée par l'appelé est soit le paramètre `i` de son O6, soit une autorité `a` de l'appelant atteinte sans paramètre, nommée par son identité (`Prov.capture a`, correctif `1f021f20`). Les effets de receveur ne sont permis que sur `param 0` et sur les captures déclarées (`caps`). Exclut : l'admission de tout effet ambiant au titre du receveur (le trou relevé en E5, cas B6-T71).
10. **Intégrité** : le schéma d'un environnement est la liste de ses feuilles représentées (`WField.val` ou `WField.ptr leaf mode footprint`) ; `Whole` ne fige pas l'identité de l'autorité tenue (remplacement légal admis) et n'exige pas d'exclusivité. `ContractUse` est le paramètre `U` de `whole_run`, instancié explicitement (A862 : « la capture 4 reste active »).
11. **Devoirs** : un devoir est une donnée abstraite attachée à une place, qui suit chaque O4 selon la correspondance de places du transfert, donnée avec lui, et qui n'est acquitté que par un événement explicite `discharge` du plan. Les alternatives de T1 sont calculées par `retAlt` depuis l'exécution des événements. Exclut : tout démontage implicite, toute identité de ressource.
12. **Interfaces résolues** : `Iface` est une description finie sur des rôles formels numérotés ; `rels`, `deps`, `pre`, `alts`, `duties` sont comparés comme listes ordonnées, la résolution étant supposée produire un ordre canonique. Exclut : l'égalité à permutation près de ces listes, et toute inclusion sémantique (Spec 6). Si la résolution ne fixe pas cet ordre, `ifaceEq` est plus strict que l'égalité des interfaces (14.3).
13. **Effets de préfixe** : lus sur le plan élaboré du corps, pour chaque pas (lecture, écriture, consommation par transfert hors d'une région enregistrée), sans égard aux alternatives de retour.
14. **Association code/état** : le code d'une entrée et l'état désigné par son environnement sont deux données (`Entry`), le backend d'un code et d'un état étant donnés par deux fonctions. Le noyau ne voit aucun code.
15. **Domaine de F1** : préfixes bruts d'une exécution où les requêtes d'un plan d'opérations du noyau s'entrelacent avec des opérations d'une classe indépendante paramétrique (`Indep`, instanciée par les lectures d'un autre contexte) ; chaque pas exécuté est `ok`, aucune exécution n'est sélectionnée par sa fermeture. La conclusion porte sur la relation `KernelOp.Step … .reject` de la requête suivante, mandataire de `PendingReject` (5.2).
16. **Informations pour B7** : calculées pour une liste de places formant l'environnement ; les ancres sont celles de ces places (`D`) ; les devoirs sont donnés (lot D) ; les relations de transmission sont les rétentions de `retained`.
17. **Machine de fermeture** : pour D5, le codage `act 1` = `close(file)`, `act 2` = construction par `move file`, `act 3` = opération après une opération récupérable, sur l'interface jouet de B2, est écrit à la main ; le lien entre ces codes et les exécutions du noyau de D5 n'est pas formalisé.

## 5. Définitions E755 et suivantes

### 5.1 Décisions de représentation

- **Environnement** : un agrégat ordinaire, planifié par le même élaborateur que l'agrégat nommé (`elabLit6`, E-ids de `Literal`) ; `envPlan` et `namedPlan` passent par les mêmes fonctions (`envPlan_eq_namedPlan`, A716). Le schéma est la sortie de `resolve` (liste d'initialisateurs `Init`), puis les champs `LField` résolus en identités symboliques.
- **Identités** : un plan symbolique (`SStep`) désigne chaque création par `SRef` (création `i` d'autorité ou de place du pas `k`), instanciée par la table des créations du préfixe exécuté (`Tbl`, `SRef.res`) ; aucune valeur par défaut (A727).
- **Rôles** : `SRole`/`RK` complètent les rôles de B5.5.1 par le stockage propre (`EndKind6.store`, quatrième fin) et par la livraison d'un résultat ; ils sont produits par l'élaborateur et recalculés sur la trace (`annot6`).
- **Traces projetées** : `View` (holders, activité, modes, origines, footprints, initialisation, ancres, frame courante), `STrace` avec la première requête refusée gardée. Les contrôles purs lisent ces projections, jamais un verdict.
- **Code** : aucune représentation du code ; une désignation de code est une donnée (`Entry.code`) pour la table de fonctions (E4).
- **Interface** : `Iface`, description finie résolue portant les dix informations de B6.12.1 (paramètres avec modes, mode du receveur, relations, requirements, dépendances, effets de préfixe, effets du receveur, alternatives de retour, devoirs, devoirs du receveur, transférabilité, partage, attente) sur des rôles formels numérotés.
- **Intégrité** : `WField`/`Whole` (décision de lecture 10).
- **Devoirs** : `DEv`, `dutyRun`, `retAlt` (décision 11) ; T1 et T2 sont `t1`, `t2` du bloc B5, réutilisés tels quels.
- **Composition** : `Ev`, `Raw`, `F1Prem` (décision 15).
- **Informations pour B7** : `Info`, `info`, `required`.

### 5.2 Données abstraites, mandataires et prémisses

Données abstraites et mandataires, un par un :

| Donnée | Où | Ce qu'elle représente | Ce qu'elle exclut |
|---|---|---|---|
| `Site.scope` | `Resolve` | ordre structurel des instances en portée (représentant déclaré) | toute règle du langage sur cet ordre |
| `Body.exprs` | `Resolve` | expressions opaques du corps, jamais évaluées à la création | leur sémantique |
| éligibilité de copie | `Literal` (champ `copy`) | hypothèse (Spec 4) | son contrôle |
| plan d'une production imbriquée | `Literal` (`nested`) | donné | son contrat |
| `OwnSpec` | `OwnStore` | clé (protocole, activation, occurrence) et feuille prescrite d'un champ `&x` | — |
| `U` (`ContractUse`) | `Integrity` | contrat d'utilisation, hypothèse instanciée et à maintenir | toute lecture de type |
| devoir | `Duty` | donnée abstraite sur une place, suivant les O4, acquittée par `discharge` | `EndAdmissible`, taille, identité de ressource |
| correspondance de places d'un transfert | `Duty` (`DEv.op o corr`) | donnée avec l'événement | son calcul depuis les formes |
| `Iface` | `Iface` | interface résolue | inclusion, variance, types (Spec 4, Spec 6) |
| `Elig` | `Iface` | éligibilités déclarées (transfert, partage) | leur composition depuis les captures |
| `caps` | `Iface` | captures déclarées du receveur | — |
| backends de code et d'état | `Table` | deux fonctions données | toute génération, identité, administration |
| `Indep` | `Compose` | classe d'opérations indépendantes (P35, `D(P)`), paramètre | les garanties de B7 qui la justifieraient |
| invariant `Inv` de `F1Prem` | `Compose` | invariant abstrait par position | — |
| mandataire de `PendingReject` | `Compose` | `KernelOp.Step k o s .reject` de la requête suivante | la classe `reject` de la requête de front d'un contexte de B1 (`Config.PendingReject`) ; le lien est une prémisse externe |
| devoirs d'`Info` | `Export` | donnés | — |
| codes `act n` | `DeferWitnesses` | codage écrit à la main de l'exemple de B6.11.3 | le lien formel avec les exécutions du noyau |
| contrat `KX` | `ExportWitnesses` | contrat de test posé à côté de `KB`, aucune obligation `ExternalDone` | — |

Groupes de prémisses et témoin d'habitation conjoint :

| Énoncé | Prémisses | Habitation conjointe |
|---|---|---|
| `res_exact`, `res_none_beyond`, `res_mono`, `inst_scoped` (A726–A736) | un run `SRun` | `runS_srun` (A738) : le préfixe accepté de toute trace calculée est un `SRun` ; donc habité par chaque trace des témoins |
| `own_persist` (A749) | `DDSound`, `KInv`, `HeldAnchored`, `AnchorsExist` à l'état d'acquisition ; identité de la clé fraîche ; `dueOK` sur le segment ; aucune fin propre dans le segment ; run du segment accepté | **non établie** : aucun théorème de ce travail n'exhibe un état concret satisfaisant ensemble `KInv`, `HeldAnchored` et `AnchorsExist` avec un segment élaboré ; `dueOK` est calculé sur les instances (`discipline6` vrai), pas déduit |
| `own_store_held` (A750) | `Due` et frame propriétaire courante | celles de `own_persist` ; même limite |
| `store_effect` (A751) | O8 accepté | habité par chaque O8 accepté des témoins (A752, A760) |
| `whole_run` (A809) | `WholePres` de la classe, préservation de `U`, run accepté de la classe, `Whole ∧ U` à l'entrée | `whole_along_a_body` (A862) : corps élaboré de `nOk`, `U` = « la capture 4 reste active » |
| `f1_no_reject` (A844) | `F1Prem` (entrée, adéquation, transport, stabilité) | `composition_instance` (A858), par `run_prem` (A849) ; `rejected_plan_has_no_premises` (A859) montre que les prémisses ne sont pas triviales |
| `storage_ended` (A851) | requête `j` égale à `free u a`, persistance de la mort par les requêtes ultérieures et la classe indépendante | `storage_ended_instance` (A860) |
| `ifaceEq_iff` (A834) | `wf I`, `wf J` | `ifR.wf`, `ren.wf` vrais (A835) |
| `desigDisc6_lift` (A747) | aucune | — |

Distinction demandée : borne exploratoire (les tailles des instances calculées), hypothèse d'interface (`Indep`, `U`, `Iface`, `Elig`, devoirs, backends), définition (`Whole`, `F1Prem`, `ownCheck`, `ifaceEq`, `retAlt`), preuve de satisfaction (les témoins d'habitation ci-dessus).

### 5.3 Clauses gelées que chaque contrôle ne représente pas

Reprises des docstrings des modules (section « Not represented ») :

| Contrôle | Non représenté |
|---|---|
| `resolve`, `formOK` (`Resolve`) | résolution des noms (occurrences données résolues), paramètres, locaux, désignations de code et requirements implicites (B6.2.1), projections et minimisation des footprints (B6.2.3 [P]), notation (B6.2.4), types (Spec 4) |
| `elabLit6`, `elabLitInt` (`Literal`) | admissibilité d'une copie et son contrat (Spec 4), contrat d'une production imbriquée, types, représentations, ordre d'évaluation des expressions de position (l'ordre de la liste) |
| `witTrace` (`OwnStore`) | exerçabilité d'un témoin par sa chaîne de holders (S1 §43, vérifiée par le noyau), droits d'O5, O6, O7, O12–O16 et `writeShared`, jeton d'O13 (S1 §70.2), représentation des valeurs |
| `ownCheck` | idem ; la feuille est lue sur `OwnSpec` |
| `desigDisc6` | feuille de l'O8 (lue par `ownCheck`), clauses de B5.5.2 sur les protocoles englobants hors du plan |
| `own_persist` | `dueOK` du segment d'un plan élaboré (calculé sur instances), composantes S1 §65.2–§65.5 de `StorePre` |
| `elabInvoke`, `CanInvoke` (`Invoke`) | partition de l'environnement (B6.6.2), contrat de la cible (B4, `Contract`), types |
| `retained`, `escapeOK` (`Escape`) | représentation des résultats et receveurs par des types (Spec 4), rétentions par des parties non listées par la forme de l'O6, rétention par copie, autorités atteintes par plus d'une dérivation non suivie, tous les contrôles du noyau (S1 §63, §64, §65, §73) |
| `Whole`, `whole_run` (`Integrity`) | contenus et types (`ContractUse` = `U`), ressources possédées et parties imbriquées hors des feuilles listées, O6, O7 et autres opérations (instances seulement), actions différées, relation entre états prédits et réels des sorties, toute invocation |
| `dutyRun`, `retAlt`, `noAbandon`, `single` (`Duty`) | identité des ressources, `EndAdmissible` (S1 §74, §75 ; B5), valeurs de taille nulle, stockage possédé sous contenu `Uninit`, types et interfaces des terminateurs, correspondance de formes d'un transfert |
| `ifaceEq`, `compat`, `joinOK`, `eligAt`, `eligDeclOK`, `prefixOK`, `retOnlyOK` (`Iface`) | types et formes des paramètres (codes opaques, Spec 4), composition de l'éligibilité, inclusion et variance (B6.13.2), adaptations autrement que comme appelables, sens des codes de relations, devoirs et attente, effets par des autorités à plus d'une dérivation non suivie, consommations de places atteintes par une autorité extérieure ; listes ordonnées |
| `assocOK`, `tableOK`, `replaceOK` (`Table`) | droit de lecture, validité de l'association jusqu'à l'usage, contrat public, préparation du receveur (vérifiés sur instances par le noyau et `ifaceEq`), génération, identité, `MetaRight`, administration, grant (S1 §76–§78), frontières de B6.14.3 |
| `F1Prem`, `f1_no_reject`, `storage_ended` (`Compose`) | `PendingReject` d'une configuration de B1, cinq composantes de B6.17.5, O7 et ordre des événements, effets sur d'autres issues, toute vivacité |
| `info`, `required` (`Export`) | ordre des événements et tout fait concurrent (B7), publication et handoff de C5, C22, C43, captures tenues hors des places listées, ancres hors de ces places |

### 5.4 Table des identifiants

Numérotation dans l'ordre des modules (ordre des commits) puis des sources. Lot : lot du brief dont relève le module. Le nom complet est `Ern.ControlFlow.B6.<nom>` (`Ern.ControlFlow.B6.W.<nom>` dans les modules de témoins).

| Id | Lot | Module | Sorte | Nom |
|---|---|---|---|---|
| E755 | A | `Resolve` | structure | `BInst` |
| E756 | A | `Resolve` | inductive | `Init` |
| E757 | A | `Resolve` | def | `Init.src` |
| E758 | A | `Resolve` | structure | `Occ` |
| E759 | A | `Resolve` | structure | `Body` |
| E760 | A | `Resolve` | structure | `Site` |
| E761 | A | `Resolve` | def | `referenced` |
| E762 | A | `Resolve` | def | `writtenSrc` |
| E763 | A | `Resolve` | def | `implicitObs` |
| E764 | A | `Resolve` | def | `resolve` |
| E765 | A | `Resolve` | def | `Init.rename` |
| E766 | A | `Resolve` | def | `Site.rename` |
| E767 | A | `Resolve` | def | `Occ.rename` |
| E768 | A | `Resolve` | inductive | `RecvMode` |
| E769 | A | `Resolve` | def | `resolvedOK` |
| E770 | A | `Resolve` | def | `obsCapture` |
| E771 | A | `Resolve` | def | `writeOK` |
| E772 | A | `Resolve` | def | `recvFits` |
| E773 | A | `Resolve` | def | `formOK` |
| E774 | A | `SymPlan` | inductive | `SRef` |
| E775 | A | `SymPlan` | def | `SRef.shift` |
| E776 | A | `SymPlan` | inductive | `EndKind6` |
| E777 | A | `SymPlan` | structure | `RK` |
| E778 | A | `SymPlan` | inductive | `SRole` |
| E779 | A | `SymPlan` | structure | `SStep` |
| E780 | A | `SymPlan` | def | `SStep.shift` |
| E781 | A | `SymPlan` | abbrev | `Tbl` |
| E782 | A | `SymPlan` | def | `SRef.res` |
| E783 | A | `SymPlan` | def | `sinst` |
| E784 | A | `SymPlan` | def | `winst` |
| E785 | A | `SymPlan` | def | `SStep.inst` |
| E786 | A | `SymPlan` | inductive | `HV` |
| E787 | A | `SymPlan` | structure | `AV` |
| E788 | A | `SymPlan` | inductive | `IV` |
| E789 | A | `SymPlan` | structure | `View` |
| E790 | A | `SymPlan` | inductive | `RV` |
| E791 | A | `SymPlan` | inductive | `Stop` |
| E792 | A | `SymPlan` | structure | `STrace` |
| E793 | A | `SymPlan` | def | `STrace.before` |
| E794 | A | `SymPlan` | def | `STrace.madeA` |
| E795 | A | `Literal` | inductive | `LField` |
| E796 | A | `Literal` | structure | `FInfo` |
| E797 | A | `Literal` | def | `LField.replaces` |
| E798 | A | `Literal` | def | `LField.srcOf` |
| E799 | A | `Literal` | def | `litPos` |
| E800 | A | `Literal` | def | `litReleases` |
| E801 | A | `Literal` | def | `litModifies` |
| E802 | A | `Literal` | def | `modRefs` |
| E803 | A | `Literal` | def | `mlook` |
| E804 | A | `Literal` | def | `litEstablish` |
| E805 | A | `Literal` | def | `elabLit6` |
| E806 | A | `Literal` | def | `elabLitInt` |
| E807 | A | `Literal` | abbrev | `BEnv` |
| E808 | A | `Literal` | structure | `Dest` |
| E809 | A | `Literal` | def | `fieldOf` |
| E810 | A | `Literal` | def | `fieldsOf` |
| E811 | A | `Literal` | def | `envPlan` |
| E812 | A | `Literal` | def | `namedPlan` |
| E813 | A | `Literal` | def | `roles` |
| E814 | A | `Literal` | def | `rolesFaithful` |
| E815 | A | `Adapter` | def | `made` |
| E816 | A | `Adapter` | def | `CtxAgree` |
| E817 | A | `Adapter` | def | `ctxOf` |
| E818 | A | `Adapter` | def | `pmade` |
| E819 | A | `Adapter` | inductive | `SRun` |
| E820 | A | `Adapter` | def | `SRef.step` |
| E821 | A | `Adapter` | def | `opRefs` |
| E822 | A | `Adapter` | def | `SStep.refs` |
| E823 | A | `Adapter` | def | `SStep.scoped` |
| E824 | A | `Run` | def | `kmode` |
| E825 | A | `Run` | def | `hview` |
| E826 | A | `Run` | def | `iview` |
| E827 | A | `Run` | def | `view` |
| E828 | A | `Run` | def | `runS` |
| E829 | A | `Run` | def | `strace` |
| E830 | A | `Run` | def | `STrace.verdict` |
| E831 | A | `Run` | def | `stB` |
| E832 | A | `OwnStore` | def | `witValid` |
| E833 | A | `OwnStore` | def | `needs` |
| E834 | A | `OwnStore` | def | `witOK` |
| E835 | A | `OwnStore` | def | `witTrace` |
| E836 | A | `OwnStore` | structure | `OwnSpec` |
| E837 | A | `OwnStore` | def | `STrace.find` |
| E838 | A | `OwnStore` | def | `STrace.after` |
| E839 | A | `OwnStore` | def | `acqOK` |
| E840 | A | `OwnStore` | def | `reqOK` |
| E841 | A | `OwnStore` | def | `effOK` |
| E842 | A | `OwnStore` | def | `storedOnlyAt` |
| E843 | A | `OwnStore` | def | `ownOne` |
| E844 | A | `OwnStore` | def | `ownCheck` |
| E845 | A | `OwnStore` | def | `ownSpecs` |
| E846 | A | `OwnStore` | inductive | `Role6` |
| E847 | A | `OwnStore` | structure | `AStep6` |
| E848 | A | `OwnStore` | def | `AStep6.endsR` |
| E849 | A | `OwnStore` | def | `AStep6.endShape` |
| E850 | A | `OwnStore` | def | `dueOK6` |
| E851 | A | `OwnStore` | def | `acquisitions6` |
| E852 | A | `OwnStore` | def | `desigFrom6` |
| E853 | A | `OwnStore` | def | `desigDisc6` |
| E854 | A | `OwnStore` | def | `liftEnd` |
| E855 | A | `OwnStore` | def | `liftStep` |
| E856 | A | `OwnStore` | def | `role6` |
| E857 | A | `OwnStore` | def | `annot6` |
| E858 | A | `OwnStore` | def | `discipline6` |
| E859 | A | `WBase` | inductive | `SS` |
| E860 | A | `WBase` | def | `ss` |
| E861 | A | `WBase` | def | `opsOf` |
| E862 | A | `WBase` | def | `kopsOf` |
| E863 | A | `WBase` | def | `ck` |
| E864 | A | `WBase` | def | `sw` |
| E865 | A | `WBase` | def | `swapV` |
| E866 | A | `WBase` | def | `lastV` |
| E867 | A | `WBase` | def | `obsF` |
| E868 | A | `WBase` | def | `mutF` |
| E869 | A | `WBase` | def | `moveF` |
| E870 | A | `LitWitnesses` | def | `pre5` |
| E871 | A | `LitWitnesses` | def | `nestP` |
| E872 | A | `LitWitnesses` | def | `bi` |
| E873 | A | `LitWitnesses` | def | `be5` |
| E874 | A | `LitWitnesses` | def | `dl` |
| E875 | A | `LitWitnesses` | def | `named5` |
| E876 | A | `LitWitnesses` | def | `ds5` |
| E877 | A | `LitWitnesses` | def | `site5` |
| E878 | A | `LitWitnesses` | def | `body5` |
| E879 | A | `LitWitnesses` | def | `body5'` |
| E880 | A | `LitWitnesses` | def | `plan5` |
| E881 | A | `LitWitnesses` | def | `site5m` |
| E882 | A | `LitWitnesses` | def | `bodyW` |
| E883 | A | `LitWitnesses` | def | `preAct` |
| E884 | A | `LitWitnesses` | def | `beAct` |
| E885 | A | `LitWitnesses` | def | `siteAct` |
| E886 | A | `LitWitnesses` | def | `bodyAct` |
| E887 | A | `LitWitnesses` | def | `pAct` |
| E888 | A | `LitWitnesses` | def | `twoSources` |
| E889 | A | `LitWitnesses` | def | `fieldOrder` |
| E890 | A | `LitWitnesses` | def | `exchanged` |
| E891 | A | `LitWitnesses` | def | `wrongLeaf` |
| E892 | A | `LitWitnesses` | def | `ordA` |
| E893 | A | `LitWitnesses` | def | `ordB` |
| E894 | A | `LitWitnesses` | def | `ownStore` |
| E895 | A | `LitWitnesses` | def | `rederived` |
| E896 | A | `LitWitnesses` | def | `crossed` |
| E897 | A | `LitWitnesses` | def | `provider` |
| E898 | A | `LitWitnesses` | def | `indep` |
| E899 | A | `LitWitnesses` | def | `selfF` |
| E900 | A | `LitWitnesses` | def | `oneSource` |
| E901 | A | `LitWitnesses` | def | `preParts` |
| E902 | A | `LitWitnesses` | def | `mvF` |
| E903 | A | `LitWitnesses` | def | `bal` |
| E904 | A | `LitWitnesses` | def | `balanced5` |
| E905 | A | `InterruptWitnesses` | def | `wt` |
| E906 | A | `InterruptWitnesses` | def | `preInt` |
| E907 | A | `InterruptWitnesses` | def | `prepare` |
| E908 | A | `InterruptWitnesses` | def | `consume` |
| E909 | A | `InterruptWitnesses` | def | `fsI` |
| E910 | A | `InterruptWitnesses` | def | `fsT` |
| E911 | A | `InterruptWitnesses` | def | `fsS` |
| E912 | B | `Invoke` | def | `recvPMode` |
| E913 | B | `Invoke` | def | `invokeSite` |
| E914 | B | `Invoke` | def | `elabInvoke` |
| E915 | B | `Invoke` | def | `CanInvoke` |
| E916 | B | `InvokeWitnesses` | def | `captured` |
| E917 | B | `InvokeWitnesses` | def | `lent` |
| E918 | B | `InvokeWitnesses` | def | `gobs` |
| E919 | B | `InvokeWitnesses` | def | `overGlobal` |
| E920 | B | `InvokeWitnesses` | def | `invoked` |
| E921 | B | `InvokeWitnesses` | def | `invokedOnValue` |
| E922 | B | `InvokeWitnesses` | def | `parts` |
| E923 | B | `InvokeWitnesses` | def | `consumed` |
| E924 | B | `InvokeWitnesses` | def | `withArgument` |
| E925 | B | `InvokeWitnesses` | def | `partsObserved` |
| E926 | B | `InvokeWitnesses` | def | `chained` |
| E927 | B | `InvokeWitnesses` | def | `chainedObserved` |
| E928 | B | `InvokeWitnesses` | def | `L0` |
| E929 | B | `InvokeWitnesses` | def | `LG` |
| E930 | B | `InvokeWitnesses` | def | `cx` |
| E931 | B | `InvokeWitnesses` | def | `inv` |
| E932 | B | `InvokeWitnesses` | def | `cl` |
| E933 | B | `InvokeWitnesses` | def | `ob` |
| E934 | B | `InvokeWitnesses` | def | `vd` |
| E935 | B | `InvokeWitnesses` | def | `cat` |
| E936 | B | `InvokeWitnesses` | def | `lit'` |
| E937 | B | `InvokeWitnesses` | def | `lit` |
| E938 | B | `InvokeWitnesses` | def | `wr` |
| E939 | B | `InvokeWitnesses` | def | `rd` |
| E940 | B | `InvokeWitnesses` | def | `viewOf` |
| E941 | B | `InvokeWitnesses` | def | `fObs` |
| E942 | B | `InvokeWitnesses` | def | `fMut` |
| E943 | B | `InvokeWitnesses` | def | `preB` |
| E944 | B | `InvokeWitnesses` | def | `envObs` |
| E945 | B | `InvokeWitnesses` | def | `envMut` |
| E946 | B | `InvokeWitnesses` | def | `envD` |
| E947 | B | `InvokeWitnesses` | def | `siteC` |
| E948 | B | `InvokeWitnesses` | def | `bodyR` |
| E949 | B | `InvokeWitnesses` | def | `call0` |
| E950 | B | `InvokeWitnesses` | def | `preC` |
| E951 | B | `InvokeWitnesses` | def | `chIn` |
| E952 | B | `InvokeWitnesses` | def | `chM` |
| E953 | B | `InvokeWitnesses` | def | `chO` |
| E954 | B | `InvokeWitnesses` | def | `env2` |
| E955 | B | `InvokeWitnesses` | def | `mv` |
| E956 | B | `InvokeWitnesses` | def | `a1` |
| E957 | B | `InvokeWitnesses` | def | `a1r` |
| E958 | B | `InvokeWitnesses` | def | `preE` |
| E959 | B | `InvokeWitnesses` | def | `envE` |
| E960 | B | `InvokeWitnesses` | def | `mvE` |
| E961 | B | `InvokeWitnesses` | def | `preW` |
| E962 | B | `InvokeWitnesses` | def | `callArg` |
| E963 | B | `InvokeWitnesses` | def | `w1` |
| E964 | B | `InvokeWitnesses` | def | `preR` |
| E965 | B | `InvokeWitnesses` | def | `resTo` |
| E966 | B | `InvokeWitnesses` | def | `preL` |
| E967 | B | `InvokeWitnesses` | def | `leafView` |
| E968 | B | `InvokeWitnesses` | def | `l1` |
| E969 | B | `InvokeWitnesses` | def | `envS` |
| E970 | B | `InvokeWitnesses` | def | `srcView` |
| E971 | B | `InvokeWitnesses` | def | `nested` |
| E972 | B | `InvokeWitnesses` | def | `envP` |
| E973 | B | `InvokeWitnesses` | def | `dv` |
| E974 | B | `InvokeWitnesses` | def | `partOp` |
| E975 | B | `InvokeWitnesses` | def | `envG` |
| E976 | B | `InvokeWitnesses` | def | `envDG` |
| E977 | B | `InvokeWitnesses` | def | `gInv` |
| E978 | C | `Escape` | inductive | `Prov` |
| E979 | C | `Escape` | inductive | `KeepKind` |
| E980 | C | `Escape` | structure | `Walk` |
| E981 | C | `Escape` | def | `look` |
| E982 | C | `Escape` | def | `under` |
| E983 | C | `Escape` | def | `Walk.provOf` |
| E984 | C | `Escape` | def | `Walk.recv` |
| E985 | C | `Escape` | def | `Walk.keepUnder` |
| E986 | C | `Escape` | def | `Walk.kindOf` |
| E987 | C | `Escape` | def | `Walk.step` |
| E988 | C | `Escape` | def | `retained` |
| E989 | C | `Escape` | def | `escapeOK` |
| E990 | C | `EscapeWitnesses` | def | `maker` |
| E991 | C | `EscapeWitnesses` | def | `selfRef` |
| E992 | C | `EscapeWitnesses` | def | `viewed` |
| E993 | C | `EscapeWitnesses` | def | `consumedWithView` |
| E994 | C | `EscapeWitnesses` | def | `withdrawn` |
| E995 | C | `EscapeWitnesses` | def | `originAfter` |
| E996 | C | `EscapeWitnesses` | def | `ks` |
| E997 | C | `EscapeWitnesses` | def | `au` |
| E998 | C | `EscapeWitnesses` | def | `dOf` |
| E999 | C | `EscapeWitnesses` | def | `initP` |
| E1000 | C | `EscapeWitnesses` | def | `ret` |
| E1001 | C | `EscapeWitnesses` | def | `esc` |
| E1002 | C | `EscapeWitnesses` | def | `storeFields` |
| E1003 | C | `EscapeWitnesses` | def | `transferFields` |
| E1004 | C | `EscapeWitnesses` | def | `callD` |
| E1005 | C | `EscapeWitnesses` | def | `st` |
| E1006 | C | `EscapeWitnesses` | def | `dvo` |
| E1007 | C | `EscapeWitnesses` | def | `viewAt` |
| E1008 | C | `EscapeWitnesses` | def | `preM` |
| E1009 | C | `EscapeWitnesses` | def | `dD` |
| E1010 | C | `EscapeWitnesses` | def | `pIn` |
| E1011 | C | `EscapeWitnesses` | def | `f1` |
| E1012 | C | `EscapeWitnesses` | def | `f2` |
| E1013 | C | `EscapeWitnesses` | def | `f3` |
| E1014 | C | `EscapeWitnesses` | def | `f4` |
| E1015 | C | `EscapeWitnesses` | def | `preV` |
| E1016 | C | `EscapeWitnesses` | def | `fv` |
| E1017 | C | `EscapeWitnesses` | def | `preO` |
| E1018 | C | `EscapeWitnesses` | def | `opsO` |
| E1019 | C | `EscapeWitnesses` | def | `fo` |
| E1020 | C | `EscapeWitnesses` | def | `cu` |
| E1021 | C | `EscapeWitnesses` | def | `it1` |
| E1022 | C | `EscapeWitnesses` | def | `scO` |
| E1023 | C | `EscapeWitnesses` | def | `scM` |
| E1024 | C | `EscapeWitnesses` | def | `sl` |
| E1025 | C | `EscapeWitnesses` | def | `slo` |
| E1026 | C | `EscapeWitnesses` | def | `pinA` |
| E1027 | C | `EscapeWitnesses` | def | `pinU` |
| E1028 | C | `EscapeWitnesses` | def | `d1` |
| E1029 | C | `EscapeWitnesses` | def | `d2` |
| E1030 | C | `EscapeWitnesses` | def | `d3` |
| E1031 | C | `EscapeWitnesses` | def | `preK` |
| E1032 | C | `EscapeWitnesses` | def | `d4` |
| E1033 | C | `EscapeWitnesses` | def | `preI` |
| E1034 | C | `EscapeWitnesses` | def | `fI` |
| E1035 | C | `EscapeWitnesses` | def | `fa` |
| E1036 | C | `EscapeWitnesses` | def | `ob6` |
| E1037 | C | `EscapeWitnesses` | def | `dp` |
| E1038 | C | `EscapeWitnesses` | def | `so` |
| E1039 | C | `EscapeWitnesses` | def | `fd` |
| E1040 | D | `Integrity` | inductive | `WField` |
| E1041 | D | `Integrity` | def | `holdsAt` |
| E1042 | D | `Integrity` | def | `WField.ok` |
| E1043 | D | `Integrity` | def | `Whole` |
| E1044 | D | `Integrity` | def | `WholePres` |
| E1045 | D | `Integrity` | def | `basicOp` |
| E1046 | D | `Duty` | inductive | `DEv` |
| E1047 | D | `Duty` | def | `follow` |
| E1048 | D | `Duty` | def | `DEv.apply` |
| E1049 | D | `Duty` | def | `dutyRun` |
| E1050 | D | `Duty` | def | `dischargedBy` |
| E1051 | D | `Duty` | def | `kopsD` |
| E1052 | D | `Duty` | def | `retAlt` |
| E1053 | D | `Duty` | def | `noAbandon` |
| E1054 | D | `Duty` | def | `single` |
| E1055 | D | `DutyWitnesses` | def | `wh` |
| E1056 | D | `DutyWitnesses` | def | `whAlong` |
| E1057 | D | `DutyWitnesses` | def | `bodyOps` |
| E1058 | D | `DutyWitnesses` | def | `envD1` |
| E1059 | D | `DutyWitnesses` | def | `schD` |
| E1060 | D | `DutyWitnesses` | def | `envDD` |
| E1061 | D | `DutyWitnesses` | def | `nOk` |
| E1062 | D | `DutyWitnesses` | def | `nErr` |
| E1063 | D | `DutyWitnesses` | def | `schW` |
| E1064 | D | `DutyWitnesses` | def | `d2neg` |
| E1065 | D | `DutyWitnesses` | def | `d2pos` |
| E1066 | D | `DutyWitnesses` | def | `d2posE` |
| E1067 | D | `DutyWitnesses` | def | `envD3` |
| E1068 | D | `DutyWitnesses` | def | `d2mv` |
| E1069 | D | `DutyWitnesses` | def | `envF` |
| E1070 | D | `DutyWitnesses` | def | `tN` |
| E1071 | D | `DutyWitnesses` | def | `tE` |
| E1072 | D | `DutyWitnesses` | def | `corrF` |
| E1073 | D | `DutyWitnesses` | def | `evsOf` |
| E1074 | D | `DutyWitnesses` | def | `buildF` |
| E1075 | D | `DutyWitnesses` | def | `recvF` |
| E1076 | D | `DutyWitnesses` | structure | `Term` |
| E1077 | D | `DutyWitnesses` | def | `termOK` |
| E1078 | D | `DutyWitnesses` | def | `dyingF` |
| E1079 | D | `DeferWitnesses` | def | `pMv` |
| E1080 | D | `DeferWitnesses` | def | `pMvOk` |
| E1081 | D | `DeferWitnesses` | def | `pEarly` |
| E1082 | E | `Iface` | inductive | `Eff` |
| E1083 | E | `Iface` | structure | `Iface` |
| E1084 | E | `Iface` | def | `Iface.roles` |
| E1085 | E | `Iface` | def | `Iface.occ` |
| E1086 | E | `Iface` | def | `Iface.wf` |
| E1087 | E | `Iface` | def | `Iface.map` |
| E1088 | E | `Iface` | def | `canon` |
| E1089 | E | `Iface` | def | `ifaceEq` |
| E1090 | E | `Iface` | structure | `Callable` |
| E1091 | E | `Iface` | def | `compat` |
| E1092 | E | `Iface` | def | `joinOK` |
| E1093 | E | `Iface` | structure | `Elig` |
| E1094 | E | `Iface` | def | `eligAt` |
| E1095 | E | `Iface` | def | `eligDeclOK` |
| E1096 | E | `Iface` | def | `eligLocal` |
| E1097 | E | `Iface` | def | `effOf` |
| E1098 | E | `Iface` | def | `prefixEffects` |
| E1099 | E | `Iface` | def | `effsOf` |
| E1100 | E | `Iface` | def | `allowed` |
| E1101 | E | `Iface` | def | `prefixOK` |
| E1102 | E | `Iface` | def | `returns` |
| E1103 | E | `Iface` | def | `retOnlyOK` |
| E1104 | E | `Table` | structure | `Entry` |
| E1105 | E | `Table` | def | `assocOK` |
| E1106 | E | `Table` | def | `tableOK` |
| E1107 | E | `Table` | def | `replaceOK` |
| E1108 | E | `Table` | def | `select` |
| E1109 | E | `IfaceWitnesses` | def | `chk` |
| E1110 | E | `IfaceWitnesses` | def | `ifR` |
| E1111 | E | `IfaceWitnesses` | def | `ren` |
| E1112 | E | `IfaceWitnesses` | def | `fused` |
| E1113 | E | `IfaceWitnesses` | def | `ifN` |
| E1114 | E | `IfaceWitnesses` | def | `ifT` |
| E1115 | E | `IfaceWitnesses` | def | `preE3` |
| E1116 | E | `IfaceWitnesses` | def | `opM` |
| E1117 | E | `IfaceWitnesses` | def | `tgt` |
| E1118 | E | `IfaceWitnesses` | def | `dvg` |
| E1119 | E | `IfaceWitnesses` | def | `ifRO` |
| E1120 | E | `IfaceWitnesses` | def | `ifRW` |
| E1121 | E | `IfaceWitnesses` | def | `ifW` |
| E1122 | E | `IfaceWitnesses` | def | `ifSF` |
| E1123 | E | `IfaceWitnesses` | def | `ifSI` |
| E1124 | E | `IfaceWitnesses` | def | `ifRq` |
| E1125 | E | `IfaceWitnesses` | def | `ifCv` |
| E1126 | E | `IfaceWitnesses` | def | `preR3` |
| E1127 | E | `IfaceWitnesses` | def | `planR3` |
| E1128 | E | `IfaceWitnesses` | def | `tT` |
| E1129 | E | `IfaceWitnesses` | def | `eA` |
| E1130 | E | `IfaceWitnesses` | def | `eB` |
| E1131 | E | `IfaceWitnesses` | def | `codeB` |
| E1132 | E | `IfaceWitnesses` | def | `stateB` |
| E1133 | E | `IfaceWitnesses` | def | `tOK` |
| E1134 | E | `IfaceWitnesses` | def | `tBad` |
| E1135 | E | `IfaceWitnesses` | def | `tb` |
| E1136 | E | `IfaceWitnesses` | def | `arB` |
| E1137 | F | `Compose` | inductive | `Ev` |
| E1138 | F | `Compose` | inductive | `Raw` |
| E1139 | F | `Compose` | structure | `F1Prem` |
| E1140 | F | `Compose` | def | `isRead` |
| E1141 | F | `Compose` | def | `StorageEnded` |
| E1142 | F | `Compose` | def | `DeadPres` |
| E1143 | F | `ComposeWitnesses` | def | `kOf` |
| E1144 | F | `ComposeWitnesses` | def | `kp` |
| E1145 | F | `ComposeWitnesses` | def | `fin` |
| E1146 | F | `ComposeWitnesses` | def | `evOps` |
| E1147 | F | `ComposeWitnesses` | def | `nreq` |
| E1148 | F | `ComposeWitnesses` | def | `evsX` |
| E1149 | F | `ComposeWitnesses` | def | `osX` |
| E1150 | F | `ComposeWitnesses` | def | `bad` |
| E1151 | F | `ComposeWitnesses` | def | `uF` |
| E1152 | F | `ComposeWitnesses` | def | `evsU` |
| E1153 | F | `ComposeWitnesses` | def | `fullD` |
| E1154 | F | `ComposeWitnesses` | def | `p6` |
| E1155 | F | `ComposeWitnesses` | def | `U4` |
| E1156 | F | `ComposeWitnesses` | def | `afterBody` |
| E1157 | F | `Export` | structure | `Info` |
| E1158 | F | `Export` | def | `capturesOf` |
| E1159 | F | `Export` | def | `info` |
| E1160 | F | `Export` | def | `required` |
| E1161 | F | `ExportWitnesses` | def | `infoAt` |
| E1162 | F | `ExportWitnesses` | def | `invM` |
| E1163 | F | `ExportWitnesses` | def | `envMutO` |
| E1164 | F | `ExportWitnesses` | def | `preDJ` |
| E1165 | F | `ExportWitnesses` | def | `dj` |
| E1166 | F | `ExportWitnesses` | def | `dj2` |
| E1167 | F | `ExportWitnesses` | def | `invA` |
| E1168 | F | `ExportWitnesses` | def | `KX` |
| E1169 | F | `ExportWitnesses` | abbrev | `kX` |

### 5.5 Signatures élaborées

Imprimées par `PrettyPrinter.ppSignature` (outil hors dépôt `sigs.lean`), exécuté sur `f0c41c99` puis relancé sur la tête `ddef2a9d` : sorties identiques octet pour octet, avec les constructeurs des types inductifs et des structures ; tous les paramètres et instances sont visibles. Noms abrégés comme indiqué en tête.

#### `Resolve`

```lean
-- E755
B6.BInst : Type
  | B6.BInst.mk (decl act : Nat) : B6.BInst
-- E756
B6.Init : Type
  | B6.Init.copy (b : B6.BInst) : B6.Init
  | B6.Init.move (b : B6.BInst) : B6.Init
  | B6.Init.obs (b : B6.BInst) : B6.Init
  | B6.Init.mut (b : B6.BInst) : B6.Init
  | B6.Init.nested (p : Nat) : B6.Init
-- E757
B6.Init.src : B6.Init → Option B6.BInst
-- E758
B6.Occ : Type
  | B6.Occ.mk (b : B6.BInst) (write : Bool) : B6.Occ
-- E759
B6.Body : Type
  | B6.Body.mk (occs : List B6.Occ) (exprs : List Nat) :
  B6.Body
-- E760
B6.Site : Type
  | B6.Site.mk (written : List B6.Init)
  (scope : List B6.BInst) : B6.Site
-- E761
B6.referenced (occs : List B6.Occ) (b : B6.BInst) :
  Bool
-- E762
B6.writtenSrc (s : B6.Site) (b : B6.BInst) : Bool
-- E763
B6.implicitObs (s : B6.Site) (occs : List B6.Occ) :
  List B6.BInst
-- E764
B6.resolve (s : B6.Site) (occs : List B6.Occ) :
  List B6.Init
-- E765
B6.Init.rename (σ : B6.BInst → B6.BInst) :
  B6.Init → B6.Init
-- E766
B6.Site.rename (σ : B6.BInst → B6.BInst)
  (s : B6.Site) : B6.Site
-- E767
B6.Occ.rename (σ : B6.BInst → B6.BInst)
  (o : B6.Occ) : B6.Occ
-- E768
B6.RecvMode : Type
  | B6.RecvMode.observe : B6.RecvMode
  | B6.RecvMode.modify : B6.RecvMode
  | B6.RecvMode.moveValue : B6.RecvMode
-- E769
B6.resolvedOK (s : B6.Site) (occs : List B6.Occ) :
  Bool
-- E770
B6.obsCapture (schema : List B6.Init)
  (b : B6.BInst) : Bool
-- E771
B6.writeOK (schema : List B6.Init)
  (occs : List B6.Occ) : Bool
-- E772
B6.recvFits (r : B6.RecvMode) (occs : List B6.Occ) :
  Bool
-- E773
B6.formOK (s : B6.Site) (b : B6.Body)
  (r : B6.RecvMode) : Bool
```

#### `SymPlan`

```lean
-- E774
B6.SRef : Type
  | B6.SRef.abs (n : Nat) : B6.SRef
  | B6.SRef.auth (k i : Nat) : B6.SRef
  | B6.SRef.place (k i : Nat) : B6.SRef
-- E775
B6.SRef.shift (o : Nat) : B6.SRef → B6.SRef
-- E776
B6.EndKind6 : Type
  | B6.EndKind6.replace : B6.EndKind6
  | B6.EndKind6.yield : B6.EndKind6
  | B6.EndKind6.withdraw : B6.EndKind6
  | B6.EndKind6.store : B6.EndKind6
-- E777
B6.RK : Type
  | B6.RK.mk (proto act occ : Nat) : B6.RK
-- E778
B6.SRole : Type
  | B6.SRole.acquire (k : B6.RK) : B6.SRole
  | B6.SRole.ownEnd (k : B6.RK) (e : B6.EndKind6) :
  B6.SRole
  | B6.SRole.deliver : B6.SRole
  | B6.SRole.other : B6.SRole
-- E779
B6.SStep : Type
  | B6.SStep.mk (op : B4.KOp B6.SRef)
  (role : B6.SRole) (wit : List (B4.AWit B6.SRef)) :
  B6.SStep
-- E780
B6.SStep.shift (o : Nat) (x : B6.SStep) : B6.SStep
-- E781
B6.Tbl : Type
-- E782
B6.SRef.res (t : B6.Tbl) : B6.SRef → Option Nat
-- E783
B6.sinst (f : B6.SRef → Option Nat) :
  B4.KOp B6.SRef → Option (B4.KOp Nat)
-- E784
B6.winst (f : B6.SRef → Option Nat)
  (w : B4.AWit B6.SRef) : Option (B4.AWit Nat)
-- E785
B6.SStep.inst (t : B6.Tbl) (x : B6.SStep) :
  Option (B4.PStep Nat)
-- E786
B6.HV : Type
  | B6.HV.frame (f : Nat) : B6.HV
  | B6.HV.place (p : Nat) : B6.HV
-- E787
B6.AV : Type
  | B6.AV.mk (active : Bool) (holder : B6.HV)
  (mode : B4.KMode) (origin : Option Nat) (fp : List Nat) : B6.AV
-- E788
B6.IV : Type
  | B6.IV.uninit : B6.IV
  | B6.IV.init : B6.IV
  | B6.IV.moved : B6.IV
-- E789
B6.View : Type
  | B6.View.mk (top : Nat) (frames : List Nat) (auths : List B6.AV)
  (inits : List B6.IV) (anchors fps : List (List Nat)) : B6.View
-- E790
B6.RV : Type
  | B6.RV.reject : B6.RV
  | B6.RV.fail : B6.RV
-- E791
B6.Stop : Type
  | B6.Stop.done : B6.Stop
  | B6.Stop.refused (st : B4.PStep Nat)
  (role : B6.SRole) (v : B6.RV) : B6.Stop
  | B6.Stop.unresolved (x : B6.SStep) : B6.Stop
-- E792
B6.STrace : Type
  | B6.STrace.mk (v0 : B6.View)
  (steps : List (B4.PStep Nat × B6.SRole × B6.View))
  (stop : B6.Stop) : B6.STrace
-- E793
B6.STrace.before (t : B6.STrace) (i : Nat) : B6.View
-- E794
B6.STrace.madeA (t : B6.STrace) (i : Nat) : List Nat
```

#### `Literal`

```lean
-- E795
B6.LField : Type
  | B6.LField.copy (src : B6.SRef) (fp : List B6.SRef)
  (dr : B6.SRef) (dl : List B6.SRef) : B6.LField
  | B6.LField.move (src : B6.SRef)
  (rt fp : List B6.SRef) (pl dst dr : B6.SRef)
  (dl : List B6.SRef) : B6.LField
  | B6.LField.obs (src : B6.SRef) (rt fp : List B6.SRef)
  (leaf dr : B6.SRef) : B6.LField
  | B6.LField.mut (src : B6.SRef) (rt fp : List B6.SRef)
  (leaf dr : B6.SRef) : B6.LField
  | B6.LField.nested (plan : List B6.SStep) : B6.LField
-- E796
B6.FInfo : Type
  | B6.FInfo.mk (idx : Nat) (f : B6.LField)
  (resv : B6.SRef) : B6.FInfo
-- E797
B6.LField.replaces : B6.LField → Bool
-- E798
B6.LField.srcOf :
  B6.LField →
    B6.SRef × List B6.SRef × List B6.SRef
-- E799
B6.litPos (pi act : Nat) :
  Nat →
    Nat →
      List B6.LField → List B6.SStep × List B6.FInfo
-- E800
B6.litReleases (pi act : Nat) (is : List B6.FInfo) :
  List B6.SStep
-- E801
B6.litModifies (is : List B6.FInfo) : List B6.SStep
-- E802
B6.modRefs (k4 : Nat) :
  Nat → List B6.FInfo → List (Nat × B6.SRef)
-- E803
B6.mlook (j : Nat) : List (Nat × B6.SRef) → B6.SRef
-- E804
B6.litEstablish (pi act : Nat) (ms : List (Nat × B6.SRef))
  (is : List B6.FInfo) : List B6.SStep
-- E805
B6.elabLit6 (pi act o : Nat) (fs : List B6.LField) :
  List B6.SStep
-- E806
B6.elabLitInt (pi act o : Nat) (fs : List B6.LField) (j m : Nat) :
  List B6.SStep
-- E807
B6.BEnv : Type
-- E808
B6.Dest : Type
  | B6.Dest.mk (place : B6.SRef) (leaves : List B6.SRef)
  (dr : B6.SRef) : B6.Dest
-- E809
B6.fieldOf (be : B6.BEnv)
  (prods : Nat → List B6.SStep) (i : B6.Init)
  (d : B6.Dest) : Option B6.LField
-- E810
B6.fieldsOf (be : B6.BEnv)
  (prods : Nat → List B6.SStep) :
  List B6.Init →
    List B6.Dest → Option (List B6.LField)
-- E811
B6.envPlan (pi act o : Nat) (be : B6.BEnv)
  (prods : Nat → List B6.SStep) (s : B6.Site)
  (b : B6.Body) (ds : List B6.Dest) :
  Option (List B6.SStep)
-- E812
B6.namedPlan (pi act o : Nat) (be : B6.BEnv)
  (prods : Nat → List B6.SStep) (fields : List B6.Init)
  (ds : List B6.Dest) : Option (List B6.SStep)
-- E813
B6.roles (p : List B6.SStep) : List B6.SRole
-- E814
B6.rolesFaithful (pi act o : Nat) (fs : List B6.LField)
  (p : List B6.SStep) : Bool
```

#### `Adapter`

```lean
-- E815
B6.made (s s' : Access.S3) : List Nat × List Nat
-- E816
B6.CtxAgree (c : B4.Ctx) (s : Access.S3) : Prop
-- E817
B6.ctxOf (s : Access.S3) : B4.Ctx
-- E818
B6.pmade (c : B4.Ctx) (o : B4.KOp Nat) :
  List Nat × List Nat
-- E819
B6.SRun (k : Access.K) :
  B6.Tbl →
    Access.S3 →
      List B6.SStep → B6.Tbl → Access.S3 → Prop
  | B6.SRun.nil {k : Access.K} (t : B6.Tbl)
  (s : Access.S3) : B6.SRun k t s [] t s
  | B6.SRun.cons {k : Access.K} {t t' : B6.Tbl}
  {s s' s'' : Access.S3} {x : B6.SStep}
  {xs : List B6.SStep} (st : B4.PStep Nat)
  (hi : B6.SStep.inst t x = some st)
  (hs :
    Access.KernelOp.Step k (B5.kop st.op) s
      (Access.Outcome3.ok s'))
  (hr : B6.SRun k (t ++ [B6.made s s']) s' xs t' s'') :
  B6.SRun k t s (x :: xs) t' s''
-- E820
B6.SRef.step : B6.SRef → Option Nat
-- E821
B6.opRefs :
  B4.KOp B6.SRef → List B6.SRef
-- E822
B6.SStep.refs (x : B6.SStep) : List B6.SRef
-- E823
B6.SStep.scoped (n : Nat) (x : B6.SStep) : Prop
```

#### `Run`

```lean
-- E824
B6.kmode : Access.Mode → B4.KMode
-- E825
B6.hview : Access.Holder → B6.HV
-- E826
B6.iview : Access.InitSt → B6.IV
-- E827
B6.view (s : Access.S3) : B6.View
-- E828
B6.runS (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (t : B6.Tbl) (L : Arena.LState) :
  List B6.SStep →
    List (B4.PStep Nat × B6.SRole × B6.View) ×
      B6.Stop × B6.Tbl × Arena.LState
-- E829
B6.strace (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (L : Arena.LState) (p : List B6.SStep) : B6.STrace
-- E830
B6.STrace.verdict (t : B6.STrace) : Nat × B6.Stop
-- E831
B6.stB (pre : List Corpus.Op) (p : List B6.SStep) :
  Option B6.STrace
```

#### `OwnStore`

```lean
-- E832
B6.witValid (v : B6.View) (w : B4.AWit Nat) : Bool
-- E833
B6.needs (v : B6.View) :
  B4.KOp Nat → Option (List (Option Nat × B4.KMode × List Nat))
-- E834
B6.witOK (v : B6.View) (x : B4.PStep Nat) : Bool
-- E835
B6.witTrace (t : B6.STrace) : Bool
-- E836
B6.OwnSpec : Type
  | B6.OwnSpec.mk (key : B6.RK) (leaf : Nat) :
  B6.OwnSpec
-- E837
B6.STrace.find (t : B6.STrace) (r : B6.SRole) :
  Option Nat
-- E838
B6.STrace.after (t : B6.STrace) (i : Nat) : B6.View
-- E839
B6.acqOK (t : B6.STrace) (i a f : Nat) : Bool
-- E840
B6.reqOK (sp : B6.OwnSpec) (v : B6.View)
  (st : B4.PStep Nat) (a f : Nat) : Bool
-- E841
B6.effOK (sp : B6.OwnSpec) (v : B6.View) (a : Nat) :
  Bool
-- E842
B6.storedOnlyAt (t : B6.STrace) (a : Nat) (j : Option Nat) : Bool
-- E843
B6.ownOne (t : B6.STrace) (sp : B6.OwnSpec) : Bool
-- E844
B6.ownCheck (specs : List B6.OwnSpec)
  (t : B6.STrace) : Bool
-- E845
B6.ownSpecs (pi act : Nat) (fs : List B6.LField) :
  Option (List B6.OwnSpec)
-- E846
B6.Role6 : Type
  | B6.Role6.acquire (r : B5.RKey) : B6.Role6
  | B6.Role6.ownEnd (r : B5.RKey) (e : B6.EndKind6) :
  B6.Role6
  | B6.Role6.other : B6.Role6
-- E847
B6.AStep6 : Type
  | B6.AStep6.mk (st : B4.PStep Nat) (role : B6.Role6) :
  B6.AStep6
-- E848
B6.AStep6.endsR (r : B5.RKey) (x : B6.AStep6) : Bool
-- E849
B6.AStep6.endShape (r : B5.RKey) (x : B6.AStep6) :
  Bool
-- E850
B6.dueOK6 (r : B5.RKey) :
  Nat → List B6.AStep6 → Bool
-- E851
B6.acquisitions6 : List B6.AStep6 → List B5.RKey
-- E852
B6.desigFrom6 : List B6.AStep6 → Bool
-- E853
B6.desigDisc6 (p : List B6.AStep6) : Bool
-- E854
B6.liftEnd : B5.EndKind → B6.EndKind6
-- E855
B6.liftStep (x : B5.AStep) : B6.AStep6
-- E856
B6.role6 (acq : List (B6.RK × Nat)) (made : List Nat) :
  B6.SRole → Option (B6.Role6 × List (B6.RK × Nat))
-- E857
B6.annot6 (t : B6.STrace) : Option (List B6.AStep6)
-- E858
B6.discipline6 (t : B6.STrace) : Bool
```

#### `WBase`

```lean
-- E859
B6.W.SS : Type
  | B6.W.SS.done : B6.W.SS
  | B6.W.SS.refused (o : B4.KOp Nat) (v : B6.RV) :
  B6.W.SS
  | B6.W.SS.unresolved : B6.W.SS
-- E860
B6.W.ss : B6.Stop → B6.W.SS
-- E861
B6.W.opsOf (t : B6.STrace) : List Corpus.Op
-- E862
B6.W.kopsOf (t : B6.STrace) : List (B4.KOp Nat)
-- E863
B6.W.ck (pre : List Corpus.Op) (p : List B6.SStep)
  (specs : List B6.OwnSpec) :
  Option (Nat × B6.W.SS × Bool × Bool × Bool)
-- E864
B6.W.sw (a b n : Nat) : Nat
-- E865
B6.W.swapV (a b : Nat) (v : B6.View) : B6.View
-- E866
B6.W.lastV (t : B6.STrace) : B6.View
-- E867
B6.W.obsF (s l dr : Nat) : B6.LField
-- E868
B6.W.mutF (s l dr : Nat) : B6.LField
-- E869
B6.W.moveF (s l dr : Nat) : B6.LField
```

#### `LitWitnesses`

```lean
-- E870
B6.W.pre5 : List Corpus.Op
-- E871
B6.W.nestP : List B6.SStep
-- E872
B6.W.bi (n : Nat) : B6.BInst
-- E873
B6.W.be5 : B6.BEnv
-- E874
B6.W.dl (n : Nat) : B6.Dest
-- E875
B6.W.named5 : List B6.Init
-- E876
B6.W.ds5 : List B6.Dest
-- E877
B6.W.site5 : B6.Site
-- E878
B6.W.body5 : B6.Body
-- E879
B6.W.body5' : B6.Body
-- E880
B6.W.plan5 : Option (List B6.SStep)
-- E881
B6.W.site5m : B6.Site
-- E882
B6.W.bodyW : B6.Body
-- E883
B6.W.preAct : List Corpus.Op
-- E884
B6.W.beAct (a : Nat) : B6.BEnv
-- E885
B6.W.siteAct (a : Nat) : B6.Site
-- E886
B6.W.bodyAct (a : Nat) : B6.Body
-- E887
B6.W.pAct : List B6.SStep
-- E888
B6.W.twoSources : List Corpus.Op
-- E889
B6.W.fieldOrder : List Corpus.Op
-- E890
B6.W.exchanged : List Corpus.Op
-- E891
B6.W.wrongLeaf : List Corpus.Op
-- E892
B6.W.ordA : List B6.LField
-- E893
B6.W.ordB : List B6.LField
-- E894
B6.W.ownStore : List Corpus.Op
-- E895
B6.W.rederived : List Corpus.Op
-- E896
B6.W.crossed : List B6.SStep
-- E897
B6.W.provider : List B6.SStep
-- E898
B6.W.indep : List B6.LField
-- E899
B6.W.selfF : B6.LField
-- E900
B6.W.oneSource : List Corpus.Op
-- E901
B6.W.preParts : List Corpus.Op
-- E902
B6.W.mvF (s d : Nat) : B6.LField
-- E903
B6.W.bal : List B6.SStep
-- E904
B6.W.balanced5 (k : Nat) : List (B4.PStep Nat)
```

#### `InterruptWitnesses`

```lean
-- E905
B6.W.wt (a : B6.SRef) (m : B4.KMode)
  (fp : List B6.SRef) : B4.AWit B6.SRef
-- E906
B6.W.preInt : List Corpus.Op
-- E907
B6.W.prepare : List B6.SStep
-- E908
B6.W.consume : List B6.SStep
-- E909
B6.W.fsI : List B6.LField
-- E910
B6.W.fsT : List B6.LField
-- E911
B6.W.fsS : List B6.LField
```

#### `Invoke`

```lean
-- E912
B6.recvPMode : B6.RecvMode → B4.PMode
-- E913
B6.invokeSite (r : B6.RecvMode) (env : B4.Desig)
  (args : List B4.Operand) (impl : List B4.Impl)
  (dest : Option B4.Desig) : B4.Site
-- E914
B6.elabInvoke (n : Nat) (e : B4.Env) (c : B4.Ctx)
  (r : B6.RecvMode) (env : B4.Desig)
  (args : List B4.Operand) (impl : List B4.Impl)
  (dest : Option B4.Desig) (callee : B4.Callee) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E915
B6.CanInvoke (s : B6.Site) (b : B6.Body)
  (r : B6.RecvMode)
  (plan : Option (List (B4.PStep Nat) × B4.Ctx)) : Bool
```

#### `InvokeWitnesses`

```lean
-- E916
B6.W.captured : List Corpus.Op
-- E917
B6.W.lent : List Corpus.Op
-- E918
B6.W.gobs (os : List Corpus.Op) : B4.Obs
-- E919
B6.W.overGlobal : List Corpus.Op
-- E920
B6.W.invoked : List Corpus.Op
-- E921
B6.W.invokedOnValue : List Corpus.Op
-- E922
B6.W.parts : List Corpus.Op
-- E923
B6.W.consumed : List Corpus.Op
-- E924
B6.W.withArgument : List Corpus.Op
-- E925
B6.W.partsObserved : List Corpus.Op
-- E926
B6.W.chained : List Corpus.Op
-- E927
B6.W.chainedObserved : List Corpus.Op
-- E928
B6.W.L0 : Arena.LState
-- E929
B6.W.LG : Arena.LState
-- E930
B6.W.cx (L : Arena.LState) (os : List Corpus.Op) :
  Option B4.Ctx
-- E931
B6.W.inv (L : Arena.LState) (pre : List Corpus.Op)
  (r : B6.RecvMode) (env : B4.Desig)
  (args : List B4.Operand) (impl : List B4.Impl)
  (dest : Option B4.Desig)
  (sig : List (B4.PMode × List (Option Nat × Nat))) (locs : List (Option Nat × Nat))
  (body : List B4.Item)
  (res : Option (B4.Ref × B4.Ref)) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E932
B6.W.cl (L : Arena.LState) (pre : List Corpus.Op)
  (ops : List B4.Operand) (impl : List B4.Impl)
  (sig : List (B4.PMode × List (Option Nat × Nat)))
  (body : List B4.Item) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E933
B6.W.ob (L : Arena.LState) (pre : List Corpus.Op)
  (p : Option (List (B4.PStep Nat) × B4.Ctx)) :
  Option (List (B4.KOp Nat) × B4.Obs)
-- E934
B6.W.vd (L : Arena.LState) (pre : List Corpus.Op)
  (p : Option (List (B4.PStep Nat) × B4.Ctx)) :
  Option B4.Obs
-- E935
B6.W.cat (pre : List Corpus.Op)
  (p : Option (List (B4.PStep Nat) × B4.Ctx)) : List Corpus.Op
-- E936
B6.W.lit' (L : Arena.LState) (pre : List Corpus.Op)
  (p : List B6.SStep) : List Corpus.Op
-- E937
B6.W.lit (pre : List Corpus.Op) (p : List B6.SStep) :
  List Corpus.Op
-- E938
B6.W.wr (a : B4.Ref) (fp : List B4.Ref) :
  B4.Item
-- E939
B6.W.rd (a : B4.Ref) (fp : List B4.Ref) :
  B4.Item
-- E940
B6.W.viewOf (a : B4.Ref) (fp : List B4.Ref) :
  List B4.Item
-- E941
B6.W.fObs : B6.LField
-- E942
B6.W.fMut : B6.LField
-- E943
B6.W.preB : List Corpus.Op
-- E944
B6.W.envObs : List Corpus.Op
-- E945
B6.W.envMut : List Corpus.Op
-- E946
B6.W.envD : B4.Desig
-- E947
B6.W.siteC (i : B6.Init) : B6.Site
-- E948
B6.W.bodyR (w : Bool) : B6.Body
-- E949
B6.W.call0 (L : Arena.LState) (pre : List Corpus.Op)
  (r : B6.RecvMode) (env : B4.Desig)
  (body : List B4.Item) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E950
B6.W.preC : List Corpus.Op
-- E951
B6.W.chIn : List Corpus.Op
-- E952
B6.W.chM : List Corpus.Op
-- E953
B6.W.chO : List Corpus.Op
-- E954
B6.W.env2 : B4.Desig
-- E955
B6.W.mv (L : Arena.LState) (pre : List Corpus.Op)
  (env : B4.Desig) (dest : Option B4.Desig)
  (locs : List (Option Nat × Nat)) (body : List B4.Item)
  (res : Option (B4.Ref × B4.Ref)) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E956
B6.W.a1 : List Corpus.Op
-- E957
B6.W.a1r : List Corpus.Op
-- E958
B6.W.preE : List Corpus.Op
-- E959
B6.W.envE : List Corpus.Op
-- E960
B6.W.mvE : Option (List (B4.PStep Nat) × B4.Ctx)
-- E961
B6.W.preW : List Corpus.Op
-- E962
B6.W.callArg (pre : List Corpus.Op) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E963
B6.W.w1 : List Corpus.Op
-- E964
B6.W.preR : List Corpus.Op
-- E965
B6.W.resTo (pre : List Corpus.Op) (d dr : Nat) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E966
B6.W.preL : List Corpus.Op
-- E967
B6.W.leafView (pre : List Corpus.Op) (d dr : Nat) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E968
B6.W.l1 : List Corpus.Op
-- E969
B6.W.envS : List Corpus.Op
-- E970
B6.W.srcView (pre : List Corpus.Op) (d dr : Nat) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E971
B6.W.nested (cap : Nat) (src : B4.Ref) : B4.Item
-- E972
B6.W.envP : List Corpus.Op
-- E973
B6.W.dv (cap : Nat) (m : B4.PMode) : B4.Operand
-- E974
B6.W.partOp (e rt : Nat) (m : B4.PMode) (fp : List Nat) :
  B4.Operand
-- E975
B6.W.envG : List Corpus.Op
-- E976
B6.W.envDG : B4.Desig
-- E977
B6.W.gInv (pre : List Corpus.Op) :
  Option (List (B4.PStep Nat) × B4.Ctx)
```

#### `Escape`

```lean
-- E978
B6.Prov : Type
  | B6.Prov.param (i : Nat) : B6.Prov
  | B6.Prov.capture (a : Nat) : B6.Prov
-- E979
B6.KeepKind : Type
  | B6.KeepKind.result : B6.KeepKind
  | B6.KeepKind.receiver : B6.KeepKind
  | B6.KeepKind.other : B6.KeepKind
  | B6.KeepKind.dep : B6.KeepKind
-- E980
B6.Walk : Type
  | B6.Walk.mk (c : B4.Ctx)
  (prov : List (Nat × B6.Prov)) (region : List (Nat × List Nat)) (ps : List Nat)
  (ls : List (Option Nat × Nat)) (p0 : Option Nat) (stores : List (Nat × B6.Prov))
  (keeps : List (B6.KeepKind × B6.Prov)) (inv : Bool) :
  B6.Walk
-- E981
B6.look {β : Type} (k : Nat) : List (Nat × β) → Option β
-- E982
B6.under (ls : List (Option Nat × Nat)) (p0 p q : Nat) : Nat → Bool
-- E983
B6.Walk.provOf (w : B6.Walk) (c0 : B4.Ctx)
  (a : Nat) : Option B6.Prov
-- E984
B6.Walk.recv (w : B6.Walk) : List Nat
-- E985
B6.Walk.keepUnder (w : B6.Walk) (k : B6.KeepKind)
  (p : Nat) : List (B6.KeepKind × B6.Prov)
-- E986
B6.Walk.kindOf (w : B6.Walk) (q : Nat) : B6.KeepKind
-- E987
B6.Walk.step (c0 : B4.Ctx) (w : B6.Walk)
  (s : B4.PStep Nat) : B6.Walk
-- E988
B6.retained (inv : Bool) (c0 : B4.Ctx)
  (plan : List (B4.PStep Nat)) :
  List (B6.KeepKind × B6.Prov)
-- E989
B6.escapeOK (decl : List (B6.KeepKind × B6.Prov))
  (inv : Bool) (c0 : B4.Ctx) (plan : List (B4.PStep Nat)) : Bool
```

#### `EscapeWitnesses`

```lean
-- E990
B6.W.maker : List Corpus.Op
-- E991
B6.W.selfRef : List Corpus.Op
-- E992
B6.W.viewed : List Corpus.Op
-- E993
B6.W.consumedWithView : List Corpus.Op
-- E994
B6.W.withdrawn : List Corpus.Op
-- E995
B6.W.originAfter (os : List Corpus.Op) (a : Nat) : Option (Nat × Bool)
-- E996
B6.W.ks (os : List Corpus.Op) : Option Access.S3
-- E997
B6.W.au (os : List Corpus.Op) (a : Nat) :
  Option Access.Authority
-- E998
B6.W.dOf (os : List Corpus.Op) (p : Nat) : Option (List Nat)
-- E999
B6.W.initP
  (p : Option (List (B4.PStep Nat) × B4.Ctx)) : List Corpus.Op
-- E1000
B6.W.ret (iv : Bool) (L : Arena.LState) (pre : List Corpus.Op)
  (p : Option (List (B4.PStep Nat) × B4.Ctx)) :
  Option (List (B6.KeepKind × B6.Prov))
-- E1001
B6.W.esc (decl : List (B6.KeepKind × B6.Prov))
  (iv : Bool) (L : Arena.LState) (pre : List Corpus.Op)
  (p : Option (List (B4.PStep Nat) × B4.Ctx)) : Option Bool
-- E1002
B6.W.storeFields (s : Access.S3) (a p : Nat) : List Bool
-- E1003
B6.W.transferFields (s : Access.S3) (src dst : Nat) : List Bool
-- E1004
B6.W.callD (L : Arena.LState) (pre : List Corpus.Op)
  (ops : List B4.Operand) (dest : Option B4.Desig)
  (sig : List (B4.PMode × List (Option Nat × Nat))) (locs : List (Option Nat × Nat))
  (body : List B4.Item)
  (res : Option (B4.Ref × B4.Ref)) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E1005
B6.W.st (a p : B4.Ref) (fp : List B4.Ref) :
  B4.Item
-- E1006
B6.W.dvo (a : B4.Ref) (fp : List B4.Ref)
  (m : B4.KMode) : B4.Item
-- E1007
B6.W.viewAt (a : B4.Ref) (fp : List B4.Ref)
  (j : Nat) : List B4.Item
-- E1008
B6.W.preM : List Corpus.Op
-- E1009
B6.W.dD : B4.Desig
-- E1010
B6.W.pIn : B4.Operand
-- E1011
B6.W.f1 : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1012
B6.W.f2 : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1013
B6.W.f3 : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1014
B6.W.f4 : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1015
B6.W.preV : List Corpus.Op
-- E1016
B6.W.fv : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1017
B6.W.preO : List Corpus.Op
-- E1018
B6.W.opsO : List B4.Operand
-- E1019
B6.W.fo : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1020
B6.W.cu : List Corpus.Op
-- E1021
B6.W.it1 : List Corpus.Op
-- E1022
B6.W.scO : List Corpus.Op
-- E1023
B6.W.scM : List Corpus.Op
-- E1024
B6.W.sl : List Corpus.Op
-- E1025
B6.W.slo : List Corpus.Op
-- E1026
B6.W.pinA : List Corpus.Op
-- E1027
B6.W.pinU : List Corpus.Op
-- E1028
B6.W.d1 : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1029
B6.W.d2 : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1030
B6.W.d3 : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1031
B6.W.preK : List Corpus.Op
-- E1032
B6.W.d4 : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1033
B6.W.preI : List Corpus.Op
-- E1034
B6.W.fI (pre : List Corpus.Op) :
  Option (List (B4.PStep Nat) × B4.Ctx)
-- E1035
B6.W.fa : List Corpus.Op
-- E1036
B6.W.ob6 : List Corpus.Op
-- E1037
B6.W.dp : List Corpus.Op
-- E1038
B6.W.so : List Corpus.Op
-- E1039
B6.W.fd : Option (List (B4.PStep Nat) × B4.Ctx)
```

#### `Integrity`

```lean
-- E1040
B6.WField : Type
  | B6.WField.val (leaves : List Nat) : B6.WField
  | B6.WField.ptr (leaf : Nat) (m : Access.Mode) (fp : List Nat) :
  B6.WField
-- E1041
B6.holdsAt (s : Access.S3) (l : Nat)
  (m : Access.Mode) (fp : List Nat) (a : Nat) : Bool
-- E1042
B6.WField.ok (s : Access.S3) : B6.WField → Bool
-- E1043
B6.Whole (sch : List B6.WField) (s : Access.S3) :
  Bool
-- E1044
B6.WholePres (k : Access.K) (sch : List B6.WField)
  (ok : Access.KernelOp → Bool) : Prop
-- E1045
B6.basicOp : Access.KernelOp → Bool
```

#### `Duty`

```lean
-- E1046
B6.DEv : Type
  | B6.DEv.op (o : B4.KOp Nat) (corr : List (Nat × Nat)) :
  B6.DEv
  | B6.DEv.discharge (d : Nat) : B6.DEv
-- E1047
B6.follow (corr : List (Nat × Nat)) (p : Nat) : Nat
-- E1048
B6.DEv.apply (m : List (Nat × Nat)) : B6.DEv → List (Nat × Nat)
-- E1049
B6.dutyRun (m : List (Nat × Nat)) (evs : List B6.DEv) :
  List (Nat × Nat)
-- E1050
B6.dischargedBy (evs : List B6.DEv) : List Nat
-- E1051
B6.kopsD (evs : List B6.DEv) : List (B4.KOp Nat)
-- E1052
B6.retAlt (m : List (Nat × Nat)) (evs : List B6.DEv)
  (recv charge : List Nat) : B5.RetAlt
-- E1053
B6.noAbandon (m : List (Nat × Nat)) (evs : List B6.DEv)
  (dying : List Nat) : Bool
-- E1054
B6.single (a : B5.RetAlt) (d : Nat) : Bool
```

#### `DutyWitnesses`

```lean
-- E1055
B6.W.wh (sch : List B6.WField) (os : List Corpus.Op) :
  Option Bool
-- E1056
B6.W.whAlong (sch : List B6.WField) (pre : List Corpus.Op)
  (p : Option (List (B4.PStep Nat) × B4.Ctx)) : Option (List Bool)
-- E1057
B6.W.bodyOps
  (p : Option (List (B4.PStep Nat) × B4.Ctx)) :
  Option (List (B4.KOp Nat))
-- E1058
B6.W.envD1 : List Corpus.Op
-- E1059
B6.W.schD : List B6.WField
-- E1060
B6.W.envDD : B4.Desig
-- E1061
B6.W.nOk : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1062
B6.W.nErr : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1063
B6.W.schW : List B6.WField
-- E1064
B6.W.d2neg : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1065
B6.W.d2pos : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1066
B6.W.d2posE : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1067
B6.W.envD3 : List Corpus.Op
-- E1068
B6.W.d2mv : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1069
B6.W.envF : List Corpus.Op
-- E1070
B6.W.tN : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1071
B6.W.tE : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1072
B6.W.corrF : B4.KOp Nat → List (Nat × Nat)
-- E1073
B6.W.evsOf
  (p : Option (List (B4.PStep Nat) × B4.Ctx))
  (ins : List B6.DEv) : List B6.DEv
-- E1074
B6.W.buildF : List B6.DEv
-- E1075
B6.W.recvF : List Nat
-- E1076
B6.W.Term : Type
  | B6.W.Term.mk (consuming : Bool) (alts : List B5.Alt) :
  B6.W.Term
-- E1077
B6.W.termOK (duties : List Nat) (iface : List B6.W.Term) : Bool
-- E1078
B6.W.dyingF : List Nat
```

#### `DeferWitnesses`

```lean
-- E1079
B6.W.pMv : CF.SProg CF.Toy.TI
-- E1080
B6.W.pMvOk : CF.SProg CF.Toy.TI
-- E1081
B6.W.pEarly : CF.SProg CF.Toy.TI
```

#### `Iface`

```lean
-- E1082
B6.Eff : Type
  | B6.Eff.read : B6.Eff
  | B6.Eff.write : B6.Eff
  | B6.Eff.consume : B6.Eff
-- E1083
B6.Iface : Type
  | B6.Iface.mk (params : List (Nat × Nat × B4.PMode))
  (recv : Option B6.RecvMode) (rels : List (Nat × Nat × Nat))
  (reqs : List (Nat × B4.KMode)) (deps : List (Nat × Nat))
  (pre : List (Nat × B6.Eff)) (recvPre : List B6.Eff)
  (alts : List (Nat × List Nat)) (duties : List (Nat × Nat)) (recvDuties : List Nat)
  (transf share : Bool) (wait : Option Nat) : B6.Iface
-- E1084
B6.Iface.roles (I : B6.Iface) : List Nat
-- E1085
B6.Iface.occ (I : B6.Iface) : List Nat
-- E1086
B6.Iface.wf (I : B6.Iface) : Bool
-- E1087
B6.Iface.map (f : Nat → Nat) (I : B6.Iface) :
  B6.Iface
-- E1088
B6.canon (I : B6.Iface) : B6.Iface
-- E1089
B6.ifaceEq (I J : B6.Iface) : Bool
-- E1090
B6.Callable : Type
  | B6.Callable.mk (code : Nat) (env : List Nat) (iface : B6.Iface) :
  B6.Callable
-- E1091
B6.compat (f g : B6.Callable) : Bool
-- E1092
B6.joinOK : List B6.Iface → Bool
-- E1093
B6.Elig : Type
  | B6.Elig.mk (transf share : Bool) : B6.Elig
-- E1094
B6.eligAt (I : B6.Iface) (need : B6.Elig) : Bool
-- E1095
B6.eligDeclOK (I : B6.Iface) (actual : B6.Elig) :
  Bool
-- E1096
B6.eligLocal (actual need : B6.Elig) : Bool
-- E1097
B6.effOf (c0 : B4.Ctx) (w : B6.Walk)
  (op : B4.KOp Nat) : List (B6.Prov × B6.Eff)
-- E1098
B6.prefixEffects (inv : Bool) (c0 : B4.Ctx)
  (plan : List (B4.PStep Nat)) :
  List (B6.Prov × B6.Eff)
-- E1099
B6.effsOf : B4.KMode → List B6.Eff
-- E1100
B6.allowed (inv : Bool) (I : B6.Iface) (caps : List Nat) :
  List (B6.Prov × B6.Eff)
-- E1101
B6.prefixOK (inv : Bool) (I : B6.Iface) (caps : List Nat)
  (c0 : B4.Ctx) (plan : List (B4.PStep Nat)) : Bool
-- E1102
B6.returns (plan : List (B4.PStep Nat)) : Bool
-- E1103
B6.retOnlyOK (inv : Bool) (I : B6.Iface) (caps : List Nat)
  (c0 : B4.Ctx) (plan : List (B4.PStep Nat)) : Bool
```

#### `Table`

```lean
-- E1104
B6.Entry : Type
  | B6.Entry.mk (code state : Nat) : B6.Entry
-- E1105
B6.assocOK (codeB stateB : Nat → Nat) (e : B6.Entry) : Bool
-- E1106
B6.tableOK (codeB stateB : Nat → Nat) (t : List B6.Entry) : Bool
-- E1107
B6.replaceOK (codeB stateB : Nat → Nat) (t : List B6.Entry)
  (i : Nat) (e : B6.Entry) : Bool
-- E1108
B6.select (t : List B6.Entry) (i : Nat) :
  Option B6.Entry
```

#### `IfaceWitnesses`

```lean
-- E1109
B6.W.chk (f : B4.Ctx → List (B4.PStep Nat) → Bool)
  (L : Arena.LState) (pre : List Corpus.Op)
  (p : Option (List (B4.PStep Nat) × B4.Ctx)) : Option Bool
-- E1110
B6.W.ifR : B6.Iface
-- E1111
B6.W.ren : B6.Iface
-- E1112
B6.W.fused : B6.Iface
-- E1113
B6.W.ifN : B6.Iface
-- E1114
B6.W.ifT : B6.Iface
-- E1115
B6.W.preE3 : List Corpus.Op
-- E1116
B6.W.opM : B4.Operand
-- E1117
B6.W.tgt : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1118
B6.W.dvg : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1119
B6.W.ifRO : B6.Iface
-- E1120
B6.W.ifRW : B6.Iface
-- E1121
B6.W.ifW : B6.Iface
-- E1122
B6.W.ifSF : B6.Iface
-- E1123
B6.W.ifSI : B6.Iface
-- E1124
B6.W.ifRq : B6.Iface
-- E1125
B6.W.ifCv : B6.Iface
-- E1126
B6.W.preR3 : List Corpus.Op
-- E1127
B6.W.planR3 : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1128
B6.W.tT : List Corpus.Op
-- E1129
B6.W.eA : B4.Desig
-- E1130
B6.W.eB : B4.Desig
-- E1131
B6.W.codeB (c : Nat) : Nat
-- E1132
B6.W.stateB (p : Nat) : Nat
-- E1133
B6.W.tOK : List B6.Entry
-- E1134
B6.W.tBad : List B6.Entry
-- E1135
B6.W.tb : List Corpus.Op
-- E1136
B6.W.arB : List Corpus.Op
```

#### `Compose`

```lean
-- E1137
B6.Ev : Type
  | B6.Ev.req : B6.Ev
  | B6.Ev.intf (op : Access.KernelOp) : B6.Ev
-- E1138
B6.Raw (k : Access.K) (plan : List Access.KernelOp)
  (Indep : Access.KernelOp → Prop) :
  Nat →
    Access.S3 → List B6.Ev → Nat → Access.S3 → Prop
  | B6.Raw.nil {k : Access.K}
  {plan : List Access.KernelOp} {Indep : Access.KernelOp → Prop}
  (i : Nat) (s : Access.S3) : B6.Raw k plan Indep i s [] i s
  | B6.Raw.req {k : Access.K}
  {plan : List Access.KernelOp} {Indep : Access.KernelOp → Prop}
  {i j : Nat} {s s' t : Access.S3} {o : Access.KernelOp}
  {evs : List B6.Ev} :
  plan[i]? = some o →
    Access.KernelOp.Step k o s (Access.Outcome3.ok s') →
      B6.Raw k plan Indep (i + 1) s' evs j t →
        B6.Raw k plan Indep i s (B6.Ev.req :: evs) j t
  | B6.Raw.intf {k : Access.K}
  {plan : List Access.KernelOp} {Indep : Access.KernelOp → Prop}
  {i j : Nat} {s s' t : Access.S3} {op : Access.KernelOp}
  {evs : List B6.Ev} :
  Indep op →
    Access.KernelOp.Step k op s (Access.Outcome3.ok s') →
      B6.Raw k plan Indep i s' evs j t →
        B6.Raw k plan Indep i s (B6.Ev.intf op :: evs) j t
-- E1139
B6.F1Prem (k : Access.K)
  (plan : List Access.KernelOp) (Indep : Access.KernelOp → Prop)
  (Inv : Nat → Access.S3 → Prop) (s0 : Access.S3) : Prop
  | B6.F1Prem.mk {k : Access.K}
  {plan : List Access.KernelOp} {Indep : Access.KernelOp → Prop}
  {Inv : Nat → Access.S3 → Prop} {s0 : Access.S3} (entry : Inv 0 s0)
  (adequate :
    ∀ (i : Nat) (s : Access.S3) (o : Access.KernelOp),
      plan[i]? = some o →
        Inv i s →
          ¬Access.KernelOp.Step k o s Access.Outcome3.reject)
  (transport :
    ∀ (i : Nat) (s s' : Access.S3) (o : Access.KernelOp),
      plan[i]? = some o →
        Inv i s →
          Access.KernelOp.Step k o s (Access.Outcome3.ok s') →
            Inv (i + 1) s')
  (stable :
    ∀ (i : Nat) (s s' : Access.S3) (op : Access.KernelOp),
      Indep op →
        Inv i s →
          Access.KernelOp.Step k op s (Access.Outcome3.ok s') →
            Inv i s') :
  B6.F1Prem k plan Indep Inv s0
-- E1140
B6.isRead : Access.KernelOp → Prop
-- E1141
B6.StorageEnded (us : List Nat) (s : Access.S3) : Prop
-- E1142
B6.DeadPres (k : Access.K) (op : Access.KernelOp) :
  Prop
```

#### `ComposeWitnesses`

```lean
-- E1143
B6.W.kOf : Corpus.Op → Option Access.KernelOp
-- E1144
B6.W.kp (os : List Corpus.Op) : List Access.KernelOp
-- E1145
B6.W.fin (L : Arena.LState) (os : List Corpus.Op) :
  Arena.LState
-- E1146
B6.W.evOps (plan : List Access.KernelOp) :
  Nat → List B6.Ev → Option (List Access.KernelOp)
-- E1147
B6.W.nreq : List B6.Ev → Nat
-- E1148
B6.W.evsX : List B6.Ev
-- E1149
B6.W.osX : List Corpus.Op
-- E1150
B6.W.bad : List Corpus.Op
-- E1151
B6.W.uF : List Corpus.Op
-- E1152
B6.W.evsU : List B6.Ev
-- E1153
B6.W.fullD : List Corpus.Op
-- E1154
B6.W.p6 : Nat
-- E1155
B6.W.U4 (s : Access.S3) : Prop
-- E1156
B6.W.afterBody : Arena.LState
```

#### `Export`

```lean
-- E1157
B6.Info : Type
  | B6.Info.mk (captures : List Nat) (footprints : List (Nat × List Nat))
  (held : List (Nat × Access.Mode)) (exercisable : List Nat)
  (holders owners : List (Nat × Access.Holder)) (anchors : List (Nat × List Nat))
  (duties : List (Nat × Nat)) (prefixEff : List (B6.Prov × B6.Eff))
  (transmit : List (B6.KeepKind × B6.Prov)) :
  B6.Info
-- E1158
B6.capturesOf (s : Access.S3) (env : List Nat) : List Nat
-- E1159
B6.info (s : Access.S3) (env : List Nat) (duties : List (Nat × Nat))
  (inv : Bool) (c0 : B4.Ctx) (plan : List (B4.PStep Nat)) :
  B6.Info
-- E1160
B6.required (inv : Bool) (c0 : B4.Ctx)
  (plan : List (B4.PStep Nat)) : List (Nat × B6.Eff)
```

#### `ExportWitnesses`

```lean
-- E1161
B6.W.infoAt (L : Arena.LState) (pre : List Corpus.Op)
  (env : List Nat) (duties : List (Nat × Nat)) (inv : Bool)
  (p : Option (List (B4.PStep Nat) × B4.Ctx)) :
  Option B6.Info
-- E1162
B6.W.invM : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1163
B6.W.envMutO : List Corpus.Op
-- E1164
B6.W.preDJ : List Corpus.Op
-- E1165
B6.W.dj : List Corpus.Op
-- E1166
B6.W.dj2 : List Corpus.Op
-- E1167
B6.W.invA : Option (List (B4.PStep Nat) × B4.Ctx)
-- E1168
B6.W.KX : Corpus.KD
-- E1169
B6.W.kX : Access.K
```


## 6. Obligations A1 à F3

### 6.1 Table

Colonnes : énoncé (identifiants de 6.2, où figurent les énoncés élaborés complets avec leurs verdicts), source, statut, prémisses, nature, classe, limite. « Écrit à la main » : énoncé repris de l'annexe 1 ou ligne construite à la main ; tout le reste porte sur des plans élaborés.

| Obl. | Énoncé (Id) | Source | Statut | Prémisses | Nature | Classe | Limite |
|---|---|---|---|---|---|---|---|
| A1 | Résolution : schéma indépendant de l'ordre, du nombre et du drapeau des occurrences (A704, A706–A708), fonction des seules instances référencées, aucune expression du corps (A709, A717) ; transport par renommage injectif (A710–A715). Un seul élaborateur : `envPlan = namedPlan` sans capture implicite (A716) ; agrégat nommé et environnement anonyme aux cinq initialisateurs : même plan de 16 pas, accepté, trois contrôles vrais (A752, A753). Formation : écriture par une capture d'observation refusée avant le noyau, jumeau `&mut` et receveur `Modify` admis (A754). Deux activations, deux identités fraîches 4 et 5 ; fin de l'une, l'autre intacte (A755). Commutation de deux champs `&x` adjacents : vues finales égales à l'échange des identités 3 et 4 près, dans les deux sens, même nombre d'autorités, mêmes ancres (A757) ; distinction après une seule acquisition et feuille croisée (A756, écrit à la main). | B6.2.1–B6.2.3, B6.3.1, B6.3.2 | `partial` | aucune (résolution) ; instance (commutation) | élaboration, noyau | général + instance | la commutation n'est établie que sur une instance calculée, pas sous des prémisses nommées pour deux champs adjacents quelconques ; aucune liberté de réordonnancement ni équivalence de préfixes en est déduite |
| A2 | Contrôle `ownCheck` (neuf éléments de B6.3.4) et discipline `desigDisc6` ; `desigDisc6_lift` : égale `desigDisc` sur les plans sans champ pointeur d'observation (A747). (i) Requête refusée encore correspondante (A761) ; effet d'un O8 accepté (A751) ; identité de la clé = identité fraîche (A729). (ii) Quatre lignes : feuille prescrite acceptée ; autre feuille acceptée par le noyau, refusée par `ownCheck` ; réservation fournisseur refusée par la discipline ; fournisseur indépendant admis (A760). (iii) `own_persist` : `Due` sur le segment strictement avant l'O8 propre, sous les prémisses exactes de `plan_persist` à suffixe vide (A749) ; §65.1 au pas de l'O8 (A750). Un O1 et un O8, ni O3 ni second O1 (A759) ; interruption, aucun stockage dû (A762) ; régression quatre pas contre six (A758, écrit à la main). | B6.3.2–B6.3.4, B6.17.4 | `partial` | celles de `plan_persist` (5.2) | correspondance, noyau | conditionnel + instance | (i) n'est pas prouvé pour tout plan élaboré (instances) ; `dueOK` du segment est calculé sur instances, non déduit ; l'habitation conjointe des prémisses de `own_persist` n'est pas exhibée ; §65.2–§65.5 restent des prémisses |
| A3 | Premiers refus des remplacements élaborés : `&mut x` accepté ; deux `&mut` d'une source : second O1 `Modify` ; `&x` et `&mut x` dans les deux ordres : O1 `Modify` sous la réservation gardée ; `move x` et `&x` : O1 `Modify` ; sources distinctes acceptées (A764). Parties disjointes d'une place sous O2 acceptées, une même partie refusée ; transfert entier d'un agrégat partiellement initialisé refusé contre transfert du champ initialisé (S1 §63.3, écrit à la main) (A765). Régression (A763, écrit à la main). | B6.3.2, B6.3.5 ; B5.4.1 | `proved` | — | noyau, élaboration | instance par calcul | le littéral n'ajoute ni O6, ni frame, ni yield ; vérifié sur les plans rendus (A753) |
| A4 | Littéral de B6.4.2 interrompu par l'erreur de `prepare` (sous-appel complet : O6, corps, O4 final, O7, lecture du discriminant) : retraits de 6 puis 5, ordre inverse d'acquisition, aucun O4 ni O8 du littéral, identités du noyau (places 8, 9 ; autorités 9, 10), sources réécrites ; littéral complet accepté (A767). Jumeau : consommation de `file` par un appel imbriqué achevé, effective sur le chemin d'erreur (A768). Littéral imbriqué achevé : son observation stockée reste active, restriction par la capture levée par la fin de l'environnement (A769). | B6.4 ; B5.3, B5.5.3 | `partial` | — | élaboration, noyau | instance par calcul | `disciplined_due_release` n'est pas appliqué : `KInv`, `HeldAnchored`, `AnchorsExist`, `DDSound` ne sont pas établis sur les états concrets ; le contrôle d'ordre de B5.3.2 (retrait avancé refusé) n'est pas rejoué ; refus au niveau ressource d'une valeur à devoir abandonnée non exhibé dans ce lot (voir D4) |
| A5 | Exactitude de la résolution le long d'un run (A729) ; aucune valeur par défaut au-delà (A727) ; résolutions stables (A726) ; requête suivante instanciée par le seul préfixe exécuté, refusée ou non (A736) ; compteurs (A721, A722), création d'O1 (A723) ; tout préfixe accepté d'une trace est un `SRun` (A738). Régression : le littéral que `elabLit` numérote mal (plan B5 rejeté à 8, inchangé) ; plan B6 accepté avec ses contrôles, retraits 4 et 6 (A766). | B6.3.4 ; B5.11.4 | `partial` | un `SRun` (habité par A738) | correspondance, noyau | général + instance | limite 7 de B5.11.4 (deux domaines d'identité, aucun contrôle dépendant d'une numérotation) : structurelle seulement, aucune comparaison des deux verdicts sous renumérotation (section 8) ; les nombres d'identités d'une forme sont lus sur la forme (`rootCount`) et l'état |
| B1 | Cinq lignes de B6.6.3 sur des invocations élaborées, verdict de formation et verdict du noyau (A780) ; chaîne de holders (A781) ; fonction sans environnement : plan du bloc B4 (A780). Régressions (A771, A779, écrites à la main). | B6.6.1–B6.6.3 ; S1 §43 | `partial` | — | élaboration, noyau | instance par calcul | limite 4 de B5.11.4 : `witTrace` n'est pas évalué sur les plans d'invocation, et aucun plan à témoin de mode ou de footprint dégradé n'est refusé avec son jumeau (section 8) ; aucun protocole par partition |
| B2 | Invocation consommatrice élaborée avec installation réelle : O3, O1 `Modify`, O6 (local 3, feuille 4), O4 entrant, écriture par la capture tenue par la feuille locale, O7 ; après retour la source s'écrit par sa racine ; second appel : premier refus au transfert entrant, aucun contrôle antérieur ne voit l'état `Moved` ; nouvelle occurrence : accepté (A782). B6-T23 discriminé : vers `2` (mort) et vers `3` (frais, source `Moved`) arrêt au même pas ; jumeau `.transfer 1 3` après nouvelle occurrence accepté, `.transfer 1 2` toujours refusé (A783). Erreur livrée : ancien receveur non rétabli (A784). Régression (A775, écrit à la main), avec la variante globale. | B6.6.1, B6.6.2, B6.8.1 | `partial` | — | élaboration, noyau | instance par calcul | la variante sur une capture de stockage global n'existe que sur la séquence écrite à la main (A775), pas sur un plan élaboré |
| B3 | Réfuté : « un environnement entier suffit à un second appel » — observation 8 gardée par un autre holder : second appel arrêté à son O1 `Modify` (phase 3), environnement entier et lu ; jumeau après fin légale (A785). Réfuté : « un résultat dépendant encore actif interdit un second appel » — second appel accepté sous la première vue (A786). Refus réel : vue de la feuille du receveur, arrêt à l'O1 `Modify` (A787) ; vue de la source : lecture compatible puis arrêt à l'écriture du référent (A788) ; réentrance par le paramètre courant acceptée, par la racine suspendue arrêtée (A789). Régressions (A776, A777, écrites à la main). | B6.7.3, B6.7.4 | `refuted` | — | noyau, élaboration | instance par calcul | `CanInvoke` est écrit et n'est prémisse d'aucun énoncé ; aucune propriété générale du mode d'observation |
| B4 | Parties d'un même environnement, plans élaborés : dérivée `Modify` seule ou avec observation de l'autre partie, acceptée ; avec observation de la partie qui détient son origine, arrêt avant O6 à l'O1 `Modify` de phase 3 ; avec `Modify` de l'environnement entier, arrêt à O6 (§72.3) ; dérivée d'observation admise (A790). Régressions (A772, A774, A778, écrites à la main ; refus à O6). | B6.6.4 ; S1 §72.3 | `partial` | — | noyau, élaboration | instance par calcul | sur le plan élaboré, une ligne est refusée avant O6 et n'isole pas §72.3 ; aucun contrôle d'entrée pur du bloc B4 ne précède O6 (sa propriété d'entrée est une post-condition d'un `enter` accepté) : aucun théorème de B4 n'est réutilisé |
| B5 | Global au noyau, plans élaborés : écriture à chaque invocation reçue en modification et par une frame intermédiaire ; appelé sans paramètre : aucune autorité (capture, racine statique, paramètre de l'appelant, racine de l'environnement) ; dérivée `Modify` seule acceptée, avec observation de la feuille d'origine arrêtée à son O1 `Modify` ; dérivée d'observation admise ; jumeau par requirement déclaré (A791). Régression (A773, écrit à la main). | B6.6.3, B6.12.3 ; S1 §28, §43, §90 | `proved` | — | noyau, élaboration | instance par calcul | aucune dérivée supplémentaire couvrant le global ; niveau contrat en E5 |
| C1 | Quatre lignes de B6.9.2 par le protocole de résultat de B4 : ligne 1 arrêt à l'O4 livrant (7) ; ligne 2 acceptée ; ligne 3 acceptée, le paramètre 2 inactif après O7, capture 5 réancrée sur la racine 1, place de l'appelant écrite après la fin de la capture ; ligne 4 acceptée, éligibilité de copie en hypothèse (A801). Non-évasion : rétentions non déclarées refusées par `escapeOK` pour un résultat, un receveur, une autre place, noyau acceptant ; jumeaux déclarés (A802). Régression (A792, écrit à la main). | B6.9.2, B6.9.4 ; S1 §63.6, §63.7, §64 | `proved` | — | noyau, contrat | instance par calcul | `escapeOK` ne voit pas les rétentions par parties non listées ni par plus d'une dérivation non suivie |
| C2 | O13 bloqué par une capture d'unité après déplacement de la closure ; jumeau : usage et fin avant la fermeture ; binding d'itération : capture non survivante, copie autonome survivante (A803). Régression (A793, écrit à la main). | B6.9.3 ; S1 §70 | `partial` | — | noyau | instance par calcul | limite 8 de B5.11.4 : l'opacité du jeton d'O13 est structurelle (`needs`) ; ni acceptation corrigée par `witTrace` d'un `free`, ni vraie désignation interdite opposée (section 8) |
| C3 | Auto-couverture : prémisses §65.2, §65.3, §65.5 évaluées une à une ; en observation §65.2, §65.3 et §65.5 échouent ; en `Modify`, §65.2 vaut et §65.3 échoue avec §65.5 : le rejet n'isole pas §65.3 (A804). Capture retirée : refusée par `Whole`, noyau acceptant l'invocation ; jumeau par nouvel O1 et nouvel O8 dans la même feuille (A814). Régressions (A794, A799, écrites à la main). Valeur résiduelle typée : `open`, receveur Spec 4 (hors cible). | B6.5.3, B6.5.4 ; S1 §62, §65.3 | `proved` | — | noyau, contrat | instance par calcul | le refus d'auto-couverture n'isole pas §65.3 de §65.5 (constat 14.3) ; la valeur résiduelle typée est hors de la demande (« aucune garantie n'est à établir »), `open` |
| C4 | Survie et emplacement : capture tenue par la nouvelle place et lue, ancienne place non lue ; feuille pinned refusée au transfert par §63.5 seul ; propriétaire d'un stockage pinned déplacé, stockage immobile et lu ; autorité `Modify` déplacée couvrant une feuille de son nouveau holder refusée par §63.8 seul (A805). Vue de la feuille : gel de l'environnement (A797, A806 (ii)). Régression (A795, écrit à la main). | B6.5.1, B6.10.3 ; S1 §63.5, §63.8 | `proved` | — | noyau | instance par calcul | — |
| C5 | Résultats livrés tracés avant et après O7 : (i) vue 8 de la source, origine capture 4 ; (ii) vue 7 de la feuille, origine paramètre 4 puis racine 1 ; (iii) vue 10 via capture consommée, origine capture 4 puis racine 0 ; (iii') réancrage sur l'observation intermédiaire 4 tenue par la place 4, premier origin survivant, contre la prédiction qui le saute (A806). Destination `Init` refusée au transfert final (6) ; usage unique de `r` ; racine mourante refusée ; contrat : vue livrée sous interface autonome refusée par `escapeOK`, noyau acceptant (A807). Régressions (A796–A798, A800, écrites à la main). | B6.10.1–B6.10.3 ; S1 §73.4 | `partial` | — | noyau, contrat | instance par calcul | limites 4 et 7 de B5.11.4 sans témoin négatif ni jumeau (section 8) ; aucune isolation générale des résultats ; `ExitPre` seul ne vérifie pas la livraison |
| C6 | Verdicts laissés à S1 avec leur clause : transfert d'un champ (§63) ; changement de propriétaire (§63, §71) ; O5 (§64) : écriture non interdite, fin interdite tant que la dépendance tient (§62), aucune lecture, suit la valeur, levée après la fin de la place dépendante ; fin d'usage du support d'origine (§69) ; O8 d'observation (§65) ; O5 non déclaré refusé au contrat, noyau acceptant (A808). | B6.9.5, B6.5.1, B6.5.2 | `proved` | — | noyau, contrat | instance par calcul | — |
| D1 | `whole_run` : le long d'un run accepté d'une classe vérifiant `WholePres` et préservant `U`, `Whole ∧ U` est conservé (A809) ; `wholePres_basic` : condition habitée par `read`, `write`, `derive`, `depend` pour tout schéma et tout noyau (A812) ; application à un corps élaboré avec `U` = capture 4 active (A862). Instances : `Whole` à l'entrée et après chaque pas, sur le retour normal et sur l'alternative d'erreur (A813). Contraste négatif (A814, A815). | B6.7.1, B6.4.3 | `partial` | `WholePres`, préservation de `U`, run de la classe | composition, noyau | conditionnel + instance | O6, O7, transferts et stockages ne sont couverts que sur instances ; la relation entre états prédits et réels des sorties (actions différées, livraison, O7) n'est pas établie ; aucune couverture de toutes les sorties |
| D2 | Extraction puis échec d'allocation : alternative d'erreur acceptée par le noyau, `Whole` faux de l'extraction au retour, tampon extrait dans le local 5 qui prend fin à O7, valeur sans devoir ; jumeau : `Whole` sur les deux alternatives ; troisième forme consommatrice : nouvel état rendu en 4, entier (A815). Contrat : la consommation est un effet de préfixe, refusée par une interface qui ne la déclare pas (A838). | B6.7.2 | `partial` | — | contrat, noyau | instance par calcul | limite 6 de B5.11.4 (préparation placée avant la lecture du discriminant) : aucun contrôle d'ordre ne la refuse ici (section 8) ; aucun `fail` de noyau ajouté |
| D3 | T1 (`t1` de B5) : devoir 1 suivant les O4 dans l'environnement puis le local receveur ; acquitté sur l'alternative normale, porté par la charge livrée en 3 par un O4 réel sur l'alternative d'erreur ; receveur consommé sans devoir ; alternative sans décharge refusée ; attribution unique ; liste vide ou `.noReturn` : aucune décharge (A816). Interface non consommatrice seule : terminaison non admissible ; transfert de la closure entière : devoir déplacé, non acquitté (A817). | B6.8.1–B6.8.3 ; B5.6.4 | `proved` | — | contrat, ressource | instance par calcul | la correspondance des listes de T1 avec les alternatives atteignables est délimitée, comme le brief le permet : listes calculées par `retAlt` sur les deux alternatives des plans élaborés, non prouvée pour tout plan ; l'événement `discharge` et la correspondance de places des transferts sont des données (décision 11) |
| D4 | Cinq lignes de B6.8.4 au niveau des devoirs : abandon en fin de scope refusé, noyau acceptant l'O7 ; terminateur admis ; transfert à un nouveau responsable (9), devoir suivant l'O4 ; ressource gardée dehors capturée par accès ; fin passive sans devoir ; état nommé : ligne terminatrice sous son contrat (A818). | B6.8.4 | `partial` | — | ressource, noyau | instance par calcul | B6-T49 (taille nulle) et B6-T50 (propriétaire `Uninit`) : `open`, le noyau n'a pas de taille et `EndAdmissible` n'a pas d'instance exploitable ici ; receveur Spec 4 (représentation) |
| D5 | Machine de B2/B5 : sous `Error`, `close(file)` s'exécute après la construction par `move file` ; sous `Ordinary`, non sélectionné ; construction après la dernière opération récupérable : action avant toute construction (A821). Noyau : l'action sélectionnée désigne le fichier déplacé 0 ; premier refus à l'acquisition, l'O1 `Modify` 4 de la position du `move` restant actif ; cette autorité terminée, l'acquisition seule est acceptée et la lecture s'arrête ; jumeau : fichier gardé dehors, accès incompatible terminé avant `close` ; T2 : appel récupérable posé directement refusé, lié dans le bloc admis (A819). | B6.11 ; B5.6 | `partial` | — | noyau, discipline | instance par calcul | B6-T55, B6-T56, B6-T57, B6-T58 et le troisième jumeau (disposition établie sur la closure) ne sont pas instanciés ; le lien entre codes de la machine et exécutions du noyau est écrit à la main |
| D6 | Charge d'erreur portant le devoir 1 : refusée par une interface sans devoir, admise par le jumeau déclaré ; erreur dont la capture observe un tampon de l'appelé : arrêt à la livraison (7) ; diagnostic autonome copié : accepté (9) (A820). | B6.8.3 ; B5.2.2 | `partial` | — | contrat, noyau | instance par calcul | le résultat du bloc B5 sur l'autorité stockée qui suit la charge n'est pas réutilisé comme théorème |
| E1 | Trois lignes de B6.12.2 : éligibilité révélée par le corps caché refusée ; déclarée et vérifiée admise, closure non conforme refusée à la définition ; closure locale sur ses captures ; transfert et partage diffèrent ; éligible mais feuille pinned : arrêt au noyau (3), jumeaux 3 et 5 (A836). | B6.12.1, B6.12.2 ; OB-C07, C9 | `proved` | — | contrat, noyau | instance par calcul | composition de l'éligibilité donnée |
| E2 | `ifaceEq` réflexive, symétrique, transitive (A826–A828), stable par renommage injectif (A831), et `ifaceEq_iff` : sur interfaces bien formées, le test vaut ssi une bijection des rôles envoie chaque composante publique sur l'autre, dans l'ordre (A834). Instances : renommage cohérent compatible, fusion de deux rôles mal formée et incompatible, ordre des paramètres significatif, un jumeau par composante (mode du receveur, requirement, effet de préfixe, alternative, devoir), closures de codes et environnements différents compatibles, branches incompatibles refusées, adaptation comparée comme appelable (A835). Inclusion : `open`, receveur Spec 6 (hors cible). | B6.13.1, B6.13.2 | `proved` | `wf I`, `wf J` (habitées en A835) | contrat | général + instance | listes ordonnées (décision 12) |
| E3 | Écriture cachée avant divergence : préfixe accepté par le noyau (7, 8) ; `retOnlyOK` accepte la cible non revenante ; `prefixOK` la refuse, ainsi que la cible revenante ; jumeau : interface qui autorise l'écriture (A837). Trou corrigé : effet ambiant au titre du receveur refusé, noyau arrêté à 10 (A839, B6-T71). | B6.13.3, B6.12.1 | `proved` | — | contrat, noyau | instance par calcul | aucune vivacité |
| E4 | Deux backends : noyau acceptant quel que soit le code ; association refusée pour la table croisée, admise pour la table couplée, à la construction et à chaque remplacement ; sélection : identité, association, lecture et préparation par l'invocation élaborée, validité jusqu'à l'usage (remplacement sous la réservation arrêté), contrat ; deux occurrences gardent leurs ressources (A840). Désignation périmée refusée, copie autonome survivante (A841). Poignée : `issue` refusé sans `MetaRight`, jumeau avec accès `Modify` à la valeur d'arène (A842). | B6.1.2, B6.14.1, B6.14.2 | `partial` | — | contrat, noyau | instance par calcul | génération, identité, administration et grant : `open`, receveur Spec 8 (opérations d'arène de la référence, S1 §76–§78) ; B6-T39 non instancié ; frontières de B6.14.3 non décidées |
| E5 | Deux verdicts par ligne de B6.12.3 : contrat silencieux et accès ambiant refusés par les deux ; accès par un environnement capturant, chaîne légale : noyau accepte, contrat refuse ; requirement déclaré : admis par les deux ; capture légale couverte : admis par les deux, rien par la racine statique (A839). | B6.12.3 ; S1 §28, §90 | `proved` | — | contrat, noyau | instance par calcul | la capture 4 est une donnée de la construction |
| F1 | Domaine `Raw` défini avant tout verdict ; prémisses locales `F1Prem` ; `f1_no_reject` : sur tout préfixe brut, la requête suivante n'est pas rejetée (A844) ; `run_prem` (A849) ; `storage_ended` : `StorageEnded` dérivé du plan, de l'effet de `free` et de la persistance de la mort (A851). Instances : construction, invocation consommatrice et fermeture sous une lecture interférente (A858) ; plan rejeté du corpus sans invariant (A859) ; `StorageEnded` à l'atterrissage (A860). | B6.17.5 ; DS-B6-10 | `partial` | `F1Prem` | composition | conditionnel + instance | mandataire de `PendingReject` (lien avec B1 externe) ; `NoInvalidSurvivor`, `TerminationObligationsSatisfied`, `DeferredActionsResolved`, `BindingsClosed`, `ContinuationReady` non dérivés ; O7 et ordre des événements renvoyés à B7 ; l'invariant de l'instance est « atteint par les `i` premières requêtes » ; aucune vivacité |
| F2 | Bilan de la section 6.3 et des tables de la section 10. | B6.17 ; annexes 2 et 3 | `proved` | — | — | bilan | aucun statut hérité changé ; une ligne de bilan ne décharge aucune preuve |
| F3 | Huit informations de B6.15.2 calculées depuis le plan élaboré et l'état du préfixe ; requis contre exerçable : capture 3 requise en écriture, non exerçable sous observation de la feuille, invocation arrêtée (9) (A863). Contrastes séquentiels sous O2 et `DDSound` : régions disjointes construites et invoquées (17, 23), chevauchantes arrêtées (7) ; closure confinée réinvoquée (18) (A864). CF-T28, CF-T29 avec jumeaux ; annulation ≠ `ExternalDone` (contrat `KX`) ; CF-T30 : éligible, transfert illégal (3) (A865). | B6.15 | `partial` | — | noyau, contrat | instance par calcul | la relation de restitution n'est pas calculée à part (seules les rétentions) ; le jumeau de CF-T30 (protocole futur) est `open`, receveur B7 ; B6-T65 non instancié |

Décompte : `proved` 12 (A3, B5, C1, C3, C4, C6, D3, E1, E2, E3, E5, F2), `partial` 17 (A1, A2, A4, A5, B1, B2, B4, C2, C5, D1, D2, D4, D5, D6, E4, F1, F3), `refuted` 1 (B3), `open` 0, `blocking` 0. B3 est `refuted` au sens où ses deux énoncés, que le brief attend réfutés, le sont par témoins exacts sur appels élaborés ; le reste de la ligne (refus réel, jumeaux, réentrance, complément du suffixe sous une vue de la source) est établi. Les limites de B5.11.4 rattachées par le brief aux lots A5, B1, C2, C5 et D2 n'ont reçu ni témoin négatif ni jumeau (section 8) : ces lignes sont `partial`. Les cinq cibles générales : A1 `partial`, A2 `partial`, A5 `partial`, D1 `partial`, E2 `proved` ; la cible conditionnelle F1 : `partial`. Points `open` que le brief exclut de la demande ou renvoie, avec receveur (ils ne font pas baisser le statut de leur ligne quand le brief dit qu'ils ne sont « pas à établir ») : valeur résiduelle typée (C3, Spec 4), inclusion d'interfaces (E2, Spec 6), B6-T49 et B6-T50 (D4, Spec 4), génération, identité, administration et grant (E4, Spec 8), jumeau de CF-T30 (F3, B7), cas de concurrence B6-T15, B6-T61, B6-T64, B6-T66, B6-T67 (B7).

Couverture des obligations et couverture des règles de la conception sont distinctes : la section 15 liste les règles de B6.17.2–B6.17.5 non couvertes.

#### 6.1.1 F1 en détail

Domaine : `Raw k plan Indep i s evs j t` (`Compose`), préfixes bruts depuis l'entrée `s` à la position `i` du plan, où `Ev.req` exécute la requête suivante du plan (pas `ok`) et `Ev.intf op` une opération `ok` de la classe `Indep` ; aucun préfixe n'est choisi par sa fermeture. `D(P)` est représenté par ce paramètre `Indep` (P35), instancié par les lectures (`isRead`) ; la justification de l'indépendance relève de B7. La requête suivante est traitée avant son verdict : la conclusion de `f1_no_reject` porte sur tout `o` tel que `plan[j]? = some o`.

Prémisses (`F1Prem`) : entrée (l'invariant vaut à la position de départ), adéquation (l'invariant à la position `j` exclut le `reject` de la requête `j`), transport (le pas `ok` de la requête `j` mène de l'invariant `j` à l'invariant `j+1`), stabilité (un pas `ok` de la classe indépendante conserve l'invariant). Aucune n'est la conclusion sous un autre nom : chacune porte sur un seul pas. Ni soundness de B3, ni modularité de B4, ni composition de B5, ni isolation de `D`, ni succès des requêtes ne sont supposés : `run_prem` construit les prémisses à partir d'un run accepté du seul plan, et la stabilité sous les lectures vient de `Read3Step` qui laisse l'état inchangé.

Obligations de correspondance déjà démontrées et utilisées : `lrun_orun` (exécuteur → `ORun` de B5, A854), `kstep_of`, `kreject_of` (A852, A853), `orun_raw` (entrelacement accepté → préfixe brut, A856), `step_det`, `orun_det`, `orun_split` (A845–A847). Maillons externes restant hypothétiques : le lien entre `KernelOp.Step … .reject` de la requête et `Config.PendingReject` de B1 (la requête doit être celle du front d'un contexte) ; la justification de `Indep` par les garanties de B7.

Six composantes de B6.17.5 : `StorageEnded` dérivée (A851, A860) ; `NoInvalidSurvivor` `open` (receveurs B3 et B7) ; `TerminationObligationsSatisfied` : seulement le niveau des devoirs comme données (`noAbandon`, D3, D4), sans `EndAdmissible` ; `DeferredActionsResolved` : seulement les instances de la machine de fermeture (D5) ; `BindingsClosed` et `ContinuationReady` : `open`, receveurs B2/B7. O7 et ordre des événements : à part, renvoyés à B7.

Admissibilité du programme vérifié contre plans volontairement incorrects : `composition_instance` (A858) et `rejected_plan_has_no_premises` (A859).

### 6.2 Énoncés élaborés des théorèmes

Pour chaque théorème écrit : identifiant, module, axiomes calculés par `collectAxioms` (la fonction de `#print axioms`), préfixes des modules dont dépend sa clôture, puis l'énoncé imprimé par `ppSignature`. Les trois théorèmes privés (`dueOK_cons`, `acquisitions_cons`, `desigFrom_cons`) sont imprimés sous leur nom interne. Les deux sources (`sigs.lean`, `closures.lean`) ont été relancées sur la tête `ddef2a9d` : sorties identiques à celles de `f0c41c99`.

**A704** `resolve_congr` — `Resolve` — axiomes `#[propext]` — modules : B6

```lean
B6.resolve_congr (s : B6.Site) {o₁ o₂ : List B6.Occ}
  (h :
    ∀ (b : B6.BInst),
      B6.referenced o₁ b = B6.referenced o₂ b) :
  B6.resolve s o₁ = B6.resolve s o₂
```

**A705** `referenced_append` — `Resolve` — axiomes `#[propext]` — modules : B6

```lean
B6.referenced_append (o₁ o₂ : List B6.Occ)
  (b : B6.BInst) :
  B6.referenced (o₁ ++ o₂) b =
    (B6.referenced o₁ b || B6.referenced o₂ b)
```

**A706** `resolve_swap` — `Resolve` — axiomes `#[propext]` — modules : B6

```lean
B6.resolve_swap (s : B6.Site)
  (o₁ o₂ : List B6.Occ) :
  B6.resolve s (o₁ ++ o₂) = B6.resolve s (o₂ ++ o₁)
```

**A707** `resolve_perm` — `Resolve` — axiomes `#[propext, Quot.sound]` — modules : B6

```lean
B6.resolve_perm (s : B6.Site) {o₁ o₂ : List B6.Occ}
  (h : o₁.Perm o₂) : B6.resolve s o₁ = B6.resolve s o₂
```

**A708** `resolve_dup` — `Resolve` — axiomes `#[propext]` — modules : B6

```lean
B6.resolve_dup (s : B6.Site) (x y : B6.Occ)
  (o : List B6.Occ) (hxy : x.b = y.b) :
  B6.resolve s (x :: y :: o) = B6.resolve s (x :: o)
```

**A709** `resolve_body` — `Resolve` — axiomes `#[propext]` — modules : B6

```lean
B6.resolve_body (s : B6.Site) (b₁ b₂ : B6.Body)
  (h :
    ∀ (b : B6.BInst),
      B6.referenced b₁.occs b = B6.referenced b₂.occs b) :
  B6.resolve s b₁.occs = B6.resolve s b₂.occs
```

**A710** `src_rename` — `Resolve` — axiomes `#[]` — modules : B6

```lean
B6.src_rename (σ : B6.BInst → B6.BInst)
  (i : B6.Init) : (B6.Init.rename σ i).src = Option.map σ i.src
```

**A711** `beq_rename` — `Resolve` — axiomes `#[propext]` — modules : B6

```lean
B6.beq_rename {σ : B6.BInst → B6.BInst}
  (hσ : ∀ (a b : B6.BInst), σ a = σ b → a = b) (a b : B6.BInst) :
  (σ a == σ b) = (a == b)
```

**A712** `referenced_rename` — `Resolve` — axiomes `#[propext, Quot.sound]` — modules : B6

```lean
B6.referenced_rename {σ : B6.BInst → B6.BInst}
  (hσ : ∀ (a b : B6.BInst), σ a = σ b → a = b) (o : List B6.Occ)
  (b : B6.BInst) :
  B6.referenced (List.map (B6.Occ.rename σ) o) (σ b) =
    B6.referenced o b
```

**A713** `writtenSrc_rename` — `Resolve` — axiomes `#[propext, Quot.sound]` — modules : B6

```lean
B6.writtenSrc_rename {σ : B6.BInst → B6.BInst}
  (hσ : ∀ (a b : B6.BInst), σ a = σ b → a = b) (s : B6.Site)
  (b : B6.BInst) :
  B6.writtenSrc (B6.Site.rename σ s) (σ b) =
    B6.writtenSrc s b
```

**A714** `implicitObs_rename` — `Resolve` — axiomes `#[propext, Quot.sound]` — modules : B6

```lean
B6.implicitObs_rename {σ : B6.BInst → B6.BInst}
  (hσ : ∀ (a b : B6.BInst), σ a = σ b → a = b) (s : B6.Site)
  (o : List B6.Occ) :
  B6.implicitObs (B6.Site.rename σ s)
      (List.map (B6.Occ.rename σ) o) =
    List.map σ (B6.implicitObs s o)
```

**A715** `resolve_rename` — `Resolve` — axiomes `#[propext, Quot.sound]` — modules : B6

```lean
B6.resolve_rename {σ : B6.BInst → B6.BInst}
  (hσ : ∀ (a b : B6.BInst), σ a = σ b → a = b) (s : B6.Site)
  (o : List B6.Occ) :
  B6.resolve (B6.Site.rename σ s)
      (List.map (B6.Occ.rename σ) o) =
    List.map (B6.Init.rename σ) (B6.resolve s o)
```

**A716** `envPlan_eq_namedPlan` — `Literal` — axiomes `#[propext]` — modules : B4, B6

```lean
B6.envPlan_eq_namedPlan (pi act o : Nat) (be : B6.BEnv)
  (prods : Nat → List B6.SStep) (s : B6.Site)
  (b : B6.Body) (ds : List B6.Dest)
  (h : B6.implicitObs s b.occs = []) :
  B6.envPlan pi act o be prods s b ds =
    B6.namedPlan pi act o be prods s.written ds
```

**A717** `envPlan_body` — `Literal` — axiomes `#[propext]` — modules : B4, B6

```lean
B6.envPlan_body (pi act o : Nat) (be : B6.BEnv)
  (prods : Nat → List B6.SStep) (s : B6.Site)
  (b₁ b₂ : B6.Body) (ds : List B6.Dest)
  (h :
    ∀ (x : B6.BInst),
      B6.referenced b₁.occs x = B6.referenced b₂.occs x) :
  B6.envPlan pi act o be prods s b₁ ds =
    B6.envPlan pi act o be prods s b₂ ds
```

**A718** `ctxOf_agree` — `Adapter` — axiomes `#[]` — modules : B4, B6, Access

```lean
B6.ctxOf_agree (s : Access.S3) :
  B6.CtxAgree (B6.ctxOf s) s
```

**A719** `ctxAgree_eq` — `Adapter` — axiomes `#[propext]` — modules : B4, B6, Access

```lean
B6.ctxAgree_eq {c : B4.Ctx} {s : Access.S3}
  (h : B6.CtxAgree c s) : c = B6.ctxOf s
```

**A720** `rootIdx_length` — `Adapter` — axiomes `#[propext, Quot.sound]` — modules : B4, B6, Access

```lean
B6.rootIdx_length (ls : Access.LocalShape) :
  (Access.rootIdx ls.toShape).length = B4.rootCount ls
```

**A721** `step_counts` — `Adapter` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6, Access

```lean
B6.step_counts {k : Access.K} {s s' : Access.S3}
  {c : B4.Ctx} (o : B4.KOp Nat)
  (hc : B6.CtxAgree c s)
  (h :
    Access.KernelOp.Step k (B5.kop o) s
      (Access.Outcome3.ok s')) :
  B6.CtxAgree (c.next o) s'
```

**A722** `made_step` — `Adapter` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6, Access

```lean
B6.made_step {k : Access.K} {s s' : Access.S3}
  (o : B4.KOp Nat)
  (h :
    Access.KernelOp.Step k (B5.kop o) s
      (Access.Outcome3.ok s')) :
  B6.made s s' = B6.pmade (B6.ctxOf s) o
```

**A723** `derive_made` — `Adapter` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6, Access

```lean
B6.derive_made {k : Access.K} {s s' : Access.S3}
  {src : Nat} {r : List Nat} {m : B4.KMode}
  (h :
    Access.KernelOp.Step k
      (B5.kop (B4.KOp.derive src r m)) s
      (Access.Outcome3.ok s')) :
  B6.made s s' = ([s.A.length], []) ∧
    s'.A[s.A.length]? =
      some
        { mode := B5.toMode m, origin := some src, footprint := r,
          holder := Access.Holder.frame s.top, active := true }
```

**A724** `srun_len` — `Adapter` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6, Access

```lean
B6.srun_len {k : Access.K} {t t' : B6.Tbl}
  {s s' : Access.S3} {xs : List B6.SStep}
  (h : B6.SRun k t s xs t' s') : List.length t' = List.length t + xs.length
```

**A725** `srun_prefix` — `Adapter` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6, Access

```lean
B6.srun_prefix {k : Access.K} {t t' : B6.Tbl}
  {s s' : Access.S3} {xs : List B6.SStep}
  (h : B6.SRun k t s xs t' s') : ∃ u, t' = t ++ u
```

**A726** `res_mono` — `Adapter` — axiomes `#[propext]` — modules : B6

```lean
B6.res_mono {t : B6.Tbl} (u : B6.Tbl)
  {r : B6.SRef} {n : Nat} (h : B6.SRef.res t r = some n) :
  B6.SRef.res (t ++ u) r = some n
```

**A727** `res_none_beyond` — `Adapter` — axiomes `#[propext]` — modules : B6

```lean
B6.res_none_beyond {t : B6.Tbl} {j : Nat} (i : Nat)
  (h : List.length t ≤ j) :
  B6.SRef.res t (B6.SRef.auth j i) = none ∧
    B6.SRef.res t (B6.SRef.place j i) = none
```

**A728** `range_map_get` — `Adapter` — axiomes `#[propext]` — modules : B6

```lean
B6.range_map_get (b d i n : Nat) :
  (List.map (fun x => b + x) (List.range d))[i]? = some n ↔ i < d ∧ n = b + i
```

**A729** `res_exact` — `Adapter` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6, Access

```lean
B6.res_exact {k : Access.K} {t t' : B6.Tbl}
  {s s' : Access.S3} {xs : List B6.SStep}
  (h : B6.SRun k t s xs t' s') (m : Nat) :
  m < xs.length →
    ∃ u u' st,
      Access.KernelOp.Step k (B5.kop st.op) u
          (Access.Outcome3.ok u') ∧
        t'[List.length t + m]? = some (B6.made u u') ∧
          u'.A.length ≤ s'.A.length ∧
            u'.P.length ≤ s'.P.length ∧
              (∀ (i n : Nat),
                  B6.SRef.res t'
                        (B6.SRef.auth (List.length t + m) i) =
                      some n ↔
                    i < u'.A.length - u.A.length ∧ n = u.A.length + i) ∧
                ∀ (i n : Nat),
                  B6.SRef.res t'
                        (B6.SRef.place (List.length t + m) i) =
                      some n ↔
                    i < u'.P.length - u.P.length ∧ n = u.P.length + i
```

**A730** `res_scoped` — `Adapter` — axiomes `#[propext]` — modules : B6

```lean
B6.res_scoped {t : B6.Tbl} (u : B6.Tbl)
  {r : B6.SRef} (h : ∀ (j : Nat), r.step = some j → j < List.length t) :
  B6.SRef.res (t ++ u) r = B6.SRef.res t r
```

**A731** `omap_congr` — `Adapter` — axiomes `#[propext]` — modules : B4, B6

```lean
B6.omap_congr {f g : B6.SRef → Option Nat}
  (l : List B6.SRef) :
  (∀ (r : B6.SRef), r ∈ l → f r = g r) →
    B4.omap f l = B4.omap g l
```

**A732** `omap_omap_congr` — `Adapter` — axiomes `#[propext, Quot.sound]` — modules : B4, B6

```lean
B6.omap_omap_congr {f g : B6.SRef → Option Nat}
  (l : List (List B6.SRef)) :
  (∀ (r : B6.SRef), r ∈ l.flatten → f r = g r) →
    B4.omap (B4.omap f) l =
      B4.omap (B4.omap g) l
```

**A733** `sinst_congr` — `Adapter` — axiomes `#[propext, Quot.sound]` — modules : B4, B6

```lean
B6.sinst_congr {f g : B6.SRef → Option Nat}
  (o : B4.KOp B6.SRef)
  (h : ∀ (r : B6.SRef), r ∈ B6.opRefs o → f r = g r) :
  B6.sinst f o = B6.sinst g o
```

**A734** `winst_congr` — `Adapter` — axiomes `#[propext]` — modules : B4, B6

```lean
B6.winst_congr {f g : B6.SRef → Option Nat}
  (w : B4.AWit B6.SRef)
  (h : ∀ (r : B6.SRef), r ∈ w.auth :: w.route ++ w.fp → f r = g r) :
  B6.winst f w = B6.winst g w
```

**A735** `omap_winst_congr` — `Adapter` — axiomes `#[propext]` — modules : B4, B6

```lean
B6.omap_winst_congr {f g : B6.SRef → Option Nat}
  (l : List (B4.AWit B6.SRef)) :
  (∀ (r : B6.SRef),
      r ∈ List.flatMap (fun w => w.auth :: w.route ++ w.fp) l → f r = g r) →
    B4.omap (B6.winst f) l =
      B4.omap (B6.winst g) l
```

**A736** `inst_scoped` — `Adapter` — axiomes `#[propext, Quot.sound]` — modules : B4, B6

```lean
B6.inst_scoped {t : B6.Tbl} (u : B6.Tbl)
  {x : B6.SStep} (h : B6.SStep.scoped (List.length t) x) :
  B6.SStep.inst (t ++ u) x = B6.SStep.inst t x
```

**A737** `lstep_kop` — `Run` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.lstep_kop (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  {L L' : Arena.LState} (o : B4.KOp Nat)
  (h :
    Corpus.lstep k L (B4.PW.toOp o) = Access.Outcome3.ok L') :
  Access.KernelOp.Step k (B5.kop o) L.kern
    (Access.Outcome3.ok L'.kern)
```

**A738** `runS_srun` — `Run` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.runS_srun (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (t : B6.Tbl) (L : Arena.LState)
  (p : List B6.SStep) :
  ∃ q,
    q <+: p ∧
      q.length = (B6.runS k t L p).fst.length ∧
        B6.SRun k t L.kern q (B6.runS k t L p).snd.snd.fst
          (B6.runS k t L p).snd.snd.snd.kern
```

**A739** `endsR_lift` — `OwnStore` — axiomes `#[propext]` — modules : B4, B5, B6

```lean
B6.endsR_lift (r : B5.RKey) (x : B5.AStep) :
  B6.AStep6.endsR r (B6.liftStep x) =
    B5.AStep.endsR r x
```

**A740** `endShape_lift` — `OwnStore` — axiomes `#[propext]` — modules : B4, B5, B6

```lean
B6.endShape_lift (r : B5.RKey) (x : B5.AStep) :
  B6.AStep6.endShape r (B6.liftStep x) =
    B5.AStep.endShape r x
```

**A741** `dueOK_cons` — `OwnStore` — axiomes `#[propext]` — modules : B4, B5, B6

```lean
B6.dueOK_cons✝ (r : B5.RKey) (d : Nat)
  (x : B5.AStep) (l : List B5.AStep) :
  B5.dueOK r d (x :: l) =
    if B5.AStep.endsR r x = true then
      d == 0 && B5.AStep.endShape r x
    else
      !B5.stepDesig r.ident x.st &&
        match B5.depthStep x.st.op d with
        | some d' => B5.dueOK r d' l
        | none => false
```

**A742** `acquisitions_cons` — `OwnStore` — axiomes `#[propext]` — modules : B4, B5, B6

```lean
B6.acquisitions_cons✝ (x : B5.AStep)
  (l : List B5.AStep) :
  B5.acquisitions (x :: l) =
    match x.role with
    | B5.Role.acquire r => r :: B5.acquisitions l
    | x => B5.acquisitions l
```

**A743** `desigFrom_cons` — `OwnStore` — axiomes `#[propext]` — modules : B4, B5, B6

```lean
B6.desigFrom_cons✝ (x : B5.AStep)
  (l : List B5.AStep) :
  B5.desigFrom (x :: l) =
    ((match x.role, x.st.op with
      | B5.Role.acquire r,
        B4.KOp.derive src region B4.KMode.observe =>
        src != r.ident && B5.dueOK r 0 l
      | B5.Role.acquire r, x => false
      | x, x_1 => true) &&
      B5.desigFrom l)
```

**A744** `dueOK6_lift` — `OwnStore` — axiomes `#[propext]` — modules : B4, B5, B6

```lean
B6.dueOK6_lift (r : B5.RKey) (d : Nat)
  (p : List B5.AStep) :
  B6.dueOK6 r d (List.map B6.liftStep p) =
    B5.dueOK r d p
```

**A745** `acquisitions6_lift` — `OwnStore` — axiomes `#[propext]` — modules : B4, B5, B6

```lean
B6.acquisitions6_lift (p : List B5.AStep) :
  B6.acquisitions6 (List.map B6.liftStep p) =
    B5.acquisitions p
```

**A746** `desigFrom6_lift` — `OwnStore` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6

```lean
B6.desigFrom6_lift (p : List B5.AStep) :
  B6.desigFrom6 (List.map B6.liftStep p) =
    B5.desigFrom p
```

**A747** `desigDisc6_lift` — `OwnStore` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6

```lean
B6.desigDisc6_lift (p : List B5.AStep) :
  B6.desigDisc6 (List.map B6.liftStep p) =
    B5.desigDisc p
```

**A748** `srun_orun` — `OwnStoreKernel` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6, Access

```lean
B6.srun_orun {k : Access.K} {t t' : B6.Tbl}
  {s s' : Access.S3} {xs : List B6.SStep}
  (h : B6.SRun k t s xs t' s') :
  ∃ sts,
    sts.length = xs.length ∧
      B5.ORun k s (List.map (fun x => B5.kop x.op) sts) s'
```

**A749** `own_persist` — `OwnStoreKernel` — axiomes `#[propext, Quot.sound]` — modules : B4, B5, B6, Access, Access.Preserve

```lean
B6.own_persist {k : Access.K}
  (hdd : Access.DDSound k) {s s₁ t : Access.S3}
  {r : B5.RKey} {src : Nat} {fp : List Nat} (hinv : Access.KInv s)
  (hh : Access.HeldAnchored s) (he : B5.AnchorsExist s)
  (hid : r.ident = s.A.length)
  (h₁ :
    Access.KernelOp.Step k
      (Access.KernelOp.derive src fp Access.Mode.observe) s
      (Access.Outcome3.ok s₁))
  {seg : List B5.AStep} (hdue : B5.dueOK r 0 seg = true)
  (hseg : ∀ (x : B5.AStep), x ∈ seg → B5.AStep.endsR r x = false)
  (hrun : B5.ORun k s₁ (B5.kops seg) t) :
  B5.Due t r.ident s.top ∧ ∃ fs, t.F = fs ++ s₁.F
```

**A750** `own_store_held` — `OwnStoreKernel` — axiomes `#[propext]` — modules : B5, B6, Access

```lean
B6.own_store_held {t : Access.S3} {a f : Nat}
  (hD : B5.Due t a f) (htop : t.top = f) :
  Access.OptP t.A[a]?
    (fun y =>
      y.active = true ∧ y.origin ≠ none ∧ y.holder = Access.Holder.frame t.top)
    False
```

**A751** `store_effect` — `OwnStoreKernel` — axiomes `#[propext, Quot.sound]` — modules : B6, Access

```lean
B6.store_effect {k : Access.K} {s s' : Access.S3}
  {a p : Nat}
  (h :
    Access.KernelOp.Step k (Access.KernelOp.store a p) s
      (Access.Outcome3.ok s')) :
  ∃ y,
    s.A[a]? = some y ∧
      s'.A[a]? =
          some
            { mode := y.mode, origin := y.origin, footprint := y.footprint,
              holder := Access.Holder.place p, active := y.active } ∧
        s'.D p = s.D p ++ [a] ∧
          s'.I p = Access.InitSt.init ∧
            s'.A.length = s.A.length ∧ s'.P.length = s.P.length
```

**A752** `named_and_anonymous_literals_share_one_plan` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.named_and_anonymous_literals_share_one_plan :
  B6.resolve B6.W.site5 B6.W.body5.occs =
      B6.W.named5 ∧
    B6.resolve B6.W.site5 B6.W.body5'.occs =
        B6.W.named5 ∧
      B6.envPlan 0 0 0 B6.W.be5
            (fun x => B6.W.nestP) B6.W.site5
            B6.W.body5 B6.W.ds5 =
          B6.W.plan5 ∧
        B6.envPlan 0 0 0 B6.W.be5
              (fun x => B6.W.nestP) B6.W.site5
              B6.W.body5' B6.W.ds5 =
            B6.W.plan5 ∧
          Option.map List.length B6.W.plan5 = some 16 ∧
            (B6.W.plan5.bind fun p =>
                  B6.W.ck B6.W.pre5 p
                    [{ key := { proto := 0, act := 0, occ := 4 }, leaf := 7 }]) =
                some (16, B6.W.SS.done, true, true, true) ∧
              ((B6.envPlan 0 0 0 B6.W.be5
                      (fun x => B6.W.nestP) B6.W.site5
                      B6.W.body5 B6.W.ds5).bind
                  fun p =>
                  B6.W.ck B6.W.pre5 p
                    [{ key := { proto := 0, act := 0, occ := 4 }, leaf := 7 }]) =
                some (16, B6.W.SS.done, true, true, true)
```

**A753** `plan_of_the_five_initializers` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.plan_of_the_five_initializers :
  (B6.W.plan5.bind fun p =>
      Option.map B6.W.kopsOf (B6.stB B6.W.pre5 p)) =
    some
      [B4.KOp.read 0 [0], B4.KOp.write 4 [5],
        B4.KOp.derive 1 [1] B4.KMode.observe,
        B4.KOp.derive 0 [0] B4.KMode.observe,
        B4.KOp.read 6 [0], B4.KOp.release 6,
        B4.KOp.write 4 [9],
        B4.KOp.derive 3 [3] B4.KMode.observe,
        B4.KOp.derive 2 [2] B4.KMode.observe,
        B4.KOp.release 5, B4.KOp.release 7,
        B4.KOp.derive 1 [1] B4.KMode.modify,
        B4.KOp.derive 3 [3] B4.KMode.modify,
        B4.KOp.transfer 1 6, B4.KOp.store 10 8,
        B4.KOp.store 8 7]
```

**A754** `writing_through_an_observation_capture_is_refused_at_formation` — `LitWitnesses` — axiomes `#[]` — modules : B6

```lean
B6.W.writing_through_an_observation_capture_is_refused_at_formation :
  B6.formOK B6.W.site5 B6.W.bodyW
        B6.RecvMode.modify =
      false ∧
    B6.writeOK
          (B6.resolve B6.W.site5 B6.W.bodyW.occs)
          B6.W.bodyW.occs =
        false ∧
      B6.formOK B6.W.site5m B6.W.bodyW
            B6.RecvMode.modify =
          true ∧
        B6.formOK B6.W.site5m B6.W.bodyW
              B6.RecvMode.observe =
            false ∧
          B6.formOK B6.W.site5 B6.W.body5
              B6.RecvMode.observe =
            true
```

**A755** `two_activations_give_two_environments` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.two_activations_give_two_environments :
  B6.W.ck B6.W.preAct B6.W.pAct
        [{ key := { proto := 0, act := 0, occ := 0 }, leaf := 3 },
          { key := { proto := 0, act := 1, occ := 0 }, leaf := 5 }] =
      some (4, B6.W.SS.done, true, true, true) ∧
    Option.map (fun t => (t.madeA 0, t.madeA 2))
          (B6.stB B6.W.preAct B6.W.pAct) =
        some ([4], [5]) ∧
      Option.map B6.W.kopsOf
            (B6.stB B6.W.preAct B6.W.pAct) =
          some
            [B4.KOp.derive 0 [0] B4.KMode.observe,
              B4.KOp.store 4 3,
              B4.KOp.derive 1 [1] B4.KMode.observe,
              B4.KOp.store 5 5] ∧
        B4.obs
              (B6.W.preAct ++
                [Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.store 4 3,
                  Corpus.Op.derive 1 [1] Access.Mode.observe,
                  Corpus.Op.store 5 5, Corpus.Op.endUse 2, Corpus.Op.read 5 [1]]) =
            B4.Obs.accepted 9 ∧
          B4.obs
                (B6.W.preAct ++
                  [Corpus.Op.derive 0 [0] Access.Mode.observe,
                    Corpus.Op.store 4 3,
                    Corpus.Op.derive 1 [1] Access.Mode.observe,
                    Corpus.Op.store 5 5, Corpus.Op.endUse 2, Corpus.Op.read 4 [0]]) =
              B4.Obs.stopped 8 Corpus.Verdict.reject ∧
            B4.obs
                (B6.W.preAct ++
                  [Corpus.Op.derive 0 [0] Access.Mode.observe,
                    Corpus.Op.store 4 3,
                    Corpus.Op.derive 1 [1] Access.Mode.observe,
                    Corpus.Op.store 5 5, Corpus.Op.endUse 2, Corpus.Op.write 0 [0]]) =
              B4.Obs.accepted 9
```

**A756** `observation_fields_in_both_orders_and_in_the_wrong_leaf` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.observation_fields_in_both_orders_and_in_the_wrong_leaf :
  B4.obs B6.W.fieldOrder = B4.Obs.accepted 7 ∧
    B4.obs B6.W.exchanged = B4.Obs.accepted 7 ∧
      B4.obs B6.W.wrongLeaf = B4.Obs.accepted 7 ∧
        B4.obs
              (B6.W.twoSources ++
                [Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.write 1 [1]]) =
            B4.Obs.accepted 5 ∧
          B4.obs
                (B6.W.twoSources ++
                  [Corpus.Op.derive 1 [1] Access.Mode.observe,
                    Corpus.Op.write 1 [1]]) =
              B4.Obs.stopped 4 Corpus.Verdict.reject ∧
            B4.obs
                  (B6.W.fieldOrder ++ [Corpus.Op.write 0 [0]]) =
                B4.Obs.stopped 7 Corpus.Verdict.reject ∧
              B4.obs
                    (B6.W.exchanged ++ [Corpus.Op.write 0 [0]]) =
                  B4.Obs.stopped 7 Corpus.Verdict.reject ∧
                B4.obs
                      (B6.W.fieldOrder ++
                        [Corpus.Op.read 3 [0], Corpus.Op.read 4 [1],
                          Corpus.Op.release 3, Corpus.Op.write 0 [0],
                          Corpus.Op.write 1 [1]]) =
                    B4.Obs.stopped 11 Corpus.Verdict.reject ∧
                  B4.obs
                      (B6.W.exchanged ++
                        [Corpus.Op.read 4 [0], Corpus.Op.read 3 [1],
                          Corpus.Op.release 4, Corpus.Op.write 0 [0],
                          Corpus.Op.write 1 [1]]) =
                    B4.Obs.stopped 11 Corpus.Verdict.reject
```

**A757** `two_observation_fields_commute_up_to_renaming` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.two_observation_fields_commute_up_to_renaming :
  Option.map B6.W.kopsOf
        (B6.stB B6.W.twoSources
          (B6.elabLit6 0 0 0 B6.W.ordA)) =
      some
        [B4.KOp.derive 0 [0] B4.KMode.observe,
          B4.KOp.derive 1 [1] B4.KMode.observe,
          B4.KOp.store 3 3, B4.KOp.store 4 4] ∧
    Option.map B6.W.kopsOf
          (B6.stB B6.W.twoSources
            (B6.elabLit6 0 0 0 B6.W.ordB)) =
        some
          [B4.KOp.derive 1 [1] B4.KMode.observe,
            B4.KOp.derive 0 [0] B4.KMode.observe,
            B4.KOp.store 3 4, B4.KOp.store 4 3] ∧
      B6.W.ck B6.W.twoSources
            (B6.elabLit6 0 0 0 B6.W.ordA)
            [{ key := { proto := 0, act := 0, occ := 0 }, leaf := 3 },
              { key := { proto := 0, act := 0, occ := 1 }, leaf := 4 }] =
          some (4, B6.W.SS.done, true, true, true) ∧
        B6.W.ck B6.W.twoSources
              (B6.elabLit6 0 0 0 B6.W.ordB)
              [{ key := { proto := 0, act := 0, occ := 1 }, leaf := 3 },
                { key := { proto := 0, act := 0, occ := 0 }, leaf := 4 }] =
            some (4, B6.W.SS.done, true, true, true) ∧
          (do
              let a ←
                B6.stB B6.W.twoSources
                    (B6.elabLit6 0 0 0 B6.W.ordA)
              let b ←
                B6.stB B6.W.twoSources
                    (B6.elabLit6 0 0 0 B6.W.ordB)
              pure
                  (B6.W.swapV 3 4 (B6.W.lastV a) ==
                      B6.W.lastV b,
                    B6.W.swapV 3 4 (B6.W.lastV b) ==
                      B6.W.lastV a,
                    (B6.W.lastV a).auths.length ==
                      (B6.W.lastV b).auths.length,
                    B6.W.lastV a == B6.W.lastV b)) =
            some (true, true, true, false)
```

**A758** `storing_the_reservation_or_deriving_again_give_the_same_verdicts` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.storing_the_reservation_or_deriving_again_give_the_same_verdicts :
  B4.obs B6.W.ownStore = B4.Obs.accepted 4 ∧
    B4.obs B6.W.rederived = B4.Obs.accepted 6 ∧
      B4.obs (B6.W.ownStore ++ [Corpus.Op.write 0 [0]]) =
          B4.Obs.stopped 4 Corpus.Verdict.reject ∧
        B4.obs (B6.W.rederived ++ [Corpus.Op.write 0 [0]]) =
            B4.Obs.stopped 6 Corpus.Verdict.reject ∧
          B4.obs
                (B6.W.ownStore ++
                  [Corpus.Op.read 2 [0], Corpus.Op.release 2, Corpus.Op.write 0 [0]]) =
              B4.Obs.accepted 7 ∧
            B4.obs
                (B6.W.rederived ++
                  [Corpus.Op.read 3 [0], Corpus.Op.release 3, Corpus.Op.write 0 [0]]) =
              B4.Obs.accepted 9
```

**A759** `own_storage_is_one_derivation_and_its_store` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.own_storage_is_one_derivation_and_its_store :
  List.map (fun x => x.op)
        (B6.elabLit6 0 0 0
          [B6.LField.obs (B6.SRef.abs 0) []
              [B6.SRef.abs 0] (B6.SRef.abs 1)
              (B6.SRef.abs 1)]) =
      [B4.KOp.derive (B6.SRef.abs 0) [B6.SRef.abs 0]
          B4.KMode.observe,
        B4.KOp.store (B6.SRef.auth 0 0)
          (B6.SRef.abs 1)] ∧
    List.map (fun x => x.role)
          (B6.elabLit6 0 0 0
            [B6.LField.obs (B6.SRef.abs 0) []
                [B6.SRef.abs 0] (B6.SRef.abs 1)
                (B6.SRef.abs 1)]) =
        [B6.SRole.acquire { proto := 0, act := 0, occ := 0 },
          B6.SRole.ownEnd { proto := 0, act := 0, occ := 0 }
            B6.EndKind6.store] ∧
      B6.W.ck
          [Corpus.Op.enter [] [B2.Lot14.lf, B2.Lot14.lf],
            Corpus.Op.write 0 [0]]
          (B6.elabLit6 0 0 0
            [B6.LField.obs (B6.SRef.abs 0) []
                [B6.SRef.abs 0] (B6.SRef.abs 1)
                (B6.SRef.abs 1)])
          [{ key := { proto := 0, act := 0, occ := 0 }, leaf := 1 }] =
        some (2, B6.W.SS.done, true, true, true)
```

**A760** `own_storage_four_rows` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.own_storage_four_rows :
  B6.W.ck B6.W.twoSources
        (B6.elabLit6 0 0 0 B6.W.ordA)
        [{ key := { proto := 0, act := 0, occ := 0 }, leaf := 3 },
          { key := { proto := 0, act := 0, occ := 1 }, leaf := 4 }] =
      some (4, B6.W.SS.done, true, true, true) ∧
    B6.W.ck B6.W.twoSources B6.W.crossed
          [{ key := { proto := 0, act := 0, occ := 0 }, leaf := 3 },
            { key := { proto := 0, act := 0, occ := 1 }, leaf := 4 }] =
        some (4, B6.W.SS.done, true, true, false) ∧
      Option.map B6.W.kopsOf
            (B6.stB B6.W.twoSources B6.W.crossed) =
          some
            [B4.KOp.derive 0 [0] B4.KMode.observe,
              B4.KOp.derive 1 [1] B4.KMode.observe,
              B4.KOp.store 3 4, B4.KOp.store 4 3] ∧
        B6.W.ck B6.W.twoSources B6.W.provider
              [{ key := { proto := 0, act := 0, occ := 0 }, leaf := 3 },
                { key := { proto := 0, act := 0, occ := 1 }, leaf := 4 }] =
            some (4, B6.W.SS.done, true, false, true) ∧
          B6.W.ck B6.W.twoSources
              (B6.elabLit6 0 0 0 B6.W.indep)
              [{ key := { proto := 0, act := 0, occ := 1 }, leaf := 3 }] =
            some (3, B6.W.SS.done, true, true, true)
```

**A761** `refused_own_storage_request_corresponds` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.refused_own_storage_request_corresponds :
  B6.W.ck B6.W.twoSources
        (B6.elabLit6 0 0 0 [B6.W.selfF])
        [{ key := { proto := 0, act := 0, occ := 0 }, leaf := 3 }] =
      some
        (1,
          B6.W.SS.refused (B4.KOp.store 3 3)
            B6.RV.reject,
          true, true, true) ∧
    B6.W.ck B6.W.twoSources
        (B6.elabLit6 0 0 0
          [B6.LField.obs (B6.SRef.abs 2) []
              [B6.SRef.abs 4] (B6.SRef.abs 3)
              (B6.SRef.abs 2)])
        [{ key := { proto := 0, act := 0, occ := 0 }, leaf := 3 }] =
      some (2, B6.W.SS.done, true, true, true)
```

**A762** `interrupted_literal_owes_no_storage` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.interrupted_literal_owes_no_storage :
  B6.W.ck B6.W.twoSources
        (B6.elabLitInt 0 0 0
          [B6.W.obsF 0 3 2,
            B6.LField.nested
              [{
                  op :=
                    B4.KOp.write (B6.SRef.abs 1)
                      [B6.SRef.abs 1],
                  role := B6.SRole.other,
                  wit :=
                    [{ auth := B6.SRef.abs 1, route := [],
                        mode := B4.KMode.modify,
                        fp := [B6.SRef.abs 1] }] }],
            B6.W.obsF 1 4 2]
          1 1)
        [{ key := { proto := 0, act := 0, occ := 0 }, leaf := 3 }] =
      some (3, B6.W.SS.done, true, true, true) ∧
    Option.map B6.W.kopsOf
        (B6.stB B6.W.twoSources
          (B6.elabLitInt 0 0 0
            [B6.W.obsF 0 3 2,
              B6.LField.nested
                [{
                    op :=
                      B4.KOp.write (B6.SRef.abs 1)
                        [B6.SRef.abs 1],
                    role := B6.SRole.other,
                    wit :=
                      [{ auth := B6.SRef.abs 1, route := [],
                          mode := B4.KMode.modify,
                          fp := [B6.SRef.abs 1] }] }],
              B6.W.obsF 1 4 2]
            1 1)) =
      some
        [B4.KOp.derive 0 [0] B4.KMode.observe,
          B4.KOp.write 1 [1], B4.KOp.release 3]
```

**A763** `modify_pointer_field_replaces_its_reservation` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.modify_pointer_field_replaces_its_reservation :
  B4.obs
        (B6.W.oneSource ++
          [Corpus.Op.derive 0 [0] Access.Mode.observe, Corpus.Op.release 2,
            Corpus.Op.derive 0 [0] Access.Mode.modify, Corpus.Op.store 3 2,
            Corpus.Op.write 3 [0]]) =
      B4.Obs.accepted 7 ∧
    B4.obs
          (B6.W.oneSource ++
            [Corpus.Op.derive 0 [0] Access.Mode.observe,
              Corpus.Op.derive 0 [0] Access.Mode.modify]) =
        B4.Obs.stopped 3 Corpus.Verdict.reject ∧
      B4.obs
            (B6.W.oneSource ++
              [Corpus.Op.derive 0 [0] Access.Mode.observe,
                Corpus.Op.derive 0 [0] Access.Mode.observe,
                Corpus.Op.release 2, Corpus.Op.release 3,
                Corpus.Op.derive 0 [0] Access.Mode.modify,
                Corpus.Op.derive 0 [0] Access.Mode.modify]) =
          B4.Obs.stopped 7 Corpus.Verdict.reject ∧
        B4.obs
              (B6.W.oneSource ++
                [Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.release 3,
                  Corpus.Op.derive 0 [0] Access.Mode.modify]) =
            B4.Obs.stopped 5 Corpus.Verdict.reject ∧
          B4.obs
              (B6.W.oneSource ++
                [Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.derive 0 [0] Access.Mode.observe,
                  Corpus.Op.release 3, Corpus.Op.release 2, Corpus.Op.write 0 [0]]) =
            B4.Obs.accepted 7
```

**A764** `elaborated_replacements_first_refusals` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.elaborated_replacements_first_refusals :
  B6.W.ck B6.W.twoSources
        (B6.elabLit6 0 0 0 [B6.W.mutF 0 3 2]) [] =
      some (4, B6.W.SS.done, true, true, true) ∧
    B6.W.ck B6.W.twoSources
          (B6.elabLit6 0 0 0
            [B6.W.mutF 0 3 2, B6.W.mutF 0 4 2])
          [] =
        some
          (5,
            B6.W.SS.refused
              (B4.KOp.derive 0 [0] B4.KMode.modify)
              B6.RV.reject,
            true, true, true) ∧
      B6.W.ck B6.W.twoSources
            (B6.elabLit6 0 0 0
              [B6.W.obsF 0 3 2, B6.W.mutF 0 4 2])
            [] =
          some
            (3,
              B6.W.SS.refused
                (B4.KOp.derive 0 [0] B4.KMode.modify)
                B6.RV.reject,
              true, true, true) ∧
        B6.W.ck B6.W.twoSources
              (B6.elabLit6 0 0 0
                [B6.W.mutF 0 3 2, B6.W.obsF 0 4 2])
              [] =
            some
              (3,
                B6.W.SS.refused
                  (B4.KOp.derive 0 [0] B4.KMode.modify)
                  B6.RV.reject,
                true, true, true) ∧
          B6.W.ck B6.W.twoSources
                (B6.elabLit6 0 0 0
                  [B6.W.moveF 0 3 2, B6.W.obsF 0 4 2])
                [] =
              some
                (3,
                  B6.W.SS.refused
                    (B4.KOp.derive 0 [0] B4.KMode.modify)
                    B6.RV.reject,
                  true, true, true) ∧
            B6.W.ck B6.W.twoSources
                (B6.elabLit6 0 0 0
                  [B6.W.mutF 0 3 2, B6.W.mutF 1 4 2])
                [] =
              some (8, B6.W.SS.done, true, true, true)
```

**A765** `disjoint_parts_and_partial_transfers` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.disjoint_parts_and_partial_transfers :
  B4.obs B6.W.preParts = B4.Obs.accepted 3 ∧
    B6.W.ck B6.W.preParts
          (B6.elabLit6 0 0 0
            [B6.LField.mut (B6.SRef.abs 2) []
                [B6.SRef.abs 1] (B6.SRef.abs 4)
                (B6.SRef.abs 1),
              B6.LField.mut (B6.SRef.abs 3) []
                [B6.SRef.abs 2] (B6.SRef.abs 5)
                (B6.SRef.abs 1)])
          [] =
        some (8, B6.W.SS.done, true, true, true) ∧
      B6.W.ck B6.W.preParts
            (B6.elabLit6 0 0 0
              [B6.LField.mut (B6.SRef.abs 2) []
                  [B6.SRef.abs 1] (B6.SRef.abs 4)
                  (B6.SRef.abs 1),
                B6.LField.mut (B6.SRef.abs 2) []
                  [B6.SRef.abs 1] (B6.SRef.abs 5)
                  (B6.SRef.abs 1)])
            [] =
          some
            (5,
              B6.W.SS.refused
                (B4.KOp.derive 2 [1] B4.KMode.modify)
                B6.RV.reject,
              true, true, true) ∧
        B4.obs
              [Corpus.Op.enter []
                  [B2.Lot14.lf, B2.Lot14.pt 0,
                    B2.Lot14.pt 0, B2.Lot14.lf,
                    B2.Lot14.pt 3, B2.Lot14.pt 3],
                Corpus.Op.write 0 [1], Corpus.Op.transfer 0 3] =
            B4.Obs.stopped 2 Corpus.Verdict.reject ∧
          B4.obs
              [Corpus.Op.enter []
                  [B2.Lot14.lf, B2.Lot14.pt 0,
                    B2.Lot14.pt 0, B2.Lot14.lf,
                    B2.Lot14.pt 3, B2.Lot14.pt 3],
                Corpus.Op.write 0 [1], Corpus.Op.transfer 1 4] =
            B4.Obs.accepted 3
```

**A766** `nested_production_does_not_shift_the_identities` — `LitWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.nested_production_does_not_shift_the_identities :
  B4.obs
        (B5.W.litOps
          [B5.Field.move 0 [0] 0 2,
            B5.Field.nested (B6.W.balanced5 5),
            B5.Field.move 1 [1] 1 3]) =
      B4.Obs.stopped 8 Corpus.Verdict.reject ∧
    B6.W.ck B5.W.pre
          (B6.elabLit6 0 0 0
            [B6.W.mvF 0 2,
              B6.LField.nested B6.W.bal,
              B6.W.mvF 1 3])
          [] =
        some (10, B6.W.SS.done, true, true, true) ∧
      Option.map B6.W.kopsOf
          (B6.stB B5.W.pre
            (B6.elabLit6 0 0 0
              [B6.W.mvF 0 2,
                B6.LField.nested B6.W.bal,
                B6.W.mvF 1 3])) =
        some
          [B4.KOp.derive 0 [0] B4.KMode.observe,
            B4.KOp.derive 1 [1] B4.KMode.observe,
            B4.KOp.release 5,
            B4.KOp.derive 1 [1] B4.KMode.observe,
            B4.KOp.release 4, B4.KOp.release 6,
            B4.KOp.derive 0 [0] B4.KMode.modify,
            B4.KOp.derive 1 [1] B4.KMode.modify,
            B4.KOp.transfer 0 2, B4.KOp.transfer 1 3]
```

**A767** `interrupted_environment_withdraws_its_reservations` — `InterruptWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.interrupted_environment_withdraws_its_reservations :
  B6.W.ck B6.W.preInt
        (B6.elabLitInt 0 0 0 B6.W.fsI 2 9) [] =
      some (13, B6.W.SS.done, true, true, true) ∧
    Option.map B6.W.kopsOf
          (B6.stB B6.W.preInt
            (B6.elabLitInt 0 0 0 B6.W.fsI 2 9)) =
        some
          [B4.KOp.derive 0 [0] B4.KMode.observe,
            B4.KOp.derive 1 [1] B4.KMode.observe,
            B4.KOp.derive 2 [2] B4.KMode.modify,
            B4.KOp.derive 3 [3] B4.KMode.modify,
            B4.KOp.enter [7, 8]
              [B2.Lot14.lf, B2.Lot14.lf],
            B4.KOp.write 9 [8], B4.KOp.write 10 [9],
            B4.KOp.transfer 8 2, B4.KOp.transfer 9 3,
            B4.KOp.exit, B4.KOp.read 2 [2],
            B4.KOp.release 6, B4.KOp.release 5] ∧
      Option.map
            (fun t =>
              B4.obs
                (B6.W.preInt ++ B6.W.opsOf t ++
                  [Corpus.Op.write 0 [0], Corpus.Op.write 1 [1]]))
            (B6.stB B6.W.preInt
              (B6.elabLitInt 0 0 0 B6.W.fsI 2 9)) =
          some (B4.Obs.accepted 18) ∧
        B6.W.ck B6.W.preInt
            (B6.elabLit6 0 0 0 B6.W.fsI) [] =
          some (17, B6.W.SS.done, true, true, true)
```

**A768** `consumption_by_a_nested_call_survives_the_error` — `InterruptWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.consumption_by_a_nested_call_survives_the_error :
  B6.W.ck B6.W.preInt
        (B6.elabLitInt 0 0 0 B6.W.fsT 2 9) [] =
      some (15, B6.W.SS.done, true, true, true) ∧
    Option.map (fun t => Option.map (fun x => x.fst.op) t.steps.getLast?)
          (B6.stB B6.W.preInt
            (B6.elabLitInt 0 0 0 B6.W.fsT 2 9)) =
        some (some (B4.KOp.release 5)) ∧
      Option.map
          (fun t =>
            (B4.obs
                (B6.W.preInt ++ B6.W.opsOf t ++
                  [Corpus.Op.read 1 [1]]),
              B4.obs
                (B6.W.preInt ++ B6.W.opsOf t ++
                  [Corpus.Op.write 0 [0]])))
          (B6.stB B6.W.preInt
            (B6.elabLitInt 0 0 0 B6.W.fsT 2 9)) =
        some
          (B4.Obs.stopped 18 Corpus.Verdict.reject,
            B4.Obs.accepted 19)
```

**A769** `completed_nested_literal_keeps_its_capture` — `InterruptWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.completed_nested_literal_keeps_its_capture :
  B6.W.ck B6.W.preInt
        (B6.elabLitInt 0 0 0 B6.W.fsS 2 9)
        [{ key := { proto := 1, act := 0, occ := 0 }, leaf := 6 }] =
      some (13, B6.W.SS.done, true, true, true) ∧
    Option.map
        (fun t =>
          (B4.obs
              (B6.W.preInt ++ B6.W.opsOf t ++
                [Corpus.Op.write 1 [1]]),
            B4.obs
              (B6.W.preInt ++ B6.W.opsOf t ++
                [Corpus.Op.endUse 4, Corpus.Op.write 1 [1]]),
            B4.obs
              (B6.W.preInt ++ B6.W.opsOf t ++
                [Corpus.Op.write 0 [0]])))
        (B6.stB B6.W.preInt
          (B6.elabLitInt 0 0 0 B6.W.fsS 2 9)) =
      some
        (B4.Obs.stopped 16 Corpus.Verdict.reject,
          B4.Obs.accepted 18, B4.Obs.accepted 17)
```

**A770** `elabInvoke_eq` — `Invoke` — axiomes `#[propext]` — modules : B4, B6

```lean
B6.elabInvoke_eq (n : Nat) (e : B4.Env) (c : B4.Ctx)
  (r : B6.RecvMode) (env : B4.Desig)
  (args : List B4.Operand) (impl : List B4.Impl)
  (dest : Option B4.Desig) (callee : B4.Callee) :
  B6.elabInvoke n e c r env args impl dest callee =
    B4.elabCall n e c
      (B4.Site.mk
        (B4.Operand.mk 0 (B6.recvPMode r)
            (B4.Arg.desig env) ::
          args)
        impl dest)
      callee
```

**A771** `captured_modify_needs_modify_on_its_holder` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.captured_modify_needs_modify_on_its_holder :
  B4.obs (B6.W.captured ++ [Corpus.Op.write 2 [0]]) =
      B4.Obs.accepted 5 ∧
    B4.obs (B6.W.captured ++ [Corpus.Op.write 0 [0]]) =
        B4.Obs.stopped 4 Corpus.Verdict.reject ∧
      B4.obs (B6.W.captured ++ [Corpus.Op.read 0 [0]]) =
          B4.Obs.stopped 4 Corpus.Verdict.reject ∧
        B4.obs
              (B6.W.captured ++
                [Corpus.Op.derive 1 [1] Access.Mode.observe,
                  Corpus.Op.enter [3] [], Corpus.Op.read 2 [0]]) =
            B4.Obs.accepted 7 ∧
          B4.obs
                (B6.W.captured ++
                  [Corpus.Op.derive 1 [1] Access.Mode.observe,
                    Corpus.Op.enter [3] [], Corpus.Op.write 2 [0]]) =
              B4.Obs.stopped 6 Corpus.Verdict.reject ∧
            B4.obs
                (B6.W.captured ++
                  [Corpus.Op.derive 1 [1] Access.Mode.modify,
                    Corpus.Op.enter [3] [], Corpus.Op.write 2 [0], Corpus.Op.read 2 [0],
                    Corpus.Op.exit, Corpus.Op.write 2 [0]]) =
              B4.Obs.accepted 10
```

**A772** `derivative_cannot_enter_with_the_holder_of_its_origin` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.derivative_cannot_enter_with_the_holder_of_its_origin :
  B4.obs B6.W.lent = B4.Obs.accepted 6 ∧
    B4.obs (B6.W.lent ++ [Corpus.Op.enter [4, 5] []]) =
        B4.Obs.stopped 6 Corpus.Verdict.reject ∧
      B4.obs
            (B6.W.lent ++ [Corpus.Op.enter [4] [], Corpus.Op.write 4 [0]]) =
          B4.Obs.accepted 8 ∧
        B4.obs
              (B6.W.lent ++
                [Corpus.Op.derive 2 [2] Access.Mode.observe,
                  Corpus.Op.enter [4, 6] [], Corpus.Op.write 4 [0]]) =
            B4.Obs.accepted 9 ∧
          B4.obs
              (B6.W.lent ++
                [Corpus.Op.enter [5] [], Corpus.Op.read 3 [0]]) =
            B4.Obs.stopped 7 Corpus.Verdict.reject
```

**A773** `captured_global_is_exercised_through_the_environment` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.captured_global_is_exercised_through_the_environment :
  B6.W.gobs
        (B6.W.overGlobal ++
          [Corpus.Op.derive 2 [1] Access.Mode.modify,
            Corpus.Op.enter [4] [], Corpus.Op.write 3 [0], Corpus.Op.exit,
            Corpus.Op.derive 2 [1] Access.Mode.modify,
            Corpus.Op.enter [5] [], Corpus.Op.write 3 [0], Corpus.Op.exit]) =
      B4.Obs.accepted 13 ∧
    B6.W.gobs
          (B6.W.overGlobal ++
            [Corpus.Op.derive 2 [1] Access.Mode.modify,
              Corpus.Op.enter [4] [],
              Corpus.Op.derive 4 [1] Access.Mode.modify,
              Corpus.Op.enter [5] [], Corpus.Op.write 3 [0], Corpus.Op.exit,
              Corpus.Op.exit]) =
        B4.Obs.accepted 12 ∧
      B6.W.gobs
            (B6.W.overGlobal ++
              [Corpus.Op.enter [] [], Corpus.Op.write 3 [0]]) =
          B4.Obs.stopped 6 Corpus.Verdict.reject ∧
        B6.W.gobs
              (B6.W.overGlobal ++
                [Corpus.Op.enter [] [], Corpus.Op.write 0 [0]]) =
            B4.Obs.stopped 6 Corpus.Verdict.reject ∧
          B6.W.gobs
                (B6.W.overGlobal ++
                  [Corpus.Op.enter [] [], Corpus.Op.write 1 [0]]) =
              B4.Obs.stopped 6 Corpus.Verdict.reject ∧
            B6.W.gobs
                  (B6.W.overGlobal ++
                    [Corpus.Op.derive 3 [0] Access.Mode.modify,
                      Corpus.Op.enter [4] [], Corpus.Op.write 4 [0], Corpus.Op.exit]) =
                B4.Obs.accepted 9 ∧
              B6.W.gobs
                    (B6.W.overGlobal ++
                      [Corpus.Op.derive 3 [0] Access.Mode.modify,
                        Corpus.Op.derive 2 [1] Access.Mode.modify,
                        Corpus.Op.enter [4, 5] []]) =
                  B4.Obs.stopped 7 Corpus.Verdict.reject ∧
                B6.W.gobs
                    (B6.W.overGlobal ++
                      [Corpus.Op.derive 3 [0] Access.Mode.modify,
                        Corpus.Op.derive 2 [1] Access.Mode.observe,
                        Corpus.Op.enter [4, 5] []]) =
                  B4.Obs.stopped 7 Corpus.Verdict.reject
```

**A774** `derivative_enters_with_the_other_part_only` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.derivative_enters_with_the_other_part_only :
  B4.obs
        (B6.W.parts ++ [Corpus.Op.enter [3] [], Corpus.Op.write 3 [0]]) =
      B4.Obs.accepted 7 ∧
    B4.obs
          (B6.W.parts ++
            [Corpus.Op.derive 1 [3] Access.Mode.observe,
              Corpus.Op.enter [3, 4] [], Corpus.Op.write 3 [0]]) =
        B4.Obs.accepted 8 ∧
      B4.obs
            (B6.W.parts ++
              [Corpus.Op.derive 1 [2] Access.Mode.observe,
                Corpus.Op.enter [3, 4] []]) =
          B4.Obs.stopped 6 Corpus.Verdict.reject ∧
        B4.obs
            (B6.W.parts ++
              [Corpus.Op.derive 1 [2, 3] Access.Mode.modify,
                Corpus.Op.enter [3, 4] []]) =
          B4.Obs.stopped 6 Corpus.Verdict.reject
```

**A775** `consuming_invocation_moves_the_capture_into_the_callee` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.consuming_invocation_moves_the_capture_into_the_callee :
  B4.obs B6.W.consumed = B4.Obs.accepted 11 ∧
    B4.obs (B6.W.consumed ++ [Corpus.Op.write 0 [0]]) =
        B4.Obs.accepted 12 ∧
      B4.obs (B6.W.consumed ++ [Corpus.Op.write 2 [0]]) =
          B4.Obs.stopped 11 Corpus.Verdict.reject ∧
        B4.obs
              (B6.W.consumed ++
                [Corpus.Op.derive 1 [1] Access.Mode.observe,
                  Corpus.Op.release 6,
                  Corpus.Op.derive 1 [1] Access.Mode.modify,
                  Corpus.Op.enter [7] [B2.Lot14.lf],
                  Corpus.Op.transfer 1 2]) =
            B4.Obs.stopped 15 Corpus.Verdict.reject ∧
          B6.W.gobs
              [Corpus.Op.derive 0 [0] Access.Mode.modify,
                Corpus.Op.enter [1] [B2.Lot14.lf], Corpus.Op.write 1 [0],
                Corpus.Op.derive 1 [0] Access.Mode.modify,
                Corpus.Op.store 3 1,
                Corpus.Op.derive 2 [1] Access.Mode.modify,
                Corpus.Op.enter [4] [B2.Lot14.lf], Corpus.Op.transfer 1 2,
                Corpus.Op.write 3 [0], Corpus.Op.exit, Corpus.Op.write 1 [0]] =
            B4.Obs.accepted 11
```

**A776** `second_invocation_depends_on_what_the_result_covers` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.second_invocation_depends_on_what_the_result_covers :
  B4.obs
        (B6.W.invoked ++
          [Corpus.Op.derive 1 [1] Access.Mode.observe,
            Corpus.Op.enter [9] [], Corpus.Op.read 4 [0], Corpus.Op.exit]) =
      B4.Obs.accepted 15 ∧
    B4.obs
          (B6.W.invoked ++
            [Corpus.Op.derive 1 [1] Access.Mode.modify,
              Corpus.Op.enter [9] [], Corpus.Op.exit]) =
        B4.Obs.accepted 14 ∧
      B4.obs
            (B6.W.invokedOnValue ++
              [Corpus.Op.derive 1 [1] Access.Mode.observe,
                Corpus.Op.enter [8] [], Corpus.Op.read 8 [1], Corpus.Op.exit]) =
          B4.Obs.accepted 14 ∧
        B4.obs
              (B6.W.invokedOnValue ++
                [Corpus.Op.derive 1 [1] Access.Mode.modify]) =
            B4.Obs.stopped 10 Corpus.Verdict.reject ∧
          B4.obs
              (B6.W.invokedOnValue ++
                [Corpus.Op.release 7,
                  Corpus.Op.derive 1 [1] Access.Mode.modify,
                  Corpus.Op.enter [8] [], Corpus.Op.write 8 [1], Corpus.Op.exit]) =
            B4.Obs.accepted 15
```

**A777** `outside_right_on_an_argument_blocks_the_second_invocation` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.outside_right_on_an_argument_blocks_the_second_invocation :
  B4.obs B6.W.withArgument = B4.Obs.accepted 11 ∧
    B4.obs
          (B6.W.withArgument ++
            [Corpus.Op.derive 1 [1] Access.Mode.observe,
              Corpus.Op.derive 2 [2] Access.Mode.modify,
              Corpus.Op.enter [7, 8] [], Corpus.Op.write 8 [2], Corpus.Op.exit]) =
        B4.Obs.accepted 16 ∧
      B4.obs
            (B6.W.withArgument ++
              [Corpus.Op.derive 2 [2] Access.Mode.observe,
                Corpus.Op.store 7 3,
                Corpus.Op.derive 1 [1] Access.Mode.observe,
                Corpus.Op.derive 2 [2] Access.Mode.modify]) =
          B4.Obs.stopped 14 Corpus.Verdict.reject ∧
        B4.obs
              (B6.W.withArgument ++
                [Corpus.Op.derive 2 [2] Access.Mode.observe,
                  Corpus.Op.store 7 3,
                  Corpus.Op.derive 1 [1] Access.Mode.observe,
                  Corpus.Op.read 8 [1]]) =
            B4.Obs.accepted 15 ∧
          B4.obs
              (B6.W.withArgument ++
                [Corpus.Op.derive 2 [2] Access.Mode.observe,
                  Corpus.Op.store 7 3, Corpus.Op.release 7,
                  Corpus.Op.derive 1 [1] Access.Mode.observe,
                  Corpus.Op.derive 2 [2] Access.Mode.modify,
                  Corpus.Op.enter [8, 9] [], Corpus.Op.write 9 [2], Corpus.Op.exit]) =
            B4.Obs.accepted 19
```

**A778** `observing_derivative_enters_with_the_holder_of_its_origin` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.observing_derivative_enters_with_the_holder_of_its_origin :
  B4.obs
        (B6.W.partsObserved ++
          [Corpus.Op.derive 1 [2] Access.Mode.observe,
            Corpus.Op.enter [3, 4] [], Corpus.Op.read 3 [0]]) =
      B4.Obs.accepted 8 ∧
    B4.obs
        (B6.W.partsObserved ++
          [Corpus.Op.derive 1 [2] Access.Mode.modify,
            Corpus.Op.enter [3, 4] []]) =
      B4.Obs.accepted 7
```

**A779** `write_through_two_holders_needs_modify_on_each_link` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.write_through_two_holders_needs_modify_on_each_link :
  B4.obs (B6.W.chained ++ [Corpus.Op.write 3 [0]]) =
      B4.Obs.accepted 7 ∧
    B4.obs
          (B6.W.chained ++
            [Corpus.Op.derive 2 [2] Access.Mode.modify,
              Corpus.Op.enter [5] [], Corpus.Op.write 3 [0], Corpus.Op.exit]) =
        B4.Obs.accepted 10 ∧
      B4.obs
            (B6.W.chained ++
              [Corpus.Op.derive 2 [2] Access.Mode.observe,
                Corpus.Op.enter [5] [], Corpus.Op.read 3 [0], Corpus.Op.write 3 [0]]) =
          B4.Obs.stopped 9 Corpus.Verdict.reject ∧
        B4.obs
            (B6.W.chainedObserved ++
              [Corpus.Op.derive 2 [2] Access.Mode.modify,
                Corpus.Op.enter [5] [], Corpus.Op.read 3 [0], Corpus.Op.write 3 [0]]) =
          B4.Obs.stopped 9 Corpus.Verdict.reject
```

**A780** `receiver_rows_on_elaborated_invocations` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.receiver_rows_on_elaborated_invocations :
  Option.map B6.W.kopsOf
        (B6.stB B6.W.preB
          (B6.elabLit6 0 0 0 [B6.W.fObs])) =
      some
        [B4.KOp.derive 0 [0] B4.KMode.observe,
          B4.KOp.store 2 2] ∧
    Option.map B6.W.kopsOf
          (B6.stB B6.W.preB
            (B6.elabLit6 0 0 0 [B6.W.fMut])) =
        some
          [B4.KOp.derive 0 [0] B4.KMode.observe,
            B4.KOp.release 2,
            B4.KOp.derive 0 [0] B4.KMode.modify,
            B4.KOp.store 3 2] ∧
      B6.formOK
            (B6.W.siteC (B6.Init.obs { decl := 0, act := 0 }))
            (B6.W.bodyR false) B6.RecvMode.observe =
          true ∧
        B6.W.ob B6.W.L0 B6.W.envObs
              (B6.W.call0 B6.W.L0 B6.W.envObs
                B6.RecvMode.observe B6.W.envD
                [B6.W.rd (B4.Ref.abs 2)
                    [B4.Ref.abs 0]]) =
            some
              ([B4.KOp.derive 1 [2] B4.KMode.observe,
                  B4.KOp.enter [3] [], B4.KOp.read 2 [0],
                  B4.KOp.exit],
                B4.Obs.accepted 8) ∧
          B6.formOK
                (B6.W.siteC (B6.Init.mut { decl := 0, act := 0 }))
                (B6.W.bodyR false) B6.RecvMode.observe =
              true ∧
            B6.W.vd B6.W.L0 B6.W.envMut
                  (B6.W.call0 B6.W.L0 B6.W.envMut
                    B6.RecvMode.observe B6.W.envD
                    [B6.W.rd (B4.Ref.abs 3)
                        [B4.Ref.abs 0]]) =
                some (B4.Obs.accepted 10) ∧
              B6.formOK
                    (B6.W.siteC
                      (B6.Init.mut { decl := 0, act := 0 }))
                    (B6.W.bodyR true) B6.RecvMode.observe =
                  false ∧
                B6.W.vd B6.W.L0 B6.W.envMut
                      (B6.W.call0 B6.W.L0
                        B6.W.envMut B6.RecvMode.observe
                        B6.W.envD
                        [B6.W.wr (B4.Ref.abs 3)
                            [B4.Ref.abs 0]]) =
                    some (B4.Obs.stopped 8 Corpus.Verdict.reject) ∧
                  B6.formOK
                        (B6.W.siteC
                          (B6.Init.mut { decl := 0, act := 0 }))
                        (B6.W.bodyR true) B6.RecvMode.modify =
                      true ∧
                    B6.W.ob B6.W.L0 B6.W.envMut
                          (B6.W.call0 B6.W.L0
                            B6.W.envMut B6.RecvMode.modify
                            B6.W.envD
                            [B6.W.wr (B4.Ref.abs 3)
                                [B4.Ref.abs 0]]) =
                        some
                          ([B4.KOp.derive 1 [2] B4.KMode.observe,
                              B4.KOp.release 4,
                              B4.KOp.derive 1 [2] B4.KMode.modify,
                              B4.KOp.enter [5] [],
                              B4.KOp.write 3 [0], B4.KOp.exit],
                            B4.Obs.accepted 12) ∧
                      B6.formOK
                            (B6.W.siteC
                              (B6.Init.obs { decl := 0, act := 0 }))
                            (B6.W.bodyR true) B6.RecvMode.modify =
                          false ∧
                        B6.W.vd B6.W.L0 B6.W.envObs
                              (B6.W.call0 B6.W.L0
                                B6.W.envObs B6.RecvMode.modify
                                B6.W.envD
                                [B6.W.wr (B4.Ref.abs 2)
                                    [B4.Ref.abs 0]]) =
                            some (B4.Obs.stopped 8 Corpus.Verdict.reject) ∧
                          Option.map (fun x => List.map (fun x => x.op) x.fst)
                              (B4.elabCall 1 (B4.Env.top 0)
                                { nA := 0, nP := 0, nF := 0 }
                                (B4.Site.mk [] [] none)
                                (B4.Callee.mk [] [] [] [] none)) =
                            some [B4.KOp.enter [] [], B4.KOp.exit]
```

**A781** `holder_chain_on_elaborated_invocations` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.holder_chain_on_elaborated_invocations :
  B6.W.vd B6.W.L0 B6.W.chM
        (B6.W.call0 B6.W.L0 B6.W.chM
          B6.RecvMode.modify B6.W.env2
          [B6.W.wr (B4.Ref.abs 4) [B4.Ref.abs 0]]) =
      some (B4.Obs.accepted 16) ∧
    B6.W.vd B6.W.L0 B6.W.chM
          (B6.W.call0 B6.W.L0 B6.W.chM
            B6.RecvMode.observe B6.W.env2
            [B6.W.rd (B4.Ref.abs 4)
                [B4.Ref.abs 0]]) =
        some (B4.Obs.accepted 14) ∧
      B6.W.vd B6.W.L0 B6.W.chM
            (B6.W.call0 B6.W.L0 B6.W.chM
              B6.RecvMode.observe B6.W.env2
              [B6.W.rd (B4.Ref.abs 4)
                  [B4.Ref.abs 0],
                B6.W.wr (B4.Ref.abs 4)
                  [B4.Ref.abs 0]]) =
          some (B4.Obs.stopped 13 Corpus.Verdict.reject) ∧
        B6.W.vd B6.W.L0 B6.W.chO
            (B6.W.call0 B6.W.L0 B6.W.chO
              B6.RecvMode.modify B6.W.env2
              [B6.W.rd (B4.Ref.abs 4)
                  [B4.Ref.abs 0],
                B6.W.wr (B4.Ref.abs 4)
                  [B4.Ref.abs 0]]) =
          some (B4.Obs.stopped 13 Corpus.Verdict.reject)
```

**A782** `consuming_invocation_on_an_elaborated_plan` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.consuming_invocation_on_an_elaborated_plan :
  B6.W.ob B6.W.L0 B6.W.envMut
        (B6.W.mv B6.W.L0 B6.W.envMut
          B6.W.envD none []
          [B6.W.wr (B4.Ref.abs 3) [B4.Ref.abs 0]]
          none) =
      some
        ([B4.KOp.derive 1 [2] B4.KMode.observe,
            B4.KOp.release 4,
            B4.KOp.derive 1 [2] B4.KMode.modify,
            B4.KOp.enter [5] [(none, 0), (some 3, 0)],
            B4.KOp.transfer 1 3, B4.KOp.write 3 [0],
            B4.KOp.exit],
          B4.Obs.accepted 13) ∧
    B4.observe B2.Lot14.kB B6.W.L0
          (B6.W.a1 ++ [Corpus.Op.write 0 [0]]) =
        B4.Obs.accepted 14 ∧
      B4.observe B2.Lot14.kB B6.W.L0
            (B6.W.a1 ++ [Corpus.Op.write 3 [0]]) =
          B4.Obs.stopped 13 Corpus.Verdict.reject ∧
        B4.observe B2.Lot14.kB B6.W.L0
              (B6.W.a1 ++ [Corpus.Op.read 1 [2]]) =
            B4.Obs.stopped 13 Corpus.Verdict.reject ∧
          B6.W.ob B6.W.L0 B6.W.a1
                (B6.W.mv B6.W.L0 B6.W.a1
                  B6.W.envD none []
                  [B6.W.wr (B4.Ref.abs 3)
                      [B4.Ref.abs 0]]
                  none) =
              some
                ([B4.KOp.derive 1 [2] B4.KMode.observe,
                    B4.KOp.release 7,
                    B4.KOp.derive 1 [2] B4.KMode.modify,
                    B4.KOp.enter [8] [(none, 0), (some 5, 0)],
                    B4.KOp.transfer 1 5, B4.KOp.write 3 [0],
                    B4.KOp.exit],
                  B4.Obs.stopped 17 Corpus.Verdict.reject) ∧
            Option.map B6.W.kopsOf
                  (B6.stB B6.W.a1
                    (B6.elabLit6 1 0 0 [B6.W.fMut])) =
                some
                  [B4.KOp.derive 0 [0] B4.KMode.observe,
                    B4.KOp.release 7,
                    B4.KOp.derive 0 [0] B4.KMode.modify,
                    B4.KOp.store 8 2] ∧
              B6.W.vd B6.W.L0 B6.W.a1r
                  (B6.W.mv B6.W.L0 B6.W.a1r
                    B6.W.envD none []
                    [B6.W.wr (B4.Ref.abs 8)
                        [B4.Ref.abs 0]]
                    none) =
                some (B4.Obs.accepted 24)
```

**A783** `second_consuming_transfer_discriminated` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.second_consuming_transfer_discriminated :
  B4.obs
        (B6.W.consumed ++
          [Corpus.Op.derive 1 [1] Access.Mode.observe, Corpus.Op.release 6,
            Corpus.Op.derive 1 [1] Access.Mode.modify,
            Corpus.Op.enter [7] [B2.Lot14.lf], Corpus.Op.transfer 1 2]) =
      B4.Obs.stopped 15 Corpus.Verdict.reject ∧
    B4.obs
          (B6.W.consumed ++
            [Corpus.Op.derive 1 [1] Access.Mode.observe,
              Corpus.Op.release 6,
              Corpus.Op.derive 1 [1] Access.Mode.modify,
              Corpus.Op.enter [7] [B2.Lot14.lf], Corpus.Op.transfer 1 3]) =
        B4.Obs.stopped 15 Corpus.Verdict.reject ∧
      B4.obs
            (B6.W.consumed ++
              [Corpus.Op.derive 0 [0] Access.Mode.modify,
                Corpus.Op.store 6 1,
                Corpus.Op.derive 1 [1] Access.Mode.observe,
                Corpus.Op.release 7,
                Corpus.Op.derive 1 [1] Access.Mode.modify,
                Corpus.Op.enter [8] [B2.Lot14.lf], Corpus.Op.transfer 1 3,
                Corpus.Op.write 6 [0], Corpus.Op.exit]) =
          B4.Obs.accepted 20 ∧
        B4.obs
            (B6.W.consumed ++
              [Corpus.Op.derive 0 [0] Access.Mode.modify,
                Corpus.Op.store 6 1,
                Corpus.Op.derive 1 [1] Access.Mode.observe,
                Corpus.Op.release 7,
                Corpus.Op.derive 1 [1] Access.Mode.modify,
                Corpus.Op.enter [8] [B2.Lot14.lf],
                Corpus.Op.transfer 1 2]) =
          B4.Obs.stopped 17 Corpus.Verdict.reject
```

**A784** `delivered_error_does_not_restore_the_receiver` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.delivered_error_does_not_restore_the_receiver :
  B6.W.ob B6.W.L0 B6.W.envE
        B6.W.mvE =
      some
        ([B4.KOp.derive 1 [2] B4.KMode.observe,
            B4.KOp.release 5,
            B4.KOp.derive 1 [2] B4.KMode.modify,
            B4.KOp.derive 2 [3] B4.KMode.modify,
            B4.KOp.enter [6, 7] [(none, 0), (some 4, 0), (none, 0)],
            B4.KOp.transfer 1 4, B4.KOp.write 4 [0],
            B4.KOp.write 9 [6], B4.KOp.transfer 6 3,
            B4.KOp.exit],
          B4.Obs.accepted 16) ∧
    B4.observe B2.Lot14.kB B6.W.L0
          (B6.W.cat B6.W.envE B6.W.mvE ++
            [Corpus.Op.read 2 [3]]) =
        B4.Obs.accepted 17 ∧
      B4.observe B2.Lot14.kB B6.W.L0
            (B6.W.cat B6.W.envE B6.W.mvE ++
              [Corpus.Op.read 1 [2]]) =
          B4.Obs.stopped 16 Corpus.Verdict.reject ∧
        B4.observe B2.Lot14.kB B6.W.L0
            (B6.W.cat B6.W.envE B6.W.mvE ++
              [Corpus.Op.write 0 [0]]) =
          B4.Obs.accepted 17
```

**A785** `whole_environment_does_not_suffice_for_a_second_invocation` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.whole_environment_does_not_suffice_for_a_second_invocation :
  B6.W.vd B6.W.L0 B6.W.w1
        (B6.W.callArg B6.W.w1) =
      some (B4.Obs.accepted 21) ∧
    B6.W.ob B6.W.L0
          (B6.W.w1 ++
            [Corpus.Op.derive 2 [3] Access.Mode.observe,
              Corpus.Op.store 8 4])
          (B6.W.callArg
            (B6.W.w1 ++
              [Corpus.Op.derive 2 [3] Access.Mode.observe,
                Corpus.Op.store 8 4])) =
        some
          ([B4.KOp.derive 1 [2] B4.KMode.observe,
              B4.KOp.derive 2 [3] B4.KMode.observe,
              B4.KOp.release 10,
              B4.KOp.derive 2 [3] B4.KMode.modify,
              B4.KOp.enter [9, 11] [], B4.KOp.read 4 [0],
              B4.KOp.write 11 [3], B4.KOp.exit],
            B4.Obs.stopped 18 Corpus.Verdict.reject) ∧
      B4.observe B2.Lot14.kB B6.W.L0
            (B6.W.w1 ++
              [Corpus.Op.derive 2 [3] Access.Mode.observe,
                Corpus.Op.store 8 4, Corpus.Op.read 4 [0]]) =
          B4.Obs.accepted 16 ∧
        B6.W.vd B6.W.L0
            (B6.W.w1 ++
              [Corpus.Op.derive 2 [3] Access.Mode.observe,
                Corpus.Op.store 8 4, Corpus.Op.release 8])
            (B6.W.callArg
              (B6.W.w1 ++
                [Corpus.Op.derive 2 [3] Access.Mode.observe,
                  Corpus.Op.store 8 4, Corpus.Op.release 8])) =
          some (B4.Obs.accepted 24)
```

**A786** `active_dependent_result_does_not_forbid_a_second_invocation` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.active_dependent_result_does_not_forbid_a_second_invocation :
  B6.W.vd B6.W.L0 B6.W.preR
        (B6.W.resTo B6.W.preR 3 2) =
      some (B4.Obs.accepted 11) ∧
    B6.W.vd B6.W.L0
          (B6.W.cat B6.W.preR
            (B6.W.resTo B6.W.preR 3 2))
          (B6.W.resTo
            (B6.W.cat B6.W.preR
              (B6.W.resTo B6.W.preR 3 2))
            4 3) =
        some (B4.Obs.accepted 18) ∧
      B4.observe B2.Lot14.kB B6.W.L0
          (B6.W.cat
              (B6.W.cat B6.W.preR
                (B6.W.resTo B6.W.preR 3 2))
              (B6.W.resTo
                (B6.W.cat B6.W.preR
                  (B6.W.resTo B6.W.preR 3 2))
                4 3) ++
            [Corpus.Op.write 0 [0]]) =
        B4.Obs.stopped 18 Corpus.Verdict.reject
```

**A787** `receiver_leaf_view_blocks_the_exclusive_acquisition` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.receiver_leaf_view_blocks_the_exclusive_acquisition :
  B6.W.vd B6.W.L0 B6.W.preL
        (B6.W.leafView B6.W.preL 3 2) =
      some (B4.Obs.accepted 13) ∧
    B6.W.ob B6.W.L0 B6.W.l1
          (B6.W.leafView B6.W.l1 4 3) =
        some
          ([B4.KOp.derive 1 [2] B4.KMode.observe,
              B4.KOp.release 9,
              B4.KOp.derive 1 [2] B4.KMode.modify,
              B4.KOp.derive 3 [4] B4.KMode.modify,
              B4.KOp.enter [10, 11] [(none, 0)],
              B4.KOp.write 10 [2],
              B4.KOp.derive 10 [2] B4.KMode.observe,
              B4.KOp.store 13 6, B4.KOp.transfer 6 4,
              B4.KOp.exit],
            B4.Obs.stopped 15 Corpus.Verdict.reject) ∧
      B6.W.vd B6.W.L0
          (B6.W.l1 ++ [Corpus.Op.release 8])
          (B6.W.leafView (B6.W.l1 ++ [Corpus.Op.release 8]) 4
            3) =
        some (B4.Obs.accepted 24)
```

**A788** `source_view_admits_reading_and_stops_the_write` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.source_view_admits_reading_and_stops_the_write :
  B6.W.vd B6.W.L0 B6.W.envS
        (B6.W.srcView B6.W.envS 3 2) =
      some (B4.Obs.accepted 17) ∧
    B6.W.ob B6.W.L0
          (B6.W.cat B6.W.envS
            (B6.W.srcView B6.W.envS 3 2))
          (B6.W.srcView
            (B6.W.cat B6.W.envS
              (B6.W.srcView B6.W.envS 3 2))
            4 3) =
        some
          ([B4.KOp.derive 1 [2] B4.KMode.observe,
              B4.KOp.release 11,
              B4.KOp.derive 1 [2] B4.KMode.modify,
              B4.KOp.derive 3 [4] B4.KMode.modify,
              B4.KOp.enter [12, 13] [(none, 0)], B4.KOp.read 5 [0],
              B4.KOp.write 5 [0],
              B4.KOp.derive 5 [0] B4.KMode.observe,
              B4.KOp.store 15 6, B4.KOp.transfer 6 4,
              B4.KOp.exit],
            B4.Obs.stopped 23 Corpus.Verdict.reject) ∧
      B6.W.vd B6.W.L0
          (B6.W.cat B6.W.envS
              (B6.W.srcView B6.W.envS 3 2) ++
            [Corpus.Op.release 10])
          (B6.W.srcView
            (B6.W.cat B6.W.envS
                (B6.W.srcView B6.W.envS 3 2) ++
              [Corpus.Op.release 10])
            4 3) =
        some (B4.Obs.accepted 29)
```

**A789** `reentrance_through_the_current_parameter_only` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.reentrance_through_the_current_parameter_only :
  B6.W.vd B6.W.L0 B6.W.envObs
        (B6.W.call0 B6.W.L0 B6.W.envObs
          B6.RecvMode.observe B6.W.envD
          [B6.W.rd (B4.Ref.abs 2) [B4.Ref.abs 0],
            B6.W.nested 2 (B4.Ref.param 0)]) =
      some (B4.Obs.accepted 12) ∧
    B6.W.vd B6.W.L0 B6.W.envObs
          (B6.W.call0 B6.W.L0 B6.W.envObs
            B6.RecvMode.observe B6.W.envD
            [B6.W.rd (B4.Ref.abs 2) [B4.Ref.abs 0],
              B6.W.nested 2 (B4.Ref.abs 1)]) =
        some (B4.Obs.stopped 7 Corpus.Verdict.reject) ∧
      B6.W.vd B6.W.L0 B6.W.envMut
            (B6.W.call0 B6.W.L0 B6.W.envMut
              B6.RecvMode.modify B6.W.envD
              [B6.W.wr (B4.Ref.abs 3)
                  [B4.Ref.abs 0],
                B6.W.nested 3 (B4.Ref.param 0)]) =
          some (B4.Obs.accepted 16) ∧
        B6.W.vd B6.W.L0 B6.W.envMut
            (B6.W.call0 B6.W.L0 B6.W.envMut
              B6.RecvMode.modify B6.W.envD
              [B6.W.wr (B4.Ref.abs 3)
                  [B4.Ref.abs 0],
                B6.W.nested 3 (B4.Ref.abs 1)]) =
          some (B4.Obs.stopped 11 Corpus.Verdict.reject)
```

**A790** `origin_protection_on_parts_of_one_environment` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.origin_protection_on_parts_of_one_environment :
  B6.W.vd B6.W.L0 B6.W.envP
        (B6.W.cl B6.W.L0 B6.W.envP
          [B6.W.dv 3 B4.PMode.modifyAccess] []
          [(B4.PMode.modifyAccess, [])]
          [B6.W.wr (B4.Ref.param 0)
              [B4.Ref.abs 0]]) =
      some (B4.Obs.accepted 13) ∧
    B6.W.vd B6.W.L0 B6.W.envP
          (B6.W.cl B6.W.L0 B6.W.envP
            [B6.W.dv 3 B4.PMode.modifyAccess,
              B6.W.partOp 1 1 B4.PMode.observeAccess [3]]
            []
            [(B4.PMode.modifyAccess, []),
              (B4.PMode.observeAccess, [])]
            [B6.W.wr (B4.Ref.param 0)
                [B4.Ref.abs 0]]) =
        some (B4.Obs.accepted 14) ∧
      B6.W.ob B6.W.L0 B6.W.envP
            (B6.W.cl B6.W.L0 B6.W.envP
              [B6.W.dv 3 B4.PMode.modifyAccess,
                B6.W.partOp 1 1 B4.PMode.observeAccess [2]]
              []
              [(B4.PMode.modifyAccess, []),
                (B4.PMode.observeAccess, [])]
              []) =
          some
            ([B4.KOp.derive 3 [0] B4.KMode.observe,
                B4.KOp.derive 1 [2] B4.KMode.observe,
                B4.KOp.release 4,
                B4.KOp.derive 3 [0] B4.KMode.modify,
                B4.KOp.enter [6, 5] [], B4.KOp.exit],
              B4.Obs.stopped 10 Corpus.Verdict.reject) ∧
        B6.W.ob B6.W.L0 B6.W.envP
              (B6.W.cl B6.W.L0 B6.W.envP
                [B6.W.dv 3 B4.PMode.modifyAccess,
                  B6.W.partOp 1 1 B4.PMode.modifyAccess [2, 3]]
                []
                [(B4.PMode.modifyAccess, []),
                  (B4.PMode.modifyAccess, [])]
                []) =
            some
              ([B4.KOp.derive 3 [0] B4.KMode.observe,
                  B4.KOp.derive 1 [2, 3] B4.KMode.observe,
                  B4.KOp.release 4, B4.KOp.release 5,
                  B4.KOp.derive 3 [0] B4.KMode.modify,
                  B4.KOp.derive 1 [2, 3] B4.KMode.modify,
                  B4.KOp.enter [6, 7] [], B4.KOp.exit],
                B4.Obs.stopped 13 Corpus.Verdict.reject) ∧
          B6.W.vd B6.W.L0 B6.W.envP
                (B6.W.cl B6.W.L0 B6.W.envP
                  [B6.W.dv 3 B4.PMode.observeAccess,
                    B6.W.partOp 1 1 B4.PMode.observeAccess [2]]
                  []
                  [(B4.PMode.observeAccess, []),
                    (B4.PMode.observeAccess, [])]
                  [B6.W.rd (B4.Ref.param 0)
                      [B4.Ref.abs 0]]) =
              some (B4.Obs.accepted 12) ∧
            B6.W.vd B6.W.L0 B6.W.envP
                (B6.W.cl B6.W.L0 B6.W.envP
                  [B6.W.dv 3 B4.PMode.observeAccess,
                    B6.W.partOp 1 1 B4.PMode.modifyAccess [2]]
                  []
                  [(B4.PMode.observeAccess, []),
                    (B4.PMode.modifyAccess, [])]
                  []) =
              some (B4.Obs.accepted 13)
```

**A791** `captured_global_on_elaborated_invocations` — `InvokeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.captured_global_on_elaborated_invocations :
  B6.W.ob B6.W.LG B6.W.envG
        (B6.W.gInv B6.W.envG) =
      some
        ([B4.KOp.derive 2 [2] B4.KMode.observe,
            B4.KOp.release 5,
            B4.KOp.derive 2 [2] B4.KMode.modify,
            B4.KOp.enter [6] [], B4.KOp.write 4 [0],
            B4.KOp.exit],
          B4.Obs.accepted 12) ∧
    B6.W.vd B6.W.LG
          (B6.W.cat B6.W.envG
            (B6.W.gInv B6.W.envG))
          (B6.W.gInv
            (B6.W.cat B6.W.envG
              (B6.W.gInv B6.W.envG))) =
        some (B4.Obs.accepted 18) ∧
      B6.W.vd B6.W.LG B6.W.envG
            (B6.W.call0 B6.W.LG B6.W.envG
              B6.RecvMode.modify B6.W.envDG
              [B4.Item.call
                  (B6.invokeSite B6.RecvMode.modify
                    { place := B4.Ref.abs 1, fp := [B4.Ref.abs 2],
                      src := B4.Ref.param 0, route := [] }
                    [] [] none)
                  (B4.Callee.mk [(B4.PMode.modifyAccess, [])] []
                    [B6.W.wr (B4.Ref.abs 4)
                        [B4.Ref.abs 0]]
                    [] none)]) =
          some (B4.Obs.accepted 17) ∧
        B6.W.vd B6.W.LG B6.W.envG
              (B6.W.cl B6.W.LG B6.W.envG [] [] []
                [B6.W.wr (B4.Ref.abs 4)
                    [B4.Ref.abs 0]]) =
            some (B4.Obs.stopped 7 Corpus.Verdict.reject) ∧
          B6.W.vd B6.W.LG B6.W.envG
                (B6.W.cl B6.W.LG B6.W.envG [] [] []
                  [B6.W.wr (B4.Ref.abs 0)
                      [B4.Ref.abs 0]]) =
              some (B4.Obs.stopped 7 Corpus.Verdict.reject) ∧
            B6.W.vd B6.W.LG B6.W.envG
                  (B6.W.cl B6.W.LG B6.W.envG [] []
                    []
                    [B6.W.wr (B4.Ref.abs 1)
                        [B4.Ref.abs 0]]) =
                some (B4.Obs.stopped 7 Corpus.Verdict.reject) ∧
              B6.W.vd B6.W.LG B6.W.envG
                    (B6.W.cl B6.W.LG B6.W.envG [] []
                      []
                      [B6.W.wr (B4.Ref.abs 2)
                          [B4.Ref.abs 2]]) =
                  some (B4.Obs.stopped 7 Corpus.Verdict.reject) ∧
                B6.W.vd B6.W.LG B6.W.envG
                      (B6.W.cl B6.W.LG B6.W.envG
                        [B6.W.dv 4 B4.PMode.modifyAccess] []
                        [(B4.PMode.modifyAccess, [])]
                        [B6.W.wr (B4.Ref.param 0)
                            [B4.Ref.abs 0]]) =
                    some (B4.Obs.accepted 12) ∧
                  B6.W.vd B6.W.LG B6.W.envG
                        (B6.W.cl B6.W.LG B6.W.envG
                          [B6.W.dv 4 B4.PMode.modifyAccess,
                            B6.W.partOp 1 2 B4.PMode.observeAccess
                              [2]]
                          []
                          [(B4.PMode.modifyAccess, []),
                            (B4.PMode.observeAccess, [])]
                          []) =
                      some (B4.Obs.stopped 9 Corpus.Verdict.reject) ∧
                    B6.W.vd B6.W.LG B6.W.envG
                          (B6.W.cl B6.W.LG B6.W.envG
                            [B6.W.dv 4 B4.PMode.observeAccess,
                              B6.W.partOp 1 2 B4.PMode.observeAccess
                                [2]]
                            []
                            [(B4.PMode.observeAccess, []),
                              (B4.PMode.observeAccess, [])]
                            [B6.W.rd (B4.Ref.param 0)
                                [B4.Ref.abs 0]]) =
                        some (B4.Obs.accepted 11) ∧
                      B6.W.ob B6.W.LG
                          [Corpus.Op.derive 0 [0] Access.Mode.modify,
                            Corpus.Op.enter [1]
                              [B2.Lot14.lf, B2.Lot14.pt 1]]
                          (B6.W.cl B6.W.LG
                            [Corpus.Op.derive 0 [0] Access.Mode.modify,
                              Corpus.Op.enter [1]
                                [B2.Lot14.lf, B2.Lot14.pt 1]]
                            []
                            [{ src := B4.Ref.abs 1,
                                fp := [B4.Ref.abs 0],
                                mode := B4.KMode.modify, route := [] }]
                            []
                            [B6.W.wr (B4.Ref.abs 3)
                                [B4.Ref.abs 0]]) =
                        some
                          ([B4.KOp.derive 1 [0] B4.KMode.modify,
                              B4.KOp.enter [3] [],
                              B4.KOp.write 3 [0], B4.KOp.exit],
                            B4.Obs.accepted 6)
```

**A792** `environment_over_a_callee_local_cannot_be_returned` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.environment_over_a_callee_local_cannot_be_returned :
  B4.obs
        (B6.W.maker ++
          [Corpus.Op.derive 4 [2] Access.Mode.observe, Corpus.Op.store 6 3,
            Corpus.Op.transfer 3 0]) =
      B4.Obs.stopped 8 Corpus.Verdict.reject ∧
    B4.obs
          (B6.W.maker ++
            [Corpus.Op.derive 4 [2] Access.Mode.observe,
              Corpus.Op.store 6 3, Corpus.Op.read 6 [2], Corpus.Op.release 6,
              Corpus.Op.exit]) =
        B4.Obs.accepted 11 ∧
      B4.obs
            (B6.W.maker ++
              [Corpus.Op.derive 3 [1] Access.Mode.observe,
                Corpus.Op.store 6 3, Corpus.Op.transfer 3 0, Corpus.Op.exit,
                Corpus.Op.read 6 [1]]) =
          B4.Obs.accepted 11 ∧
        B4.obs
              (B6.W.maker ++
                [Corpus.Op.derive 3 [1] Access.Mode.observe,
                  Corpus.Op.store 6 3, Corpus.Op.transfer 3 0, Corpus.Op.exit,
                  Corpus.Op.write 1 [1]]) =
            B4.Obs.stopped 10 Corpus.Verdict.reject ∧
          B4.obs
              (B6.W.maker ++
                [Corpus.Op.derive 3 [1] Access.Mode.observe,
                  Corpus.Op.store 6 3, Corpus.Op.transfer 3 0, Corpus.Op.exit,
                  Corpus.Op.release 6, Corpus.Op.write 1 [1]]) =
            B4.Obs.accepted 12
```

**A793** `capture_of_a_unit_blocks_its_end_within_the_frame` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.capture_of_a_unit_blocks_its_end_within_the_frame :
  B4.obs
        (B5.W.uu ++
          [Corpus.Op.write 3 [4],
            Corpus.Op.derive 3 [4] Access.Mode.observe, Corpus.Op.store 4 0,
            Corpus.Op.free 3 7]) =
      B4.Obs.stopped 6 Corpus.Verdict.reject ∧
    B4.obs
        (B5.W.uu ++
          [Corpus.Op.write 3 [4],
            Corpus.Op.derive 3 [4] Access.Mode.observe, Corpus.Op.store 4 0,
            Corpus.Op.read 4 [4], Corpus.Op.release 4, Corpus.Op.free 3 7]) =
      B4.Obs.accepted 9
```

**A794** `environment_observing_its_own_part_neither_moves_nor_ends` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.environment_observing_its_own_part_neither_moves_nor_ends :
  B4.obs B6.W.selfRef = B4.Obs.accepted 4 ∧
    B4.obs (B6.W.selfRef ++ [Corpus.Op.read 2 [1]]) =
        B4.Obs.accepted 5 ∧
      B4.obs (B6.W.selfRef ++ [Corpus.Op.transfer 0 3]) =
          B4.Obs.stopped 4 Corpus.Verdict.reject ∧
        B4.obs (B6.W.selfRef ++ [Corpus.Op.endUse 0]) =
            B4.Obs.stopped 4 Corpus.Verdict.reject ∧
          B4.obs
                (B6.W.selfRef ++
                  [Corpus.Op.release 2, Corpus.Op.transfer 0 3]) =
              B4.Obs.accepted 6 ∧
            B4.obs
                (B6.W.selfRef ++
                  [Corpus.Op.release 2, Corpus.Op.endUse 0]) =
              B4.Obs.accepted 6
```

**A795** `result_derived_from_a_capture_keeps_the_capture_not_the_place` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.result_derived_from_a_capture_keeps_the_capture_not_the_place :
  B4.obs B6.W.viewed = B4.Obs.accepted 6 ∧
    B4.obs (B6.W.viewed ++ [Corpus.Op.release 4]) =
        B4.Obs.stopped 6 Corpus.Verdict.reject ∧
      B4.obs (B6.W.viewed ++ [Corpus.Op.endUse 1]) =
          B4.Obs.stopped 6 Corpus.Verdict.reject ∧
        B4.obs
              (B6.W.viewed ++
                [Corpus.Op.transfer 1 3, Corpus.Op.read 5 [0], Corpus.Op.read 4 [0]]) =
            B4.Obs.accepted 9 ∧
          B4.obs
              (B6.W.viewed ++
                [Corpus.Op.release 5, Corpus.Op.release 4, Corpus.Op.write 0 [0]]) =
            B4.Obs.accepted 9
```

**A796** `view_returned_by_an_invocation_keeps_the_capture` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.view_returned_by_an_invocation_keeps_the_capture :
  B4.obs B6.W.invoked = B4.Obs.accepted 11 ∧
    B4.obs (B6.W.invoked ++ [Corpus.Op.read 8 [0]]) =
        B4.Obs.accepted 12 ∧
      B4.obs (B6.W.invoked ++ [Corpus.Op.release 4]) =
          B4.Obs.stopped 11 Corpus.Verdict.reject ∧
        B4.obs (B6.W.invoked ++ [Corpus.Op.endUse 1]) =
            B4.Obs.stopped 11 Corpus.Verdict.reject ∧
          B4.obs
                (B6.W.invoked ++
                  [Corpus.Op.transfer 1 3, Corpus.Op.read 8 [0]]) =
              B4.Obs.accepted 13 ∧
            B4.obs
                (B6.W.invoked ++
                  [Corpus.Op.release 8, Corpus.Op.release 4, Corpus.Op.write 0 [0]]) =
              B4.Obs.accepted 14
```

**A797** `view_of_the_environment_survives_its_parameter_and_freezes_the_environment` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.view_of_the_environment_survives_its_parameter_and_freezes_the_environment :
  B4.obs B6.W.invokedOnValue = B4.Obs.accepted 10 ∧
    B4.obs (B6.W.invokedOnValue ++ [Corpus.Op.read 7 [1]]) =
        B4.Obs.accepted 11 ∧
      B4.obs (B6.W.invokedOnValue ++ [Corpus.Op.transfer 1 3]) =
          B4.Obs.stopped 10 Corpus.Verdict.reject ∧
        B4.obs (B6.W.invokedOnValue ++ [Corpus.Op.endUse 1]) =
            B4.Obs.stopped 10 Corpus.Verdict.reject ∧
          B4.obs
                (B6.W.invokedOnValue ++ [Corpus.Op.write 1 [1]]) =
              B4.Obs.stopped 10 Corpus.Verdict.reject ∧
            B4.obs
                (B6.W.invokedOnValue ++
                  [Corpus.Op.release 7, Corpus.Op.transfer 1 3]) =
              B4.Obs.accepted 12
```

**A798** `view_returned_by_a_consuming_invocation_outlives_the_capture` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.view_returned_by_a_consuming_invocation_outlives_the_capture :
  B4.obs B6.W.consumedWithView =
      B4.Obs.accepted 13 ∧
    B4.obs (B6.W.consumedWithView ++ [Corpus.Op.exit]) =
        B4.Obs.accepted 14 ∧
      B4.obs
            (B6.W.consumedWithView ++
              [Corpus.Op.exit, Corpus.Op.read 9 [0]]) =
          B4.Obs.accepted 15 ∧
        B4.obs
              (B6.W.consumedWithView ++
                [Corpus.Op.exit, Corpus.Op.write 0 [0]]) =
            B4.Obs.stopped 14 Corpus.Verdict.reject ∧
          B4.obs
                (B6.W.consumedWithView ++
                  [Corpus.Op.exit, Corpus.Op.release 9, Corpus.Op.write 0 [0]]) =
              B4.Obs.accepted 16 ∧
            B4.obs
                  (B6.W.consumedWithView ++
                    [Corpus.Op.release 3, Corpus.Op.exit]) =
                B4.Obs.stopped 13 Corpus.Verdict.reject ∧
              B4.obs
                  (B6.W.consumedWithView ++
                    [Corpus.Op.endUse 3, Corpus.Op.exit]) =
                B4.Obs.stopped 13 Corpus.Verdict.reject
```

**A799** `withdrawn_capture_leaves_an_initialised_leaf` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.withdrawn_capture_leaves_an_initialised_leaf :
  B4.obs B6.W.withdrawn = B4.Obs.accepted 5 ∧
    B4.obs (B6.W.withdrawn ++ [Corpus.Op.transfer 1 2]) =
        B4.Obs.accepted 6 ∧
      B4.obs (B6.W.withdrawn ++ [Corpus.Op.write 0 [0]]) =
          B4.Obs.accepted 6 ∧
        B4.obs
              (B6.W.withdrawn ++
                [Corpus.Op.derive 1 [1] Access.Mode.observe,
                  Corpus.Op.enter [4] [], Corpus.Op.exit]) =
            B4.Obs.accepted 8 ∧
          B4.obs
                (B6.W.withdrawn ++
                  [Corpus.Op.derive 1 [1] Access.Mode.observe,
                    Corpus.Op.enter [4] [], Corpus.Op.read 3 [0]]) =
              B4.Obs.stopped 7 Corpus.Verdict.reject ∧
            B4.obs
                (B6.W.withdrawn ++
                  [Corpus.Op.derive 0 [0] Access.Mode.observe,
                    Corpus.Op.store 4 1,
                    Corpus.Op.derive 1 [1] Access.Mode.observe,
                    Corpus.Op.enter [5] [], Corpus.Op.read 4 [0], Corpus.Op.exit]) =
              B4.Obs.accepted 11
```

**A800** `delivered_view_is_reanchored_on_the_first_surviving_origin` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.delivered_view_is_reanchored_on_the_first_surviving_origin :
  B6.W.originAfter B6.W.invoked 8 = some (4, true) ∧
    B6.W.originAfter B6.W.invoked 4 = some (0, true) ∧
      B6.W.originAfter B6.W.invokedOnValue 7 = some (1, true) ∧
        B6.W.originAfter B6.W.invokedOnValue 4 = some (1, false) ∧
          B6.W.originAfter B6.W.consumedWithView 9 =
              some (3, true) ∧
            B6.W.originAfter
                  (B6.W.consumedWithView ++ [Corpus.Op.exit]) 9 =
                some (0, true) ∧
              B6.W.originAfter
                  (B6.W.consumedWithView ++ [Corpus.Op.exit]) 3 =
                some (0, false)
```

**A801** `frame_boundary_rows` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.frame_boundary_rows :
  B6.W.ob B6.W.L0 B6.W.preM
        B6.W.f1 =
      some
        ([B4.KOp.derive 0 [0] B4.KMode.modify,
            B4.KOp.enter [2] [(none, 0), (none, 0)],
            B4.KOp.write 3 [2],
            B4.KOp.derive 3 [2] B4.KMode.observe,
            B4.KOp.store 5 3, B4.KOp.transfer 3 0,
            B4.KOp.exit],
          B4.Obs.stopped 7 Corpus.Verdict.reject) ∧
    B6.W.vd B6.W.L0 B6.W.preM
          B6.W.f2 =
        some (B4.Obs.accepted 12) ∧
      B6.W.ob B6.W.L0 B6.W.preM
            B6.W.f3 =
          some
            ([B4.KOp.derive 1 [1] B4.KMode.observe,
                B4.KOp.derive 0 [0] B4.KMode.modify,
                B4.KOp.enter [2, 3] [(none, 0)],
                B4.KOp.derive 2 [1] B4.KMode.observe,
                B4.KOp.store 5 2, B4.KOp.transfer 2 0,
                B4.KOp.exit],
              B4.Obs.accepted 9) ∧
        B6.W.au
              (B6.W.preM ++ B6.W.initP B6.W.f3) 5 =
            some
              { mode := Access.Mode.observe, origin := some 2, footprint := [1],
                holder := Access.Holder.place 0, active := true } ∧
          B6.W.au
                (B6.W.cat B6.W.preM B6.W.f3) 5 =
              some
                { mode := Access.Mode.observe, origin := some 1, footprint := [1],
                  holder := Access.Holder.place 0, active := true } ∧
            Option.map (fun x => x.active)
                  (B6.W.au
                    (B6.W.cat B6.W.preM B6.W.f3)
                    2) =
                some false ∧
              B4.observe B2.Lot14.kB B6.W.L0
                    (B6.W.cat B6.W.preM B6.W.f3 ++
                      [Corpus.Op.read 5 [1]]) =
                  B4.Obs.accepted 10 ∧
                B4.observe B2.Lot14.kB B6.W.L0
                      (B6.W.cat B6.W.preM B6.W.f3 ++
                        [Corpus.Op.write 1 [1]]) =
                    B4.Obs.stopped 9 Corpus.Verdict.reject ∧
                  B4.observe B2.Lot14.kB B6.W.L0
                        (B6.W.cat B6.W.preM
                            B6.W.f3 ++
                          [Corpus.Op.release 5, Corpus.Op.write 1 [1]]) =
                      B4.Obs.accepted 11 ∧
                    B6.W.vd B6.W.L0 B6.W.preM
                          B6.W.f4 =
                        some (B4.Obs.accepted 9) ∧
                      B4.observe B2.Lot14.kB B6.W.L0
                          (B6.W.cat B6.W.preM
                              B6.W.f4 ++
                            [Corpus.Op.write 1 [1]]) =
                        B4.Obs.accepted 10
```

**A802** `undeclared_retentions_are_refused_by_the_contract` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.undeclared_retentions_are_refused_by_the_contract :
  B6.W.ret false B6.W.L0 B6.W.preM
        B6.W.f3 =
      some [(B6.KeepKind.result, B6.Prov.param 0)] ∧
    B6.W.esc [] false B6.W.L0 B6.W.preM
          B6.W.f3 =
        some false ∧
      B6.W.esc
            [(B6.KeepKind.result, B6.Prov.param 0)] false
            B6.W.L0 B6.W.preM B6.W.f3 =
          some true ∧
        B6.W.vd B6.W.L0 B6.W.preV
              B6.W.fv =
            some (B4.Obs.accepted 11) ∧
          B6.W.ret true B6.W.L0 B6.W.preV
                B6.W.fv =
              some [(B6.KeepKind.receiver, B6.Prov.param 1)] ∧
            B6.W.esc [] true B6.W.L0 B6.W.preV
                  B6.W.fv =
                some false ∧
              B6.W.esc
                    [(B6.KeepKind.receiver, B6.Prov.param 1)] true
                    B6.W.L0 B6.W.preV B6.W.fv =
                  some true ∧
                B6.W.vd B6.W.L0 B6.W.preO
                      B6.W.fo =
                    some (B4.Obs.accepted 10) ∧
                  B6.W.ret false B6.W.L0 B6.W.preO
                        B6.W.fo =
                      some [(B6.KeepKind.other, B6.Prov.param 1)] ∧
                    B6.W.esc [] false B6.W.L0
                          B6.W.preO B6.W.fo =
                        some false ∧
                      B6.W.esc
                            [(B6.KeepKind.other, B6.Prov.param 1)]
                            false B6.W.L0 B6.W.preO
                            B6.W.fo =
                          some true ∧
                        B6.W.ret false B6.W.L0
                            B6.W.preM B6.W.f4 =
                          some []
```

**A803** `unit_capture_blocks_the_end_after_a_move` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.unit_capture_blocks_the_end_after_a_move :
  B4.obs B6.W.cu = B4.Obs.accepted 6 ∧
    B4.obs (B6.W.cu ++ [Corpus.Op.transfer 0 2]) =
        B4.Obs.accepted 7 ∧
      B4.obs
            (B6.W.cu ++ [Corpus.Op.transfer 0 2, Corpus.Op.free 3 7]) =
          B4.Obs.stopped 7 Corpus.Verdict.reject ∧
        B4.obs
              (B6.W.cu ++
                [Corpus.Op.transfer 0 2, Corpus.Op.read 4 [4], Corpus.Op.release 4,
                  Corpus.Op.free 3 7]) =
            B4.Obs.accepted 10 ∧
          B4.obs
                (B6.W.it1 ++
                  [Corpus.Op.derive 3 [3] Access.Mode.observe,
                    Corpus.Op.store 4 2, Corpus.Op.free 3 7]) =
              B4.Obs.stopped 6 Corpus.Verdict.reject ∧
            B4.obs
                (B6.W.it1 ++
                  [Corpus.Op.read 3 [3], Corpus.Op.write 2 [2], Corpus.Op.free 3 7,
                    Corpus.Op.read 2 [2]]) =
              B4.Obs.accepted 8
```

**A804** `self_cover_premises` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.self_cover_premises :
  Option.map (fun x => B6.W.storeFields x 1 1)
        (B6.W.ks B6.W.scO) =
      some [true, true, true, false, true, false, true, false, true] ∧
    B4.obs (B6.W.scO ++ [Corpus.Op.store 1 1]) =
        B4.Obs.stopped 3 Corpus.Verdict.reject ∧
      Option.map (fun x => B6.W.storeFields x 1 1)
            (B6.W.ks B6.W.scM) =
          some [true, true, true, true, true, false, true, false, true] ∧
        B4.obs (B6.W.scM ++ [Corpus.Op.store 1 1]) =
          B4.Obs.stopped 3 Corpus.Verdict.reject
```

**A805** `holder_moves_under_a_view` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.holder_moves_under_a_view :
  B6.W.au (B6.W.viewed ++ [Corpus.Op.transfer 1 3]) 4 =
      some
        { mode := Access.Mode.observe, origin := some 0, footprint := [0],
          holder := Access.Holder.place 3, active := true } ∧
    B4.obs
          (B6.W.viewed ++ [Corpus.Op.transfer 1 3, Corpus.Op.read 4 [0]]) =
        B4.Obs.accepted 8 ∧
      B4.obs
            (B6.W.viewed ++
              [Corpus.Op.transfer 1 3, Corpus.Op.read 1 [1]]) =
          B4.Obs.stopped 7 Corpus.Verdict.reject ∧
        Option.map (fun x => B6.W.transferFields x 0 1)
              (B6.W.ks B6.W.pinA) =
            some
              [true, true, true, true, true, true, true, true, true, false, true, true, true, true,
                true] ∧
          B4.obs (B6.W.pinA ++ [Corpus.Op.transfer 0 1]) =
              B4.Obs.stopped 3 Corpus.Verdict.reject ∧
            Option.map (fun x => B6.W.transferFields x 1 2)
                  (B6.W.ks B6.W.pinU) =
                some
                  [true, true, true, true, true, true, true, true, true, true, true, true, true,
                    true, true] ∧
              B4.obs
                    (B6.W.pinU ++
                      [Corpus.Op.transfer 1 2, Corpus.Op.read 3 [4]]) =
                  B4.Obs.accepted 8 ∧
                Option.map (fun x => x.holder)
                      (B6.W.au
                        (B6.W.pinU ++ [Corpus.Op.transfer 1 2]) 3) =
                    some (Access.Holder.place 2) ∧
                  Option.map (fun x => B6.W.transferFields x 0 1)
                        (B6.W.ks B6.W.sl) =
                      some
                        [true, true, true, true, true, true, true, true, true, true, true, true,
                          true, false, true] ∧
                    B4.obs
                          (B6.W.sl ++ [Corpus.Op.transfer 0 1]) =
                        B4.Obs.stopped 3 Corpus.Verdict.reject ∧
                      Option.map (fun x => B6.W.transferFields x 0 1)
                          (B6.W.ks B6.W.slo) =
                        some
                          [true, true, true, false, true, true, true, true, true, true, true, true,
                            true, false, true]
```

**A806** `delivered_results_traced` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.delivered_results_traced :
  B6.W.au
        (B6.W.preR ++ B6.W.initP B6.W.d1) 8 =
      some
        { mode := Access.Mode.observe, origin := some 4, footprint := [0],
          holder := Access.Holder.place 3, active := true } ∧
    B6.W.au
          (B6.W.cat B6.W.preR B6.W.d1) 8 =
        some
          { mode := Access.Mode.observe, origin := some 4, footprint := [0],
            holder := Access.Holder.place 3, active := true } ∧
      B6.W.dOf
            (B6.W.cat B6.W.preR B6.W.d1) 3 =
          some [8] ∧
        B6.W.vd B6.W.L0 B6.W.preL
              B6.W.d2 =
            some (B4.Obs.accepted 10) ∧
          B6.W.au
                (B6.W.preL ++ B6.W.initP B6.W.d2)
                7 =
              some
                { mode := Access.Mode.observe, origin := some 4, footprint := [2],
                  holder := Access.Holder.place 3, active := true } ∧
            B6.W.au
                  (B6.W.cat B6.W.preL B6.W.d2) 7 =
                some
                  { mode := Access.Mode.observe, origin := some 1, footprint := [2],
                    holder := Access.Holder.place 3, active := true } ∧
              Option.map (fun x => x.active)
                    (B6.W.au
                      (B6.W.cat B6.W.preL B6.W.d2)
                      4) =
                  some false ∧
                B6.W.dOf
                      (B6.W.cat B6.W.preL B6.W.d2)
                      3 =
                    some [7] ∧
                  B6.W.vd B6.W.L0 B6.W.envE
                        B6.W.d3 =
                      some (B4.Obs.accepted 16) ∧
                    B6.W.au
                          (B6.W.envE ++
                            B6.W.initP B6.W.d3)
                          10 =
                        some
                          { mode := Access.Mode.observe, origin := some 4,
                            footprint := [0], holder := Access.Holder.place 3,
                            active := true } ∧
                      B6.W.au
                            (B6.W.cat B6.W.envE
                              B6.W.d3)
                            10 =
                          some
                            { mode := Access.Mode.observe, origin := some 0,
                              footprint := [0], holder := Access.Holder.place 3,
                              active := true } ∧
                        Option.map (fun x => x.active)
                              (B6.W.au
                                (B6.W.cat B6.W.envE
                                  B6.W.d3)
                                4) =
                            some false ∧
                          B6.W.dOf
                                (B6.W.cat B6.W.envE
                                  B6.W.d3)
                                3 =
                              some [10] ∧
                            B4.observe B2.Lot14.kB
                                  B6.W.L0
                                  (B6.W.cat B6.W.envE
                                      B6.W.d3 ++
                                    [Corpus.Op.read 10 [0]]) =
                                B4.Obs.accepted 17 ∧
                              B4.observe B2.Lot14.kB
                                    B6.W.L0
                                    (B6.W.cat B6.W.envE
                                        B6.W.d3 ++
                                      [Corpus.Op.write 0 [0]]) =
                                  B4.Obs.stopped 16 Corpus.Verdict.reject ∧
                                B4.observe B2.Lot14.kB
                                      B6.W.L0
                                      (B6.W.cat B6.W.envE
                                          B6.W.d3 ++
                                        [Corpus.Op.release 10, Corpus.Op.write 0 [0]]) =
                                    B4.Obs.accepted 18 ∧
                                  B6.W.vd B6.W.L0
                                        B6.W.preK B6.W.d4 =
                                      some (B4.Obs.accepted 16) ∧
                                    B6.W.au
                                          (B6.W.preK ++
                                            B6.W.initP B6.W.d4)
                                          11 =
                                        some
                                          { mode := Access.Mode.observe,
                                            origin := some 5, footprint := [0],
                                            holder := Access.Holder.place 3,
                                            active := true } ∧
                                      B6.W.au
                                            (B6.W.cat B6.W.preK
                                              B6.W.d4)
                                            11 =
                                          some
                                            { mode := Access.Mode.observe,
                                              origin := some 4, footprint := [0],
                                              holder := Access.Holder.place 3,
                                              active := true } ∧
                                        B6.W.au
                                              (B6.W.cat B6.W.preK
                                                B6.W.d4)
                                              4 =
                                            some
                                              { mode := Access.Mode.observe,
                                                origin := some 0, footprint := [0],
                                                holder := Access.Holder.place 4,
                                                active := true } ∧
                                          Option.map (fun x => x.origin)
                                              (B6.W.au
                                                (B6.W.cat B6.W.preK
                                                  B6.W.d4)
                                                11) ≠
                                            some (some 0)
```

**A807** `result_destination_and_contract` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.result_destination_and_contract :
  B6.W.ob B6.W.L0 B6.W.preM
        (B6.W.fI B6.W.preM) =
      some
        ([B4.KOp.derive 0 [0] B4.KMode.modify,
            B4.KOp.enter [2] [(none, 0)], B4.KOp.write 3 [2],
            B4.KOp.transfer 2 0, B4.KOp.exit],
          B4.Obs.accepted 7) ∧
    B6.W.vd B6.W.L0 B6.W.preI
          (B6.W.fI B6.W.preI) =
        some (B4.Obs.stopped 6 Corpus.Verdict.reject) ∧
      B6.W.vd B6.W.L0 B6.W.preM
            B6.W.f1 =
          some (B4.Obs.stopped 7 Corpus.Verdict.reject) ∧
        B6.W.ret true B6.W.L0 B6.W.preR
              B6.W.d1 =
            some [(B6.KeepKind.result, B6.Prov.capture 4)] ∧
          B6.W.esc [] true B6.W.L0 B6.W.preR
                B6.W.d1 =
              some false ∧
            B6.W.esc
                  [(B6.KeepKind.result, B6.Prov.capture 4)] true
                  B6.W.L0 B6.W.preR B6.W.d1 =
                some true ∧
              B6.W.ret true B6.W.L0 B6.W.preL
                    B6.W.d2 =
                  some [(B6.KeepKind.result, B6.Prov.param 0)] ∧
                B6.W.esc [] true B6.W.L0 B6.W.preL
                      B6.W.d2 =
                    some false ∧
                  B6.W.esc
                      [(B6.KeepKind.result, B6.Prov.param 0)] true
                      B6.W.L0 B6.W.preL B6.W.d2 =
                    some true
```

**A808** `partial_transfer_owner_and_outer_dependency` — `EscapeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.partial_transfer_owner_and_outer_dependency :
  B4.obs (B6.W.fa ++ [Corpus.Op.transfer 2 4]) =
      B4.Obs.accepted 6 ∧
    Option.map (fun x => x.holder)
          (B6.W.au (B6.W.fa ++ [Corpus.Op.transfer 2 4]) 3) =
        some (Access.Holder.place 1) ∧
      B4.obs
            (B6.W.fa ++ [Corpus.Op.transfer 2 4, Corpus.Op.read 3 [3]]) =
          B4.Obs.accepted 7 ∧
        B4.obs
              (B6.W.ob6 ++ [Corpus.Op.transfer 1 2, Corpus.Op.read 3 [4]]) =
            B4.Obs.accepted 7 ∧
          B6.W.au (B6.W.ob6 ++ [Corpus.Op.transfer 1 2]) 3 =
              some
                { mode := Access.Mode.modify, origin := none, footprint := [4, 5],
                  holder := Access.Holder.place 2, active := true } ∧
            B6.W.au B6.W.ob6 3 =
                some
                  { mode := Access.Mode.modify, origin := none, footprint := [4, 5],
                    holder := Access.Holder.place 1, active := true } ∧
              B4.obs B6.W.dp = B4.Obs.accepted 5 ∧
                B4.obs (B6.W.dp ++ [Corpus.Op.write 3 [1]]) =
                    B4.Obs.accepted 6 ∧
                  B4.obs (B6.W.dp ++ [Corpus.Op.release 3]) =
                      B4.Obs.stopped 5 Corpus.Verdict.reject ∧
                    B4.obs (B6.W.dp ++ [Corpus.Op.read 0 [1]]) =
                        B4.Obs.stopped 5 Corpus.Verdict.reject ∧
                      B4.obs
                            (B6.W.dp ++ [Corpus.Op.transfer 0 2]) =
                          B4.Obs.accepted 6 ∧
                        B4.obs
                              (B6.W.dp ++
                                [Corpus.Op.endUse 0, Corpus.Op.release 3]) =
                            B4.Obs.accepted 7 ∧
                          B4.obs
                                (B6.W.dp ++ [Corpus.Op.endUse 1]) =
                              B4.Obs.accepted 6 ∧
                            B4.obs
                                  (B6.W.so ++ [Corpus.Op.write 1 [1]]) =
                                B4.Obs.stopped 5 Corpus.Verdict.reject ∧
                              B4.obs
                                    (B6.W.so ++ [Corpus.Op.read 3 [1]]) =
                                  B4.Obs.accepted 6 ∧
                                B6.W.vd B6.W.L0
                                      B6.W.preO B6.W.fd =
                                    some (B4.Obs.accepted 9) ∧
                                  B6.W.ret false B6.W.L0
                                        B6.W.preO B6.W.fd =
                                      some
                                        [(B6.KeepKind.dep,
                                            B6.Prov.param 1)] ∧
                                    B6.W.esc [] false B6.W.L0
                                          B6.W.preO B6.W.fd =
                                        some false ∧
                                      B6.W.esc
                                          [(B6.KeepKind.dep,
                                              B6.Prov.param 1)]
                                          false B6.W.L0 B6.W.preO
                                          B6.W.fd =
                                        some true
```

**A809** `whole_run` — `Integrity` — axiomes `#[propext, Quot.sound]` — modules : B5, B6, Access

```lean
B6.whole_run {k : Access.K} {sch : List B6.WField}
  {ok : Access.KernelOp → Bool} {U : Access.S3 → Prop}
  (hW : B6.WholePres k sch ok)
  (hU :
    ∀ (op : Access.KernelOp) (s s' : Access.S3),
      ok op = true →
        Access.KernelOp.Step k op s (Access.Outcome3.ok s') →
          U s → U s')
  {s t : Access.S3} {ops : List Access.KernelOp} :
  B5.ORun k s ops t →
    ops.all ok = true →
      B6.Whole sch s = true → U s → B6.Whole sch t = true ∧ U t
```

**A810** `WField.ok_mono` — `Integrity` — axiomes `#[propext, Quot.sound]` — modules : B6, Access

```lean
B6.WField.ok_mono {s s' : Access.S3} (f : B6.WField)
  (hI :
    ∀ (l : Nat),
      s.I l = Access.InitSt.init → s'.I l = Access.InitSt.init)
  (hA : ∀ (a : Nat), a < s.A.length → a < s'.A.length ∧ s'.A[a]? = s.A[a]?)
  (hD : ∀ (l a : Nat), a ∈ s.D l → a ∈ s'.D l) (h : B6.WField.ok s f = true) :
  B6.WField.ok s' f = true
```

**A811** `whole_mono` — `Integrity` — axiomes `#[propext, Quot.sound]` — modules : B6, Access

```lean
B6.whole_mono {s s' : Access.S3}
  (sch : List B6.WField)
  (hI :
    ∀ (l : Nat),
      s.I l = Access.InitSt.init → s'.I l = Access.InitSt.init)
  (hA : ∀ (a : Nat), a < s.A.length → a < s'.A.length ∧ s'.A[a]? = s.A[a]?)
  (hD : ∀ (l a : Nat), a ∈ s.D l → a ∈ s'.D l) (h : B6.Whole sch s = true) :
  B6.Whole sch s' = true
```

**A812** `wholePres_basic` — `Integrity` — axiomes `#[propext, Quot.sound]` — modules : B6, Access

```lean
B6.wholePres_basic (k : Access.K)
  (sch : List B6.WField) :
  B6.WholePres k sch B6.basicOp
```

**A813** `whole_on_both_issues` — `DutyWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.whole_on_both_issues :
  B6.W.wh B6.W.schD B6.W.envD1 = some true ∧
    B6.W.vd B6.W.L0 B6.W.envD1
          B6.W.nOk =
        some (B4.Obs.accepted 14) ∧
      B6.W.whAlong B6.W.schD B6.W.envD1
            B6.W.nOk =
          some [true, true, true, true, true, true, true, true] ∧
        Option.map (fun x => x.all fun o => B6.basicOp (B5.kop o))
              (B6.W.bodyOps B6.W.nOk) =
            some true ∧
          B6.W.vd B6.W.L0 B6.W.envD1
                B6.W.nErr =
              some (B4.Obs.accepted 16) ∧
            B6.W.whAlong B6.W.schD B6.W.envD1
                  B6.W.nErr =
                some [true, true, true, true, true, true, true, true, true, true] ∧
              Option.map
                  (fun x => x.all fun o => B6.basicOp (B5.kop o))
                  (B6.W.bodyOps B6.W.nErr) =
                some true
```

**A814** `withdrawn_capture_fails_whole` — `DutyWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.withdrawn_capture_fails_whole :
  B6.W.wh B6.W.schW (List.take 4 B6.W.withdrawn) =
      some true ∧
    B6.W.wh B6.W.schW B6.W.withdrawn = some false ∧
      B4.obs
            (B6.W.withdrawn ++
              [Corpus.Op.derive 1 [1] Access.Mode.observe,
                Corpus.Op.enter [4] [], Corpus.Op.exit]) =
          B4.Obs.accepted 8 ∧
        B6.W.wh B6.W.schW
            (B6.W.withdrawn ++
              [Corpus.Op.derive 0 [0] Access.Mode.observe,
                Corpus.Op.store 4 1]) =
          some true
```

**A815** `replacement_of_a_capture` — `DutyWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.replacement_of_a_capture :
  B6.W.vd B6.W.L0 B6.W.envD1
        B6.W.d2neg =
      some (B4.Obs.accepted 16) ∧
    B6.W.whAlong B6.W.schD B6.W.envD1
          B6.W.d2neg =
        some [true, true, true, true, true, true, false, false, false, false] ∧
      B6.W.vd B6.W.L0 B6.W.envD1
            B6.W.d2pos =
          some (B4.Obs.accepted 17) ∧
        B6.W.whAlong B6.W.schD B6.W.envD1
              B6.W.d2pos =
            some [true, true, true, true, true, true, true, false, true, true, true] ∧
          B6.W.vd B6.W.L0 B6.W.envD1
                B6.W.d2posE =
              some (B4.Obs.accepted 15) ∧
            B6.W.whAlong B6.W.schD B6.W.envD1
                  B6.W.d2posE =
                some [true, true, true, true, true, true, true, true, true] ∧
              B6.W.vd B6.W.L0 B6.W.envD3
                    B6.W.d2mv =
                  some (B4.Obs.accepted 18) ∧
                B6.W.wh
                    [B6.WField.ptr 5 Access.Mode.modify [0],
                      B6.WField.val [6]]
                    (B6.W.cat B6.W.envD3
                      B6.W.d2mv) =
                  some true
```

**A816** `terminator_satisfies_t1` — `DutyWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.terminator_satisfies_t1 :
  B6.dutyRun [(1, 0)] B6.W.buildF = [(1, 2)] ∧
    B6.W.vd B6.W.L0 B6.W.envF
          B6.W.tN =
        some (B4.Obs.accepted 13) ∧
      B6.W.vd B6.W.L0 B6.W.envF
            B6.W.tE =
          some (B4.Obs.accepted 15) ∧
        B4.observe B2.Lot14.kB B6.W.L0
              (B6.W.cat B6.W.envF B6.W.tE ++
                [Corpus.Op.read 2 [3]]) =
            B4.Obs.accepted 16 ∧
          B6.retAlt [(1, 2)]
                (B6.W.evsOf B6.W.tN
                  [B6.DEv.discharge 1])
                B6.W.recvF [] =
              { onRecv := [], inCharge := [], ended := [1] } ∧
            B6.retAlt [(1, 2)]
                  (B6.W.evsOf B6.W.tE []) B6.W.recvF
                  [3] =
                { onRecv := [], inCharge := [1], ended := [] } ∧
              B5.t1 [1]
                    [B5.Alt.ret
                        (B6.retAlt [(1, 2)]
                          (B6.W.evsOf B6.W.tN
                            [B6.DEv.discharge 1])
                          B6.W.recvF []),
                      B5.Alt.ret
                        (B6.retAlt [(1, 2)]
                          (B6.W.evsOf B6.W.tE [])
                          B6.W.recvF [3])] =
                  true ∧
                B6.retAlt [(1, 2)]
                      (B6.W.evsOf B6.W.tN [])
                      B6.W.recvF [] =
                    { onRecv := [1], inCharge := [], ended := [] } ∧
                  B5.t1 [1]
                        [B5.Alt.ret
                            (B6.retAlt [(1, 2)]
                              (B6.W.evsOf B6.W.tN [])
                              B6.W.recvF [])] =
                      false ∧
                    B6.single
                          (B6.retAlt [(1, 2)]
                            (B6.W.evsOf B6.W.tN
                              [B6.DEv.discharge 1])
                            B6.W.recvF [])
                          1 =
                        true ∧
                      B6.single
                            (B6.retAlt [(1, 2)]
                              (B6.W.evsOf B6.W.tE [])
                              B6.W.recvF [3])
                            1 =
                          true ∧
                        B5.t1 [1] [] = true ∧
                          B5.t1 [1] [B5.Alt.noReturn] = true ∧
                            B5.discharges B5.Alt.noReturn 1 = false
```

**A817** `only_nonconsuming_interface_does_not_terminate` — `DutyWitnesses` — axiomes `#[propext]` — modules : B4, B5, B6

```lean
B6.W.only_nonconsuming_interface_does_not_terminate :
  B6.W.termOK [1]
        [{ consuming := false,
            alts := [B5.Alt.ret { onRecv := [], inCharge := [], ended := [1] }] }] =
      false ∧
    B6.W.termOK [1]
          [{ consuming := false,
              alts := [B5.Alt.ret { onRecv := [], inCharge := [], ended := [1] }] },
            { consuming := true,
              alts :=
                [B5.Alt.ret { onRecv := [], inCharge := [], ended := [1] },
                  B5.Alt.ret { onRecv := [], inCharge := [1], ended := [] }] }] =
        true ∧
      B6.W.termOK [] [] = true ∧
        B6.dutyRun [(1, 2)]
              [B6.DEv.op (B4.KOp.transfer 1 4)
                  (B6.W.corrF (B4.KOp.transfer 1 4))] =
            [(1, 5)] ∧
          B6.dischargedBy
              [B6.DEv.op (B4.KOp.transfer 1 4)
                  (B6.W.corrF (B4.KOp.transfer 1 4))] =
            []
```

**A818** `never_invoked_closure_rows` — `DutyWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.never_invoked_closure_rows :
  B6.noAbandon [(1, 2)] [] B6.W.dyingF = false ∧
    B4.obs (B6.W.envF ++ [Corpus.Op.exit]) =
        B4.Obs.accepted 7 ∧
      B6.noAbandon [(1, 2)]
            (B6.W.evsOf B6.W.tN
              [B6.DEv.discharge 1])
            (B6.W.dyingF ++ B6.W.recvF) =
          true ∧
        B6.noAbandon [(1, 2)]
              [B6.DEv.op (B4.KOp.transfer 1 9) [(1, 9), (2, 10)]]
              B6.W.dyingF =
            true ∧
          B6.noAbandon [(1, 0)] [B6.DEv.discharge 1]
                B6.W.dyingF =
              true ∧
            B6.noAbandon [] [] B6.W.dyingF = true
```

**A819** `deferred_close_of_a_moved_file` — `DutyWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.deferred_close_of_a_moved_file :
  Option.map (fun s => s.I 0) (B6.W.ks B6.W.envF) =
      some Access.InitSt.moved ∧
    B6.W.au B6.W.envF 4 =
        some
          { mode := Access.Mode.modify, origin := some 0, footprint := [0],
            holder := Access.Holder.frame 1, active := true } ∧
      B4.obs
            (B6.W.envF ++
              [Corpus.Op.derive 0 [0] Access.Mode.modify]) =
          B4.Obs.stopped 6 Corpus.Verdict.reject ∧
        B4.obs
              (B6.W.envF ++
                [Corpus.Op.release 4,
                  Corpus.Op.derive 0 [0] Access.Mode.modify]) =
            B4.Obs.accepted 8 ∧
          B4.obs
                (B6.W.envF ++
                  [Corpus.Op.release 4,
                    Corpus.Op.derive 0 [0] Access.Mode.modify,
                    Corpus.Op.read 5 [0]]) =
              B4.Obs.stopped 8 Corpus.Verdict.reject ∧
            B4.obs
                  [Corpus.Op.enter []
                      [B2.Lot14.lf, B2.Lot14.lf],
                    Corpus.Op.write 0 [0],
                    Corpus.Op.derive 0 [0] Access.Mode.observe,
                    Corpus.Op.store 2 1, Corpus.Op.release 2,
                    Corpus.Op.derive 0 [0] Access.Mode.modify,
                    Corpus.Op.write 3 [0]] =
                B4.Obs.accepted 7 ∧
              B5.t2 false
                    (B5.Tm.call [] B5.OTy.plain.recov).defer =
                  false ∧
                B5.t2 false
                    (B5.Tm.block
                        [(B5.Tm.call [] B5.OTy.plain.recov).bind]
                        none).defer =
                  true
```

**A820** `residual_resource_in_the_error_charge` — `DutyWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.residual_resource_in_the_error_charge :
  (B6.retAlt [(1, 2)] (B6.W.evsOf B6.W.tE [])
              B6.W.recvF [3]).inCharge.all
        [].contains =
      false ∧
    (B6.retAlt [(1, 2)] (B6.W.evsOf B6.W.tE [])
                B6.W.recvF [3]).inCharge.all
          [1].contains =
        true ∧
      B6.W.vd B6.W.L0 B6.W.preM
            B6.W.f1 =
          some (B4.Obs.stopped 7 Corpus.Verdict.reject) ∧
        B6.W.vd B6.W.L0 B6.W.preM
            B6.W.f4 =
          some (B4.Obs.accepted 9)
```

**A821** `deferred_close_on_the_closing_machine` — `DeferWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B6

```lean
B6.W.deferred_close_on_the_closing_machine :
  Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
        (CF.Toy.srunC
          (CF.Toy.cfg1 CF.Toy.ts0 B6.W.pMv)
          (CF.Toy.solo 0 19)) =
      some
        ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 2,
            CF.Toy.TEv.act 1, CF.Toy.TEv.free 0],
          true) ∧
    Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
          (CF.Toy.srunC
            (CF.Toy.cfg1 CF.Toy.ts0 B6.W.pMvOk)
            (CF.Toy.solo 0 12)) =
        some
          ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 2,
              CF.Toy.TEv.free 0],
            true) ∧
      Option.map (fun x => (x.snd.st.log, CF.Toy.finishedHead x.snd 0))
          (CF.Toy.srunC
            (CF.Toy.cfg1 CF.Toy.ts0 B6.W.pEarly)
            (CF.Toy.solo 0 19)) =
        some
          ([CF.Toy.TEv.alloc 0, CF.Toy.TEv.act 1,
              CF.Toy.TEv.free 0],
            true)
```

**A822** `Iface.map_map` — `Iface` — axiomes `#[propext, Quot.sound]` — modules : B4, B6

```lean
B6.Iface.map_map (f g : Nat → Nat) (I : B6.Iface) :
  B6.Iface.map g (B6.Iface.map f I) =
    B6.Iface.map (g ∘ f) I
```

**A823** `Iface.roles_map` — `Iface` — axiomes `#[propext]` — modules : B4, B6

```lean
B6.Iface.roles_map (f : Nat → Nat) (I : B6.Iface) :
  (B6.Iface.map f I).roles = List.map f I.roles
```

**A824** `Iface.map_congr` — `Iface` — axiomes `#[propext, Quot.sound]` — modules : B4, B6

```lean
B6.Iface.map_congr {f g : Nat → Nat} {I : B6.Iface}
  (h : ∀ (r : Nat), r ∈ I.occ → f r = g r) :
  B6.Iface.map f I = B6.Iface.map g I
```

**A825** `Iface.map_id` — `Iface` — axiomes `#[propext, Quot.sound]` — modules : B4, B6

```lean
B6.Iface.map_id (I : B6.Iface) :
  B6.Iface.map id I = I
```

**A826** `ifaceEq_refl` — `Iface` — axiomes `#[propext]` — modules : B4, B6

```lean
B6.ifaceEq_refl (I : B6.Iface) :
  B6.ifaceEq I I = true
```

**A827** `ifaceEq_symm` — `Iface` — axiomes `#[propext]` — modules : B4, B6

```lean
B6.ifaceEq_symm {I J : B6.Iface}
  (h : B6.ifaceEq I J = true) : B6.ifaceEq J I = true
```

**A828** `ifaceEq_trans` — `Iface` — axiomes `#[propext]` — modules : B4, B6

```lean
B6.ifaceEq_trans {I J K : B6.Iface}
  (h1 : B6.ifaceEq I J = true) (h2 : B6.ifaceEq J K = true) :
  B6.ifaceEq I K = true
```

**A829** `idxOf_map_of_injOn` — `Iface` — axiomes `#[propext, Quot.sound]` — modules : B6

```lean
B6.idxOf_map_of_injOn {f : Nat → Nat} {l : List Nat} {r : Nat} :
  (∀ (a : Nat), a ∈ l → ∀ (b : Nat), b ∈ l → f a = f b → a = b) →
    r ∈ l → List.idxOf (f r) (List.map f l) = List.idxOf r l
```

**A830** `idxOf_map_of_injective` — `Iface` — axiomes `#[propext, Quot.sound]` — modules : B6

```lean
B6.idxOf_map_of_injective {f : Nat → Nat} (hf : Function.Injective f) (l : List Nat)
  (r : Nat) : List.idxOf (f r) (List.map f l) = List.idxOf r l
```

**A831** `ifaceEq_map` — `Iface` — axiomes `#[propext, Quot.sound]` — modules : B4, B6

```lean
B6.ifaceEq_map {σ : Nat → Nat} (hσ : Function.Injective σ)
  (I J : B6.Iface) :
  B6.ifaceEq (B6.Iface.map σ I) J = B6.ifaceEq I J
```

**A832** `idxOf_lt` — `Iface` — axiomes `#[propext]` — modules : B6

```lean
B6.idxOf_lt {l : List Nat} {r : Nat} : r ∈ l → List.idxOf r l < l.length
```

**A833** `getD_idxOf` — `Iface` — axiomes `#[propext]` — modules : B6

```lean
B6.getD_idxOf {l : List Nat} {r : Nat} : r ∈ l → l.getD (List.idxOf r l) 0 = r
```

**A834** `ifaceEq_iff` — `Iface` — axiomes `#[propext, Quot.sound]` — modules : B4, B6

```lean
B6.ifaceEq_iff {I J : B6.Iface} (hI : I.wf = true)
  (hJ : J.wf = true) :
  B6.ifaceEq I J = true ↔
    ∃ σ,
      (∀ (a : Nat), a ∈ I.roles → ∀ (b : Nat), b ∈ I.roles → σ a = σ b → a = b) ∧
        B6.Iface.map σ I = J
```

**A835** `interface_equality_instances` — `IfaceWitnesses` — axiomes `#[]` — modules : B4, B6

```lean
B6.W.interface_equality_instances :
  B6.W.ifR.wf = true ∧
    B6.W.ren.wf = true ∧
      B6.ifaceEq B6.W.ifR B6.W.ren = true ∧
        B6.W.fused.wf = false ∧
          B6.ifaceEq B6.W.ifR B6.W.fused = false ∧
            B6.ifaceEq B6.W.ifR
                  (have __src := B6.W.ifR;
                  {
                    params :=
                      [(2, 11, B4.PMode.observeAccess),
                        (1, 10, B4.PMode.modifyAccess)],
                    recv := __src.recv, rels := __src.rels, reqs := __src.reqs, deps := __src.deps,
                    pre := __src.pre, recvPre := __src.recvPre, alts := __src.alts,
                    duties := __src.duties, recvDuties := __src.recvDuties, transf := __src.transf,
                    share := __src.share, wait := __src.wait }) =
                false ∧
              B6.ifaceEq B6.W.ifR
                    (have __src := B6.W.ifR;
                    { params := __src.params, recv := some B6.RecvMode.observe,
                      rels := __src.rels, reqs := __src.reqs, deps := __src.deps, pre := __src.pre,
                      recvPre := __src.recvPre, alts := __src.alts, duties := __src.duties,
                      recvDuties := __src.recvDuties, transf := __src.transf, share := __src.share,
                      wait := __src.wait }) =
                  false ∧
                B6.ifaceEq B6.W.ifR
                      (have __src := B6.W.ifR;
                      { params := __src.params, recv := __src.recv, rels := __src.rels,
                        reqs := [(0, B4.KMode.modify)], deps := __src.deps,
                        pre := __src.pre, recvPre := __src.recvPre, alts := __src.alts,
                        duties := __src.duties, recvDuties := __src.recvDuties,
                        transf := __src.transf, share := __src.share, wait := __src.wait }) =
                    false ∧
                  B6.ifaceEq B6.W.ifR
                        (have __src := B6.W.ifR;
                        { params := __src.params, recv := __src.recv, rels := __src.rels,
                          reqs := __src.reqs, deps := __src.deps,
                          pre :=
                            [(1, B6.Eff.read), (2, B6.Eff.read)],
                          recvPre := __src.recvPre, alts := __src.alts, duties := __src.duties,
                          recvDuties := __src.recvDuties, transf := __src.transf,
                          share := __src.share, wait := __src.wait }) =
                      false ∧
                    B6.ifaceEq B6.W.ifR
                          (have __src := B6.W.ifR;
                          { params := __src.params, recv := __src.recv, rels := __src.rels,
                            reqs := __src.reqs, deps := __src.deps, pre := __src.pre,
                            recvPre := __src.recvPre, alts := [(20, [2])], duties := __src.duties,
                            recvDuties := __src.recvDuties, transf := __src.transf,
                            share := __src.share, wait := __src.wait }) =
                        false ∧
                      B6.ifaceEq B6.W.ifR
                            (have __src := B6.W.ifR;
                            { params := __src.params, recv := __src.recv, rels := __src.rels,
                              reqs := __src.reqs, deps := __src.deps, pre := __src.pre,
                              recvPre := __src.recvPre, alts := __src.alts, duties := [],
                              recvDuties := __src.recvDuties, transf := __src.transf,
                              share := __src.share, wait := __src.wait }) =
                          false ∧
                        B6.compat
                              { code := 1, env := [3, 4], iface := B6.W.ifR }
                              { code := 2, env := [9], iface := B6.W.ren } =
                            true ∧
                          B6.joinOK
                                [B6.W.ifR, B6.W.ren] =
                              true ∧
                            B6.joinOK
                                  [B6.W.ifR,
                                    have __src := B6.W.ifR;
                                    { params := __src.params,
                                      recv := some B6.RecvMode.observe,
                                      rels := __src.rels, reqs := __src.reqs, deps := __src.deps,
                                      pre := __src.pre, recvPre := __src.recvPre,
                                      alts := __src.alts, duties := __src.duties,
                                      recvDuties := __src.recvDuties, transf := __src.transf,
                                      share := __src.share, wait := __src.wait }] =
                                false ∧
                              B6.compat
                                    { code := 3, env := [5],
                                      iface :=
                                        have __src := B6.W.ifR;
                                        { params := __src.params,
                                          recv := some B6.RecvMode.observe,
                                          rels := __src.rels, reqs := __src.reqs,
                                          deps := __src.deps, pre := __src.pre,
                                          recvPre := __src.recvPre, alts := __src.alts,
                                          duties := __src.duties, recvDuties := __src.recvDuties,
                                          transf := __src.transf, share := __src.share,
                                          wait := __src.wait } }
                                    { code := 4, env := [],
                                      iface :=
                                        have __src := B6.W.ren;
                                        { params := __src.params,
                                          recv := some B6.RecvMode.observe,
                                          rels := __src.rels, reqs := __src.reqs,
                                          deps := __src.deps, pre := __src.pre,
                                          recvPre := __src.recvPre, alts := __src.alts,
                                          duties := __src.duties, recvDuties := __src.recvDuties,
                                          transf := __src.transf, share := __src.share,
                                          wait := __src.wait } } =
                                  true ∧
                                B6.compat
                                    { code := 3, env := [5],
                                      iface :=
                                        have __src := B6.W.ifR;
                                        { params := __src.params,
                                          recv := some B6.RecvMode.observe,
                                          rels := __src.rels, reqs := __src.reqs,
                                          deps := __src.deps, pre := __src.pre,
                                          recvPre := __src.recvPre, alts := __src.alts,
                                          duties := __src.duties, recvDuties := __src.recvDuties,
                                          transf := __src.transf, share := __src.share,
                                          wait := __src.wait } }
                                    { code := 1, env := [3, 4],
                                      iface := B6.W.ifR } =
                                  false
```

**A836** `eligibility_at_the_boundary` — `IfaceWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.eligibility_at_the_boundary :
  B6.eligAt B6.W.ifN { transf := true, share := false } = false ∧
    B6.eligAt B6.W.ifT { transf := true, share := false } = true ∧
      B6.eligDeclOK B6.W.ifT { transf := true, share := true } =
          true ∧
        B6.eligDeclOK B6.W.ifT { transf := false, share := true } =
            false ∧
          B6.eligLocal { transf := true, share := false }
                { transf := true, share := false } =
              true ∧
            B6.eligLocal { transf := true, share := false }
                  { transf := false, share := true } =
                false ∧
              B6.eligAt B6.W.ifT
                    { transf := false, share := true } =
                  false ∧
                B4.obs
                      [Corpus.Op.enter []
                          [B2.Lot14.lf, B2.Lot14.pt 0,
                            B2.Lot14.lf, B2.Lot14.pt 2],
                        Corpus.Op.write 0 [1], Corpus.Op.pin 1,
                        Corpus.Op.transfer 0 2] =
                    B4.Obs.stopped 3 Corpus.Verdict.reject ∧
                  B4.obs
                        [Corpus.Op.enter []
                            [B2.Lot14.lf, B2.Lot14.pt 0,
                              B2.Lot14.lf, B2.Lot14.pt 2],
                          Corpus.Op.write 0 [1], Corpus.Op.transfer 0 2] =
                      B4.Obs.accepted 3 ∧
                    B4.obs
                        [Corpus.Op.enter []
                            [B2.Lot14.lf, B2.Lot14.pt 0,
                              B2.Lot14.lf, B2.Lot14.pt 2],
                          Corpus.Op.write 0 [1], Corpus.Op.pin 1, Corpus.Op.unpin 0,
                          Corpus.Op.transfer 0 2] =
                      B4.Obs.accepted 5
```

**A837** `prefix_effect_without_return` — `IfaceWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.prefix_effect_without_return :
  B6.W.vd B6.W.L0 B6.W.preE3
        B6.W.dvg =
      some (B4.Obs.accepted 7) ∧
    B6.W.vd B6.W.L0 B6.W.preE3
          B6.W.tgt =
        some (B4.Obs.accepted 8) ∧
      Option.map (fun q => B6.returns q.fst) B6.W.dvg = some false ∧
        B6.W.chk
              (fun c p =>
                decide
                  (B6.prefixEffects false c p =
                    [(B6.Prov.param 0, B6.Eff.write)]))
              B6.W.L0 B6.W.preE3 B6.W.dvg =
            some true ∧
          B6.W.chk (B6.retOnlyOK false B6.W.ifRO [])
                B6.W.L0 B6.W.preE3 B6.W.dvg =
              some true ∧
            B6.W.chk
                  (B6.prefixOK false B6.W.ifRO [])
                  B6.W.L0 B6.W.preE3 B6.W.dvg =
                some false ∧
              B6.W.chk
                    (B6.retOnlyOK false B6.W.ifRO [])
                    B6.W.L0 B6.W.preE3 B6.W.tgt =
                  some false ∧
                B6.W.chk
                    (B6.prefixOK false B6.W.ifRW [])
                    B6.W.L0 B6.W.preE3 B6.W.dvg =
                  some true
```

**A838** `consumption_is_a_prefix_effect` — `IfaceWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.consumption_is_a_prefix_effect :
  B6.W.chk
        (fun c p =>
          decide
            (B6.prefixEffects true c p =
              [(B6.Prov.param 0, B6.Eff.consume)]))
        B6.W.L0 B6.W.envD1 B6.W.d2neg =
      some true ∧
    B6.W.chk (B6.prefixOK true B6.W.ifW [])
          B6.W.L0 B6.W.envD1 B6.W.d2neg =
        some false ∧
      B6.W.chk
          (B6.prefixOK true
            (have __src := B6.W.ifW;
            { params := __src.params, recv := __src.recv, rels := __src.rels, reqs := __src.reqs,
              deps := __src.deps, pre := __src.pre,
              recvPre := [B6.Eff.write, B6.Eff.consume],
              alts := __src.alts, duties := __src.duties, recvDuties := __src.recvDuties,
              transf := __src.transf, share := __src.share, wait := __src.wait })
            [])
          B6.W.L0 B6.W.envD1 B6.W.d2neg =
        some true
```

**A839** `global_storage_at_the_contract` — `IfaceWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.global_storage_at_the_contract :
  B6.W.chk (B6.prefixOK false B6.W.ifSF [])
        B6.W.LG B6.W.envG
        (B6.W.cl B6.W.LG B6.W.envG [] [] []
          [B6.W.wr (B4.Ref.abs 0) [B4.Ref.abs 0]]) =
      some false ∧
    B6.W.vd B6.W.LG B6.W.envG
          (B6.W.cl B6.W.LG B6.W.envG [] [] []
            [B6.W.wr (B4.Ref.abs 0)
                [B4.Ref.abs 0]]) =
        some (B4.Obs.stopped 7 Corpus.Verdict.reject) ∧
      B6.W.chk (B6.prefixOK true B6.W.ifSI [4])
            B6.W.LG B6.W.envG
            (B6.W.gInv B6.W.envG) =
          some false ∧
        B6.W.vd B6.W.LG B6.W.envG
              (B6.W.gInv B6.W.envG) =
            some (B4.Obs.accepted 12) ∧
          B6.W.chk (B6.prefixOK false B6.W.ifRq [])
                B6.W.LG B6.W.preR3 B6.W.planR3 =
              some true ∧
            B6.W.vd B6.W.LG B6.W.preR3
                  B6.W.planR3 =
                some (B4.Obs.accepted 6) ∧
              B6.W.chk
                    (B6.prefixOK false B6.W.ifSF [])
                    B6.W.LG B6.W.preR3 B6.W.planR3 =
                  some false ∧
                B6.W.chk
                      (B6.prefixOK true B6.W.ifCv [4])
                      B6.W.LG B6.W.envG
                      (B6.W.gInv B6.W.envG) =
                    some true ∧
                  B6.W.chk
                        (B6.prefixOK true B6.W.ifCv [4])
                        B6.W.LG B6.W.envG
                        (B6.W.call0 B6.W.LG
                          B6.W.envG B6.RecvMode.modify
                          B6.W.envDG
                          [B6.W.wr (B4.Ref.abs 0)
                              [B4.Ref.abs 0]]) =
                      some false ∧
                    B6.W.vd B6.W.LG B6.W.envG
                        (B6.W.call0 B6.W.LG
                          B6.W.envG B6.RecvMode.modify
                          B6.W.envDG
                          [B6.W.wr (B4.Ref.abs 0)
                              [B4.Ref.abs 0]]) =
                      some (B4.Obs.stopped 10 Corpus.Verdict.reject)
```

**A840** `table_association` — `IfaceWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.table_association :
  B4.obs B6.W.tT = B4.Obs.accepted 11 ∧
    B6.tableOK B6.W.codeB B6.W.stateB
          B6.W.tBad =
        false ∧
      B6.tableOK B6.W.codeB B6.W.stateB
            B6.W.tOK =
          true ∧
        B6.replaceOK B6.W.codeB B6.W.stateB
              B6.W.tOK 0 { code := 1, state := 0 } =
            true ∧
          B6.replaceOK B6.W.codeB B6.W.stateB
                B6.W.tOK 0 { code := 2, state := 0 } =
              false ∧
            B6.select B6.W.tOK 0 = some { code := 1, state := 0 } ∧
              B6.assocOK B6.W.codeB B6.W.stateB
                    { code := 1, state := 0 } =
                  true ∧
                B6.W.ob B6.W.L0 B6.W.tT
                      (B6.W.call0 B6.W.L0 B6.W.tT
                        B6.RecvMode.modify B6.W.eA
                        [B6.W.wr (B4.Ref.abs 5)
                            [B4.Ref.abs 0]]) =
                    some
                      ([B4.KOp.derive 2 [4] B4.KMode.observe,
                          B4.KOp.release 7,
                          B4.KOp.derive 2 [4] B4.KMode.modify,
                          B4.KOp.enter [8] [], B4.KOp.write 5 [0],
                          B4.KOp.exit],
                        B4.Obs.accepted 17) ∧
                  B4.obs
                        (B6.W.tT ++
                          [Corpus.Op.derive 2 [4] Access.Mode.observe,
                            Corpus.Op.read 7 [4]]) =
                      B4.Obs.accepted 13 ∧
                    B4.obs
                          (B6.W.tT ++
                            [Corpus.Op.derive 2 [4] Access.Mode.observe,
                              Corpus.Op.write 2 [4]]) =
                        B4.Obs.stopped 12 Corpus.Verdict.reject ∧
                      B6.ifaceEq B6.W.ifSI
                            B6.W.ifSI =
                          true ∧
                        B6.W.vd B6.W.L0 B6.W.tT
                              (B6.W.call0 B6.W.L0
                                B6.W.tT B6.RecvMode.modify
                                B6.W.eB
                                [B6.W.wr (B4.Ref.abs 6)
                                    [B4.Ref.abs 1]]) =
                            some (B4.Obs.accepted 17) ∧
                          B6.W.vd B6.W.L0 B6.W.tT
                                (B6.W.call0 B6.W.L0
                                  B6.W.tT B6.RecvMode.modify
                                  B6.W.eA
                                  [B6.W.wr (B4.Ref.abs 6)
                                      [B4.Ref.abs 1]]) =
                              some (B4.Obs.stopped 15 Corpus.Verdict.reject) ∧
                            B6.W.vd B6.W.L0 B6.W.tT
                                (B6.W.call0 B6.W.L0
                                  B6.W.tT B6.RecvMode.modify
                                  B6.W.eB
                                  [B6.W.wr (B4.Ref.abs 5)
                                      [B4.Ref.abs 0]]) =
                              some (B4.Obs.stopped 15 Corpus.Verdict.reject)
```

**A841** `stale_designation_and_copy` — `IfaceWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.stale_designation_and_copy :
  B4.obs B6.W.tb = B4.Obs.accepted 4 ∧
    B4.obs (B6.W.tb ++ [Corpus.Op.write 0 [1]]) =
        B4.Obs.stopped 4 Corpus.Verdict.reject ∧
      B4.obs
            (B6.W.tb ++
              [Corpus.Op.write 1 [3], Corpus.Op.release 2, Corpus.Op.write 0 [1],
                Corpus.Op.read 1 [3]]) =
          B4.Obs.accepted 8 ∧
        B4.obs
            (B6.W.tb ++
              [Corpus.Op.write 1 [3], Corpus.Op.release 2, Corpus.Op.write 0 [1],
                Corpus.Op.read 2 [1]]) =
          B4.Obs.stopped 7 Corpus.Verdict.reject
```

**A842** `handle_is_no_authority` — `IfaceWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.handle_is_no_authority :
  B4.obs B6.W.arB = B4.Obs.accepted 6 ∧
    B4.obs
          (B6.W.arB ++
            [Corpus.Op.derive 3 [5] Access.Mode.observe,
              Corpus.Op.enter [5] [B2.Lot14.lf], Corpus.Op.read 5 [5],
              Corpus.Op.write 6 [6], Corpus.Op.issue 0 [2] 6]) =
        B4.Obs.stopped 10 Corpus.Verdict.reject ∧
      B4.obs
            (B6.W.arB ++
              [Corpus.Op.derive 0 [0] Access.Mode.modify,
                Corpus.Op.enter [5] [B2.Lot14.lf],
                Corpus.Op.issue 0 [2] 6]) =
          B4.Obs.accepted 9 ∧
        Option.map (fun L => L.kern.A[7]?)
            (Corpus.lrun B2.Lot14.kB (Arena.LState.init [])
              (B6.W.arB ++
                [Corpus.Op.derive 0 [0] Access.Mode.modify,
                  Corpus.Op.enter [5] [B2.Lot14.lf],
                  Corpus.Op.issue 0 [2] 6])) =
          some
            (some
              { mode := Access.Mode.modify, origin := some 4, footprint := [2],
                holder := Access.Holder.place 6, active := true })
```

**A843** `raw_inv` — `Compose` — axiomes `#[propext, Quot.sound]` — modules : B6, Access

```lean
B6.raw_inv {k : Access.K}
  {plan : List Access.KernelOp} {Indep : Access.KernelOp → Prop}
  {Inv : Nat → Access.S3 → Prop}
  (htr :
    ∀ (i : Nat) (s s' : Access.S3) (o : Access.KernelOp),
      plan[i]? = some o →
        Inv i s →
          Access.KernelOp.Step k o s (Access.Outcome3.ok s') →
            Inv (i + 1) s')
  (hst :
    ∀ (i : Nat) (s s' : Access.S3) (op : Access.KernelOp),
      Indep op →
        Inv i s →
          Access.KernelOp.Step k op s (Access.Outcome3.ok s') →
            Inv i s')
  {i j : Nat} {s t : Access.S3} {evs : List B6.Ev} :
  B6.Raw k plan Indep i s evs j t → Inv i s → Inv j t
```

**A844** `f1_no_reject` — `Compose` — axiomes `#[propext, Quot.sound]` — modules : B6, Access

```lean
B6.f1_no_reject {k : Access.K}
  {plan : List Access.KernelOp} {Indep : Access.KernelOp → Prop}
  {Inv : Nat → Access.S3 → Prop} {s0 : Access.S3}
  (h : B6.F1Prem k plan Indep Inv s0) {evs : List B6.Ev} {i : Nat}
  {s : Access.S3} (hr : B6.Raw k plan Indep 0 s0 evs i s)
  {o : Access.KernelOp} (ho : plan[i]? = some o) :
  ¬Access.KernelOp.Step k o s Access.Outcome3.reject
```

**A845** `step_det` — `Compose` — axiomes `#[propext, Quot.sound]` — modules : B6, Access

```lean
B6.step_det {k : Access.K} {op : Access.KernelOp}
  {s : Access.S3}
  {o₁ o₂ : Access.Outcome3 Access.S3}
  (h₁ : Access.KernelOp.Step k op s o₁)
  (h₂ : Access.KernelOp.Step k op s o₂) : o₁ = o₂
```

**A846** `orun_det` — `Compose` — axiomes `#[propext, Quot.sound]` — modules : B5, B6, Access

```lean
B6.orun_det {k : Access.K} {s t₁ t₂ : Access.S3}
  {ops : List Access.KernelOp} :
  B5.ORun k s ops t₁ → B5.ORun k s ops t₂ → t₁ = t₂
```

**A847** `orun_split` — `Compose` — axiomes `#[propext, Quot.sound]` — modules : B5, B6, Access

```lean
B6.orun_split {k : Access.K} {s t : Access.S3}
  {ops : List Access.KernelOp} (i : Nat) :
  B5.ORun k s ops t →
    ∃ m,
      B5.ORun k s (List.take i ops) m ∧
        B5.ORun k m (List.drop i ops) t
```

**A848** `orun_snoc` — `Compose` — axiomes `#[propext, Quot.sound]` — modules : B5, B6, Access

```lean
B6.orun_snoc {k : Access.K} {s m t : Access.S3}
  {ops : List Access.KernelOp} {op : Access.KernelOp} :
  B5.ORun k s ops m →
    Access.KernelOp.Step k op m (Access.Outcome3.ok t) →
      B5.ORun k s (ops ++ [op]) t
```

**A849** `run_prem` — `Compose` — axiomes `#[propext, Quot.sound]` — modules : B5, B6, Access

```lean
B6.run_prem {k : Access.K} {s0 t : Access.S3}
  {plan : List Access.KernelOp} (h : B5.ORun k s0 plan t) :
  B6.F1Prem k plan B6.isRead
    (fun i s => B5.ORun k s0 (List.take i plan) s) s0
```

**A850** `free_dead` — `Compose` — axiomes `#[propext, Quot.sound]` — modules : B6, Access, Access.Preserve

```lean
B6.free_dead {k : Access.K} {s s' : Access.S3}
  {u a : Nat}
  (h :
    Access.KernelOp.Step k (Access.KernelOp.free u a) s
      (Access.Outcome3.ok s')) :
  s'.dead u = true
```

**A851** `storage_ended` — `Compose` — axiomes `#[propext, Quot.sound]` — modules : B6, Access, Access.Preserve

```lean
B6.storage_ended {k : Access.K}
  {plan : List Access.KernelOp} {Indep : Access.KernelOp → Prop}
  {j u a : Nat} (hj : plan[j]? = some (Access.KernelOp.free u a))
  (hlater :
    ∀ (i : Nat) (o : Access.KernelOp),
      j < i → plan[i]? = some o → B6.DeadPres k o)
  (hind : ∀ (op : Access.KernelOp), Indep op → B6.DeadPres k op)
  {i n : Nat} {s t : Access.S3} {evs : List B6.Ev}
  (hr : B6.Raw k plan Indep i s evs n t) (hi : i ≤ j ∨ s.dead u = true)
  (hn : j < n) : B6.StorageEnded [u] t
```

**A852** `kstep_of` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.kstep_of {L L' : Arena.LState} {o : Corpus.Op}
  {ko : Access.KernelOp} (hk : B6.W.kOf o = some ko)
  (h : Corpus.lstep B2.Lot14.kB L o = Access.Outcome3.ok L') :
  Access.KernelOp.Step B2.Lot14.kB ko L.kern
    (Access.Outcome3.ok L'.kern)
```

**A853** `kreject_of` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.kreject_of {L : Arena.LState} {o : Corpus.Op}
  {ko : Access.KernelOp} (hk : B6.W.kOf o = some ko)
  (h :
    Corpus.verdictOf (Corpus.lstep B2.Lot14.kB L o) =
      Corpus.Verdict.reject) :
  Access.KernelOp.Step B2.Lot14.kB ko L.kern
    Access.Outcome3.reject
```

**A854** `lrun_orun` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.lrun_orun {L L' : Arena.LState} {os : List Corpus.Op}
  {kos : List Access.KernelOp} :
  Corpus.lrun B2.Lot14.kB L os = some L' →
    List.mapM B6.W.kOf os = some kos →
      B5.ORun B2.Lot14.kB L.kern kos L'.kern
```

**A855** `run_of` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.run_of {L : Arena.LState} {os : List Corpus.Op}
  (h₁ : (Corpus.lrun B2.Lot14.kB L os).isSome = true)
  (h₂ : (List.mapM B6.W.kOf os).isSome = true) :
  B5.ORun B2.Lot14.kB L.kern (B6.W.kp os)
    (B6.W.fin L os).kern
```

**A856** `orun_raw` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : B5, B6, Access

```lean
B6.W.orun_raw {k : Access.K}
  {plan : List Access.KernelOp} {Indep : Access.KernelOp → Prop}
  {i : Nat} {s t : Access.S3} {evs : List B6.Ev}
  {ops : List Access.KernelOp} :
  B6.W.evOps plan i evs = some ops →
    B5.ORun k s ops t →
      (∀ (op : Access.KernelOp), B6.Ev.intf op ∈ evs → Indep op) →
        ∃ j, B6.Raw k plan Indep i s evs j t
```

**A857** `raw_nreq` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : B6, Access

```lean
B6.W.raw_nreq {k : Access.K}
  {plan : List Access.KernelOp} {Indep : Access.KernelOp → Prop}
  {i j : Nat} {s t : Access.S3} {evs : List B6.Ev}
  (h : B6.Raw k plan Indep i s evs j t) : j = i + B6.W.nreq evs
```

**A858** `composition_instance` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.composition_instance :
  (B6.W.kp B6.W.a1).length = 13 ∧
    (B6.W.kp B6.W.a1).getLast? =
        some Access.KernelOp.exit ∧
      (∀ (evs : List B6.Ev) (i : Nat) (s : Access.S3),
          B6.Raw B2.Lot14.kB
              (B6.W.kp B6.W.a1) B6.isRead 0
              B6.W.L0.kern evs i s →
            ∀ (o : Access.KernelOp),
              (B6.W.kp B6.W.a1)[i]? = some o →
                ¬Access.KernelOp.Step B2.Lot14.kB o s
                    Access.Outcome3.reject) ∧
        ∃ j t,
          B6.Raw B2.Lot14.kB
              (B6.W.kp B6.W.a1) B6.isRead 0
              B6.W.L0.kern B6.W.evsX j t ∧
            j = 13
```

**A859** `rejected_plan_has_no_premises` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.rejected_plan_has_no_premises :
  ¬∃ Inv,
      B6.F1Prem B2.Lot14.kB
        (B6.W.kp B6.W.bad) B6.isRead Inv
        B6.W.L0.kern
```

**A860** `storage_ended_instance` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access, Access.Preserve

```lean
B6.W.storage_ended_instance :
  B4.obs B6.W.uF = B4.Obs.accepted 4 ∧
    (∀ (evs : List B6.Ev) (n : Nat) (t : Access.S3),
        B6.Raw B2.Lot14.kB
            (B6.W.kp B6.W.uF) B6.isRead 0
            B6.W.L0.kern evs n t →
          3 < n → B6.StorageEnded [3] t) ∧
      ∃ n t,
        B6.Raw B2.Lot14.kB
            (B6.W.kp B6.W.uF) B6.isRead 0
            B6.W.L0.kern B6.W.evsU n t ∧
          3 < n
```

**A861** `basic_keeps_auth` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B6, Corpus, Access

```lean
B6.W.basic_keeps_auth {op : Access.KernelOp}
  {s s' : Access.S3} (hb : B6.basicOp op = true)
  (hs :
    Access.KernelOp.Step B2.Lot14.kB op s
      (Access.Outcome3.ok s'))
  (a : Nat) : a < s.A.length → s'.A[a]? = s.A[a]?
```

**A862** `whole_along_a_body` — `ComposeWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.whole_along_a_body :
  B6.W.kp
        (List.take 2 (List.drop B6.W.p6 B6.W.fullD)) =
      [Access.KernelOp.write 4 [0], Access.KernelOp.write 6 [3]] ∧
    B6.Whole B6.W.schD B6.W.afterBody.kern = true ∧
      B6.W.U4 B6.W.afterBody.kern
```

**A863** `information_for_b7` — `ExportWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.information_for_b7 :
  Option.map (fun x => x.captures)
        (B6.W.infoAt B6.W.L0 B6.W.envMut [1, 2]
          [(1, 2)] true B6.W.invM) =
      some [3] ∧
    Option.map (fun x => x.holders)
          (B6.W.infoAt B6.W.L0 B6.W.envMut [1, 2]
            [(1, 2)] true B6.W.invM) =
        some [(3, Access.Holder.place 2)] ∧
      Option.map (fun x => x.owners)
            (B6.W.infoAt B6.W.L0 B6.W.envMut [1, 2]
              [(1, 2)] true B6.W.invM) =
          some
            [(1, Access.Holder.frame 1),
              (2, Access.Holder.frame 1)] ∧
        Option.map (fun x => x.anchors)
              (B6.W.infoAt B6.W.L0 B6.W.envMut
                [1, 2] [(1, 2)] true B6.W.invM) =
            some [(1, []), (2, [3])] ∧
          Option.map (fun x => x.duties)
                (B6.W.infoAt B6.W.L0 B6.W.envMut
                  [1, 2] [(1, 2)] true B6.W.invM) =
              some [(1, 2)] ∧
            Option.map (fun x => x.prefixEff)
                  (B6.W.infoAt B6.W.L0 B6.W.envMut
                    [1, 2] [(1, 2)] true B6.W.invM) =
                some [(B6.Prov.capture 3, B6.Eff.write)] ∧
              Option.map (fun x => x.transmit)
                    (B6.W.infoAt B6.W.L0 B6.W.envMut
                      [1, 2] [(1, 2)] true B6.W.invM) =
                  some [] ∧
                Option.map (fun x => x.footprints)
                      (B6.W.infoAt B6.W.L0
                        B6.W.envMut [1, 2] [] true B6.W.invM) =
                    some [(3, [0])] ∧
                  Option.map (fun x => x.held)
                        (B6.W.infoAt B6.W.L0
                          B6.W.envMut [1, 2] [] true B6.W.invM) =
                      some [(3, Access.Mode.modify)] ∧
                    Option.map (fun x => x.exercisable)
                          (B6.W.infoAt B6.W.L0
                            B6.W.envMut [1, 2] [] true B6.W.invM) =
                        some [3] ∧
                      ((B6.W.cx B6.W.L0
                                B6.W.envMut).bind
                            fun c =>
                            Option.map (fun q => B6.required true c q.fst)
                              B6.W.invM) =
                          some [(3, B6.Eff.write)] ∧
                        B4.obs B6.W.envMutO =
                            B4.Obs.accepted 7 ∧
                          Option.map (fun x => x.captures)
                                (B6.W.infoAt B6.W.L0
                                  B6.W.envMutO [1, 2] [] true
                                  B6.W.invM) =
                              some [3] ∧
                            Option.map (fun x => x.exercisable)
                                  (B6.W.infoAt B6.W.L0
                                    B6.W.envMutO [1, 2] [] true
                                    B6.W.invM) =
                                some [] ∧
                              B6.W.vd B6.W.L0
                                  B6.W.envMutO
                                  (B6.W.call0 B6.W.L0
                                    B6.W.envMutO B6.RecvMode.modify
                                    B6.W.envD
                                    [B6.W.wr (B4.Ref.abs 3)
                                        [B4.Ref.abs 0]]) =
                                some (B4.Obs.stopped 9 Corpus.Verdict.reject)
```

**A864** `disjoint_and_overlapping_closures` — `ExportWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.disjoint_and_overlapping_closures :
  Access.DDSound B2.Lot14.kB ∧
    B4.obs B6.W.preDJ = B4.Obs.accepted 3 ∧
      B4.obs B6.W.dj = B4.Obs.accepted 7 ∧
        B4.obs B6.W.dj2 = B4.Obs.accepted 11 ∧
          B4.obs
                (B6.W.dj ++
                  [Corpus.Op.derive 3 [1] Access.Mode.observe]) =
              B4.Obs.stopped 7 Corpus.Verdict.reject ∧
            B4.obs
                  (B6.W.dj ++
                    [Corpus.Op.derive 0 [1] Access.Mode.observe]) =
                B4.Obs.stopped 7 Corpus.Verdict.reject ∧
              B6.W.vd B6.W.L0 B6.W.dj2
                    B6.W.invA =
                  some (B4.Obs.accepted 17) ∧
                B6.W.vd B6.W.L0
                      (B6.W.cat B6.W.dj2 B6.W.invA)
                      (B6.W.call0 B6.W.L0
                        (B6.W.cat B6.W.dj2
                          B6.W.invA)
                        B6.RecvMode.modify
                        { place := B4.Ref.abs 5,
                          fp := [B4.Ref.abs 6], src := B4.Ref.abs 2,
                          route := [] }
                        [B6.W.wr (B4.Ref.abs 8)
                            [B4.Ref.abs 2]]) =
                    some (B4.Obs.accepted 23) ∧
                  B6.W.vd B6.W.L0 B6.W.dj2
                        (B6.W.call0 B6.W.L0 B6.W.dj2
                          B6.RecvMode.modify
                          { place := B4.Ref.abs 3,
                            fp := [B4.Ref.abs 4],
                            src := B4.Ref.abs 1, route := [] }
                          [B6.W.wr (B4.Ref.abs 6)
                              [B4.Ref.abs 2]]) =
                      some (B4.Obs.stopped 15 Corpus.Verdict.reject) ∧
                    B6.W.vd B6.W.L0
                        (B6.W.cat B6.W.envMut
                          B6.W.invM)
                        (B6.W.call0 B6.W.L0
                          (B6.W.cat B6.W.envMut
                            B6.W.invM)
                          B6.RecvMode.modify B6.W.envD
                          [B6.W.wr (B4.Ref.abs 3)
                              [B4.Ref.abs 0]]) =
                      some (B4.Obs.accepted 18)
```

**A865** `suspended_computation_compatibility` — `ExportWitnesses` — axiomes `#[propext, Quot.sound]` — modules : CF, B4, B5, B6, Corpus, Ern.MemoryModel, Access

```lean
B6.W.suspended_computation_compatibility :
  B4.obs
        [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
          Corpus.Op.derive 0 [0] Access.Mode.observe,
          Corpus.Op.write 0 [0]] =
      B4.Obs.stopped 3 Corpus.Verdict.reject ∧
    B4.obs
          [Corpus.Op.enter [] [B2.Lot14.lf], Corpus.Op.write 0 [0],
            Corpus.Op.derive 0 [0] Access.Mode.observe,
            Corpus.Op.read 0 [0], Corpus.Op.read 1 [0]] =
        B4.Obs.accepted 5 ∧
      B4.obs
            (B5.W.uu ++ [Corpus.Op.pin 3, Corpus.Op.free 3 7]) =
          B4.Obs.stopped 4 Corpus.Verdict.reject ∧
        B4.obs
              (B5.W.uu ++
                [Corpus.Op.pin 3, Corpus.Op.unpin 0, Corpus.Op.free 3 7]) =
            B4.Obs.accepted 6 ∧
          B4.observe B6.W.kX (Arena.LState.init [])
                (B5.W.uu ++ [Corpus.Op.pin 3]) =
              B4.Obs.accepted 4 ∧
            B4.observe B6.W.kX
                  (Arena.LState.init [])
                  (B5.W.uu ++ [Corpus.Op.pin 3, Corpus.Op.unpin 0]) =
                B4.Obs.stopped 4 Corpus.Verdict.reject ∧
              B6.eligAt B6.W.ifT
                    { transf := true, share := false } =
                  true ∧
                B4.obs
                    [Corpus.Op.enter []
                        [B2.Lot14.lf, B2.Lot14.pt 0,
                          B2.Lot14.lf, B2.Lot14.pt 2],
                      Corpus.Op.write 0 [1], Corpus.Op.pin 1, Corpus.Op.transfer 0 2] =
                  B4.Obs.stopped 3 Corpus.Verdict.reject
```


### 6.3 Bilan F2

Aucun statut hérité ne change ; une ligne de bilan ne décharge aucune preuve. « Contribution » désigne seulement ce que les énoncés et témoins de ce travail établissent, avec leurs prémisses. Les registres de B1 et B2 (B6.17.1), les hypothèses détaillées de B5.11 et les restrictions de B5.11.4 sont conservés tels quels ; aucune réouverture sous D15.

#### 6.3.1 Les quinze lignes de B6.17.2

| Ligne héritée | Contribution de B6 | Reste, receveur |
|---|---|---|
| L1 / P26 / B1-R01 / B2-R01 | Identités des captures prises au noyau (A729, A766), deux activations distinctes (A755), renommage du schéma (A715) | substitutions et routes générales : référence B3, B8 |
| L2–L3 / F3 | Ordre de construction élaboré (A753), plan d'interruption (A767) | supports et fins générales : référence B3 |
| L4 / F2 | aucune | référence B3 |
| L5 / F1 | `whole_run` sur la classe de base (A809, A862) ; aucune simulation | simulation et préservation : référence B3 ; B7 |
| B2-R03/H20 | Littéral interrompu (A767–A769) ; action différée sur la machine (A821) | `ScopeClosed` : référence B3, B7/B8 |
| B2-H16 | O12 et O13 sous capture (A803, A808) | ancres communes générales : référence B3 |
| B2-H17 / A150/A160 | pins et capture (A805, A865) | `LogicalFreshness` : référence B3, B7 |
| B2-R08 / EX-22 | Devoirs comme données, T1 sur plans élaborés (A816–A818, A820) ; `EndAdmissible` non instancié | Spec 4, B7 |
| B2-R02 | Installation réelle de l'invocation consommatrice (A782) | capacité, isolation, restitution : B8 |
| L6 / B1-R02 | aucune | référence B3, Spec 4 |
| L7 / B1-R03 | Désignation périmée (A841) | `ValidityOnce.ends`, `Touches` : référence B3, B7/B8 |
| B1-R04/R05 / B2-R04/R05/R06 | Arguments, résultats, capture, évasion (C1–C6, A801–A808), devoirs de la charge (A820) | transmission générale : B7 |
| L8 / B1-R06–08 / B2-R07/H19 | aucune (fragment séquentiel) ; informations pour B7 (A863) | B7 |
| F3 / B1-R09/R10 / B2-R09 | aucune | B8 |
| L9 / P31/P35–37 | `f1_no_reject` sous `F1Prem`, mandataire de `PendingReject` (A844, A858) | `LocalPres`, `PendingReject` de B1 : référence B3, B8 |

B3.5 reste partielle, B3.6 `[P/H]`, F1 et F2 ouvertes, F3 partielle ; E380 reste réfutée par A423.

#### 6.3.2 Les vingt obligations de B6.17.3

| Ligne | Statut hérité | Contribution de B6 |
|---|---|---|
| B4-O01 | `partial` | plans des captures et renommages du schéma (A715, A716) |
| B4-O02 | `partial` | cession du receveur sous observation et remplacement sous modification (A780) |
| B4-O03 | `partial` | protection d'entrée sur parties d'un environnement ; refus avant O6 sur plan élaboré (A790) |
| B4-O04 | `partial` | transfert de l'environnement par l'invocation consommatrice (A782, A783) |
| B4-O05 | `partial` | persistance de la réservation jusqu'à son O8, conditionnelle (A749) |
| B4-O06 | `proved` | aucune |
| B4-O07 | `partial` | chaîne de holders (A781) |
| B4-O08 | `open` | aucune |
| B4-O09 | `open` | réentrance (A789) ; aucune restitution |
| B4-O10 | `partial` | livraison réelle des vues (A806, A807) |
| B4-O11 | `open` | T1 et transport des devoirs comme données (A816, A820) |
| B4-O12 | `partial` | O5 et effets survivants (A808) |
| B4-O13 | `partial` | interfaces, éligibilité et globals (A835–A839) |
| B4-O14 | `partial` | identités prises au noyau (A729) |
| B4-O15 | `partial` | interruption du littéral (A767) |
| B4-O16 | `open` | aucune |
| B4-O17 | `open` | désignation périmée (A841) ; aucune non-réactivation générale |
| B4-O18 | `open` | aucune |
| B4-O19 | `partial` | fragment de composition (A844) |
| B4-O20 | `open` | aucune |

Les limites de B4.10–11 restent applicables : E485 réfutée, A473 sans équivalence générale d'entrée, A461 sans exclusion d'un O4 caché, `ResultDisc` insuffisant sans correspondance complète des témoins.

#### 6.3.3 Les dix-huit obligations de B5 (B6.17.4)

Statuts hérités de B6.17.4 : `proved` A1, A2, B2, B3, B4, C2 ; `partial` A3, B1, C1, C3, D1, D2, D3, E1, E2, E3, F1, F2. Le rapport du bloc B5 (`formal/reports/spec3-b5.md`, 6.1) comptait 9 `proved` et 9 `partial` ; c'est la table de B6.17.4 qui fait foi ici, sans changement.

| Obligation B5 | Contribution de B6 |
|---|---|
| A1, A2 (retraits) | retraits du littéral interrompu en ordre inverse (A767) ; aucune extension |
| A3 | aucune |
| B1 (`desigDisc`) | `desigDisc6` et son lemme de relèvement (A747) ; `witTrace` lit modes, footprints et les deux côtés d'O4 (section 8) |
| B2 | aucune |
| B3 (persistance) | `own_persist` réutilise `plan_persist` avec ses prémisses exactes, segment strictement avant l'O8 (A749) |
| B4 (fin propre) | aucune |
| C1 (arête d'erreur) | arête élaborée du littéral interrompu (A767) |
| C2 | aucune |
| C3 (littéral et productions imbriquées) | numérotation corrigée (A766), littéral imbriqué (A769) |
| D1 (actions différées) | sélection de `close(file)` sur la machine (A821) |
| D2 (T1, T2) | T1 réutilisé sur plans élaborés (A816), T2 (A819) |
| D3 | aucune |
| E1, E2, E3 | aucune |
| F1 | fragment F1 de ce bloc (A844, A851) |
| F2 | ce bilan |

Le complément de B6 sur O8 ne bénéficie d'aucun résultat général de persistance du bloc B5 : `own_persist` en est un emploi conditionnel, sans dérivation de `dueOK` (A2).

#### 6.3.4 B6.17.5, CF-T19, CF-T20, CF-T44, cas et annexe 3

B6.17.5 : voir 6.1.1 (`StorageEnded` dérivée ; les cinq autres composantes non dérivées). CF-T19, CF-T20, CF-T44 et les cas : section 10. Annexe 3 : section 10.4.

## 7. Indépendance de l'élaboration, des disciplines et des contrats

Contrôle demandé au cadre fixé : aucun module d'élaboration, de discipline ou de contrat ne lit un verdict du noyau. Établi par deux calculs (3.5) :

- au niveau des constantes, les neuf modules purs (`Resolve`, `SymPlan`, `Literal`, `OwnStore`, `Invoke`, `Escape`, `Duty`, `Iface`, `Table`) n'atteignent aucune constante de `Ern.MemoryModel.*`, de `Ern.Corpus.*` ni de `Ern.ControlFlow.B3.*` ;
- au niveau des imports, leur fermeture transitive ne contient aucun de ces modules (table de 3.5).

Les contrôles purs lisent des projections d'état (`View`, `STrace`) que les témoins calculent (`Run.annot6`, `Run.view`), jamais un verdict. `witTrace`, `ownCheck`, `escapeOK`, `prefixOK`, `assocOK` sont des fonctions booléennes sur le plan et ces projections. La seule lecture d'état dans un énoncé de contrat (`required` contre `exercisable` dans `Export`) passe par `Access.Basic`, sans pas du noyau.

Les adaptateurs (`Adapter`, `Run`), les preuves sur le noyau (`OwnStoreKernel`, `Integrity`, `Compose`) et `Export` dépendent du noyau par construction ; aucun module pur ne les importe.

## 8. Correspondance

`witTrace` (`OwnStore`, E-ids en 5.4) lit, pour chaque pas accepté et la requête refusée, les droits exercés (`needs` : autorité nommée, mode, footprint ; les deux côtés d'un O4 ; autorité et destination d'un O8) et exige un témoin valide dans l'état avant le pas (`witValid` : autorité active, mode propre suffisant, footprint inclus). `ownCheck` lit l'O8 exécuté contre `OwnSpec`.

| Limite de B5.11.4 | Ce que le contrôle de B6 lit | Sens de l'écart au bloc B5 | Résultat ici | Jumeau, verdicts indépendants |
|---|---|---|---|---|
| Témoins absents sur des pas élaborés (`elaborated_edge_fails_the_witness_correspondence`) | chaque opération produite par `elabLit6`, `elabLitInt`, `elabInvoke` porte ses témoins, reconstruits sur la trace | omission | `witTrace` vrai sur les vingt-six exécutions de littéraux élaborés vérifiées par `ck` (A752, A755, A757, A759–A762, A764–A769) ; non évalué sur les plans d'invocation (A780–A782 et suivants) ; aucun théorème « tout plan élaboré passe » | négatif non produit : aucun plan élaboré sans témoin n'est construit |
| Rôles supprimables (`discipline_without_roles_admits_the_rejected_edge`) | les rôles sont produits par l'élaborateur et recalculés (`annot6`) | omission | structurel : aucune annotation n'est une entrée du contrôle | négatif non produit |
| Numérotation fausse après une production imbriquée (`literal_plan_misnumbers_…`) | identités prises au noyau (`SRef.res`) | échec au noyau | A766 : plan B5 rejeté à 8, inchangé ; plan B6 accepté, retraits 4 et 6 ; A729 général | les deux verdicts sur la même entrée |
| Modes et footprints non contrôlés (`witness_check_ignores_transfers_modes_and_footprints`) | mode et footprint de chaque exercice, deux côtés d'O4 (`needs`) | omission | par définition ; positif sur les instances élaborées | négatif non produit (pas de plan élaboré à témoin dégradé) |
| Étiquette de livraison sans transfert (`delivery_label_does_not_establish_the_transfer`) | l'O4 réel de `P` vers `D` et l'état résultant | divergence de protocole | A806 (vues tracées avant et après O7), A807 (destination `Init` refusée au transfert final) | jumeau : destination `Uninit` acceptée (A807) |
| Préparation avant la lecture du discriminant (`preparation_ahead_of_the_read_passes_the_order_check`) | ordre des opérations sémantiques du plan élaboré | permutation acceptée | non repris ici : l'ordre de B5.3.2 n'est pas rejoué (limite de A4) | — |
| Collision des identifiants de places et d'autorités (`destination_check_depends_on_the_numbering_of_authorities`) | deux espaces d'identité (`SRef`, `needs` sépare autorité et places) | faux positif / dépendance de numérotation | structurel (décision 5) ; aucun contrôle ne compare une autorité à une place | négatif non produit |
| Jeton de désallocation lu comme désignation (`deallocation_authority_is_read_as_a_designation`) | `needs` rend `[]` pour O13 : aucun témoin ni désignation sur le jeton | faux positif | structurel (décision 6) ; `free` accepté dans les témoins (A803, A860) | désignation interdite réelle opposée : non produite séparément |
| Destination du stockage propre (`observation_fields_in_both_orders_and_in_the_wrong_leaf`) | feuille de l'O8 contre la feuille que le schéma prescrit (`ownCheck`) | omission (noyau acceptant) | A760 ligne 2 : feuille croisée acceptée par le noyau, refusée par `ownCheck` ; A756 régression | jumeau : feuille prescrite acceptée avec tous les contrôles |

Les limites 1, 2, 4, 6, 7 et 8 ne sont traitées que structurellement ou par instances positives : aucun plan négatif n'exhibe le refus attendu avec son jumeau, et la limite 6 n'a aucun contrôle d'ordre ici. Conséquence sur les statuts (6.1) : A5, B1, C2, C5 et D2, auxquels le brief rattache ces limites, sont `partial` ; A2, A4, B2, D4 et F1 l'étaient déjà pour d'autres raisons. La limite 3 est traitée par A766 et A729, la limite 5 par A806 et A807, la destination du stockage propre par A760.

## 9. Annexe 1

### 9.1 Les vingt et un théorèmes repris

Énoncés réécrits dans les modules de témoins (séquences écrites à la main, verdicts du noyau), chacun avec une docstring qui cite sa source : « Restated from B6.18, witness n; `B6W1.<nom>` of `b6-temoins-etape2.lean` » pour les huit premiers, « Restated from `B6W2.<nom>` of `b6-temoins-etape4.lean` » pour les treize autres. Les fichiers joints ne sont ni copiés ni importés. Rejoués hors dépôt à la tâche 0 (vingt-neuf `#print axioms`). Chaque verdict de la table de l'annexe 1 est reproduit par `decide +kernel`.

| Théorème joint | Fichier | Id ici | Module | Lot |
|---|---|---|---|---|
| `captured_modify_needs_modify_on_its_holder` | B6W1 | A771 | `InvokeWitnesses` | B1 |
| `derivative_cannot_enter_with_the_holder_of_its_origin` | B6W1 | A772 | `InvokeWitnesses` | B4 |
| `storing_the_reservation_or_deriving_again_give_the_same_verdicts` | B6W1 | A758 | `LitWitnesses` | A2 |
| `environment_over_a_callee_local_cannot_be_returned` | B6W1 | A792 | `EscapeWitnesses` | C1 |
| `capture_of_a_unit_blocks_its_end_within_the_frame` | B6W1 | A793 | `EscapeWitnesses` | C2 |
| `environment_observing_its_own_part_neither_moves_nor_ends` | B6W1 | A794 | `EscapeWitnesses` | C3 |
| `captured_global_is_exercised_through_the_environment` | B6W1 | A773 | `InvokeWitnesses` | B5 |
| `result_derived_from_a_capture_keeps_the_capture_not_the_place` | B6W1 | A795 | `EscapeWitnesses` | C4 |
| `view_returned_by_an_invocation_keeps_the_capture` | B6W2 | A796 | `EscapeWitnesses` | C5 |
| `view_of_the_environment_survives_its_parameter_and_freezes_the_environment` | B6W2 | A797 | `EscapeWitnesses` | C5, C4 |
| `derivative_enters_with_the_other_part_only` | B6W2 | A774 | `InvokeWitnesses` | B4 |
| `consuming_invocation_moves_the_capture_into_the_callee` | B6W2 | A775 | `InvokeWitnesses` | B2 |
| `observation_fields_in_both_orders_and_in_the_wrong_leaf` | B6W2 | A756 | `LitWitnesses` | A1, A2 |
| `modify_pointer_field_replaces_its_reservation` | B6W2 | A763 | `LitWitnesses` | A3 |
| `view_returned_by_a_consuming_invocation_outlives_the_capture` | B6W2 | A798 | `EscapeWitnesses` | C5 |
| `second_invocation_depends_on_what_the_result_covers` | B6W2 | A776 | `InvokeWitnesses` | B3 |
| `outside_right_on_an_argument_blocks_the_second_invocation` | B6W2 | A777 | `InvokeWitnesses` | B3 |
| `observing_derivative_enters_with_the_holder_of_its_origin` | B6W2 | A778 | `InvokeWitnesses` | B4 |
| `write_through_two_holders_needs_modify_on_each_link` | B6W2 | A779 | `InvokeWitnesses` | B1 |
| `withdrawn_capture_leaves_an_initialised_leaf` | B6W2 | A799 | `EscapeWitnesses` | C3 |
| `delivered_view_is_reanchored_on_the_first_surviving_origin` | B6W2 | A800 | `EscapeWitnesses` | C5 |

Les trois énoncés de `B5W4` et les cinq de `B5W5` ne sont pas réécrits : ils sont traités en section 8.

### 9.2 Attentes de conception

| Situation | Plan ou contrôle | Attendu | Obtenu |
|---|---|---|---|
| Corps qui écrit par une capture non écrite | `formOK` sur le schéma résolu | refusé à la formation | refusé (A754) |
| Même corps, capture `&mut`, receveur en modification | `formOK`, invocation élaborée | admis | admis (A754, A780) |
| `items[next()]` dans le corps | `resolve`, `envPlan` | aucun `next()` à la création | le plan ne dépend pas de `Body.exprs` (A709, A717) |
| Réservation stockée dans sa feuille prescrite | `ownCheck`, noyau | accepté | accepté (A760) |
| Même réservation dans une autre feuille valable | `ownCheck`, noyau | refusé par la discipline du plan ; accepté par le noyau | noyau accepte, `ownCheck` refuse ; `desigDisc6` passe (A760) |
| Réservation fournisseur d'un autre champ | `desigDisc6` | refusé | refusé par la discipline, noyau acceptant (A760) |
| Fournisseur indépendant | `desigDisc6`, noyau | admis | admis (A760) |
| `a = &mut counter`, `b = move file`, `c = try prepare()`, erreur | `elabLitInt`, noyau | arête d'erreur, `counter` et `file` non consommés, aucun O4 ni O8 | retraits 6 puis 5, aucun O4 ni O8, sources écrites (A767) |
| Même littéral, `b` produit par un appel qui consomme `file` | idem | `file` consommé | `file` non lisible, `counter` écrit (A768) |
| Receveur observation, capture observation, lecture | invocation élaborée | admis | admis (A780) |
| Receveur observation, capture modification, lecture | idem | admis | admis (A780) |
| Receveur observation, capture modification, écriture | idem | refusé | arrêt (A780) |
| Receveur modification, capture modification, écriture | idem | admis | admis (A780) |
| Receveur modification, écriture par une capture d'observation | `formOK` et noyau | refusé | refusé à la formation, arrêt au noyau (A780) |
| `old = move environment.buffer`, puis `try allocate()` qui échoue | `Whole` | refusé | `Whole` faux de l'extraction au retour ; noyau acceptant (A815) |
| `replacement = try allocate()` d'abord | `Whole` | admis | `Whole` sur les deux alternatives (A815) |
| Interface non consommatrice seule, closure à devoir | `t1` | terminaison non admissible | refusée (A817) |
| Closure à devoir abandonnée en fin de scope | `noAbandon` | refusé | refusé, noyau acceptant l'O7 (A818) |
| Invocation consommatrice satisfaisant T1 | `t1`, `dutyRun` | admis | admis, receveur sans devoir (A816) |
| Transfert à un nouveau responsable | `dutyRun` | admis | admis, devoir suivant l'O4 (A818) |
| Retour d'une closure observant une racine locale mourante | noyau | refusé | arrêt à 7 (A801) |
| Construction et invocation avant la fin de la racine | noyau | admis | admis (A801) |
| Retour d'une closure à accès issu d'un paramètre d'origine survivante | noyau | admis | admis, réancrage sur 1 (A801) |
| Retour d'une closure à copie autonome | noyau | admis | admis (A801) |
| Closure transférée vers un scope extérieur, cible dans une unité à fermer | noyau | O13 refusé | arrêt à 7 (A803) |
| Résultat dépendant d'une capture encore détenue | noyau | retrait prématuré refusé, conservation admise | idem (A796, A806) |
| Résultat dépendant d'une racine locale mourante | noyau | livraison refusée ; résultat autonome admis | idem (A807) |
| Autorité intermédiaire mourante | noyau | réancrage au premier origin actif survivant | réancrage sur 4 (A806 (iii')) |
| Déplacement du holder sous une vue | noyau | admis, ou refusé si ancre ou pin invalidé | admis ; refus par §63.5 et §63.8 (A805) |
| Second appel sous un résultat actif | noyau | conflit réel refusé, observation compatible admise | A787, A788 ; A786 réfute la formulation générale |
| `errdefer close(file)`, `closure [move file]`, retour d'erreur | machine, noyau | refusé | action sélectionnée sur la source déplacée (A821) ; noyau : premier refus à l'acquisition (A819) |
| Construction après le dernier échec possible | machine | admis | action avant toute construction (A821) |
| Éligibilité que seul le corps révèle | `eligAt` | refusé | refusé (A836) |
| Contraintes déclarées vérifiées | `eligDeclOK` | admis | admis (A836) |
| Contrat silencieux sur un accès global | `allowed`, noyau | refusé au contrat, y compris noyau acceptant | idem (A839) |
| Requirement global déclaré | `allowed`, noyau | admis | admis par les deux (A839) |
| Capture légale, chaîne couverte | `allowed`, noyau | admis | admis par les deux (A839) |
| Interface de lecture, cible qui écrit puis ne revient pas | `prefixOK` | refusé | refusé ; `retOnlyOK` l'admet (A837) |
| Désignation dépendante invalidée par remplacement | noyau | réutilisation refusée | arrêt ; copie autonome survit (A841) |
| Bonne signature, état de l'autre backend | `assocOK` | refusé | refusé, noyau acceptant (A840) |
| CF-T28 | noyau | refusé ; maintien admis | arrêt à 3 ; jumeau 5 (A865) |
| CF-T29 | noyau, `KX` | refusé ; conservation puis O16 sous `ExternalDone` | arrêt à 4 ; jumeau 6 (A865) |
| CF-T30 | `eligAt`, noyau | refusé ; protocole futur | éligible, transfert arrêté à 3 ; jumeau `open`, B7 (A865) |

## 10. Corpus

Niveaux du refus : résolution et formation (RF), discipline de plan (DP), noyau (N), contrat (C), ressource (R), interface (I). Nature : noyau, élaboration, correspondance, contrat, composition. « Écrit à la main » : séquence écrite directement. « Non instancié » : aucun énoncé de ce travail ne porte le cas.

### 10.1 Cas CF-T attribués à B6 par le brief

| Cas | Énoncé | Refus, niveau | Jumeau | Nature |
|---|---|---|---|---|
| CF-T06 | dernière utilisation apparente suivie d'un nettoyage différé | non instancié (D5, B6-T55) | — | — |
| CF-T16 | nettoyage d'une valeur déjà consommée | A821 (sélection sur la machine), A819 : premier refus à l'acquisition, N | fichier gardé dehors, accès terminé avant `close` (A819) | noyau, correspondance délimitée |
| CF-T17 | échec pendant un nettoyage | non instancié (D5, B6-T58) | — | — |
| CF-T19 | closure capturant une ressource locale qui s'échappe | A801 ligne 1, arrêt à 7, N ; A792 (écrit à la main) | lignes 2–4 de A801 | noyau |
| CF-T20 | closure franchissant une interface séparée, éligibilité découverte dans le corps | A836, I | éligibilité déclarée et vérifiée (A836) | contrat |
| CF-T28 | usage incompatible pendant une attente | A865, arrêt à 3, N | maintien de la restriction, 5 | noyau (test de compatibilité) |
| CF-T29 | perte d'un stockage pinned nécessaire | A865, arrêt à 4, N | conservation puis O16 sous `ExternalDone`, 6 | noyau |
| CF-T30 | migration déduite de l'éligibilité seule | A865 : éligible (`eligAt` vrai), transfert arrêté à 3, N | `open`, receveur B7 (protocole futur) | noyau |
| CF-T44 | global par appel indirect sans contrat | A839 ligne 2 : contrat refuse, noyau accepte (12), C | requirement déclaré (A839) | contrat, noyau |
| CF-T52 | dépendance dans le receveur sans contrat | A802 (receveur), C, noyau acceptant | rétention déclarée (A802) | contrat |
| CF-T57 | réancrage sautant un origin survivant | A806 (iii') : réancrage sur 4, contre la prédiction qui le saute, N | — (le résultat réel est le jumeau) | noyau |
| CF-T58 | global par visibilité du nom | A791 : appelé sans paramètre, aucune autorité, arrêt à 7 (quatre voies), N ; A773 (écrit à la main) | requirement déclaré (A791) | noyau |
| CF-T59 | résultat dans une destination `Init` | A807, arrêt au transfert final (6), N | destination `Uninit` (A807) | noyau |

### 10.2 Cas B6-T01 à B6-T70

| Cas | Lot | Refus : énoncé, niveau | Jumeau | Nature |
|---|---|---|---|---|
| B6-T01 | E4 | A840, C (noyau acceptant) | table couplée (A840) | contrat |
| B6-T02 | A1 | RF : `resolvedOK` refuse une instance référencée qui n'est ni en portée ni nommée par un initialisateur (définition, E-id en 5.4) ; au noyau, un appelé sans paramètre n'exerce aucune autorité (A791) | capture résolue (A752, A753) | élaboration, noyau |
| B6-T03 | A2, A3 | non instancié (aucune copie de représentation employée comme autorité) | réservation stockée (A758, A759) | — |
| B6-T04 | A3 | A764 : deux champs sur une source (deux `&mut`, `move x` et `&x`), N ; deux `move` de la même source non posés à part | sources distinctes (A764) | noyau, élaboration |
| B6-T05 | A3 | A765, N (§63.3) | champ initialisé transféré (A765) | noyau |
| B6-T06 | A3 | A764, A765, N | parties disjointes sous O2 (A765) | noyau |
| B6-T07 | A2 | non instancié | — | — |
| B6-T08 | A2 | non instancié comme refus | fin préalable puis nouvel O8 dans la même feuille (A814) | — |
| B6-T09 | C3 | A804, N (O8, §65.2/§65.3/§65.5 évalués) | — (région indépendante : non posée à part) | noyau |
| B6-T10 | A2 | A761 : O8 refusé d'une réservation qui couvre sa cible, N | — | noyau, correspondance |
| B6-T11 | C6 | A808, N (O5 ne donne aucune lecture) | droit d'accès distinct (A808) | noyau |
| B6-T12 | D1 | A814, intégrité (noyau acceptant) | nouvel O1 et O8 (A814) | contrat |
| B6-T13 | A2 | A760 ligne 3, DP (noyau acceptant) | fournisseur indépendant (A760) | élaboration |
| B6-T14 | A5 | A766 : plan B5 rejeté à 8, N | plan B6 accepté (A766) | correspondance |
| B6-T15 | concurrence | `open`, B7 | — | — |
| B6-T16 | C4 | A805, §63.5 seul, N | propriétaire déplacé, stockage immobile (A805) | noyau |
| B6-T17 | C4 | A805, §63.8 seul, N | — | noyau |
| B6-T18 | C1 | A801 ligne 1, N | environnement ancré chez l'appelant (A801 ligne 3) | noyau |
| B6-T19 | B2, C4 | A805 : ancienne place non lue, N | lecture par la nouvelle place (A805) | noyau |
| B6-T20 | B1 | A780, A781, RF et N | modification sur toute la chaîne (A781) | noyau, élaboration |
| B6-T21 | B4 | A790 : arrêt avant O6 (O1 de phase 3) sur plan élaboré ; à O6 sur A772, A774 (écrits à la main), N | dérivée seule ou avec l'autre partie (A790) | noyau |
| B6-T22 | E4 | A841, N | extraction autonome préalable (A841) | noyau |
| B6-T23 | B2 | A783, N | nouvelle occurrence (A783) | noyau |
| B6-T24 | B3 | A787, A788, N ; A786 réfute la formulation générale | fin légale de la vue (A787, A788) | noyau |
| B6-T25 | D2 | A815, intégrité (noyau acceptant) | allocation d'abord ; forme consommatrice (A815) | contrat |
| B6-T26 | B3 | A789, N | accès dérivé du paramètre courant (A789) | noyau |
| B6-T27 | C3 | A799 (écrit à la main), A814, N et intégrité | autorité active jusqu'à sa dernière demande | noyau, contrat |
| B6-T28 | C4 | A796, A797 (écrits à la main), N | fin préalable de la vue | noyau |
| B6-T29 | C6 | A808, N | ressources gardées (A808) | noyau |
| B6-T30 | C1 | A801 ligne 1, A792, N | copie autonome (A801 ligne 4) | noyau |
| B6-T31 | C2 | A803, A793, N | usage et fin avant la fermeture (A803) | noyau |
| B6-T32 | C5 | A806 (iii), A798, N | résultat ancré sur une ressource survivante | noyau |
| B6-T33 | C5 | A806 (iii'), N | premier origin survivant | noyau |
| B6-T34 | C1 | A802 (receveur), C | effet déclaré (A802) | contrat |
| B6-T35 | C1 | A802 (autre place modifiée), C | invocation locale sans conservation | contrat |
| B6-T36 | C2 | A803 (binding d'itération), N | copie autonome (A803) | noyau |
| B6-T37 | C5 | A807, N | destination `Uninit` (A807) | noyau |
| B6-T38 | C5 | A807 : `r` n'apparaît qu'à sa dérivation, à O6 et au transfert final | usage unique | élaboration |
| B6-T39 | E4 | non instancié | — | — |
| B6-T40 | E2 | A835 (branches incompatibles), I | interface commune (A835) | contrat |
| B6-T41 | E1 | A836, I | éligibilité portée par l'interface (A836) | contrat |
| B6-T42 | E5, B5 | A839, C | requirement déclaré ; capture couverte (A839) | contrat, noyau |
| B6-T43 | B5 | A791, A773, N | chaîne d'accès dérivés ; exercice par l'environnement (A791) | noyau |
| B6-T44 | E3 | A837, I (noyau acceptant le préfixe) | contrat couvrant l'effet (A837) | contrat |
| B6-T45 | D6 | A820, I | devoir déclaré (A820) | contrat |
| B6-T46 | E4 | A840, C | couplage gardé à la construction et au remplacement (A840) | contrat |
| B6-T47 | E4 | A842, N (`issue` sans `MetaRight`) | accès `Modify` à la valeur d'arène (A842) | noyau |
| B6-T48 | D4 | A818, R (noyau acceptant l'O7) | terminateur ; transmission (A818) | contrat |
| B6-T49 | D4 | `open` : le noyau n'a pas de taille ; receveur Spec 4 | — | — |
| B6-T50 | D4 | `open` : `EndAdmissible` sans instance exploitable ; receveur Spec 4 | — | — |
| B6-T51 | C6 | A808, C (noyau acceptant) | borne déclarée (A808) | contrat |
| B6-T52 | E4 | A840 (deux occurrences gardent leurs ressources) | — | noyau |
| B6-T53 | A4 | A768, A769, N | disposition de chaque production (A768) | noyau, élaboration |
| B6-T54 | A4 | non instancié (ordre de B5.3.2 non rejoué) | — | — |
| B6-T55 | D5 | non instancié | — | — |
| B6-T56 | D5 | non instancié | — | — |
| B6-T57 | D5 | non instancié | — | — |
| B6-T58 | D5 | non instancié | — | — |
| B6-T59 | D5 | A819 (T2), RF | liaison dans le bloc (A819) | élaboration |
| B6-T60 | D6 | A820 : arrêt à la livraison (7), N | diagnostic autonome (9) | noyau |
| B6-T61 | concurrence | `open`, B7 | — | — |
| B6-T62 | F3 | A865 : annulation sans `ExternalDone` (contrat `KX`), N | — | noyau |
| B6-T63 | E1 | A836 : éligible, arrêt au noyau (3) ; A865 feuille pinned (3) | jumeaux 3 et 5 (A836) | noyau |
| B6-T64 | concurrence | `open`, B7 | — | — |
| B6-T65 | F3 | non instancié | — | — |
| B6-T66 | concurrence | `open`, B7 | — | — |
| B6-T67 | concurrence | `open`, B7 | — | — |
| B6-T68 | F3 | A865 (CF-T28), N | restrictions maintenues | noyau |
| B6-T69 | F3 | A865 (CF-T29), N | stockage maintenu | noyau |
| B6-T70 | F3 | A865 (CF-T30), N | `open`, B7 | noyau |

Aucune instance concurrente n'a été exprimée sur la machine de la référence : les cinq cas de concurrence restent `open` avec B7 pour receveur.

### 10.3 Cas nouveaux

| Cas | Refus | Jumeau | Énoncé | Niveau | Nature |
|---|---|---|---|---|---|
| B6-T71 | Effet ambiant sur une racine statique, admis au titre du receveur par une autorité extérieure non déclarée | Capture déclarée couvrant l'effet | A839 (contrat faux ; noyau arrêté à 10) | C, N | contrat, noyau |
| B6-T72 | Consommation par le receveur avant un retour d'erreur, non déclarée comme effet de préfixe | Interface déclarant la consommation | A838 | I | contrat |
| B6-T73 | Action différée arrêtée à son acquisition par l'O1 `Modify` restant de la position `move` du littéral | Autorité terminée : acquisition seule acceptée, lecture arrêtée | A819 | N | noyau |
| B6-T74 | Plan rejeté du corpus présenté à la composition | Plan accepté sous `F1Prem` | A859 / A858 | composition | composition |

### 10.4 Annexe 3

| Obligation | Lots | Couverture par ce travail |
|---|---|---|
| B6-O01 | A1 | ordre de référence déterminé (A707, A715) ; commutation sur une instance (A757), hypothèse sinon |
| B6-O02 | E4 | `assocOK` et instances (A840) ; génération, identité, administration `open` |
| B6-O03 | A1 | cinq initialisateurs (A753), observation par défaut (A754) |
| B6-O04 | A1, A3 | copie écrite, éligibilité en hypothèse (A753) |
| B6-O05 | A3, C4, C6 | A765, A805, A808 |
| B6-O06 | A2, A3 | réservation stockée elle-même (A759, A760) |
| B6-O07 | C6 | A808 |
| B6-O08 | A2, A5 | séquence de B6.3.2 (A753), identités (A729) |
| B6-O09 | A4 | A767–A769 |
| B6-O10 | F1, F2 | `StorageEnded` (A851) ; autres fins non dérivées |
| B6-O11 | B2, C4 | A782, A805 |
| B6-O12 | B1, B2, B4 | A780–A782, A790 |
| B6-O13 | B1, B5 | A781, A791 |
| B6-O14 | B4 | A790 (refus avant O6 sur plan élaboré) |
| B6-O15 | B3, D1 | A785–A789, A814 ; l'intégrité ne suffit pas (A785) |
| B6-O16 | B2, D3 | A782, A816 |
| B6-O17 | C5 | A806, A807 ; aucune règle universelle |
| B6-O18 | C1, C2 | A801–A803 |
| B6-O19 | E1 | A836 |
| B6-O20 | E2, E3 | A834, A835, A837 ; inclusion `open` (Spec 6) |
| B6-O21 | B5, E5 | A791, A839 |
| B6-O22 | E4 | A840, A841 |
| B6-O23 | D3, D4 | A816–A818 |
| B6-O24 | D5 | A819, A821 ; B6-T55 à T58 non instanciés |
| B6-O25 | A5, F2 | A729, A766 |
| B6-O26 | F3 | informations pour B7 (A863) ; garanties concurrentes `open`, B7 |
| B6-O27 | F3 | A865 (tests de compatibilité) ; jumeau de CF-T30 `open`, B7 |
| B6-O28 | F1 | A844, A858 |

## 11. Écarts entre noyau et protocole

Plans que le noyau accepte et qu'un contrôle de ce travail refuse :

| Plan | Verdict du noyau | Contrôle qui refuse | Énoncé |
|---|---|---|---|
| Réservation stockée dans la feuille d'un autre champ | accepté | `ownCheck` | A760 |
| Réservation employée comme fournisseur d'un autre champ | accepté | `desigDisc6` | A760 |
| Invocation d'un environnement à capture retirée dont le corps n'exerce pas la capture | accepté | `Whole` | A814 |
| Extraction puis allocation qui échoue (alternative d'erreur) | accepté | `Whole` | A815 |
| Rétention non déclarée par un résultat, par le receveur, par une autre place | acceptés | `escapeOK` | A802 |
| Vue livrée sous une interface autonome | accepté | `escapeOK` | A807 |
| O5 non déclaré dans une autre place survivante | accepté | `escapeOK` | A808 |
| Abandon d'une closure à devoir en fin de scope | O7 accepté | `noAbandon` | A818 |
| Écriture cachée avant divergence | préfixe accepté | `prefixOK` | A837 |
| Accès au global par un environnement capturant, contrat silencieux | accepté (12) | `allowed` | A839 |
| Table croisée entre deux backends | accepté | `assocOK` | A840 |
| Alternative d'erreur `tE` dont la charge porte le devoir 1, sous une interface dont la charge d'erreur ne déclare aucun devoir | accepté (15, A816) | devoirs de la charge (`retAlt`, `inCharge`) | A820 |

Plan que le contrôle refuse et que le noyau refuse aussi, cité pour le trou corrigé : écriture ambiante au titre du receveur (B6-T71) : `allowed` faux, noyau arrêté à 10 (A839).

## 12. Raccordements

### 12.1 Théorèmes réutilisés hors de B6

Calcul hors dépôt (`reused.lean`) exécuté sur `f0c41c99` puis relancé sur la tête `ddef2a9d` (sorties identiques) : pour chaque constante des modules B6, les théorèmes `Ern.*` hors B6 que sa valeur emploie directement (auxiliaires exclus). Seize théorèmes ; pour chacun, module, axiomes (`collectAxioms`), emplois dans B6 (noms non internes, six au plus) et énoncé élaboré (`ppSignature`).

**`B5.Due.entry`** — `Ern.ControlFlow.B5.Persist` — axiomes `#[propext]` — emplois 1: [B6.own_store_held]

```lean
B5.Due.entry {s : Access.S3} {a f : Nat}
  (self : B5.Due s a f) :
  ∃ y,
    s.A[a]? = some y ∧
      y.active = true ∧
        y.mode = Access.Mode.observe ∧
          y.origin ≠ none ∧ y.holder = Access.Holder.frame f
```

**`B5.ORun.brecOn`** — `Ern.ControlFlow.B5.Persist` — axiomes `#[propext, Quot.sound]` — emplois 2: [B6.orun_det, B6.orun_snoc]

```lean
B5.ORun.brecOn {k : Access.K}
  {motive :
    (a : Access.S3) →
      (a_1 : List Access.KernelOp) →
        (a_2 : Access.S3) → B5.ORun k a a_1 a_2 → Prop}
  {a✝ : Access.S3} {a✝¹ : List Access.KernelOp}
  {a✝² : Access.S3} (t : B5.ORun k a✝ a✝¹ a✝²)
  (F_1 :
    ∀ (a : Access.S3) (a_1 : List Access.KernelOp)
      (a_2 : Access.S3) (t : B5.ORun k a a_1 a_2),
      B5.ORun.below t → motive a a_1 a_2 t) :
  motive a✝ a✝¹ a✝² t
```

**`B5.plan_persist`** — `Ern.ControlFlow.B5.PlanKernel` — axiomes `#[propext, Quot.sound]` — emplois 1: [B6.own_persist]

```lean
B5.plan_persist {k : Access.K}
  (hdd : Access.DDSound k) {s s₁ t : Access.S3}
  {r : B5.RKey} {src : Nat} {fp : List Nat} (hinv : Access.KInv s)
  (hh : Access.HeldAnchored s) (he : B5.AnchorsExist s)
  (hid : r.ident = s.A.length)
  (h₁ :
    Access.KernelOp.Step k
      (Access.KernelOp.derive src fp Access.Mode.observe) s
      (Access.Outcome3.ok s₁))
  {pre more : List B5.AStep}
  (hdue : B5.dueOK r 0 (pre ++ more) = true)
  (hpre : ∀ (x : B5.AStep), x ∈ pre → B5.AStep.endsR r x = false)
  (hrun : B5.ORun k s₁ (B5.kops pre) t) :
  B5.Due t r.ident s.top ∧
    ∃ e fs, t.F = fs ++ s₁.F ∧ List.length fs = e ∧ B5.dueOK r e more = true
```

**`Corpus.KD.ddSound`** — `Ern.Corpus.Runner` — axiomes `#[]` — emplois 1: [B6.W.disjoint_and_overlapping_closures]

```lean
Corpus.KD.ddSound (d : Corpus.KD) : Access.DDSound d.toK
```

**`Corpus.lrun.eq_def`** — `Ern.Corpus.Runner` — axiomes `#[propext, Quot.sound]` — emplois 0: []

```lean
Corpus.lrun.eq_def (k : Access.K)
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (L : Arena.LState) (x✝ : List Corpus.Op) :
  Corpus.lrun k L x✝ =
    match x✝ with
    | [] => some L
    | o :: os =>
      match Corpus.lstep k L o with
      | Access.Outcome3.ok L' => Corpus.lrun k L' os
      | x => none
```

**`Corpus.lstep_sound`** — `Ern.Corpus.Runner` — axiomes `#[propext, Quot.sound]` — emplois 2: [B6.W.kstep_of, B6.lstep_kop]

```lean
Corpus.lstep_sound {k : Access.K}
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  (L : Arena.LState) (o : Corpus.Op) :
  Corpus.OpRel k L o (Corpus.lstep k L o)
```

**`Corpus.rejects`** — `Ern.Corpus.Runner` — axiomes `#[propext, Quot.sound]` — emplois 1: [B6.W.kreject_of]

```lean
Corpus.rejects {k : Access.K}
  [(r r' : List Nat) → Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [(p a : Nat) → Decidable (k.FreeCompat p a)]
  [(p : Nat) →
      (ls : Access.LocalShape) →
        (s : Access.S3) → Decidable (k.Satisfiable p ls s)]
  {L : Arena.LState} {o : Corpus.Op}
  (h : Corpus.verdictOf (Corpus.lstep k L o) = Corpus.Verdict.reject) :
  Corpus.OpRel k L o Access.Outcome3.reject
```

**`Access.FreePre.ownedRoot`** — `Ern.MemoryModel.Access.Ops` — axiomes `#[propext, Quot.sound]` — emplois 1: [B6.free_dead]

```lean
Access.FreePre.ownedRoot {k : Access.K}
  {s : Access.S3} {p auth : Nat}
  (self : Access.FreePre k s p auth) : Access.OwnedRoot s p
```

**`Access.Guarded.det`** — `Ern.MemoryModel.Access.Lemmas` — axiomes `#[]` — emplois 1: [B6.step_det]

```lean
Access.Guarded.det {σ : Type} {Pre : Prop} {eff : σ}
  {o₁ o₂ : Access.Outcome3 σ} (h₁ : Access.Guarded Pre eff o₁)
  (h₂ : Access.Guarded Pre eff o₂) : o₁ = o₂
```

**`Access.Guarded.ok_iff`** — `Ern.MemoryModel.Access.Lemmas` — axiomes `#[]` — emplois 8: [B6.derive_made, B6.store_effect, B6.W.storage_ended_instance, B6.step_counts, B6.W.basic_keeps_auth, B6.run_prem]

```lean
Access.Guarded.ok_iff {σ : Type} {Pre : Prop} {eff s' : σ} :
  Access.Guarded Pre eff (Access.Outcome3.ok s') ↔ Pre ∧ s' = eff
```

**`Access.ReleasePre.active`** — `Ern.MemoryModel.Access.Ops` — axiomes `#[propext, Quot.sound]` — emplois 1: [B6.step_counts]

```lean
Access.ReleasePre.active {s : Access.S3} {a : Nat}
  (self : Access.ReleasePre s a) : s.Active a
```

**`Access.StorePre.derivedHeld`** — `Ern.MemoryModel.Access.Ops` — axiomes `#[propext, Quot.sound]` — emplois 1: [B6.store_effect]

```lean
Access.StorePre.derivedHeld {s : Access.S3} {a p : Nat}
  (self : Access.StorePre s a p) :
  Access.OptP s.A[a]?
    (fun y =>
      y.active = true ∧ y.origin ≠ none ∧ y.holder = Access.Holder.frame s.top)
    False
```

**`Access.addAuth_self`** — `Ern.MemoryModel.Access.Lemmas` — axiomes `#[propext, Quot.sound]` — emplois 1: [B6.derive_made]

```lean
Access.addAuth_self (s : Access.S3)
  (y₀ : Access.Authority) : (s.addAuth y₀).A[s.A.length]? = some y₀
```

**`Access.free_unit_dead`** — `Ern.MemoryModel.Access.Preserve.EndFree` — axiomes `#[propext, Quot.sound]` — emplois 1: [B6.free_dead]

```lean
Access.free_unit_dead {k : Access.K}
  {s s' : Access.S3} {p auth q : Nat}
  (h : Access.FreeStep k p auth s (Access.Outcome3.ok s'))
  (hq : Access.FreedPlace s.P p q) : s'.dead q = true ∧ ¬s'.Usable q
```

**`Access.length_mapI`** — `Ern.MemoryModel.Access.Lemmas` — axiomes `#[propext]` — emplois 1: [B6.step_counts]

```lean
Access.length_mapI {α β : Type} (f : Nat → α → β) (i : Nat) (l : List α) :
  (Access.mapI f i l).length = l.length
```

**`Access.releaseEff_eq`** — `Ern.MemoryModel.Access.Lemmas` — axiomes `#[propext]` — emplois 1: [B6.step_counts]

```lean
Access.releaseEff_eq {s : Access.S3} {a : Nat}
  {x : Access.Authority} (hx : s.A[a]? = some x) :
  Access.releaseEff s a =
    { F := s.F, nF := s.nF, P := s.P, I := s.I,
      A :=
        s.A.set a
          { mode := x.mode, origin := x.origin, footprint := x.footprint, holder := x.holder,
            active := false },
      D := fun q =>
        if x.holder = Access.Holder.place q then
          List.filter (fun x => x != a) (s.D q)
        else s.D q,
      dead := s.dead, pins := s.pins }
```

Définitions réutilisées sans théorème : `B5.t1`, `RetAlt`, `Alt`, `desigDisc`, `dueOK`, `desigFrom`, `acquisitions`, `stepDesig`, `ORun`, `Due`, `AnchorsExist` (B5) ; `elabCall`, `PStep`, `KOp`, `Ctx`, `omap` (B4) ; la machine `srunC` de `CF.Toy` (B2, B5) ; `KernelOp.Step`, `Guarded` (référence) ; `lstep`, `lrun`, `obs`, `kB`, `KD` (corpus). `B5.due_run` n'est employé qu'à travers `plan_persist`.


### 12.2 Correspondances construites

- `runS_srun` (A738) : tout préfixe accepté d'une trace de l'exécuteur est un `SRun` de B6.
- `lrun_orun` (A854), `kstep_of`, `kreject_of` (A852, A853) : exécuteur → `ORun` et pas du noyau du bloc B5.
- `orun_raw` (A856) : entrelacement accepté → préfixe brut de F1.
- `desigDisc6_lift` (A747) : `desigDisc6 = desigDisc` sur les plans sans champ pointeur d'observation.
- `elabInvoke_eq` (A770) : invocation = appel du bloc B4.
- `envPlan_eq_namedPlan` (A716).

### 12.3 Ce qui ne se raccorde pas

- `disciplined_due_release` (B5) : ses prémisses `KInv`, `HeldAnchored`, `AnchorsExist`, `DDSound` ne sont pas établies sur les états concrets du littéral interrompu ; A4 repose sur le calcul (A767).
- `dueOK` du segment d'un plan élaboré : calculé sur instances, non déduit ; `own_persist` le garde en prémisse.
- Aucun contrôle d'entrée pur du bloc B4 ne précède O6 : la propriété d'entrée de B4 est une post-condition d'un `enter` accepté. Témoin : A790, où la ligne « observation de la partie qui détient l'origine » s'arrête à l'O1 `Modify` de phase 3, avant O6.
- `PendingReject` de B1 : le mandataire de F1 est le `reject` de la requête au noyau ; le lien avec la requête de front d'un contexte n'est pas construit.
- `EndAdmissible` (S1 §74, §75 ; B5) : sans instance exploitable (D4).

## 13. Énoncés retirés, révisés ou affaiblis

| Énoncé | Changement | Raison |
|---|---|---|
| `allowed`, `prefixOK`, `retOnlyOK` (`Iface`) et `Prov.capture` | `1f021f20` : `Prov.capture` porte l'identité de l'autorité ; `allowed` reçoit les captures déclarées `caps` ; les effets de receveur ne sont admis que sur `param 0` et `caps` | la version précédente admettait tout effet ambiant au titre du receveur (trou relevé pendant la revue intermédiaire) ; témoin B6-T71 (A839) |
| `effOf` (`Iface`) | `1f021f20` : émet aussi la consommation (transfert hors d'une région enregistrée) | la consommation est un effet de préfixe (A838) |
| `W.mv`, `W.preI` | `ee1f283a` : renommés `mvF`, `preInt` | conflit de noms à l'import racine |
| `dueOK6_lift`, `acquisitions6_lift`, `desigFrom6_lift` | `f0c41c99` : preuves dépliant par lemmes `rfl` privés ; énoncés inchangés | réalisation à nouveau de lemmes d'équation de B5 (3.2) |
| preuves de `Iface` | `ed4a246a` : inductions locales ; énoncés inchangés | `Classical.choice` par les instances `BEq` de `Nat` |
| docstrings des modules de témoins et de `Resolve` | huit commits `docs(control-flow)` (`c10fd66a` à `ddef2a9d`) : les docstrings et titres de section citaient des étiquettes locales (« annex 1 », « lot B », « row 1 of C1 », « C1. … », « B6-T02 ») ; ils citent désormais les sections du document de conception (B6.18, B6.9.2, B5.11.4) et les fichiers joints (`B6W1.<nom>` de `b6-temoins-etape2.lean`, `B6W2.<nom>` de `b6-temoins-etape4.lean`) ; énoncés et preuves inchangés | règle des docstrings du brief (sources documentaires) |
| docstring de A761 (`refused_own_storage_request_corresponds`) | non modifiée : elle cite « B6.3.4 (i) », où « (i) » est la numérotation de l'obligation A2 du brief, absente de B6.3.4 ; relevé après la tête de code, laissé tel quel | règle des docstrings du brief |
| A785, A786 | énoncés réfutés, écrits comme tels | formulations « environnement entier suffit » et « résultat actif interdit » fausses |

Aucun énoncé retiré par le brief n'est réintroduit : ni capture implicite par copie, ni ordre par première occurrence, ni invocation par partition de l'environnement, ni démontage d'environnement sans invocation, ni contrat d'état résiduel comme jumeau de B6-T25.

## 14. Constats

### 14.1 Sur les specs gelées

Aucun constat nouveau sur les spécifications gelées. Les points rencontrés relèvent du document de conception (14.2, 14.3).

### 14.2 Bloquant une règle du document joint

Aucun. Les deux énoncés réfutés en B3 (A785, A786) sont ceux que le brief attend réfutés ; ils ne contredisent aucune règle du document de conception, dont B6.7.3 ne pose que le contrôle de chaque invocation dans son état courant. Aucune obligation `blocking`.

### 14.3 Limites non bloquantes et alternatives rencontrées

- B6.6.4 : sur les plans élaborés par le bloc B4, la ligne « dérivée `Modify` avec observation de la partie qui détient son origine » s'arrête avant O6, à l'O1 `Modify` de phase 3 ; le refus n'isole pas §72.3 (A790). Le verdict de la conception (refus) est obtenu, à un autre pas.

- Second appel consommateur : premier refus au transfert entrant ; aucun contrôle antérieur ne voit l'état `Moved` (A782, A783).
- Auto-couverture : le refus d'O8 n'isole pas §65.3 de §65.5 ; §63.5 seul et §63.8 seul sont isolés (A804, A805).
- Champ `move` du littéral : l'O1 `Modify` de la position reste actif sur la source déplacée après l'O4 (forme de B5.4.1), d'où le premier refus de l'action différée à son acquisition (A819, B6-T73).
- `ifaceEq` compare des listes ordonnées : plus strict que l'égalité des interfaces si la résolution ne fixe pas un ordre canonique (décision 12).
- Commutation de deux champs `&x` : l'ordre des O8 diffère entre plan élaboré permuté et séquence `exchanged` de l'annexe 1 (décision 4).
- Réalisation à la demande des lemmes d'équation : un module qui déplie par `simp` une fonction d'un autre bloc sans importer le module qui en a réalisé le lemme d'équation en produit une copie de contenu différent (3.2). Alternative retenue : dépliage par lemmes `rfl`.
- `deriving instance DecidableEq for KernelOp` dans un module de témoins (3.6).
- Les limites 1, 2, 4, 6, 7 et 8 de B5.11.4 n'ont reçu aucun témoin négatif ni jumeau (section 8) ; elles font baisser A5, B1, C2, C5 et D2.

## 15. Ce que le travail n'établit pas

- Aucun théorème « tout plan élaboré passe `witTrace` » ni « tout plan élaboré désigne l'O8 prescrit » (A2 (i)) : instances seulement ; `witTrace` n'est pas évalué sur les plans d'invocation.
- Les témoins négatifs et les jumeaux des limites 1, 2, 4, 6, 7 et 8 de B5.11.4 ; aucun contrôle d'ordre pour la limite 6.
- `dueOK` sur le segment d'un plan élaboré, et l'habitation conjointe des prémisses de `own_persist`.
- La commutation de deux champs adjacents sous prémisses nommées (A1).
- `disciplined_due_release` sur les états concrets ; l'ordre de B5.3.2 (A4).
- La variante globale de l'invocation consommatrice sur plan élaboré (B2).
- Un contrôle d'entrée pur avant O6 (B4).
- `Whole` sur O6, O7, transferts et stockages en général ; la relation entre états prédits et réels des sorties (D1).
- B6-T49, B6-T50, `EndAdmissible` (D4) ; B6-T55 à T58 et le troisième jumeau de D5 ; le résultat de B5 sur l'autorité stockée qui suit la charge (D6).
- Génération, identité, administration et grant (E4), B6-T39 ; inclusion d'interfaces (Spec 6) ; valeur résiduelle typée (Spec 4).
- Le lien entre le mandataire et `PendingReject` de B1 ; cinq des six composantes de B6.17.5 ; O7 et ordre des événements (F1).
- La relation de restitution, B6-T65, le jumeau de CF-T30 (F3) ; toute garantie concurrente (B7).
- Aucune vivacité.

État, après ce travail, des lignes de B6.17.2 à B6.17.5 : inchangé. Les quinze lignes de B6.17.2 et les vingt de B6.17.3 gardent leurs statuts hérités (6.3.1, 6.3.2) ; les dix-huit obligations de B5 gardent les statuts de B6.17.4 (six `proved`, douze `partial`) ; des six composantes de B6.17.5, seule `StorageEnded` est dérivée, sur le fragment et sous les prémisses de A851 ; les cinq autres restent à établir.
