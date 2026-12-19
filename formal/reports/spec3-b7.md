# Spec 3, bloc B7 — formalisation exploratoire (étape 5/8)

Branche locale `formal/spec3-b7`, créée depuis `T7 = 61281bbcf9fc4dc531fdce7fbf84530ab4ad57b9`
(pointe vérifiée de `formal/spec3-b6`).

- Tête de code `H7 = 127411b14c987094f6f3f15dd406bd38fae549d2`, arbre
  `c18cd472572b221a14a6e7533ec7c9d8883febd9`. Elle remplace la tête provisoire `5738b631`, que
  l'audit a fait corriger sur deux docstrings (§3.4). Tous les contrôles du §2 et du §3 portent
  sur `H7`.
- Aucun commit de rapport antérieur sur cette branche. Ce rapport est commité seul après `H7` ;
  le SHA de son commit et de son arbre figurent dans le message final.
- Base de confiance `S = 436141f84bf418cf7c130e614abd7ac333d8e680`.
- Seul `specs/` fait foi pour la sémantique. Les clauses citées (C1–C53, S1 §) sont celles des
  spécifications gelées à `S`. Les identifiants B7.x désignent les sections de la conception v0.2
  jointe au paquet.

Statuts : `proved`, `refuted`, `partial`, `open`, `blocking`, au sens du brief. Bilan des
vingt-quatre obligations F8.1–F11.5 :

| Statut | Nombre | Obligations |
|---|---|---|
| proved | 1 | F9.1 |
| partial | 10 | F8.1, F8.2, F8.3, F8.5, F8.7, F9.2, F9.5, F9.6, F10.2, F11.5 |
| open | 13 | F8.4, F8.6, F8.8, F9.3, F9.4, F10.1, F10.3, F10.4, F10.5, F11.1, F11.2, F11.3, F11.4 |
| refuted | 0 | — |
| blocking | 0 | — |

Cibles séparées (§6.2) :

| Cible | Statut |
|---|---|
| F9.a | refuted, témoins exacts |
| F9.b | partial |
| F9.c | open |
| F9.d | partial |
| lemme de route | open |
| premier lemme du handle | open |
| second lemme du handle | open |
| énoncé naïf du handle | refuted |

---

## 1. Tâche 0

Tous les contrôles ont été exécutés le 2026-12-19, avant toute écriture de campagne. Git a été
lancé à la racine du dépôt et Lake dans `formal/`.

Pendant la rédaction de ce rapport, une partie a été relancée en lecture seule, avec les mêmes
résultats :

- les contrôles Git et d'arbres du §1.2 ;
- les empreintes des fichiers gelés ;
- le manifeste et les empreintes du §1.1 ;
- `lean-toolchain` et `lean --version`.

Ne sont pas relancés : le build de `T7`, la comparaison initiale, les rejeux de `B7W1` et `B7W2`,
les sondes et la lecture d'E1169 et A865. Leurs résultats sont ceux de la première exécution,
consignés dans le journal de travail.

### 1.1 Paquet et pièces

| Contrôle | Attendu | Obtenu |
|---|---|---|
| SHA-256 `ERN_B7_Etape_5_paquet.zip` | `5cfb9209…ac6f` | identique |
| SHA-256 `MANIFESTE-B7.sha256` | `8bd03382…1300` | identique |
| SHA-256 `brief-spec3-b7-execution.md` | `a433eefb…7fcda` | identique |
| `shasum -a 256 -c MANIFESTE-B7.sha256` | onze entrées | onze `OK` |

Les onze entrées vérifiées sont :

- `brief-spec3-b7-execution.md` ;
- la conception B7 v0.2 ;
- les consolidations B1 à B6 v1.1 ;
- le cadrage ;
- `b7-temoins-etape2.lean` et `b7-temoins-etape3.lean`.

Le paquet a été extrait hors dépôt, par `unzip`, dans un dossier neuf créé par `mktemp -d`. Aucun
écart de transport : aucune pièce n'a été normalisée, toutes les empreintes concordent au premier
contrôle. Le script de comparaison a été extrait du brief vers `tools/exactdiff.lean`, hors dépôt.
Il fait 9 200 octets et son SHA-256 est `428bff4b952d53f2ef990d7d1eb506afa1ad10ae238ec7e5d9168fd99fdb4490`,
identique à l'attendu.

### 1.2 Dépôt

| Contrôle | Attendu | Obtenu |
|---|---|---|
| `git cat-file -t S` | `commit` | `commit` |
| `S^{tree}` | `87f37732…361af` | identique |
| `formal/spec3-b6` | `61281bbc…57b9` | identique |
| `formal/spec3-b6^{tree}` | `7fdc9b2d…369f` | identique |
| `ddef2a9d…^{tree}` | `356e58dd…e464` | identique |
| `deb01ff9…^{tree}` | `1de158f8…18ac4` | identique |
| `merge-base --is-ancestor S ddef2a9d…` | code 0 | code 0 |
| `deb01ff9…^` | `ddef2a9d…8084` | identique |
| `formal/spec3-b6^` | `deb01ff9…f429` | identique |
| `git diff --name-status ddef2a9d… formal/spec3-b6` | une ligne | `A formal/reports/spec3-b6.md` |
| SHA-256 `spec3-b6.md` à la pointe | `b8c489c4…bf96` | identique |
| charte à `S` | `b2e712e8…6d41` | identique |
| modèle mémoire à `S` | `12fe3f80…9a` | identique |
| modèle de concurrence à `S` | `19e576ea…823d` | identique |
| les trois mêmes fichiers à la pointe | identiques à `S` | identiques. Ils sont aussi identiques à `H7` |
| `git rev-parse --verify --quiet refs/heads/formal/spec3-b7` | rien, code 1 | rien, code 1 |
| `git switch --detach formal/spec3-b6` | arbre de travail sur `T7` | fait |
| `formal/lean-toolchain` | `leanprover/lean4:v4.35.0` | identique |
| `lean --version` dans `formal/` | commit `eb6cafb7…` | `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` |
| `lake build` sur `T7` | 355 jobs, aucun avertissement | 355 jobs, aucun avertissement |
| derniers identifiants de `spec3-b6.md` | E1169, A865 | E1169, A865 |

Note sur `lean --version` : un premier appel lancé hors de `formal/` a fait installer par elan sa
chaîne par défaut, 4.37.1, hors dépôt. La sortie consignée ci-dessus est celle de l'appel lancé
dans `formal/`. Le dépôt n'a pas été touché.

**Inventaire des fichiers non suivis.** `git status --porcelain` ne liste aucun fichier suivi
modifié et quatre fichiers non suivis :

- `formal/reports/spec1-archivage.md` ;
- `formal/reports/spec1-dn001.md` ;
- `formal/reports/spec1-gai.md` ;
- `formal/reports/spec1-stability.md`.

Le dossier `.claude/worktrees/` existe. Il contient `vibrant-rubin-4ba09b` et n'est pas listé par
Git. Rien de tout cela n'a été modifié, et aucun de ces fichiers n'entre dans les modules. Le même
inventaire est constaté à `H7`.

Après le build, le dossier `formal/` construit de `T7`, `.lake` compris, a été copié hors dépôt.
Cette copie sert de base au contrôle direct du delta (§3).

### 1.3 Comparaison exacte initiale, `S` contre `T7`

La base `S` est un worktree Git hors dépôt, construit par `lake build` : 118 jobs, succès.
Commande lancée depuis `formal/` de `T7` :
`lake env lean --run tools/exactdiff.lean <S>/formal . --lists`. Code de sortie 0, durée 2 min 55 s.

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
N, M, A with an axiom outside the allowed set: 0 #[]
N, M, A using an external carrier directly: 0 #[]
N, M, A where the two axiom computations disagree: 0 #[]
N, M, A depending on Classical.choice: 2768
origins (U declarations carrying Classical.choice, used directly by N, M, A): 15 (not auxiliary: 15)
```

La sortie complète fait 18 709 lignes. Son SHA-256 est
`1e7b99c7b0e2c514afe06362ea2ea4314b71d3fb4a751c9aae26359c15053a28`, identique à la référence.

### 1.4 Rejeu des fichiers joints

Les deux fichiers ont été élaborés hors dépôt par `lake env lean`, depuis `formal/` de `T7`.

**`b7-temoins-etape2.lean` (`B7W1`).** 21 sorties `#print axioms`, toutes `[propext, Quot.sound]`.
Sur une copie temporaire, j'ai ajouté `#print axioms B7W1.controllerRestriction_nil` et
`#print axioms B7W1.encapsulated_of`. On obtient 23 sorties, avec le même ensemble.

**`b7-temoins-etape3.lean` (`B7W2`).** 24 sorties `#print axioms`, toutes `[propext, Quot.sound]`.
Les quatre `#eval` des recherches bornées rendent les quadruplets de l'annexe 1 du brief.

**Les trois sondes.** Elles ont été ajoutées sur une copie temporaire, à la suite de
`dependency_taken_by_identity_blocks_the_release_of_the_handle`. Elles rendent les sorties de
l'annexe 1 du brief.

Intégrité et rejeu sont distincts : les empreintes établissent l'intégrité (§1.1), les sorties
ci-dessus établissent le rejeu. Aucun témoin externe ne manque au rejeu.

La branche a été créée par `git switch -c formal/spec3-b7 61281bbcf9fc4dc531fdce7fbf84530ab4ad57b9`
après ces contrôles. Avant toute écriture, j'ai vérifié trois points : `HEAD = T7`, l'arbre vaut
`7fdc9b2d…`, et l'état ne compte que les quatre non suivis.

## 2. État Git et build

**Tête de code et arbre.** `H7 = 127411b14c987094f6f3f15dd406bd38fae549d2`, arbre
`c18cd472572b221a14a6e7533ec7c9d8883febd9`. Vingt et un commits sur `T7`, sans pied
`Co-Authored-By` : `git log --format='%(trailers:key=Co-Authored-By)' S..H7` ne rend aucune ligne.

**Correctif.** `~/Downloads/spec3-b7.patch` est produit par `git diff --binary S H7`.

- Taille : 8 220 111 octets.
- SHA-256 : `45a9ede8d56b7cdf10a1763ef222f9bbdeb0c088bd05e7c89bc018f4ba80f24a`.

Contrôle d'application, sans toucher l'arbre de travail :

1. lire l'arbre de `S` dans un index temporaire (`GIT_INDEX_FILE`) ;
2. `git apply --cached` du correctif ;
3. `git write-tree`.

On obtient `c18cd472572b221a14a6e7533ec7c9d8883febd9`, l'arbre de `H7`. `git apply` émet deux
avertissements d'espace en fin de ligne. Tous deux sont dans `formal/reports/spec3-b4.md`, un
rapport antérieur à ce travail.

**Sorties de la comparaison exacte**, hors dépôt :

| Fichier | Lignes | SHA-256 |
|---|---|---|
| `~/Downloads/spec3-b7.exactdiff-initial.tsv` | 18 709 | `1e7b99c7b0e2c514afe06362ea2ea4314b71d3fb4a751c9aae26359c15053a28` |
| `~/Downloads/spec3-b7.exactdiff.tsv` | 20 592 | `7c3ea44b7e938c592110a8a858cb9aefd1d1c48a890dfc8abe1e4d5c46f7bf45` |

**Les trois `git diff` de l'audit :**

1. `git diff --name-status S H7` donne 260 `A` et 1 `M`. Le seul `M` est `formal/Ern.lean`. Les
   `A` sont 250 fichiers sous `formal/Ern/ControlFlow/` et dix rapports `formal/reports/spec3-*.md`
   des blocs antérieurs. Rien sous `specs/`, et aucun de `AGENTS.md`, `CLAUDE.md` ou
   `formal/DESIGN.md`.
2. `git diff --name-status T7 H7` donne `M formal/Ern.lean` et treize `A` sous
   `formal/Ern/ControlFlow/B7/`.
3. `git diff T7 H7 -- formal/Ern.lean` ne contient que treize lignes `+import Ern.ControlFlow.B7.*`
   et aucune suppression.

**Build.** Sur l'arbre de `H7`, `lake build` réussit avec 368 jobs, 0 avertissement et
0 erreur. Le contrôle
AGENTS `grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .`,
lancé dans `formal/`, ne rend rien. `grep -rn noncomputable Ern/ControlFlow/B7` ne rend rien.

**Options.** Aucun emploi de `maxHeartbeats`, `synthInstance` ni `maxRecDepth`. La seule option posée
est `set_option autoImplicit false`, une fois par module. `decide +kernel` apparaît 46 fois, dans
les modules de témoins.

**Durées d'élaboration.** Elles ont été mesurées sur `H7` par `lake env lean <fichier>`, chaque
module seul, avec son temps d'horloge. Chaque module rend le code 0 sans aucune sortie.

| Module | Durée | Module | Durée |
|---|---|---|---|
| `B7.Plan` | 0,8 s | `B7.FrameHistory` | 0,4 s |
| `B7.PlanFacts` | 0,5 s | `B7.WitBase` | 0,4 s |
| `B7.Phases` | 0,5 s | `B7.WitLaunch` | 3,6 s |
| `B7.Stability` | 0,4 s | `B7.WitRights` | 8,6 s |
| `B7.Reach` | 0,5 s | `B7.WitFrames` | 11,1 s |
| `B7.Run` | 0,7 s | `B7.WitControls` | 3,0 s |
| `B7.R1M` | 0,4 s | | |

**Commits, du plus ancien au plus récent.** Un commit par module qui compile, suivi des corrections :

| Commit | Objet |
|---|---|
| `e5ffa23d` | Plan |
| `f1181afb` | PlanFacts |
| `d4366ace` | Phases |
| `10e49e56` | Stability |
| `b3ff9ab1` | Reach |
| `b36951b4` | Phases, lemmes `rfl` (§3.4) |
| `416b0e7d` | Run |
| `80b9b257` | Run, événements tissés |
| `74412ea7` | Run, ordre de qualification de `tryReq` |
| `63ed47b4` | WitBase et WitLaunch |
| `c2e3a09f` | R1M |
| `bba8b03c` | WitRights |
| `7db801ea` | WitFrames |
| `3296d0e1` | FrameHistory |
| `020a65b4` | Run, lemmes `omap` (§3.4) |
| `3b99cb90` | renommage du marqueur `admit` en `admission` |
| `69278f24` | docstrings |
| `bcb71065` | WitRights, lecture de R1-M avant le lancement |
| `7d3d84bb` | WitFrames, verdict R1-M de `posted` |
| `5738b631` | WitControls |
| `127411b1` | docstrings de `R1M` et `WitRights` (§3.4) |

## 3. Audit

### 3.1 Comparaison exacte finale, `S` contre `H7`

Même commande qu'au §1.3, base `<S>/formal`, tête `formal/` de `H7`, avec `--lists`. Code 0, durée
2 min 55 s. La sortie est identique, octet pour octet, à celle obtenue sur la tête provisoire
`5738b631` : seules deux docstrings diffèrent.

```
constants: base 80989, head 101549; declarations Ern.*: base 15017, head 35577
N: 20560 (not auxiliary: 11304)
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

La ligne `axiom constants present in the head environment` recense les constantes d'axiome
déclarées par l'environnement, `sorryAx` comprise. Elle figure aussi dans la sortie initiale. La
ligne suivante établit qu'aucune déclaration N, M ou A n'emploie un axiome hors de l'ensemble
permis.

### 3.2 Contrôle direct du delta, `T7` contre `H7`

Base : la copie construite de `T7`. Tête : `formal/` de `H7`. Option `--lists`, code 0, durée 31 s.
Lignes `M`, `Mt`, `A` et `R` toutes à 0 (sortie complète ci-dessous).

```
constants: base 99666, head 101549; declarations Ern.*: base 33694, head 35577
N: 1883 (not auxiliary: 1050)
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
N, M, A depending on Classical.choice: 0
origins (U declarations carrying Classical.choice, used directly by N, M, A): 0 (not auxiliary: 0)
```

Cette sortie de contrôle reste hors livraison, dans le journal de travail. Elle fait 1 900 lignes
et son SHA-256 est `0bacec2f07c1afd44bc3f074a210b68c35fd3a9dd0baf83f4373405b3d6968ff`.

Les 1 883 déclarations N sont toutes dans des modules `Ern.ControlFlow.B7.*` :

| Module | N | Module | N |
|---|---|---|---|
| Plan | 693 | WitRights | 131 |
| Run | 339 | WitFrames | 131 |
| Phases | 289 | WitLaunch | 53 |
| PlanFacts | 109 | R1M | 35 |
| Reach | 43 | WitControls | 27 |
| WitBase | 14 | FrameHistory | 13 |
| Stability | 6 | | |

Par sorte :

- 89 constructeurs ;
- 595 définitions utilisateur et 208 auxiliaires ;
- 28 inductifs et 28 récurseurs ;
- 310 théorèmes utilisateur et 625 auxiliaires.

Les 310 théorèmes « utilisateur » du script comprennent les lemmes d'équation et les instances
réalisés. Par axiomes : 134 sans axiome, 120 `[propext, Quot.sound]`, 56 `[propext]`.

### 3.3 `Classical.choice`

Les quinze origines de la sortie finale sont exactement celles de la sortie initiale : la
comparaison des lignes `origin` des deux sorties ne rend aucune différence. Aucune origine nouvelle.

- `Ern.ConcurrencyModel.acquire_classes`
- `loss_marker_modify`
- `newMutex_outcomes`
- `no_race`
- `pair_confined`
- `pair_exclusive`
- `requests_have_outcome`
- `resetLock_outcomes`
- `unlock_outcomes`
- `witness_s8_twin`
- `Events.instDecidableRelFinMoToGraph`
- `Events.instDecidableRelFinRfToGraph`
- `Events.Graph.instDecidableConflictOfDecidableEq`
- `Events.Graph.instDecidableEventConsistent`
- `Events.Graph.instDecidableRelHB`

Le delta direct établit qu'aucune des 1 883 déclarations nouvelles depuis `T7` ne dépend de
`Classical.choice`. Le contrôle de coupure de chemin est donc vide pour ce travail.

### 3.4 Incidents de l'audit

- **`B4.omap.eq_def`.** Le premier contrôle direct a classé `Ern.ControlFlow.B4.omap.eq_def` en
  M. Cette constante de la base avait été réalisée une seconde fois dans `B7.Run`, par
  `simp [B4.omap]`. Correction en `020a65b4` : deux lemmes locaux `omap_nil'` et `omap_cons'`,
  prouvés par `rfl`, remplacent le dépliage. Le même phénomène sur `transfersEff` avait déjà été
  évité dans `Phases`, en `b36951b4`, par `tEff_nil`, `tEff_cons`, `vtp_nil` et `vtp_cons`.
  Ensuite M, Mt, A et R sont vides.
- **`admit`.** Le grep AGENTS a d'abord touché le constructeur de marqueur `Mark.admit`. Il est
  renommé `Mark.admission` en `3b99cb90`.
- **Docstrings.** Deux docstrings citaient `B7.33 (iii)` et `B7.33 (iv)`. La section B7.33 n'a pas
  d'items numérotés : ces numéros sont ceux des items de F8.5 du brief. Ils ont été retirés en
  `127411b1`, nouvelle tête de code. Le correctif, les deux comparaisons, les durées et les axiomes
  ont ensuite été refaits sur cette tête.

### 3.5 Axiomes des théorèmes nouveaux

`#print axioms` a été lancé sur `H7` pour les 120 théorèmes publics écrits, dans un fichier hors
dépôt élaboré par `lake env lean`. Les trois théorèmes privés ont été lus dans la sortie `--lists` du
delta, par `collectAxioms`. Ensembles, lus indépendamment du retour à la ligne :

| Ensemble | Nombre | Théorèmes |
|---|---|---|
| aucun axiome | 2 | `leavesOf_auths`, `Wit.dd_kFrames` |
| `[propext]` | 15 | voir ci-dessous |
| `[propext, Quot.sound]` | 106 | tous les autres, dont les privés `close_closed` et `close_least` |

Les quinze théorèmes `[propext]` :

- `parIn_mem`, `lt_of_live` ;
- `chk_ok`, `chk_bind` ;
- `Ref.res_beyond` ;
- `close_seeds` (privé) ;
- `launch_roles`, `mem_elabSite`, `elab_launch` ;
- `r1m_reads_activity` ;
- `omap_nil'`, `omap_cons'`, `weave_nil` ;
- `allows_of_rank` ;
- `WitRights.launch_items`.

Total : 123 théorèmes écrits. Aucun n'emploie `Classical.choice`.

Comptes, avec leurs commandes :

| Compte | Valeur | Commande |
|---|---|---|
| théorèmes écrits | 123 | `cat Ern/ControlFlow/B7/*.lean \| grep -cE "^(private )?theorem "` |
| définitions, abbrev, structures, inductifs et instances | 192 | `cat Ern/ControlFlow/B7/*.lean \| grep -cE "^(private )?(def\|abbrev\|structure\|inductive\|instance)"` |

Le détail par module se trouve au §5. Les comptes du script (§3.2) incluent auxiliaires et lemmes
d'équation.

### 3.6 Fermetures de dépendances

Sur `H7`, un outil hors dépôt calcule la fermeture des constantes, à travers types, valeurs et constructeurs
des inductifs. Il imprime les modules atteints et les constantes atteintes sous
`Ern.MemoryModel`, `Ern.ConcurrencyModel`, `Corpus` et `ControlFlow.B3`.

Commande :
`lake env lean --run tools/closure.lean <noms>`. SHA-256 de l'outil :
`1b3b16f3a7940f8891ea1512e82b780e71f4699bcad11daa14151db35cf21d08`.

**Couche pure.**

| Constante | Constantes | Modules | Modules `Ern` atteints |
|---|---|---|---|
| `elabSite` | 833 | 17 | `ControlFlow.B4.Plan`, `ControlFlow.B7.Plan` |
| `r2` | 266 | 5 | `ControlFlow.B7.Plan` |
| `abortPlan` | 524 | 12 | `ControlFlow.B4.Plan`, `ControlFlow.B7.Plan` |

Les autres modules atteints sont dans `Init`. Aucune constante n'est atteinte sous `MemoryModel`,
`ConcurrencyModel`, `Corpus` ni `B3`.

**27 théorèmes représentatifs.** La sortie est identique à celle de la tête provisoire. Aucun n'atteint de module `Corpus` ni `ControlFlow.B3`. Seuls les
théorèmes de témoins atteignent `ConcurrencyModel.WitnessBase` et `WitnessFrames`, par `kFrames`,
`f0` et `mutexLayout`, que `B7.WitBase` importe. Sur l'échantillon, ce sont :

- `order_of_the_transfers_decides_the_composite` ;
- `stability_after_reborrowed` ;
- `owner_is_moved_while_the_creator_keeps_an_access_to_its_storage` ;
- `worker_reads_a_local_of_a_context_created_after_it` ;
- `runs_of_the_negatives_are_encapsulated_traces` ;
- `holder_moved_with_its_owner`.

### 3.7 Ce que le script ne voit pas

Le comparateur porte sur les constantes de l'environnement. Il ne voit ni les docstrings, ni les
commentaires, ni les fichiers hors modules.

Pour ce qui reste hors de sa vue :

- `git diff T7 H7` couvre ces contenus ;
- sur `H7`, la commande suivante, lancée dans `formal/`, ne rend aucune ligne :
  `grep -nE "F[0-9]+\.[0-9]|CF-T|B7-T|B7W|E1[0-9]{3}|\bA[0-9]{3}\b|brief|[Ss]tep (one|two|three)|step-|\((i|ii|iii|iv|v|vi)\)" Ern/ControlFlow/B7/*.lean` ;
- les marqueurs `[R]` restants citent B7.2.2, qui porte ce marqueur dans la conception ;
- quatre commits ont retiré des mentions interdites : `69278f24`, `bcb71065`, `7d3d84bb` et
  `127411b1`.

Le script ne contrôle pas non plus la sémantique des énoncés. Les §6 et §8 la discutent.

## 4. Décisions de lecture

Chaque décision est une lecture que le brief ne fixait pas. Aucune ne tranche une ambiguïté des
spécifications gelées : les choix de représentation ne changent aucun verdict du noyau, qui reste
celui de la base.

| Id | Lecture retenue | Ce qu'elle exclut |
|---|---|---|
| DL1 | Identités en espaces typés : contexte, frame, autorité, place. Le plan référence `pre` (identité antérieure au site) ou `made k i` (i-ème identité produite par l'item k). Une table `Made` est tenue par item, marques comprises, avec une entrée vide pour un item qui ne produit rien. La résolution n'a aucun défaut : `Ref.res_beyond` rend `none` hors de la table. | Toute valeur par défaut pour une référence absente. |
| DL2 | La destination C5 est nommée par l'indice `i` de la forme locale. L'adaptateur rend `s.P.length + i` seulement si `i` est une racine de la forme (`FreshRootLocal`), sinon il ne résout pas. | Les destinations non racines et les destinations déjà existantes. |
| DL3 | R2 est calculé sur une structure statique déclarée (`Env`) : places, feuilles, sous-places, autorités avec footprint et holder. C'est une donnée d'interface, pas une lecture d'état. Graines : les feuilles des accès cédés. Places déplacées : les sous-places des sources par valeur. Un holder tire s'il est une place déplacée, s'il n'a aucune feuille déclarée (footprint vide ou place inconnue), ou s'il partage au moins une feuille atteinte. | La lecture des modes et des suspensions. Le cas « place inconnue » sur-approxime. |
| DL4 | Le témoin d'une source est une autorité tenue par une frame (holder `none`). Il ne tire jamais (`r2_witness`). | — |
| DL5 | `CopyValue` est un staging par contrat (marque `copy`) et une paire par valeur, sans réservation ni témoin. | La réservation d'une copie. |
| DL6 | `CommitBegin` est toujours émis. `abortPlan` ne retire que les réservations du site ; les protocoles des productions imbriquées sont exclus. | L'annulation des productions imbriquées par ce plan. |
| DL7 | Portée d'état (`Reached`) : une autorité de base tenue par une frame de la pile, ou tenue par une place à footprint vide ou partageant une feuille avec une autorité atteinte. Ignore modes, suspensions et `guarded`. La portée de plan `r2` sur-approxime. Le fournisseur de R1-A.1 n'est pas défini par appartenance à `r2`. | L'identification de la portée de plan et de la portée d'état. |
| DL8 | Verdicts du lanceur : `done` (succès), `refused` (le noyau refuse), `wait` (non-activation : `join` sur une cible vivante non terminée), `unsupported`, `unresolved`. | La traduction mécanique d'une absence de pas en `reject` (B7.42–45). |
| DL9 | Machine des phases. Create : vérifications préalables `creatorLive`, `params`, `localsOK`, `freshDst`, `paramsApart`. Transfer : `StartPre` par paire, sur l'état des transferts précédents. Yield : recontrôle `paramsAtYield`. Final : `noSelfLock` par paire contre l'état final, puis `anchorOrder`, `dstUsableAfter`, `originHidden` et `anchorOrderHeld`. | — |
| DL10 | R1-M (B7.33), voir le détail ci-dessous. | La lecture du mode effectif (`r1m_reads_activity`). |
| DL11 | `R1A1At` est un test concret d'entrée sur un état : chaque couple `(l, m)` exigé est permis par `cap`. Les témoins l'emploient avec un registre de synchronisation vide. | L'analyse statique R1-A.1 sur le plan, non définie. |
| DL12 | `H-FrameHistory` : « entrée après la création de W » est lu « identité > w0 », où `w0` est la dernière frame de `stk W`, la frame initiale de W (C3). « D'un autre contexte » est lu « hors de `stk W` ». | Le lien historique, qui reste ouvert (§6). |

**Détail de DL10.**

- **Fermeture possédée** : les parties de `src`, et les places dont la chaîne `owner` mène à une
  partie de `src` (`ownsF`, avec un carburant `|P|+1`).
- **`ownedLeaves`** exclut les feuilles qui sont des parties de `src` : l'exception de §63.4 est lue
  sur le seul footprint de la source.
- **`ForeignOver`** : une autorité active, dérivée (`origin ≠ none`), tenue par une frame vivante
  hors de `stk c`, frames suspendues des autres contextes comprises, qui couvre une feuille de la
  fermeture.
- **`r1mAt`** passe si la frame de destination est celle de `src` ou une ancêtre
  (`ancestorC fd (pframe src)`).
- **Pour C5** : chaque transfert est contrôlé sur l'état de la phase Transfer. Puis `KeptOver` est
  évalué sur l'état final pour chaque destination : holder frame dans `stk c`, toute la pile du
  créateur.

## 5. Définitions E1170 et suivantes, et théorèmes A866 et suivants

Les signatures élaborées complètes, tous paramètres et instances visibles, sont à l'annexe A. Les
tableaux ci-dessous les regroupent. Variables de section :

- dans `Run` : `(ks : KShared) [DecidablePred ks.toK.Pinned] [DecidablePred ks.toK.SharedMutable]
  [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)] (L : MutexLayout)` ;
- dans `Stability` : `{pm : ProviderMeta}`.

Espaces de noms :

- les modules généraux sont dans `Ern.ControlFlow.B7` ;
- les témoins sont dans `B7.Wit`, `B7.WitLaunch`, `B7.WitRights`, `B7.WitFrames` et
  `B7.WitControls`.

### 5.1 Définitions

| Id | Module | Définitions |
|---|---|---|
| E1170 | Plan | `inductive NS`, `inductive Ref` (`pre ns n`, `made ns k i`), `Ref.ns`, `Ref.shift`, `structure Made`, `Made.get`, `abbrev Tbl := List Made`, `Ref.res (t : Tbl) : Ref → Option Nat` |
| E1171 | Plan | `inductive Req (α)`, `kinst`, `Req.inst {α} (f : α → Option Nat) : Req α → Option (Req Nat)`, `Req.shift` |
| E1172 | Plan | `inductive Pos` (`observeAccess`, `modifyAccess`, `moveValue`, `copyValue`, `nested`), `Pos.reserves`, `Pos.withdraws`, `Pos.byValue`. Structures `Operand` (`pos`, `place`, `fp`, `prov`, `dst`, `prod`), `SPlace`, `SAuth` (`id`, `fp`, `holder : Option Ref`), `Env` (`places`, `auths`) et `Site` (`proto`, `act`, `recv`, `args`, `impl`, `locals`, `xorder`, `needs : List (Ref × KMode)`, `ends`, `env`). `Site.ops`, `Env.leavesOf`, `Env.subOf` |
| E1173 | Plan | `fires (e : Env) (mv L : List Ref) (a : SAuth) : Bool`, `close (e) (mv) : Nat → List Ref → List SAuth → List Ref`, `moved`, `r2 (e : Env) (L0 srcs : List Ref) : List Ref`, `reached`. Dans PlanFacts : `Closed` |
| E1174 | Plan | `inductive End7` (`replace`, `yield`, `withdraw`, `store`), `structure RKey`, `inductive Role` (`reserve`, `finish`, `replacement`, `witness`, `witnessEnd`, `launch`, `produce`), `inductive Mark` (dont `admission`, `commitBegin`), `inductive Item`, `abbrev Plan := List Item` |
| E1175 | Plan | `Operand.blen`, `evalItems`, `Site.start`, `Site.resRef`, `evalAll`, `Site.occs`, `withdrawals`, `Site.pairs`, `Site.vsrcs`, `Site.seedLeaves`, `Site.reaches`, `acqItems`, `acquisitions`, `prelude`, `Site.acqIndex`, `Site.param`, `launchItem`, `witnessEnds`, `elabSite (s : Site) : Plan := prelude s ++ [launchItem s] ++ witnessEnds s` |
| E1176 | Plan | `abortPlan (s : Site) (j : Nat) : Plan` |
| E1177 | Phases | `inductive CreateCheck`, `TransferCheck`, `FinalCheck`, `PhaseFail`, `chk {ε} (p) [Decidable p] (w : ε) : Except ε Unit` |
| E1178 | Phases | `createPhase`, `startChecks (k : K) [DecidablePred k.Pinned] (t : SC) (c src dst i : Nat)`, `transferPhase`, `SelfLockFree` avec son instance `Decidable`, `selfLockChecks`, `phases (k) [..] (s : SC) (c) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) : Except PhaseFail SC`, `StartPre`, `SelfFree`, `phases4 (s) (c) (ps) (ls) : Except PhaseFail SC` |
| E1179 | Reach | `inductive Reached (s : SC) (c : Nat) : Nat → Prop`, `reachR`, `instance Decidable (Reached s c a)`, `reachLeaves` |
| E1180 | Run | `inductive Out7`, `lab7`, `kDispatched`, `step7 (s : SC) (c : Nat) : Req Nat → Out7`, `Req.dispatched` |
| E1181 | Run | `madeOf`, `adaptVs (s) (ls) (vs) : Option (List (Nat × Nat))`, `instReq (t : Tbl) (s : SC) (r : Req Ref) : Option (Req Nat)`, `inductive PEv`, `insAt`, `weave` |
| E1182 | Run | `inductive Seg` (`req`, `plan`), `structure Rec7`, `inductive Stop7`, `inductive Q7` (`done`, `refused`, `wait`, …), `Stop7.q`, `structure Res7`, `EncOK` avec son instance, `tryReq`, `runPlan`, `runSeg`, `runS (enc : Bool) (s : SC) (sc : List Seg) : Res7`, `obs7` |
| E1183 | WitBase | `P`, `Au`, `R`, `obs`, `finS`, `capF`, `reachF`, `op`, `site`, `pl`, `elabRetired` (élaborateur retiré, déclaré incorrect), `ownerP`, `envXH` |
| E1184 | WitLaunch | `sXH`, `sHX`, `siteU`, `wP`, `envW`, `sW` |
| E1185 | R1M | `ownsF`, `owned`, `ownedLeaves (s : S3) (src : Nat) : List Nat`, `frameHolder`, `ForeignOver (s : SC) (c : Nat) (ls : List Nat) : Prop`, `KeptOver`, `r1mAt (s : SC) (c src fd : Nat) : Prop`, `r1mTransfers (c fd : Nat) : SC → List (Nat × Nat) → Prop`, `r1mSpawnVal (s) (c) (ps) (ls) (vs) : Prop`. Chacune a son instance `Decidable` |
| E1186 | R1M | `R1A1At (s : SC) (reg : SyncReg) (c : Nat) (needs : List (Nat × Mode)) : Prop` avec son instance |
| E1187 | WitRights | aides `r1m`, `r1mO4`, `a1`, `launchIdx` (indices des items de rôle `launch`) |
| E1188 | WitRights | `storedP`, `envS`, `sS`, `sSc4`, `rbP`, `envR`, `sR`, `kdP`, `envK`, `sK`, `kd` |
| E1189 | WitRights | `s1`, `owned1`, `envO`, `tp`, `lpP`, `envL`, `sL`, `by1`, `sX`, `envC`, `sC`, `sLo` |
| E1190 | WitFrames | `labs`, `pf` (`placeFrame`), `ancF`, `anch` |
| E1191 | WitFrames | `movedOwner`, `movedByCall`, `mailP`, `envM`, `mailSite1`, `mailSite2`, `mailbox`, `posted`, `postedRel` |
| E1192 | WitFrames | `localView`, `lentP`, `envLt`, `lent`, `relayed` |
| E1193 | WitFrames | `handleP`, `envH`, `lentByHandle`, `delegation`, `delegated`, `releasedDelegate`, `slotP`, `envSl`, `lentWithSlot`, `viewLeft`, `dependencyLeft`, `stranger` |
| E1194 | WitControls | `movedWithHolder` |

Les modules `FrameHistory` et `Stability` ne définissent rien.

**Décisions de représentation.**

- **Site.** Données symboliques déclarées. Les positions suivent le tableau de B7.3. Le résumé
  d'entrée `needs` est une liste de couples `(Ref, KMode)`. Les fins promises `ends` sont des
  indices.
- **Machine des phases.** Une fonction `Except PhaseFail SC` qui enchaîne les contrôles dans
  l'ordre de DL9, sur les états privés de la construction.
- **Réalisation.** Un lanceur (`runS`) qui exécute requêtes et plans sur la machine de référence,
  avec registres vides. Il instancie chaque requête par la table `Made`, qualifie d'abord le verdict
  du noyau, puis la condition d'encapsulation `EncOK`.
- **Couche à plusieurs événements par pas.** Elle n'est pas construite (§9).

**Données abstraites.**

- `Env` : la structure déclarée de R2 (DL3) ;
- `needs` : le résumé d'entrée ;
- `KShared` et `MutexLayout` : paramètres de section ;
- `ProviderMeta` : paramètre des théorèmes d'encapsulation.

**Témoins d'habitation.** Les groupes de prémisses des résultats conditionnels sont habités
conjointement sur les exécutions de témoins :

- `DDSound` par `Wit.dd_kFrames` ;
- `StaticsOK` par `frameStatics_ok` de la base ;
- la trace encapsulée depuis l'état initial par `encapsulated_of_runS`, que
  `WitRights.stability_after_reborrowed` emploie avec `cap_stable`.

Le contrat est `kFrames`. La portée de `f0` est l'état de `WitnessFrames` et les registres sont
vides.

### 5.2 Théorèmes

| Id | Module | Théorèmes, puis supports |
|---|---|---|
| A866 | PlanFacts | `r2_spec` ; privés `close_closed`, `close_seeds`, `close_least` |
| A867 | PlanFacts | `r2_witness` ; `leavesOf_auths` |
| A868 | PlanFacts | `r2_ext`, `fires_mono` |
| A869 | PlanFacts | `mem_elabSite`, `elab_reserve`, `elab_finish`, `elab_commit`, `elab_launch`, `elab_witness` ; `mem_evalAll`, `evalItems_roles`, `mem_occs`, `withdrawals_roles`, `acquisitions_roles`, `launch_roles`, `witnessEnds_roles` |
| A870 | PlanFacts | `abortPlan_spec` |
| A871 | Plan | `Ref.res_made`, `Ref.res_beyond` |
| A872 | Phases | `phases_iff` |
| A873 | Phases | `phases4_iff` |
| A874 | Phases | `phases_error` |
| A875 | Phases | `startChecks_ok`, `startChecks_idx`, `valTransfersPre_split`, `transferPhase_ok`, `selfLockChecks_ok`, `createPhase_ok` ; `bind_ok`, `chk_ok`, `chk_bind`, `tEff_nil`, `tEff_cons`, `vtp_nil`, `vtp_cons` |
| A876 | Stability | `cap_stable` |
| A877 | Stability | `allows_stable`, `allows_of_rank` |
| A878 | Stability | `exercisable_of_capAttr` |
| A879 | Stability | `entry_exercisable`, `entry_exercisable4` |
| A880 | Reach | `reached_iff`, `reachR_rule`, `reached_of_kiter` |
| A881 | Reach | `reached_of_capAttr`, `afp_of_effective` |
| A882 | Reach | `cap_covered`, `cap_in_reachLeaves` |
| A883 | Reach | `capAttr_empty_holder` |
| A884 | Run | `step7_sound` |
| A885 | Run | `step7_complete` |
| A886 | Run | `adaptVs_fresh` ; `omap_nil'`, `omap_cons'` |
| A887 | Run | `runPlan_sound`, `runSeg_sound`, `encapsulated_of_runS` ; `encap_append`, `controllerRestriction_empty`, `tryReq_ok`, `weave_nil` |
| A888 | WitBase | `Wit.dd_kFrames` |
| A889–A898 | WitLaunch | dans l'ordre : `order_of_the_transfers_decides_the_composite`, `one_witness_per_source_makes_the_order_indifferent`, `explicit_order_with_a_witness_on_the_owner_only`, `without_a_separate_witness_the_right_is_available_at_once`, `source_witness_gates_a_right_of_the_new_context`, `structural_reach_does_not_read_the_witness`, `source_witness_is_released_after_the_composite`, `observe_reservation_of_the_owner_blocks_a_modify_of_its_storage`, `borrow_of_the_source_that_exists_before_the_site`, `moved_environment_exposes_the_origin_of_a_parameter` |
| A899 | R1M | `r1m_reads_activity` |
| A900–A915 | WitRights | voir la liste ci-dessous |
| A916–A932 | WitFrames | voir la liste ci-dessous |
| A933–A939 | FrameHistory | `parIn_mem`, `chain_from_stack`, `frame_history_state`, `frame_history_run`, `lt_of_live`, `opStepC_initial`, `lstep_initial` |
| A940–A944 | WitControls | `release_of_the_parameter_under_a_kept_observation`, `release_of_the_handle_from_a_nested_frame`, `release_of_the_handle_under_an_observation_of_its_holder`, `holder_moved_with_its_owner`, `capabilities_of_retained` |

**A900–A915, WitRights, dans l'ordre :**

- `stored_right_delays_the_access_of_the_new_context`
- `stored_right_does_not_follow_a_moved_owner`
- `kept_origin_of_the_parameter_is_no_obstacle`
- `derivative_of_the_parameter_kept_by_the_creator`
- `obstacle_held_by_a_third_context`
- `capability_in_the_final_state_separates_the_cases`
- `stability_after_reborrowed`
- `dependency_on_the_parameter_blocks_its_release_only`
- `dependency_taken_by_a_third_context_blocks_the_release`
- `moved_owner_is_refused_by_r1m`
- `moved_by_call_is_refused_by_r1m`
- `owner_is_moved_while_the_creator_keeps_an_access_to_its_storage`
- `kept_origin_over_carried_storage_blocks_the_termination`
- `stored_passes_r1m`
- `creator_keeps_a_right_over_storage_owned_by_the_new_context`
- `launch_items`

**A916–A932, WitFrames, dans l'ordre :**

- `encap`
- `worker_keeps_its_right_when_the_owner_moves_to_another_context`
- `worker_keeps_its_right_when_the_owner_moves_into_a_callee_frame`
- `worker_reads_a_local_of_a_context_created_after_it`
- `posted_is_refused_by_r1m`
- `access_to_a_local_is_not_stored_above_its_frame`
- `release_alone_gives_the_right_back`
- `creating_frame_does_not_exit_under_a_surviving_access_to_its_local`
- `child_survives_the_creating_frame_on_a_surviving_origin`
- `handle_keeps_the_loan_after_the_termination_of_the_task`
- `without_the_handle_the_right_is_back_at_termination`
- `observed_completion_does_not_give_the_release`
- `delegate_that_released_is_never_observed`
- `view_left_in_the_storage_of_the_creator`
- `dependency_left_in_the_storage_of_the_creator`
- `dependency_taken_by_identity_blocks_the_release_of_the_handle`
- `runs_of_the_negatives_are_encapsulated_traces`

Les identifiants A900 et suivants remplacent la numérotation provisoire de mon journal de travail.
Les supports listés après le point-virgule ne sont pas des objectifs (§6). Les identifiants
couvrent les 123 théorèmes.

## 6. Obligations

### 6.1 F8.1 à F11.5

Nature du résultat : noyau, élaboration, discipline, correspondance, réalisation ou composition.
Classe : cible universelle (U), résultat conditionnel (C), instance calculée (I) ou recherche
bornée (B).

**F8.1 — Élaborateur de site de lancement (B7.1, B7.3, B7.4). Statut : partial.**

- *Énoncé élaboré.* `elabSite (s : Site) : Plan := prelude s ++ [launchItem s] ++ witnessEnds s`.
- *Établi :*
  - `mem_elabSite` : tout item vient de l'évaluation, des marques `admission` et `commitBegin`, des
    retraits, des acquisitions, du lancement ou des fins de témoins ;
  - (i) les rôles sont produits depuis l'opération et l'occurrence (`elab_reserve`, `elab_finish`,
    `elab_witness`). Une réservation est l'O1 `Observe` `.derive o.prov o.fp .observe` de
    l'occurrence `k.occ`, indexée `⟨s.proto, s.act, k.occ⟩` ;
  - (iii) `End7` n'a que les quatre fins, et `elab_finish` lie `replace` à un retrait, `yield` à
    `observeAccess` ;
  - (v) l'indexation par protocole, activation et occurrence. L'autorité fraîche est `resRef` ;
  - (ii), partiellement : `Ref.res_made` et `Ref.res_beyond` établissent la résolution sans défaut.
    Sur les plans émis des témoins, `launch_items` fixe l'indice du lancement.
- *Non établi :*
  - (ii) sur tout préfixe exécuté ;
  - (iv) la non-réutilisation d'une réservation comme fournisseur ou ancre ;
  - les huit familles de B6.15.2 ;
  - Transferability et Shareability (C9, S1 §29) ;
  - la cohérence à la publication.
- *Sites élaborés par les témoins :*
  - opérandes nommés en positions `ObserveAccess`, `ModifyAccess` et `MoveValue` ;
  - C4 (sans paire) et C5 ;
  - une et deux sources par valeur ;
  - source propriétaire d'une allocation possédée ;
  - autorité stockée, déclarée dans l'environnement avec un holder place.
- *Non élaborés :* receveur (`recv` vaut toujours `none`), copie, accès implicites (`impl` vide),
  production imbriquée, environnement capturant B6, agrégat à champs frères, liste de remplacement
  vide, dépendance, devoir et pin. Les dépendances des témoins sont des requêtes déclarées, hors
  site.
- *Résumé d'entrée :* le champ `needs` des sites de témoins est vide. R1-A.1 est lu par `R1A1At`
  avec des besoins donnés à part.
- *Régression :* `observe_reservation_of_the_owner_blocks_a_modify_of_its_storage`, sur plan émis.
- *Nature :* élaboration. *Classe :* U partielle et I.

**F8.2 — Projection R2 (B7.3, B7.6). Statut : partial.**

- *Établi :*
  - (i) point fixe : `r2_spec`, clôture, contient `L0`, minimalité. La terminaison vient de la
    définition par carburant ;
  - (ii) `r2_witness` : ajouter un témoin tenu par une frame ne change pas `r2`.
- *Non établi :*
  - (iii) la couverture de `cap` de l'enfant par la projection de plan. Côté état, `cap_covered`
    donne `cap s reg c l ≠ none → ∃ a, Reached s c a ∧ l ∈ s.flat.afp a`. La correspondance de
    `Reached` avec `r2` et `spawnValEff` reste ouverte ;
  - (iv) et (v), ni énoncés ni prouvés.
- *Instances sur plans émis :* `gated` contre `ungated`, `H` puis `X` contre `X` puis `H`, les trois
  formes d'emprunt préexistant, le recouvrement direct, et le holder qui expose une origine.
  `gated` est obtenu par l'élaborateur retiré `elabRetired`, déclaré incorrect.
- *Non construit :* le refus d'O6.3.
- *Nature :* élaboration et noyau. *Classe :* U et I.

**F8.3 — R1-A.1, droits entrants (B7.2.2). Statut : partial.**

- *Établi :*
  - (ii) stabilité, `cap_stable` :
    `DDSound ks.toK → StaticsOK statics → EncapsulatedTrace … (SC.ofS3 (S3.init statics), [], []) lbls st → EncapsulatedTrace … st seg st' → (∀ lbl ∈ seg, lbl.requester ≠ c) → ∀ l, capRank (cap st.1 st.2.1 c l) ≤ capRank (cap st'.1 st'.2.1 c l)`.
    La preuve procède par `local_loss` et induction sur le segment. Les prémisses sont habitées
    par `stability_after_reborrowed` ;
  - (iii) pont vers l'exercice : `exercisable_of_capAttr` (`s.stk c = [f] → CapAttr s reg c a m →
    (s.view c).ExercisableAt a m`), et `entry_exercisable` et `entry_exercisable4` sur l'état
    d'entrée de C5 et de C4.
- *Non établi :*
  - le contrôle pur sur le plan. `R1A1At` est un test d'état (DL11) ;
  - (i) l'adéquation et sa réciproque ;
  - (iv) les maxima multiples ;
  - (v) la distinction des ressources créées par le corps.
- *Instances :* les cinq régressions B7W2 de F8.3.
- *Recherche bornée :* non redérivée, rejouée en tâche 0 seulement (§1.4).
- *Nature :* noyau et discipline. *Classe :* C et I.

**F8.4 — R1-A.2 et P4 (B7.2.1, B7.2.3). Statut : open.**

- *Obstacle :* ni `AvailableAnchor`, ni R1-A.2, ni la dérivation de §62.1–5 au point de fin ne sont
  posés.
- *Redérivé au noyau seulement :*
  - `dependency_on_the_parameter_blocks_its_release_only` ;
  - `dependency_taken_by_a_third_context_blocks_the_release` ;
  - `dependency_taken_by_identity_blocks_the_release_of_the_handle` ;
  - la première sonde, `release_of_the_parameter_under_a_kept_observation`.
- *Receveur :* les étapes suivantes du processus B7.

**F8.5 — R1-M (B7.33, B7.30–32, B7.2.4). Statut : partial.**

- *Contrôle posé :* `r1mSpawnVal`, `r1mTransfers` et `r1mAt` (DL10).
- *Établi :*
  - (iii) `r1m_reads_activity`. Si deux états ne diffèrent que par des champs d'autorité autres
    que `active`, `origin`, `holder` et `footprint`, avec mêmes frames et même pile de `c`,
    `ForeignOver` se transporte : le mode effectif n'est pas lu ;
  - (iv) le tableau des trajectoires (§8), sur plans émis ;
  - (ii) instances : `stored_right_does_not_follow_a_moved_owner` (refus C5 et O4, ordres d'ancres
    sur l'image candidate) et la variante « C5 et holder transporté »
    (`holder_moved_with_its_owner` : deux ordres, ancres vraies, `cap` `Modify`, R1-M passe).
- *Non établi :*
  - (i) la correspondance de la fermeture avec la propriété réelle ;
  - la variante « O4 et holder transporté » ;
  - la distinction §63.6 / §63.7 pour O4 ;
  - (v) le déplacement accepté vers la même frame ou une ancêtre, non exhibé.
- *Nature :* discipline. *Classe :* contrôle pur, C et I.

**F8.6 — Admission et engagement (B7.4, B7.7–8). Statut : open.**

`abortPlan_spec` fixe la forme du plan d'abandon : O3 des réservations dont l'occurrence précède
`j`, en ordre inverse. Rien n'est établi sur les états :

- ni l'interférence légale entre deux opérations ;
- ni le résultat de retrait de B5 ;
- ni les cas CF-T31, CF-T38, B7-T01, B7-T07 et B7-T08.

*Obstacle :* aucune représentation des préparations récupérables, de l'interface de lancement ni du
résultat de retrait de B5 n'est posée. *Receveur :* les étapes suivantes du processus B7.

**F8.7 — Succès de référence en un pas (B7.5 ; C4, C5). Statut : partial.**

- *Établi :*
  - `phases_iff` : `phases k s c ps ls vs = .ok fin ↔ SpawnValPre k s c ps ls vs ∧ fin = spawnValEff s c ps ls vs`, dans les deux sens, pour tout état ;
  - `phases4_iff`, son analogue pour C4 avec `SpawnPre` et `spawnEff` ;
  - `phases_error` : un échec implique `¬SpawnValPre` ;
  - chaque contrôle est relié à son champ de `SpawnValPre` (`createPhase_ok`, `transferPhase_ok`,
    `selfLockChecks_ok`, `valTransfersPre_split`) ;
  - C22 est tenu à part dans le lanceur (`EncOK`) et R1-M à part (`R1M`). Tous deux restent hors
    de l'équivalence.
- *Non établi :*
  - l'inexerçabilité de l'origine depuis la nouvelle frame ;
  - la mise à jour de `V`, `StoredInv`, et le transport des registres et des devoirs ;
  - la caractérisation, par `PhaseFail`, de la première phase en défaut. `phases_error` ne dit que
    l'échec.
- *Régression :* `moved_environment_exposes_the_origin_of_a_parameter`, voir l'écart au §10.
- *Nature :* noyau et correspondance. *Classe :* U et C.

**F8.8 — Préfixes d'échec, d'annulation et d'arrêt (B7.7–8). Statut : open.**

Rien n'est construit : ni rollback, ni snapshot, ni préfixe d'arrêt global. *Obstacle :* la
relation sur les préfixes d'événements d'un pas composé (C28) demande la réalisation de F10.1,
non construite, et F8.6. *Receveur :* les étapes suivantes du processus B7.

**F9.1 — Réfutations dans la livraison, F9.a (B7.30–32). Statut : proved (instances).**

- *`movedOwner` et `movedByCall`,* sur plans émis : tous les pas réussissent (15 et 12). Le
  worker écrit `H` après le déplacement. Pour `movedByCall`, la sortie de la frame appelée est
  ensuite refusée. On établit `pf … 3 = some 3`, `ancF … 3 2 = false` et
  `anch … = true`, plus l'`EncapsulatedTrace` de l'exécution prolongée de l'écriture.
- *`posted`,* idem : lecture du worker en 25 pas, `pf … 6 = some 3`, `ancF … 3 2 = false`, ancres
  et encapsulation.
- *`access_to_a_local_is_not_stored_above_its_frame`.*
- *Domaine :* états internes atteignables depuis `f0`, registres vides, C10 hors domaine.
- *Écart sur `posted` :* §10.
- *Nature :* noyau. *Classe :* I.

**F9.2 — `H-FrameHistory`, F9.b (B7.33). Statut : partial.**

- *Établi :*
  - `frame_history_state` (`frames.Nodup`, `getLast? (stk W) = some w0`, `g ∉ stk W`, `w0 < g`,
    `f ∈ stk W ⊢ ¬ancestorC g f`) ;
  - `frame_history_run`, sur tout `LRun` depuis `S3.init` sous `DDSound` et `StaticsOK` ;
  - `lstep_initial` : la frame initiale d'un contexte vivant avant et après un pas est inchangée.
- *Ouvert :*
  - le lien historique « entrée après la création de W ⇒ identité > w0 » (DL12) : monotonie de
    `nF` et fraîcheur des frames nouvelles, par `LStep` ;
  - sa composition sur les préfixes.
- *Nature :* noyau. *Classe :* U partielle.

**F9.3 — Lemme de route (B7.33 ; S1 §43, §44). Statut : open.**

Non énoncé. *Obstacle :* le lien entre feuille couverte et ancre effective, et la composition de
§44 le long d'une chaîne de holders, ne sont pas posés. *Receveur :* les étapes suivantes du processus B7.

**F9.4 — `H-HeadLink`, F9.c (B7.33). Statut : open.**

Ni l'examen par famille, ni l'invariant de reprise, ni l'instance mutex n'ont été faits.
*Obstacle :* le brief place F9.2 et F9.3 avant F9.4 ; F9.2 n'est que partiel et F9.3 est ouvert.
*Receveur :* les étapes suivantes du processus B7.

**F9.5 — Les trois pools, F9.d (B7.34–37). Statut : partial.**

- *Instances :*
  - configuration 1 : `posted` admise par le noyau et refusée par R1-M
    (`posted_is_refused_by_r1m`) ;
  - cession directe `d_i` et réemprunt `r_i` : `kept_origin_of_the_parameter_is_no_obstacle` ;
  - sortie interdite et survie valide : `creating_frame_does_not_exit_…` et `child_survives_…`.
- *Non établi :* configurations 2 et 3, protocole de B7.35, NNE, réutilisation de pile et worker
  physique.

**F9.6 — Handle minimal H1–H5 (B7.38–40). Statut : partial.**

- *Construit :* le handle (`lentByHandle` : `d0` stockée par O8 dans la place du handle, `d1`
  cédée), et les contre-exemples de l'énoncé naïf avec leurs jumeaux. Voir `view_left…`,
  `dependency_left…`, `dependency_taken_by_identity…`, `delegate_that_released…`, et les deuxième
  et troisième sondes.
- *Non établi :*
  - H1–H5 comme contrats purs ;
  - le terminator `join(end self)` ;
  - le premier et le second lemme.
- *Nature :* noyau. *Classe :* I.

**F10.1 — Réalisation et générateur (B7.23–25). Statut : open.**

Aucune réalisation à plusieurs événements par pas. *Obstacle :* les effets physiques de chaque
opération du fragment, leur ordre interne et leur projection vers les événements de la base ne sont
pas fixés. *Receveur :* les étapes suivantes du processus B7.

**F10.2 — Négatifs et jumeaux (B7.26–29). Statut : partial.**

- *Établi :* l'encapsulation propre de `posted`, `retained`, `leftover` et `gated`, et du délégué
  (`runs_of_the_negatives_are_encapsulated_traces`). Pour tout script, `encap` donne
  l'`EncapsulatedTrace` du préfixe accepté.
- *Ouvert :* événements, `FirstCompatible`, `hb` et `HandoffOrdered`.
- *Écart :* les séquences sont celles des plans émis, pas les séquences exactes de `B7W1` (§10).

**F10.3, F10.4, F10.5 — Chaînes d'ordre, mutex, atomiques. Statut : open.**

Non abordées. *Obstacle :* le brief place F10.1 avant F10.2 à F10.5, et F10.1 est ouvert. Les
instances mutex et atomiques de la machine de référence n'ont pas été construites dans cette passe.
*Receveur :* les étapes suivantes du processus B7.

**F11.1 — Attente et non-activation. Statut : open.**

Seule instance observée : un `join` sur une tâche vivante non terminée rend `wait`
(`observed_completion_does_not_give_the_release`). La conservation de la requête et de la
continuation n'est pas établie. *Obstacle :* le lanceur s'arrête à la première non-activation et ne
modélise ni la requête pendante ni sa reprise. *Receveur :* les étapes suivantes du processus B7.

**F11.2, F11.3, F11.4 — Statut : open.**

Non abordées. *Obstacles :*

- F11.2 : aucun signal d'annulation n'est représenté ;
- F11.3 : ni `OutstandingUse` ni le transport des devoirs ne sont représentés ;
- F11.4 : les objets du domaine indépendant de B1 P35 ne sont pas raccordés.

*Receveur :* les étapes suivantes du processus B7.

**F11.5 — Bilan (B7.41, annexes A et D). Statut : partial.**

Le bilan figure aux §11 et §15. Il n'exerce pas CF-T28 à CF-T30, et la plupart des lignes de
B7.41 ne reçoivent aucune contribution.

### 6.2 Cibles séparées

- **F9.a — refuted.** L'énoncé « exercice courant sur une leaf ⇒ ascendance de sa place, dans tout
  état interne atteignable » est réfuté par trois témoins exacts du §6.1 F9.1 : `movedOwner`,
  `movedByCall` et `posted`.
- **F9.b — partial.** Voir F9.2.
- **F9.c — open.** Voir F9.4, obstacle et receveur compris.
- **F9.d — partial.** Voir F9.5.
- **Lemme de route — open.** Voir F9.3, obstacle et receveur compris.
- **Premier lemme du handle — open.** *Obstacle :* H1 à H5 et le terminator `join(end self)` ne
  sont pas posés. *Receveur :* les étapes suivantes du processus B7.
- **Second lemme du handle — open.** *Obstacle :* il se pose sous la correspondance événementielle
  de F10, ouverte. *Receveur :* les étapes suivantes du processus B7.
- **Énoncé naïf du handle — refuted.** L'énoncé est : « dans tout état où C8 de la tâche réussit,
  l'O3 de `d0` a un pas `ok` ». Contre-exemples :
  - `view_left_in_the_storage_of_the_creator` ;
  - `dependency_left_in_the_storage_of_the_creator` ;
  - `dependency_taken_by_identity_blocks_the_release_of_the_handle` ;
  - `observed_completion_does_not_give_the_release` ;
  - `release_of_the_handle_from_a_nested_frame` ;
  - `release_of_the_handle_under_an_observation_of_its_holder`.

  Chacun a son jumeau dans le même théorème.

## 7. Indépendance

- **Élaborateur et projections.** `elabSite`, `r2` et `abortPlan` n'atteignent que `B4.Plan`,
  `B7.Plan` et `Init` (§3.6). Aucune constante n'est atteinte sous `MemoryModel`,
  `ConcurrencyModel`, `Corpus` ni `B3`. En particulier, le plan ne lit aucun état et `Site.needs`
  est une donnée déclarée de type `List (Ref × KMode)`.
- **Contrôles R1-M et `R1A1At`.** Ils lisent l'état de la base (`SC`, `cap`). C'est voulu (DL10,
  DL11).
- **Imports directs des modules généraux :**
  - `Plan` : `B4.Plan` ;
  - `PlanFacts` : `B7.Plan` ;
  - `Phases` : `SpawnValue` ;
  - `Stability` : `LocalLoss`, `LossMarker`, `FrameAncestry` ;
  - `Reach` : `LocalLoss` ;
  - `Run` : `RefExecutor`, `SafeInstance`, `B5.PlanKernel`, `B7.Plan` ;
  - `R1M` : `SpawnValue`, `Capability` ;
  - `FrameHistory` : `FrameAncestry`, `SequentialConservativity`.
- **Fermeture transitive des imports** (modules `Ern`). Calculée par un script hors dépôt sur
  `H7`, à partir des imports de chaque module :

| Module | Modules `Ern` | MemoryModel | ConcurrencyModel | ControlFlow | Corpus, B3 ou Witness |
|---|---|---|---|---|---|
| `Plan` | 1 | 0 | 0 | 1 (`B4.Plan`) | aucun |
| `PlanFacts` | 2 | 0 | 0 | 2 (`B4.Plan`, `B7.Plan`) | aucun |
| `Phases` | 15 | 12 | 3 | 0 | aucun |
| `Stability` | 38 | 13 | 25 | 0 | aucun |
| `Reach` | 36 | 13 | 23 | 0 | aucun |
| `R1M` | 35 | 13 | 22 | 0 | aucun |
| `FrameHistory` | 30 | 13 | 17 | 0 | aucun |
| `Run` | 101 | 14 | 40 | 46 | sept modules de témoins de la base |

  Les sept modules de témoins atteints par `Run` sont `ConcurrencyModel.WitnessAtomic`,
  `WitnessBase`, `WitnessExec`, `WitnessLegality` et `WitnessMutex`, ainsi que
  `ControlFlow.EvalWitnesses` et `ControlFlow.WitnessBase`. Ils sont atteints par `RefExecutor`,
  `SafeInstance` et `B5.PlanKernel`. Aucun module `Corpus` ni `ControlFlow.B3` n'est atteint.
  C'est une dépendance d'import, non de constantes : la fermeture des constantes de `step7_sound`,
  `step7_complete`, `adaptVs_fresh` et `encapsulated_of_runS` n'atteint aucun module de témoins
  (§3.6). L'élaborateur et `r2` (`Plan`, `PlanFacts`) n'importent rien de `MemoryModel` ni de
  `ConcurrencyModel`.

  Seuls les modules `Wit*` importent `WitnessFrames`, via `WitBase`.
- **Générateur d'événements.** Non construit. La preuve qu'il ne lit aucune conclusion de C51 est
  donc sans objet.

## 8. Noyau et discipline

Tous les verdicts ci-dessous sont des instances calculées sur la machine de référence, depuis `f0`,
registres vides. « Refus » signifie que le noyau rend `refused` ; `wait` est la non-activation
(DL8).

**R2 (élaboration).**

- *Ce qu'il lit :* la structure déclarée `Env` et les sources du site.
- *Cas accepté par le noyau mais retiré par R2 :* `gated`, sous l'élaborateur retiré. L'écriture de
  l'enfant sur `H` est refusée tant que le témoin vit.
- *Jumeau :* `ungated`, sur plan émis. L'enfant écrit aussitôt.
- *Premier point discriminant :* la présence d'un témoin distinct de la source.
- *Écart avec l'état :* sur-approximation pour un holder de place inconnue (DL3). Une omission est
  possible, un faux positif non : c'est la direction sûre pour la couverture, non prouvée (F8.2
  (iii)).

**R1-M (discipline, DL10).**

- *Ce qu'il lit :* activité, origine, holder et footprint des autorités, frames et piles.
- *Tableau des trajectoires.* Chaque lancement (C4, C5) est un plan émis par `elabSite`, dont le
  site est fixé dans les définitions. Les préfixes d'initialisation, l'O4 de `movedByCall` et les
  accès qui suivent sont des requêtes déclarées. Le résumé d'entrée lu par R1-A.1 est donné à part
  (§6.1, F8.1). `launch_items` donne l'indice du lancement dans chaque plan :

| Trajectoire | Noyau | R1-M, premier pas refusé | R1-A.1 | Jumeau |
|---|---|---|---|---|
| `movedOwner` | accepté | refus au C5 du propriétaire | non lu | aucun : le déplacement après restitution observée n'est pas construit |
| `movedByCall` | accepté ; la sortie de la frame appelée est ensuite refusée | refus à l'O4 vers la frame appelée | sans objet à cet O4 ; le lancement antérieur est le C4 du worker | après l'O3 du worker (`R 1 release 5`), R1-M passe ; aucune observation par `join` |
| `posted` | accepté, lecture du worker en 25 pas | refus au C5 qui transfère `X` (`r1mTransfers` faux) | non lu | après `R 1 release 7`, `r1mTransfers` passe mais `KeptOver` refuse encore (dérivée `dB` réempruntée) |
| `retained` | accepté ; l'enfant ne lit pas `H` tant que le créateur garde sa dérivée | refus au C5 : dérivée gardée par le créateur | `Modify` sur `X′` passe ; ajouter `Observe` sur `H` échoue | sans la dérivée gardée, R1-M passe et l'enfant lit ; voir aussi `capabilities_of_retained` |
| `carried` | accepté ; le C7 de l'enfant est refusé tant que l'origine est gardée | refus au C5 : origine gardée | passe | après l'O3 de l'enfant sur 7 et celui du créateur sur 4, le C7 passe (17 pas) |
| `storedC5` | accepté | passe (`stored_passes_r1m`) | échoue sur `Observe H` | O3 de `dH` avant la cession : passe |
| `reborrowed` | accepté | passe | passe | — |

- *Lecture des quatre cas indépendants :*
  - `storedC5` passe R1-M et échoue à R1-A.1 ;
  - `carried` fait l'inverse ;
  - `reborrowed` passe les deux ;
  - `retained` est refusé par R1-M.
- *Écart :* aucun faux positif constaté sur ces instances.

**R1-A.1 (DL11).**

- *Ce qu'il lit :* `cap` de l'enfant dans l'état final de la création.
- *Instances :* `capability_in_the_final_state_separates_the_cases` et
  `stored_right_delays_the_access_of_the_new_context`. `R1A1At` y est lu sur l'état qui suit
  l'item de lancement, alors que R1-M est lu sur l'état qui le précède (`launch_items`).
- *Premier point discriminant :* le droit stocké chez le créateur, ou la dérivée gardée.
- *Jumeau :* O3 avant la cession.
- *Stabilité :* `cap_stable` garantit qu'un verdict positif reste vrai tant que l'enfant n'agit pas.

**R1-A.2 et P4.** Non posés (F8.4). Le noyau accepte l'ancrage par identité d'un tiers et refuse
ensuite l'O3 du paramètre : `dependency_taken_by_a_third_context_blocks_the_release`.

**H1–H5.** Non posés (F9.6). Instances au noyau : voir §6.2.

## 9. Événements

Non abordés. Aucune réalisation à plusieurs événements par pas, aucun générateur, aucun graphe
engendré. Aucune paire, aucun marqueur, aucun verdict de `HandoffOrdered` ni des autres prédicats
de C51 n'est produit par ce travail. Aucun résultat n'est obtenu par vacuité, puisqu'aucun n'est
énoncé. Seule l'encapsulation C44–C46 des négatifs est établie (F10.2).

## 10. Annexe 1

### 10.1 Les trente-huit théorèmes

Chaque résultat est redérivé dans un module de `formal/Ern/ControlFlow/B7/`, sur le lanceur de
`B7.Run`.

Dans les tableaux, « oui » signifie : chaque lancement (C4, C5) de la trajectoire est un plan émis
par `elabSite`. Certains plans portent des requêtes insérées dans leur entrelacement (`pl p ins`).
Les préfixes d'initialisation et les accès qui suivent sont des requêtes déclarées. Ce lanceur instancie les plans émis : ses comptes de pas portent sur les requêtes du plan
émis (réservations, marques, retraits, acquisitions, lancement), plus nombreuses que celles des
séquences de `B7W1` et `B7W2`. Les comptes diffèrent donc de ceux des pièces jointes. Les verdicts
sont les mêmes, sauf écart signalé.

**`B7W1`, provenance `b7-temoins-etape2.lean` :**

| Théorème joint | Module | Plan émis | Écart |
|---|---|---|---|
| `worker_keeps_its_right_when_the_owner_moves_to_another_context` | WitFrames | oui | — |
| `worker_keeps_its_right_when_the_owner_moves_into_a_callee_frame` | WitFrames | lancement du worker émis ; O4 en séquence déclarée | — |
| `worker_reads_a_local_of_a_context_created_after_it` | WitFrames | oui | voir (a) |
| `access_to_a_local_is_not_stored_above_its_frame` | WitFrames | séquence déclarée | — |
| `order_of_the_transfers_decides_the_composite` | WitLaunch | oui | — |
| `creator_keeps_a_right_over_storage_owned_by_the_new_context` | WitRights | oui | R1-M lu juste avant le lancement, avec un jumeau sans l'autorité gardée |
| `owner_is_moved_while_the_creator_keeps_an_access_to_its_storage` | WitRights | oui | — |
| `moved_environment_exposes_the_origin_of_a_parameter` | WitLaunch | oui | voir (b) |
| `source_witness_is_released_after_the_composite` | WitLaunch | oui | — |
| `release_alone_gives_the_right_back` | WitFrames | oui | — |
| `creating_frame_does_not_exit_under_a_surviving_access_to_its_local` | WitFrames | oui | — |
| `child_survives_the_creating_frame_on_a_surviving_origin` | WitFrames | oui | — |
| `one_witness_per_source_makes_the_order_indifferent` | WitLaunch | élaborateur retiré | — |
| `source_witness_gates_a_right_of_the_new_context` | WitLaunch | élaborateur retiré, déclaré incorrect | — |
| `without_a_separate_witness_the_right_is_available_at_once` | WitLaunch | oui | — |
| `observe_reservation_of_the_owner_blocks_a_modify_of_its_storage` | WitLaunch | oui | — |
| `cross_context_runs_are_encapsulated_traces` | WitFrames | oui | voir (c) |
| `handle_keeps_the_loan_after_the_termination_of_the_task` | WitFrames | oui | — |
| `without_the_handle_the_right_is_back_at_termination` | WitFrames | oui | — |

**`B7W2`, provenance `b7-temoins-etape3.lean` :**

| Théorème joint | Module | Plan émis | Écart |
|---|---|---|---|
| `stored_right_delays_the_access_of_the_new_context` | WitRights | oui | — |
| `stored_right_does_not_follow_a_moved_owner` | WitRights | oui | — |
| `kept_origin_of_the_parameter_is_no_obstacle` | WitRights | oui | — |
| `derivative_of_the_parameter_kept_by_the_creator` | WitRights | oui | — |
| `kept_origin_over_carried_storage_blocks_the_termination` | WitRights | oui | — |
| `obstacle_held_by_a_third_context` | WitRights | oui | voir (d) |
| `capability_in_the_final_state_separates_the_cases` | WitRights | oui | — |
| `dependency_on_the_parameter_blocks_its_release_only` | WitRights | oui | — |
| `dependency_taken_by_a_third_context_blocks_the_release` | WitRights | oui | — |
| `explicit_order_with_a_witness_on_the_owner_only` | WitLaunch | oui | — |
| `borrow_of_the_source_that_exists_before_the_site` | WitLaunch | oui | — |
| `structural_reach_does_not_read_the_witness` | WitLaunch | oui | — |
| `observed_completion_does_not_give_the_release` | WitFrames | oui | voir (e) |
| `delegate_that_released_is_never_observed` | WitFrames | oui | voir (e) |
| `view_left_in_the_storage_of_the_creator` | WitFrames | oui | — |
| `dependency_left_in_the_storage_of_the_creator` | WitFrames | oui | — |
| `dependency_taken_by_identity_blocks_the_release_of_the_handle` | WitFrames | handle émis ; le C4 du contexte tiers est une requête `spawn` déclarée | — |
| `no_single_step_of_the_creator_breaks_the_access_of_the_new_context` | — | — | recherche bornée non redérivée ; rejouée en tâche 0 seulement |
| `runs_of_step_three_are_encapsulated_traces` | WitFrames, `encap` | — | voir (f) |

**Écarts.**

- **(a) `posted`.** Dans le plan émis, le créateur garde `dB` par réemprunt. La lecture du worker
  n'est acceptée qu'après le retrait de `dB′` et de `dB` (`postedRel`). Après le retrait de `dB′`
  seul, elle est refusée (23 pas). La pièce jointe ne relâchait qu'une autorité.
- **(b) `moved_environment`, quatrième cas.** Le plan émis s'arrête à l'acquisition de
  remplacement, la réservation `Observe` de `X`, et non au C5. Le refus intervient plus tôt, au
  noyau.
- **(c) Encapsulation des exécutions entre contextes.** `encap` établit l'`EncapsulatedTrace` du
  préfixe accepté de tout script. Les exécutions complètes sont affirmées une à une :
  - `movedOwner` et `movedByCall` dans leurs théorèmes ;
  - `posted`, `retained` (`sX`), `leftover` (`sLo`) et `gated` dans
    `runs_of_the_negatives_are_encapsulated_traces`.
- **(d) `obstacle_held_by_a_third_context`.** Le transfert par valeur de `H` est refusé dès sa
  réservation O1 dans le plan émis, et non à l'O4.
- **(e) `join` d'une tâche vivante.** Il rend `wait`, la non-activation, là où la pièce jointe
  rendait `false`. Dans `delegate_that_released_is_never_observed`, le `join` du délégué rend
  `wait`.
- **(f) `runs_of_step_three_are_encapsulated_traces`.** Couvert seulement par le théorème général
  `encap`. Les sept exécutions complètes ne sont pas affirmées ensemble. Plusieurs le sont dans
  leurs théorèmes : `storedC5` en 19 pas, `releasedDelegate` en 19 pas.

### 10.2 Recherches et sondes

- **Quatre recherches bornées.** Non redérivées. Elles ont été rejouées en tâche 0 sur
  `b7-temoins-etape3.lean`, et les sorties concordent avec l'annexe. Bornes :
  - `candidates` n'énumère pas `join` ;
  - les régions ont une leaf ;
  - `brokenBut` ne prolonge que les premiers pas qui gardent le prédicat.
- **Trois sondes.** Redérivées dans `WitControls` sur plans émis, avec des comptes décalés.

| Sonde | Attendu (pièce jointe) | Obtenu |
|---|---|---|
| 1, `release_of_the_parameter_under_a_kept_observation` | `(some (some observe), (6, false), (8, true))` | `cap` `Observe`, O3 refusé à 8, accepté à 10 si levée d'abord |
| 2, `release_of_the_handle_from_a_nested_frame` | `((10, true), some (some modify), (10, false), (12, true))` | 12 `done`, `cap 0 1` `Modify`, O3 refusé à 12, accepté à 14 après sortie |
| 3, `release_of_the_handle_under_an_observation_of_its_holder` | `((10, true), (10, false), (12, true))` | 12 `done`, refus à 12, accepté à 14 après l'O3 de l'observation |

### 10.3 Variantes de contrôle

- **C5 et holder transporté.** `holder_moved_with_its_owner`, obtenu.
  - Les deux ordres donnent 17 pas `done`, les deux ordres d'ancres sont vrais, et l'enfant a
    `cap` `Modify` sur `H`.
  - L'écriture par `dH` est acceptée (18).
  - R1-M passe.
  - Lancement à l'indice 10.
- **O4 et holder transporté.** Non construit.
- **`retained`.** `capabilities_of_retained` : `none` sur 3, `Modify` sur 4. Les deux résumés de
  F8.5 sont lus dans le tableau du §8.
- **Délégué.** Le préfixe réussi `releasedDelegate` est encapsulé. Son encapsulation ne tranche
  aucun ordre d'événements.

### 10.4 Attentes

Pour chaque attente, le plan ou contrôle et le verdict attendu sont dans la colonne « Ce qu'il
établit » de l'annexe 1 du brief. Les verdicts obtenus sont les conjonctions énoncées par les
théorèmes de mes modules, reproduites dans l'annexe A. Aucune comparaison mécanique, attente par
attente, n'a été faite. La lecture des énoncés donne les écarts (a) à (f) et le décalage des comptes
de pas.

## 11. Corpus

Niveaux du refus, selon B7.42–45 : formation, contrat, élaboration, noyau, discipline concurrente,
réalisation. « Non exercé » signifie qu'aucun énoncé de ce travail ne porte sur le cas.

**Vingt-trois cas CF-T.**

| Cas | Jumeau | Niveau | Résultat |
|---|---|---|---|
| CF-T18 | `unlock` légal | — | non exercé |
| CF-T21 | sources et paramètres sans recouvrement | noyau | `borrow_of_the_source_…` : l'accès `Modify` sur `H` avec `H` déplacé par valeur est refusé au composite |
| CF-T22 | ordre admissible | noyau et élaboration | `order_of_the_transfers_…`, `explicit_order_…` |
| CF-T23 | survie valide | noyau | `child_survives_…`, `creating_frame_does_not_exit_…` |
| CF-T24 | handoff ordonné | noyau seulement | `release_alone_gives_the_right_back` ; niveau événements ouvert |
| CF-T25 | join pertinent | noyau | `observed_completion_does_not_give_the_release` |
| CF-T26 | — | — | non exercé |
| CF-T27 | — | — | non exercé |
| CF-T31 | — | — | non exercé |
| CF-T32 | — | — | non exercé |
| CF-T33 | — | — | non exercé |
| CF-T34 | — | — | non exercé |
| CF-T35 | — | — | non exercé |
| CF-T36 | — | — | non exercé |
| CF-T38 | — | — | non exercé |
| CF-T40 | — | — | non exercé |
| CF-T41 | pool depuis la frame du buffer | noyau | worker hors ascendance : F9.1 |
| CF-T42 | — | — | non exercé |
| CF-T46 | attente non activable | noyau | `join` d'une cible vivante rend `wait` |
| CF-T49 | join ou obligation | noyau | `handle_keeps_the_loan_…`, `without_the_handle_…` |
| CF-T51 | — | — | non exercé |
| CF-T60 | — | — | non exercé |
| CF-T61 | — | — | non exercé |

**Compatibilité.** CF-T28, CF-T29 et CF-T30 ne sont pas exercés. Aucune sémantique de reprise
n'est introduite ; ces cas attendent EX-15.

**Contrastes du bloc B6.**

| Cas | Jumeau | Niveau | Résultat |
|---|---|---|---|
| B6-T15 | — | — | non exercé |
| B6-T61 | — | — | non exercé |
| B6-T64 | sources et paramètres sans recouvrement | noyau | comme CF-T21 |
| B6-T65 | — | — | non exercé |
| B6-T66 | — | — | non exercé |
| B6-T67 | — | — | non exercé |

**B7-T01 à B7-T60.**

| Cas | Jumeau | Niveau | Résultat |
|---|---|---|---|
| B7-T01 | admission sous réservations | — | non exercé |
| B7-T02 | provider indépendant | — | non exercé (F8.1 (iv) ouvert) |
| B7-T03 | véritable `Modify` source | — | non exercé séparément |
| B7-T04 | Yield après transferts | — | non exercé comme contraste ; la machine des phases place Yield après Transfer par construction |
| B7-T05 | environnement sans route | noyau | `moved_environment_…`, écart (b) |
| B7-T06 | — | — | non exercé |
| B7-T07 | — | — | non exercé |
| B7-T08 | — | — | non exercé |
| B7-T09 | — | — | non exercé |
| B7-T10 | — | — | non exercé |
| B7-T11 | ancre transmise | noyau seulement | l'ancrage par identité d'un tiers est accepté : `dependency_taken_by_a_third_context_…` ; P4 ouvert |
| B7-T12 | — | — | non exercé |
| B7-T13 | — | — | non exercé séparément |
| B7-T14 | — | — | non exercé |
| B7-T15 | — | — | non exercé |
| B7-T16 | exercice depuis la frame courante | noyau | deuxième sonde |
| B7-T17 | — | — | non exercé |
| B7-T18 | — | — | non exercé |
| B7-T19 | — | — | non exercé |
| B7-T20 | — | — | non exercé |
| B7-T21 | — | — | non exercé |
| B7-T22 | — | — | non exercé |
| B7-T23 | — | — | non exercé |
| B7-T24 | — | — | non exercé |
| B7-T25 | — | — | non exercé |
| B7-T26 | — | — | non exercé |
| B7-T27 | — | — | non exercé |
| B7-T28 | — | — | non exercé |
| B7-T29 | — | — | non exercé |
| B7-T30 | — | — | non exercé |
| B7-T31 | — | — | non exercé |
| B7-T32 | — | — | non exercé |
| B7-T33 | — | — | non exercé |
| B7-T34 | — | — | non exercé |
| B7-T35 | — | — | non exercé |
| B7-T36 | — | — | non exercé |
| B7-T37 | — | — | non exercé |
| B7-T38 | — | — | non exercé |
| B7-T39 | — | — | non exercé |
| B7-T40 | — | — | non exercé |
| B7-T41 | — | — | non exercé |
| B7-T42 | — | — | non exercé |
| B7-T43 | — | — | non exercé |
| B7-T44 | — | — | non exercé |
| B7-T45 | — | — | non exercé |
| B7-T46 | — | — | non exercé |
| B7-T47 | — | — | non exercé |
| B7-T48 | — | — | non exercé |
| B7-T49 | publication indépendante | réalisation | encapsulation seulement ; événements ouverts |
| B7-T50 | — | réalisation | non exercé ; `ungated` au noyau seulement |
| B7-T51 | restitution de chaque dérivée | noyau | `kept_origin_of_the_parameter_is_no_obstacle` |
| B7-T52 | — | — | non exercé |
| B7-T53 | — | — | non exercé |
| B7-T54 | — | — | non exercé |
| B7-T55 | — | — | non exercé |
| B7-T56 | trajectoire B7.31 sans second lancement | noyau | `movedOwner`, `movedByCall` (F9.1) |
| B7-T57 | cas direct interdit | noyau | `posted` et `access_to_a_local_is_not_stored_above_its_frame` |
| B7-T58 | — | — | non exercé |
| B7-T59 | — | — | non exercé |
| B7-T60 | — | — | non exercé |

**B7-T61 à B7-T86.**

| Cas | Jumeau | Niveau | Résultat |
|---|---|---|---|
| B7-T61 | B7-T62 | noyau `ok` ; discipline : refus | `moved_by_call_is_refused_by_r1m` |
| B7-T62 | — | discipline | partiel : R1-M passe après l'O3 du worker (`moved_by_call_is_refused_by_r1m`), sans restitution observée par `join` |
| B7-T63 | — | noyau `ok` ; discipline : refus | `owner_is_moved_while_…` et R1-M sur `sX` |
| B7-T64 | — | noyau : `terminate` refusé | `owner_is_moved_while_…` |
| B7-T65 | B7-T66 | élaboration | le plan émis ne crée pas de témoin distinct ; l'élaborateur retiré oui (`gated`) |
| B7-T66 | — | accepté | `without_a_separate_witness_…` |
| B7-T67 | ordre inverse | noyau, second transfert refusé | `order_of_the_transfers_…` |
| B7-T68 | B7-T69 | noyau : refus | `handle_keeps_the_loan_…` |
| B7-T69 | — | accepté | partiel : écriture après l'O3 de `d0` par le créateur ; pas de terminator `join(end self)` |
| B7-T70 | — | — | non exercé |
| B7-T71 | — | — | non exercé |
| B7-T72 | B7-T73 | noyau `ok` ; discipline : R1-A.1 faux | `stored_right_delays_…` |
| B7-T73 | — | accepté, R1-A.1 vrai | `stored_right_delays_…` (O3 d'abord) |
| B7-T74 | — | — | non exercé séparément |
| B7-T75 | — | accepté | `kept_origin_of_the_parameter_is_no_obstacle` |
| B7-T76 | B7-T77 | noyau : O3 refusé | `observed_completion_…` |
| B7-T77 | — | accepté | `observed_completion_…`, après terminaison du délégué et les deux observations |
| B7-T78 | B7-T79 | noyau `ok` | `derivative_of_the_parameter_…`, `capability_in_the_final_state_…` ; R1-A.1 lu par `cap` |
| B7-T79 | — | — | partiel : accès après l'O3 du créateur, mais après la cession |
| B7-T80 | — | noyau : O3 refusé | `dependency_on_the_parameter_…` ; R1-A.2 ouvert |
| B7-T81 | — | noyau `ok` | `dependency_taken_by_a_third_context_…` ; P4 ouvert |
| B7-T82 | — | noyau `ok` ; discipline : refus | `kept_origin_over_carried_…`, R1-M sur `sC` |
| B7-T83 | B7-T84 | noyau : O3 refusé | `view_left_…` ; H2 ouvert |
| B7-T84 | — | — | non exercé |
| B7-T85 | — | noyau `ok` | `delegate_that_released_…` ; H1 ouvert |
| B7-T86 | — | noyau `ok` | `dependency_taken_by_identity_…` ; H3 ouvert |

**Cas nouveaux.**

| Cas | Jumeau | Niveau | Résultat |
|---|---|---|---|
| `posted` après `R 1 release 7` | — | discipline | `r1mTransfers` passe, `KeptOver` refuse |
| `holder_moved_with_its_owner` | — | discipline : passe | R1-M accepte le transport du holder avec son propriétaire |
| `capabilities_of_retained` | — | noyau | capacités de l'enfant |
| `launch_items` | — | élaboration | indices de lancement dans les plans émis |

## 12. Raccordements aux blocs antérieurs

Théorèmes de la base employés directement par les preuves de B7. Liste obtenue par un script hors
dépôt, qui lit les constantes de la valeur de chaque théorème `B7` dans l'environnement de `H7`.
Les 51 énoncés élaborés et leurs axiomes sont à l'annexe B : 41 `[propext, Quot.sound]`,
8 `[propext]` et 2 sans axiome. Aucun n'emploie `Classical.choice`.

| Théorème de la base | Module | Employé par |
|---|---|---|
| `EncapsulatedTrace.snoc` | `ConcurrencyModel.LossMarker` | `cap_stable` |
| `local_loss` | `ConcurrencyModel.LocalLoss` | `cap_stable` |
| `lrun_kInvCA` | `ConcurrencyModel.SequentialConservativity` | `frame_history_run` |
| `init_inv` | `ConcurrencyModel.Reachable` | `frame_history_run` |
| `FramesC.nodup` | `ConcurrencyModel.State` | `frame_history_run` et deux autres |
| `spawnVal_initial_parent` | `ConcurrencyModel.FrameAncestry` | `entry_exercisable` |
| `spawn_initial_parent` | `ConcurrencyModel.FrameAncestry` | `entry_exercisable4` |
| `opStepC_stk`, `getLast?_tail`, `transfersEff_C`, `spawnCreate.eq_1` | `ConcurrencyModel.FrameAncestry` | `lstep_initial`, `opStepC_initial` |
| `exitEffC_pop`, `termEffC_pop`, `termEffC_not_live`, `ReparentAux.Pop.stk`, `ReparentAux.parC_of_mem` | `ConcurrencyModel.Ancestry` | `opStepC_initial`, `lstep_initial`, `chain_from_stack` |
| `PreservationAux.enter_stk`, `PreservationAux.spawn_stk` | `ConcurrencyModel.Preservation` | `opStepC_initial`, `lstep_initial` |
| `issueStepC_ok`, `newArenaStepC_ok`, `resetStepC_ok` | `ConcurrencyModel.Library` | `lstep_initial` |
| `cas_ok_cases`, `writeSharedC_ok_kernel` | `ConcurrencyModel.Atomic` | `lstep_initial` |
| `SpawnValPre.*` (onze projections) | `ConcurrencyModel.SpawnValue` | `phases_iff` |
| `allows_present`, `cap_present` | `ConcurrencyModel.Capability` | `cap_covered`, `reached_of_capAttr` |
| `eff_present` | `ConcurrencyModel.LocalLoss` | `afp_of_effective` |
| `SC.view_top` | `ConcurrencyModel.State` | `exercisable_of_capAttr` |
| `frameStatics_ok` | `ConcurrencyModel.WitnessFrames` | `stability_after_reborrowed` |
| `kernelStep?_sound` | `ControlFlow.RefExecutor` | `step7_sound` |
| `Access.mem_chain`, `Access.chain_lt` | `MemoryModel.Access.Lemmas` | `chain_from_stack` |
| `Access.Guarded.ok_iff` | `MemoryModel.Access.Lemmas` | `step7_complete`, `opStepC_initial` |
| `Access.kiter_bound`, `kiter_fix`, `any_congr'`, `lt_of_getElem?` | `MemoryModel.Access.Basic` | `reached_iff`, `reachR_rule`, `lt_of_live`, `cap_in_reachLeaves` |

**Correspondances construites.**

- `step7_sound` et `step7_complete` : `step7` est exactement le pas `LStep` de la base pour toute
  requête distribuée, registres conservés.
- `phases_iff` et `phases4_iff` : la machine privée des phases équivaut à `SpawnValPre` et
  `spawnValEff`, et à `SpawnPre` et `spawnEff` pour C4.
- `encapsulated_of_runS` : toute exécution du lanceur est une `EncapsulatedTrace` de la base.

**Ce qui ne se raccorde pas.**

- Les plans de B4 (`B4.Plan`) sont réutilisés pour leurs opérations (`KOp`, `KMode`). La
  correspondance de l'élaborateur B7 avec les plans élaborés de B4, B5 et B6 (B4.4, B5.5, B6.3)
  n'est pas établie.
- Les objets de B1 (`V`, `StoredInv`) ne sont pas employés (F8.7).

## 13. Énoncés retirés, révisés ou affaiblis

- **`elabRetired` (`Wit.elabRetired`).** Élaborateur à un témoin par source, posé à côté et déclaré
  incorrect dans sa docstring. Il ne sert qu'à obtenir `gated` et
  `one_witness_per_source_makes_the_order_indifferent`.
- **`creator_keeps_a_right_over_storage_owned_by_the_new_context`.** Révisé en `bcb71065`. La
  version de `bba8b03c` lisait R1-M sur `take 10`, après le lancement. La version finale lit
  `take 9`, l'état juste avant le lancement, ajoute un jumeau sans l'autorité gardée (R1-M vrai) et
  `launch_items` fixe les indices de lancement.
- **`posted`.** La lecture du worker exige le retrait de `dB′` et de `dB`, et non d'une seule
  autorité (écart (a), §10). Le verdict R1-M a été ajouté en `7d3d84bb`.
- **`moved_environment_exposes_the_origin_of_a_parameter`, quatrième cas.** Arrêt à la réservation
  de remplacement, plus tôt que dans la pièce jointe (écart (b)).
- **Constructeur `Mark.admit`.** Renommé `Mark.admission` (`3b99cb90`). Aucun énoncé n'est modifié.

Aucun énoncé de la base n'a été modifié. Aucun théorème n'a été affaibli pour obtenir une preuve.

## 14. Constats

**Sur les spécifications gelées.** Aucun constat établi par ce travail.

**Constats qui bloquent une règle de la conception.** Aucun. Aucune obligation n'est réfutée et
aucune prémisse nécessaire imprévue n'a été rencontrée.

**Limites non bloquantes.**

- `r2` sur-approxime pour un holder de place inconnue ou à footprint vide (DL3). Aucun exercice
  n'en est déduit.
- `R1A1At` est un test d'état, non l'analyse statique R1-A.1 (DL11).
- La lecture « identité > w0 » de `H-FrameHistory` (DL12) attend le lien historique.
- Les comptes de pas des plans émis diffèrent de ceux des pièces jointes. Les verdicts concordent,
  aux écarts du §10 près.
- Le `join` d'une tâche vivante rend `wait`. C'est conforme à B7.42–45 (« ne pas traduire
  mécaniquement `false` par `reject` »), mais le verdict diffère de celui des pièces jointes.
- Alternative de conception rencontrée : dans `posted`, le plan émis laisse au créateur un
  réemprunt `dB`. Le jumeau de la conception suppose un seul retrait. R1-M n'a été évalué que sur
  le plan émis, où il refuse, et non sur la séquence de la pièce jointe.

## 15. Ce que le travail n'établit pas

- **Événements.** Aucune réalisation à plusieurs événements par pas, et donc aucun résultat sur
  `hb`, `FirstCompatible` ni `HandoffOrdered` (F10.1–F10.5).
- **Contrôles non posés.** Aucun contrôle P4, R1-A.2 ou H1–H5 (F8.4, F9.6). Aucun lemme de route
  ni `H-HeadLink` (F9.3, F9.4).
- **Admission et échecs.** Aucune admission, aucun préfixe d'échec ou d'annulation, aucun
  rollback (F8.6, F8.8, F11.x).
- **Correspondances.** Aucune correspondance universelle entre la projection de plan et l'état
  final (F8.2 (iii)), ni entre la fermeture R1-M et la propriété réelle (F8.5 (i)).
- **Recherches bornées.** Elles n'ont pas été redérivées dans les modules.

**Lignes de B7.41.** Le texte et les colonnes hérités sont inchangés. Contribution de ce travail :

| Ligne | Contribution |
|---|---|
| B1-R06–08 | aucune |
| B2-R07 | aucune. `cap_covered` relie `cap` à la portée par les holders, sans ancre réelle |
| B3.12.1 | aucune contribution universelle ; les témoins exercent au noyau des préfixes avec interférence |
| B4.9–11 | aucune |
| B5.11 | `abortPlan_spec` (forme du plan d'abandon) seulement |
| B6.15–18 | aucune |

Les statuts hérités restent inchangés : bloc B5, 6 `proved` et 12 `partial` ; bloc B6, 6 `proved`
et 24 `partial`. Aucune promotion implicite, aucune réouverture sous D15.

**Familles F8 à F11.**

- F8 : 5 `partial` et 3 `open`.
- F9 : 1 `proved`, 3 `partial` et 2 `open`.
- F10 : 1 `partial` et 4 `open`.
- F11 : 1 `partial` et 4 `open`.

**`OB-C24`.** Non traité par ce travail.

### Contrôles non réalisés

- Les quatre recherches bornées de `B7W2` ne sont pas redérivées dans mes modules. Elles sont
  seulement rejouées en tâche 0 sur la pièce jointe.
- Le correctif est appliqué par un index temporaire sur l'arbre de `S`, pas sur une extraction
  propre. L'arbre patché n'a pas été construit.
- Le build de `H7` est incrémental, depuis l'état construit de la branche. Aucun build depuis un
  `.lake` vide n'a été fait sur `H7`.
- Les fermetures de constantes portent sur les trois constantes de la couche pure et sur
  27 théorèmes représentatifs, pas sur les 123.
- Les axiomes des trois théorèmes privés viennent de `collectAxioms` dans la sortie du
  comparateur, pas de `#print axioms`.
- Ne sont pas relancés après la première exécution : le build de `T7`, la comparaison initiale,
  les rejeux de `B7W1` et `B7W2`, les sondes, et la lecture d'E1169 et A865 (§1).
- Aucune comparaison mécanique, attente par attente, des verdicts de l'annexe 1 du brief avec les
  énoncés de mes modules (§10.4).
- R1-M n'est évalué que sur les plans émis, jamais sur les séquences des pièces jointes.

## Annexe A — énoncés élaborés

Sortie de `#check @<nom>` pour chaque définition, structure, inductif et théorème public écrit. Elle est élaborée sur `H7` par `lake env lean` depuis `formal/`, dans un fichier hors dépôt.

Les instances et les trois théorèmes privés ne sont pas nommables depuis un autre fichier : leur en-tête est repris de la source, jusqu'au début de la preuve. Les variables de section (`ks`, ses trois instances de décidabilité, `L`, `pm`) apparaissent comme paramètres.

### `Ern.ControlFlow.B7.Plan`

```lean
Ern.ControlFlow.B7.NS : Type
Ern.ControlFlow.B7.Ref : Type
Ern.ControlFlow.B7.Ref.ns : Ern.ControlFlow.B7.Ref → Ern.ControlFlow.B7.NS
Ern.ControlFlow.B7.Ref.shift : Nat → Ern.ControlFlow.B7.Ref → Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.Made : Type
Ern.ControlFlow.B7.Made.get : Ern.ControlFlow.B7.Made → Ern.ControlFlow.B7.NS → List Nat
Ern.ControlFlow.B7.Tbl : Type
Ern.ControlFlow.B7.Ref.res : Ern.ControlFlow.B7.Tbl → Ern.ControlFlow.B7.Ref → Option Nat
@Ern.ControlFlow.B7.Ref.res_made : ∀ {t : Ern.ControlFlow.B7.Tbl} {ns : Ern.ControlFlow.B7.NS} {k i n : Nat},
  Ern.ControlFlow.B7.Ref.res t (Ern.ControlFlow.B7.Ref.made ns k i) = some n →
    ∃ m, t[k]? = some m ∧ (m.get ns)[i]? = some n
@Ern.ControlFlow.B7.Ref.res_beyond : ∀ {t : Ern.ControlFlow.B7.Tbl} {ns : Ern.ControlFlow.B7.NS} {k i : Nat},
  List.length t ≤ k → Ern.ControlFlow.B7.Ref.res t (Ern.ControlFlow.B7.Ref.made ns k i) = none
Ern.ControlFlow.B7.Req : Type → Type
@Ern.ControlFlow.B7.kinst : {α : Type} →
  (α → Option Nat) → Ern.ControlFlow.B4.KOp α → Option (Ern.ControlFlow.B4.KOp Nat)
@Ern.ControlFlow.B7.Req.inst : {α : Type} →
  (α → Option Nat) → Ern.ControlFlow.B7.Req α → Option (Ern.ControlFlow.B7.Req Nat)
Ern.ControlFlow.B7.Req.shift : Nat →
  Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref → Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.Pos : Type
Ern.ControlFlow.B7.Pos.reserves : Ern.ControlFlow.B7.Pos → Bool
Ern.ControlFlow.B7.Pos.withdraws : Ern.ControlFlow.B7.Pos → Bool
Ern.ControlFlow.B7.Pos.byValue : Ern.ControlFlow.B7.Pos → Bool
Ern.ControlFlow.B7.Operand : Type
Ern.ControlFlow.B7.SPlace : Type
Ern.ControlFlow.B7.SAuth : Type
Ern.ControlFlow.B7.Env : Type
Ern.ControlFlow.B7.Site : Type
Ern.ControlFlow.B7.Site.ops : Ern.ControlFlow.B7.Site → List Ern.ControlFlow.B7.Operand
Ern.ControlFlow.B7.Env.leavesOf : Ern.ControlFlow.B7.Env → Ern.ControlFlow.B7.Ref → List Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.Env.subOf : Ern.ControlFlow.B7.Env → Ern.ControlFlow.B7.Ref → List Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.fires : Ern.ControlFlow.B7.Env →
  List Ern.ControlFlow.B7.Ref → List Ern.ControlFlow.B7.Ref → Ern.ControlFlow.B7.SAuth → Bool
Ern.ControlFlow.B7.close : Ern.ControlFlow.B7.Env →
  List Ern.ControlFlow.B7.Ref →
    Nat → List Ern.ControlFlow.B7.Ref → List Ern.ControlFlow.B7.SAuth → List Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.moved : Ern.ControlFlow.B7.Env → List Ern.ControlFlow.B7.Ref → List Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.r2 : Ern.ControlFlow.B7.Env →
  List Ern.ControlFlow.B7.Ref → List Ern.ControlFlow.B7.Ref → List Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.reached : Ern.ControlFlow.B7.Env →
  List Ern.ControlFlow.B7.Ref → List Ern.ControlFlow.B7.Ref → Ern.ControlFlow.B7.Ref → Bool
Ern.ControlFlow.B7.End7 : Type
Ern.ControlFlow.B7.RKey : Type
Ern.ControlFlow.B7.Role : Type
Ern.ControlFlow.B7.Mark : Type
Ern.ControlFlow.B7.Item : Type
Ern.ControlFlow.B7.Plan : Type
Ern.ControlFlow.B7.Operand.blen : Ern.ControlFlow.B7.Operand → Nat
Ern.ControlFlow.B7.evalItems : Ern.ControlFlow.B7.Site →
  Nat → Nat → Ern.ControlFlow.B7.Operand → List Ern.ControlFlow.B7.Item
Ern.ControlFlow.B7.Site.start : Ern.ControlFlow.B7.Site → Nat → Nat
Ern.ControlFlow.B7.Site.resRef : Ern.ControlFlow.B7.Site → Nat → Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.evalAll : Ern.ControlFlow.B7.Site →
  Nat → Nat → List Ern.ControlFlow.B7.Operand → List Ern.ControlFlow.B7.Item
Ern.ControlFlow.B7.Site.occs : Ern.ControlFlow.B7.Site → List (Nat × Ern.ControlFlow.B7.Operand)
Ern.ControlFlow.B7.withdrawals : Ern.ControlFlow.B7.Site → List Ern.ControlFlow.B7.Item
Ern.ControlFlow.B7.Site.pairs : Ern.ControlFlow.B7.Site → List (Ern.ControlFlow.B7.Ref × Nat)
Ern.ControlFlow.B7.Site.vsrcs : Ern.ControlFlow.B7.Site → List Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.Site.seedLeaves : Ern.ControlFlow.B7.Site → List Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.Site.reaches : Ern.ControlFlow.B7.Site → Ern.ControlFlow.B7.Ref → Bool
Ern.ControlFlow.B7.acqItems : Ern.ControlFlow.B7.Site → Nat → Ern.ControlFlow.B7.Operand → List Ern.ControlFlow.B7.Item
Ern.ControlFlow.B7.acquisitions : Ern.ControlFlow.B7.Site → List Ern.ControlFlow.B7.Item
Ern.ControlFlow.B7.prelude : Ern.ControlFlow.B7.Site → List Ern.ControlFlow.B7.Item
Ern.ControlFlow.B7.Site.acqIndex : Ern.ControlFlow.B7.Site → Nat → Option Nat
Ern.ControlFlow.B7.Site.param : Ern.ControlFlow.B7.Site →
  Nat → Ern.ControlFlow.B7.Operand → Option Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.launchItem : Ern.ControlFlow.B7.Site → Ern.ControlFlow.B7.Item
Ern.ControlFlow.B7.witnessEnds : Ern.ControlFlow.B7.Site → List Ern.ControlFlow.B7.Item
Ern.ControlFlow.B7.elabSite : Ern.ControlFlow.B7.Site → Ern.ControlFlow.B7.Plan
Ern.ControlFlow.B7.abortPlan : Ern.ControlFlow.B7.Site → Nat → Ern.ControlFlow.B7.Plan
```

### `Ern.ControlFlow.B7.PlanFacts`

```lean
Ern.ControlFlow.B7.Closed : Ern.ControlFlow.B7.Env →
  List Ern.ControlFlow.B7.Ref → List Ern.ControlFlow.B7.SAuth → List Ern.ControlFlow.B7.Ref → Prop
@Ern.ControlFlow.B7.fires_mono : ∀ {e : Ern.ControlFlow.B7.Env} {mv L C : List Ern.ControlFlow.B7.Ref}
  {a : Ern.ControlFlow.B7.SAuth},
  (∀ (x : Ern.ControlFlow.B7.Ref), x ∈ L → x ∈ C) →
    Ern.ControlFlow.B7.fires e mv L a = true → Ern.ControlFlow.B7.fires e mv C a = true
Ern.ControlFlow.B7.r2_spec : ∀ (e : Ern.ControlFlow.B7.Env) (L0 srcs : List Ern.ControlFlow.B7.Ref),
  (∀ (x : Ern.ControlFlow.B7.Ref), x ∈ L0 → x ∈ Ern.ControlFlow.B7.r2 e L0 srcs) ∧
    Ern.ControlFlow.B7.Closed e (Ern.ControlFlow.B7.moved e srcs) e.auths (Ern.ControlFlow.B7.r2 e L0 srcs) ∧
      ∀ (C : List Ern.ControlFlow.B7.Ref),
        (∀ (x : Ern.ControlFlow.B7.Ref), x ∈ L0 → x ∈ C) →
          Ern.ControlFlow.B7.Closed e (Ern.ControlFlow.B7.moved e srcs) e.auths C →
            ∀ (x : Ern.ControlFlow.B7.Ref), x ∈ Ern.ControlFlow.B7.r2 e L0 srcs → x ∈ C
@Ern.ControlFlow.B7.r2_ext : ∀ {e e' : Ern.ControlFlow.B7.Env} {L0 srcs srcs' : List Ern.ControlFlow.B7.Ref},
  (∀ (C : List Ern.ControlFlow.B7.Ref),
      Ern.ControlFlow.B7.Closed e (Ern.ControlFlow.B7.moved e srcs) e.auths C ↔
        Ern.ControlFlow.B7.Closed e' (Ern.ControlFlow.B7.moved e' srcs') e'.auths C) →
    ∀ (x : Ern.ControlFlow.B7.Ref), x ∈ Ern.ControlFlow.B7.r2 e L0 srcs ↔ x ∈ Ern.ControlFlow.B7.r2 e' L0 srcs'
Ern.ControlFlow.B7.leavesOf_auths : ∀ (e : Ern.ControlFlow.B7.Env) (as : List Ern.ControlFlow.B7.SAuth)
  (p : Ern.ControlFlow.B7.Ref), { places := e.places, auths := as }.leavesOf p = e.leavesOf p
Ern.ControlFlow.B7.r2_witness : ∀ (e : Ern.ControlFlow.B7.Env) (w : Ern.ControlFlow.B7.SAuth),
  w.holder = none →
    ∀ (L0 srcs : List Ern.ControlFlow.B7.Ref) (x : Ern.ControlFlow.B7.Ref),
      x ∈ Ern.ControlFlow.B7.r2 { places := e.places, auths := e.auths ++ [w] } L0 srcs ↔
        x ∈ Ern.ControlFlow.B7.r2 e L0 srcs
@Ern.ControlFlow.B7.mem_evalAll : ∀ {s : Ern.ControlFlow.B7.Site} {it : Ern.ControlFlow.B7.Item} {n i : Nat}
  {os : List Ern.ControlFlow.B7.Operand},
  it ∈ Ern.ControlFlow.B7.evalAll s n i os → ∃ j o m, os[j]? = some o ∧ it ∈ Ern.ControlFlow.B7.evalItems s m (i + j) o
@Ern.ControlFlow.B7.evalItems_roles : ∀ {s : Ern.ControlFlow.B7.Site} {m i : Nat} {o : Ern.ControlFlow.B7.Operand}
  {r : Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref} {roles : List Ern.ControlFlow.B7.Role},
  Ern.ControlFlow.B7.Item.step r roles ∈ Ern.ControlFlow.B7.evalItems s m i o →
    o.pos = Ern.ControlFlow.B7.Pos.nested ∧ roles = [Ern.ControlFlow.B7.Role.produce i] ∨
      o.pos.reserves = true ∧
        r = Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.derive o.prov o.fp Ern.ControlFlow.B4.KMode.observe) ∧
          roles = [Ern.ControlFlow.B7.Role.reserve { proto := s.proto, act := s.act, occ := i }]
@Ern.ControlFlow.B7.mem_occs : ∀ {s : Ern.ControlFlow.B7.Site} {i : Nat} {o : Ern.ControlFlow.B7.Operand},
  (i, o) ∈ s.occs → s.ops[i]? = some o
@Ern.ControlFlow.B7.withdrawals_roles : ∀ {s : Ern.ControlFlow.B7.Site}
  {r : Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref} {roles : List Ern.ControlFlow.B7.Role},
  Ern.ControlFlow.B7.Item.step r roles ∈ Ern.ControlFlow.B7.withdrawals s →
    ∃ i o,
      s.ops[i]? = some o ∧
        o.pos.withdraws = true ∧
          r = Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.release (s.resRef i)) ∧
            roles =
              [Ern.ControlFlow.B7.Role.finish { proto := s.proto, act := s.act, occ := i }
                  Ern.ControlFlow.B7.End7.replace]
@Ern.ControlFlow.B7.acquisitions_roles : ∀ {s : Ern.ControlFlow.B7.Site}
  {r : Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref} {roles : List Ern.ControlFlow.B7.Role},
  Ern.ControlFlow.B7.Item.step r roles ∈ Ern.ControlFlow.B7.acquisitions s →
    ∃ i o,
      s.ops[i]? = some o ∧
        r = Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.derive o.prov o.fp Ern.ControlFlow.B4.KMode.modify) ∧
          (o.pos = Ern.ControlFlow.B7.Pos.modifyAccess ∧
              roles = [Ern.ControlFlow.B7.Role.replacement { proto := s.proto, act := s.act, occ := i }] ∨
            o.pos = Ern.ControlFlow.B7.Pos.moveValue ∧
              s.reaches o.place = false ∧
                roles = [Ern.ControlFlow.B7.Role.witness { proto := s.proto, act := s.act, occ := i }])
@Ern.ControlFlow.B7.launch_roles : ∀ {s : Ern.ControlFlow.B7.Site} {r : Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref}
  {roles : List Ern.ControlFlow.B7.Role},
  Ern.ControlFlow.B7.Item.step r roles = Ern.ControlFlow.B7.launchItem s →
    roles =
      Ern.ControlFlow.B7.Role.launch ::
        List.filterMap
          (fun x =>
            match x with
            | (i, o) =>
              if (o.pos == Ern.ControlFlow.B7.Pos.observeAccess) = true then
                some
                  (Ern.ControlFlow.B7.Role.finish { proto := s.proto, act := s.act, occ := i }
                    Ern.ControlFlow.B7.End7.yield)
              else none)
          s.occs
@Ern.ControlFlow.B7.witnessEnds_roles : ∀ {s : Ern.ControlFlow.B7.Site}
  {r : Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref} {roles : List Ern.ControlFlow.B7.Role},
  Ern.ControlFlow.B7.Item.step r roles ∈ Ern.ControlFlow.B7.witnessEnds s →
    ∃ i k,
      r =
          Ern.ControlFlow.B7.Req.k
            (Ern.ControlFlow.B4.KOp.release (Ern.ControlFlow.B7.Ref.made Ern.ControlFlow.B7.NS.auth k 0)) ∧
        roles = [Ern.ControlFlow.B7.Role.witnessEnd { proto := s.proto, act := s.act, occ := i }]
@Ern.ControlFlow.B7.mem_elabSite : ∀ {s : Ern.ControlFlow.B7.Site} {it : Ern.ControlFlow.B7.Item},
  it ∈ Ern.ControlFlow.B7.elabSite s →
    it ∈ Ern.ControlFlow.B7.evalAll s 0 0 s.ops ∨
      it = Ern.ControlFlow.B7.Item.mark Ern.ControlFlow.B7.Mark.admission ∨
        it = Ern.ControlFlow.B7.Item.mark Ern.ControlFlow.B7.Mark.commitBegin ∨
          it ∈ Ern.ControlFlow.B7.withdrawals s ∨
            it ∈ Ern.ControlFlow.B7.acquisitions s ∨
              it = Ern.ControlFlow.B7.launchItem s ∨ it ∈ Ern.ControlFlow.B7.witnessEnds s
Ern.ControlFlow.B7.elab_reserve : ∀ (s : Ern.ControlFlow.B7.Site) {r : Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref}
  {roles : List Ern.ControlFlow.B7.Role} {k : Ern.ControlFlow.B7.RKey},
  Ern.ControlFlow.B7.Item.step r roles ∈ Ern.ControlFlow.B7.elabSite s →
    Ern.ControlFlow.B7.Role.reserve k ∈ roles →
      ∃ o,
        s.ops[k.occ]? = some o ∧
          o.pos.reserves = true ∧
            r = Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.derive o.prov o.fp Ern.ControlFlow.B4.KMode.observe) ∧
              k = { proto := s.proto, act := s.act, occ := k.occ }
Ern.ControlFlow.B7.elab_finish : ∀ (s : Ern.ControlFlow.B7.Site) {r : Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref}
  {roles : List Ern.ControlFlow.B7.Role} {k : Ern.ControlFlow.B7.RKey} {e : Ern.ControlFlow.B7.End7},
  Ern.ControlFlow.B7.Item.step r roles ∈ Ern.ControlFlow.B7.elabSite s →
    Ern.ControlFlow.B7.Role.finish k e ∈ roles →
      ∃ o,
        s.ops[k.occ]? = some o ∧
          k = { proto := s.proto, act := s.act, occ := k.occ } ∧
            (e = Ern.ControlFlow.B7.End7.replace ∧
                o.pos.withdraws = true ∧
                  r = Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.release (s.resRef k.occ)) ∨
              e = Ern.ControlFlow.B7.End7.yield ∧ o.pos = Ern.ControlFlow.B7.Pos.observeAccess)
Ern.ControlFlow.B7.elab_commit : ∀ (s : Ern.ControlFlow.B7.Site),
  (Ern.ControlFlow.B7.elabSite s)[(Ern.ControlFlow.B7.evalAll s 0 0 s.ops).length]? =
      some (Ern.ControlFlow.B7.Item.mark Ern.ControlFlow.B7.Mark.admission) ∧
    (Ern.ControlFlow.B7.elabSite s)[(Ern.ControlFlow.B7.evalAll s 0 0 s.ops).length + 1]? =
      some (Ern.ControlFlow.B7.Item.mark Ern.ControlFlow.B7.Mark.commitBegin)
Ern.ControlFlow.B7.elab_launch : ∀ (s : Ern.ControlFlow.B7.Site),
  Ern.ControlFlow.B7.launchItem s ∈ Ern.ControlFlow.B7.elabSite s ∧
    ∃ ps roles,
      Ern.ControlFlow.B7.launchItem s =
        Ern.ControlFlow.B7.Item.step
          (if s.pairs.isEmpty = true then Ern.ControlFlow.B7.Req.spawn ps s.locals
          else Ern.ControlFlow.B7.Req.spawnVal ps s.locals s.pairs)
          roles
Ern.ControlFlow.B7.elab_witness : ∀ (s : Ern.ControlFlow.B7.Site) (i : Nat),
  (∃ r roles,
      Ern.ControlFlow.B7.Item.step r roles ∈ Ern.ControlFlow.B7.elabSite s ∧
        Ern.ControlFlow.B7.Role.witness { proto := s.proto, act := s.act, occ := i } ∈ roles) ↔
    ∃ o, s.ops[i]? = some o ∧ o.pos = Ern.ControlFlow.B7.Pos.moveValue ∧ s.reaches o.place = false
Ern.ControlFlow.B7.abortPlan_spec : ∀ (s : Ern.ControlFlow.B7.Site) (j : Nat),
  Ern.ControlFlow.B7.abortPlan s j =
      (List.map
          (fun x =>
            match x with
            | (i, snd) =>
              Ern.ControlFlow.B7.Item.step (Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.release (s.resRef i)))
                [Ern.ControlFlow.B7.Role.finish { proto := s.proto, act := s.act, occ := i }
                    Ern.ControlFlow.B7.End7.withdraw])
          (List.filter
            (fun x =>
              match x with
              | (i, o) => o.pos.reserves && decide (s.start i < j))
            s.occs)).reverse ∧
    ∀ (it : Ern.ControlFlow.B7.Item),
      it ∈ Ern.ControlFlow.B7.abortPlan s j →
        ∃ i o,
          s.ops[i]? = some o ∧
            o.pos.reserves = true ∧
              s.start i < j ∧
                it =
                  Ern.ControlFlow.B7.Item.step (Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.release (s.resRef i)))
                    [Ern.ControlFlow.B7.Role.finish { proto := s.proto, act := s.act, occ := i }
                        Ern.ControlFlow.B7.End7.withdraw]
```

En-têtes de source (instances, théorèmes privés) :

```lean
private theorem close_closed (e : Env) (mv : List Ref) (as : List SAuth) :
    ∀ (n : Nat) (L : List Ref) (pend : List SAuth), pend.length < n →
      (∀ a ∈ as, a ∈ pend ∨ ∀ x ∈ a.fp, x ∈ L) → Closed e mv as (close e mv n L pend)
private theorem close_seeds (e : Env) (mv : List Ref) :
    ∀ (n : Nat) (L : List Ref) (pend : List SAuth), ∀ x ∈ L, x ∈ close e mv n L pend
private theorem close_least (e : Env) (mv : List Ref) (as : List SAuth) (C : List Ref)
    (hC : Closed e mv as C) :
    ∀ (n : Nat) (L : List Ref) (pend : List SAuth), (∀ a ∈ pend, a ∈ as) → (∀ x ∈ L, x ∈ C) →
      ∀ x ∈ close e mv n L pend, x ∈ C
```

### `Ern.ControlFlow.B7.Phases`

```lean
Ern.ControlFlow.B7.CreateCheck : Type
Ern.ControlFlow.B7.TransferCheck : Type
Ern.ControlFlow.B7.FinalCheck : Type
Ern.ControlFlow.B7.PhaseFail : Type
@Ern.ControlFlow.B7.chk : {ε : Type} → (p : Prop) → [Decidable p] → ε → Except ε Unit
Ern.ControlFlow.B7.createPhase : Ern.ConcurrencyModel.SC →
  Nat →
    List Nat →
      Ern.MemoryModel.Access.LocalShape → List (Nat × Nat) → Except Ern.ControlFlow.B7.PhaseFail Ern.ConcurrencyModel.SC
Ern.ControlFlow.B7.startChecks : (k : Ern.MemoryModel.Access.K) →
  [DecidablePred k.Pinned] → Ern.ConcurrencyModel.SC → Nat → Nat → Nat → Nat → Except Ern.ControlFlow.B7.PhaseFail Unit
Ern.ControlFlow.B7.transferPhase : (k : Ern.MemoryModel.Access.K) →
  [DecidablePred k.Pinned] →
    Nat → Nat → Ern.ConcurrencyModel.SC → List (Nat × Nat) → Except Ern.ControlFlow.B7.PhaseFail Ern.ConcurrencyModel.SC
Ern.ControlFlow.B7.SelfLockFree : Ern.MemoryModel.Access.S3 → Ern.ConcurrencyModel.SC → Nat → Nat → Prop
Ern.ControlFlow.B7.selfLockChecks : Ern.MemoryModel.Access.S3 →
  Nat → Nat → Ern.ConcurrencyModel.SC → List (Nat × Nat) → Except Ern.ControlFlow.B7.PhaseFail Unit
Ern.ControlFlow.B7.phases : (k : Ern.MemoryModel.Access.K) →
  [DecidablePred k.Pinned] →
    Ern.ConcurrencyModel.SC →
      Nat →
        List Nat →
          Ern.MemoryModel.Access.LocalShape →
            List (Nat × Nat) → Except Ern.ControlFlow.B7.PhaseFail Ern.ConcurrencyModel.SC
@Ern.ControlFlow.B7.bind_ok : ∀ {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β},
  x >>= f = Except.ok y ↔ ∃ a, x = Except.ok a ∧ f a = Except.ok y
@Ern.ControlFlow.B7.chk_ok : ∀ {ε : Type} {p : Prop} [inst : Decidable p] {w : ε} {u : Unit},
  Ern.ControlFlow.B7.chk p w = Except.ok u ↔ p
@Ern.ControlFlow.B7.chk_bind : ∀ {ε α : Type} {p : Prop} [inst : Decidable p] {w : ε} {f : Unit → Except ε α} {x : α},
  Ern.ControlFlow.B7.chk p w >>= f = Except.ok x ↔ p ∧ f () = Except.ok x
@Ern.ControlFlow.B7.startChecks_ok : ∀ {k : Ern.MemoryModel.Access.K} [inst : DecidablePred k.Pinned]
  {t : Ern.ConcurrencyModel.SC} {c src dst i : Nat} {u : Unit},
  Ern.ControlFlow.B7.startChecks k t c src dst i = Except.ok u ↔
    (t.view c).Usable src ∧
      (t.view c).Usable dst ∧
        Ern.MemoryModel.Access.HasRight (t.view c) Ern.MemoryModel.Access.Mode.modify src ∧
          Ern.MemoryModel.Access.SameShape (t.view c).P src dst ∧
            (∀ (l : Nat),
                l ∈ Ern.MemoryModel.Access.footprint (t.view c).P src →
                  (t.view c).I l = Ern.MemoryModel.Access.InitSt.init) ∧
              (∀ (l : Nat),
                  l ∈ Ern.MemoryModel.Access.footprint (t.view c).P dst →
                    (t.view c).I l = Ern.MemoryModel.Access.InitSt.uninit) ∧
                ¬Ern.MemoryModel.Access.overlap (t.view c).P src dst ∧
                  (∃ g,
                      g ∈ List.range (t.view c).A.length ∧
                        Ern.MemoryModel.Access.Grounds (t.view c) Ern.MemoryModel.Access.Mode.modify src g ∧
                          ∀ (j : Nat),
                            j ∈ List.range (t.view c).A.length →
                              Ern.MemoryModel.Access.ActiveDerivedOutside (t.view c) src j →
                                Ern.MemoryModel.Access.RightChain (t.view c) g j) ∧
                    (∀ (l : Nat),
                        l ∈ Ern.MemoryModel.Access.footprint (t.view c).P src →
                          ¬k.Pinned l ∧ (t.view c).pin l = false) ∧
                      ∀ (x : Nat), x ∈ Ern.MemoryModel.Access.movedDeps (t.view c) src → (t.view c).Active x
Ern.ControlFlow.B7.tEff_nil : ∀ (c : Nat) (t : Ern.ConcurrencyModel.SC), Ern.ConcurrencyModel.transfersEff c t [] = t
Ern.ControlFlow.B7.tEff_cons : ∀ (c : Nat) (t : Ern.ConcurrencyModel.SC) (v : Nat × Nat) (vs : List (Nat × Nat)),
  Ern.ConcurrencyModel.transfersEff c t (v :: vs) =
    Ern.ConcurrencyModel.transfersEff c (Ern.ConcurrencyModel.transferEffC t c v.fst v.snd) vs
Ern.ControlFlow.B7.vtp_nil : ∀ (k : Ern.MemoryModel.Access.K) (fin : Ern.MemoryModel.Access.S3) (c : Nat)
  (t : Ern.ConcurrencyModel.SC), Ern.ConcurrencyModel.ValTransfersPre k fin c t [] = True
Ern.ControlFlow.B7.vtp_cons : ∀ (k : Ern.MemoryModel.Access.K) (fin : Ern.MemoryModel.Access.S3) (c : Nat)
  (t : Ern.ConcurrencyModel.SC) (v : Nat × Nat) (vs : List (Nat × Nat)),
  Ern.ConcurrencyModel.ValTransfersPre k fin c t (v :: vs) =
    (Ern.ConcurrencyModel.ValTransferPre k fin t c v.fst v.snd ∧
      Ern.ConcurrencyModel.ValTransfersPre k fin c (Ern.ConcurrencyModel.transferEffC t c v.fst v.snd) vs)
Ern.ControlFlow.B7.StartPre : (k : Ern.MemoryModel.Access.K) →
  [DecidablePred k.Pinned] → Nat → Ern.ConcurrencyModel.SC → List (Nat × Nat) → Prop
Ern.ControlFlow.B7.SelfFree : Ern.MemoryModel.Access.S3 → Nat → Ern.ConcurrencyModel.SC → List (Nat × Nat) → Prop
@Ern.ControlFlow.B7.startChecks_idx : ∀ {k : Ern.MemoryModel.Access.K} [inst : DecidablePred k.Pinned]
  {t : Ern.ConcurrencyModel.SC} {c src dst i j : Nat},
  (∃ u, Ern.ControlFlow.B7.startChecks k t c src dst i = Except.ok u) ↔
    ∃ u, Ern.ControlFlow.B7.startChecks k t c src dst j = Except.ok u
@Ern.ControlFlow.B7.valTransfersPre_split : ∀ {k : Ern.MemoryModel.Access.K} [inst : DecidablePred k.Pinned]
  {fin : Ern.MemoryModel.Access.S3} {c : Nat} {t : Ern.ConcurrencyModel.SC} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.ValTransfersPre k fin c t vs ↔
    Ern.ControlFlow.B7.StartPre k c t vs ∧ Ern.ControlFlow.B7.SelfFree fin c t vs
@Ern.ControlFlow.B7.transferPhase_ok : ∀ {k : Ern.MemoryModel.Access.K} [inst : DecidablePred k.Pinned] {c i : Nat}
  {t t' : Ern.ConcurrencyModel.SC} {vs : List (Nat × Nat)},
  Ern.ControlFlow.B7.transferPhase k c i t vs = Except.ok t' ↔
    Ern.ControlFlow.B7.StartPre k c t vs ∧ t' = Ern.ConcurrencyModel.transfersEff c t vs
@Ern.ControlFlow.B7.selfLockChecks_ok : ∀ {fin : Ern.MemoryModel.Access.S3} {c i : Nat} {t : Ern.ConcurrencyModel.SC}
  {vs : List (Nat × Nat)} {u : Unit},
  Ern.ControlFlow.B7.selfLockChecks fin c i t vs = Except.ok u ↔ Ern.ControlFlow.B7.SelfFree fin c t vs
@Ern.ControlFlow.B7.createPhase_ok : ∀ {s t : Ern.ConcurrencyModel.SC} {c : Nat} {ps : List Nat}
  {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ControlFlow.B7.createPhase s c ps ls vs = Except.ok t ↔
    s.stk c ≠ [] ∧
      (∀ (a : Nat),
          a ∈ ps →
            Ern.MemoryModel.Access.OptP (s.view c).A[a]?
              (fun y =>
                y.active = true ∧ y.holder = Ern.MemoryModel.Access.Holder.frame (s.view c).top ∧ y.origin ≠ none)
              False) ∧
        Ern.MemoryModel.Access.ShapeOK s.P.length ls.toShape ∧
          (∀ (v : Nat × Nat), v ∈ vs → Ern.ConcurrencyModel.FreshRootLocal s ls v.snd) ∧
            (∀ (a : Nat),
                a ∈ ps →
                  ∀ (v : Nat × Nat),
                    v ∈ vs → ∀ (l : Nat), l ∈ (s.view c).afp a → ¬l ∈ Ern.MemoryModel.Access.footprint s.P v.fst) ∧
              t = Ern.ConcurrencyModel.spawnCreate s c ls
Ern.ControlFlow.B7.phases_iff : ∀ (k : Ern.MemoryModel.Access.K) [inst : DecidablePred k.Pinned]
  (s : Ern.ConcurrencyModel.SC) (c : Nat) (ps : List Nat) (ls : Ern.MemoryModel.Access.LocalShape)
  (vs : List (Nat × Nat)) (fin : Ern.ConcurrencyModel.SC),
  Ern.ControlFlow.B7.phases k s c ps ls vs = Except.ok fin ↔
    Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs ∧ fin = Ern.ConcurrencyModel.spawnValEff s c ps ls vs
Ern.ControlFlow.B7.phases_error : ∀ (k : Ern.MemoryModel.Access.K) [inst : DecidablePred k.Pinned]
  (s : Ern.ConcurrencyModel.SC) (c : Nat) (ps : List Nat) (ls : Ern.MemoryModel.Access.LocalShape)
  (vs : List (Nat × Nat)) (e : Ern.ControlFlow.B7.PhaseFail),
  Ern.ControlFlow.B7.phases k s c ps ls vs = Except.error e → ¬Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs
Ern.ControlFlow.B7.phases4 : Ern.ConcurrencyModel.SC →
  Nat → List Nat → Ern.MemoryModel.Access.LocalShape → Except Ern.ControlFlow.B7.PhaseFail Ern.ConcurrencyModel.SC
Ern.ControlFlow.B7.phases4_iff : ∀ (s : Ern.ConcurrencyModel.SC) (c : Nat) (ps : List Nat)
  (ls : Ern.MemoryModel.Access.LocalShape) (fin : Ern.ConcurrencyModel.SC),
  Ern.ControlFlow.B7.phases4 s c ps ls = Except.ok fin ↔
    Ern.ConcurrencyModel.SpawnPre s c ps ls ∧ fin = Ern.ConcurrencyModel.spawnEff s c ps ls
```

En-têtes de source (instances, théorèmes privés) :

```lean
instance (fin : S3) (t : SC) (c src : Nat) : Decidable (SelfLockFree fin t c src)
```

### `Ern.ControlFlow.B7.Stability`

```lean
@Ern.ControlFlow.B7.cap_stable : ∀ {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared}
  {L : Ern.ConcurrencyModel.MutexLayout} {statics : Ern.MemoryModel.Access.Statics},
  Ern.MemoryModel.Access.DDSound ks.toK →
    Ern.MemoryModel.Access.StaticsOK statics →
      ∀ {c : Nat} {lbls seg : List Ern.ConcurrencyModel.Label}
        {st st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg},
        Ern.ConcurrencyModel.EncapsulatedTrace pm ks L
            (Ern.ConcurrencyModel.SC.ofS3 (Ern.MemoryModel.Access.S3.init statics), [], []) lbls st →
          Ern.ConcurrencyModel.EncapsulatedTrace pm ks L st seg st' →
            (∀ (lbl : Ern.ConcurrencyModel.Label), lbl ∈ seg → lbl.requester ≠ c) →
              ∀ (l : Nat),
                Ern.ConcurrencyModel.capRank (Ern.ConcurrencyModel.cap st.fst st.snd.fst c l) ≤
                  Ern.ConcurrencyModel.capRank (Ern.ConcurrencyModel.cap st'.fst st'.snd.fst c l)
@Ern.ControlFlow.B7.allows_of_rank : ∀ {e e' : Option Ern.MemoryModel.Access.Mode} {m : Ern.MemoryModel.Access.Mode},
  Ern.ConcurrencyModel.capRank e ≤ Ern.ConcurrencyModel.capRank e' →
    Ern.MemoryModel.Access.Allows e m → Ern.MemoryModel.Access.Allows e' m
@Ern.ControlFlow.B7.allows_stable : ∀ {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared}
  {L : Ern.ConcurrencyModel.MutexLayout} {statics : Ern.MemoryModel.Access.Statics},
  Ern.MemoryModel.Access.DDSound ks.toK →
    Ern.MemoryModel.Access.StaticsOK statics →
      ∀ {c l : Nat} {m : Ern.MemoryModel.Access.Mode} {lbls seg : List Ern.ConcurrencyModel.Label}
        {st st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg},
        Ern.ConcurrencyModel.EncapsulatedTrace pm ks L
            (Ern.ConcurrencyModel.SC.ofS3 (Ern.MemoryModel.Access.S3.init statics), [], []) lbls st →
          Ern.ConcurrencyModel.EncapsulatedTrace pm ks L st seg st' →
            (∀ (lbl : Ern.ConcurrencyModel.Label), lbl ∈ seg → lbl.requester ≠ c) →
              Ern.MemoryModel.Access.Allows (Ern.ConcurrencyModel.cap st.fst st.snd.fst c l) m →
                Ern.MemoryModel.Access.Allows (Ern.ConcurrencyModel.cap st'.fst st'.snd.fst c l) m
@Ern.ControlFlow.B7.exercisable_of_capAttr : ∀ {s : Ern.ConcurrencyModel.SC} {reg : Ern.ConcurrencyModel.SyncReg}
  {c f a : Nat} {m : Ern.MemoryModel.Access.Mode},
  s.stk c = [f] → Ern.ConcurrencyModel.CapAttr s reg c a m → (s.view c).ExercisableAt a m
Ern.ControlFlow.B7.entry_exercisable : ∀ (s : Ern.ConcurrencyModel.SC) (c : Nat) (ps : List Nat)
  (ls : Ern.MemoryModel.Access.LocalShape) (vs : List (Nat × Nat)) (reg : Ern.ConcurrencyModel.SyncReg) {a : Nat}
  {m : Ern.MemoryModel.Access.Mode},
  Ern.ConcurrencyModel.CapAttr (Ern.ConcurrencyModel.spawnValEff s c ps ls vs) reg s.C.length a m →
    ((Ern.ConcurrencyModel.spawnValEff s c ps ls vs).view s.C.length).ExercisableAt a m
Ern.ControlFlow.B7.entry_exercisable4 : ∀ (s : Ern.ConcurrencyModel.SC) (c : Nat) (ps : List Nat)
  (ls : Ern.MemoryModel.Access.LocalShape) (reg : Ern.ConcurrencyModel.SyncReg) {a : Nat}
  {m : Ern.MemoryModel.Access.Mode},
  Ern.ConcurrencyModel.CapAttr (Ern.ConcurrencyModel.spawnEff s c ps ls) reg s.C.length a m →
    ((Ern.ConcurrencyModel.spawnEff s c ps ls).view s.C.length).ExercisableAt a m
```

### `Ern.ControlFlow.B7.Reach`

```lean
Ern.ControlFlow.B7.Reached : Ern.ConcurrencyModel.SC → Nat → Nat → Prop
Ern.ControlFlow.B7.reachR : Ern.ConcurrencyModel.SC → Nat → (Nat → Bool) → Nat → Bool
Ern.ControlFlow.B7.reachR_rule : ∀ (s : Ern.ConcurrencyModel.SC) (c : Nat),
  Ern.MemoryModel.Access.KRule s.A.length (Ern.ControlFlow.B7.reachR s c)
Ern.ControlFlow.B7.reached_of_kiter : ∀ (s : Ern.ConcurrencyModel.SC) (c k a : Nat),
  Ern.MemoryModel.Access.kiter (Ern.ControlFlow.B7.reachR s c) k a = true → Ern.ControlFlow.B7.Reached s c a
@Ern.ControlFlow.B7.reached_iff : ∀ {s : Ern.ConcurrencyModel.SC} {c a : Nat},
  Ern.ControlFlow.B7.Reached s c a ↔
    Ern.MemoryModel.Access.kiter (Ern.ControlFlow.B7.reachR s c) (s.A.length + 1) a = true
Ern.ControlFlow.B7.reachLeaves : Ern.ConcurrencyModel.SC → Nat → List Nat
@Ern.ControlFlow.B7.afp_of_effective : ∀ {s : Ern.ConcurrencyModel.SC} {b l : Nat},
  Ern.MemoryModel.Access.effective s.flat b l ≠ none → l ∈ s.flat.afp b
@Ern.ControlFlow.B7.reached_of_capAttr : ∀ {s : Ern.ConcurrencyModel.SC} {reg : Ern.ConcurrencyModel.SyncReg}
  {c a : Nat} {m : Ern.MemoryModel.Access.Mode},
  Ern.ConcurrencyModel.CapAttr s reg c a m → Ern.ControlFlow.B7.Reached s c a
@Ern.ControlFlow.B7.cap_covered : ∀ {s : Ern.ConcurrencyModel.SC} {reg : Ern.ConcurrencyModel.SyncReg} {c l : Nat},
  Ern.ConcurrencyModel.cap s reg c l ≠ none → ∃ a, Ern.ControlFlow.B7.Reached s c a ∧ l ∈ s.flat.afp a
@Ern.ControlFlow.B7.cap_in_reachLeaves : ∀ {s : Ern.ConcurrencyModel.SC} {reg : Ern.ConcurrencyModel.SyncReg}
  {c l : Nat}, Ern.ConcurrencyModel.cap s reg c l ≠ none → l ∈ Ern.ControlFlow.B7.reachLeaves s c
@Ern.ControlFlow.B7.capAttr_empty_holder : ∀ {s : Ern.ConcurrencyModel.SC} {reg : Ern.ConcurrencyModel.SyncReg}
  {c a p b : Nat} {m : Ern.MemoryModel.Access.Mode} {y : Ern.MemoryModel.Access.Authority},
  Ern.ConcurrencyModel.NotGuarded s reg a →
    s.A[a]? = some y →
      y.active = true →
        m.le y.mode →
          y.holder = Ern.MemoryModel.Access.Holder.place p →
            Ern.MemoryModel.Access.footprint s.P p = [] →
              Ern.ConcurrencyModel.CapAttr s reg c b m → Ern.ConcurrencyModel.CapAttr s reg c a m
```

En-têtes de source (instances, théorèmes privés) :

```lean
instance (s : SC) (c a : Nat) : Decidable (Reached s c a)
```

### `Ern.ControlFlow.B7.Run`

```lean
Ern.ControlFlow.B7.Out7 : Type
Ern.ControlFlow.B7.lab7 : Nat → Ern.ControlFlow.B7.Req Nat → Ern.ConcurrencyModel.Label
Ern.ControlFlow.B7.kDispatched : Ern.ControlFlow.B4.KOp Nat → Bool
Ern.ControlFlow.B7.step7 : (ks : Ern.ConcurrencyModel.KShared) →
  [DecidablePred ks.Pinned] →
    [DecidablePred ks.SharedMutable] →
      [(p : Nat) →
            (ls : Ern.MemoryModel.Access.LocalShape) →
              (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)] →
        Ern.ConcurrencyModel.SC → Nat → Ern.ControlFlow.B7.Req Nat → Ern.ControlFlow.B7.Out7
Ern.ControlFlow.B7.step7_sound : ∀ (ks : Ern.ConcurrencyModel.KShared) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)]
  {s s' : Ern.ConcurrencyModel.SC} {c : Nat} {r : Ern.ControlFlow.B7.Req Nat} (L : Ern.ConcurrencyModel.MutexLayout)
  (reg : Ern.ConcurrencyModel.SyncReg) (ar : Ern.ConcurrencyModel.ArenaReg),
  Ern.ControlFlow.B7.step7 ks s c r = Ern.ControlFlow.B7.Out7.ok s' →
    Ern.ConcurrencyModel.LStep ks L (Ern.ControlFlow.B7.lab7 c r) (s, reg, ar) (s', reg, ar)
Ern.ControlFlow.B7.Req.dispatched : Ern.ControlFlow.B7.Req Nat → Bool
Ern.ControlFlow.B7.step7_complete : ∀ (ks : Ern.ConcurrencyModel.KShared) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)]
  {s s' : Ern.ConcurrencyModel.SC} {c : Nat} {r : Ern.ControlFlow.B7.Req Nat} {L : Ern.ConcurrencyModel.MutexLayout}
  {reg reg' : Ern.ConcurrencyModel.SyncReg} {ar ar' : Ern.ConcurrencyModel.ArenaReg},
  r.dispatched = true →
    Ern.ConcurrencyModel.LStep ks L (Ern.ControlFlow.B7.lab7 c r) (s, reg, ar) (s', reg', ar') →
      Ern.ControlFlow.B7.step7 ks s c r = Ern.ControlFlow.B7.Out7.ok s'
Ern.ControlFlow.B7.madeOf : Ern.ConcurrencyModel.SC → Ern.ConcurrencyModel.SC → Ern.ControlFlow.B7.Made
Ern.ControlFlow.B7.adaptVs : Ern.ConcurrencyModel.SC →
  Ern.MemoryModel.Access.LocalShape → List (Nat × Nat) → Option (List (Nat × Nat))
Ern.ControlFlow.B7.instReq : Ern.ControlFlow.B7.Tbl →
  Ern.ConcurrencyModel.SC → Ern.ControlFlow.B7.Req Ern.ControlFlow.B7.Ref → Option (Ern.ControlFlow.B7.Req Nat)
@Ern.ControlFlow.B7.omap_nil' : ∀ {α β : Type} (f : α → Option β), Ern.ControlFlow.B4.omap f [] = some []
@Ern.ControlFlow.B7.omap_cons' : ∀ {α β : Type} (f : α → Option β) (a : α) (l : List α),
  Ern.ControlFlow.B4.omap f (a :: l) =
    match f a, Ern.ControlFlow.B4.omap f l with
    | some b, some bs => some (b :: bs)
    | x, x_1 => none
@Ern.ControlFlow.B7.adaptVs_fresh : ∀ {s : Ern.ConcurrencyModel.SC} {ls : Ern.MemoryModel.Access.LocalShape}
  {vs vs' : List (Nat × Nat)},
  Ern.ControlFlow.B7.adaptVs s ls vs = some vs' →
    ∀ (v : Nat × Nat), v ∈ vs' → Ern.ConcurrencyModel.FreshRootLocal s ls v.snd
Ern.ControlFlow.B7.PEv : Type
Ern.ControlFlow.B7.insAt : List (Nat × List (Nat × Ern.ControlFlow.B7.Req Nat)) → Nat → List Ern.ControlFlow.B7.PEv
Ern.ControlFlow.B7.weave : List (Nat × List (Nat × Ern.ControlFlow.B7.Req Nat)) →
  Nat → Ern.ControlFlow.B7.Plan → List Ern.ControlFlow.B7.PEv
Ern.ControlFlow.B7.weave_nil : ∀ (i : Nat) (p : Ern.ControlFlow.B7.Plan),
  Ern.ControlFlow.B7.weave [] i p = List.map Ern.ControlFlow.B7.PEv.item p
Ern.ControlFlow.B7.Seg : Type
Ern.ControlFlow.B7.Rec7 : Type
Ern.ControlFlow.B7.Stop7 : Type
Ern.ControlFlow.B7.Q7 : Type
Ern.ControlFlow.B7.Stop7.q : Option Ern.ControlFlow.B7.Stop7 → Ern.ControlFlow.B7.Q7
Ern.ControlFlow.B7.Res7 : Type
@Ern.ControlFlow.B7.encap_append : ∀ {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared}
  {L : Ern.ConcurrencyModel.MutexLayout}
  {st₁ st₂ st₃ : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}
  {l₁ l₂ : List Ern.ConcurrencyModel.Label},
  Ern.ConcurrencyModel.EncapsulatedTrace pm ks L st₁ l₁ st₂ →
    Ern.ConcurrencyModel.EncapsulatedTrace pm ks L st₂ l₂ st₃ →
      Ern.ConcurrencyModel.EncapsulatedTrace pm ks L st₁ (l₁ ++ l₂) st₃
Ern.ControlFlow.B7.EncOK : Ern.ConcurrencyModel.KShared →
  Ern.ConcurrencyModel.MutexLayout → Ern.ConcurrencyModel.SC → Ern.ConcurrencyModel.Label → Prop
Ern.ControlFlow.B7.tryReq : (ks : Ern.ConcurrencyModel.KShared) →
  [DecidablePred ks.Pinned] →
    [DecidablePred ks.SharedMutable] →
      [(p : Nat) →
            (ls : Ern.MemoryModel.Access.LocalShape) →
              (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)] →
        Ern.ConcurrencyModel.MutexLayout →
          Bool →
            Nat →
              Option Nat →
                Ern.ConcurrencyModel.SC →
                  Nat → Ern.ControlFlow.B7.Req Nat → Except Ern.ControlFlow.B7.Stop7 Ern.ControlFlow.B7.Rec7
Ern.ControlFlow.B7.runPlan : (ks : Ern.ConcurrencyModel.KShared) →
  [DecidablePred ks.Pinned] →
    [DecidablePred ks.SharedMutable] →
      [(p : Nat) →
            (ls : Ern.MemoryModel.Access.LocalShape) →
              (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)] →
        Ern.ConcurrencyModel.MutexLayout →
          Bool →
            Nat →
              Nat →
                Nat →
                  Ern.ControlFlow.B7.Tbl →
                    Ern.ConcurrencyModel.SC →
                      List Ern.ControlFlow.B7.PEv →
                        List Ern.ControlFlow.B7.Rec7 ×
                          Option Ern.ControlFlow.B7.Stop7 × Ern.ConcurrencyModel.SC × Ern.ControlFlow.B7.Tbl
Ern.ControlFlow.B7.runSeg : (ks : Ern.ConcurrencyModel.KShared) →
  [DecidablePred ks.Pinned] →
    [DecidablePred ks.SharedMutable] →
      [(p : Nat) →
            (ls : Ern.MemoryModel.Access.LocalShape) →
              (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)] →
        Ern.ConcurrencyModel.MutexLayout →
          Bool → Nat → Ern.ConcurrencyModel.SC → List Ern.ControlFlow.B7.Seg → Ern.ControlFlow.B7.Res7
Ern.ControlFlow.B7.runS : (ks : Ern.ConcurrencyModel.KShared) →
  [DecidablePred ks.Pinned] →
    [DecidablePred ks.SharedMutable] →
      [(p : Nat) →
            (ls : Ern.MemoryModel.Access.LocalShape) →
              (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)] →
        Ern.ConcurrencyModel.MutexLayout →
          Bool → Ern.ConcurrencyModel.SC → List Ern.ControlFlow.B7.Seg → Ern.ControlFlow.B7.Res7
Ern.ControlFlow.B7.obs7 : (ks : Ern.ConcurrencyModel.KShared) →
  [DecidablePred ks.Pinned] →
    [DecidablePred ks.SharedMutable] →
      [(p : Nat) →
            (ls : Ern.MemoryModel.Access.LocalShape) →
              (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)] →
        Ern.ConcurrencyModel.MutexLayout →
          Bool → Ern.ConcurrencyModel.SC → List Ern.ControlFlow.B7.Seg → Nat × Ern.ControlFlow.B7.Q7
Ern.ControlFlow.B7.tryReq_ok : ∀ (ks : Ern.ConcurrencyModel.KShared) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)]
  (L : Ern.ConcurrencyModel.MutexLayout) {enc : Bool} {g : Nat} {it : Option Nat} {s : Ern.ConcurrencyModel.SC}
  {c : Nat} {r : Ern.ControlFlow.B7.Req Nat} {x : Ern.ControlFlow.B7.Rec7},
  Ern.ControlFlow.B7.tryReq ks L enc g it s c r = Except.ok x →
    x.pre = s ∧
      x.lbl = Ern.ControlFlow.B7.lab7 c r ∧
        Ern.ControlFlow.B7.step7 ks s c r = Ern.ControlFlow.B7.Out7.ok x.post ∧
          (enc = true → Ern.ControlFlow.B7.EncOK ks L s (Ern.ControlFlow.B7.lab7 c r))
Ern.ControlFlow.B7.controllerRestriction_empty : ∀ (L : Ern.ConcurrencyModel.MutexLayout)
  (pm : Ern.ConcurrencyModel.ProviderMeta) (s : Ern.ConcurrencyModel.SC) (lbl : Ern.ConcurrencyModel.Label)
  (st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg),
  Ern.ConcurrencyModel.ControllerRestriction pm L (s, [], []) lbl st'
Ern.ControlFlow.B7.runPlan_sound : ∀ (ks : Ern.ConcurrencyModel.KShared) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)]
  (L : Ern.ConcurrencyModel.MutexLayout) (pm : Ern.ConcurrencyModel.ProviderMeta) (g c : Nat)
  (p : List Ern.ControlFlow.B7.PEv) (i : Nat) (t : Ern.ControlFlow.B7.Tbl) (s : Ern.ConcurrencyModel.SC),
  Ern.ConcurrencyModel.EncapsulatedTrace pm ks L (s, [], [])
    (List.map (fun x => x.lbl) (Ern.ControlFlow.B7.runPlan ks L true g c i t s p).fst)
    ((Ern.ControlFlow.B7.runPlan ks L true g c i t s p).snd.snd.fst, [], [])
Ern.ControlFlow.B7.runSeg_sound : ∀ (ks : Ern.ConcurrencyModel.KShared) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)]
  (L : Ern.ConcurrencyModel.MutexLayout) (pm : Ern.ConcurrencyModel.ProviderMeta) (sc : List Ern.ControlFlow.B7.Seg)
  (g : Nat) (s : Ern.ConcurrencyModel.SC),
  Ern.ConcurrencyModel.EncapsulatedTrace pm ks L (s, [], [])
    (List.map (fun x => x.lbl) (Ern.ControlFlow.B7.runSeg ks L true g s sc).recs)
    ((Ern.ControlFlow.B7.runSeg ks L true g s sc).fin, [], [])
Ern.ControlFlow.B7.encapsulated_of_runS : ∀ (ks : Ern.ConcurrencyModel.KShared) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)]
  (L : Ern.ConcurrencyModel.MutexLayout) (pm : Ern.ConcurrencyModel.ProviderMeta) (s : Ern.ConcurrencyModel.SC)
  (sc : List Ern.ControlFlow.B7.Seg),
  Ern.ConcurrencyModel.EncapsulatedTrace pm ks L (s, [], [])
    (List.map (fun x => x.lbl) (Ern.ControlFlow.B7.runS ks L true s sc).recs)
    ((Ern.ControlFlow.B7.runS ks L true s sc).fin, [], [])
```

En-têtes de source (instances, théorèmes privés) :

```lean
instance (s : SC) (lbl : Label) : Decidable (EncOK ks L s lbl)
```

### `Ern.ControlFlow.B7.R1M`

```lean
Ern.ControlFlow.B7.ownsF : List Ern.MemoryModel.Access.Place → Nat → Nat → Nat → Bool
Ern.ControlFlow.B7.owned : List Ern.MemoryModel.Access.Place → Nat → Nat → Bool
Ern.ControlFlow.B7.ownedLeaves : Ern.MemoryModel.Access.S3 → Nat → List Nat
Ern.ControlFlow.B7.frameHolder : Ern.MemoryModel.Access.Authority → Option Nat
Ern.ControlFlow.B7.ForeignOver : Ern.ConcurrencyModel.SC → Nat → List Nat → Prop
Ern.ControlFlow.B7.KeptOver : Ern.ConcurrencyModel.SC → Nat → List Nat → Prop
Ern.ControlFlow.B7.r1mAt : Ern.ConcurrencyModel.SC → Nat → Nat → Nat → Prop
Ern.ControlFlow.B7.r1mTransfers : Nat → Nat → Ern.ConcurrencyModel.SC → List (Nat × Nat) → Prop
Ern.ControlFlow.B7.r1mSpawnVal : Ern.ConcurrencyModel.SC →
  Nat → List Nat → Ern.MemoryModel.Access.LocalShape → List (Nat × Nat) → Prop
Ern.ControlFlow.B7.R1A1At : Ern.ConcurrencyModel.SC →
  Ern.ConcurrencyModel.SyncReg → Nat → List (Nat × Ern.MemoryModel.Access.Mode) → Prop
Ern.ControlFlow.B7.r1m_reads_activity : ∀ (s t : Ern.ConcurrencyModel.SC) (c : Nat) (ls : List Nat),
  s.A.length = t.A.length →
    s.frames = t.frames →
      s.stk c = t.stk c →
        (∀ (j : Nat) (y : Ern.MemoryModel.Access.Authority),
            s.A[j]? = some y →
              ∃ z,
                t.A[j]? = some z ∧
                  z.active = y.active ∧ z.origin = y.origin ∧ z.holder = y.holder ∧ z.footprint = y.footprint) →
          Ern.ControlFlow.B7.ForeignOver s c ls → Ern.ControlFlow.B7.ForeignOver t c ls
```

En-têtes de source (instances, théorèmes privés) :

```lean
instance (s : SC) (c : Nat) (ls : List Nat) : Decidable (ForeignOver s c ls)
instance (s : SC) (c : Nat) (ls : List Nat) : Decidable (KeptOver s c ls)
instance (s : SC) (c src fd : Nat) : Decidable (r1mAt s c src fd)
instance (c fd : Nat) : ∀ (t : SC) (vs : List (Nat × Nat)), Decidable (r1mTransfers c fd t vs)
instance (s : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) :
    Decidable (r1mSpawnVal s c ps ls vs)
instance (s : SC) (reg : SyncReg) (c : Nat) (needs : List (Nat × Mode)) :
    Decidable (R1A1At s reg c needs)
```

### `Ern.ControlFlow.B7.FrameHistory`

```lean
@Ern.ControlFlow.B7.parIn_mem : ∀ {par : Option Nat} {f o : Nat} {S : List Nat},
  Ern.ConcurrencyModel.parIn par f S = some o → o ∈ S ∨ S.getLast? = some f ∧ par = some o
@Ern.ControlFlow.B7.chain_from_stack : ∀ {s : Ern.ConcurrencyModel.SC},
  s.frames.Nodup →
    ∀ {W w0 : Nat},
      (s.stk W).getLast? = some w0 →
        ∀ (f : Nat), f ∈ s.stk W → ∀ (x : Nat), x ∈ Ern.MemoryModel.Access.chain s.parC f → x ∈ s.stk W ∨ x < w0
@Ern.ControlFlow.B7.frame_history_state : ∀ {s : Ern.ConcurrencyModel.SC},
  s.frames.Nodup →
    ∀ {W w0 g f : Nat}, (s.stk W).getLast? = some w0 → ¬g ∈ s.stk W → w0 < g → f ∈ s.stk W → ¬s.ancestorC g f
@Ern.ControlFlow.B7.frame_history_run : ∀ {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout}
  {statics : Ern.MemoryModel.Access.Statics} {lbls : List Ern.ConcurrencyModel.Label}
  {st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg},
  Ern.MemoryModel.Access.DDSound ks.toK →
    Ern.MemoryModel.Access.StaticsOK statics →
      Ern.ConcurrencyModel.LRun ks L (Ern.ConcurrencyModel.SC.ofS3 (Ern.MemoryModel.Access.S3.init statics), [], [])
          lbls st' →
        ∀ {W w0 g f : Nat},
          (st'.fst.stk W).getLast? = some w0 → ¬g ∈ st'.fst.stk W → w0 < g → f ∈ st'.fst.stk W → ¬st'.fst.ancestorC g f
@Ern.ControlFlow.B7.lt_of_live : ∀ {s : Ern.ConcurrencyModel.SC} {d : Nat}, s.Live d → d < s.C.length
@Ern.ControlFlow.B7.opStepC_initial : ∀ {k : Ern.MemoryModel.Access.K} {op : Ern.MemoryModel.Access.KernelOp} {c : Nat}
  {s s' : Ern.ConcurrencyModel.SC},
  Ern.ConcurrencyModel.FramesC s →
    Ern.ConcurrencyModel.opStepC k op c s (Ern.MemoryModel.Access.Outcome3.ok s') →
      ∀ (d : Nat), (s'.stk d).getLast? = (s.stk d).getLast?
@Ern.ControlFlow.B7.lstep_initial : ∀ {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout}
  {lbl : Ern.ConcurrencyModel.Label}
  {st st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg},
  Ern.ConcurrencyModel.FramesC st.fst →
    Ern.ConcurrencyModel.LStep ks L lbl st st' →
      ∀ {d : Nat}, st.fst.Live d → st'.fst.Live d → (st'.fst.stk d).getLast? = (st.fst.stk d).getLast?
```

### `Ern.ControlFlow.B7.WitBase`

```lean
Ern.ControlFlow.B7.Wit.P : Nat → Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.Wit.Au : Nat → Ern.ControlFlow.B7.Ref
Ern.ControlFlow.B7.Wit.R : Nat → Ern.ControlFlow.B4.KOp Nat → Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.Wit.obs : List Ern.ControlFlow.B7.Seg → Nat × Ern.ControlFlow.B7.Q7
Ern.ControlFlow.B7.Wit.finS : List Ern.ControlFlow.B7.Seg → Ern.ConcurrencyModel.SC
Ern.ControlFlow.B7.Wit.capF : List Ern.ControlFlow.B7.Seg → Nat → Nat → Option Ern.MemoryModel.Access.Mode
Ern.ControlFlow.B7.Wit.reachF : List Ern.ControlFlow.B7.Seg → Nat → List Nat
@Ern.ControlFlow.B7.Wit.op : Ern.ControlFlow.B7.Pos → Nat → Nat → optParam Nat 0 → Ern.ControlFlow.B7.Operand
@Ern.ControlFlow.B7.Wit.site : List Ern.ControlFlow.B7.Operand →
  List Nat → Ern.ControlFlow.B7.Env → optParam (List (Option Nat × Nat)) [(none, 0)] → Ern.ControlFlow.B7.Site
@Ern.ControlFlow.B7.Wit.pl : Ern.ControlFlow.B7.Plan →
  optParam (List (Nat × List (Nat × Ern.ControlFlow.B7.Req Nat))) [] → Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.Wit.elabRetired : Ern.ControlFlow.B7.Site → Ern.ControlFlow.B7.Plan
Ern.ControlFlow.B7.Wit.dd_kFrames : Ern.MemoryModel.Access.DDSound Ern.ConcurrencyModel.kFrames.toK
Ern.ControlFlow.B7.Wit.ownerP : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.Wit.envXH : Ern.ControlFlow.B7.Env
```

### `Ern.ControlFlow.B7.WitLaunch`

```lean
Ern.ControlFlow.B7.WitLaunch.sXH : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitLaunch.sHX : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitLaunch.siteU : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitLaunch.order_of_the_transfers_decides_the_composite : Ern.ControlFlow.B7.WitLaunch.sXH.reaches
      (Ern.ControlFlow.B7.Wit.P 3) =
    true ∧
  Ern.ControlFlow.B7.WitLaunch.sXH.reaches (Ern.ControlFlow.B7.Wit.P 1) = false ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sXH)]) =
        (10, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sHX)]) =
        (12, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitLaunch.one_witness_per_source_makes_the_order_indifferent : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.Wit.elabRetired Ern.ControlFlow.B7.WitLaunch.sXH)]) =
    (14, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.Wit.elabRetired Ern.ControlFlow.B7.WitLaunch.sHX)]) =
    (14, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitLaunch.explicit_order_with_a_witness_on_the_owner_only : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sHX),
          Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 3 [3])]) =
    (13, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.capF
        (Ern.ControlFlow.B7.Wit.ownerP ++
          [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sHX)])
        1 3 =
      some Ern.MemoryModel.Access.Mode.modify ∧
    Ern.ControlFlow.B7.Wit.capF
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sHX)])
          0 3 =
        none ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.Wit.ownerP ++
              [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sHX)
                  [(10, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 6 [1]))])]]) =
          (13, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.Wit.ownerP ++
                [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sHX)
                    [(10, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 1 [1]))])]]) =
            (11, Ern.ControlFlow.B7.Q7.refused) ∧
          Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.Wit.ownerP ++
                [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sHX),
                  Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 1 [1])]) =
            (13, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitLaunch.without_a_separate_witness_the_right_is_available_at_once : Ern.ControlFlow.B7.WitLaunch.siteU.reaches
      (Ern.ControlFlow.B7.Wit.P 3) =
    true ∧
  Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.siteU),
          Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 3 [3])]) =
    (12, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitLaunch.source_witness_gates_a_right_of_the_new_context : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.Wit.elabRetired Ern.ControlFlow.B7.WitLaunch.siteU)
            [(10, [(1, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 3 [3]))])]]) =
    (12, Ern.ControlFlow.B7.Q7.refused) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.Wit.ownerP ++
          [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.Wit.elabRetired Ern.ControlFlow.B7.WitLaunch.siteU)
              [(10, [(1, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 6 [1]))])]]) =
      (14, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.Wit.elabRetired Ern.ControlFlow.B7.WitLaunch.siteU)
                [(10, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 7 [3]))])]]) =
        (14, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.Wit.elabRetired Ern.ControlFlow.B7.WitLaunch.siteU),
              Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 3 [3])]) =
        (14, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitLaunch.structural_reach_does_not_read_the_witness : Ern.ControlFlow.B7.Wit.reachF
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.pl
            (List.take 10 (Ern.ControlFlow.B7.Wit.elabRetired Ern.ControlFlow.B7.WitLaunch.siteU))])
      1 =
    [3, 1, 4] ∧
  Ern.ControlFlow.B7.Wit.reachF
        (Ern.ControlFlow.B7.Wit.ownerP ++
          [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.siteU)])
        1 =
      [3, 1, 4] ∧
    Ern.ControlFlow.B7.Wit.capF
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.pl
                (List.take 10 (Ern.ControlFlow.B7.Wit.elabRetired Ern.ControlFlow.B7.WitLaunch.siteU))])
          1 3 =
        none ∧
      Ern.ControlFlow.B7.Wit.capF
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.siteU)])
          1 3 =
        some Ern.MemoryModel.Access.Mode.modify
Ern.ControlFlow.B7.WitLaunch.wP : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitLaunch.envW : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitLaunch.sW : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitLaunch.source_witness_is_released_after_the_composite : Ern.ControlFlow.B7.WitLaunch.sW.reaches
      (Ern.ControlFlow.B7.Wit.P 1) =
    false ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitLaunch.wP ++
          [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sW)]) =
      (8, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitLaunch.wP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sW)
                [(7, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 1 [1]))])]]) =
        (7, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitLaunch.wP ++
              [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sW)
                  [(7, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 4 [1]))])]]) =
          (9, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitLaunch.wP ++
              [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.sW),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 1 [1])]) =
          (9, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitLaunch.observe_reservation_of_the_owner_blocks_a_modify_of_its_storage : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.pl
            (Ern.ControlFlow.B7.elabSite
              (Ern.ControlFlow.B7.Wit.site
                [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.observeAccess 1 1,
                  Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.modifyAccess 3 3]
                [] Ern.ControlFlow.B7.Wit.envXH []))]) =
    (8, Ern.ControlFlow.B7.Q7.refused) ∧
  Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.pl
            (Ern.ControlFlow.B7.elabSite
              (Ern.ControlFlow.B7.Wit.site
                [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.observeAccess 1 1,
                  Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.observeAccess 3 3]
                [] Ern.ControlFlow.B7.Wit.envXH []))]) =
    (8, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitLaunch.borrow_of_the_source_that_exists_before_the_site : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
          Ern.ControlFlow.B7.Wit.pl
            (Ern.ControlFlow.B7.elabSite
              (Ern.ControlFlow.B7.Wit.site
                [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.observeAccess 1 1,
                  Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 3 3]
                [1] Ern.ControlFlow.B7.Wit.envXH))]) =
    (7, Ern.ControlFlow.B7.Q7.refused) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.Wit.ownerP ++
          [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
            Ern.ControlFlow.B7.Wit.pl
              (Ern.ControlFlow.B7.elabSite
                (Ern.ControlFlow.B7.Wit.site
                  [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.observeAccess 1 1,
                    Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 3 4]
                  [1] Ern.ControlFlow.B7.Wit.envXH))]) =
      (10, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.observe),
              Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitLaunch.siteU)]) =
        (11, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.pl
                (Ern.ControlFlow.B7.elabSite
                  (Ern.ControlFlow.B7.Wit.site
                    [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.modifyAccess 3 3,
                      Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 3 3]
                    [1] Ern.ControlFlow.B7.Wit.envXH))]) =
        (10, Ern.ControlFlow.B7.Q7.refused)
Ern.ControlFlow.B7.WitLaunch.moved_environment_exposes_the_origin_of_a_parameter : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.pl
            (Ern.ControlFlow.B7.elabSite
              (Ern.ControlFlow.B7.Wit.site
                [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.modifyAccess 3 3,
                  Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1]
                [1] Ern.ControlFlow.B7.Wit.envXH))]) =
    (11, Ern.ControlFlow.B7.Q7.refused) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.Wit.ownerP ++
          [Ern.ControlFlow.B7.Wit.pl
              (Ern.ControlFlow.B7.elabSite
                (Ern.ControlFlow.B7.Wit.site
                  [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.modifyAccess 3 3,
                    Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 2 2]
                  [1] Ern.ControlFlow.B7.Wit.envXH))]) =
      (13, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.pl
                (Ern.ControlFlow.B7.elabSite
                  (Ern.ControlFlow.B7.Wit.site [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.modifyAccess 3 3] []
                    Ern.ControlFlow.B7.Wit.envXH []))]) =
        (9, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.pl
                (Ern.ControlFlow.B7.elabSite
                  (Ern.ControlFlow.B7.Wit.site
                    [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.modifyAccess 3 3,
                      Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.observeAccess 1 1]
                    [] Ern.ControlFlow.B7.Wit.envXH []))]) =
        (8, Ern.ControlFlow.B7.Q7.refused)
```

### `Ern.ControlFlow.B7.WitRights`

```lean
Ern.ControlFlow.B7.WitRights.r1m : List Ern.ControlFlow.B7.Seg →
  List Nat → Ern.MemoryModel.Access.LocalShape → List (Nat × Nat) → Bool
Ern.ControlFlow.B7.WitRights.r1mO4 : List Ern.ControlFlow.B7.Seg → Nat → Nat → Nat → Bool
Ern.ControlFlow.B7.WitRights.a1 : List Ern.ControlFlow.B7.Seg → Nat → List (Nat × Ern.MemoryModel.Access.Mode) → Bool
Ern.ControlFlow.B7.WitRights.launchIdx : Ern.ControlFlow.B7.Plan → List Nat
Ern.ControlFlow.B7.WitRights.storedP : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitRights.envS : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitRights.sS : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitRights.sSc4 : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitRights.stored_right_delays_the_access_of_the_new_context : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitRights.storedP ++
        [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS)]) =
    (16, Ern.ControlFlow.B7.Q7.done) ∧
  decide
        (Ern.ConcurrencyModel.AnchorOrderC
            (Ern.ControlFlow.B7.Wit.finS
              (Ern.ControlFlow.B7.WitRights.storedP ++
                [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS)])) ∧
          Ern.ConcurrencyModel.AnchorOrderHeldC
            (Ern.ControlFlow.B7.Wit.finS
              (Ern.ControlFlow.B7.WitRights.storedP ++
                [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS)]))) =
      true ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitRights.storedP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS),
              Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 4 [4])]) =
        (16, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitRights.storedP ++
              [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 5 [4]),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 5),
                Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 4 [4])]) =
          (19, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.WitRights.storedP ++
                [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sSc4),
                  Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 4 [4])]) =
            (12, Ern.ControlFlow.B7.Q7.refused) ∧
          Ern.ControlFlow.B7.Wit.obs
                (Ern.ControlFlow.B7.WitRights.storedP ++
                  [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sSc4),
                    Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 5 [4]),
                    Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 5),
                    Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 4 [4])]) =
              (15, Ern.ControlFlow.B7.Q7.done) ∧
            Ern.ControlFlow.B7.Wit.obs
                  (Ern.ControlFlow.B7.WitRights.storedP ++
                    [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 5),
                      Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sSc4),
                      Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 4 [4])]) =
                (14, Ern.ControlFlow.B7.Q7.done) ∧
              Ern.ControlFlow.B7.Wit.obs
                    (Ern.ControlFlow.B7.WitRights.storedP ++
                      [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 5),
                        Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS),
                        Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 4 [4])]) =
                  (18, Ern.ControlFlow.B7.Q7.done) ∧
                Ern.ControlFlow.B7.WitRights.a1
                      (Ern.ControlFlow.B7.WitRights.storedP ++
                        [Ern.ControlFlow.B7.Wit.pl
                            (List.take 10 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS))])
                      1 [(1, Ern.MemoryModel.Access.Mode.modify), (4, Ern.MemoryModel.Access.Mode.observe)] =
                    false ∧
                  Ern.ControlFlow.B7.WitRights.a1
                      (Ern.ControlFlow.B7.WitRights.storedP ++
                        [Ern.ControlFlow.B7.Wit.pl
                            (List.take 10 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS))])
                      1 [(1, Ern.MemoryModel.Access.Mode.modify)] =
                    true
Ern.ControlFlow.B7.WitRights.stored_right_does_not_follow_a_moved_owner : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitRights.storedP ++
        [Ern.ControlFlow.B7.Wit.pl
            (Ern.ControlFlow.B7.elabSite
              (Ern.ControlFlow.B7.Wit.site [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1] [0]
                Ern.ControlFlow.B7.WitRights.envS))]) =
    (11, Ern.ControlFlow.B7.Q7.refused) ∧
  (have s :=
        Ern.ControlFlow.B7.Wit.finS
          (Ern.ControlFlow.B7.WitRights.storedP ++
            [Ern.ControlFlow.B7.Wit.pl
                (List.take 6
                  (Ern.ControlFlow.B7.elabSite
                    (Ern.ControlFlow.B7.Wit.site [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1] [0]
                      Ern.ControlFlow.B7.WitRights.envS)))]);
      (decide (Ern.ConcurrencyModel.AnchorOrderC (Ern.ConcurrencyModel.spawnValEff s 0 [] [(none, 0)] [(1, 5)])),
        decide
          (Ern.ConcurrencyModel.AnchorOrderHeldC (Ern.ConcurrencyModel.spawnValEff s 0 [] [(none, 0)] [(1, 5)])))) =
      (false, false) ∧
    Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.storedP ++
          [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 5),
            Ern.ControlFlow.B7.Wit.pl
              (Ern.ControlFlow.B7.elabSite
                (Ern.ControlFlow.B7.Wit.site [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1] [0]
                  Ern.ControlFlow.B7.WitRights.envS))]) =
      (14, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitRights.rbP : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitRights.envR : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitRights.sR : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitRights.kept_origin_of_the_parameter_is_no_obstacle : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitRights.rbP ++
        [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR)]) =
    (12, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.rbP ++
          [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR)
              [(10, [(1, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 6 [1]))])]]) =
      (13, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitRights.rbP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR)
                [(10, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 3 [1]))])]]) =
        (11, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitRights.rbP ++
              [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR),
                Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 6 [1]),
                Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term]) =
          (14, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.WitRights.r1m
              (Ern.ControlFlow.B7.WitRights.rbP ++
                [Ern.ControlFlow.B7.Wit.pl (List.take 9 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR))])
              [6] [(none, 0)] [(2, 3)] =
            true ∧
          Ern.ControlFlow.B7.WitRights.a1
              (Ern.ControlFlow.B7.WitRights.rbP ++
                [Ern.ControlFlow.B7.Wit.pl
                    (List.take 10 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR))])
              1 [(1, Ern.MemoryModel.Access.Mode.modify)] =
            true
Ern.ControlFlow.B7.WitRights.kdP : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitRights.envK : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitRights.sK : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitRights.kd : Ern.ControlFlow.B4.KMode → List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitRights.derivative_of_the_parameter_kept_by_the_creator : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.observe) =
    (7, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.observe ++
          [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 3 [1])]) =
      (7, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.observe ++
            [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [1])]) =
        (8, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.observe ++
              [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
                Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 3 [1])]) =
          (9, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.Wit.obs (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.modify) =
            (7, Ern.ControlFlow.B7.Q7.done) ∧
          Ern.ControlFlow.B7.Wit.obs
                (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.modify ++
                  [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [1])]) =
              (7, Ern.ControlFlow.B7.Q7.refused) ∧
            Ern.ControlFlow.B7.Wit.obs
                  (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.modify ++
                    [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 4 [1]),
                      Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
                      Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [1])]) =
                (10, Ern.ControlFlow.B7.Q7.done) ∧
              Ern.ControlFlow.B7.Wit.capF (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.observe) 1 1 =
                  some Ern.MemoryModel.Access.Mode.observe ∧
                Ern.ControlFlow.B7.Wit.capF (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.modify) 1 1 = none
Ern.ControlFlow.B7.WitRights.s1 : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitRights.owned1 : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitRights.envO : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitRights.tp : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitRights.obstacle_held_by_a_third_context : Ern.ControlFlow.B7.Wit.obs
      Ern.ControlFlow.B7.WitRights.tp =
    (13, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.tp ++ [Ern.ControlFlow.B7.Wit.R 2 (Ern.ControlFlow.B4.KOp.read 3 [3])]) =
      (13, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitRights.tp ++ [Ern.ControlFlow.B7.Wit.R 2 (Ern.ControlFlow.B4.KOp.write 7 [1])]) =
        (14, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitRights.tp ++
              [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 5),
                Ern.ControlFlow.B7.Wit.R 2 (Ern.ControlFlow.B4.KOp.read 3 [3])]) =
          (15, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.WitRights.owned1 ++
                [Ern.ControlFlow.B7.Wit.pl
                    (Ern.ControlFlow.B7.elabSite
                      (Ern.ControlFlow.B7.Wit.site
                        [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.modifyAccess 1 1,
                          Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 3 3]
                        [1] Ern.ControlFlow.B7.WitRights.envO))]) =
            (10, Ern.ControlFlow.B7.Q7.refused) ∧
          Ern.ControlFlow.B7.Wit.capF Ern.ControlFlow.B7.WitRights.tp 2 3 = none ∧
            Ern.ControlFlow.B7.Wit.capF Ern.ControlFlow.B7.WitRights.tp 1 3 = some Ern.MemoryModel.Access.Mode.modify
Ern.ControlFlow.B7.WitRights.capability_in_the_final_state_separates_the_cases : Ern.ControlFlow.B7.Wit.capF
      (Ern.ControlFlow.B7.WitRights.storedP ++
        [Ern.ControlFlow.B7.Wit.pl (List.take 10 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS))])
      1 4 =
    none ∧
  Ern.ControlFlow.B7.Wit.capF
        (Ern.ControlFlow.B7.WitRights.storedP ++
          [Ern.ControlFlow.B7.Wit.pl (List.take 10 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS))])
        0 4 =
      some Ern.MemoryModel.Access.Mode.modify ∧
    Ern.ControlFlow.B7.Wit.capF
          (Ern.ControlFlow.B7.WitRights.storedP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sSc4)])
          1 4 =
        none ∧
      Ern.ControlFlow.B7.Wit.capF
            (Ern.ControlFlow.B7.WitRights.storedP ++
              [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 5),
                Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sSc4)])
            1 4 =
          some Ern.MemoryModel.Access.Mode.modify ∧
        Ern.ControlFlow.B7.Wit.capF
              (Ern.ControlFlow.B7.WitRights.rbP ++
                [Ern.ControlFlow.B7.Wit.pl
                    (List.take 10 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR))])
              1 1 =
            some Ern.MemoryModel.Access.Mode.modify ∧
          Ern.ControlFlow.B7.Wit.capF
              (Ern.ControlFlow.B7.WitRights.rbP ++
                [Ern.ControlFlow.B7.Wit.pl
                    (List.take 10 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR))])
              0 1 =
            none
Ern.ControlFlow.B7.WitRights.stability_after_reborrowed : ∀ (pm : Ern.ConcurrencyModel.ProviderMeta)
  {seg : List Ern.ConcurrencyModel.Label}
  {st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg},
  Ern.ConcurrencyModel.EncapsulatedTrace pm Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout
      (Ern.ControlFlow.B7.Wit.finS
          (Ern.ControlFlow.B7.WitRights.rbP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR)]),
        [], [])
      seg st' →
    (∀ (lbl : Ern.ConcurrencyModel.Label), lbl ∈ seg → lbl.requester ≠ 1) →
      ∀ (l : Nat),
        Ern.ConcurrencyModel.capRank
            (Ern.ConcurrencyModel.cap
              (Ern.ControlFlow.B7.Wit.finS
                (Ern.ControlFlow.B7.WitRights.rbP ++
                  [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR)]))
              [] 1 l) ≤
          Ern.ConcurrencyModel.capRank (Ern.ConcurrencyModel.cap st'.fst st'.snd.fst 1 l)
Ern.ControlFlow.B7.WitRights.lpP : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitRights.envL : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitRights.sL : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitRights.dependency_on_the_parameter_blocks_its_release_only : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitRights.lpP ++
        [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sL),
          Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 4)]) =
    (8, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.lpP ++
          [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sL),
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.depend 2 4),
            Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 4 [1])]) =
      (9, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitRights.lpP ++
            [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sL),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.depend 2 4),
              Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 4)]) =
        (8, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitRights.lpP ++
              [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sL),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.depend 2 4),
                Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term]) =
          (9, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.WitRights.lpP ++
                [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sL)
                    [(5, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.depend 2 4))])],
                  Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 4)]) =
            (8, Ern.ControlFlow.B7.Q7.refused) ∧
          Ern.ControlFlow.B7.Wit.obs
                (Ern.ControlFlow.B7.WitRights.lpP ++
                  [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sL)
                      [(5, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.depend 2 4))])],
                    Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 2 [2]),
                    Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 4)]) =
              (9, Ern.ControlFlow.B7.Q7.refused) ∧
            Ern.ControlFlow.B7.Wit.obs
                (Ern.ControlFlow.B7.WitRights.lpP ++
                  [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sL)
                      [(5, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.depend 2 4))])],
                    Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
                    Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 1 [1])]) =
              (10, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitRights.by1 : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitRights.dependency_taken_by_a_third_context_blocks_the_release : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitRights.by1 ++ [Ern.ControlFlow.B7.Wit.R 2 (Ern.ControlFlow.B4.KOp.release 6)]) =
    (12, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.by1 ++
          [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.enter [] [(none, 0)]),
            Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.depend 4 6)]) =
      (13, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.by1 ++
          [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.enter [] [(none, 0)]),
            Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.depend 4 6),
            Ern.ControlFlow.B7.Wit.R 2 (Ern.ControlFlow.B4.KOp.release 6)]) =
      (13, Ern.ControlFlow.B7.Q7.refused)
Ern.ControlFlow.B7.WitRights.sX : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitRights.moved_owner_is_refused_by_r1m : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitRights.owned1 ++
        [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3]),
          Ern.ControlFlow.B7.Wit.pl
            (Ern.ControlFlow.B7.elabSite
              (Ern.ControlFlow.B7.Wit.site [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1] [0]
                Ern.ControlFlow.B7.WitRights.envO)),
          Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])]) =
    (16, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.WitRights.r1m
      (Ern.ControlFlow.B7.WitRights.owned1 ++
        [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3]),
          Ern.ControlFlow.B7.Wit.pl
            (List.take 6
              (Ern.ControlFlow.B7.elabSite
                (Ern.ControlFlow.B7.Wit.site [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1] [0]
                  Ern.ControlFlow.B7.WitRights.envO)))])
      [] [(none, 0)] [(1, 4)] =
    false
Ern.ControlFlow.B7.WitRights.moved_by_call_is_refused_by_r1m : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitRights.owned1 ++
        [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),
          Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.enter [6] [(none, 0)]),
          Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.transfer 1 4),
          Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])]) =
    (13, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.owned1 ++
          [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.enter [6] [(none, 0)]),
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.transfer 1 4),
            Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit]) =
      (12, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.WitRights.r1mO4
          (Ern.ControlFlow.B7.WitRights.owned1 ++
            [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.enter [6] [(none, 0)])])
          0 1 3 =
        false ∧
      Ern.ControlFlow.B7.WitRights.r1mO4
          (Ern.ControlFlow.B7.WitRights.owned1 ++
            [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 5),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 1 [1] Ern.ControlFlow.B4.KMode.modify),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.enter [6] [(none, 0)])])
          0 1 3 =
        true
Ern.ControlFlow.B7.WitRights.owner_is_moved_while_the_creator_keeps_an_access_to_its_storage : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
          Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX)]) =
    (11, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.Wit.ownerP ++
          [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
            Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX),
            Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [3])]) =
      (11, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
              Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 4 [3]),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
              Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [3])]) =
        (14, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.WitRights.r1m
            (Ern.ControlFlow.B7.Wit.ownerP ++
              [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                Ern.ControlFlow.B7.Wit.pl (List.take 6 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX))])
            [] [(none, 0)] [(1, 4)] =
          false ∧
        Ern.ControlFlow.B7.WitRights.a1
              (Ern.ControlFlow.B7.Wit.ownerP ++
                [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                  Ern.ControlFlow.B7.Wit.pl
                    (List.take 7 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX))])
              1 [(4, Ern.MemoryModel.Access.Mode.modify)] =
            true ∧
          Ern.ControlFlow.B7.WitRights.a1
                (Ern.ControlFlow.B7.Wit.ownerP ++
                  [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                    Ern.ControlFlow.B7.Wit.pl
                      (List.take 7 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX))])
                1 [(4, Ern.MemoryModel.Access.Mode.modify), (3, Ern.MemoryModel.Access.Mode.observe)] =
              false ∧
            Ern.ControlFlow.B7.WitRights.r1m
                  (Ern.ControlFlow.B7.Wit.ownerP ++
                    [Ern.ControlFlow.B7.Wit.pl
                        (List.take 6 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX))])
                  [] [(none, 0)] [(1, 4)] =
                true ∧
              Ern.ControlFlow.B7.Wit.obs
                  (Ern.ControlFlow.B7.Wit.ownerP ++
                    [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX),
                      Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [3])]) =
                (11, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitRights.envC : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitRights.sC : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitRights.kept_origin_over_carried_storage_blocks_the_termination : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
          Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sC)]) =
    (14, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.Wit.ownerP ++
          [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
            Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sC),
            Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 7 [3])]) =
      (15, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
              Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sC),
              Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term]) =
        (14, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.Wit.ownerP ++
              [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sC),
                Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 7),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
                Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term]) =
          (17, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.WitRights.r1m
              (Ern.ControlFlow.B7.Wit.ownerP ++
                [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                  Ern.ControlFlow.B7.Wit.pl
                    (List.take 9 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sC))])
              [7] [(none, 0)] [(1, 4)] =
            false ∧
          Ern.ControlFlow.B7.WitRights.a1
              (Ern.ControlFlow.B7.Wit.ownerP ++
                [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                  Ern.ControlFlow.B7.Wit.pl
                    (List.take 10 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sC))])
              1 [(3, Ern.MemoryModel.Access.Mode.modify)] =
            true
Ern.ControlFlow.B7.WitRights.stored_passes_r1m : Ern.ControlFlow.B7.WitRights.r1m
    (Ern.ControlFlow.B7.WitRights.storedP ++
      [Ern.ControlFlow.B7.Wit.pl (List.take 9 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS))])
    [8] [(none, 0)] [(3, 5)] =
  true
Ern.ControlFlow.B7.WitRights.sLo : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitRights.creator_keeps_a_right_over_storage_owned_by_the_new_context : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
          Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sLo)]) =
    (13, Ern.ControlFlow.B7.Q7.done) ∧
  (Ern.ControlFlow.B7.Wit.finS
              (Ern.ControlFlow.B7.Wit.ownerP ++
                [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                  Ern.ControlFlow.B7.Wit.pl
                    (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sLo)])).flat.pframe
        3 =
      some 2 ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
              Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sLo),
              Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 3 [3])]) =
        (13, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.Wit.ownerP ++
              [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sLo),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 4 [3])]) =
          (14, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.Wit.ownerP ++
                [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                  Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sLo),
                  Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
                  Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 3 [3])]) =
            (15, Ern.ControlFlow.B7.Q7.done) ∧
          Ern.ControlFlow.B7.WitRights.r1m
                (Ern.ControlFlow.B7.Wit.ownerP ++
                  [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                    Ern.ControlFlow.B7.Wit.pl
                      (List.take 9 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sLo))])
                [] [(none, 0), (none, 0)] [(1, 4), (3, 5)] =
              false ∧
            Ern.ControlFlow.B7.WitRights.r1m
                (Ern.ControlFlow.B7.Wit.ownerP ++
                  [Ern.ControlFlow.B7.Wit.pl
                      (List.take 9
                        (Ern.ControlFlow.B7.elabSite
                          (Ern.ControlFlow.B7.Wit.site
                            [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1,
                              Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 3 3 1]
                            [0, 1] Ern.ControlFlow.B7.Wit.envXH [(none, 0), (none, 0)])))])
                [] [(none, 0), (none, 0)] [(1, 4), (3, 5)] =
              true
Ern.ControlFlow.B7.WitRights.launch_items : Ern.ControlFlow.B7.WitRights.launchIdx
      (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sS) =
    [9] ∧
  Ern.ControlFlow.B7.WitRights.launchIdx (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sR) = [9] ∧
    Ern.ControlFlow.B7.WitRights.launchIdx (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX) = [6] ∧
      Ern.ControlFlow.B7.WitRights.launchIdx (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sC) = [9] ∧
        Ern.ControlFlow.B7.WitRights.launchIdx (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sLo) = [9] ∧
          Ern.ControlFlow.B7.WitRights.launchIdx
                (Ern.ControlFlow.B7.elabSite
                  (Ern.ControlFlow.B7.Wit.site [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1] [0]
                    Ern.ControlFlow.B7.WitRights.envO)) =
              [6] ∧
            Ern.ControlFlow.B7.WitRights.launchIdx
                  (Ern.ControlFlow.B7.elabSite
                    (Ern.ControlFlow.B7.Wit.site [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1] [0]
                      Ern.ControlFlow.B7.WitRights.envS)) =
                [6] ∧
              Ern.ControlFlow.B7.WitRights.launchIdx
                  (Ern.ControlFlow.B7.elabSite
                    (Ern.ControlFlow.B7.Wit.site
                      [Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 1 1,
                        Ern.ControlFlow.B7.Wit.op Ern.ControlFlow.B7.Pos.moveValue 3 3 1]
                      [0, 1] Ern.ControlFlow.B7.Wit.envXH [(none, 0), (none, 0)])) =
                [9]
```

### `Ern.ControlFlow.B7.WitFrames`

```lean
Ern.ControlFlow.B7.WitFrames.labs : List Ern.ControlFlow.B7.Seg → List Ern.ConcurrencyModel.Label
Ern.ControlFlow.B7.WitFrames.pf : List Ern.ControlFlow.B7.Seg → Nat → Option Nat
Ern.ControlFlow.B7.WitFrames.ancF : List Ern.ControlFlow.B7.Seg → Nat → Nat → Bool
Ern.ControlFlow.B7.WitFrames.anch : List Ern.ControlFlow.B7.Seg → Bool
Ern.ControlFlow.B7.WitFrames.encap : ∀ (pm : Ern.ConcurrencyModel.ProviderMeta) (sc : List Ern.ControlFlow.B7.Seg),
  Ern.ConcurrencyModel.EncapsulatedTrace pm Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout
    (Ern.ConcurrencyModel.f0, [], []) (Ern.ControlFlow.B7.WitFrames.labs sc) (Ern.ControlFlow.B7.Wit.finS sc, [], [])
Ern.ControlFlow.B7.WitFrames.movedOwner : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.worker_keeps_its_right_when_the_owner_moves_to_another_context : ∀
  (pm : Ern.ConcurrencyModel.ProviderMeta),
  Ern.ControlFlow.B7.Wit.obs Ern.ControlFlow.B7.WitFrames.movedOwner = (15, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.WitFrames.pf Ern.ControlFlow.B7.WitFrames.movedOwner 3 = some 3 ∧
      Ern.ControlFlow.B7.WitFrames.ancF Ern.ControlFlow.B7.WitFrames.movedOwner 3 2 = false ∧
        Ern.ControlFlow.B7.WitFrames.ancF Ern.ControlFlow.B7.WitRights.owned1 1 2 = true ∧
          Ern.ControlFlow.B7.Wit.obs
                (Ern.ControlFlow.B7.WitFrames.movedOwner ++
                  [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])]) =
              (16, Ern.ControlFlow.B7.Q7.done) ∧
            Ern.ControlFlow.B7.Wit.obs
                  (Ern.ControlFlow.B7.WitFrames.movedOwner ++
                    [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 5 [3])]) =
                (16, Ern.ControlFlow.B7.Q7.done) ∧
              Ern.ControlFlow.B7.Wit.obs
                    (Ern.ControlFlow.B7.WitFrames.movedOwner ++
                      [Ern.ControlFlow.B7.Wit.R 2 (Ern.ControlFlow.B4.KOp.read 3 [3])]) =
                  (15, Ern.ControlFlow.B7.Q7.refused) ∧
                Ern.ControlFlow.B7.WitFrames.anch Ern.ControlFlow.B7.WitFrames.movedOwner = true ∧
                  Ern.ControlFlow.B7.WitFrames.anch
                        (Ern.ControlFlow.B7.WitFrames.movedOwner ++
                          [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])]) =
                      true ∧
                    Ern.ConcurrencyModel.EncapsulatedTrace pm Ern.ConcurrencyModel.kFrames
                      Ern.ConcurrencyModel.mutexLayout (Ern.ConcurrencyModel.f0, [], [])
                      (Ern.ControlFlow.B7.WitFrames.labs
                        (Ern.ControlFlow.B7.WitFrames.movedOwner ++
                          [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])]))
                      (Ern.ControlFlow.B7.Wit.finS
                          (Ern.ControlFlow.B7.WitFrames.movedOwner ++
                            [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])]),
                        [], [])
Ern.ControlFlow.B7.WitFrames.movedByCall : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.worker_keeps_its_right_when_the_owner_moves_into_a_callee_frame : ∀
  (pm : Ern.ConcurrencyModel.ProviderMeta),
  Ern.ControlFlow.B7.Wit.obs Ern.ControlFlow.B7.WitFrames.movedByCall = (12, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.WitFrames.pf Ern.ControlFlow.B7.WitFrames.movedByCall 3 = some 3 ∧
      Ern.ControlFlow.B7.WitFrames.ancF Ern.ControlFlow.B7.WitFrames.movedByCall 3 2 = false ∧
        Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.WitFrames.movedByCall ++
                [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])]) =
            (13, Ern.ControlFlow.B7.Q7.done) ∧
          Ern.ControlFlow.B7.Wit.obs
                (Ern.ControlFlow.B7.WitFrames.movedByCall ++ [Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit]) =
              (12, Ern.ControlFlow.B7.Q7.refused) ∧
            Ern.ControlFlow.B7.WitFrames.anch Ern.ControlFlow.B7.WitFrames.movedByCall = true ∧
              Ern.ControlFlow.B7.WitFrames.anch
                    (Ern.ControlFlow.B7.WitFrames.movedByCall ++
                      [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])]) =
                  true ∧
                Ern.ConcurrencyModel.EncapsulatedTrace pm Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout
                  (Ern.ConcurrencyModel.f0, [], [])
                  (Ern.ControlFlow.B7.WitFrames.labs
                    (Ern.ControlFlow.B7.WitFrames.movedByCall ++
                      [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])]))
                  (Ern.ControlFlow.B7.Wit.finS
                      (Ern.ControlFlow.B7.WitFrames.movedByCall ++
                        [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [3])]),
                    [], [])
Ern.ControlFlow.B7.WitFrames.mailP : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.envM : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitFrames.mailSite1 : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitFrames.mailSite2 : Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitFrames.mailbox : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.posted : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.postedRel : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.worker_reads_a_local_of_a_context_created_after_it : ∀
  (pm : Ern.ConcurrencyModel.ProviderMeta),
  Ern.ControlFlow.B7.Wit.obs Ern.ControlFlow.B7.WitFrames.mailbox = (19, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs Ern.ControlFlow.B7.WitFrames.posted = (22, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitFrames.posted ++ [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 14 [6])]) =
          (22, Ern.ControlFlow.B7.Q7.refused) ∧
        Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.WitFrames.posted ++
                [Ern.ControlFlow.B7.Wit.R 2 (Ern.ControlFlow.B4.KOp.release 10),
                  Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 14 [6])]) =
            (23, Ern.ControlFlow.B7.Q7.refused) ∧
          Ern.ControlFlow.B7.Wit.obs
                (Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel ++
                  [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 14 [6])]) =
              (25, Ern.ControlFlow.B7.Q7.done) ∧
            Ern.ControlFlow.B7.Wit.obs
                  (Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel ++
                    [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 14 [6])]) =
                (24, Ern.ControlFlow.B7.Q7.refused) ∧
              Ern.ControlFlow.B7.WitFrames.pf
                    (Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel) 6 =
                  some 3 ∧
                Ern.ControlFlow.B7.WitFrames.ancF
                      (Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel) 3 2 =
                    false ∧
                  Ern.ControlFlow.B7.Wit.obs
                        (Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel ++
                          [Ern.ControlFlow.B7.Wit.R 2 (Ern.ControlFlow.B4.KOp.write 13 [6])]) =
                      (24, Ern.ControlFlow.B7.Q7.refused) ∧
                    Ern.ControlFlow.B7.Wit.obs
                          (Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel ++
                            [Ern.ControlFlow.B7.Seg.req 2 Ern.ControlFlow.B7.Req.term]) =
                        (24, Ern.ControlFlow.B7.Q7.refused) ∧
                      Ern.ControlFlow.B7.WitFrames.anch
                            (Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel) =
                          true ∧
                        Ern.ConcurrencyModel.EncapsulatedTrace pm Ern.ConcurrencyModel.kFrames
                          Ern.ConcurrencyModel.mutexLayout (Ern.ConcurrencyModel.f0, [], [])
                          (Ern.ControlFlow.B7.WitFrames.labs
                            (Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel ++
                              [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 14 [6])]))
                          (Ern.ControlFlow.B7.Wit.finS
                              (Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel ++
                                [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 14 [6])]),
                            [], [])
Ern.ControlFlow.B7.WitFrames.posted_is_refused_by_r1m : Ern.ControlFlow.B7.WitRights.launchIdx
      (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite2) =
    [9] ∧
  Ern.ControlFlow.B7.WitRights.r1m
        (Ern.ControlFlow.B7.WitFrames.mailP ++
          [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite1),
            Ern.ControlFlow.B7.Wit.pl
              (List.take 9 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite2))])
        [10] [(none, 0), (none, 0)] [(1, 5)] =
      false ∧
    (have s :=
          Ern.ControlFlow.B7.Wit.finS
            (Ern.ControlFlow.B7.WitFrames.mailP ++
              [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite1),
                Ern.ControlFlow.B7.Wit.pl
                  (List.take 9 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite2))]);
        decide
          (Ern.ControlFlow.B7.r1mTransfers 0 s.nF (Ern.ConcurrencyModel.spawnCreate s 0 [(none, 0), (none, 0)])
            [(1, 5)])) =
        false ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitFrames.mailP ++
              [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite1),
                Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 7),
                Ern.ControlFlow.B7.Wit.pl
                  (List.take 9 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite2))]) =
          (18, Ern.ControlFlow.B7.Q7.done) ∧
        (have s :=
              Ern.ControlFlow.B7.Wit.finS
                (Ern.ControlFlow.B7.WitFrames.mailP ++
                  [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite1),
                    Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 7),
                    Ern.ControlFlow.B7.Wit.pl
                      (List.take 9 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite2))]);
            decide
              (Ern.ControlFlow.B7.r1mTransfers 0 s.nF (Ern.ConcurrencyModel.spawnCreate s 0 [(none, 0), (none, 0)])
                [(1, 5)])) =
            true ∧
          Ern.ControlFlow.B7.WitRights.r1m
              (Ern.ControlFlow.B7.WitFrames.mailP ++
                [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite1),
                  Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 7),
                  Ern.ControlFlow.B7.Wit.pl
                    (List.take 9 (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitFrames.mailSite2))])
              [10] [(none, 0), (none, 0)] [(1, 5)] =
            false
Ern.ControlFlow.B7.WitFrames.localView : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.access_to_a_local_is_not_stored_above_its_frame : Ern.ControlFlow.B7.Wit.obs
      Ern.ControlFlow.B7.WitFrames.localView =
    (3, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.localView ++ [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.store 3 0)]) =
      (3, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.localView ++ [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.store 3 2)]) =
      (4, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitFrames.lentP : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.envLt : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitFrames.lent : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.release_alone_gives_the_right_back : Ern.ControlFlow.B7.Wit.obs
      Ern.ControlFlow.B7.WitFrames.lent =
    (7, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.lent ++ [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.read 1 [1])]) =
      (7, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.lent ++
            [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 3),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.read 1 [1])]) =
        (9, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.lent ++
            [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 3),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 1 [1])]) =
        (9, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitFrames.creating_frame_does_not_exit_under_a_surviving_access_to_its_local : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitFrames.lent ++ [Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit]) =
    (7, Ern.ControlFlow.B7.Q7.refused) ∧
  Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitFrames.lent ++
        [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 3),
          Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit]) =
    (9, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitFrames.relayed : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.child_survives_the_creating_frame_on_a_surviving_origin : Ern.ControlFlow.B7.Wit.obs
      Ern.ControlFlow.B7.WitFrames.relayed =
    (6, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.relayed ++ [Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit]) =
      (7, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.relayed ++
            [Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit,
              Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 3 [0])]) =
        (8, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitFrames.relayed ++
              [Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit,
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 0 [0])]) =
          (7, Ern.ControlFlow.B7.Q7.refused) ∧
        Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitFrames.relayed ++
              [Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit,
                Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 3),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 0 [0])]) =
          (9, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitFrames.handleP : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.envH : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitFrames.lentByHandle : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.handle_keeps_the_loan_after_the_termination_of_the_task : Ern.ControlFlow.B7.Wit.obs
      Ern.ControlFlow.B7.WitFrames.lentByHandle =
    (9, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.lentByHandle ++ [Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit]) =
      (9, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
            [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 3 [1])]) =
        (9, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitFrames.lentByHandle ++ [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term]) =
          (10, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
                [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
                  Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.read 1 [1])]) =
            (10, Ern.ControlFlow.B7.Q7.refused) ∧
          Ern.ControlFlow.B7.Wit.obs
                (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
                  [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
                    Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 1 [1])]) =
              (10, Ern.ControlFlow.B7.Q7.refused) ∧
            Ern.ControlFlow.B7.Wit.obs
                  (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
                    [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
                      Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 3 [1])]) =
                (11, Ern.ControlFlow.B7.Q7.done) ∧
              Ern.ControlFlow.B7.Wit.obs
                    (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
                      [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
                        Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 3),
                        Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 1 [1])]) =
                  (12, Ern.ControlFlow.B7.Q7.done) ∧
                Ern.ControlFlow.B7.Wit.obs
                    (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
                      [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
                        Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit]) =
                  (11, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitFrames.without_the_handle_the_right_is_back_at_termination : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitFrames.lent ++ [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term]) =
    (8, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitFrames.lent ++
        [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
          Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 1 [1])]) =
    (9, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitFrames.delegation : Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.delegated : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.observed_completion_does_not_give_the_release : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitFrames.lentByHandle ++ [Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1)]) =
    (9, Ern.ControlFlow.B7.Q7.wait) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.delegated ++ [Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1)]) =
      (15, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.delegated ++
            [Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 3)]) =
        (15, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitFrames.delegated ++
              [Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1),
                Ern.ControlFlow.B7.Wit.R 2 (Ern.ControlFlow.B4.KOp.write 7 [1])]) =
          (16, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.WitFrames.delegated ++
                [Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 2)]) =
            (14, Ern.ControlFlow.B7.Q7.wait) ∧
          Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.WitFrames.delegated ++
                [Ern.ControlFlow.B7.Seg.req 2 Ern.ControlFlow.B7.Req.term,
                  Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 2),
                  Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1),
                  Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 3),
                  Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 1 [1])]) =
            (19, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitFrames.releasedDelegate : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.delegate_that_released_is_never_observed : Ern.ControlFlow.B7.Wit.obs
      Ern.ControlFlow.B7.WitFrames.releasedDelegate =
    (19, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitFrames.releasedDelegate ++
        [Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 2)]) =
    (19, Ern.ControlFlow.B7.Q7.wait)
Ern.ControlFlow.B7.WitFrames.slotP : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.envSl : Ern.ControlFlow.B7.Env
Ern.ControlFlow.B7.WitFrames.lentWithSlot : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.viewLeft : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.view_left_in_the_storage_of_the_creator : Ern.ControlFlow.B7.Wit.obs
      Ern.ControlFlow.B7.WitFrames.viewLeft =
    (15, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.viewLeft ++ [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4)]) =
      (15, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.viewLeft ++ [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.read 9 [1])]) =
        (16, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitFrames.viewLeft ++
              [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 1 [1])]) =
          (15, Ern.ControlFlow.B7.Q7.refused) ∧
        Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.WitFrames.viewLeft ++
              [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 9),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 1 [1])]) =
          (18, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitFrames.dependencyLeft : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.dependency_left_in_the_storage_of_the_creator : Ern.ControlFlow.B7.Wit.obs
      Ern.ControlFlow.B7.WitFrames.dependencyLeft =
    (15, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.dependencyLeft ++
          [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4)]) =
      (15, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.dependencyLeft ++
            [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 3 [3]),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4)]) =
        (16, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.dependencyLeft ++ [Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit]) =
        (16, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitFrames.stranger : List Ern.ControlFlow.B7.Seg
Ern.ControlFlow.B7.WitFrames.dependency_taken_by_identity_blocks_the_release_of_the_handle : Ern.ControlFlow.B7.Wit.obs
      Ern.ControlFlow.B7.WitFrames.stranger =
    (12, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.stranger ++
          [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
            Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1),
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 3)]) =
      (14, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.stranger ++
            [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
              Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1),
              Ern.ControlFlow.B7.Seg.req 2 Ern.ControlFlow.B7.Req.term,
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 3)]) =
        (16, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.lentWithSlot ++
            [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 8 [3]),
              Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.depend 3 4),
              Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
              Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4)]) =
        (15, Ern.ControlFlow.B7.Q7.refused)
Ern.ControlFlow.B7.WitFrames.runs_of_the_negatives_are_encapsulated_traces : ∀ (pm : Ern.ConcurrencyModel.ProviderMeta),
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel ++
          [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 14 [6])]) =
      (25, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.Wit.ownerP ++
            [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
              Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 4 [3]),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
              Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [3])]) =
        (14, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.Wit.obs
            (Ern.ControlFlow.B7.Wit.ownerP ++
              [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sLo),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 4 [3]),
                Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
                Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [3])]) =
          (16, Ern.ControlFlow.B7.Q7.done) ∧
        Ern.ControlFlow.B7.Wit.obs
              (Ern.ControlFlow.B7.Wit.ownerP ++
                [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.Wit.elabRetired Ern.ControlFlow.B7.WitLaunch.siteU)
                    [(10, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 7 [3]))])],
                  Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [3])]) =
            (15, Ern.ControlFlow.B7.Q7.done) ∧
          Ern.ControlFlow.B7.Wit.obs Ern.ControlFlow.B7.WitFrames.releasedDelegate = (19, Ern.ControlFlow.B7.Q7.done) ∧
            ∀ (sc : List Ern.ControlFlow.B7.Seg),
              sc ∈
                  [Ern.ControlFlow.B7.WitFrames.posted ++ Ern.ControlFlow.B7.WitFrames.postedRel ++
                      [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 14 [6])],
                    Ern.ControlFlow.B7.Wit.ownerP ++
                      [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                        Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX),
                        Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 4 [3]),
                        Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
                        Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [3])],
                    Ern.ControlFlow.B7.Wit.ownerP ++
                      [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
                        Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sLo),
                        Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.write 4 [3]),
                        Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
                        Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [3])],
                    Ern.ControlFlow.B7.Wit.ownerP ++
                      [Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.Wit.elabRetired Ern.ControlFlow.B7.WitLaunch.siteU)
                          [(10, [(0, Ern.ControlFlow.B7.Req.k (Ern.ControlFlow.B4.KOp.write 7 [3]))])],
                        Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [3])],
                    Ern.ControlFlow.B7.WitFrames.releasedDelegate] →
                Ern.ConcurrencyModel.EncapsulatedTrace pm Ern.ConcurrencyModel.kFrames Ern.ConcurrencyModel.mutexLayout
                  (Ern.ConcurrencyModel.f0, [], []) (Ern.ControlFlow.B7.WitFrames.labs sc)
                  (Ern.ControlFlow.B7.Wit.finS sc, [], [])
```

### `Ern.ControlFlow.B7.WitControls`

```lean
Ern.ControlFlow.B7.WitControls.release_of_the_parameter_under_a_kept_observation : Ern.ControlFlow.B7.Wit.capF
      (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.observe) 1 1 =
    some Ern.MemoryModel.Access.Mode.observe ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.observe ++
          [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [1]),
            Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 3)]) =
      (8, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.kd Ern.ControlFlow.B4.KMode.observe ++
          [Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.read 3 [1]),
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 4),
            Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.release 3)]) =
      (10, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitControls.release_of_the_handle_from_a_nested_frame : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
        [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
          Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.enter [] []),
          Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1)]) =
    (12, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.capF
        (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
          [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.enter [] []),
            Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1)])
        0 1 =
      some Ern.MemoryModel.Access.Mode.modify ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
            [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.enter [] []),
              Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1),
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 3)]) =
        (12, Ern.ControlFlow.B7.Q7.refused) ∧
      Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
            [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.enter [] []),
              Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1),
              Ern.ControlFlow.B7.Wit.R 0 Ern.ControlFlow.B4.KOp.exit,
              Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 3)]) =
        (14, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitControls.release_of_the_handle_under_an_observation_of_its_holder : Ern.ControlFlow.B7.Wit.obs
      (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
        [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
          Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 2 [2] Ern.ControlFlow.B4.KMode.observe),
          Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1)]) =
    (12, Ern.ControlFlow.B7.Q7.done) ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
          [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 2 [2] Ern.ControlFlow.B4.KMode.observe),
            Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1),
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 3)]) =
      (12, Ern.ControlFlow.B7.Q7.refused) ∧
    Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitFrames.lentByHandle ++
          [Ern.ControlFlow.B7.Seg.req 1 Ern.ControlFlow.B7.Req.term,
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 2 [2] Ern.ControlFlow.B4.KMode.observe),
            Ern.ControlFlow.B7.Seg.req 0 (Ern.ControlFlow.B7.Req.join 1),
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 6),
            Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.release 3)]) =
      (14, Ern.ControlFlow.B7.Q7.done)
Ern.ControlFlow.B7.WitControls.movedWithHolder : List Nat → Ern.ControlFlow.B7.Site
Ern.ControlFlow.B7.WitControls.holder_moved_with_its_owner : Ern.ControlFlow.B7.WitRights.launchIdx
      (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [0, 1])) =
    [10] ∧
  Ern.ControlFlow.B7.Wit.obs
        (Ern.ControlFlow.B7.WitRights.storedP ++
          [Ern.ControlFlow.B7.Wit.pl
              (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [0, 1]))]) =
      (17, Ern.ControlFlow.B7.Q7.done) ∧
    Ern.ControlFlow.B7.Wit.obs
          (Ern.ControlFlow.B7.WitRights.storedP ++
            [Ern.ControlFlow.B7.Wit.pl
                (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [1, 0]))]) =
        (17, Ern.ControlFlow.B7.Q7.done) ∧
      Ern.ControlFlow.B7.WitFrames.anch
            (Ern.ControlFlow.B7.WitRights.storedP ++
              [Ern.ControlFlow.B7.Wit.pl
                  (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [0, 1]))]) =
          true ∧
        Ern.ControlFlow.B7.WitFrames.anch
              (Ern.ControlFlow.B7.WitRights.storedP ++
                [Ern.ControlFlow.B7.Wit.pl
                    (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [1, 0]))]) =
            true ∧
          Ern.ControlFlow.B7.Wit.capF
                (Ern.ControlFlow.B7.WitRights.storedP ++
                  [Ern.ControlFlow.B7.Wit.pl
                      (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [0, 1]))])
                1 4 =
              some Ern.MemoryModel.Access.Mode.modify ∧
            Ern.ControlFlow.B7.Wit.capF
                  (Ern.ControlFlow.B7.WitRights.storedP ++
                    [Ern.ControlFlow.B7.Wit.pl
                        (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [1, 0]))])
                  1 4 =
                some Ern.MemoryModel.Access.Mode.modify ∧
              Ern.ControlFlow.B7.Wit.obs
                    (Ern.ControlFlow.B7.WitRights.storedP ++
                      [Ern.ControlFlow.B7.Wit.pl
                          (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [0, 1])),
                        Ern.ControlFlow.B7.Wit.R 1 (Ern.ControlFlow.B4.KOp.write 5 [4])]) =
                  (18, Ern.ControlFlow.B7.Q7.done) ∧
                Ern.ControlFlow.B7.WitRights.r1m
                    (Ern.ControlFlow.B7.WitRights.storedP ++
                      [Ern.ControlFlow.B7.Wit.pl
                          (List.take 10
                            (Ern.ControlFlow.B7.elabSite (Ern.ControlFlow.B7.WitControls.movedWithHolder [0, 1])))])
                    [] [(none, 0), (none, 0)] [(1, 5), (2, 6)] =
                  true
Ern.ControlFlow.B7.WitControls.capabilities_of_retained : Ern.ControlFlow.B7.Wit.capF
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
          Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX)])
      1 3 =
    none ∧
  Ern.ControlFlow.B7.Wit.capF
      (Ern.ControlFlow.B7.Wit.ownerP ++
        [Ern.ControlFlow.B7.Wit.R 0 (Ern.ControlFlow.B4.KOp.derive 3 [3] Ern.ControlFlow.B4.KMode.modify),
          Ern.ControlFlow.B7.Wit.pl (Ern.ControlFlow.B7.elabSite Ern.ControlFlow.B7.WitRights.sX)])
      1 4 =
    some Ern.MemoryModel.Access.Mode.modify
```

## Annexe B — théorèmes de la base réutilisés

Les 51 théorèmes de la base employés directement par la valeur d'au moins un théorème de B7. La liste vient d'un script hors dépôt qui lit les constantes des preuves dans l'environnement de `H7`. Pour chacun : énoncé élaboré (`#check @`) et `#print axioms`.

Ensembles : 41 `[propext, Quot.sound]`, 8 `[propext]`, 2 sans axiome. Aucun n'emploie `Classical.choice`.

```lean

@Ern.ConcurrencyModel.EncapsulatedTrace.snoc : ∀ {pm : Ern.ConcurrencyModel.ProviderMeta}
  {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout}
  {st st₁ st₂ : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}
  {lbls : List Ern.ConcurrencyModel.Label} {lbl : Ern.ConcurrencyModel.Label},
  Ern.ConcurrencyModel.EncapsulatedTrace pm ks L st lbls st₁ →
    Ern.ConcurrencyModel.EncapStep pm ks L st₁ lbl st₂ →
      Ern.ConcurrencyModel.LStep ks L lbl st₁ st₂ →
        Ern.ConcurrencyModel.EncapsulatedTrace pm ks L st (lbls ++ [lbl]) st₂
'Ern.ConcurrencyModel.EncapsulatedTrace.snoc' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.EnterPreC.callerLive : ∀ {s : Ern.ConcurrencyModel.SC} {c : Nat} {ps : List Nat}
  {ls : Ern.MemoryModel.Access.LocalShape}, Ern.ConcurrencyModel.EnterPreC s c ps ls → s.stk c ≠ []
'Ern.ConcurrencyModel.EnterPreC.callerLive' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.ExitPreC.hasCaller : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c : Nat},
  Ern.ConcurrencyModel.ExitPreC k s c → (s.stk c).tail ≠ []
'Ern.ConcurrencyModel.ExitPreC.hasCaller' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.FramesC.nodup : ∀ {s : Ern.ConcurrencyModel.SC}, Ern.ConcurrencyModel.FramesC s → s.frames.Nodup
'Ern.ConcurrencyModel.FramesC.nodup' depends on axioms: [propext]

@Ern.ConcurrencyModel.PreservationAux.enter_stk : ∀ {s : Ern.ConcurrencyModel.SC} {c : Nat} {ps : List Nat}
  {ls : Ern.MemoryModel.Access.LocalShape},
  s.stk c ≠ [] →
    ∀ (i : Nat), (Ern.ConcurrencyModel.enterEffC s c ps ls).stk i = if i = c then s.nF :: s.stk c else s.stk i
'Ern.ConcurrencyModel.PreservationAux.enter_stk' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.PreservationAux.spawn_stk : ∀ {s : Ern.ConcurrencyModel.SC} {c : Nat} {ps : List Nat}
  {ls : Ern.MemoryModel.Access.LocalShape} (i : Nat),
  (Ern.ConcurrencyModel.spawnEff s c ps ls).stk i =
    if i < s.C.length then s.stk i else if i = s.C.length then [s.nF] else []
'Ern.ConcurrencyModel.PreservationAux.spawn_stk' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.ReparentAux.Pop.stk : ∀ {s s' : Ern.ConcurrencyModel.SC} {c f p : Nat},
  Ern.ConcurrencyModel.ReparentAux.Pop s s' c f p → ∀ (d : Nat), s'.stk d = if d = c then (s.stk c).tail else s.stk d
'Ern.ConcurrencyModel.ReparentAux.Pop.stk' depends on axioms: [propext]

@Ern.ConcurrencyModel.ReparentAux.parC_of_mem : ∀ {s : Ern.ConcurrencyModel.SC},
  s.frames.Nodup → ∀ {f d : Nat}, f ∈ s.stk d → s.parC f = Ern.ConcurrencyModel.parIn (s.ctxParent d) f (s.stk d)
'Ern.ConcurrencyModel.ReparentAux.parC_of_mem' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SC.view_top : ∀ {s : Ern.ConcurrencyModel.SC} {c f : Nat} {rest : List Nat},
  s.stk c = f :: rest → (s.view c).top = f
'Ern.ConcurrencyModel.SC.view_top' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.anchorOrder : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c : Nat}
  {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs →
    Ern.ConcurrencyModel.AnchorOrderC (Ern.ConcurrencyModel.spawnValEff s c ps ls vs)
'Ern.ConcurrencyModel.SpawnValPre.anchorOrder' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.anchorOrderHeld : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC}
  {c : Nat} {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs →
    Ern.ConcurrencyModel.AnchorOrderHeldC (Ern.ConcurrencyModel.spawnValEff s c ps ls vs)
'Ern.ConcurrencyModel.SpawnValPre.anchorOrderHeld' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.creatorLive : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c : Nat}
  {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs → s.stk c ≠ []
'Ern.ConcurrencyModel.SpawnValPre.creatorLive' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.dstUsableAfter : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC}
  {c : Nat} {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs →
    ∀ (v : Nat × Nat), v ∈ vs → (Ern.ConcurrencyModel.spawnValEff s c ps ls vs).flat.Usable v.snd
'Ern.ConcurrencyModel.SpawnValPre.dstUsableAfter' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.freshDst : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c : Nat}
  {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs →
    ∀ (v : Nat × Nat), v ∈ vs → Ern.ConcurrencyModel.FreshRootLocal s ls v.snd
'Ern.ConcurrencyModel.SpawnValPre.freshDst' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.localsOK : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c : Nat}
  {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs → Ern.MemoryModel.Access.ShapeOK s.P.length ls.toShape
'Ern.ConcurrencyModel.SpawnValPre.localsOK' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.originHidden : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC}
  {c : Nat} {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs →
    ∀ (p : Nat),
      p ∈ ps →
        Ern.MemoryModel.Access.ParamOriginHidden ((Ern.ConcurrencyModel.spawnValEff s c ps ls vs).view s.C.length) p
'Ern.ConcurrencyModel.SpawnValPre.originHidden' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.params : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c : Nat}
  {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs →
    ∀ (a : Nat),
      a ∈ ps →
        Ern.MemoryModel.Access.OptP (s.view c).A[a]?
          (fun y => y.active = true ∧ y.holder = Ern.MemoryModel.Access.Holder.frame (s.view c).top ∧ y.origin ≠ none)
          False
'Ern.ConcurrencyModel.SpawnValPre.params' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.paramsApart : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c : Nat}
  {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs →
    ∀ (a : Nat),
      a ∈ ps →
        ∀ (v : Nat × Nat), v ∈ vs → ∀ (l : Nat), l ∈ (s.view c).afp a → ¬l ∈ Ern.MemoryModel.Access.footprint s.P v.fst
'Ern.ConcurrencyModel.SpawnValPre.paramsApart' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.paramsAtYield : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC}
  {c : Nat} {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs →
    ∀ (a : Nat),
      a ∈ ps →
        Ern.MemoryModel.Access.OptP
          ((Ern.ConcurrencyModel.transfersEff c (Ern.ConcurrencyModel.spawnCreate s c ls) vs).view c).A[a]?
          (fun y =>
            y.active = true ∧
              y.holder =
                  Ern.MemoryModel.Access.Holder.frame
                    ((Ern.ConcurrencyModel.transfersEff c (Ern.ConcurrencyModel.spawnCreate s c ls) vs).view c).top ∧
                y.origin ≠ none)
          False
'Ern.ConcurrencyModel.SpawnValPre.paramsAtYield' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.SpawnValPre.transfers : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c : Nat}
  {ps : List Nat} {ls : Ern.MemoryModel.Access.LocalShape} {vs : List (Nat × Nat)},
  Ern.ConcurrencyModel.SpawnValPre k s c ps ls vs →
    Ern.ConcurrencyModel.ValTransfersPre k (Ern.ConcurrencyModel.spawnValEff s c ps ls vs).flat c
      (Ern.ConcurrencyModel.spawnCreate s c ls) vs
'Ern.ConcurrencyModel.SpawnValPre.transfers' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.TermPre.hasParent : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c : Nat},
  Ern.ConcurrencyModel.TermPre k s c →
    Ern.MemoryModel.Access.OptP (s.ctxParent c) (fun p => p ∈ s.frames ∧ ¬p ∈ s.stk c) False
'Ern.ConcurrencyModel.TermPre.hasParent' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.TermPre.initialOnly : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC} {c : Nat},
  Ern.ConcurrencyModel.TermPre k s c → (s.stk c).length = 1
'Ern.ConcurrencyModel.TermPre.initialOnly' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.allows_present : ∀ {e : Option Ern.MemoryModel.Access.Mode} {m : Ern.MemoryModel.Access.Mode},
  Ern.MemoryModel.Access.Allows e m → e ≠ none
'Ern.ConcurrencyModel.allows_present' does not depend on any axioms

@Ern.ConcurrencyModel.cap_present : ∀ {s : Ern.ConcurrencyModel.SC} {reg : Ern.ConcurrencyModel.SyncReg} {c l : Nat},
  Ern.ConcurrencyModel.cap s reg c l ≠ none → ∃ m, Ern.ConcurrencyModel.CapAt s reg c l m
'Ern.ConcurrencyModel.cap_present' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.cas_ok_cases : ∀ {ks : Ern.ConcurrencyModel.KShared} {s s' : Ern.ConcurrencyModel.SC}
  {c a l : Nat} {succ fail : Ern.ConcurrencyModel.MemOrder} {br : Ern.ConcurrencyModel.CasBranch},
  Ern.ConcurrencyModel.CasStep ks s c a l succ fail br (Ern.MemoryModel.Access.Outcome3.ok s') →
    Ern.ConcurrencyModel.opStepC ks.toK (Ern.MemoryModel.Access.KernelOp.writeShared a [l]) c s
        (Ern.MemoryModel.Access.Outcome3.ok s') ∨
      s' = s
'Ern.ConcurrencyModel.cas_ok_cases' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.eff_present : ∀ {t : Ern.MemoryModel.Access.S3} {y l : Nat},
  Ern.MemoryModel.Access.effective t y l ≠ none →
    ∃ z,
      t.A[y]? = some z ∧
        z.active = true ∧ l ∈ z.footprint ∧ ¬Ern.MemoryModel.Access.Mode.modify ∈ Ern.MemoryModel.Access.descModes t y l
'Ern.ConcurrencyModel.eff_present' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.exitEffC_pop : ∀ {s : Ern.ConcurrencyModel.SC} {c : Nat},
  s.frames.Nodup →
    (s.stk c).tail ≠ [] →
      Ern.ConcurrencyModel.ReparentAux.Pop s (Ern.ConcurrencyModel.exitEffC s c) c ((s.stk c).headD 0)
        ((s.stk c).tail.headD 0)
'Ern.ConcurrencyModel.exitEffC_pop' depends on axioms: [propext, Quot.sound]

Ern.ConcurrencyModel.frameStatics_ok : Ern.MemoryModel.Access.StaticsOK Ern.ConcurrencyModel.frameStatics
'Ern.ConcurrencyModel.frameStatics_ok' depends on axioms: [propext]

@Ern.ConcurrencyModel.getLast?_tail : ∀ {l : List Nat}, l.tail ≠ [] → l.tail.getLast? = l.getLast?
'Ern.ConcurrencyModel.getLast?_tail' depends on axioms: [propext]

@Ern.ConcurrencyModel.init_inv : ∀ {k : Ern.MemoryModel.Access.K} {statics : Ern.MemoryModel.Access.Statics},
  Ern.MemoryModel.Access.DDSound k →
    Ern.MemoryModel.Access.StaticsOK statics →
      ∀ (L : Ern.ConcurrencyModel.MutexLayout),
        Ern.ConcurrencyModel.KInvCA (Ern.ConcurrencyModel.SC.ofS3 (Ern.MemoryModel.Access.S3.init statics)) ∧
          Ern.ConcurrencyModel.LibInv L (Ern.ConcurrencyModel.SC.ofS3 (Ern.MemoryModel.Access.S3.init statics), [], [])
'Ern.ConcurrencyModel.init_inv' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.issueStepC_ok : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC}
  {ar : Ern.ConcurrencyModel.ArenaReg} {c i : Nat} {region : List Nat} {dst : Nat}
  {st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.ArenaReg},
  Ern.ConcurrencyModel.IssueStepC k s ar c i region dst (Ern.MemoryModel.Access.Outcome3.ok st') →
    ∃ E s₁,
      ar[i]? = some E ∧
        Ern.MemoryModel.Arena.IssueStatic (s.view c) E region dst ∧
          Ern.MemoryModel.Arena.Avail E region ∧
            Ern.ConcurrencyModel.opStepC k (Ern.MemoryModel.Access.KernelOp.split E.internal [region]) c s
                (Ern.MemoryModel.Access.Outcome3.ok s₁) ∧
              Ern.ConcurrencyModel.opStepC k (Ern.MemoryModel.Access.KernelOp.store s.A.length dst) c s₁
                  (Ern.MemoryModel.Access.Outcome3.ok st'.fst) ∧
                st'.snd = List.set ar i (Ern.MemoryModel.Arena.issueMeta s.flat E region)
'Ern.ConcurrencyModel.issueStepC_ok' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.local_loss : ∀ {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared}
  {L : Ern.ConcurrencyModel.MutexLayout} {statics : Ern.MemoryModel.Access.Statics}
  {lbls : List Ern.ConcurrencyModel.Label}
  {st st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}
  {lbl : Ern.ConcurrencyModel.Label},
  Ern.MemoryModel.Access.DDSound ks.toK →
    Ern.MemoryModel.Access.StaticsOK statics →
      Ern.ConcurrencyModel.EncapsulatedTrace pm ks L
          (Ern.ConcurrencyModel.SC.ofS3 (Ern.MemoryModel.Access.S3.init statics), [], []) lbls st →
        Ern.ConcurrencyModel.EncapStep pm ks L st lbl st' →
          Ern.ConcurrencyModel.LStep ks L lbl st st' →
            ∀ (c l : Nat),
              Ern.ConcurrencyModel.capRank (Ern.ConcurrencyModel.cap st'.fst st'.snd.fst c l) <
                  Ern.ConcurrencyModel.capRank (Ern.ConcurrencyModel.cap st.fst st.snd.fst c l) →
                lbl.requester = c
'Ern.ConcurrencyModel.local_loss' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.lrun_kInvCA : ∀ {ks : Ern.ConcurrencyModel.KShared} {L : Ern.ConcurrencyModel.MutexLayout}
  {st st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.SyncReg × Ern.ConcurrencyModel.ArenaReg}
  {lbls : List Ern.ConcurrencyModel.Label},
  Ern.MemoryModel.Access.DDSound ks.toK →
    Ern.ConcurrencyModel.LRun ks L st lbls st' →
      Ern.ConcurrencyModel.KInvCA st.fst → Ern.ConcurrencyModel.KInvCA st'.fst
'Ern.ConcurrencyModel.lrun_kInvCA' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.newArenaStepC_ok : ∀ {s : Ern.ConcurrencyModel.SC} {reg : Ern.ConcurrencyModel.SyncReg}
  {ar : Ern.ConcurrencyModel.ArenaReg} {c st i : Nat} {st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.ArenaReg},
  Ern.ConcurrencyModel.NewArenaStepC s reg ar c st i (Ern.MemoryModel.Access.Outcome3.ok st') →
    s.Live c ∧
      Ern.ConcurrencyModel.NewArenaPreC s reg ar c st i ∧
        st' =
          (s,
            ar ++
              [{ storage := st, internal := i, available := Ern.MemoryModel.Access.footprint s.P st, issued := [] }])
'Ern.ConcurrencyModel.newArenaStepC_ok' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.opStepC_stk : ∀ {k : Ern.MemoryModel.Access.K} {op : Ern.MemoryModel.Access.KernelOp} {c : Nat}
  {s s' : Ern.ConcurrencyModel.SC},
  (∀ (ps : List Nat) (ls : Ern.MemoryModel.Access.LocalShape), op ≠ Ern.MemoryModel.Access.KernelOp.enter ps ls) →
    op ≠ Ern.MemoryModel.Access.KernelOp.exit →
      Ern.ConcurrencyModel.opStepC k op c s (Ern.MemoryModel.Access.Outcome3.ok s') → ∀ (d : Nat), s'.stk d = s.stk d
'Ern.ConcurrencyModel.opStepC_stk' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.resetStepC_ok : ∀ {k : Ern.MemoryModel.Access.K} {s : Ern.ConcurrencyModel.SC}
  {ar : Ern.ConcurrencyModel.ArenaReg} {c i : Nat} {st' : Ern.ConcurrencyModel.SC × Ern.ConcurrencyModel.ArenaReg},
  Ern.ConcurrencyModel.ResetStepC s ar c i (Ern.MemoryModel.Access.Outcome3.ok st') →
    ∃ E s₁,
      ar[i]? = some E ∧
        Ern.ConcurrencyModel.opStepC k
            (Ern.MemoryModel.Access.KernelOp.derive E.internal (Ern.MemoryModel.Access.footprint s.P E.storage)
              Ern.MemoryModel.Access.Mode.modify)
            c s (Ern.MemoryModel.Access.Outcome3.ok s₁) ∧
          Ern.ConcurrencyModel.opStepC k (Ern.MemoryModel.Access.KernelOp.release s.A.length) c s₁
              (Ern.MemoryModel.Access.Outcome3.ok st'.fst) ∧
            Ern.MemoryModel.Arena.ResetNoDeps (s.view c) E ∧
              st'.snd = List.set ar i (Ern.MemoryModel.Arena.resetMeta s.flat E)
'Ern.ConcurrencyModel.resetStepC_ok' depends on axioms: [propext, Quot.sound]

Ern.ConcurrencyModel.spawnCreate.eq_1 : ∀ (s : Ern.ConcurrencyModel.SC) (c : Nat)
  (ls : Ern.MemoryModel.Access.LocalShape),
  Ern.ConcurrencyModel.spawnCreate s c ls = Ern.ConcurrencyModel.spawnEff s c [] ls
'Ern.ConcurrencyModel.spawnCreate.eq_1' depends on axioms: [propext, Quot.sound]

Ern.ConcurrencyModel.spawnVal_initial_parent : ∀ (s : Ern.ConcurrencyModel.SC) (c : Nat) (ps : List Nat)
  (ls : Ern.MemoryModel.Access.LocalShape) (vs : List (Nat × Nat)),
  (Ern.ConcurrencyModel.spawnValEff s c ps ls vs).stk s.C.length = [s.nF] ∧
    (Ern.ConcurrencyModel.spawnValEff s c ps ls vs).ctxParent s.C.length = (s.stk c).head?
'Ern.ConcurrencyModel.spawnVal_initial_parent' depends on axioms: [propext, Quot.sound]

Ern.ConcurrencyModel.spawn_initial_parent : ∀ (s : Ern.ConcurrencyModel.SC) (c : Nat) (ps : List Nat)
  (ls : Ern.MemoryModel.Access.LocalShape),
  (Ern.ConcurrencyModel.spawnEff s c ps ls).stk s.C.length = [s.nF] ∧
    (Ern.ConcurrencyModel.spawnEff s c ps ls).ctxParent s.C.length = (s.stk c).head?
'Ern.ConcurrencyModel.spawn_initial_parent' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.termEffC_not_live : ∀ {s : Ern.ConcurrencyModel.SC} {c : Nat},
  ¬(Ern.ConcurrencyModel.termEffC s c).Live c
'Ern.ConcurrencyModel.termEffC_not_live' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.termEffC_pop : ∀ {s : Ern.ConcurrencyModel.SC} {c : Nat},
  s.frames.Nodup →
    (s.stk c).length = 1 →
      s.ctxParent c ≠ none →
        Ern.ConcurrencyModel.ReparentAux.Pop s (Ern.ConcurrencyModel.termEffC s c) c ((s.stk c).headD 0)
          ((s.ctxParent c).getD 0)
'Ern.ConcurrencyModel.termEffC_pop' depends on axioms: [propext, Quot.sound]

Ern.ConcurrencyModel.transfersEff_C : ∀ (c : Nat) (t : Ern.ConcurrencyModel.SC) (vs : List (Nat × Nat)),
  (Ern.ConcurrencyModel.transfersEff c t vs).C = t.C
'Ern.ConcurrencyModel.transfersEff_C' depends on axioms: [propext, Quot.sound]

@Ern.ConcurrencyModel.writeSharedC_ok_kernel : ∀ {ks : Ern.ConcurrencyModel.KShared} {s s' : Ern.ConcurrencyModel.SC}
  {c a : Nat} {region : List Nat} {ord : Option Ern.ConcurrencyModel.MemOrder} {kind : Ern.ConcurrencyModel.WriteKind},
  Ern.ConcurrencyModel.WriteSharedCRel ks s c a region ord kind (Ern.MemoryModel.Access.Outcome3.ok s') →
    Ern.ConcurrencyModel.opStepC ks.toK (Ern.MemoryModel.Access.KernelOp.writeShared a region) c s
      (Ern.MemoryModel.Access.Outcome3.ok s')
'Ern.ConcurrencyModel.writeSharedC_ok_kernel' depends on axioms: [propext, Quot.sound]

Ern.ControlFlow.kernelStep?_sound : ∀ (ks : Ern.ConcurrencyModel.KShared) [inst : DecidablePred ks.Pinned]
  [inst_1 : DecidablePred ks.SharedMutable]
  [inst_2 :
    (p : Nat) →
      (ls : Ern.MemoryModel.Access.LocalShape) → (s : Ern.MemoryModel.Access.S3) → Decidable (ks.Satisfiable p ls s)]
  {op : Ern.MemoryModel.Access.KernelOp} {c : Nat} {s s' : Ern.ConcurrencyModel.SC},
  Ern.ControlFlow.kernelStep? ks op c s = some s' →
    Ern.ConcurrencyModel.opStepC ks.toK op c s (Ern.MemoryModel.Access.Outcome3.ok s')
'Ern.ControlFlow.kernelStep?_sound' depends on axioms: [propext, Quot.sound]

@Ern.MemoryModel.Access.Guarded.ok_iff : ∀ {σ : Type} {Pre : Prop} {eff s' : σ},
  Ern.MemoryModel.Access.Guarded Pre eff (Ern.MemoryModel.Access.Outcome3.ok s') ↔ Pre ∧ s' = eff
'Ern.MemoryModel.Access.Guarded.ok_iff' does not depend on any axioms

@Ern.MemoryModel.Access.any_congr' : ∀ {α : Type} {f g : α → Bool} {l : List α},
  (∀ (b : α), b ∈ l → f b = g b) → l.any f = l.any g
'Ern.MemoryModel.Access.any_congr'' depends on axioms: [propext]

@Ern.MemoryModel.Access.chain_lt : ∀ {org : Nat → Option Nat} {i j : Nat},
  j ∈ Ern.MemoryModel.Access.chain org i → j < i
'Ern.MemoryModel.Access.chain_lt' depends on axioms: [propext]

@Ern.MemoryModel.Access.kiter_bound : ∀ {n : Nat} {R : (Nat → Bool) → Nat → Bool},
  Ern.MemoryModel.Access.KRule n R → ∀ (k a : Nat), Ern.MemoryModel.Access.kiter R k a = true → a < n
'Ern.MemoryModel.Access.kiter_bound' depends on axioms: [propext]

@Ern.MemoryModel.Access.kiter_fix : ∀ {n : Nat} {R : (Nat → Bool) → Nat → Bool},
  Ern.MemoryModel.Access.KRule n R →
    ∀ (a : Nat), Ern.MemoryModel.Access.kiter R (n + 2) a = Ern.MemoryModel.Access.kiter R (n + 1) a
'Ern.MemoryModel.Access.kiter_fix' depends on axioms: [propext, Quot.sound]

@Ern.MemoryModel.Access.lt_of_getElem? : ∀ {α : Type} {l : List α} {i : Nat} {x : α}, l[i]? = some x → i < l.length
'Ern.MemoryModel.Access.lt_of_getElem?' depends on axioms: [propext]

@Ern.MemoryModel.Access.mem_chain : ∀ {org : Nat → Option Nat} {i x : Nat},
  x ∈ Ern.MemoryModel.Access.chain org i →
    ∃ o, org i = some o ∧ o < i ∧ (x = o ∨ x ∈ Ern.MemoryModel.Access.chain org o)
'Ern.MemoryModel.Access.mem_chain' depends on axioms: [propext, Quot.sound]
```
