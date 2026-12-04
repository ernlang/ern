# ERN Spec 2 — investigation du cycle causal

Branche `formal/spec2-causal-cycle`, créée depuis `main` (`9cc731c0ce9666904e888d265b0bab341c6c0f7f`).
Jamais mergée, jamais poussée. Ce rapport est la seule pièce destinée à la vérification : il
reproduit en entier le source de chaque définition et de chaque énoncé nouveau.

Résultat, en trois lignes :

- **Objectif 1.** Le graphe `CC` satisfait `EventConsistent` et `FiniteCausalPast` et porte un cycle
  de `po ∪ sw ∪ rf` ; son jumeau `CCt` est acyclique. Les neuf énoncés sont prouvés.
- **Objectif 2.** Les 66 graphes clos que la référence prouve `EventConsistent`, et une famille de
  deux graphes, sont tous acycliques pour `po ∪ sw ∪ rf`. 96 théorèmes de la référence ont
  `EventConsistent` ou `NoThinAir` dans leur conclusion, dont 8 théorèmes généraux.
- **Objectif 3.** Une exécution de la référence satisfait `SafeConcurrentTrace` et son graphe porte
  le même cycle ; Q1–Q4 et la lecture 12 tiennent et aucune paire d'événements n'est en course.
  `witness_cc_safe` et `witness_cc_safe_drf` sont prouvés, avec des écritures initiales
  représentées.

Aucun cas d'arrêt ne s'est présenté. Aucun énoncé n'est réfuté, modifié ou laissé ouvert. Un point
de lecture de C26 est signalé en 6.3 : le verdict de l'objectif 3 vaut pour la correspondance de la
référence, qui ne relie pas `rf` à l'ordre des étapes.

## 1. État Git et build

| Élément | Valeur |
|---|---|
| Commit de base | `9cc731c0ce9666904e888d265b0bab341c6c0f7f` (`main`, étiquette `concurrency-model-v0`) |
| Tête du dernier commit de code de l'objectif 1 | `992c1fa1769f4a579aee3da4a0126038a7f0d378` |
| Tête du dernier commit de code | `0d9bebc62ea8843ab7031827ea82b1640546076e` |

Commits de la branche, dans l'ordre : `992c1fa` (code de l'objectif 1), `3bcc83b` (rapport, sections
1 à 3), `7ff36c8` (code de l'objectif 2), `b372273` (code de l'objectif 3), `1f186fc` (rapport,
sections 1 à 8), `0d9bebc` (clauses citées dans les docstrings de `scSid` et de `ccEv` ; aucun
énoncé, aucune définition, aucune preuve touchés), puis le commit de ce rapport, qui ne touche que
`formal/reports/spec2-causal-cycle.md`. Le build, les deux `grep` et l'audit ci-dessous sont ceux
de `0d9bebc`.

`git diff --name-status 9cc731c0ce9666904e888d265b0bab341c6c0f7f 0d9bebc` :

```
A	formal/Ern/CausalCycle/Graph.lean
A	formal/Ern/CausalCycle/Inventory.lean
A	formal/Ern/CausalCycle/Trace.lean
A	formal/reports/spec2-causal-cycle.md
```

Aucun fichier présent à `9cc731c` n'est modifié ; `formal/Ern.lean` ne reçoit aucun import.

`git status --short` à `0d9bebc`, après le build et au moment du script d'audit : sortie vide.

Build : `~/.elan/bin/lake build`, lancé dans `formal/`.

| | Résultat | Travaux | Avertissements |
|---|---|---|---|
| À `9cc731c` (avant tout fichier nouveau) | `Build completed successfully` | 116 | 0 |
| À `992c1fa` (objectif 1) | `Build completed successfully` | 117 | 0 |
| À `0d9bebc` (objectifs 1 à 3) | `Build completed successfully` | 119 | 0 |

Les trois modules nouveaux sont construits par `lake build` sans import dans `formal/Ern.lean`
(`globs = ["Ern.*"]`) : le nombre de travaux passe de 116 à 119, et les lignes
`Built Ern.CausalCycle.Graph`, `Built Ern.CausalCycle.Inventory` et `Built Ern.CausalCycle.Trace`
figurent au journal. Le cas d'arrêt 2 ne se présente pas.

Les deux `grep`, à `0d9bebc` :

- `grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .` : aucune ligne ;
- `grep -rn 'noncomputable' formal/Ern/CausalCycle/` : aucune ligne.

Options : `Trace.lean` porte `set_option synthInstance.maxSize 4096` et
`set_option synthInstance.maxHeartbeats 400000`, celles des modules de témoins de la référence
(`WitnessSafe`, `WitnessSafeShared`). Sans elles la synthèse d'instances échoue sur les
vérifications bornées de `confinedExcl` et de Q2 (essai fait). Aucune option ne désactive une
vérification. `Graph.lean` et `Inventory.lean` n'en portent aucune.

## 2. Audit des axiomes

Script du brief, lancé par `lake env lean` depuis `formal/`, hors dépôt, avec un import par module
nouveau (`Ern.CausalCycle.Graph`, `Ern.CausalCycle.Inventory`, `Ern.CausalCycle.Trace`). Le script a
compilé tel qu'il est écrit dans le brief, le contrôle de l'ensemble d'axiomes (`bad`) compris :
aucune correction de transcription.

Identité de la base : `git diff --name-status` ci-dessus ne montre que des lignes `A`, sous
`formal/Ern/CausalCycle/` ou `formal/reports/` ; `git status --short` est vide au moment du script ;
`lake build` vient d'être relancé (119 travaux, 0 avertissement).

Sortie complète du script à `0d9bebc` :

```
new constants: 217; with Classical.choice: 169
axioms outside the allowed set: 0
choice provenance violations: 0
reference origins of Classical.choice (reference constant <- new constants using it directly):
  Ern.ConcurrencyModel.Events.Graph.instDecidableEventConsistent <- [Ern.CausalCycle.cct_consistent, Ern.CausalCycle.cc_consistent, Ern.CausalCycle.witness_cc_safe]
  Ern.ConcurrencyModel.Rc11.instDecidableRelFinOfNatNatMoGp <- [Ern.CausalCycle.acyclic_Gp_proj]
  Ern.ConcurrencyModel.Rc11.gp_frag <- [Ern.CausalCycle.acyclic_Gp_proj]
  Ern.ConcurrencyModel.Events.instDecidableRelFinMoToGraph <- [Ern.CausalCycle.witness_cc_safe, Ern.CausalCycle.acyclic_r46G, Ern.CausalCycle.acyclic_T1, Ern.CausalCycle.acyclic_w9G, Ern.CausalCycle.cct_consistent, Ern.CausalCycle.cc_consistent, Ern.CausalCycle.acyclic_s6tG, Ern.CausalCycle.acyclic_w5G, Ern.CausalCycle.acyclic_T4t, Ern.CausalCycle.acyclic_T8t, Ern.CausalCycle.acyclic_s4G, Ern.CausalCycle.sc_init, Ern.CausalCycle.acyclic_T9, Ern.CausalCycle.acyclic_w4G, Ern.CausalCycle.acyclic_Gcj, Ern.CausalCycle.acyclic_T3t, Ern.CausalCycle.acyclic_s6G, Ern.CausalCycle.acyclic_r51G, Ern.CausalCycle.acyclic_r49TG, Ern.CausalCycle.acyclic_w6G, Ern.CausalCycle.scD, Ern.CausalCycle.acyclic_T12, Ern.CausalCycle.acyclic_r58G, Ern.CausalCycle.acyclic_T6t, Ern.CausalCycle.acyclic_r53G, Ern.CausalCycle.acyclic_s4tG, Ern.CausalCycle.acyclic_w8G_rlx, Ern.CausalCycle.acyclic_r55hG, Ern.CausalCycle.acyclic_r47G, Ern.CausalCycle.sc_cc, Ern.CausalCycle.acyclic_w7G_ref, Ern.CausalCycle.acyclic_T11, Ern.CausalCycle.acyclic_w1G, Ern.CausalCycle.cc_edges, Ern.CausalCycle.acyclic_r49G, Ern.CausalCycle.cct_acyclic, Ern.CausalCycle.acyclic_T1_erased, Ern.CausalCycle.cc_noRace, Ern.CausalCycle.acyclic_r54G, Ern.CausalCycle.acyclic_s5G, Ern.CausalCycle.acyclic_T14_erased, Ern.CausalCycle.acyclic_r47TG, Ern.CausalCycle.acyclic_r50G_rlx, Ern.CausalCycle.acyclic_r55TG, Ern.CausalCycle.acyclic_s7G, Ern.CausalCycle.acyclic_T15, Ern.CausalCycle.cct_noRace, Ern.CausalCycle.acyclic_T10t, Ern.CausalCycle.acyclic_r56hG, Ern.CausalCycle.acyclic_r48TG, Ern.CausalCycle.sc_edges, Ern.CausalCycle.acyclic_r46TG, Ern.CausalCycle.acyclic_r52G, Ern.CausalCycle.acyclic_s7tG, Ern.CausalCycle.acyclic_s8tG, Ern.CausalCycle.acyclic_w7G_rlx, Ern.CausalCycle.acyclic_r56G, Ern.CausalCycle.acyclic_T14, Ern.CausalCycle.acyclic_T7t, Ern.CausalCycle.acyclic_r50G_acq, Ern.CausalCycle.acyclic_w3G, Ern.CausalCycle.acyclic_Gpp, Ern.CausalCycle.witness_cc_safe_drf, Ern.CausalCycle.acyclic_r57G, Ern.CausalCycle.acyclic_NecessityMo_W_erased, Ern.CausalCycle.acyclic_s8G, Ern.CausalCycle.acyclic_w8G_ref, Ern.CausalCycle.acyclic_T5t, Ern.CausalCycle.acyclic_r55G, Ern.CausalCycle.acyclic_w2G, Ern.CausalCycle.acyclic_T2t, Ern.CausalCycle.acyclic_r48G_ref]
  Ern.ConcurrencyModel.Events.Enum.decTransGen <- [Ern.CausalCycle.decAcyclicPoSwRf]
  Ern.ConcurrencyModel.Events.Graph.instDecidableConflictOfDecidableEq <- [Ern.CausalCycle.witness_cc_safe_drf]
  Ern.ConcurrencyModel.Rc11.instDecidableRelFinOfNatNatRfGp <- [Ern.CausalCycle.acyclic_Gp_proj]
  Ern.ConcurrencyModel.Rc11.instDecidableRelFinMoToGraph <- [Ern.CausalCycle.acyclic_Gc_proj]
  Ern.ConcurrencyModel.Events.Graph.instDecidableRelHB <- [Ern.CausalCycle.witness_cc_safe, Ern.CausalCycle.sc_init, Ern.CausalCycle.scD, Ern.CausalCycle.witness_cc_safe_drf]
  Ern.ConcurrencyModel.Events.instDecidableRelFinRfToGraph <- [Ern.CausalCycle.witness_cc_safe, Ern.CausalCycle.acyclic_r46G, Ern.CausalCycle.acyclic_T1, Ern.CausalCycle.acyclic_w9G, Ern.CausalCycle.cct_consistent, Ern.CausalCycle.cc_consistent, Ern.CausalCycle.acyclic_s6tG, Ern.CausalCycle.acyclic_w5G, Ern.CausalCycle.acyclic_T4t, Ern.CausalCycle.acyclic_T8t, Ern.CausalCycle.acyclic_s4G, Ern.CausalCycle.sc_init, Ern.CausalCycle.acyclic_T9, Ern.CausalCycle.acyclic_w4G, Ern.CausalCycle.acyclic_Gcj, Ern.CausalCycle.acyclic_T3t, Ern.CausalCycle.acyclic_s6G, Ern.CausalCycle.acyclic_r51G, Ern.CausalCycle.acyclic_r49TG, Ern.CausalCycle.acyclic_w6G, Ern.CausalCycle.scD, Ern.CausalCycle.acyclic_T12, Ern.CausalCycle.acyclic_r58G, Ern.CausalCycle.acyclic_T6t, Ern.CausalCycle.acyclic_r53G, Ern.CausalCycle.acyclic_s4tG, Ern.CausalCycle.acyclic_w8G_rlx, Ern.CausalCycle.acyclic_r55hG, Ern.CausalCycle.acyclic_r47G, Ern.CausalCycle.sc_cc, Ern.CausalCycle.acyclic_w7G_ref, Ern.CausalCycle.acyclic_T11, Ern.CausalCycle.acyclic_w1G, Ern.CausalCycle.cc_edges, Ern.CausalCycle.acyclic_r49G, Ern.CausalCycle.cct_acyclic, Ern.CausalCycle.acyclic_T1_erased, Ern.CausalCycle.cc_noRace, Ern.CausalCycle.acyclic_r54G, Ern.CausalCycle.acyclic_s5G, Ern.CausalCycle.acyclic_T14_erased, Ern.CausalCycle.acyclic_r47TG, Ern.CausalCycle.acyclic_r50G_rlx, Ern.CausalCycle.acyclic_r55TG, Ern.CausalCycle.acyclic_s7G, Ern.CausalCycle.acyclic_T15, Ern.CausalCycle.cct_noRace, Ern.CausalCycle.acyclic_T10t, Ern.CausalCycle.acyclic_r56hG, Ern.CausalCycle.acyclic_r48TG, Ern.CausalCycle.sc_edges, Ern.CausalCycle.acyclic_r46TG, Ern.CausalCycle.acyclic_r52G, Ern.CausalCycle.acyclic_s7tG, Ern.CausalCycle.acyclic_s8tG, Ern.CausalCycle.acyclic_w7G_rlx, Ern.CausalCycle.acyclic_r56G, Ern.CausalCycle.acyclic_T14, Ern.CausalCycle.acyclic_T7t, Ern.CausalCycle.acyclic_r50G_acq, Ern.CausalCycle.acyclic_w3G, Ern.CausalCycle.acyclic_Gpp, Ern.CausalCycle.witness_cc_safe_drf, Ern.CausalCycle.acyclic_r57G, Ern.CausalCycle.acyclic_NecessityMo_W_erased, Ern.CausalCycle.acyclic_s8G, Ern.CausalCycle.acyclic_w8G_ref, Ern.CausalCycle.acyclic_T5t, Ern.CausalCycle.acyclic_r55G, Ern.CausalCycle.acyclic_w2G, Ern.CausalCycle.acyclic_T2t, Ern.CausalCycle.acyclic_r48G_ref]
  Ern.ConcurrencyModel.Rc11.instDecidableRelFinRfToGraph <- [Ern.CausalCycle.acyclic_Gc_proj]
  Ern.ConcurrencyModel.no_race <- [Ern.CausalCycle.witness_cc_safe_drf]
  Ern.ConcurrencyModel.Rc11.gc_frag <- [Ern.CausalCycle.acyclic_Gc_proj]
  Ern.ConcurrencyModel.Events.Graph.instDecidableRace <- [Ern.CausalCycle.cc_noRace, Ern.CausalCycle.cct_noRace]
```

Les 217 constantes nouvelles, par parcours de l'environnement : 106 déclarations écrites et 111
constantes auxiliaires engendrées par Lean (`_proof_…`, `match_…`).

| Module | Constantes | Déclarations écrites | Auxiliaires |
|---|---|---|---|
| `Ern.CausalCycle.Graph` | 23 | 13 (2 instances, 2 définitions, 9 théorèmes) | 10 |
| `Ern.CausalCycle.Inventory` | 131 | 68 (68 théorèmes) | 63 |
| `Ern.CausalCycle.Trace` | 63 | 25 (16 définitions, 9 théorèmes) | 38 |

Le compte des déclarations écrites est celui des mots-clés `theorem`, `def` et `instance` des trois
sources ; chacune est retrouvée dans l'environnement, et les seules constantes de l'environnement
hors de cette liste sont des auxiliaires.

`#print axioms` de chaque déclaration écrite (théorèmes, définitions et instances), dans l'ordre
des sources :

```
'Ern.CausalCycle.decPoSwRf' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.decAcyclicPoSwRf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.CC' depends on axioms: [propext]
'Ern.CausalCycle.cc_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cc_finitePast' depends on axioms: [propext]
'Ern.CausalCycle.cc_noRace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cc_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cc_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cc_not_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.CCt' depends on axioms: [propext]
'Ern.CausalCycle.cct_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cct_noRace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cct_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_of_order' does not depend on any axioms
'Ern.CausalCycle.acyclic_T1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T1_erased' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T2t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T3t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T4t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T5t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T6t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T7t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T8t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T10t' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T14' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T14_erased' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_T15' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_NecessityMo_W_erased' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_Gp_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_Gc_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_Gcj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_Gpp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w1G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w2G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w3G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w4G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w5G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w6G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w7G_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w7G_rlx' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w8G_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w8G_rlx' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_w9G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_s4G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_s4tG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_s5G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_s6G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_s6tG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_s7G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_s7tG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_s8G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_s8tG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r46G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r46TG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r47G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r47TG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r48G_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r48TG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r49G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r49TG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r50G_acq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r50G_rlx' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r51G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r52G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r53G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r54G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r55G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r55hG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r55TG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r56G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r56hG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r57G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_r58G' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.acyclic_G1' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.acyclic_G2' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.acyclic_G3' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.acyclic_G4' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.acyclic_G4_erased' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.scL' does not depend on any axioms
'Ern.CausalCycle.scS1' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.scS2' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.scS3' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.scS5' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.scS6' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.scS7' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.scS9' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.scS10' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.scσ' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.scG' depends on axioms: [propext]
'Ern.CausalCycle.scK' depends on axioms: [propext]
'Ern.CausalCycle.scSid' does not depend on any axioms
'Ern.CausalCycle.scInit' does not depend on any axioms
'Ern.CausalCycle.scD' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.sc_run' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.sc_corresponds' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.sc_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.sc_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.sc_init' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.sc_noConflictPair' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.ccEv' depends on axioms: [propext]
'Ern.CausalCycle.sc_cc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.witness_cc_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.witness_cc_safe_drf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Lecture : 78 déclarations dépendent de `[propext, Classical.choice, Quot.sound]`, 18 de
`[propext, Quot.sound]`, 6 de `[propext]`, 4 d'aucun axiome. Aucun autre axiome.

`Classical.choice` n'entre que par les constantes de la base que nomme la sortie du script : les
instances de décision de `EventDecide` (`instDecidableEventConsistent`, `instDecidableRace`,
`instDecidableRelFinRfToGraph`, `instDecidableRelFinMoToGraph`, `Enum.decTransGen`,
`instDecidableRelHB`, `instDecidableConflictOfDecidableEq`), les instances et les fragments de
`Rc11Witnesses` (`Rc11.instDecidableRelFin…`, `Rc11.gp_frag`, `Rc11.gc_frag`) et le théorème
`no_race` (14d). Aucune constante nouvelle n'utilise directement une constante hors `Ern` qui porte
cet axiome : `choice provenance violations: 0`.

## 3. Objectif 1 — le graphe

Module `formal/Ern/CausalCycle/Graph.lean`, espace de noms `Ern.CausalCycle`. Imports :
`Ern.ConcurrencyModel.EventWitnesses`, `Ern.ConcurrencyModel.EventFinitePast`. `PoSwRf`,
`FiniteCausalPast` (`EventFinitePast`), `Acyclic`, `EventConsistent`, `Race`, `SW` (`EventGraph`),
`lg`, `ini`, `rd`, `wr`, `sy` (`EventWitnesses`) sont ceux de la référence. Aucun prédicat ni
relation du modèle n'est défini.

### 3.1 Source

En-tête du module :

```lean
import Ern.ConcurrencyModel.EventWitnesses
import Ern.ConcurrencyModel.EventFinitePast

namespace Ern.CausalCycle

open Relation
open Ern.ConcurrencyModel.Events
open Ern.ConcurrencyModel.Events.Witness
```

Auxiliaires de preuve (deux instances de décidabilité ; elles n'apparaissent dans aucun énoncé) :

```lean
section Decide

variable {E C U V S : Type} (G : Graph E C U V S) [DecidableEq U] [Enum E] [DecidableEq E]
  [DecidableEq C] [DecidableEq V] [DecidableRel G.po] [DecidableRel G.rf] [DecidableRel G.mo]

/-- `po ∪ sw ∪ rf` (C34, `Graph.PoSwRf`) is decidable on an enumerated graph. A proof device, not
a rule. -/
instance decPoSwRf : DecidableRel G.PoSwRf := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Acyclicity of `po ∪ sw ∪ rf` (C34, `Graph.PoSwRf`, `Acyclic`) is decidable on an enumerated
graph. A proof device, not a rule. -/
instance decAcyclicPoSwRf : Decidable (Acyclic G.PoSwRf) := by unfold Acyclic; infer_instance

end Decide
```

Le graphe `CC` et ses énoncés :

```lean
/-- The graph `CC` (C28, C31, C32.2): the reads of `c1` and `c3` read by `rf` the writes of the
contexts `c4` and `c2`, which `c3` and `c1` create after their reads. -/
def CC : ListGraph 14 (Fin 5) (Fin 2) Nat Unit := lg 14
  [ini 0 0, ini 0 1, sy 0 (.spawn 1), sy 0 (.spawn 3),
   sy 1 (.start 1), rd 1 0 .relaxed 42, sy 1 (.spawn 2),
   sy 2 (.start 2), wr 2 1 .relaxed 42,
   sy 3 (.start 3), rd 3 1 .relaxed 42, sy 3 (.spawn 4),
   sy 4 (.start 4), wr 4 0 .relaxed 42]
  [(13, 5), (8, 10)] [(0, 13), (1, 8)]

/-- **`CC`** (C34): the seven conjuncts of `EventConsistent` hold; for conjunct 6, C28. -/
theorem cc_consistent : CC.toGraph.EventConsistent := by decide +kernel

/-- **`CC`** (C34, finite causal past): the graph is finite. -/
theorem cc_finitePast : CC.toGraph.FiniteCausalPast :=
  CC.toGraph.finiteCausalPast_of_finite ⟨Enum.elems, Enum.complete⟩

/-- **`CC`** (C30, C33): no pair of events is in a race. -/
theorem cc_noRace : ∀ a b, ¬ CC.toGraph.Race a b := by decide +kernel

/-- **`CC`** (C28, C31, C32.2): the eight edges of the cycle, `po`, `sw` (context creation) and
`rf`. -/
theorem cc_edges : CC.toGraph.po 5 6 ∧ CC.toGraph.SW 6 7 ∧ CC.toGraph.po 7 8 ∧
    CC.toGraph.rf 8 10 ∧ CC.toGraph.po 10 11 ∧ CC.toGraph.SW 11 12 ∧ CC.toGraph.po 12 13 ∧
    CC.toGraph.rf 13 5 := by decide +kernel

/-- **`CC`** (C34, `Graph.PoSwRf`): the edges of `cc_edges` form a cycle of `po ∪ sw ∪ rf` through
the read of `x`. -/
theorem cc_cycle : Relation.TransGen CC.toGraph.PoSwRf 5 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cc_edges
  exact (((((((TransGen.single (.inl h1)).tail (.inr (.inl h2))).tail (.inl h3)).tail
    (.inr (.inr h4))).tail (.inl h5)).tail (.inr (.inl h6))).tail (.inl h7)).tail (.inr (.inr h8))

/-- **`CC`** (C34, `Graph.PoSwRf`, `Acyclic`): `po ∪ sw ∪ rf` is not acyclic. -/
theorem cc_not_acyclic : ¬ Acyclic CC.toGraph.PoSwRf := fun h => h 5 cc_cycle
```

Le jumeau `CCt` et ses énoncés :

```lean
/-- The twin `CCt` (C28, C31, C32.2): the events of `CC`, each read reading by `rf` the initial
write of its unit, every value `0`. -/
def CCt : ListGraph 14 (Fin 5) (Fin 2) Nat Unit := lg 14
  [ini 0 0, ini 0 1, sy 0 (.spawn 1), sy 0 (.spawn 3),
   sy 1 (.start 1), rd 1 0 .relaxed 0, sy 1 (.spawn 2),
   sy 2 (.start 2), wr 2 1 .relaxed 0,
   sy 3 (.start 3), rd 3 1 .relaxed 0, sy 3 (.spawn 4),
   sy 4 (.start 4), wr 4 0 .relaxed 0]
  [(0, 5), (1, 10)] [(0, 13), (1, 8)]

/-- **`CCt`** (C34): the seven conjuncts of `EventConsistent` hold. -/
theorem cct_consistent : CCt.toGraph.EventConsistent := by decide +kernel

/-- **`CCt`** (C30, C33): no pair of events is in a race. -/
theorem cct_noRace : ∀ a b, ¬ CCt.toGraph.Race a b := by decide +kernel

/-- **`CCt`** (C28, C31, C32.2; C34, `Graph.PoSwRf`, `Acyclic`): `po ∪ sw ∪ rf` is acyclic. -/
theorem cct_acyclic : Acyclic CCt.toGraph.PoSwRf := by decide +kernel
```

Transcription : `CC` et `CCt` ont compilé tels que le brief les écrit. Aucune correction ; contextes,
accès, `rf` et `mo` sont ceux du brief.

### 3.2 Table des événements

Unités : `x = 0` (octets 0 à 7), `y = 1` (octets 8 à 15) ; `uRange x := ⟨8 x, 8⟩` par `lg`. `po` est
l'ordre des indices dans chaque contexte (`ListGraph.toGraph`).

| Indice | Contexte | Événement | Rôle |
|---|---|---|---|
| 0 | `c0` | `ini 0 0` | écriture initiale de `x`, non atomique, valeur 0 |
| 1 | `c0` | `ini 0 1` | écriture initiale de `y`, non atomique, valeur 0 |
| 2 | `c0` | `sy 0 (.spawn 1)` | `spawn(c1)` |
| 3 | `c0` | `sy 0 (.spawn 3)` | `spawn(c3)` |
| 4 | `c1` | `sy 1 (.start 1)` | `start(c1)` |
| 5 | `c1` | `rd 1 0 .relaxed 42` | lecture atomique `relaxed` de `x`, valeur 42 |
| 6 | `c1` | `sy 1 (.spawn 2)` | `spawn(c2)`, après la lecture |
| 7 | `c2` | `sy 2 (.start 2)` | `start(c2)` |
| 8 | `c2` | `wr 2 1 .relaxed 42` | écriture atomique `relaxed` de `y`, valeur 42 |
| 9 | `c3` | `sy 3 (.start 3)` | `start(c3)` |
| 10 | `c3` | `rd 3 1 .relaxed 42` | lecture atomique `relaxed` de `y`, valeur 42 |
| 11 | `c3` | `sy 3 (.spawn 4)` | `spawn(c4)`, après la lecture |
| 12 | `c4` | `sy 4 (.start 4)` | `start(c4)` |
| 13 | `c4` | `wr 4 0 .relaxed 42` | écriture atomique `relaxed` de `x`, valeur 42 |

`rf` : `13 → 5`, `8 → 10`. `mo` : `0 → 13`, `1 → 8`. Dans `CCt` : mêmes événements avec la valeur 0,
`rf` : `0 → 5`, `1 → 10`, même `mo`.

Le cycle de `CC` (`cc_edges`, `cc_cycle`) :

```
5 --po--> 6 --sw--> 7 --po--> 8 --rf--> 10 --po--> 11 --sw--> 12 --po--> 13 --rf--> 5
```

Les deux arêtes `sw` sont des arêtes de création de contexte (C32.2, deuxième disjonction de
`Graph.SW`), de `spawn(c2)` à `start(c2)` et de `spawn(c4)` à `start(c4)`. Tous les accès atomiques
sont `relaxed` : la première disjonction de `Graph.SW` (C32.1) n'a aucune instance.

### 3.3 Énoncés et verdicts

| Nom | Énoncé | Verdict attendu | Source du verdict | Verdict obtenu |
|---|---|---|---|---|
| `cc_consistent` | `CC.toGraph.EventConsistent` | prouvé | C34 ; conjoint 6 : C28 | **prouvé** (`decide +kernel`) |
| `cc_finitePast` | `CC.toGraph.FiniteCausalPast` | prouvé | C34, passé causal fini | **prouvé** (`finiteCausalPast_of_finite`, 10f) |
| `cc_noRace` | `∀ a b, ¬ CC.toGraph.Race a b` | prouvé | C30, C33 | **prouvé** (`decide +kernel`) |
| `cc_edges` | `CC.toGraph.po 5 6 ∧ CC.toGraph.SW 6 7 ∧ CC.toGraph.po 7 8 ∧ CC.toGraph.rf 8 10 ∧ CC.toGraph.po 10 11 ∧ CC.toGraph.SW 11 12 ∧ CC.toGraph.po 12 13 ∧ CC.toGraph.rf 13 5` | prouvé | C28, C31, C32.2 | **prouvé** (`decide +kernel`) |
| `cc_cycle` | `Relation.TransGen CC.toGraph.PoSwRf 5 5` | prouvé | découle de `cc_edges` | **prouvé** (chaîne explicite depuis `cc_edges`) |
| `cc_not_acyclic` | `¬ Acyclic CC.toGraph.PoSwRf` | prouvé | découle de `cc_cycle` | **prouvé** (`fun h => h 5 cc_cycle`) |
| `cct_consistent` | `CCt.toGraph.EventConsistent` | prouvé | C34 | **prouvé** (`decide +kernel`) |
| `cct_noRace` | `∀ a b, ¬ CCt.toGraph.Race a b` | prouvé | C30, C33 | **prouvé** (`decide +kernel`) |
| `cct_acyclic` | `Acyclic CCt.toGraph.PoSwRf` | prouvé | C28, C31, C32.2 | **prouvé** (`decide +kernel`) |

Aucun énoncé n'est réfuté ; aucun n'a été modifié. Le verdict qu'annonce le brief pour le graphe est
établi dans la référence : `CC` satisfait `EventConsistent` et `FiniteCausalPast` et porte un cycle
de `po ∪ sw ∪ rf`.

Lecture du résultat, dans les limites de ce qui est prouvé :

- le conjoint 5 (`HbIrrefl`) tient : `hb = (po ∪ sw)⁺` n'emprunte aucune arête `rf`, les accès étant
  `relaxed` ;
- le conjoint 6 (`NoThinAir`, `acyclic(po ∪ rf)`) tient : `po` ne relie que des événements d'un même
  contexte (C28), et le cycle passe d'un contexte à l'autre par les deux arêtes `sw` de création ;
- `FiniteCausalPast` tient parce que le graphe est fini : C34 ne demande de `(po ∪ sw ∪ rf)⁺` que la
  finitude des prédécesseurs, pas l'irréflexivité.

Les témoins établissent la non-vacuité d'une conjonction ; ils ne remplacent aucune preuve générale.

## 4. Objectif 2 — inventaire borné

Module `formal/Ern/CausalCycle/Inventory.lean`. Deux listes.

### 4.1 Méthode

Les deux listes viennent d'un parcours de l'environnement (deux scripts Lean lancés par
`lake env lean`, hors dépôt), sur `import Ern`, donc sur tous les modules de la référence.

- **Liste (b).** Pour chaque théorème déclaré dans un module `Ern.*` (hors `Ern.CausalCycle`, hors
  constantes auxiliaires), le script retire les quantificateurs et les hypothèses de tête du type
  et retient le théorème si la proposition restante mentionne `Graph.EventConsistent` ou
  `Graph.NoThinAir`, directement ou par une définition à valeur dans `Prop` qui les porte. Le
  script calcule ces définitions par point fixe ; il en trouve deux : l'abréviation `Verdict` de
  `EventWitnesses` (elle se déplie en sept équivalences, dont `G.NoThinAir ↔ c6 = true`) et la
  structure `SafeConcurrentTrace` (son champ `consistent` est `G.EventConsistent`). Les théorèmes
  retenus par l'une de ces deux voies sont marqués « par `Verdict` » ou
  « par `SafeConcurrentTrace` » : le critère du brief, lu sur la proposition non dépliée, ne les
  retient pas tous ; ils sont listés parce qu'ils énoncent le prédicat. La mention peut être sous
  une négation ou dans une équivalence.
- **Liste (a).** Pour chaque théorème retenu, le script découpe la conclusion en conjoints et
  relève le graphe de chaque conjoint de la forme `G.EventConsistent` ou
  `SafeConcurrentTrace … G …` (non nié). Un graphe sans variable liée est un graphe clos. Le
  script trouve 66 graphes clos. Cinq théorèmes ont un graphe avec variable liée : quatre
  théorèmes généraux et `Rc11.gc_proj`, paramétré par `f : Bool`, traité comme une famille de deux
  graphes. Les théorèmes « par `Verdict` » sont lus à la main : chacun a au moins un conjoint à
  `false`, aucun ne prouve `EventConsistent`.

Contrôles de complétude du parcours :

- *Domaine.* Les 114 modules `Ern.*` présents à `9cc731c` (`git ls-tree`) sont tous dans
  l'environnement de `import Ern` : aucun module de la référence n'échappe au parcours.
- *Recherche de texte.* `grep -rlE 'EventConsistent|NoThinAir'` sous `formal/Ern/`, hors
  `CausalCycle`, donne 21 fichiers. Seize ont un théorème en liste (b). Les cinq autres n'en ont
  pas : `EventGraph` (les deux définitions), `EventDecide` (deux instances de décision, qui sont
  des définitions), `Controller` et `ExportedObligations` (mentions en docstring seulement),
  `Rc11` (l'homonyme ci-dessous).
- *Mentions imbriquées.* Dans les 96 conclusions, toute occurrence de `EventConsistent` ou de
  `SafeConcurrentTrace` qui n'est pas un conjoint de tête est sous une négation (19 théorèmes :
  `¬ SafeConcurrentTrace …`) ou dans une équivalence (`erasePure_consistent_iff`). Aucune
  occurrence positive sous un `∀` ou un `∃` interne : l'extraction des graphes n'en manque aucun.
- *Homonyme.* Le modèle RC11 de la référence a son propre `Rc11.Graph.NoThinAir`
  (`acyclic(sb ∪ rf)` sur un graphe RC11, module `Rc11`), porté par `Rc11.Graph.ConsistentPub` et
  `Rc11.Graph.ConsistentAm`. Ce n'est pas la constante de C34 : les théorèmes qui le concluent ne
  sont pas en liste (b). Ce sont cinq théorèmes de `Rc11Witnesses` : `Rc11.ga_rc11`,
  `Rc11.gc_rc11`, `Rc11.gp_rc11`, `Rc11.gpt_rc11` et `Rc11.gp_b` (ce dernier est en liste (b) pour
  son conjoint `EventConsistent`).

Fichiers du brief, complétés par la recherche : `EventErasure` (le graphe
`NecessityMo.W.toGraph.erasePure`), `Corpus.ConcurrencyExec` et `Corpus.ConcurrencySafe` (21
graphes) s'ajoutent à la liste du brief. `ControllerGraph` n'a pas de graphe clos : son seul
théorème retenu, `controller_graph`, est général. `WitnessSafe` n'a pas de graphe propre : ses
théorèmes portent sur `w1G`, `w2G`, `w7G`, `w8G` et `w9G`.

### 4.2 Liste (a) — les graphes clos que la référence prouve `EventConsistent`

Verdict : **les 66 graphes clos et la famille `Gc` sont acycliques pour `po ∪ sw ∪ rf`.** Aucun
« non décidé ». Les 61 graphes finis sont décidés par évaluation (`decide +kernel`, par les
instances de `EventDecide` et les deux instances de `Graph.lean`) ; les 5 graphes infinis par une
preuve à la main courte (la relation est contenue dans un ordre strict, ou vide).

| Graphe | Théorème(s) de la référence qui le prouvent `EventConsistent` (module) | `Acyclic G.PoSwRf` | Théorème nouveau | Méthode |
|---|---|---|---|---|
| `T1.toGraph` | `t1_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T1` | `decide +kernel` |
| `T1.toGraph.erasePure` | `t1_erased_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T1_erased` | `decide +kernel` |
| `T2t.toGraph` | `t2t_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T2t` | `decide +kernel` |
| `T3t.toGraph` | `t3t_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T3t` | `decide +kernel` |
| `T4t.toGraph` | `t4t_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T4t` | `decide +kernel` |
| `T5t.toGraph` | `t5t_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T5t` | `decide +kernel` |
| `T6t.toGraph` | `t6t_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T6t` | `decide +kernel` |
| `T7t.toGraph` | `t7t_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T7t` | `decide +kernel` |
| `T8t.toGraph` | `t8t_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T8t` | `decide +kernel` |
| `T9.toGraph` | `t9_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T9` | `decide +kernel` |
| `T10t.toGraph` | `t10t_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T10t` | `decide +kernel` |
| `T11.toGraph` | `t11_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T11` | `decide +kernel` |
| `T12.toGraph` | `t12_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T12` | `decide +kernel` |
| `T14.toGraph` | `t14_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T14` | `decide +kernel` |
| `T14.toGraph.erasePure` | `t14_erased_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T14_erased` | `decide +kernel` |
| `T15.toGraph` | `t15_consistent` (`EventWitnesses`) | **acyclique** | `acyclic_T15` | `decide +kernel` |
| `NecessityMo.W.toGraph.erasePure` | `NecessityMo.necessity_mo` (`EventErasure`) | **acyclique** | `acyclic_NecessityMo_W_erased` | `decide +kernel` |
| `Rc11.Gp.proj Rc11.gp_frag` | `Rc11.gp_b` (`Rc11Witnesses`), `Rc11.gp_proj` (`Rc11Witnesses`) | **acyclique** | `acyclic_Gp_proj` | `decide +kernel` |
| `Gcj` | `witness_roles` (`WitnessRoles`) | **acyclique** | `acyclic_Gcj` | `decide +kernel` |
| `Gpp` | `witness_roles` (`WitnessRoles`) | **acyclique** | `acyclic_Gpp` | `decide +kernel` |
| `w1G.toGraph` | `witness_s1` (`WitnessSafe`), `witness_w1` (`WitnessHandoff`) | **acyclique** | `acyclic_w1G` | `decide +kernel` |
| `w2G.toGraph` | `witness_s2_w2` (`WitnessSafe`), `witness_w2` (`WitnessHandoff`) | **acyclique** | `acyclic_w2G` | `decide +kernel` |
| `w3G.toGraph` | `witness_w3` (`WitnessHandoff`) | **acyclique** | `acyclic_w3G` | `decide +kernel` |
| `w4G.toGraph` | `witness_w4` (`WitnessHandoff`) | **acyclique** | `acyclic_w4G` | `decide +kernel` |
| `w5G.toGraph` | `witness_w5` (`WitnessHandoff`) | **acyclique** | `acyclic_w5G` | `decide +kernel` |
| `w6G.toGraph` | `witness_w6` (`WitnessHandoff`) | **acyclique** | `acyclic_w6G` | `decide +kernel` |
| `(w7G refOrders).toGraph` | `witness_s2_w7` (`WitnessSafe`), `witness_w7` (`WitnessLock`) | **acyclique** | `acyclic_w7G_ref` | `decide +kernel` |
| `(w7G rlxOrders).toGraph` | `witness_s3_w10` (`WitnessSafe`), `witness_w10` (`WitnessLock`) | **acyclique** | `acyclic_w7G_rlx` | `decide +kernel` |
| `(w8G refOrders).toGraph` | `witness_s3_w8` (`WitnessSafe`), `witness_w8` (`WitnessLock`) | **acyclique** | `acyclic_w8G_ref` | `decide +kernel` |
| `(w8G rlxOrders).toGraph` | `witness_w10` (`WitnessLock`) | **acyclique** | `acyclic_w8G_rlx` | `decide +kernel` |
| `w9G.toGraph` | `witness_s3_w9` (`WitnessSafe`), `witness_w9` (`WitnessLock`) | **acyclique** | `acyclic_w9G` | `decide +kernel` |
| `s4G.toGraph` | `witness_s4` (`WitnessSafeShared`) | **acyclique** | `acyclic_s4G` | `decide +kernel` |
| `s4tG.toGraph` | `witness_s4_twin` (`WitnessSafeShared`), `witness_s5_twin` (`WitnessSafeShared`) | **acyclique** | `acyclic_s4tG` | `decide +kernel` |
| `s5G.toGraph` | `witness_s5` (`WitnessSafeShared`) | **acyclique** | `acyclic_s5G` | `decide +kernel` |
| `s6G.toGraph` | `witness_s6` (`WitnessSafeShared`) | **acyclique** | `acyclic_s6G` | `decide +kernel` |
| `s6tG.toGraph` | `witness_s6_twin` (`WitnessSafeShared`) | **acyclique** | `acyclic_s6tG` | `decide +kernel` |
| `s7G.toGraph` | `witness_s7` (`WitnessSafeShared`) | **acyclique** | `acyclic_s7G` | `decide +kernel` |
| `s7tG.toGraph` | `witness_s7_twin` (`WitnessSafeShared`) | **acyclique** | `acyclic_s7tG` | `decide +kernel` |
| `s8G.toGraph` | `witness_s8` (`WitnessSafeShared`) | **acyclique** | `acyclic_s8G` | `decide +kernel` |
| `s8tG.toGraph` | `witness_s8_twin` (`WitnessSafeShared`) | **acyclique** | `acyclic_s8tG` | `decide +kernel` |
| `r46G.toGraph` | `R46` (`Corpus.ConcurrencyExec`) | **acyclique** | `acyclic_r46G` | `decide +kernel` |
| `r46TG.toGraph` | `R46_twin` (`Corpus.ConcurrencyExec`) | **acyclique** | `acyclic_r46TG` | `decide +kernel` |
| `r47G.toGraph` | `R47` (`Corpus.ConcurrencyExec`) | **acyclique** | `acyclic_r47G` | `decide +kernel` |
| `r47TG.toGraph` | `R47_twin` (`Corpus.ConcurrencyExec`) | **acyclique** | `acyclic_r47TG` | `decide +kernel` |
| `(r48G refOrders).toGraph` | `R48` (`Corpus.ConcurrencyExec`) | **acyclique** | `acyclic_r48G_ref` | `decide +kernel` |
| `r48TG.toGraph` | `R48_twin` (`Corpus.ConcurrencyExec`), `r48T_consistent` (`Corpus.ConcurrencyExec`), `r48T_safe` (`Corpus.ConcurrencyExec`) | **acyclique** | `acyclic_r48TG` | `decide +kernel` |
| `r49G.toGraph` | `R49` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r49G` | `decide +kernel` |
| `r49TG.toGraph` | `R49_twin` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r49TG` | `decide +kernel` |
| `(r50G .acquire).toGraph` | `R50` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r50G_acq` | `decide +kernel` |
| `(r50G .relaxed).toGraph` | `R50_twin` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r50G_rlx` | `decide +kernel` |
| `(r51G .release .acquire).toGraph` | `R51` (`Corpus.ConcurrencySafe`), `R51_twin` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r51G` | `decide +kernel` |
| `r52G.toGraph` | `R52` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r52G` | `decide +kernel` |
| `r53G.toGraph` | `R53` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r53G` | `decide +kernel` |
| `r54G.toGraph` | `R54` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r54G` | `decide +kernel` |
| `r55G.toGraph` | `R55` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r55G` | `decide +kernel` |
| `r55hG.toGraph` | `R55` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r55hG` | `decide +kernel` |
| `r55TG.toGraph` | `R55_twin` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r55TG` | `decide +kernel` |
| `r56G.toGraph` | `R56` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r56G` | `decide +kernel` |
| `r56hG.toGraph` | `R56` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r56hG` | `decide +kernel` |
| `r57G.toGraph` | `R57` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r57G` | `decide +kernel` |
| `r58G.toGraph` | `R58` (`Corpus.ConcurrencySafe`) | **acyclique** | `acyclic_r58G` | `decide +kernel` |
| `Infinite.G` | `Infinite.infinite_consistent` (`EventInfinite`), `witness_g1` (`EventFinitePastWitnesses`) | **acyclique** | `acyclic_G1` | preuve à la main : la relation est contenue dans `mo` |
| `G2.G` | `witness_g2` (`EventFinitePastWitnesses`) | **acyclique** | `acyclic_G2` | preuve à la main : la relation est contenue dans `po` |
| `G3.G` | `witness_g3` (`EventFinitePastWitnesses`) | **acyclique** | `acyclic_G3` | preuve à la main : `G3.rank` décroît le long de la relation |
| `G4.G` | `G4.consistent` (`EventFinitePastWitnesses`), `witness_g4` (`EventFinitePastWitnesses`) | **acyclique** | `acyclic_G4` | preuve à la main : la relation est contenue dans `po` |
| `G4.G.erasePure` | `witness_g4` (`EventFinitePastWitnesses`) | **acyclique** | `acyclic_G4_erased` | preuve à la main : la relation est vide |

Les noms de la colonne 2 sont relatifs à `Ern.ConcurrencyModel` (`Events`, `Events.Witness`) ou à
`Ern.Corpus.Concurrency`. Un théorème nouveau par graphe ; chaque docstring nomme le théorème de la
référence.

### 4.3 Liste (b) — les théorèmes dont la conclusion contient `NoThinAir` ou `EventConsistent`

96 théorèmes : 74 témoins de la liste (a), 14 autres énoncés sur un graphe donné, 8 théorèmes
généraux. Aucun n'est redémontré pour une autre relation.

**Théorèmes généraux (8).**

| Théorème | Module | Mention dans la conclusion |
|---|---|---|
| `controller_graph` | `ControllerGraph` | `EventConsistent` |
| `Graph.erasePure_consistent_iff` | `EventErasure` | `EventConsistent` |
| `Graph.erasePure_noThinAir_iff` | `EventErasure` | `NoThinAir` |
| `Graph.erase_noThinAir_iff` | `EventErasure` | `NoThinAir` |
| `Graph.induced_judgments` | `EventFinitePast` | `EventConsistent` |
| `Rc11.Graph.proj_consistent` | `Rc11Projection` | `EventConsistent` |
| `Rc11.Graph.proj_noThinAir` | `Rc11Projection` | `NoThinAir` |
| `SafeConcurrentTrace.consistent` | `SafeTrace` | `EventConsistent` |

`SafeConcurrentTrace.consistent` est la projection du champ de la structure.

**Autres énoncés sur un graphe donné (14).** Ils mentionnent l'une des deux constantes sans prouver
`EventConsistent` d'un graphe clos : onze verdicts dont un conjoint au moins est `false` ;
`Rc11.ga_proj` et `Rc11.gpt_proj`, qui prouvent `NoThinAir` avec la négation d'un autre conjoint ;
`Rc11.gc_proj`, paramétré, compté en liste (a) comme famille.

| Théorème | Module | Mention dans la conclusion |
|---|---|---|
| `t10_verdict` | `EventWitnesses` | par `Verdict` |
| `t13_erased_verdict` | `EventWitnesses` | par `Verdict` |
| `t13_verdict` | `EventWitnesses` | par `Verdict` |
| `t15a_verdict` | `EventWitnesses` | par `Verdict` |
| `t2_verdict` | `EventWitnesses` | par `Verdict` |
| `t3_verdict` | `EventWitnesses` | par `Verdict` |
| `t4_verdict` | `EventWitnesses` | par `Verdict` |
| `t5_verdict` | `EventWitnesses` | par `Verdict` |
| `t6_verdict` | `EventWitnesses` | par `Verdict` |
| `t7_verdict` | `EventWitnesses` | par `Verdict` |
| `t8_verdict` | `EventWitnesses` | par `Verdict` |
| `Rc11.ga_proj` | `Rc11Witnesses` | `NoThinAir` |
| `Rc11.gc_proj` | `Rc11Witnesses` | `EventConsistent` |
| `Rc11.gpt_proj` | `Rc11Witnesses` | `NoThinAir` |

**Témoins de la liste (a) (74).**

| Théorème | Module | Mention dans la conclusion |
|---|---|---|
| `NecessityMo.necessity_mo` | `EventErasure` | `EventConsistent` |
| `G4.consistent` | `EventFinitePastWitnesses` | `EventConsistent` |
| `witness_g1` | `EventFinitePastWitnesses` | `EventConsistent` |
| `witness_g2` | `EventFinitePastWitnesses` | `EventConsistent` |
| `witness_g3` | `EventFinitePastWitnesses` | `EventConsistent` |
| `witness_g4` | `EventFinitePastWitnesses` | `EventConsistent` |
| `Infinite.infinite_consistent` | `EventInfinite` | `EventConsistent` |
| `t10t_consistent` | `EventWitnesses` | `EventConsistent` |
| `t11_consistent` | `EventWitnesses` | `EventConsistent` |
| `t12_consistent` | `EventWitnesses` | `EventConsistent` |
| `t14_consistent` | `EventWitnesses` | `EventConsistent` |
| `t14_erased_consistent` | `EventWitnesses` | `EventConsistent` |
| `t15_consistent` | `EventWitnesses` | `EventConsistent` |
| `t1_consistent` | `EventWitnesses` | `EventConsistent` |
| `t1_erased_consistent` | `EventWitnesses` | `EventConsistent` |
| `t2t_consistent` | `EventWitnesses` | `EventConsistent` |
| `t3t_consistent` | `EventWitnesses` | `EventConsistent` |
| `t4t_consistent` | `EventWitnesses` | `EventConsistent` |
| `t5t_consistent` | `EventWitnesses` | `EventConsistent` |
| `t6t_consistent` | `EventWitnesses` | `EventConsistent` |
| `t7t_consistent` | `EventWitnesses` | `EventConsistent` |
| `t8t_consistent` | `EventWitnesses` | `EventConsistent` |
| `t9_consistent` | `EventWitnesses` | `EventConsistent` |
| `Rc11.gp_b` | `Rc11Witnesses` | `EventConsistent` |
| `Rc11.gp_proj` | `Rc11Witnesses` | `EventConsistent` |
| `witness_w1` | `WitnessHandoff` | `EventConsistent` |
| `witness_w2` | `WitnessHandoff` | `EventConsistent` |
| `witness_w3` | `WitnessHandoff` | `EventConsistent` |
| `witness_w4` | `WitnessHandoff` | `EventConsistent` |
| `witness_w5` | `WitnessHandoff` | `EventConsistent` |
| `witness_w6` | `WitnessHandoff` | `EventConsistent` |
| `witness_w10` | `WitnessLock` | `EventConsistent` |
| `witness_w7` | `WitnessLock` | `EventConsistent` |
| `witness_w8` | `WitnessLock` | `EventConsistent` |
| `witness_w9` | `WitnessLock` | `EventConsistent` |
| `witness_roles` | `WitnessRoles` | `EventConsistent` |
| `witness_s1` | `WitnessSafe` | `EventConsistent`, par `SafeConcurrentTrace` |
| `witness_s2_w2` | `WitnessSafe` | par `SafeConcurrentTrace` |
| `witness_s2_w7` | `WitnessSafe` | par `SafeConcurrentTrace` |
| `witness_s3_w10` | `WitnessSafe` | `EventConsistent`, par `SafeConcurrentTrace` |
| `witness_s3_w8` | `WitnessSafe` | `EventConsistent`, par `SafeConcurrentTrace` |
| `witness_s3_w9` | `WitnessSafe` | par `SafeConcurrentTrace` |
| `witness_s4` | `WitnessSafeShared` | `EventConsistent`, par `SafeConcurrentTrace` |
| `witness_s4_twin` | `WitnessSafeShared` | par `SafeConcurrentTrace` |
| `witness_s5` | `WitnessSafeShared` | `EventConsistent`, par `SafeConcurrentTrace` |
| `witness_s5_twin` | `WitnessSafeShared` | par `SafeConcurrentTrace` |
| `witness_s6` | `WitnessSafeShared` | `EventConsistent`, par `SafeConcurrentTrace` |
| `witness_s6_twin` | `WitnessSafeShared` | par `SafeConcurrentTrace` |
| `witness_s7` | `WitnessSafeShared` | `EventConsistent`, par `SafeConcurrentTrace` |
| `witness_s7_twin` | `WitnessSafeShared` | par `SafeConcurrentTrace` |
| `witness_s8` | `WitnessSafeShared` | `EventConsistent`, par `SafeConcurrentTrace` |
| `witness_s8_twin` | `WitnessSafeShared` | par `SafeConcurrentTrace` |
| `R46` | `Corpus.ConcurrencyExec` | `EventConsistent`, par `SafeConcurrentTrace` |
| `R46_twin` | `Corpus.ConcurrencyExec` | par `SafeConcurrentTrace` |
| `R47` | `Corpus.ConcurrencyExec` | `EventConsistent`, par `SafeConcurrentTrace` |
| `R47_twin` | `Corpus.ConcurrencyExec` | par `SafeConcurrentTrace` |
| `R48` | `Corpus.ConcurrencyExec` | `EventConsistent`, par `SafeConcurrentTrace` |
| `R48_twin` | `Corpus.ConcurrencyExec` | par `SafeConcurrentTrace` |
| `r48T_consistent` | `Corpus.ConcurrencyExec` | `EventConsistent` |
| `r48T_safe` | `Corpus.ConcurrencyExec` | par `SafeConcurrentTrace` |
| `R49` | `Corpus.ConcurrencySafe` | `EventConsistent`, par `SafeConcurrentTrace` |
| `R49_twin` | `Corpus.ConcurrencySafe` | par `SafeConcurrentTrace` |
| `R50` | `Corpus.ConcurrencySafe` | `EventConsistent`, par `SafeConcurrentTrace` |
| `R50_twin` | `Corpus.ConcurrencySafe` | par `SafeConcurrentTrace` |
| `R51` | `Corpus.ConcurrencySafe` | `EventConsistent`, par `SafeConcurrentTrace` |
| `R51_twin` | `Corpus.ConcurrencySafe` | par `SafeConcurrentTrace` |
| `R52` | `Corpus.ConcurrencySafe` | `EventConsistent` |
| `R53` | `Corpus.ConcurrencySafe` | `EventConsistent`, par `SafeConcurrentTrace` |
| `R54` | `Corpus.ConcurrencySafe` | `EventConsistent`, par `SafeConcurrentTrace` |
| `R55` | `Corpus.ConcurrencySafe` | `EventConsistent` |
| `R55_twin` | `Corpus.ConcurrencySafe` | par `SafeConcurrentTrace` |
| `R56` | `Corpus.ConcurrencySafe` | `EventConsistent`, par `SafeConcurrentTrace` |
| `R57` | `Corpus.ConcurrencySafe` | `EventConsistent`, par `SafeConcurrentTrace` |
| `R58` | `Corpus.ConcurrencySafe` | `EventConsistent`, par `SafeConcurrentTrace` |

### 4.4 Source du module

```lean
import Ern.CausalCycle.Graph
import Ern.ConcurrencyModel.EventFinitePastWitnesses
import Ern.ConcurrencyModel.EventErasure
import Ern.ConcurrencyModel.Rc11Witnesses
import Ern.ConcurrencyModel.WitnessRoles
import Ern.ConcurrencyModel.WitnessHandoff
import Ern.ConcurrencyModel.WitnessLock
import Ern.ConcurrencyModel.WitnessSafe
import Ern.ConcurrencyModel.WitnessSafeShared
import Ern.Corpus.ConcurrencyExec
import Ern.Corpus.ConcurrencySafe

/-!
# Acyclicity of `po ∪ sw ∪ rf` on the closed graphs of the reference (C34)

One theorem for each closed graph that a theorem of the reference proves `EventConsistent`: it
decides `Acyclic` of `Graph.PoSwRf` on that graph. The finite graphs are decided by evaluation
(`decide +kernel`, through `EventDecide` and the instances of `Ern.CausalCycle.Graph`); the infinite
graphs by a strict order that contains the relation. Each docstring names the theorem of the
reference that proves the graph consistent. A verdict on a graph is a fact about that graph; it
replaces no general proof.
-/

namespace Ern.CausalCycle

open Relation
open Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ConcurrencyModel.Events.Witness
open Ern.Corpus.Concurrency

/-- A relation contained in an irreflexive transitive relation is acyclic (`Acyclic`, used for C34).
A proof device, not a rule. -/
theorem acyclic_of_order {E : Type} {R lt : E → E → Prop} (irr : ∀ a, ¬ lt a a)
    (tr : ∀ {a b c}, lt a b → lt b c → lt a c) (sub : ∀ {a b}, R a b → lt a b) :
    Acyclic R := by
  intro a h
  have key : ∀ {b c}, TransGen R b c → lt b c := by
    intro b c h
    induction h with
    | single h => exact sub h
    | tail _ h ih => exact tr ih (sub h)
  exact irr a (key h)

/-! ## Graphs of `EventWitnesses` -/

/-- **`T1.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t1_consistent`. -/
theorem acyclic_T1 : Acyclic T1.toGraph.PoSwRf := by decide +kernel

/-- **`T1.toGraph.erasePure`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `t1_erased_consistent`. -/
theorem acyclic_T1_erased : Acyclic T1.toGraph.erasePure.PoSwRf := by decide +kernel

/-- **`T2t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t2t_consistent`. -/
theorem acyclic_T2t : Acyclic T2t.toGraph.PoSwRf := by decide +kernel

/-- **`T3t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t3t_consistent`. -/
theorem acyclic_T3t : Acyclic T3t.toGraph.PoSwRf := by decide +kernel

/-- **`T4t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t4t_consistent`. -/
theorem acyclic_T4t : Acyclic T4t.toGraph.PoSwRf := by decide +kernel

/-- **`T5t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t5t_consistent`. -/
theorem acyclic_T5t : Acyclic T5t.toGraph.PoSwRf := by decide +kernel

/-- **`T6t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t6t_consistent`. -/
theorem acyclic_T6t : Acyclic T6t.toGraph.PoSwRf := by decide +kernel

/-- **`T7t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t7t_consistent`. -/
theorem acyclic_T7t : Acyclic T7t.toGraph.PoSwRf := by decide +kernel

/-- **`T8t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t8t_consistent`. -/
theorem acyclic_T8t : Acyclic T8t.toGraph.PoSwRf := by decide +kernel

/-- **`T9.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t9_consistent`. -/
theorem acyclic_T9 : Acyclic T9.toGraph.PoSwRf := by decide +kernel

/-- **`T10t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t10t_consistent`. -/
theorem acyclic_T10t : Acyclic T10t.toGraph.PoSwRf := by decide +kernel

/-- **`T11.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t11_consistent`. -/
theorem acyclic_T11 : Acyclic T11.toGraph.PoSwRf := by decide +kernel

/-- **`T12.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t12_consistent`. -/
theorem acyclic_T12 : Acyclic T12.toGraph.PoSwRf := by decide +kernel

/-- **`T14.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t14_consistent`. -/
theorem acyclic_T14 : Acyclic T14.toGraph.PoSwRf := by decide +kernel

/-- **`T14.toGraph.erasePure`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `t14_erased_consistent`. -/
theorem acyclic_T14_erased : Acyclic T14.toGraph.erasePure.PoSwRf := by decide +kernel

/-- **`T15.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t15_consistent`. -/
theorem acyclic_T15 : Acyclic T15.toGraph.PoSwRf := by decide +kernel

/-! ## Graphs of `EventErasure` -/

/-- **`NecessityMo.W.toGraph.erasePure`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `NecessityMo.necessity_mo`. -/
theorem acyclic_NecessityMo_W_erased : Acyclic NecessityMo.W.toGraph.erasePure.PoSwRf :=
  by decide +kernel

/-! ## Graphs of `Rc11Witnesses` -/

/-- **`Rc11.Gp.proj Rc11.gp_frag`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `Rc11.gp_proj`. -/
theorem acyclic_Gp_proj : Acyclic (Rc11.Gp.proj Rc11.gp_frag).PoSwRf := by decide +kernel

/-- **`(Gc f).toGraph.proj (gc_frag f)`**, both values of `f` (C34, `Graph.PoSwRf`, `Acyclic`):
acyclic. Consistency: `Rc11.gc_proj`. -/
theorem acyclic_Gc_proj (f : Bool) :
    Acyclic ((Rc11.Gc f).toGraph.proj (Rc11.gc_frag f)).PoSwRf := by
  cases f <;> decide +kernel

/-! ## Graphs of `WitnessRoles` -/

/-- **`Gcj`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_roles`. -/
theorem acyclic_Gcj : Acyclic Gcj.PoSwRf := by decide +kernel

/-- **`Gpp`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_roles`. -/
theorem acyclic_Gpp : Acyclic Gpp.PoSwRf := by decide +kernel

/-! ## Graphs of `WitnessHandoff, WitnessLock` -/

/-- **`w1G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w1`. -/
theorem acyclic_w1G : Acyclic w1G.toGraph.PoSwRf := by decide +kernel

/-- **`w2G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w2`. -/
theorem acyclic_w2G : Acyclic w2G.toGraph.PoSwRf := by decide +kernel

/-- **`w3G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w3`. -/
theorem acyclic_w3G : Acyclic w3G.toGraph.PoSwRf := by decide +kernel

/-- **`w4G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w4`. -/
theorem acyclic_w4G : Acyclic w4G.toGraph.PoSwRf := by decide +kernel

/-- **`w5G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w5`. -/
theorem acyclic_w5G : Acyclic w5G.toGraph.PoSwRf := by decide +kernel

/-- **`w6G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w6`. -/
theorem acyclic_w6G : Acyclic w6G.toGraph.PoSwRf := by decide +kernel

/-- **`(w7G refOrders).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `witness_w7`. -/
theorem acyclic_w7G_ref : Acyclic (w7G refOrders).toGraph.PoSwRf := by decide +kernel

/-- **`(w7G rlxOrders).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `witness_w10`. -/
theorem acyclic_w7G_rlx : Acyclic (w7G rlxOrders).toGraph.PoSwRf := by decide +kernel

/-- **`(w8G refOrders).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `witness_w8`. -/
theorem acyclic_w8G_ref : Acyclic (w8G refOrders).toGraph.PoSwRf := by decide +kernel

/-- **`(w8G rlxOrders).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `witness_w10`. -/
theorem acyclic_w8G_rlx : Acyclic (w8G rlxOrders).toGraph.PoSwRf := by decide +kernel

/-- **`w9G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w9`. -/
theorem acyclic_w9G : Acyclic w9G.toGraph.PoSwRf := by decide +kernel

/-! ## Graphs of `WitnessSafeShared` -/

/-- **`s4G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s4`. -/
theorem acyclic_s4G : Acyclic s4G.toGraph.PoSwRf := by decide +kernel

/-- **`s4tG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s4_twin`. -/
theorem acyclic_s4tG : Acyclic s4tG.toGraph.PoSwRf := by decide +kernel

/-- **`s5G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s5`. -/
theorem acyclic_s5G : Acyclic s5G.toGraph.PoSwRf := by decide +kernel

/-- **`s6G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s6`. -/
theorem acyclic_s6G : Acyclic s6G.toGraph.PoSwRf := by decide +kernel

/-- **`s6tG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s6_twin`. -/
theorem acyclic_s6tG : Acyclic s6tG.toGraph.PoSwRf := by decide +kernel

/-- **`s7G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s7`. -/
theorem acyclic_s7G : Acyclic s7G.toGraph.PoSwRf := by decide +kernel

/-- **`s7tG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s7_twin`. -/
theorem acyclic_s7tG : Acyclic s7tG.toGraph.PoSwRf := by decide +kernel

/-- **`s8G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s8`. -/
theorem acyclic_s8G : Acyclic s8G.toGraph.PoSwRf := by decide +kernel

/-- **`s8tG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s8_twin`. -/
theorem acyclic_s8tG : Acyclic s8tG.toGraph.PoSwRf := by decide +kernel

/-! ## Graphs of `Corpus.ConcurrencyExec, Corpus.ConcurrencySafe` -/

/-- **`r46G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R46`. -/
theorem acyclic_r46G : Acyclic r46G.toGraph.PoSwRf := by decide +kernel

/-- **`r46TG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R46_twin`. -/
theorem acyclic_r46TG : Acyclic r46TG.toGraph.PoSwRf := by decide +kernel

/-- **`r47G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R47`. -/
theorem acyclic_r47G : Acyclic r47G.toGraph.PoSwRf := by decide +kernel

/-- **`r47TG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R47_twin`. -/
theorem acyclic_r47TG : Acyclic r47TG.toGraph.PoSwRf := by decide +kernel

/-- **`(r48G refOrders).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R48`. -/
theorem acyclic_r48G_ref : Acyclic (r48G refOrders).toGraph.PoSwRf := by decide +kernel

/-- **`r48TG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `r48T_consistent`. -/
theorem acyclic_r48TG : Acyclic r48TG.toGraph.PoSwRf := by decide +kernel

/-- **`r49G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R49`. -/
theorem acyclic_r49G : Acyclic r49G.toGraph.PoSwRf := by decide +kernel

/-- **`r49TG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R49_twin`. -/
theorem acyclic_r49TG : Acyclic r49TG.toGraph.PoSwRf := by decide +kernel

/-- **`(r50G .acquire).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R50`. -/
theorem acyclic_r50G_acq : Acyclic (r50G .acquire).toGraph.PoSwRf := by decide +kernel

/-- **`(r50G .relaxed).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `R50_twin`. -/
theorem acyclic_r50G_rlx : Acyclic (r50G .relaxed).toGraph.PoSwRf := by decide +kernel

/-- **`(r51G .release .acquire).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `R51`. -/
theorem acyclic_r51G : Acyclic (r51G .release .acquire).toGraph.PoSwRf := by decide +kernel

/-- **`r52G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R52`. -/
theorem acyclic_r52G : Acyclic r52G.toGraph.PoSwRf := by decide +kernel

/-- **`r53G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R53`. -/
theorem acyclic_r53G : Acyclic r53G.toGraph.PoSwRf := by decide +kernel

/-- **`r54G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R54`. -/
theorem acyclic_r54G : Acyclic r54G.toGraph.PoSwRf := by decide +kernel

/-- **`r55G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R55`. -/
theorem acyclic_r55G : Acyclic r55G.toGraph.PoSwRf := by decide +kernel

/-- **`r55hG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R55`. -/
theorem acyclic_r55hG : Acyclic r55hG.toGraph.PoSwRf := by decide +kernel

/-- **`r55TG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R55_twin`. -/
theorem acyclic_r55TG : Acyclic r55TG.toGraph.PoSwRf := by decide +kernel

/-- **`r56G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R56`. -/
theorem acyclic_r56G : Acyclic r56G.toGraph.PoSwRf := by decide +kernel

/-- **`r56hG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R56`. -/
theorem acyclic_r56hG : Acyclic r56hG.toGraph.PoSwRf := by decide +kernel

/-- **`r57G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R57`. -/
theorem acyclic_r57G : Acyclic r57G.toGraph.PoSwRf := by decide +kernel

/-- **`r58G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R58`. -/
theorem acyclic_r58G : Acyclic r58G.toGraph.PoSwRf := by decide +kernel

/-! ## Infinite graphs of `EventInfinite` and `EventFinitePastWitnesses` -/

/-- **`Infinite.G`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic, the relation being contained in
`mo`. Consistency: `Infinite.infinite_consistent`. -/
theorem acyclic_G1 : Acyclic Infinite.G.PoSwRf :=
  acyclic_of_order (lt := Infinite.mo) Infinite.mo_irrefl Infinite.mo_trans fun h => by
    rcases h with h | h | h
    · exact h.elim
    · exact absurd h (Infinite.not_sw _ _)
    · exact Infinite.rf_mo h

/-- **`G2.G`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic, the relation being contained in `po`.
Consistency: `witness_g2`. -/
theorem acyclic_G2 : Acyclic G2.G.PoSwRf :=
  acyclic_of_order (lt := G2.G.po) G2.G.po_irrefl G2.G.po_trans fun h => by
    rcases h with h | h | h
    · exact h
    · exact absurd h (G2.not_sw _ _)
    · exact h.elim

/-- **`G3.G`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic, `G3.rank` decreasing along the relation.
Consistency: `witness_g3`. -/
theorem acyclic_G3 : Acyclic G3.G.PoSwRf :=
  acyclic_of_order (lt := fun a b => G3.rank b < G3.rank a) (fun _ => Nat.lt_irrefl _)
    (fun h₁ h₂ => Nat.lt_trans h₂ h₁) fun h => by
    rcases h with h | h | h
    · exact G3.rank_posw (.inl h)
    · exact G3.rank_posw (.inr h)
    · exact h.elim

/-- **`G4.G`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic, the relation being contained in `po`.
Consistency: `G4.consistent`. -/
theorem acyclic_G4 : Acyclic G4.G.PoSwRf :=
  acyclic_of_order (lt := G4.G.po) G4.G.po_irrefl G4.G.po_trans fun h => by
    rcases h with h | h | h
    · exact h
    · exact absurd h (G4.not_sw _ _)
    · exact h.elim

/-- **`G4.G.erasePure`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic, the relation being empty.
Consistency: `witness_g4`. -/
theorem acyclic_G4_erased : Acyclic G4.G.erasePure.PoSwRf := by
  have hno : ∀ (x y : {e // ¬ G4.G.Pure e}), ¬ G4.G.erasePure.PoSwRf x y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ (h | h | h)
    · cases x with
      | mk n => exact hx rfl
      | w => exact h
    · exact G4.not_sw x y ((G4.G.erase_sw_iff (fun _ h => h) ⟨x, hx⟩ ⟨y, hy⟩).1 h)
    · exact h
  intro a h
  cases h with
  | single h => exact hno _ _ h
  | tail _ h => exact hno _ _ h

end Ern.CausalCycle
```

## 5. Objectif 3 — une trace sûre qui porte le cycle

Module `formal/Ern/CausalCycle/Trace.lean`. **Les deux énoncés imposés sont prouvés** :
l'exécution satisfait `SafeConcurrentTrace` (C51 item 2), son graphe porte le cycle de `CC`, Q1–Q4
et la lecture 12 tiennent, et le théorème 14d de la référence (`no_race`) s'applique : aucune paire
d'événements n'est en course. Les écritures initiales de `x` et de `y` sont représentées. Aucun
obstacle ; `witness_cc_safe_noinit` n'a pas lieu d'être.

### 5.1 Source complète du module

Contrat et état initial : ceux de la référence, sans redéfinition (`WitnessAtomic`, `WitnessBase`).
Pour mémoire, leurs sources :

```lean
def atomicStatics : Statics :=
  [((none, none, 0), true), ((some 0, none, 0), true), ((some 0, none, 0), true),
   ((some 0, none, 0), true), ((some 0, none, 0), true), ((some 0, none, 0), true),
   ((some 0, none, 0), true)]

def atomicDisc (l : Nat) : Option Discipline :=
  if l = 1 ∨ l = 2 then some (.atomic 4 4) else if l = 3 then some .synchronized
  else if l = 4 then some .confined else if l = 6 then some (.atomic 0 4) else none

abbrev kAtomic : KShared := testKS [1, 2, 3, 4, 5, 6] atomicDisc (fun _ => none)

def v0 : SC := SC.ofS3 (S3.init atomicStatics)
```

`pEv`, `lEv`, `accEv`, `rLeaf`, `wrS` et `kAtomic_conf` sont ceux de `WitnessSafeShared` ; `listK`,
`corresponds_of_check` de `WitnessExec` ; `initOrigin_of_check` et les lemmes `…_of_check` de
`WitnessSafeExec`. Aucun prédicat ni relation du modèle n'est défini. Le module, en entier (états,
étiquettes, graphe, correspondance, données, énoncés) :

```lean
import Ern.CausalCycle.Graph
import Ern.ConcurrencyModel.WitnessSafeShared

/-!
# A safe trace whose graph carries a cycle of `po ∪ sw ∪ rf` (C51 item 2; C34)

An execution of the reference from the initial state of Spec 1 §47 under the test contract of the
atomic witnesses (`WitnessAtomic`), with a hand-written graph in the format of `WitnessSafeShared`,
its correspondence K1–K4 and the data of reading 9. `x` is the leaf 1 and `y` the leaf 2, both
`Atomic(4, 4)`; the atomic unit of a leaf is the leaf itself.

Steps (`scL`), contexts numbered in their order of creation (C4):

* `c0`: `o1 := derive(root, Observe, {x, y})`, `o2 := derive(root, Observe, {x, y})`,
  `spawn c1` yielding `o1`;
* `c1`: `readShared(o1, x, relaxed)`, `spawn c2` yielding `o1`;
* `c2`: `writeShared(o1, {y})` of kind `store` with `relaxed`;
* `c0`: `spawn c3` yielding `o2`;
* `c3`: `readShared(o2, y, relaxed)`, `spawn c4` yielding `o2`;
* `c4`: `writeShared(o2, {x})` of kind `store` with `relaxed`.

Events of the graph (`scG`); `po` is the order of the indices within each context (C28):

* `c0`: `0` initial write of `x`, `1` initial write of `y` (C31; events of no step), `2` and `3`
  the two `derive`, `4` `spawn(c1)`, `10` `spawn(c3)`;
* `c1`: `5` `start(c1)`, `6` `R_rlx(x) = 42`, `7` `spawn(c2)`;
* `c2`: `8` `start(c2)`, `9` `W_rlx(y, 42)`;
* `c3`: `11` `start(c3)`, `12` `R_rlx(y) = 42`, `13` `spawn(c4)`;
* `c4`: `14` `start(c4)`, `15` `W_rlx(x, 42)`.

`rf`: `15 → 6`, `9 → 12`. `mo`: `0 → 15`, `1 → 9`. The events other than `2` and `3` are those of
the graph `CC` of `Ern.CausalCycle.Graph`, with the same `rf` and `mo`.

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

namespace Ern.CausalCycle

open Relation
open Ern.MemoryModel Ern.MemoryModel.Access
open Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {pm : ProviderMeta}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-! ## Material -/

/-- The labels of the execution (C4, C37, C39; Spec 1 §60). -/
def scL : List Label :=
  [.kernel 0 (.derive 0 [1, 2] .observe), .kernel 0 (.derive 0 [1, 2] .observe),
   .spawn 0 [1] [], .readShared 1 1 1 .relaxed 42, .spawn 1 [1] [],
   .writeShared 2 1 [2] (some .relaxed) .store, .spawn 0 [2] [],
   .readShared 3 2 2 .relaxed 42, .spawn 3 [2] [],
   .writeShared 4 2 [1] (some .relaxed) .store]

/-- After `c0 : derive(root, Observe, {x, y})`, authority 1 (Spec 1 §60). -/
def scS1 : SC := v0.set (deriveEff (v0.view 0) 0 [1, 2] .observe)
/-- After `c0 : derive(root, Observe, {x, y})`, authority 2 (Spec 1 §60). -/
def scS2 : SC := scS1.set (deriveEff (scS1.view 0) 0 [1, 2] .observe)
/-- After `c0 : spawn c1` yielding authority 1 (C4). -/
def scS3 : SC := spawnEff scS2 0 [1] []
/-- After `c1 : spawn c2` yielding authority 1 (C4). -/
def scS5 : SC := spawnEff scS3 1 [1] []
/-- After `c2 : writeShared({y})` (C39). -/
def scS6 : SC := wrS scS5 2 2
/-- After `c0 : spawn c3` yielding authority 2 (C4). -/
def scS7 : SC := spawnEff scS6 0 [2] []
/-- After `c3 : spawn c4` yielding authority 2 (C4). -/
def scS9 : SC := spawnEff scS7 3 [2] []
/-- After `c4 : writeShared({x})` (C39). -/
def scS10 : SC := wrS scS9 4 1

/-- The states of the execution; a `readShared` keeps the state (C37). -/
def scσ : Nat → SC × SyncReg × ArenaReg
  | 0 => (v0, [], []) | 1 => (scS1, [], []) | 2 => (scS2, [], []) | 3 => (scS3, [], [])
  | 4 => (scS3, [], []) | 5 => (scS5, [], []) | 6 => (scS6, [], []) | 7 => (scS7, [], [])
  | 8 => (scS7, [], []) | 9 => (scS9, [], []) | _ => (scS10, [], [])

/-- The graph of the execution (C27, C28, C31): one event per step, the `start` marker of each
created context, and the initial writes of `x` and `y`, non-atomic, designating their units, events
of `c0` before the events of its steps. -/
def scG : ListGraph 16 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨10, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => ⟨0, ⟨10, 1⟩, .marks (some (.unit 2 (.write 0))) none⟩
    | 2 => pEv 0 0 | 3 => pEv 0 1 | 4 => lEv 0 2 0 (.spawn 1)
    | 5 => lEv 1 2 1 (.start 1) | 6 => accEv 1 3 (.atomic 1 .relaxed (.read 42))
    | 7 => lEv 1 4 0 (.spawn 2)
    | 8 => lEv 2 4 1 (.start 2) | 9 => accEv 2 5 (.atomic 2 .relaxed (.write 42))
    | 10 => lEv 0 6 0 (.spawn 3)
    | 11 => lEv 3 6 1 (.start 3) | 12 => accEv 3 7 (.atomic 2 .relaxed (.read 42))
    | 13 => lEv 3 8 0 (.spawn 4)
    | 14 => lEv 4 8 1 (.start 4) | _ => accEv 4 9 (.atomic 1 .relaxed (.write 42))
  uRange := rLeaf
  rf := [(15, 6), (9, 12)]
  mo := [(0, 15), (1, 9)]

/-- The correspondence of the execution (C26–C28): the event of each step and the `start` marker
of each created context. -/
def scK : StepEvents (Fin 16) :=
  listK [2, 3, 4, 6, 7, 9, 10, 12, 13, 15] [(1, 5), (2, 8), (3, 11), (4, 14)] []

/-- The storage identity of an access event (reading 9; C27, C29, C50): the place of the accessed
leaf. -/
def scSid (e : Fin 16) : Nat :=
  if e.val = 0 ∨ e.val = 6 ∨ e.val = 15 then 1 else if e.val = 1 ∨ e.val = 9 ∨ e.val = 12 then 2
  else 0

/-- The initial writes (C31): the events `0` and `1`. -/
def scInit (e : Fin 16) : Bool := decide (e.val < 2)

/-- The data of reading 9 of the execution (C29, C31): the storage identities `scSid` and the
initial writes `scInit`. -/
def scD : AccessData scG.toGraph scL scK :=
  ⟨scSid, scInit, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := scL) (listK_none (by decide)) (by decide +kernel)⟩

/-! ## The execution and its correspondence -/

/-- The execution is an `EncapsulatedTrace` with named states from the initial state (C51.1). -/
theorem sc_run : EncapRun pm kAtomic mutexLayout scσ scL := by
  refine encapRun_of_steps fun i hi lbl hl => ?_
  match i, hi with
  | 0, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 1, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .kernel ⟨_, .ok (by decide), rfl⟩⟩
  | 2, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 3, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .readShared (.ok ⟨by decide, by decide, ⟨4, 4, rfl⟩, by decide, by decide⟩)⟩
  | 4, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 5, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩
  | 6, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 7, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .readShared (.ok ⟨by decide, by decide, ⟨4, 4, rfl⟩, by decide, by decide⟩)⟩
  | 8, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .spawn (.ok (by decide))⟩
  | 9, _ => cases hl; exact ⟨⟨by unfold RestrictedStep; decide, by decide_ctl, by decide⟩,
      .writeShared (.ok ⟨by decide, by decide, fun h => absurd rfl h⟩)⟩

/-- The correspondence K1–K4 of the execution, with the provenance of roles (C26–C28, C32, C47). -/
theorem sc_corresponds : Corresponds scG.toGraph scσ scL scK :=
  corresponds_of_check _ _ _ [(2, 1), (4, 2), (6, 3), (8, 4)] _ _ _ (by decide +kernel) (by decide)
    (by decide +kernel)

/-! ## The cycle -/

/-- The eight edges of the cycle (C28, C31, C32.2): `po`, `sw` (context creation) and `rf`. -/
theorem sc_edges : scG.toGraph.po 6 7 ∧ scG.toGraph.SW 7 8 ∧ scG.toGraph.po 8 9 ∧
    scG.toGraph.rf 9 12 ∧ scG.toGraph.po 12 13 ∧ scG.toGraph.SW 13 14 ∧ scG.toGraph.po 14 15 ∧
    scG.toGraph.rf 15 6 := by decide +kernel

/-- The edges of `sc_edges` form a cycle of `po ∪ sw ∪ rf` through the read of `x` (C34,
`Graph.PoSwRf`). -/
theorem sc_cycle : Relation.TransGen scG.toGraph.PoSwRf 6 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sc_edges
  exact (((((((TransGen.single (.inl h1)).tail (.inr (.inl h2))).tail (.inl h3)).tail
    (.inr (.inr h4))).tail (.inl h5)).tail (.inr (.inl h6))).tail (.inl h7)).tail (.inr (.inr h8))

/-! ## The initial writes, the pairs in conflict, the graph `CC` -/

/-- The initial writes of the execution (C31; C51 L3; reading 14): they are the events `0` and `1`;
each is `mo`-before the atomic write of its unit; no event of a step is `hb`-before one of them and
none is atomic; each is `hb`-before the two atomic accesses of its unit. -/
theorem sc_init :
    (∀ e, scD.init e = true ↔ e = 0 ∨ e = 1) ∧ scG.toGraph.mo 0 15 ∧ scG.toGraph.mo 1 9 ∧
    (∀ w, scD.init w = true →
      (∀ d, (∃ i, i < scL.length ∧ scK.ev i = some d) → ¬ scG.toGraph.HB d w) ∧
        ¬ scG.toGraph.Atomic w) ∧
    scG.toGraph.HB 0 6 ∧ scG.toGraph.HB 0 15 ∧ scG.toGraph.HB 1 9 ∧ scG.toGraph.HB 1 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The execution has no pair in conflict (C44–C46): its four classified accesses are atomic. The
conditions of C51 item 2 on such pairs hold of it with no pair to check. -/
theorem sc_noConflictPair (i j : Nat) (x y : LeafAccess) :
    ¬ ConflictPair kAtomic mutexLayout refOrders scσ scL i j x y :=
  forall_conflictPairs (P := fun _ _ _ _ => False) (by decide +kernel) i j x y

/-- The events of `CC` in the graph of the execution (C27, C28): the event of `CC` of index `a` is
the event `ccEv a` of `scG`. -/
def ccEv (a : Fin 14) : Fin 16 :=
  [0, 1, 4, 10, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15].getD a.val 0

/-- `ccEv` preserves and reflects `po`, `sw`, `rf` and `mo`, and keeps the kind, the atomicity and
the values of each event (C27, C28, C31, C32). -/
theorem sc_cc (a b : Fin 14) :
    (CC.toGraph.po a b ↔ scG.toGraph.po (ccEv a) (ccEv b)) ∧
    (CC.toGraph.SW a b ↔ scG.toGraph.SW (ccEv a) (ccEv b)) ∧
    (CC.toGraph.rf a b ↔ scG.toGraph.rf (ccEv a) (ccEv b)) ∧
    (CC.toGraph.mo a b ↔ scG.toGraph.mo (ccEv a) (ccEv b)) ∧
    CC.toGraph.kind? a = scG.toGraph.kind? (ccEv a) ∧
    (CC.toGraph.Atomic a ↔ scG.toGraph.Atomic (ccEv a)) ∧
    CC.toGraph.valR a = scG.toGraph.valR (ccEv a) ∧
    CC.toGraph.valW a = scG.toGraph.valW (ccEv a) := by
  revert a b; decide +kernel

/-! ## The witness -/

/-- **Safe trace with a causal cycle** (C51 item 2; C34, `Graph.PoSwRf`, `Acyclic`): the execution
is a `SafeConcurrentTrace`, and `po ∪ sw ∪ rf` is not acyclic on its graph. -/
theorem witness_cc_safe :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ scL scG.toGraph scK scD ∧
    ¬ Acyclic scG.toGraph.PoSwRf :=
  ⟨⟨sc_run, by decide +kernel, finitePast_fin _, by decide,
      orderLegal_of_check (by decide +kernel),
      stepOrders_of_check (listK_none (by decide)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide)) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      confinedExcl_of_check [4] 5 kAtomic_conf (by decide) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, sc_corresponds.lifecycle,
      lockEdge_none (by decide)⟩,
    fun h => h 6 sc_cycle⟩

/-- **Safe trace with a causal cycle, absence of race** (C52; C29–C31, C50; C33): Q1–Q4 and reading
12 hold for the execution, and no pair of events of its graph is in a race. -/
theorem witness_cc_safe_drf :
    CorrQ1 scG.toGraph scL scK scD ∧
    CorrQ2 kAtomic mutexLayout refOrders scσ scL scG.toGraph scK scD ∧
    CorrQ3 scD ∧
    CorrQ4 kAtomic mutexLayout refOrders scσ scL scK ∧
    CtlAtomic kAtomic mutexLayout scσ scL ∧ ∀ a b, ¬ scG.toGraph.Race a b := by
  have hq1 : CorrQ1 scG.toGraph scL scK scD := by unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders scσ scL scG.toGraph scK scD :=
    corrQ2_of_check (listK_none (by decide)) (by decide +kernel)
  have hq3 : CorrQ3 scD := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout scσ scL := ctlAtomic_of_check (by decide)
  exact ⟨hq1, hq2, hq3, corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl sc_corresponds
      (witness_cc_safe (pm := fun _ _ _ _ _ _ => false)).1 hq1 hq2 hq3 h12⟩

end Ern.CausalCycle
```

### 5.2 Table des étapes

`x` est la feuille 1, `y` la feuille 2. A = `c1`, B = `c2`, C = `c3`, D = `c4` : les identités
suivent l'ordre de création de la référence (C4 : l'identité du nouveau contexte est le nombre de
contextes). Le parent crée A puis C ; l'entrelacement place la création de C après l'écriture de
B, ce qui donne aux contextes les numéros de `CC`.

| Étape | Contexte | Étiquette | Issue | État après |
|---|---|---|---|---|
| 0 | `c0` | `.kernel 0 (.derive 0 [1, 2] .observe)` | `ok` | `scS1` : autorité 1, `Observe` sur `{x, y}`, dérivée de `root` |
| 1 | `c0` | `.kernel 0 (.derive 0 [1, 2] .observe)` | `ok` | `scS2` : autorité 2, `Observe` sur `{x, y}`, dérivée de `root` |
| 2 | `c0` | `.spawn 0 [1] []` | `ok` | `scS3` : `c1` (A) créé, autorité 1 cédée |
| 3 | `c1` | `.readShared 1 1 1 .relaxed 42` | `ok` | `scS3` (inchangé, C37) |
| 4 | `c1` | `.spawn 1 [1] []` | `ok` | `scS5` : `c2` (B) créé, autorité 1 cédée |
| 5 | `c2` | `.writeShared 2 1 [2] (some .relaxed) .store` | `ok` | `scS6` |
| 6 | `c0` | `.spawn 0 [2] []` | `ok` | `scS7` : `c3` (C) créé, autorité 2 cédée |
| 7 | `c3` | `.readShared 3 2 2 .relaxed 42` | `ok` | `scS7` (inchangé, C37) |
| 8 | `c3` | `.spawn 3 [2] []` | `ok` | `scS9` : `c4` (D) créé, autorité 2 cédée |
| 9 | `c4` | `.writeShared 4 2 [1] (some .relaxed) .store` | `ok` | `scS10` |

Chaque étape est `ok` et satisfait `RestrictedStep`, `ControllerRestriction` et `RightsReadFree`
(`sc_run`). A lit `x` par l'autorité 1 puis cède cette même autorité à B, qui écrit `y` par elle ;
de même C, D et l'autorité 2 (le brief admet que l'autorité cédée soit celle du lecteur).

### 5.3 Table des événements

`scG : ListGraph 16 Nat Nat Nat Nat`. Unités : `x = 1` (octets 8 à 15), `y = 2` (octets 16 à 23) ;
`uRange := rLeaf`. `po` est l'ordre des indices dans chaque contexte.

| Indice | Contexte | Événement | Étape | Identité (`scSid`) | `init` | Dans `CC` |
|---|---|---|---|---|---|---|
| 0 | `c0` | écriture non atomique de l'unité `x`, valeur 0 | aucune | 1 | `true` | 0 |
| 1 | `c0` | écriture non atomique de l'unité `y`, valeur 0 | aucune | 2 | `true` | 1 |
| 2 | `c0` | marqueur pur (`derive`) | 0 | 0 | `false` | — |
| 3 | `c0` | marqueur pur (`derive`) | 1 | 0 | `false` | — |
| 4 | `c0` | `spawn(c1)` | 2 | 0 | `false` | 2 |
| 5 | `c1` | `start(c1)` | marqueur | 0 | `false` | 4 |
| 6 | `c1` | `R_rlx(x) = 42` | 3 | 1 | `false` | 5 |
| 7 | `c1` | `spawn(c2)` | 4 | 0 | `false` | 6 |
| 8 | `c2` | `start(c2)` | marqueur | 0 | `false` | 7 |
| 9 | `c2` | `W_rlx(y, 42)` | 5 | 2 | `false` | 8 |
| 10 | `c0` | `spawn(c3)` | 6 | 0 | `false` | 3 |
| 11 | `c3` | `start(c3)` | marqueur | 0 | `false` | 9 |
| 12 | `c3` | `R_rlx(y) = 42` | 7 | 2 | `false` | 10 |
| 13 | `c3` | `spawn(c4)` | 8 | 0 | `false` | 11 |
| 14 | `c4` | `start(c4)` | marqueur | 0 | `false` | 12 |
| 15 | `c4` | `W_rlx(x, 42)` | 9 | 1 | `false` | 13 |

`rf` : `15 → 6`, `9 → 12`. `mo` : `0 → 15`, `1 → 9`.
Correspondance `scK = listK [2, 3, 4, 6, 7, 9, 10, 12, 13, 15] [(1, 5), (2, 8), (3, 11), (4, 14)] []`.

Le cycle (`sc_edges`, `sc_cycle`) :

```
6 --po--> 7 --sw--> 8 --po--> 9 --rf--> 12 --po--> 13 --sw--> 14 --po--> 15 --rf--> 6
```

### 5.4 Énoncés élaborés

Sortie de `#check`, espaces de noms `Ern.CausalCycle`, `Ern.ConcurrencyModel` et
`Ern.ConcurrencyModel.Events` ouverts :

```
@witness_cc_safe : ∀ {pm : ProviderMeta},
  SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ scL scG.toGraph scK scD ∧ ¬Acyclic scG.toGraph.PoSwRf
witness_cc_safe_drf : CorrQ1 scG.toGraph scL scK scD ∧
  CorrQ2 kAtomic mutexLayout refOrders scσ scL scG.toGraph scK scD ∧
    CorrQ3 scD ∧
      CorrQ4 kAtomic mutexLayout refOrders scσ scL scK ∧
        CtlAtomic kAtomic mutexLayout scσ scL ∧ ∀ (a b : Fin 16), ¬scG.toGraph.Race a b
```

Paramètres : `pm` est la donnée des métadonnées du fournisseur, quantifiée comme dans les témoins de
la référence ; `kAtomic`, `mutexLayout` et `refOrders` sont ceux de la référence ; `scσ`, `scL`,
`scG`, `scK` et `scD` sont les définitions closes de 5.1. Les arguments implicites sont
`E := Fin 16`, `U := Nat`, `V := Nat`, `S := Nat`. `witness_cc_safe_drf` n'a aucun paramètre.

### 5.5 Statut de chaque condition

Conditions de `SafeConcurrentTrace` (C51 item 2), dans l'ordre des champs de la structure :

| Champ | Condition | Statut | Preuve, et portée sur cette exécution |
|---|---|---|---|
| `run` | `EncapsulatedTrace` (C51.1) | **prouvé** | `sc_run` : dix étapes `ok`, chacune vérifiée |
| `consistent` | (a) `EventConsistent` (C34) | **prouvé** | `decide +kernel` : les sept conjoints |
| `finitePast` | (a) passé causal fini (C34) | **prouvé** | `finitePast_fin` : le graphe est fini |
| `ordinary` | (b) `OrdinaryAtomicOK` (C42) | **prouvé** | `decide` ; l'exécution n'a ni `read3` ni `write3` |
| `orderLegal` | (b) ordres mémoire (C40) | **prouvé** | `orderLegal_of_check` ; quatre accès `relaxed` |
| `stepOrders` | (b) accord des événements atomiques avec leurs étapes (C37, C39, C40) | **prouvé** | `stepOrders_of_check` ; quatre étapes concernées |
| `unitLeaf` | (b) unités et feuilles (C38) | **prouvé** | `unitLeaf_of_check` ; `x` ↔ unité 1, `y` ↔ unité 2 |
| `confinedExcl` | (c) première partie (C35) | **prouvé** | `confinedExcl_of_check [4] 5` : onze états, cinq contextes, feuille 4 |
| `confinedHandoff` | (c) seconde partie (C46) | **prouvé** | sans paire à vérifier : `sc_noConflictPair` |
| `synchronized` | (d) (C44) | **prouvé** | sans paire à vérifier : `sc_noConflictPair` |
| `inherited` | (e) `InheritedLegal` (C35–C40) | **prouvé** | `decide` ; l'exécution n'a pas de `writeShared` hérité |
| `handoff` | (f) `HandoffOrdered` (C44–C46) | **prouvé** | sans paire à vérifier : `sc_noConflictPair` |
| `lifetime` | (f) `LifetimeOrdered` (C51) | **prouvé** | L1, L2 : le graphe n'a pas d'événement de validité ; L3 : quatre instances, voir 5.6 |
| `lifecycle` | (f) cycle de vie (C47) | **prouvé** | `sc_corresponds.lifecycle` : quatre créations, K3 dans les deux sens |
| `lockOrder` | (f) `LockOrder` (C49) | **prouvé** | `lockEdge_none` ; l'exécution n'a pas d'`acquire` |

Les conditions sur les paires en conflit (`confinedHandoff`, `synchronized`, `handoff`) portent
sur les paires dont un accès au moins est non atomique (`ConflictPair`). Les quatre accès classés
de l'exécution sont atomiques : elle n'a aucune paire en conflit (`sc_noConflictPair`). Ces trois
conditions tiennent sans rien contraindre.

Prémisses de correspondance et lecture 12 (`witness_cc_safe_drf`) :

| Prémisse | Statut | Preuve, et portée |
|---|---|---|
| Correspondance K1–K4 (C26–C28) | **prouvé** | `sc_corresponds` (`corresponds_of_check`), provenance des rôles comprise |
| Q1 (C29, C31) | **prouvé** | six événements d'accès : quatre événements d'étapes, deux écritures initiales |
| Q2 (C30, C38, C50) | **prouvé** | `corrQ2_of_check` |
| Q3 (C51, C50) | **prouvé** | aucune paire d'événements en conflit n'a deux identités distinctes |
| Q4 (C26) | **prouvé** | `corrQ4_of_check` : les quatre étapes à accès classé ont un événement |
| `CtlAtomic` (lecture 12) | **prouvé** | `ctlAtomic_of_check` ; l'exécution n'a pas d'étape de contrôleur |
| `∀ a b, ¬ Race a b` (C33, C52) | **prouvé** | `no_race` (14d) appliqué à `witness_cc_safe`, `sc_corresponds`, Q1–Q3 et `CtlAtomic` |

### 5.6 Écritures initiales (C31)

- **Événements marqués `init`** : `0` (unité `x`) et `1` (unité `y`), et eux seuls (`sc_init`,
  premier conjoint). Ce sont des écritures non atomiques qui désignent leur unité
  (`.unit u (.write 0)`), dans le contexte `c0`, avant les événements de ses étapes, événements
  d'aucune étape (`init_writes`, `init_unstepped` de `scD`).
- **Place dans `mo`** : `0 → 15` et `1 → 9` (`sc_init`) : chaque écriture initiale est avant
  l'écriture atomique de son unité ; `MoTotal` tient (conjoint 2, champ `consistent`).
- **`init_origin`** : établi par `initOrigin_of_check`. Les deux branches de la disjonction
  tiennent pour chacune des deux écritures (`sc_init`, quatrième conjoint) : aucun événement
  d'étape n'est `hb`-avant elle, et elle n'est pas atomique.
- **L3 de `LifetimeOrdered`** : établi. Ses quatre instances sont explicites dans `sc_init` :
  `HB 0 6` et `HB 0 15` (les deux accès à `x`, dans `c1` et `c4`), `HB 1 9` et `HB 1 12` (les deux
  accès à `y`, dans `c2` et `c3`).
- **Unité lue sans écriture initiale représentée** : aucune. Les deux unités lues ont leur
  écriture initiale ; `leafData` et `unitData` (`noInit`) ne sont pas utilisés.

### 5.7 Relation du graphe à `CC`

`ccEv : Fin 14 → Fin 16` envoie les événements de `CC` sur ceux de `scG` (colonne « Dans `CC` » de
5.3). `sc_cc` prouve que `ccEv` conserve et reflète `po`, `sw`, `rf` et `mo`, et conserve la sorte
(`kind?`), l'atomicité et les valeurs lues et écrites de chaque événement. Les deux graphes ont donc
en commun les deux écritures initiales, les quatre accès atomiques, `rf`, `mo` et les quatre arêtes
`spawn → start`, dont les deux du cycle. `scG` a deux événements de plus, les marqueurs purs des
deux `derive` (indices 2 et 3). Les noms diffèrent : contextes `Nat` au lieu de `Fin 5`, unités 1 et
2 au lieu de 0 et 1.

### 5.8 Ordre des étapes et `rf`

L'étape 3 (`c1` lit `x`, valeur observée 42) précède dans la trace l'étape 9 (`c4` écrit `x`), dont
l'événement est la source `rf` de sa lecture ; à l'étape 3, `c4` n'existe pas (il est créé à
l'étape 8). Pour `y`, l'écriture (étape 5) précède la lecture (étape 7).

Remarque non formalisée : aucun entrelacement ne place les deux écritures avant leurs lectures.
La lecture de `c1` précède la création de `c2`, donc l'écriture de `c2` ; la lecture de `c3` précède
la création de `c4`, donc l'écriture de `c4`. Si l'écriture de `c4` précédait la lecture de `c1`,
la lecture de `c3` précéderait l'écriture de `c2`.

## 6. Constats sur les specs gelées

Trois constats. Passage et exemple concret ; aucune proposition de rédaction.

### 6.1 C34 : les conjoints 5 et 6 et le passé causal fini admettent un cycle de `po ∪ sw ∪ rf`

**Passage.** C34, conjoint 5 (« `hb` irreflexivity », avec `hb = (po ∪ sw)⁺`, C33) ; conjoint 6
(« Admissible ERN event graphs satisfy `acyclic(po ∪ rf)` ») ; paragraphe « Finite causal past for
unbounded event graphs » : la condition est `PrefixFinite((po ∪ sw ∪ rf)⁺)`, et « Every finite graph
satisfies this condition ».

**Exemple concret.** Le graphe `CC` (section 3), 14 événements. Il satisfait les sept conjoints
(`cc_consistent`) et le passé causal fini (`cc_finitePast`), n'a aucune course (`cc_noRace`), et
l'événement 5 est son propre prédécesseur strict pour `(po ∪ sw ∪ rf)⁺` (`cc_cycle`) :

```
R_rlx(x)=42 dans c1 --po--> spawn(c2) --sw--> start(c2) --po--> W_rlx(y,42)
   --rf--> R_rlx(y)=42 dans c3 --po--> spawn(c4) --sw--> start(c4) --po--> W_rlx(x,42) --rf--> R_rlx(x)=42 dans c1
```

Chacune des deux unions que C34 contraint est acyclique sur `CC` : `po ∪ sw` ne contient aucune
arête `rf`, et `po ∪ rf` ne passe d'un contexte à l'autre que par `rf`. Le cycle emprunte les deux
à la fois. La valeur 42 n'est écrite que par `c2` et `c4` ; les écritures initiales valent 0. `c2`
est créé par `c1` après que `c1` a lu 42, et `c4` par `c3` après que `c3` a lu 42. Le passé causal
de chaque événement du cycle est fini et contient cet événement.

Le jumeau `CCt`, mêmes événements, chaque lecture lisant l'écriture initiale, est acyclique
(`cct_acyclic`).

### 6.2 C51 item 2 et C52 : une trace sûre de la référence porte ce cycle

**Passage.** C51 item 2, conditions (a) à (f) de `SafeConcurrentTrace` ; (a) : « all relevant
event-graph consistency conditions hold ». C37, effet `ok` de `readShared` : les préconditions
locales de la transition ne demandent pas de source `rf` ; c'est le graphe qui doit satisfaire
`EventConsistent`, « including the existence and validity of the `rf` source ». C52 : toute
exécution issue d'une `SafeConcurrentTrace`, sous les prémisses de correspondance, est sans course.

**Exemple concret.** L'exécution de la section 5 : dix étapes `ok` depuis l'état initial de
Spec 1 §47 sous le contrat `kAtomic`, deux lectures et deux écritures atomiques `relaxed`, quatre
créations de contexte. Elle satisfait toutes les conditions de `SafeConcurrentTrace` telles que la
référence les formalise (`witness_cc_safe`), les prémisses Q1–Q4 et la lecture 12 ; le théorème 14d
s'applique et conclut à l'absence de course (`witness_cc_safe_drf`). Son graphe porte le cycle de
6.1. L'étape 3 observe la valeur 42 ; aucune étape antérieure n'écrit `x`, et la source `rf` de son
événement est l'événement de l'étape 9, exécutée par un contexte créé à l'étape 8.

Pour la condition (a), la référence retient `EventConsistent` et le passé causal fini, les deux
conditions de graphe que C34 énonce. C51 ne nomme pas d'autre condition de graphe. Les conditions
(c), (d) et la partie `HandoffOrdered` de (f) portent sur des paires dont un accès est non atomique
: l'exécution n'en a aucune (`sc_noConflictPair`), elles ne la contraignent pas.

### 6.3 C26 et C37 : aucun passage ne relie `rf` à l'ordre des transitions

**Passage.** C26 item 3 : le graphe est « induced by the abstract steps and their concrete
realizations », avec les relations `po`, `rf`, `mo` et `sw`. C26, paragraphe « The ordering of
transitions… » : l'ordre des transitions est un entrelacement abstrait, « not a hardware memory
order », et il n'implique pas `hb` entre événements de contextes distincts. C37, effet `ok` : la
source `rf` d'une observation relève de `EventConsistent`, pas des préconditions de la transition.
C26 ne dit pas si la source `rf` d'une lecture doit être l'événement d'une transition antérieure ;
aucune clause de C26 à C34 ne l'énonce.

**Exemple concret.** Dans l'exécution de la section 5, l'événement de l'étape 3 lit par `rf`
l'événement de l'étape 9. La correspondance K1–K4 de la référence (`Corresponds`, qui cite C26 à
C28, C32 et C47) relie les étapes à `po` et aux rôles de cycle de vie ; aucune de ses clauses ne
relie `rf` à l'ordre des étapes, et `sc_corresponds` tient.

**Portée.** Le verdict de l'objectif 3 vaut pour la référence telle qu'elle est gelée à `9cc731c`.
Il dépend de ce point : si C26 était lu comme demandant que la source `rf` d'une lecture soit
l'événement d'une transition antérieure, la remarque de 5.8 (non formalisée) indique qu'aucun
entrelacement ne le permettrait pour ce graphe. Cette investigation ne choisit pas de lecture : la
lecture est celle de la référence, fixée au commit de base. Le constat 6.1, sur le graphe seul, ne
dépend pas de ce point.

## 7. Ce que l'investigation n'établit pas

- **Niveau programme.** Aucun programme ERN n'est exhibé. Les valeurs sont des données du graphe et
  des étiquettes : la valeur observée par `readShared` est portée par l'étiquette et n'est pas
  contrainte par la transition (C37). Que la lecture de 42 dépende ou non, dans un programme, de la
  création du contexte qui l'écrit n'est pas représenté. Qu'un programme sûr et bien typé engendre
  ou non cette exécution relève de l'obligation de correction des Specs 3 et 4 (C51), hors
  périmètre.
- **Cibles physiques.** Rien n'est dit de la possibilité de ce comportement sur une cible, ni de la
  correction de sa compilation (`OB-C22`, `OB-C27`).
- **Renforcement.** Aucune variante de `NoThinAir` ni révision de C34 n'est examinée ; rien n'est
  prouvé d'une relation renforcée : ni suffisance, ni préservation par effacement, ni rapport à
  RC11.
- **Portée de l'inventaire.** La liste (a) décide `Acyclic G.PoSwRf` sur les graphes clos que la
  référence prouve cohérents, et sur eux seuls. Elle ne dit rien des graphes en général, ni des
  théorèmes généraux de la liste (b), qui ne sont pas redémontrés.
- **La remarque de 5.8** sur les entrelacements n'est pas formalisée.
- **Fidélité de la correspondance à C26.** L'investigation ne dit pas si C26 demande davantage de
  la correspondance que K1–K4 (constat 6.3).
- **Énoncé laissé ouvert.** Aucun.

## 8. Décisions de représentation prises, et suggestions

**Décisions.**

1. *Instances de décidabilité* (`decPoSwRf`, `decAcyclicPoSwRf`, `Graph.lean`). La référence décide
   `PoRf` et `EventConsistent`, pas `PoSwRf`. Les deux instances sont des dispositifs de preuve ;
   elles n'apparaissent dans aucun énoncé.
2. *Lemme `acyclic_of_order`* (`Inventory.lean`) : une relation contenue dans une relation
   irréflexive et transitive est acyclique. Lemme d'ordre, sans axiome, utilisé pour quatre des
   cinq graphes infinis. Il ne porte sur aucune notion du modèle.
3. *Famille `Gc`.* `Rc11.gc_proj` est paramétré par `f : Bool`. `acyclic_Gc_proj` est énoncé pour
   tout `f` et prouvé par cas ; il s'ajoute aux 66 graphes clos.
4. *Autorités de l'objectif 3.* Le parent dérive deux autorités `Observe` sur `{x, y}`. A lit `x`
   par l'autorité 1 et la cède à B ; C lit `y` par l'autorité 2 et la cède à D. Dix étapes au lieu
   de douze avec une dérivation par feuille.
5. *Entrelacement.* Le parent crée A, puis C après l'écriture de B. Les identités des contextes
   sont alors celles de `CC` (A = `c1`, B = `c2`, C = `c3`, D = `c4`).
6. *Origine des écritures initiales.* Les événements 0 et 1 ont pour origine `⟨10, 0⟩` et
   `⟨10, 1⟩` : l'indice 10 est la longueur de la trace, celui d'aucune étape, comme le fait
   `r55hG` de la référence (`⟨5, 0⟩` pour cinq étapes).
7. *Identités de stockage* (`scSid`) : 1 pour les événements de `x`, 2 pour ceux de `y`, 0 pour
   les événements sans accès (le champ n'est lu que sur les événements d'accès).
8. *`pm` dans `witness_cc_safe_drf`.* L'énoncé imposé ne mentionne pas `pm` ; `no_race` demande une
   `SafeConcurrentTrace pm …`. La preuve instancie `witness_cc_safe` en `pm := fun _ _ _ _ _ _ =>
   false`. `witness_cc_safe` vaut pour tout `pm`, et l'exécution n'a pas d'étape `alloc`.
9. *Énoncés non imposés* (`Trace.lean`) : `sc_run`, `sc_corresponds`, `sc_edges`, `sc_cycle`,
   lemmes des deux énoncés imposés ; `sc_init`, `sc_noConflictPair` et `sc_cc` (avec `ccEv`), qui
   rendent vérifiables les affirmations des sections 5.5 à 5.7.
10. *Modules.* `Inventory.lean` et `Trace.lean`, sous `formal/Ern/CausalCycle/`.

**Suggestions.**

- Les huit théorèmes généraux de la liste (b) sont les énoncés de la référence dont la conclusion
  porte `EventConsistent` ou `NoThinAir` ; la liste (a) établit qu'aucun graphe clos prouvé cohérent
  par la référence ne porte de cycle de `po ∪ sw ∪ rf`. Ce sont des faits ; ce rapport n'en tire
  aucune proposition.
- Les scripts d'audit et de parcours de l'environnement ne sont pas commités. Ils peuvent être
  fournis.
