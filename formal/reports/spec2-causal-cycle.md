# ERN Spec 2 — investigation du cycle causal

Branche `formal/spec2-causal-cycle`, créée depuis `main` (`9cc731c0ce9666904e888d265b0bab341c6c0f7f`).
Jamais mergée, jamais poussée. Ce rapport est la seule pièce destinée à la vérification : il
reproduit en entier le source de chaque définition et de chaque énoncé nouveau.

État de ce document : sections 1 à 3 (objectif 1). Les sections 4 à 8 sont ajoutées par les commits
suivants.

## 1. État Git et build

| Élément | Valeur |
|---|---|
| Commit de base | `9cc731c0ce9666904e888d265b0bab341c6c0f7f` (`main`, étiquette `concurrency-model-v0`) |
| Tête du dernier commit de code de l'objectif 1 | `992c1fa1769f4a579aee3da4a0126038a7f0d378` |
| Tête du dernier commit de code | `992c1fa1769f4a579aee3da4a0126038a7f0d378` (à ce stade) |

`git diff --name-status 9cc731c0ce9666904e888d265b0bab341c6c0f7f 992c1fa` :

```
A	formal/Ern/CausalCycle/Graph.lean
```

`git status --short` à `992c1fa`, après le build et au moment du script d'audit : sortie vide.

Build : `~/.elan/bin/lake build`, lancé dans `formal/`.

| | Résultat | Travaux | Avertissements |
|---|---|---|---|
| À `9cc731c` (avant tout fichier nouveau) | `Build completed successfully` | 116 | 0 |
| À `992c1fa` | `Build completed successfully` | 117 | 0 |

Le module `Ern.CausalCycle.Graph` est construit par `lake build` sans import dans `formal/Ern.lean`
(`globs = ["Ern.*"]`) : le nombre de travaux passe de 116 à 117, et la ligne
`Built Ern.CausalCycle.Graph` figure au journal. Le cas d'arrêt 2 ne se présente pas.

Les deux `grep` :

- `grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .` : aucune ligne ;
- `grep -rn 'noncomputable' formal/Ern/CausalCycle/` : aucune ligne.

## 2. Audit des axiomes

Script du brief, lancé par `lake env lean` depuis `formal/`, hors dépôt, avec un import par module
nouveau (`import Ern.CausalCycle.Graph`). Le script a compilé tel qu'il est écrit dans le brief, le
contrôle de l'ensemble d'axiomes (`bad`) compris : aucune correction de transcription.

Identité de la base : `git diff --name-status` ci-dessus ne montre qu'une ligne `A`, sous
`formal/Ern/CausalCycle/` ; `git status --short` est vide au moment du script ; `lake build` vient
d'être relancé.

Sortie complète du script à `992c1fa` :

```
new constants: 23; with Classical.choice: 15
axioms outside the allowed set: 0
choice provenance violations: 0
reference origins of Classical.choice (reference constant <- new constants using it directly):
  Ern.ConcurrencyModel.Events.Graph.instDecidableEventConsistent <- [Ern.CausalCycle.cct_consistent, Ern.CausalCycle.cc_consistent]
  Ern.ConcurrencyModel.Events.instDecidableRelFinRfToGraph <- [Ern.CausalCycle.cct_consistent, Ern.CausalCycle.cc_consistent, Ern.CausalCycle.cc_edges, Ern.CausalCycle.cct_acyclic, Ern.CausalCycle.cc_noRace, Ern.CausalCycle.cct_noRace]
  Ern.ConcurrencyModel.Events.Enum.decTransGen <- [Ern.CausalCycle.decAcyclicPoSwRf]
  Ern.ConcurrencyModel.Events.instDecidableRelFinMoToGraph <- [Ern.CausalCycle.cct_consistent, Ern.CausalCycle.cc_consistent, Ern.CausalCycle.cc_edges, Ern.CausalCycle.cct_acyclic, Ern.CausalCycle.cc_noRace, Ern.CausalCycle.cct_noRace]
  Ern.ConcurrencyModel.Events.Graph.instDecidableRace <- [Ern.CausalCycle.cc_noRace, Ern.CausalCycle.cct_noRace]
```

Les 23 constantes nouvelles, par parcours de l'environnement (module, sorte, nom) : 13 déclarations
écrites et 10 constantes auxiliaires engendrées par Lean (`_proof_…`).

```
Ern.CausalCycle.Graph def Ern.CausalCycle.CC
Ern.CausalCycle.Graph def Ern.CausalCycle.CCt
Ern.CausalCycle.Graph def Ern.CausalCycle.decAcyclicPoSwRf
Ern.CausalCycle.Graph def Ern.CausalCycle.decPoSwRf
Ern.CausalCycle.Graph theorem Ern.CausalCycle.CC._proof_1
Ern.CausalCycle.Graph theorem Ern.CausalCycle.CC._proof_2
Ern.CausalCycle.Graph theorem Ern.CausalCycle.CC._proof_3
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cc_consistent
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cc_consistent._proof_1_1
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cc_cycle
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cc_edges
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cc_edges._proof_1_1
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cc_finitePast
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cc_noRace
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cc_noRace._proof_1_1
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cc_not_acyclic
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cct_acyclic
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cct_acyclic._proof_1_1
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cct_consistent
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cct_consistent._proof_1_1
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cct_noRace
Ern.CausalCycle.Graph theorem Ern.CausalCycle.cct_noRace._proof_1_1
Ern.CausalCycle.Graph theorem Ern.CausalCycle.decPoSwRf._proof_1
```

`#print axioms` de chaque théorème nouveau, et des quatre définitions :

```
'Ern.CausalCycle.cc_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cc_finitePast' depends on axioms: [propext]
'Ern.CausalCycle.cc_noRace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cc_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cc_cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cc_not_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cct_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cct_noRace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.cct_acyclic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.decPoSwRf' depends on axioms: [propext, Quot.sound]
'Ern.CausalCycle.decAcyclicPoSwRf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.CausalCycle.CC' depends on axioms: [propext]
'Ern.CausalCycle.CCt' depends on axioms: [propext]
```

`Classical.choice` n'entre que par les cinq constantes de la base que nomme la sortie du script :
les instances de décision de `EventDecide` (`instDecidableEventConsistent`, `instDecidableRace`,
`instDecidableRelFinRfToGraph`, `instDecidableRelFinMoToGraph`, `Enum.decTransGen`). Aucune
constante nouvelle n'utilise directement une constante hors `Ern` qui porte cet axiome.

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
