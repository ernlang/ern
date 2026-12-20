# ERN — Spec 1 : archivage puis suppression des branches du chantier d'audit

Dépôt `ernlang/ern`, exécuté le 2026-12-13.

Ordre suivi : état de départ, archives, contrôle, suppressions.

Aucun cas d'arrêt.

Ce qui n'a pas été fait :
- aucun fichier suivi modifié, aucun commit, aucune étiquette ;
- `main` n'a été ni avancée ni modifiée, en local comme sur `origin` ;
- aucun push forcé, aucun hook exécuté ;
- ni `gc`, ni `prune`, ni `reflog expire`.

## 1. État au départ

Après `git fetch origin`, en lecture seule.

**Sur `origin`.**
- `refs/heads/main` est à `4a820ca9a164e69fc21ccc79e277181558f0543b`, comme attendu.
- `refs/pull/7/head` est à `65955df5a1a2518046112ac3bba432f5c3025f59`, comme attendu.
- `refs/archive/*` compte dix-sept références, toutes au commit attendu.
- Les deux références à créer étaient absentes.
- Branches : `main` seule. `reference/memory-model-v0.1-stability` avait déjà été supprimée à la fusion.
- Étiquettes : `concurrency-model-v0`, `concurrency-model-v0.1`, `memory-model-v0`, `memory-model-v0.1`. Aucune n'a été touchée.

**Branche courante.** `reference/memory-model-v0.1-stability`, l'une des deux à supprimer.

**Branches locales**, avec leur tête :

| Branche | Tête | Suivi |
|---|---|---|
| `claude/vibrant-rubin-4ba09b` | `9cc731c0ce9666904e888d265b0bab341c6c0f7f` | aucun |
| `formal/spec1-dn001` | `bf936c02906d60a91393655f4b67d4edfc946e24` | aucun |
| `formal/spec2-causal-cycle` | `c67f03f7a1c90e627f3c835832d3d9d8d3f1e0d6` | aucun |
| `formal/spec2-v0.1` | `af4ac417d9c0e49bd9fe2f15d6fcf5c07595cb8d` | aucun |
| `formal/spec3-b1` | `abd0de0c9f0c266d04663b1e7bf3061b0fd1be80` | aucun |
| `formal/spec3-m1` | `a97570f5007ad62b7e045192db15c504bff1165d` | aucun |
| `formal/spec3-m2` | `8da334b8a1736016c22b89b30c55c29e9ff13f9c` | aucun |
| `main` | `436141f84bf418cf7c130e614abd7ac333d8e680` | `origin/main`, en retard de 1 |
| `reference/concurrency-model-v0.1` | `83b7861bde494271f063cada0110c30f8cfcf270` | `origin/reference/concurrency-model-v0.1`, disparue |
| `reference/memory-model-v0.1-stability` | `65955df5a1a2518046112ac3bba432f5c3025f59` | `origin/reference/memory-model-v0.1-stability`, disparue |

**Arbres de travail.**
- `/Users/guygouri/Devlab/ernlang/ern`, sur `reference/memory-model-v0.1-stability` à `65955df`.
- `/Users/guygouri/Devlab/ernlang/ern/.claude/worktrees/vibrant-rubin-4ba09b`, HEAD détachée à `83b7861`.

**Remises.** Aucune.

**Fichiers suivis modifiés.** Aucun.

**Fichiers non suivis.**
- `formal/reports/spec1-dn001.md`
- `formal/reports/spec1-gai.md`
- `formal/reports/spec1-stability.md`
- `formal/reports/.DS_Store` est ignoré par Git, pas seulement non suivi.

**Seconde archive.** `H`, la tête de la branche locale `formal/spec1-dn001`, est exactement `bf936c02906d60a91393655f4b67d4edfc946e24` (cas 1). Aucun commit n'a été ajouté depuis `bf936c0`.

## 2. Archives créées

Il y en a deux. Chaque push a été lancé avec `core.hooksPath` pointant vers un répertoire vide créé pour l'occasion. Destination écrite en entier, sans `--force` ni `+`. Les deux sorties ont le code `0`.

| Référence créée sur `origin` | Commit | Provenance |
|---|---|---|
| `refs/archive/reference/memory-model-v0.1-stability` | `65955df5a1a2518046112ac3bba432f5c3025f59` | `refs/pull/7/head` sur `origin` ; commit déjà présent en local |
| `refs/archive/formal/spec1-dn001` | `bf936c02906d60a91393655f4b67d4edfc946e24` | branche locale `formal/spec1-dn001`, jamais poussée |

Sortie Git :

```
 * [new reference]   65955df5a1a2518046112ac3bba432f5c3025f59 -> refs/archive/reference/memory-model-v0.1-stability
 * [new reference]   bf936c02906d60a91393655f4b67d4edfc946e24 -> refs/archive/formal/spec1-dn001
```

## 3. Contrôle et liste finale de `refs/archive/*` sur `origin`

`git ls-remote origin 'refs/archive/*'` renvoie dix-neuf lignes. Je les ai comparées par `diff`, après tri, à la liste attendue : les dix-sept du départ et les deux nouvelles. La sortie du `diff` est vide, code `0`.

| Référence | Commit |
|---|---|
| `refs/archive/docs/concurrency-clause-locations` | `0e74b50e9403d4b8b29f43ee94bb497945ee57c5` |
| `refs/archive/formal/access_model_0.1` | `4e7cdbc2b9588ecb32cb6b07e991623a823f5fbe` |
| `refs/archive/formal/derivability_0.1` | `25e42b65984a55bab4c4b58d7628bd9b4aedd8e2` |
| `refs/archive/formal/memory_model_0.2` | `060b9e8fe8ee88f1c79f0768c348e83beeef36ea` |
| `refs/archive/formal/memory_model_0.3` | `1adbb0aee590d7f37260226714ad9e3a02770741` |
| `refs/archive/formal/refinement_0.1` | `278a42d53d386b25d61c9f78f5ccbf4a47d8d77c` |
| `refs/archive/formal/spec1-dn001` (nouvelle) | `bf936c02906d60a91393655f4b67d4edfc946e24` |
| `refs/archive/formal/spec2-causal-cycle` | `c67f03f7a1c90e627f3c835832d3d9d8d3f1e0d6` |
| `refs/archive/formal/spec2-m1` | `d77f7a6b039d6c2c4ec6e2cc1ab78615ccbd9eb6` |
| `refs/archive/formal/spec2-m2` | `e30355f51ba71c12effe48b95cc0bd98731e9110` |
| `refs/archive/formal/spec2-m3` | `b4d18ce67d1f1159454f1d3b8bb58920ae36a2e3` |
| `refs/archive/formal/spec2-m4` | `41886e11192eaf0ab74744fe221c2c599364cb89` |
| `refs/archive/formal/spec2-v0.1` | `af4ac417d9c0e49bd9fe2f15d6fcf5c07595cb8d` |
| `refs/archive/formal/validation_0.1` | `7d24495fdb8cc4a1f5edf2bbce3359fe6fe39333` |
| `refs/archive/reference/concurrency-model-v0` | `00a65649d43c9925f35399ffd4d6dc09510b1a08` |
| `refs/archive/reference/concurrency-model-v0-fidelity` | `423c35968571d0beb851ef9e7338838ec85d4724` |
| `refs/archive/reference/concurrency-model-v0.1` | `83b7861bde494271f063cada0110c30f8cfcf270` |
| `refs/archive/reference/memory-model-v0` | `9b33c2642d98ac6085d91812d8e4484d9af3e5f3` |
| `refs/archive/reference/memory-model-v0.1-stability` (nouvelle) | `65955df5a1a2518046112ac3bba432f5c3025f59` |

Au même moment, toujours sur `origin` : `refs/heads/main` reste à `4a820ca` et `refs/pull/7/head` à `65955df`. `main` y est la seule branche.

## 4. Branches supprimées

**Sur `origin`.** Aucune suppression. `reference/memory-model-v0.1-stability` n'y existait plus déjà au départ ; aucun push de suppression n'a été lancé.

**En local.** Je suis d'abord passé sur `main` par `git switch main`, sans forcer : code `0`, HEAD à `436141f`. `main` n'a pas été avancée et reste en retard de 1 sur `origin/main`.

J'ai ensuite revérifié la tête de chaque branche, puis lancé `git branch -D` :

| Branche locale supprimée | Dernier commit |
|---|---|
| `formal/spec1-dn001` | `bf936c02906d60a91393655f4b67d4edfc946e24` docs(formal): drop the external reference from the DN001Placement witness docstrings |
| `reference/memory-model-v0.1-stability` | `65955df5a1a2518046112ac3bba432f5c3025f59` feat(memory-model): prove stability under observation (§21) in the Lean reference |

Les deux commits restent présents en local (`git cat-file -t` renvoie `commit`), et sur `origin` sous leurs archives.

`git fetch --prune origin` n'a rien élagué de plus : les références de suivi des deux branches avaient déjà disparu. Seules restent `origin/HEAD` et `origin/main`.

## 5. Branches laissées, et pourquoi

Toutes sont hors périmètre ; aucune n'a été touchée.

| Branche locale | Tête | Raison |
|---|---|---|
| `main` | `436141f` | hors périmètre ; non avancée, en retard de 1 sur `origin/main` |
| `claude/vibrant-rubin-4ba09b` | `9cc731c` | hors périmètre |
| `formal/spec2-causal-cycle` | `c67f03f` | hors périmètre ; tête égale à son archive |
| `formal/spec2-v0.1` | `af4ac41` | hors périmètre ; tête égale à son archive |
| `formal/spec3-b1` | `abd0de0` | hors périmètre ; Spec 3 en cours |
| `formal/spec3-m1` | `a97570f` | hors périmètre ; Spec 3 en cours |
| `formal/spec3-m2` | `8da334b` | hors périmètre ; Spec 3 en cours |
| `reference/concurrency-model-v0.1` | `83b7861` | hors périmètre ; branche amont disparue, tête égale à son archive |

Sur `origin`, il ne reste que `main` ; aucune autre branche distante.

## 6. Arbres de travail et remises

Arbres de travail, après l'opération :
- `/Users/guygouri/Devlab/ernlang/ern` est sur `main` à `436141f`.
- `/Users/guygouri/Devlab/ernlang/ern/.claude/worktrees/vibrant-rubin-4ba09b` est en HEAD détachée à `83b7861`, sans modification. Il n'a pas été retiré. Il n'extrait aucune des deux branches supprimées, il n'a donc rien bloqué.

Remises : aucune.

## 7. Fichiers non suivis

Inchangés : ni supprimés, ni déplacés, ni commités, et pas de `git clean`.
- `formal/reports/spec1-dn001.md`
- `formal/reports/spec1-gai.md`
- `formal/reports/spec1-stability.md`
- `formal/reports/spec1-archivage.md`, le présent rapport
- `formal/reports/.DS_Store`, ignoré

## 8. Emplacement des trois rapports du chantier

| Rapport | Emplacement |
|---|---|
| `spec1-dn001.md` | non suivi, dans l'arbre de travail principal (`formal/reports/`) |
| `spec1-gai.md` | non suivi, dans l'arbre de travail principal (`formal/reports/`) |
| `spec1-stability.md` | non suivi, dans l'arbre de travail principal (`formal/reports/`) |

Aucun n'est suivi dans une archive. Vérifications :
- `git ls-tree -r --name-only … -- formal/reports/` est vide sur `bf936c0`, `65955df` et `4a820ca` ;
- `git log --all -- formal/reports/spec1-*.md` ne renvoie rien ;
- les dix-neuf commits d'archive sont présents en local, et aucun ne contient un fichier `formal/reports/spec1-*`.

Seule copie : ce dossier non suivi.

## 9. Suggestions, sans action

- La `main` locale est en retard de 1 sur `origin/main` (`4a820ca`). Un `git pull --ff-only` la mettrait à jour.
- Trois branches locales ont une tête égale à leur archive sur `origin` et pourraient être supprimées selon la même convention :
  - `formal/spec2-causal-cycle` ;
  - `formal/spec2-v0.1` ;
  - `reference/concurrency-model-v0.1`.
- Les trois rapports du chantier n'existent qu'en un exemplaire, non suivi et local. Une copie hors du dépôt les protégerait d'un `git clean` accidentel.
