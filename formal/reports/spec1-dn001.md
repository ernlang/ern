# ERN — Spec 1 : corpus de recherche DN001 et inventaire préparatoire GAI

- Branche : `formal/spec1-dn001`, créée depuis `main` à `436141f84bf418cf7c130e614abd7ac333d8e680`, non poussée, non fusionnée.
- Tête de branche : `579e8a001a2c189a46b34e91a3b562152d5579ad` (un commit : `test(formal): add corpus DN001 machine, kernel, arena and refinement cases`).
- Fichiers ajoutés :
  - `formal/Ern/Corpus/DN001Machine.lean` : T1, S84 ;
  - `formal/Ern/Corpus/DN001Kernel.lean` : A2 sauf T2-R, et A3 ;
  - `formal/Ern/Corpus/DN001Refinement.lean` : T2-R.
- Fichier modifié : `formal/Ern.lean`, trois lignes d'import, rien d'autre.
- Ce rapport n'est pas suivi par Git.

## 1. Passages de la spécification lus

Source unique : `specs/ERN_Memory_Model_Specification_v0.1.md`. Passages lus en entier avant d'encoder :

- §9 : allocations abstraites, état admissible, création brute (¶1–¶11) ;
- §13 ;
- §15 : lecture typée, conditions 1–7 ;
- §16 : écriture typée, ¶5 lecture-après-écriture ;
- §20.1, §20.2, §20.3 ;
- §40 ;
- §43, §44, §45 ;
- §60 à §73 : opérations du noyau sauf `pin` et `unpin` (O15, O16 : §74, §75), avec le préambule de la Partie IX ;
- §76, §77, §78 ;
- §82 : préambule, §82.1–§82.7 ;
- §84, §85, §86.

Relus pendant l'encodage, pour la citation exacte : §9, §15, §16, §20, §45, §62, §63, préambule de la Partie IX, §69, §70, §71, §72, §73, §84, §86.

## 2. Tableau des cas

Les verdicts attendus viennent du matériel de la tâche. Tous les théorèmes sont décidés par `decide`.

| Id | Classe | Attendu (matériel) | Obtenu | Jumeau | Théorème Lean |
|---|---|---|---|---|---|
| T1 | N2 | créations et écritures `ok`, deux états admissibles ; lecture `ok` base 4, `ub` base 5 | identique ; à base 5, seule la partie décidable de l'obligation (`addr % 4 = 0`) échoue, `CanRead` vaut et la partie statique est `True` | base 4 (`ok`, octets écrits) | `Ern.Corpus.DN001Machine.T1` |
| S84 | N2 | `ub` | `ub` ; §15.3 échoue (octets 4–7 non initialisés) | lecture de la première moitié, `ok` avec les octets écrits | `Ern.Corpus.DN001Machine.S84` |
| T2, F01 | Lib | tout `ok`, lecture finale comprise, sous réserve de §66.3 | tout `ok` ; `Read3Pre` ne représente pas la réserve §66.3 (dit dans la docstring) | — | `Ern.Corpus.DN001Kernel.T2` |
| T2-R | R | octets lus par b2 = octets écrits par b1 | identique : lecture brute `ok` ; `readVal` après lecture = `readVal` juste après l'écriture de b1 = `writtenBytes (wv 5) 0 8` ; plage non initialisée avant cette écriture | — | `Ern.Corpus.DN001Refinement.T2R` |
| F02 | Lib | tout `ok` | tout `ok` (sans représentation de §66.3) | — | `Ern.Corpus.DN001Kernel.F02` |
| T3, F03, F04 | Lib | tout `ok` ; après `reset`, x actif tenu par r ; après `endUse(r)`, x inactif et root(buf) de nouveau `Modify` effectif sur buf | identique ; en plus, root(buf) sans mode effectif tant que x est actif | — | `Ern.Corpus.DN001Kernel.T3` |
| F05 | Lib | tout `ok` | tout `ok` ; x inactif après son `release` | — | `Ern.Corpus.DN001Kernel.F05` |
| T4, F06, F11 | N3 | tout `ok` ; après sortie, p et x inactifs, root(buf) `Modify` effectif sur buf | identique ; root(buf) sans mode effectif avant la sortie | — | `Ern.Corpus.DN001Kernel.T4` |
| F07a | N3 | `reject` (feuille destination `Init`) | `reject` ; seul `dstNotInit` (§63.3) échoue | `transfer(s2,s3)`, `ok` | `Ern.Corpus.DN001Kernel.F07a` |
| F07b | N3 | `ok` ; l'autorité tenue par s1 reste active et tenue par s1 | identique | — | `Ern.Corpus.DN001Kernel.F07b` |
| F08 | N3 | `ok` ; x tenu par q, s1 `Moved` | identique | — | `Ern.Corpus.DN001Kernel.F08` |
| F09 | N3 | `reject` par §63.7 | `reject` ; `anchorOrderHeld` (§63.7) et `anchorOrder` (§63.6) échouent ensemble, tous les autres champs tiennent | transfert de s1 vers un local de l'appelé, `ok` | `Ern.Corpus.DN001Kernel.F09` |
| Q1 | N3 | `ok` ; D(dst) ∋ y et l'ancre de src ; S0 utilisable, possédé par dst, racine active tenue par dst | identique : `D(dst) = [y, z]` | — | `Ern.Corpus.DN001Kernel.Q1` |
| Q2 | N3 | `endUse(p)` `ok` ; x, u, root(S) inactifs ; S mort ; feuilles de p `Uninit` ; p utilisable | identique | — | `Ern.Corpus.DN001Kernel.Q2` |
| Q3 | N3 | `ok` ; S mort, root(S) et u inactifs | identique | — | `Ern.Corpus.DN001Kernel.Q3` |
| Q3r | N3 | `reject` par la dernière phrase de §70.3 seule | `reject` ; seul `keptDesc` échoue. Témoin décidé : root(S) actif, rendu inactif par l'effet, ancêtre de la dérivée 5, qui reste active | après `release` de la dérivée, `ok` | `Ern.Corpus.DN001Kernel.Q3r` |

Forme des preuves de champ :

- Un seul champ fautif X : la preuve donne `¬ X`, puis `X → Pre`, où l'on construit `Pre` avec tous les autres champs décidés. Cela s'applique à F07a, Q3r et à T1 au niveau des conditions de lecture.
- Deux champs fautifs X et Y (F09) : la preuve donne `¬ X ∧ ¬ Y ∧ (X → Y → TransferPre …)`.

Les jumeaux sont énoncés par `Runs` sur la liste d'opérations prolongée, comme dans `Ern.Corpus.MM3H`.

Aucun cas existant ne couvre exactement Q1–Q3r. Cas voisins, non exacts :

- MM3H H08 : `transfer` avec une ancre posée par `depend`, puis `exitFrame` ;
- MM3H H12 : `endUse` rejeté par une dépendance ;
- MM3H H14 et H15 : `free` rejetés par d'autres clauses de §70.3 ;
- MM3H H36 : `endUse`, puis réutilisation ;
- MM3H H49 : dernière phrase de §69.2, analogue de Q3r pour `endUse` ;
- MM23H H08 : `endUse` d'une valeur possédant un stockage non libéré.

## 3. MISMATCH

Aucun. Chaque verdict obtenu est égal au verdict attendu. Les deux points suivants ne sont pas des MISMATCH :

- F09 : le rejet attendu « par §63.7 » est obtenu, mais §63.6 échoue avec lui. Le scénario n'a pas été modifié. Voir §6.
- T2 et F02 : la réserve §66.3 n'est pas représentée.

## 4. Cas non encodés

| Id | Classe | Motif |
|---|---|---|
| F10 | typage (Spec 4) | hors du noyau d'accès |
| F12, F13, F14 | hors du noyau séquentiel (Specs 2, 10, 11) | hors du noyau séquentiel |

Tous les cas de A1–A3 sont encodés. Aucun scénario n'a dû être adapté : aucune précondition n'a échoué avant le pas testé.

## 5. Partie B — inventaire préparatoire GAI

Fichiers lus : `formal/Ern/MemoryModel/Refinement.lean` (noté R) et `formal/Ern/MemoryModel/RefinementArena.lean` (noté RA). Les lignes sont celles de la tête de branche.

### 5.1 Définitions dont la valeur dépend d'une adresse de base

| Définition | Lieu | Dépendance | Utilisateurs en aval |
|---|---|---|---|
| `baseOf` | R:56 | lit `base` de l'allocation dans `s2` | `leafAddr`, `ptrAddr`, `baseOf_run`, `baseOf_write` |
| `leafAddr` | R:412 | `baseOf + off` | `leafAcc`, `ptrAddr` (`minOver`), `pinned_address_stable` |
| `leafAcc` | R:416 | champ `addr` = `leafAddr` | `readOps`, `writeOps`, `copyOps`, donc `storeOps`, `transferOps`, `initOps` |
| `readOps` | R:493 | adresses des accès | `opsOf .read` |
| `writeOps` | R:576 | adresses des accès ; valeur écrite = paramètre `w` | `opsOf .write`/`.writeShared`, `storeOps`, `initOps` |
| `copyOps`, `transferOps` | R:1278, R:1347 | adresses des accès ; valeur écrite = `bytesOf` de la source, donc les octets de référence de la source sont propagés | `opsOf .transfer` |
| `PtrEnc`, `PtrEncAt` | R:1002, R:1015 | `enc addr prov i` est une fonction de l'adresse | `storeOps`, `pointer_sound_store`, `decodedAt` |
| `ptrAddr` | R:1059 | `minOver leafAddr` (région avec une feuille de taille non nulle) ; sinon `baseOf (anchorAlloc …)` | `storeOps`, `arena_issue`, `issue_pointer_sound` |
| `storeOps` | R:1067 | adresse de l'accès ; valeur `pe.enc (ptrAddr …) (some (anchorAlloc …))` | `opsOf .store`, `issue_ops` (RA:370) |
| `Placement` | R:1504 | choisit la base d'une nouvelle allocation, en fonction de tout l'état | `allocOps`, `Params.pl` |
| `PlacementOK` | R:1508 | contrainte sur les bases (alignement, non-chevauchement, via `Machine.AllocPre`) | `ParamsOK` |
| `allocEnd`, `maxEnd` | R:1517, R:1521 | `base + size` des allocations enregistrées | `topPlacement`, `topPlacement_ok` |
| `topPlacement` | R:1536 | fonction de `maxEnd` (bases + tailles) | `piOf` (R:2967) |
| `allocOps` | R:1559 | base = `pl s g` ; chaque appel voit les bases précédentes | `opsOf .enter`/`.alloc`, `initOps`, `SimRun.init`, `LSimRun.init` |
| `initOps` | R:1891 | `allocOps` + `writeOps` | `sinit`, `minit` (RA:248) |
| `opsOf` | R:2148 | via les lignes précédentes, pour `transfer`, `enter`, `read`, `write`, `writeShared`, `alloc`, `store` | `StepObl`, `r6`, `SimRun.step`, `ktrace`/`lopsOf` (RA:221/226), `KObl` (RA:240), `LSimRun.step` |
| `Repr.adm` | R:123 | `Admissible` : alignement et disjonction des bases | `r6`, `simulation`, `lsimulation` |
| `pinned_address_stable` | R:2307 | énonce l'égalité de `leafAddr` avant/après un pas, dans une seule exécution | — |
| `Runs.obR`, `Runs.obW` | R:2956, R:2959 | partie décidable `ac.addr % 8 = 0` : obligations sensibles à l'adresse, analogues de `ob4` de T1 | `piOf`-runs, MM23H, T2-R |
| `decodedAt` | R:2991 | `decode (bytesOf …)` : une adresse pour une feuille de référence | MM23H H13, H15, H16 |
| `issue_ops`, `arena_issue`, `issue_pointer_sound` | RA:370, RA:384, RA:518 | écriture de `pe.enc (ptrAddr …)` dans la destination | `lsimulation` (via `kexp`) |

Indépendants de la base :

- `Layout` : identifiant d'allocation, décalage, longueur ;
- `bytesOf` (R:977) : indexé par identifiant d'allocation et décalage ;
- `anchorAlloc` (R:1021) : identifiant d'allocation ;
- `NewLayout` (R:1637) : utilise `s2.next` et `geom` ;
- les identifiants d'allocation (`next`) ;
- la provenance des octets (identifiants) ;
- `deallocOps`, `exitOps`, `freeOps` : par identifiant et jeton ;
- `FreeCompatInst` ;
- `CanRead`/`CanWrite` sur un `leafAcc` : `Spatial` (Machine:81) se réduit à `off + len ≤ size` ;
- `Machine.State.write` sur un `leafAcc` : écrit au décalage `addr − base = off` ;
- `readVal` de MM23H sur un `leafAcc` : `bytesAt (leafAddr − base) = bytesAt off`.

Par `anchorAlloc_eq` (R:1158), toutes les feuilles d'une région sont dans l'allocation de l'ancre effective. Donc `ptrAddr = baseOf j + d`, où `j = anchorAlloc` et `d` (décalage minimal, ou 0) sont indépendants de la base.

### 5.2 Hypothèses sensibles aux adresses de `r6`, `simulation`, `lsimulation`

- **`r6`** (R:2179) :
  - `ParamsOK C π` (R:2142), qui contient `PlacementOK π.pl`. Cette obligation porte sur les bases choisies dans tout état.
  - `Repr π.L π.rtok s3 s2`, dont le champ `adm` (alignement et disjonction des bases).
  - `StepObl` (R:2164), dont la première composante est `OblAlong ObR ObW s2 (opsOf π op s3 s2)`. Les obligations reçoivent l'état `s2` (bases, octets) et chaque accès (`addr` = `leafAddr`). Pour une écriture, elles reçoivent aussi la valeur écrite, qui pour `store` et `transfer` contient des octets de référence dépendant des bases.
  - Les autres composantes de `StepObl` sont indépendantes de la base : `NewLayout` avec `s2.next`, et `FreeCompatInst`.
  - `WF3`, `NoDangling` et `OpStep` sont purement noyau.
- **`simulation`** (R:2246) : `DDSound k` (noyau), `ParamsOK C π`, et `SimRun`. `SimRun` porte, à `init`, `OblAlong` sur les écritures des statiques aux adresses issues de `pl` et, à chaque `step`, `StepObl`.
- **`lsimulation`** (RA:705) : les mêmes, via `LSimRun`. `LSimRun.init` a la même forme ; `LSimRun.step` porte `KObl` (RA:240), conjonction de `StepObl` sur les pas `kexp` (`split`/`store` pour `issue`, `derive`/`release` pour `reset`).
- Instance concrète du dépôt : `Runs.obR`/`obW` exigent `addr % 8 = 0`. Avec `autoG` (alignement 8), `topPlacement` (multiple de l'alignement) et `autoL` (décalages multiples de 8), toutes les adresses de feuilles sont multiples de 8. Aucune divergence de type T1 n'est donc constructible avec `piOf`. T1 demande une géométrie d'alignement 1 et une obligation de module 4.

### 5.3 Octets pouvant différer entre deux exécutions traduites (même exécution noyau, `Params` différant seulement par `pl`)

Ce qui ne diffère pas :

- Le noyau ne lit jamais l'état mémoire : la suite d'états `s3` est la même.
- `opsOf` dépend de `s2` seulement de trois façons : par `baseOf` (accès `leafAcc`, `ptrAddr`), par `bytesOf` (`copyOps`), et par l'appel `pl s2 g` dans `allocOps`.
- Les listes d'opérations brutes ont donc les mêmes formes, les mêmes identifiants d'allocation, provenances, longueurs, jetons et valeurs. Seuls diffèrent :
  - les bases des `alloc` ;
  - les champs `addr` des accès ;
  - les valeurs des octets de référence.

Différences possibles :

1. **Bases des allocations**. Ce ne sont pas des octets : chaque `alloc` de `allocOps` reçoit `pl s g`. Les identifiants, espaces, tailles, alignements et jetons sont égaux.
2. **Octets de référence** : seule catégorie d'octets dont la valeur peut différer.
   - Écrits par `storeOps` : `pe.enc (ptrAddr …) (some (anchorAlloc …))` sur toute la plage de la feuille cible. Cela inclut le `store` de `issue` (`kexp`, RA:110 ; `issue_ops`, RA:370).
   - Recopiés par `copyOps` lors d'un `transfer` (valeur `bytesOf` de la source).
   - Leur provenance (`some (anchorAlloc …)`) est égale entre les deux exécutions. Seule la composante valeur diffère, via `ptrAddr = baseOf j + d`.
3. **Octets égaux** :
   - les octets de valeur écrits par `write`/`writeShared` (paramètre `w`, par exemple `wv`) ;
   - les octets initiaux des statiques (`ival`) ;
   - l'état d'initialisation de chaque octet ;
   - les provenances ;
   - la liveness, par identifiant.

Observation (sonde dans le scratchpad, non commitée). T2-R a été rejouée avec `pl' s g = topPlacement s g + 3·align` ; les deux exécutions traduites existent. Résultats :

- Bases des allocations des places 0–4 : (8, 24, 40, 56, 72) contre (32, 72, 112, 152, 192).
- Feuilles 0, 1 et 5 : octets identiques, `wv` sans provenance.
- Feuilles 2 (d1) et 3 (d2) : octets différents, référence au bloc de la feuille 5. Premier octet 72 contre 192 (base de l'allocation 4), provenance `some 4` dans les deux.
- Compteur `next` : 5 et 5.

### 5.4 Propositions d'énoncés (sans preuve, sans commit)

Les énoncés ci-dessous ont été élaborés comme propositions (`def … : Prop`) dans un fichier du scratchpad, par `lake env lean`, sans erreur. Ils ne sont ni prouvés ni commités.

**Relation entre les deux états mémoire.** Soit `AddrEquiv pe s2 s2'` :

```lean
structure AddrEquiv (pe : PtrEnc) (s2 s2' : Machine.State) : Prop where
  next : s2'.next = s2.next
  allocs : ∀ i, ((s2.allocs i).map fun a => (a.space, a.size, a.align, a.live, a.freeAuth)) =
                ((s2'.allocs i).map fun a => (a.space, a.size, a.align, a.live, a.freeAuth))
  bytes : ∀ i a a', s2.allocs i = some a → s2'.allocs i = some a' → ∀ o,
    a.bytes o = a'.bytes o ∨
    ∃ j d n, a.bytes o = .init (pe.enc (baseOf s2 j + d) (some j) n).1
                               (pe.enc (baseOf s2 j + d) (some j) n).2 ∧
             a'.bytes o = .init (pe.enc (baseOf s2' j + d) (some j) n).1
                                (pe.enc (baseOf s2' j + d) (some j) n).2
```

Les bases sont libres. Chaque octet est soit égal, soit l'octet `n` du codage d'une même référence (allocation `j`, décalage `d`), lue avec la base de `j` dans chaque état.

**Exécutions indexées par leur trace.** Une exécution noyau ne fixe pas les valeurs écrites, et `SimRun` n'expose pas ses opérations. On fixe donc :

- la trace noyau `t`, avec `KPath k (S3.init statics) t s3` (RA:124) ;
- l'état mémoire obtenu, `mfin π statics t := run (minit π statics) (ktrace π t (minit π statics))` (RA:221, RA:248) ;
- les obligations de chaque exécution, `KObl k C ObR ObW π t (minit π statics)` (RA:240).

C'est la forme employée par `simRun_path` (RA:668). Les états noyau sont identiques sous les deux placements, donc une même trace `t` sert aux deux exécutions. Pour une trace de bibliothèque, `t` est la concaténation des `kexp` (`kexp_path`, RA:131).

**(a) Théorème à deux exécutions (les deux exécutions existent).**

```lean
def TwoPlacementsExec … (π : Params Ty) (pl' : Placement) : Prop :=
  ∀ (t : List (KOp × S3)) (s3 : S3),
    DDSound k → ParamsOK C π → ParamsOK C { π with pl := pl' } →
    SimRun k C ObR ObW statics π (S3.init statics) (minit π statics) →
    SimRun k C ObR ObW statics { π with pl := pl' } (S3.init statics)
      (minit { π with pl := pl' } statics) →
    KPath k (S3.init statics) t s3 →
    KObl k C ObR ObW π t (minit π statics) →
    KObl k C ObR ObW { π with pl := pl' } t (minit { π with pl := pl' } statics) →
    AddrEquiv π.pe (mfin π statics t) (mfin { π with pl := pl' } statics t)
```

**(b) Variante sans obligations paramétriques.** `opsOf`, `ktrace` et `run` ne mentionnent pas `ObR`/`ObW`. Les deux états mémoire existent donc comme valeurs, que les obligations tiennent ou non. On garde seulement :

- les parties de `StepObl` indépendantes de la base : `NewLayout` (sur `s2.next`) et `FreeCompatInst`, c'est-à-dire `KObl` sous les obligations `trueR`/`trueW` (deux parties `True`) ;
- la condition noyau de chaque pas brut, comparée pas à pas.

```lean
def TwoPlacementsFree … (π : Params Ty) (pl' : Placement) : Prop :=
  ∀ (t : List (KOp × S3)) (s3 : S3),
    DDSound k → StaticsOK statics → ParamsOK C π → ParamsOK C { π with pl := pl' } →
    NewLayout π.L (S3.init statics).P 0 0 π.geom (rootIdx (statics.map (·.1))) →
    KPath k (S3.init statics) t s3 →
    KObl k C (trueR Ty) (trueW Ty) π t (minit π statics) →
    AddrEquiv π.pe (mfin π statics t) (mfin { π with pl := pl' } statics t) ∧
    Along2 (fun s o s' o' => OkAt C (trueR Ty) (trueW Ty) s o ↔ OkAt C (trueR Ty) (trueW Ty) s' o')
      (minit π statics) (ktrace π t (minit π statics))
      (minit { π with pl := pl' } statics)
      (ktrace { π with pl := pl' } t (minit { π with pl := pl' } statics))
```

Ici `Along2` parcourt les deux listes d'opérations brutes en parallèle. Elle exige qu'elles aient la même longueur et que la propriété tienne à chaque pas, chacun dans l'état atteint par sa propre liste.

**Prémisses et T1.**

- *Les obligations ne lisent pas l'adresse* (invariance de `ObR`/`ObW` par `AddrEquiv`). Cette prémisse permettrait de déduire, dans (a), la seconde exécution de la première. Elle **exclut T1 par construction** : `ob4` lit `ac.addr`.
- *Les deux exécutions traduites existent* (les deux `SimRun` et les deux `KObl` de (a)). Elle **exclut aussi T1, par hypothèse** : dans T1, la lecture à base 5 est `ub`, donc `StepObl` (ici `ObR.dec`) échoue et la seconde exécution n'existe pas. (a) est vide sur T1 ; cette prémisse n'est pas compatible avec T1.
- (b) **n'exclut pas T1**. Elle conclut que les conditions noyau des pas bruts sont les mêmes sous les deux placements, de sorte que seules les obligations paramétriques peuvent séparer les verdicts. C'est la forme de T1 : `CanRead` tient aux deux bases, seule `ob4.dec` diffère. Une preuve de (b) demandera probablement des invariants du type `Repr` le long des deux traces. Le lien entre `PlacementOK` et la condition `AllocPre` des deux `alloc` en est un exemple. Ce point n'a pas été vérifié.

T1 est le témoin que le verdict d'une même exécution noyau peut dépendre du placement dès qu'une obligation lit l'adresse (§15.6, §20.3).

Autres prémisses à signaler :

- `ptrAddr` suit, pour les régions ayant une feuille de taille non nulle, la règle de l'adresse la plus basse. C'est une réalisation de référence non normative (docstring R:1059 ; §82.2 ne tranche que les régions de taille physique nulle). La forme `baseOf j + d` de la relation en dépend, avec `anchorAlloc_eq`.
- `pl` reçoit l'état entier, octets compris. Les bases choisies après un `store` peuvent donc dépendre des bases antérieures, ce que la relation tolère.

## 6. Limites

### Constats bloquants

Aucun.

### Limites non bloquantes

- **F09** n'isole pas §63.7. `store(x, s1)` met aussi x dans D(s1), donc §63.6 (`anchorOrder`) échoue avec §63.7 (`anchorOrderHeld`). Le scénario est gardé tel quel ; une variante sans ancre dans D(s1) n'est pas encodée.
- **Traces uniques.** T3/F03/F04 forment une seule trace : le noyau n'a pas de notion d'usage externe. T4/F06/F11 aussi : le noyau n'a pas de sortie anticipée. Les docstrings le disent.
- **Jumeaux** énoncés par `Runs` sur la liste prolongée, comme dans MM3H.
- **Instances choisies là où le matériel est muet** (dit dans chaque docstring) :
  - y, z, x, u, en Q1/Q2/Q3, sont des dérivées `Observe` de la racine d'un local `w` ;
  - la dérivée de Q3r est en mode `Observe` ;
  - `buf` est une feuille locale du cadre ;
  - en T1, les obligations d'écriture sont l'instance de test `ctxW`, deux parties `True`.
- **Q2** : `f1` n'est jamais `Init` avant `endUse`. « Feuilles de p `Uninit` » n'est informatif que pour `f2`.
- **§66.3** non représentée par `Read3Pre` (T2, F02). §67.3 et §68.3 ne sont pas concernées par les cas encodés.
- **S84** : l'échec de §15.3 est prouvé ; le fait que les autres conditions de §15 tiennent n'est pas énoncé.
- **T2-R** utilise les obligations de test `Runs.obR`/`obW` (`addr % 8 = 0`), qui tiennent sous `piOf`.
- **Trailer de commit.** Le hook Entire a ajouté un trailer `Entire-Checkpoint` au commit, conservé. Il n'y a pas de `Co-Authored-By`.
- **Absence d'avertissement.** Le dernier `lake build` de chaque module après sa dernière modification affiche `✔` et non `⚠` (§7). L'élaboration par `lake env lean` donne aussi une sortie vide ; `lakefile.toml` ne définit pas de `leanOptions`, donc elle est faite dans les mêmes conditions.
- **Problèmes de spécification trouvés** : aucun.

## 7. Sorties

`lake build` (dans `formal/`) :

```
Build completed successfully (121 jobs).
```

Dernière construction de chaque module après sa dernière modification :

```
✔ [16/16] Built Ern.Corpus.DN001Kernel (2.3s)
✔ [119/121] Built Ern.Corpus.DN001Machine (475ms)
✔ [20/20] Built Ern.Corpus.DN001Refinement (1.2s)
```

Élaboration individuelle, sortie vide pour chaque fichier :

```
$ lake env lean Ern/Corpus/DN001Kernel.lean
$ lake env lean Ern/Corpus/DN001Machine.lean
$ lake env lean Ern/Corpus/DN001Refinement.lean
```

Grep AGENTS (dans `formal/`), sortie vide, code de retour 1. `grep -rn noncomputable Ern/Corpus/DN001*.lean` ne renvoie rien non plus.

```
$ grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .
```

`#print axioms` (fichier du scratchpad lancé par `lake env lean`) :

```
'Ern.Corpus.DN001Machine.T1' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Machine.S84' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.T2' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.F02' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.T3' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.F05' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.T4' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.F07a' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.F07b' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.F08' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.F09' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.Q1' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.Q2' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.Q3' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Kernel.Q3r' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Refinement.T2R' depends on axioms: [propext, Quot.sound]
```

Tête de branche : `579e8a001a2c189a46b34e91a3b562152d5579ad` (`formal/spec1-dn001`).
