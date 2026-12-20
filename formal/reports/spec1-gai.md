# ERN — Spec 1 : indépendance au placement (GAI, première instance)

Branche `formal/spec1-dn001`, tête `bf936c02906d60a91393655f4b67d4edfc946e24`. Non poussée, non mergée. Rapport non suivi.

Commits de ce lot, sur `579e8a0` :

- `d18d581` `feat(formal): prove placement independence of translated executions` ;
- `bf936c0` `docs(formal): drop the external reference from the DN001Placement witness docstrings`. Les docstrings de W1 et W2 disaient « Expected (task) » ; « (task) » renvoyait au brief, hors du dépôt (règle 4).

Fichiers ajoutés :

- `formal/Ern/MemoryModel/PlacementIndep.lean` : énoncés G1–G3, preuves de G2 et G3, lemmes ;
- `formal/Ern/Corpus/DN001Placement.lean` : témoins W1 et W2 ;
- `formal/Ern.lean` : deux lignes d'import, seule modification d'un fichier existant.

Aucun module existant n'est modifié, corpus DN001 compris. `specs/`, `AGENTS.md`, `CLAUDE.md` et `formal/DESIGN.md` sont intacts.

## 1. Passages de la spec lus

Source unique : `specs/ERN_Memory_Model_Specification_v0.1.md`.

**Passages du brief, lus en entier :**

- §9 : allocations abstraites ; ¶1 attributs, ¶3 disjonction, ¶4 alignement, ¶7 fraîcheur, ¶9 état vide, ¶11 création brute ;
- §12 : accès, adresse, provenance ;
- §13 : identité jamais réutilisée (¶1), réutilisation d'adresse (¶2), création sans effet sur les allocations existantes (¶3) ;
- §15 : lectures typées ; conditions §15.4, §15.6, §15.7 ;
- §16 : écritures ; remplacement octet par octet (¶2), cadre inchangé, identité et compteur inchangés (¶3), obligations §16.4–§16.6 ;
- §20 : §20.1, §20.2, §20.3 ;
- §82 : §82.1 à §82.8.

**Passages cités hors liste du brief :**

- §10 ¶4 (provenance d'un octet écrit), §10 ¶5 (allocation neuve non initialisée), §17 ¶2–¶3, §44 (ancre effective) : lus en entier ;
- §47 (état initial), §48 (contrat `K`), §57 (invariant des états atteignables), §58 (issues), §63 (transfert), §66 (lecture), §67 (écriture), §71 (allocation), §72 (entrée de cadre) : préconditions et effets lus ; chaque citation des nouvelles docstrings a été confrontée au texte ;
- §70 : précondition 2 lue (`K.Deallocable`, `K.FreeCompat`), citée comme §70.2, comme le fait la docstring de référence de `FreeCompatInst`.

## 2. Énoncés Lean (verbatim)

### G1 — `PlacementIndep.lean:43`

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

Le texte est identique à celui du §5.4 de `spec1-dn001.md`. Je l'ai comparé au fichier d'élaboration de ce rapport, pas de mémoire.

### G2 — `PlacementIndep.lean:56–92`, théorème `:574`

```lean
abbrev trueR (Ty : Type) : Machine.ReadOblSpec Ty := ⟨fun _ _ _ => True, fun _ _ _ => True⟩
abbrev trueW (Ty : Type) : Machine.WriteOblSpec Ty := ⟨fun _ _ _ _ => True, fun _ _ _ _ => True⟩

def mfin {Ty : Type} (π : Params Ty) (statics : Statics) (t : List (KOp × S3)) : Machine.State :=
  run (minit π statics) (ktrace π t (minit π statics))

def Along2 {Ty : Type} (p : Machine.State → Machine.Op Ty → Machine.State → Machine.Op Ty → Prop) :
    Machine.State → List (Machine.Op Ty) → Machine.State → List (Machine.Op Ty) → Prop
  | _, [], _, [] => True
  | s, o :: os, s', o' :: os' => p s o s' o' ∧ Along2 p (opEff o s) os (opEff o' s') os'
  | _, _, _, _ => False

def TwoPlacementsFree {Ty : Type} (k : K) (C : Nat → Nat → Prop) (statics : Statics)
    (π : Params Ty) (pl' : Placement) : Prop :=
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

theorem twoPlacementsFree {Ty : Type} (k : K) (C : Nat → Nat → Prop) (statics : Statics)
    (π : Params Ty) (pl' : Placement) : TwoPlacementsFree k C statics π pl'
```

Le texte de `TwoPlacementsFree` est identique à celui du §5.4 de `spec1-dn001.md`, coupures de ligne comprises. Le §5.4 décrit `trueR`, `trueW` et `Along2` en prose (« deux parties `True` », « même longueur », « chacun dans l'état atteint par sa propre liste ») et `mfin` en ligne. Leur code est celui du fichier d'élaboration de ce rapport ; il est conforme à cette prose.

### G3 — `PlacementIndep.lean:98`, théorème `:587`

```lean
def AnchoredRefs {Ty : Type} (k : K) (C : Nat → Nat → Prop) (statics : Statics)
    (π : Params Ty) (pl' : Placement) : Prop :=
  ∀ (t : List (KOp × S3)) (s3 : S3),
    DDSound k → StaticsOK statics → ParamsOK C π → ParamsOK C { π with pl := pl' } →
    NewLayout π.L (S3.init statics).P 0 0 π.geom (rootIdx (statics.map (·.1))) →
    KPath k (S3.init statics) t s3 →
    KObl k C (trueR Ty) (trueW Ty) π t (minit π statics) →
    ∀ a, ∃ d,
      ptrAddr (mfin π statics t) π.L s3 a =
        baseOf (mfin π statics t) (anchorAlloc π.L s3 a) + d ∧
      ptrAddr (mfin { π with pl := pl' } statics t) π.L s3 a =
        baseOf (mfin { π with pl := pl' } statics t) (anchorAlloc π.L s3 a) + d

theorem anchoredRefs {Ty : Type} (k : K) (C : Nat → Nat → Prop) (statics : Statics)
    (π : Params Ty) (pl' : Placement) : AnchoredRefs k C statics π pl'
```

- Les hypothèses sont celles de G2, mot pour mot.
- `a` parcourt tous les naturels, sans condition. C'est plus fort que « pour toute autorité de `s3` ».
- `j = anchorAlloc π.L s3 a` est écrit en ligne.

### W1 — `DN001Placement.lean:94–147`

```lean
def pl3 : Placement := fun s g => topPlacement s g + 3 * g.align

def πq : Params Unit := { πr with pl := pl3 }

def kr : List (KOp × S3) × LState := (ktOf KR (LState.init []) lr).getD ([], LState.init [])

theorem W1 : PlacementOK pl3 ∧ ParamsOK (· = ·) πq ∧ kr.1.length = 13 ∧
    KPath KR (S3.init []) kr.1 kr.2.kern ∧
    KObl KR (· = ·) (trueR Unit) (trueW Unit) πr kr.1 (minit πr []) ∧
    (AddrEquiv πr.pe (mfin πr [] kr.1) (mfin πq [] kr.1) ∧
      Along2 (fun s o s' o' =>
          OkAt (· = ·) (trueR Unit) (trueW Unit) s o ↔ OkAt (· = ·) (trueR Unit) (trueW Unit) s' o')
        (minit πr []) (ktrace πr kr.1 (minit πr [])) (minit πq []) (ktrace πq kr.1 (minit πq []))) ∧
    baseOf (mfin πr [] kr.1) 4 = 72 ∧ baseOf (mfin πq [] kr.1) 4 = 192 ∧
    readVal (mfin πr [] kr.1) (leafAcc (mfin πr [] kr.1) πr.L .read 5) =
      readVal (mfin πq [] kr.1) (leafAcc (mfin πq [] kr.1) πr.L .read 5) ∧
    readVal (mfin πr [] kr.1) (leafAcc (mfin πr [] kr.1) πr.L .read 2) ≠
      readVal (mfin πq [] kr.1) (leafAcc (mfin πq [] kr.1) πr.L .read 2)
```

- `KR`, `lr` et `πr` sont ceux de `Ern.Corpus.DN001Refinement` (T2-R), réutilisés sans changement.
- `kr` est la trace noyau de `lr` calculée par `ktOf` : les étapes noyau `kexp` de chaque opération de bibliothèque, enchaînées par les pas `ok` `lnext` de `MM23H`, comme dans le runner `lsrun`.
- La feuille r est la feuille 5 ; d1 est la feuille 2.

### W2 — `DN001Placement.lean:149–214`

```lean
abbrev KW : K := KT {} false true

def kw : List KOp :=
  [.enter [] [lf, lf], .write 0 [0] wv, .alloc 0 1 [lf], .write 2 [2] wv, .read 2 [2]]

def LW : Layout := fun q => if q = 2 then ⟨2, 0, 4⟩ else ⟨q, 0, 8⟩

def gW : Nat → Geom := fun r => if r = 2 then ⟨0, 4, 1⟩ else ⟨0, 8, 8⟩

def πw : Params Unit :=
  ⟨LW, fun r => 100 + r, topPlacement, gW, fun _ => (), pe8, fun _ _ => (0, none)⟩

def πw' : Params Unit := { πw with pl := pl3 }

def tw : List (KOp × S3) × LState :=
  (ktOf KW (LState.init []) (kw.map .kernel)).getD ([], LState.init [])

def rdW : KOp × S3 := tw.1.getD 4 (.exit, S3.init [])

theorem W2 : ParamsOK (· = ·) πw ∧ ParamsOK (· = ·) πw' ∧ tw.1.length = 5 ∧
    KPath KW (S3.init []) tw.1 tw.2.kern ∧ rdW.1 = .read 2 [2] ∧
    (leafAcc (mfin πw [] (tw.1.take 4)) LW .read 2).addr = 33 ∧
    (leafAcc (mfin πw' [] (tw.1.take 4)) LW .read 2).addr = 84 ∧
    ¬ StepObl KW (· = ·) ob4.toSpec (trueW Unit) πw rdW.1 rdW.2 (mfin πw [] (tw.1.take 4)) ∧
    StepObl KW (· = ·) ob4.toSpec (trueW Unit) πw' rdW.1 rdW.2 (mfin πw' [] (tw.1.take 4)) ∧
    KObl KW (· = ·) (trueR Unit) (trueW Unit) πw tw.1 (minit πw []) ∧
    (AddrEquiv πw.pe (mfin πw [] tw.1) (mfin πw' [] tw.1) ∧
      Along2 (fun s o s' o' =>
          OkAt (· = ·) (trueR Unit) (trueW Unit) s o ↔ OkAt (· = ·) (trueR Unit) (trueW Unit) s' o')
        (minit πw []) (ktrace πw tw.1 (minit πw []))
        (minit πw' []) (ktrace πw' tw.1 (minit πw' [])))
```

- L'obligation de lecture est `ob4` de `Ern.Corpus.DN001Machine`, celle de T1 : partie décidable `ac.addr % 4 = 0`, partie statique `True`.
- L'étape de lecture `rdW` est l'entrée de rang 4 de la trace elle-même. `tw.1.length = 5` en fait la dernière. Son état mémoire `mfin π [] (tw.1.take 4)` est celui où `ktrace` calcule ses opérations brutes (`ktrace_append`).

## 3. Statut de chaque énoncé

| Énoncé | Statut | Hypothèse ajoutée |
|---|---|---|
| G1 `AddrEquiv` | Défini verbatim. Conclusion de G2, obtenue par `ARel.addrEquiv`. | — |
| G2 `TwoPlacementsFree` | **Prouvé** (`twoPlacementsFree`). | aucune |
| G3 `AnchoredRefs` | **Prouvé** (`anchoredRefs`), pour tout `a : Nat`. | aucune ; ni `a` actif, ni région non vide |
| W1 | **Prouvé** (`W1`), faits décidés par `decide`. | — |
| W2 | **Prouvé** (`W2`), faits décidés par `decide`. | — |

Aucun cas d'arrêt.

### Structure de la preuve de G2

1. **Seconde exécution.** Les hypothèses donnent un `SimRun` pour `π`. `KObl` sous `trueR`/`trueW` ne garde que `NewLayout` et `FreeCompatInst`. `NewLayout` ne dépend de l'état mémoire que par `s2.next`, égal des deux côtés ; `FreeCompatInst` ne dépend que de `rtok`, inchangé. D'où `KObl` pour `{π with pl := pl'}` (`stepObl_pl`), donc un `SimRun` pour la seconde exécution. Le `KObl` de la seconde n'est pas une hypothèse : il est dérivé.
2. **Exécutions `ok`.** `r6`, appliqué de chaque côté, donne deux exécutions de pas `ok`. `step_eff` (un pas `ok` mène à `opEff`) les convertit en `Along OkAt`. Les longueurs sont égales (`opsOf_length`). `along2_of_along` conclut le second point.
3. **Invariant relationnel `ARel`.** C'est `AddrEquiv` avec, dans la clause des octets, `j < next` : la référence encodée vise une allocation enregistrée. Sans cette borne, l'invariant ne se conserve pas : une création d'identité `next` change `baseOf next` de 0 à la base choisie. `ARel` est conservé :
   - par chaque opération brute : `arel_write`, `arel_dealloc`, `arel_alloc` (bases libres) ;
   - par chaque liste d'opérations d'une étape noyau (`arel_opsOf`), y compris `copyOps` (transfert) et `storeOps`.

   Pour `store`, la valeur écrite est `pe.enc (ptrAddr …)`, et `ptrAddr = baseOf (anchorAlloc …) + ptrOff` (`ptrAddr_eq`). L'offset `ptrOff` ne dépend que du layout. Si l'allocation de l'ancre n'est pas enregistrée, elle est absente des deux états (même projection), les deux bases valent 0 et les octets sont égaux.

### Structure de la preuve de G3

Le long du chemin, `simRun_path` et `simulation` donnent `Repr`, donc `LayoutWF`, et l'atteignabilité, donc `WF3`. Par `anchorAlloc_eq`, toutes les feuilles de `afp s3 a` sont dans l'allocation de l'ancre effective (`anchorLeaves_of`). Alors `ptrAddr_eq` donne `d = ptrOff π.L s3 a` dans chacun des deux états.

Si `a` ne nomme aucune autorité, `afp s3 a = []` et `ptrAddr` vaut `baseOf (anchorAlloc …)`, donc `d = 0`. Aucune condition d'activité ni de non-vacuité n'est nécessaire.

### Résultats obtenus pour W1 et W2

- **W1.**
  - `PlacementOK pl3` est prouvé (`pl3_ok`).
  - La trace de T2-R a 13 étapes noyau et satisfait toutes les hypothèses de G2.
  - Bases de l'allocation 4 (le stockage), décidées dans W1 : 72 sous `topPlacement`, 192 sous `pl3`.
  - Bases des allocations 0 à 3, obtenues par `#eval` dans un fichier de sonde et non énoncées dans W1 : 8, 24, 40, 56 sous `topPlacement` ; 32, 72, 112, 152 sous `pl3`.
  - Octets de la feuille r (5) égaux.
  - Octets de d1 (feuille 2) différents : d1 contient la référence stockée par `issue`, qui encode l'adresse de la feuille 5 dans chaque état.
  - La relation n'est donc pas l'égalité.
- **W2.**
  - La feuille du stockage est à l'adresse 33 sous `topPlacement` et 84 sous `pl3`.
  - Le `StepObl` de la lecture sous `ob4` échoue sous `topPlacement` et tient sous `pl3`.
  - G2 s'applique à la paire : la trace satisfait `KObl` sous obligations triviales, et ses conclusions sont établies.
  - Seule l'obligation paramétrique sépare donc les verdicts.

## 4. Lemmes ajoutés sur des définitions de référence

Tous sont dans des fichiers nouveaux. Aucune définition ni aucun énoncé de référence n'est modifié.

**`formal/Ern/MemoryModel/PlacementIndep.lean`**

| Lemme (ligne) | Définition(s) de référence |
|---|---|
| `keeps_write` (151), `keeps_dealloc` (156), `keeps_alloc` (162) | `Machine.State.write`, `.dealloc`, `.alloc`, `baseOf` |
| `arel_write` (200), `arel_dealloc` (237), `arel_alloc` (265) | `State.write`, `Alloc.write`, `State.dealloc`, `State.alloc` |
| `vrel_bytesOf` (287) | `bytesOf` |
| `writeOps_bases` (308) | `writeOps`, `leafAcc`, `leafAddr` |
| `leafAcc_off` (314) | `leafAcc` (via `leafAcc_of`) |
| `arel_writeOps` (322), `arel_copyOps` (344), `arel_allocOps` (352), `arel_deallocOps` (361) | `writeOps`, `copyOps`, `allocOps`, `deallocOps`, `run` |
| `minOver_add` (376) | `minOver` |
| `anchorLeaves_of` (391) | `anchorAlloc`, `S3.afp` (via `anchorAlloc_eq`) |
| `ptrAddr_eq` (401) | `ptrAddr` |
| `vrel_ptr` (419) | `ptrAddr`, `PtrEnc.enc`, `Machine.WF` |
| `arel_opsOf` (437) | `opsOf` (toutes les opérations noyau) |
| `copyOps_length` (465), `opsOf_length` (474) | `copyOps`, `opsOf`, `transferOps`, `allocOps_length` |
| `step_eff` (483) | `Machine.Step`, `opEff` |
| `along_of_exec` (493) | `Machine.Exec`, `Along`, `OkAt` |
| `oblAlong_true` (514) | `OblAlong`, `Obl` |
| `stepObl_pl` (521) | `StepObl`, `NewLayout`, `FreeCompatInst` |
| `arel_minit` (530) | `minit`, `initOps` |
| `path_rel` (541) | `KPath`, `ktrace`, `KObl`, `SimRun`, `r6`, `simulation`, `reachable_kinv` |

**Définitions auxiliaires.** Elles ne formalisent pas de règle et ne servent qu'aux preuves :

- `proj`, `VRel`, `BRel`, `ARel`, `Keeps`, `ptrOff`, `AnchorLeaves` ;
- leurs lemmes : `ARel.addrEquiv`, `keeps_trans`, `VRel.mono`, `BRel.mono`, `brel_of_vrel`, `arel_empty`, `along2_of_along`.

**`formal/Ern/Corpus/DN001Placement.lean`**

| Lemme (ligne) | Définition(s) de référence |
|---|---|
| `kpath_append` (34) | `KPath` |
| `ktOf_sound` (58) | `KPath`, `kexp_path`, `MM23H.lnext_sound` |
| `pl3_ok` (97) | `PlacementOK`, `topPlacement`, `maxEnd`, `le_maxEnd`, `AllocPre` |
| `gW_ok` (181) | `GeomOK` |

Deux instances `Decidable (Obl …)` complètent ce fichier, pour `trueR`/`trueW` et pour `ob4`/`trueW`.

## 5. Limites

### Bloquantes

Aucune.

### Non bloquantes

1. **Le second point de G2 est « vrai ⇔ vrai ».** Sous les hypothèses de G2, `r6` rend les deux exécutions entièrement `ok` sous obligations triviales. L'équivalence de G2 relie donc à chaque rang deux pas `ok`. Ce qui peut séparer les verdicts, ce sont les obligations paramétriques, que G2 n'assume pas ; W2 en est le témoin.
2. **G3 hérite d'une réalisation non normative.** Pour une région contenant une feuille de taille non nulle, l'adresse est la plus basse de ces feuilles : c'est la règle de `ptrAddr`, réalisation de référence non normative (§82.2 ne tranche que les régions de feuilles toutes de taille nulle). L'offset commun `ptrOff` vient de cette réalisation. G3 est prouvé pour `ptrAddr` seulement ; aucune autre réalisation n'est considérée.
3. **La clause des octets de `AddrEquiv` est octet par octet.** Les `j`, `d`, `n` existentiels ne sont pas liés d'un octet à l'autre d'une même référence. L'énoncé fixé par le brief ne le demande pas. `ARel` ajoute seulement `j < next`.
4. **Le chemin de W1 n'est pas relié à `ltr` par une égalité.** `Machine.State` n'a pas d'égalité décidable ; une égalité avec `(ltr 11).2` de `DN001Refinement` n'est donc pas énoncée. W1 réutilise les mêmes `lr`, `KR` et `πr`, et sa trace est obtenue par les mêmes pas `lnext`/`kexp` que `lsrun`.
5. **`ktOf` ne vérifie pas d'obligation.** Contrairement à `lsrun`, `ktOf` ne vérifie pas `KObl`, qui est décidé à part dans W1 et W2.
6. **Écriture du fournisseur dans W2.** Le run de W2 écrit la feuille 0 (le fournisseur) avant `alloc`. Précondition statique 2 du §71 : toutes les feuilles du fournisseur sont `Init`. Dans un fichier de sonde, `decide` établit que `ktOf` réussit sur `[enter]`, échoue sur `[enter, alloc]` et réussit sur `[enter, write 0, alloc]` : sans l'écriture, c'est bien `alloc` qui est refusé. T1 au niveau machine n'a pas ce pas ; il est imposé par le noyau.
7. **Géométrie et layout de W2 propres au témoin.** `LW` et `gW` sont choisis pour W2 : une feuille de 4 octets, alignement 1. Les géométries de test `autoL`/`autoG` (8 octets, alignement 8) ne permettent pas une adresse non multiple de 4.
8. **Contexte `True` et §20.3 ¶1.** §20.3 ¶1 interdit de remplacer tacitement une obligation par `True`. Ici, `trueR`/`trueW` sont une instance explicite des paramètres d'obligation, fixée par l'énoncé (b) du brief. G2 et G3 n'affirment rien sous des obligations réelles. Sous `ob4`, W2 montre que le verdict peut dépendre du placement.
9. **Fragment couvert** (`DESIGN.md`, « Scope »). G2 et G3 portent sur le fragment séquentiel : des traces noyau depuis `S3.init statics`, sous `DDSound`, traduites par le raffinement de référence (`opsOf`, `ktrace`). Les traces de bibliothèque sont couvertes par `kexp`. Rien n'est affirmé sur la concurrence ni sur les programmes (Spec 3).

### Choix de conception non réglés par `formal/DESIGN.md` (proposés)

`DESIGN.md` a été relu ; aucune de ses règles n'est enfreinte. Les choix suivants n'y sont pas réglés et sont proposés ici :

- **Invariant interne plus fort que la relation énoncée.** `ARel` ajoute `j < next` à `AddrEquiv` pour la preuve ; l'énoncé G1 reste celui du brief.
- **Forme des énoncés.** G2 et G3 sont des `def … : Prop` suivis d'un théorème, comme au §5.4 du rapport précédent.
- **Second runner dans un module de corpus.** `ktOf` est un runner de test sans carburant, par récursion sur la liste. Il est prouvé conforme à la sémantique (`ktOf_sound`), ce que demande la section « Representation » de `DESIGN.md` pour les interpréteurs de test.
- **Module de corpus important d'autres modules de corpus.** `DN001Placement` importe `DN001Machine` et `DN001Refinement` pour réutiliser `ob4`, `KR`, `lr` et `πr`. Précédent : `DN001Refinement` importe déjà `MM23H`.

## 6. Sorties

### `lake build` (dans `formal/`)

Build complet après `d18d581`, puis après `bf936c0` (seul `DN001Placement` avait changé) :

```
✔ [120/123] Built Ern.MemoryModel.PlacementIndep (773ms)
✔ [121/123] Built Ern.Corpus.DN001Placement (1.0s)
✔ [122/123] Built Ern (624ms)
Build completed successfully (123 jobs).

✔ [121/123] Built Ern.Corpus.DN001Placement (1.0s)
✔ [122/123] Built Ern (595ms)
Build completed successfully (123 jobs).
```

Aucun avertissement :

- `lake build 2>&1 | grep -ci warning` donne `0` ;
- `lake env lean` sur chacun des deux fichiers, relancé après les dernières modifications, n'affiche rien (code 0) ;
- `lakefile.toml` ne définit pas de `leanOptions`, donc cette élaboration se fait dans les mêmes conditions que `lake build`.

### Grep AGENTS (à la racine du dépôt)

```
$ grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .
(aucune sortie, code 1)
$ grep -rn noncomputable formal/Ern/MemoryModel/PlacementIndep.lean formal/Ern/Corpus/DN001Placement.lean
(aucune sortie, code 1)
```

### `#print axioms`

Tous les théorèmes des deux modules, liste générée par grep. Relancé après `bf936c0` : un script vérifie que chaque liste est incluse dans `{propext, Classical.choice, Quot.sound}` (41 lignes, aucune exception).

```
'Ern.MemoryModel.PlacementIndep.ARel.addrEquiv' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.keeps_trans' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.keeps_write' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.keeps_dealloc' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.keeps_alloc' depends on axioms: [propext]
'Ern.MemoryModel.PlacementIndep.VRel.mono' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.BRel.mono' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.brel_of_vrel' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.arel_empty' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.arel_write' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.arel_dealloc' depends on axioms: [propext]
'Ern.MemoryModel.PlacementIndep.arel_alloc' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.vrel_bytesOf' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.writeOps_bases' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.leafAcc_off' depends on axioms: [propext]
'Ern.MemoryModel.PlacementIndep.arel_writeOps' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.arel_copyOps' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.arel_allocOps' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.arel_deallocOps' depends on axioms: [propext]
'Ern.MemoryModel.PlacementIndep.minOver_add' depends on axioms: [propext]
'Ern.MemoryModel.PlacementIndep.anchorLeaves_of' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.ptrAddr_eq' depends on axioms: [propext]
'Ern.MemoryModel.PlacementIndep.vrel_ptr' depends on axioms: [propext]
'Ern.MemoryModel.PlacementIndep.arel_opsOf' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.copyOps_length' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.opsOf_length' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.step_eff' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.along_of_exec' does not depend on any axioms
'Ern.MemoryModel.PlacementIndep.along2_of_along' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.MemoryModel.PlacementIndep.oblAlong_true' depends on axioms: [propext]
'Ern.MemoryModel.PlacementIndep.stepObl_pl' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.arel_minit' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.path_rel' depends on axioms: [propext, Quot.sound]
'Ern.MemoryModel.PlacementIndep.twoPlacementsFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.MemoryModel.PlacementIndep.anchoredRefs' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Placement.kpath_append' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Placement.ktOf_sound' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Placement.pl3_ok' depends on axioms: [propext, Quot.sound]
'Ern.Corpus.DN001Placement.W1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Ern.Corpus.DN001Placement.gW_ok' does not depend on any axioms
'Ern.Corpus.DN001Placement.W2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Tête de branche

```
bf936c02906d60a91393655f4b67d4edfc946e24  docs(formal): drop the external reference from the DN001Placement witness docstrings
d18d581a5db1eb86d337e6955bbb28e5e807b665  feat(formal): prove placement independence of translated executions
```
