# ERN Spec 3 — bloc B3 — formalisation exploratoire

Branche `formal/spec3-b3`, locale, jamais mergée, ni poussée, ni étiquetée. Base de confiance : `S = 436141f84bf418cf7c130e614abd7ac333d8e680`. `T3` = pointe `formal/spec3-b2` = `ef3dd0afe015275353d45c22c348d292b9794039`.

- Tête de code : `5364d5be53c8e00e848b4ce0b18310c752108f85`.
- Arbre de la tête de code : `732d0b348e910d3041ac43d3c3fb0f1521a0b827`.
- Commits de rapport : voir la fin du document (§ 14).

Le document joint (B3 Consolidated v0.2) n'est pas normatif ; les specs gelées priment. Aucune exécution n'est déclarée ici qui n'a pas eu lieu dans cette session.

## 1. Tâche 0

Chaque ligne a été exécutée depuis `formal/` ou depuis la racine du dépôt.

| # | Contrôle | Résultat |
|---|---|---|
| 1 | `git cat-file -t S` | `commit` |
| 2 | `git rev-parse formal/spec3-b2` | `ef3dd0afe015275353d45c22c348d292b9794039` |
| 3 | `git rev-parse 230ecaf^{tree}` | `4d466d1875b8be7ac4f03ea5ec703b11279ea4c3` |
| 4–6 | ancêtres `S ≤ 230ecaf`, `abd0de0 ≤ 230ecaf`, `230ecaf ≤ spec3-b2` | code 0 pour les trois |
| 7 | `git diff --name-status 230ecaf formal/spec3-b2` | `A formal/reports/spec3-b2.md` seulement |
| 8 | `git status --porcelain` | **écart** : 4 rapports non suivis `formal/reports/spec1-{archivage,dn001,gai,stability}.md`. Cas d'arrêt : question posée au propriétaire, réponse « Les laisser, continuer ». Ils restent non suivis ; chaque `git add` nomme ses chemins. |
| 9 | `git switch -c formal/spec3-b3 formal/spec3-b2` | créée à `ef3dd0a` |
| 10 | `lean-toolchain` | `leanprover/lean4:v4.35.0` |
| 11 | `lake build` à `T3` | `Build completed successfully (269 jobs).`, aucun avertissement |
| 12 | SHA-256 du script de comparaison | `428bff4b952d53f2ef990d7d1eb506afa1ad10ae238ec7e5d9168fd99fdb4490` (conforme) |
| 13 | comparaison exacte `S` contre `T3` | exit 0 ; N 10346 (5547), M/Mt/A 0, U 15017 (9701), R 0 ; choice 2768 ; origines 15 (15) ; SHA de la sortie `e94c12f1…d6d59fd`, identique à la précédente |
| 14 | trois fichiers Lean joints | 11 + 1 + 6 = 18 théorèmes, chacun `[propext, Quot.sound]` |

Les SHA des pièces du paquet concordent ; `brief-spec3-b3.md` est identique au brief collé. La copie de base est l'arbre de travail détaché `scratchpad/base` à `S`, construit en 118 jobs. Elle a été retirée par `git worktree remove` avant le commit de ce rapport.

## 2. État Git et build

- Tête de code : `5364d5be53c8e00e848b4ce0b18310c752108f85` ; arbre `732d0b348e910d3041ac43d3c3fb0f1521a0b827`.
- Commits depuis `T3` : `cc71296`, `3314491`, `084d738`, `103d075`, `ec16b2d`, `ae4d8b7`, `8f8575b`, `eef62e9`, `73907c1`, `17a2ba1`, `14610e3`, `23b1c71`, `d08538a`, `6ae269b`, `d271e8f`, `7c467e3`, `ebcb880`, `5364d5b`.
  - Le message de `8f8575b` dit « prove designation invariant under a fresh renaming ». Le résultat est partiel (§ 6, `designateP_ren`). Ce message n'a pas été réécrit.
- **Réordonnancement local.**
  - Deux versions antérieures de ce rapport avaient été commitées avant les derniers commits de code : `79b1999` et `24bc0f2`, puis `dbf3af7` et `149d007`.
  - Ces commits ont été retirés de la branche locale par `git reset --hard`, puis les commits de code ont été refaits (`ebcb880`, `5364d5b`). Ainsi le rapport suit la tête de code et le correctif ne contient pas de version périmée du rapport.
  - La branche n'a jamais été poussée.
- Correctif `~/Downloads/spec3-b3.patch`, hors dépôt (6 429 948 octets), SHA-256 `d8ff96bbc70dfbf3f044a2fc562052d9d401a58ebc97350aec6ce9849c65005e`.
  - Vérification : `git apply --check --index` puis `git apply --index` sur la copie propre de `S`, puis `git write-tree` donne `732d0b348e910d3041ac43d3c3fb0f1521a0b827`, l'arbre de la tête de code. La copie a été remise à `S` ensuite.
- Sortie de comparaison `~/Downloads/spec3-b3.exactdiff.tsv`, hors dépôt, SHA-256 `6836481ac3a16172d5aca0aa4ac7f9a96033218005a3b1a3cba260bb3d7f7c09`. Elle est produite sur la tête de code par le script inchangé : `lake env lean --run exactdiff.lean <base>/formal . --lists`, exit 0.
- Les copies de travail de la session portent les mêmes SHA-256.
- Les trois `git diff` de l'audit :
  - `git diff --name-status S HEAD` : 1 × `M formal/Ern.lean`, 171 × `A formal/Ern/ControlFlow/…`, 6 × `A formal/reports/…`. Aucune autre ligne.
  - `git diff --name-status T3 HEAD` : `M formal/Ern.lean` et 20 lignes `A formal/Ern/ControlFlow/B3/…`. Aucune autre ligne.
  - `git diff T3 HEAD -- formal/Ern.lean` : 20 lignes ajoutées, toutes `import Ern.ControlFlow.B3.…` ; aucune ligne retirée.
- Build :
  - `lake build` (dans `formal/`) : `Build completed successfully (289 jobs).`, aucun avertissement.
  - Le grep d'AGENTS.md ne renvoie rien, et `grep -rn 'noncomputable' formal/Ern/ControlFlow/` non plus.
- `set_option` :
  - aucun emploi de `maxHeartbeats`, de `synthInstance` ni de `maxRecDepth` ;
  - le seul `set_option` est `autoImplicit false`, en tête de chaque fichier B3 (voir § 4).
- Fichiers non suivis : les quatre rapports spec1, inchangés.

## 3. Audit

Lignes de synthèse de la comparaison exacte, telles quelles (tête `5364d5b` contre `S`) :

```
constants: base 80989, head 93447; declarations Ern.*: base 15017, head 27475
N: 12458 (not auxiliary: 6729)
M: 0 (not auxiliary: 0)
Mt: 0 (not auxiliary: 0)
A: 0 (not auxiliary: 0)
U: 15017 (not auxiliary: 9701)
R: 0 (not auxiliary: 0)
U identical up to bound names or binder annotations only: 0
declarations whose module changed: 0
external constants: changed 0, only in head 0, only in base 0
N, M, A with an axiom outside the allowed set: 0 #[]
N, M, A where the two axiom computations disagree: 0 #[]
N, M, A using an external carrier directly: 0 #[]
N, M, A depending on Classical.choice: 2768
origins (U declarations carrying Classical.choice, used directly by N, M, A): 15 (not auxiliary: 15)
```

- **`Classical.choice`.**
  - Le compte `N, M, A depending on Classical.choice` vaut 2768 à la tête de code, comme à `T3`. Aucune des 2112 déclarations nouvelles depuis `T3` (12458 − 10346) n'en dépend.
  - Les 15 origines (hors auxiliaires) sont exactement celles de la livraison précédente : `acquire_classes`, `loss_marker_modify`, `newMutex_outcomes`, `no_race`, `pair_confined`, `pair_exclusive`, `requests_have_outcome`, `resetLock_outcomes`, `unlock_outcomes`, `witness_s8_twin`, et les cinq instances de décision de `Ern.ConcurrencyModel.EventDecide`. Aucune origine nouvelle.
- **`#print axioms`.**
  - Méthode : un méta-programme (`collectAxioms`) parcourt tous les théorèmes des modules `Ern.ControlFlow.B3.*`, auxiliaires compris.
  - Résultat : 493 théorèmes, tous d'axiomes ⊆ `{propext, Quot.sound}`.
  - Les théorèmes non auxiliaires sont listés avec leurs axiomes à l'annexe B (identifiants A194 et suivants).
- **Lemmes de cœur évités.** Plusieurs lemmes de la bibliothèque de base portent `Classical.choice`. Ils ont été remplacés par des preuves locales :
  - `List.getElem?_modify`, `List.filter_eq_nil_iff`, `List.nodup_range` et `List.pairwise_lt_range` ;
  - `beq_self_eq_true` à `Nat`, à cause de l'instance `LawfulBEq Nat` ;
  - les simplifications par `List.idxOf_cons_self`, `List.perm_cons_erase` et `List.length_erase_of_mem`.

  Ce sont des choix de preuve ; aucun énoncé n'est affaibli.

## 4. Décisions de lecture

Choix que ni le brief ni le document joint ne fixent. Pour chacun : la lecture retenue, puis ce qu'elle exclut.

**Rôles, routes et plans**

1. **Rôles.**
   - Retenu : les rôles sont des étiquettes `Nat`. Le rang canonique est l'ordre de création (`Graph.canon` par `sitesA`/`sitesP`). La désignation est calculée sur la forme canonique puis renommée en retour.
   - Exclu : tout ordre par identifiant concret.
2. **Unités de lieu.**
   - Retenu :
     - les unités de valeur de lieu sont `nA + q` ;
     - seuls les lieux déclarés indépendants (`IndependentValueEnd`) sont des unités de fin ;
     - la mort du stockage suit l'état `PF` de Flow0.
   - Exclu : une fin individuelle pour un lieu non déclaré.
3. **Persistance.**
   - Retenu : les ancres des lieux vivants, et les rôles d'autorité structurels présents.
4. **Usages de valeur.**
   - Retenu : `store` et `write` ne sont pas des usages de valeur ; ils remplacent le contenu (B3.5.3).
5. **Effets de `endUse`.**
   - Retenu : `Kill(endUse)` contient les unités de valeur du sous-arbre ; un usage après un `endUse` explicite est une erreur `usedAfterEnd`.
   - Exclu : l'ouverture d'un nouveau segment après la fin.
6. **Transfert de valeurs indépendantes.**
   - Retenu : non modélisé, faute de correspondance de rôles pour les unités de lieu.
   - Les programmes qui l'exigent sont hors du fragment.
7. **Supports d'une autorité.**
   - Retenu :
     - son origine ;
     - le fournisseur de sa route enregistrée ;
     - `pu q` si elle est membre de `q` indépendant ;
     - `pu q` pour les valeurs indépendantes dont elle couvre les feuilles, mais seulement si elle est dérivée et hors de la chaîne du témoin de `q` (S1 §69.2).
   - Exclu : les racines et les chaînes de témoin comme supports de couverture.
8. **Route suspendue.**
   - Retenu : la politique `cond` est la règle (B3.5.3). Le support n'est établi que sur l'arête de création de `c`, puis il tient.
   - Exclu : `none` et `noReq` comme règles ; ils ne servent qu'aux contrastes de l'annexe.
9. **Précédence de cohorte.**
   - Retenu : elle se ferme à travers des unités hors de la cohorte.
10. **Ordre des erreurs de formation.**
    - Retenu : erreurs d'usage, puis erreurs de demande, puis erreurs d'arête.
    - Le texte B3 ne fixe pas cette priorité. C'est un choix de diagnostic : le verdict accepté/refusé n'en dépend pas.
11. **Témoin de source du transfert de l'annexe.**
    - Retenu : `.via 5`.
    - `transfer_out_root_witness` montre que `.root` donne le même plan.
12. **Nœud terminal.**
    - Retenu : une arête virtuelle d'atterrissage, d'ensemble vivant vide.
13. **Adéquation des formes.**
    - Retenu : elle fait partie de `Formed`.

**Jugement avant (L4)**

14. **Domaine fini du jugement (B3.6.1).**
    - Retenu :
      - pour chaque rôle d'autorité, l'ensemble des possibilités parmi {absent, actif, inactif} ;
      - pour chaque rôle de lieu, parmi {absent, Uninit, Init, Moved, mort} ;
      - les faits statiques (mode, origine, empreinte, route) viennent de la structure et de Flow0.
    - Exclu : les ancres, les pins, les dépendances et le contenu ne sont pas représentés.
      - Les clauses de S1 qui les lisent sont listées comme non représentées dans la docstring de `needOp`.
      - Elles ne sont pas déchargées par le jugement.
15. **Témoin désigné (B3.2.2).**
    - Retenu : le jugement décharge `ExercisableAt`/`HasRight` par la route enregistrée (fournisseur de la route au même mode `m`, S1 §43), et non par une autorité quelconque.
    - Pour O1, O9 et O10, les opérations du plan (`POp`) ne portent pas de route par requête. La route d'exercice d'une autorité tenue par un lieu est donc celle de son entrée de détenteur (B3.2.3).
    - B3.2.2 prévoit une route déclarée par requête ; sa table ne l'impose pas pour O1. Cette lecture est donc plus restrictive que le document.
    - Conséquence : le plan désigné de `c2 .modify` est refusé (§ 12.B).
    - Décision du propriétaire, 2026-12-15, après livraison : la lecture 15 est conservée.
16. **Fragment à un seul frame.**
    - Retenu : un `enter` après la création d'un rôle est refusé statiquement, car Flow0 n'enregistre pas quel frame tient une autorité.
17. **Égalité de jointure.**
    - Retenu : la jointure est l'union point par point ; une composante absente compte pour vide.
    - Les sorties de jointure n'exigent pas l'égalité des états entrants.

**Concrétisation (L5)**

18. **Liaison des rôles.**
    - Retenu : `RoleMap` lie les rôles d'autorité à des indices d'autorité, et les rôles de lieu à des indices de lieu. Les liaisons des témoins sont celles du rendu (`Bind`).

**Forme des fichiers**

19. **`set_option autoImplicit false`** en tête de fichier.
    - Ce n'est ni `maxHeartbeats` ni `synthInstance` ; l'option ne fait qu'ajouter de la rigueur. 151 fichiers de `T3` font de même.
    - Si cette lecture de la règle sur `set_option` est rejetée, retirer la ligne ne change aucune preuve.

## 5. Définitions E48 et suivantes

Les 337 définitions, structures et inductifs nouveaux sont numérotés E48 à E384, dans l'ordre des lots (L1, L2, L3, témoins de L1–L3, L4, L5, L9), puis des modules et des lignes. L'annexe A en donne la signature élaborée complète (sortie de `PrettyPrinter.ppSignature`), le module, la ligne et le lot.
- Les modules témoins (`Render`, `*Witnesses`) portent une étiquette distincte. Ils lisent le noyau ; les modules généraux de L1–L3 ne le lisent pas (§ 7).
- Les fonctions engendrées par `deriving Repr, DecidableEq` sont omises.

**Décisions de représentation**

- Les plans sont des graphes `List Node`, chaque nœud portant `op : POp` et ses successeurs.
- Les ensembles finis sont des `BS` (listes de booléens).
- Les équations arrière (`Eqs`) et avant (`roundJ`) sont résolues par itération bornée (`iterFix`).
- Le jugement est une fonction booléenne `judge` ; la relation `JCtx.Judged` lui est reliée par des théorèmes (§ 6).

**Prémisses nommées et leurs témoins d'habitation** (le programme vide n'est jamais utilisé)

| Prémisse | Témoin non trivial |
|---|---|
| `Formed G Γ` (forme du plan) | Toute désignation réussie de l'annexe : `designateP_eq` réduit `designate` à `Formed`. Les 16 plans acceptés de l'annexe (`AnnexWitnesses`) sont formés. |
| `Eqs.WF` (équations bien formées) | `eqs_WF` : prouvé pour tout contexte `Ctx`, donc habité par chaque plan de l'annexe. |
| `InjOn σ (refs)`, `Function.Injective σa/σp` (renommage) | `sh = (· + 7)`, injectif, dans `designate_ren_sel`, `designate_ren_loop` et `designate_ren_k5`. |
| `Gamma nA nP X s ρ` et `AgreeA J F s ρ r` (concrétisation, accord statique) | `gamma_along_annex` : sur `sel`, `cy` avec lecture et le transfert, à chacun des 8, 13 et 13 préfixes du chemin rendu, l'état du noyau atteint et la liaison du rendu concrétisent l'état abstrait calculé. `gamma_shifted_fails` montre que la prémisse n'est pas vide de contenu. |
| `fixOK G Γ` (annotation calculée solution) | Établie par décision sur `initBoth`, `inBranch`, `relBoth`, `loop`, `routes (.via 4)` (`JudgeWitnesses`). |
| `JCtx.Judged` | `loop_judged` : plan de boucle désigné. |
| `RoleMap.InjA` / `InjP` | `gamma_along_annex` : la liaison du rendu est injective sur les rôles à chacun des 34 préfixes. Non prouvé en général. |

## 6. Obligations L1 à L9

Chaque ligne donne : énoncé (identifiant de l'annexe B quand c'est un théorème Lean), source, statut, prémisses et portée. Trois catégories :
- **G** : preuve générale du fragment ;
- **I** : résultat d'instance (`decide +kernel` sur une donnée fixée) ;
- **X** : exécution concrète par l'exécuteur du corpus (`lrun`).

**L1 — Rôles et routes (B3.2.1–B3.2.3)**

| Obligation | Énoncé | Statut | Prémisses, portée |
|---|---|---|---|
| Un rôle n'est pas une identité ; liaison fraîche par activation (B3.2.1) | `Bind`, `renderOp`, `renderPath` (E) ; `designated_on_two_iterations_derived` (A324) : deux itérations rendent les autorités 3 puis 4 | I | une boucle |
| La désignation ne dépend pas des noms de rôles (B3.2.1) | `designateP_ren` (A223) : sous renommage injectif, le résultat est celui de la forme canonique renvoyé par `backTo` | **partial** : la commutation `designateP (ren G) = ren (designateP G)` n'est pas prouvée en général | injectivité de σa, σp |
| | `Graph.canon_ren_inj`, `Contract.canon_ren_inj`, `Formed_ren` (A217) | proved (G) | |
| | `designate_ren_sel` (A352), `designate_ren_loop` (A353), `designate_ren_k5` (A354) : commutation sur trois plans | I | |
| Route enregistrée par `store`, remplacée par `transfer` (B3.2.3) | Flow0 `HF.place p w` ; `transfer_out_designated` (A314), `c4_read_designated` (A318), `c4_designated` (A319), `two_level_providers` (A329), `two_level_provider_stored_later` (A330) | I | deux niveaux de fournisseurs inclus |
| Pas d'autre route autorisée par le noyau (C4, B3.2.3 al. 2) | `c2_without_suspended_route` (A321) (route racine vs alias 4) ; `judge_c2` (A396) | I | |

**L2 — Vivacité, suspension et placement (B3.5.2–B3.5.5)**

| Obligation | Énoncé | Statut | Prémisses, portée |
|---|---|---|---|
| Plus petite solution jointe des équations arrière (B3.5.4) | `Eqs.solve_least`, `Eqs.solve_fixed` (sous `WF`), `Ctx.res_solution`, `eqs_WF` (A294) | proved (G) | |
| Fermeture des supports | `close_closed` (A284), `close_least` (A251), `close_ext` (A248), `close_mono` (A250) | proved (G) | |
| Couverture de chaque usage atteignable | `uses_covered` (A296) : toute unité utilisée à un nœud atteignable y est vivante | proved (G) | |
| Point fixe de Flow0 | `flow0_fixed_sel` (A349), `flow0_fixed_branch` (A350), `flow0_fixed_loop` (A351) | I | ouvert en général |
| Route suspendue, prémisse « encore requis » (B3.5.3) | `c2_designated` (A317), `c2twin_designated` (A320) ; contrastes `c2_without_suspended_route` (A321), `c2twin_without_premise` (A322) | I | |
| Une unité n'est pas désignée deux fois (B3.5.5) | `ending_not_again` (A300) | **partial** : arête adjacente seulement | nœud atteignable |
| Fin sur la bonne arête d'une branche ; boucle | `designated_on_both_branches_derived` (A323), `designated_on_two_iterations_derived` (A324) | I (+X) | |
| Fin conditionnelle non résolue (B3.5.2) | `one_arm_alias_unresolved` (A325) | I | |
| Valeur indépendante, mort possédée, classe structurelle | `independent_value_end` (A326), `owned_death_refused` (A327), `structural_class_kept_to_exit` (A328) | I | |

**L3 — Cohortes et cas discriminants (B3.5.6, annexe)**

| Obligation | Énoncé | Statut | Prémisses, portée |
|---|---|---|---|
| Ordre de cohorte : permutation respectant la précédence ; échec seulement sur un cycle | `Ctx.order_spec`, `orderF_ok` (A292), `orderF_error` (A293) | proved (G) | |
| Fins distinctes | `cohort_nodup` (A297), `order_nodup` (A299) | proved (G) | |
| `k5`, `fk5` : cycle de formation | `k5_designated` (A309), `fk5_designated` (A316) | I | |
| `fcP` positif, distinct de `fk5` | `fcP_designated` (A310) | I + X | |
| 19 programmes de l'annexe | § 8 | I + X | |
| 18 théorèmes joints repris | `KernelWitnesses` (§ 8) | X | |

**L4 — Jugement avant, jonctions et boucles (B3.3, B3.4, B3.6)**

| Obligation | Énoncé | Statut | Prémisses, portée |
|---|---|---|---|
| Domaine fini, ordre d'information, état initial, jointure | `JS`, `JS.init`, `JS.join`, `JLe`, `OLe`, `ALe` (E) ; `join_JLe` (A370), `jjoin_OLe` (A373), `le_join_left/right` | proved (G) | |
| Transferts monotones | `jstep_JLe` (A376), `outJ_OLe` (A377), `roundJ_mono` (A379), `setC_JLe` (A367), `orC_JLe` (A368), `setPs_JLe` (A374), `endAs_JLe` (A375) | proved (G) | |
| Plus petit point fixe (B3.6.5) | `solveJ_least` (A381) : l'annotation calculée est sous toute annotation close | proved (G) | |
| | `roundJ solveJ = solveJ` | **open** en général. Obstacle : il faut une hauteur finie du domaine abstrait et une borne de `boundJ` ; seul `fixOK` par instance est établi. Receveur : suite de B3 (B3.6.4) | discharged par instance via `fixOK` |
| Requêtes de preuve fixées, antitones (B3.6.2) | `okAt_anti` (A382) | proved (G) | |
| Décision calculable et accord avec la relation (B3.6.6) | `failing_of_judged` (A383), `judge_of_judged` (A385) : tout plan jugé (∃ annotation close prouvant chaque requête atteignable) est accepté | proved (G) | |
| | `judged_of_failing` (A384), `judged_of_judge` (A386) : tout plan accepté est jugé | proved (G) | **sous `fixOK`** (prémisse décidable, établie par instance) |
| | Portée de l'accord : `Judged` partage `roundJ` et `okAt` avec la décision. L'accord est « plus petit point fixe contre toute annotation close », pas l'accord avec une relation indépendante. | | |
| Soundness des requêtes atomiques (B3.6.2) | `act_of_sat` (A399), `inact_of_sat` (A400), `usable_of_sat` (A401), `init_of_sat` (A402), `notInit_of_sat` (A403) | proved (G) | concrétisation `GammaA`/`GammaP` |
| `ExercisableAt` par la route désignée (S1 §43) | `exer_frame_sound` (A407) : cas du détenteur frame | **partial** | `AgreeA` |
| | Cas `held` (fournisseur, modes effectifs des descendants) | **open**. Obstacle : exige une clause de monde clos (toute autorité active du noyau est l'image d'un rôle), non posée par `Gamma`. Receveur : domaine enrichi (B3.6.1) | |
| Jumeaux (B3.10.6, B3.10.5) | `judge_init_one_branch` (A387) (CF-T01), `judge_two_tests` (A388) (Guard stability), `judge_moved_then_reinit` (A389) (CF-T03), `judge_release_one_branch` (A390) (CF-T54), `judge_loop_fresh_vs_carried` (A391) (CF-T04), `judge_join_routes` (A392) (Join of holder routes), `judge_one_arm` (A393) | I + X | |
| Plans de l'annexe | `judge_ordinary` (A395), `judge_c2` (A396), `judge_annex_rest` (A397) | I | |
| Pas de complétude revendiquée | `c2_modify_designated_refused` (A419) : le noyau accepte, le jugement refuse | I + X | |

**L5 — Préservation locale, sorties et réutilisation**

| Obligation | Énoncé | Statut | Prémisses, portée |
|---|---|---|---|
| Préconditions réelles depuis une requête prouvée | `read_sound` (A408) : §66.1 (usable, Init) en général, §66.2 (exercisable) pour un rôle tenu par le frame | **partial** (G) par rapport à `Read3Pre` | `Gamma`, `AgreeA` |
| | Énoncé général pour toutes les opérations | **open**. Obstacle : les clauses non représentées (ancres §60.1, §62.3–4, §63.4–9, §65.4–5, §66.3, §67.3, §69.2–4, §70.2–4, disponibilité) ne sont pas déchargées, et `Gamma` ne contraint pas les empreintes du noyau. Un premier énoncé (`RequestSound`) quantifiait sur tout état concrétisé ; il était trop faible en prémisses et a été retiré. Receveur : un domaine enrichi (B3.6.1) | |
| Effets couverts (transfert) | `TransferSound k` (énoncé, module `Compose`) : graphe quelconque, liaison injective, liaison suivante donnée par le rendu | **open**. Obstacle : ni les bornes des rôles ni les préconditions du noyau ne sont des prémisses des lemmes d'effet disponibles, et `derive`, `alloc`, `enter`, `store`, `transfer`, `depend`, `free`, `endUse`, `exit` n'ont pas de lemme d'effet. Receveur : suite de B3 (B3.6.3) | |
| | `gamma_release` (A412) (S1 §62), `gamma_write` (A414) (S1 §67) : parties du transfert, pas des instances de `TransferSound` | proved (G) | rôle borné (`a < nA`, `q < nP`), `InjA`/`InjP`, précondition active/usable du noyau |
| Concrétisation habitée | `gamma_along_annex` (A415), `gamma_shifted_fails` (A416) | I | |
| Unités automatiques : suffixe B2, LIFO, vrai O13, vrai O7 ; postcondition de fermeture à l'atterrissage | — | **open** | Obstacle : le fragment n'a qu'un frame et pas de modèle d'unité automatique. Receveur : suite de B3 (B3.7) |
| A150 : idempotence d'effet contre légalité de répétition | `release_twice_rejected` (A418) : la répétition de O3 est rejetée par sa précondition | **partial** (X) : l'idempotence d'effet n'est pas formalisée | |
| A160(a–c), B2-H16/H17, `EndAdmissible`, abandon de responsabilité | — | **open** | Obstacle : aucune déclaration `EndAdmissible` dans le dépôt (recherche par nom) ; elle n'est pas inventée. A160(c) : voir `compose_refuted` (A423) (descendant d'empreinte vide). Receveur : B3.7.3, Spec 4 |

**L6 — Contenus et B1-R02 (B3.9.1)**

Relevé exact. Signatures élaborées par `PrettyPrinter.ppSignature` à la tête de code ; axiomes par `collectAxioms` pour les théorèmes. Préfixe `Ern.ControlFlow.` omis.

| Déclaration | Module:ligne | Signature | Axiomes |
|---|---|---|---|
| `StoredInv` | `ObsStoreHolder:564` | `StoredInv (rep : Nat → Nat) (ks : Ern.ConcurrencyModel.KShared) (st : EState) : Prop` | — |
| `VInvO` | `ObsDomain:61` | `VInvO (ks : Ern.ConcurrencyModel.KShared) (s : Ern.ConcurrencyModel.SC) (V : VStore) : Prop` | — |
| `StoredRepr` | `ObsDomain:66` | `StoredRepr (rep : Nat → Nat) (ks : Ern.ConcurrencyModel.KShared) (s : Ern.ConcurrencyModel.SC) (V : VStore) : Prop` | — |
| `StoredUnique` | `StoreFamilies:45` | `StoredUnique (s : Ern.ConcurrencyModel.SC) : Prop` | — |
| `HolderInit` | `ObsStoreHolder:37` | `HolderInit (s : Ern.ConcurrencyModel.SC) : Prop` | — |
| `HXfer` | `ObsStoreDomain:539` | `HXfer (ks : Ern.ConcurrencyModel.KShared) (K : TyContract) (P : List Access.Place) (src dst : Nat) : Prop` | — |
| `NoUncoveredAt` | `AcceptNoUncovered:33` | `NoUncoveredAt (pm : Ern.ConcurrencyModel.ProviderMeta) (ks : Ern.ConcurrencyModel.KShared) [DecidablePred ks.SharedMutable] (L : Ern.ConcurrencyModel.MutexLayout) (K : TyContract) (T : TypeContracts) (D : DeferredV) (c : Nat) (A : APred (safeInterface pm ks L K T D)) (req : Env → ReqOf (safeInterface pm ks L K T D) ReqKind.plain) : Prop` | — |
| `AcceptedInv` | `AcceptInv:100` | `AcceptedInv {I : OpInterface} {Ob : Type} (Js : Nat → Judgment I Ob) (R : ResultFn I) (rdy : Prop) (S : Nat → Prop) (PC : Nat → Ob → Prop) (k₀ : Nat → List (Kont I)) (Post : Nat → APred I) (Inv : I.State → Prop) (cfg : Config I) : Prop` | — |
| `witness_transfer_needs_hxfer` | `ObsStoreHolderWitnesses:179` | `witness_transfer_needs_hxfer : OWS.runs OWS.T (OWS.progY OWS.T 1) 11 ∧ ∃ x, (OWS.steps OWS.T (OWS.progY OWS.T 1) 11)[4]? = some x ∧ ObsStep Ern.ConcurrencyModel.kAtomic Ern.ConcurrencyModel.mutexLayout (rawK (gK ty0)) OWS.T OWS.D x.req x.ctx x.obs x.pre x.post ∧ xferSource x.req x.pre.fst x.post.fst 7 = some 1 ∧ Ern.ConcurrencyModel.ConcurrentWF x.pre.fst.fst ∧ StoredInv id Ern.ConcurrencyModel.kAtomic x.pre ∧ ¬DomReqO Ern.ConcurrencyModel.kAtomic (gK ty0) x.req x.pre.fst.fst ∧ StoredBy x.post.fst.fst 7 1 ∧ VDomO Ern.ConcurrencyModel.kAtomic x.post.fst.fst 7 ∧ x.post.snd 7 = none ∧ ¬StoredRepr id Ern.ConcurrencyModel.kAtomic x.post.fst.fst x.post.snd` | [propext, Classical.choice, Quot.sound] |

| Obligation | Statut | Obstacle, receveur |
|---|---|---|
| Exercice de `witness_transfer_needs_hxfer` | existant, réutilisé tel quel dans le build, non re-prouvé | — |
| Jumeau positif (V non vide, vrai transfert de holder) | **open** | Obstacle : le domaine de L4 ne porte pas de contenu (`EState`, `V`) ; receveur : B3.9.1 avec domaine enrichi |
| Décharge de `HXfer` à la requête O4 dans le fragment B3 | **open** | Obstacle : il faudrait une représentation enrichie et sa projection vers `EState`. Receveur : B3.9.1 avec domaine enrichi |
| `NoUncoveredAt` et préservation de `StoredInv` pour O3/O4/O8/O9/O10/O12/O13/O7 | **open** | Obstacle : `NoUncoveredAt` est énoncé sur `safeInterface` (B1) ; le fragment B3 n'a pas d'instance d'`OpInterface` ; receveur : B3.9.1, puis B7/B8 pour O11 |

**L7 — Identités et B1-R03 (B3.9.2)**

| Déclaration | Module:ligne | Signature | Axiomes |
|---|---|---|---|
| `ValidityOnce` | `VCoherenceExt:64` | `ValidityOnce {K : TyContract} (ks : Ern.ConcurrencyModel.KShared) (steps : List (ObsRec ks K)) : Prop` | — |
| `IdsBound` | `IdRenaming:108` | `IdsBound (s : Ern.ConcurrencyModel.SC) : Prop` | — |
| `EndedCoherent` | `Boot:155` | `EndedCoherent {pm : Ern.ConcurrencyModel.ProviderMeta} {ks : Ern.ConcurrencyModel.KShared} [DecidablePred ks.SharedMutable] {L : Ern.ConcurrencyModel.MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV} (cfg : Config (safeInterface pm ks L K T D)) : Prop` | — |

| Obligation | Statut | Obstacle, receveur |
|---|---|---|
| Lemme d'état de `ValidityOnce.ends`, invariants d'identité pour `IdsBound`, effets de owned death | **open** | Obstacle : `ValidityOnce` porte sur `List (ObsRec ks K)`, `IdsBound` sur `SC` : aucune correspondance n'est construite entre les plans de B3 et ces traces ; receveur : B3.9.2 |

**L8 — Concurrence et raffinement (B3.8, B3.5.8)**

| Obligation | Énoncé | Statut |
|---|---|---|
| Stabilité locale sous rely, C27–C51, `LifetimeOrdered` (`ConcurrencyModel.SafeTrace:114`) indépendant de `HandoffOrdered` (`:328`) | — | **open**. Obstacle : le fragment B3 est séquentiel, sans événement ni contexte distant. Receveur : B7 |
| CF-T50 (deux placements non interchangeables) | `cy_source_orders` (A334), `repair_recreates_cy` (A335) (repris) | X |

**L9 — Composition**

| Obligation | Énoncé | Statut | Prémisses, portée |
|---|---|---|---|
| Lien jugement d'acceptation et exécution indépendante | `ComposeB3 k` : pour tout plan désigné, jugé, avec `fixOK`, sur **tout préfixe** de tout chemin rendu, l'état atteint par les relations `KernelOp.Step` (S1 §58, pas l'exécuteur du corpus) ne rejette pas l'opération suivante | **refuted** pour le jugement du module `Judge` : `compose_refuted : ¬ ComposeB3 kB` | |
| | Témoin exact : le plan `b2 ++ [derive 3 2 [] .modify, free 2 7]` sous le contrat sans fin individuelle. Il est désigné, jugé et `fixOK`. Son chemin rendu atteint par des pas `ok` un état où `free 2 7` est rejeté : le descendant `Modify` d'empreinte vide 3 est actif (S1 §70), clause non représentée par `needOp`. Le pont vers les relations du noyau est fait par `krun_of_lrun` (A421) et `reject_of_lstep` (A422), depuis `lstep_sound` (B1). | | |
| | Une version restreinte au domaine représenté reste ouverte : par exemple sans `free`/`endUse` sur des racines à descendants d'empreinte vide, et sans ancres. | **open** | Obstacle : il faut d'abord un domaine qui représente les descendants actifs d'empreinte vide et les ancres (B3.6.1). Receveur : suite de B3 (B3.6.6) |
| Familles d'instances | `judged_paths_run` (A417) : branche (2 chemins), boucle (0, 1, 3 itérations), réinitialisation, release sur deux bras, init sur deux bras. Négatifs : `judge_init_one_branch` (A387), `judge_release_one_branch` (A390), `judge_loop_fresh_vs_carried` (A391) (chemin rejeté par le noyau), `judge_moved_then_reinit` (A389) | X | |
| Chaîne P35–P37, `LocalPres` → `GraphCover` → `EventSafe`/`VCoherent` | — | **open** | Obstacle : `LocalPres`, `GraphCover` et `EventSafe` ne sont pas des déclarations du dépôt (recherche par nom), et `VCoherent` est énoncé sur les traces de B1. Receveur : raccordement à `acceptedInv_sound` (§ 10) |

**Coût du calcul**

Les grandeurs : `n` nœuds, `R` rôles, `nU` unités.
- Désignation : itération bornée des équations arrière, de hauteur `≤ n·nU + 1`. La fermeture des supports coûte `nU` étapes par nœud.
- Jugement avant : borne `boundJ = n·(3·nA + 5·nP + 1) + 1` tours de `roundJ`. Chaque tour coûte `O(n²)` jointures de `nA + nP` composantes.
- Requêtes : `exerN` est récursif sur la profondeur de route, borné par `nA + 1`.

Aucune borne globale n'est établie au-delà de ces définitions. Le temps de vérification des témoins (par exemple environ 4 min 23 s pour `JudgeWitnesses`) n'est pas un indicateur de compilation.

## 7. Indépendance de la désignation

**Contrôle de fermeture.** Un méta-programme (`scratchpad/try/indep.lean`) a été relancé à la tête de code.
- Racines : toutes les constantes des modules L1–L3 : `Plan`, `Flow`, `Live`, `Designate`, `Fix`, `Props`, `Alpha`, `Order`.
- Calcul : la fermeture transitive par les constantes utilisées dans les types et les corps.
- Résultat :
  - 1452 racines ; fermeture de 3805 constantes ; 0 corps manquant ;
  - modules `Ern` de la fermeture : exactement ces huit ;
  - aucune constante `Ern` hors de `Ern.ControlFlow.B3`.

La fermeture de L1–L3 ne mentionne donc :
- aucun pas du noyau (`Ern.MemoryModel.*`), ni aucune de ses préconditions ;
- ni le jugement de L4 (`Judge`, `JudgeProps`).

**Imports.** Aucun module L1–L3 n'importe un module L4 ou suivant, ni le noyau. `Render` importe `Ern.MemoryModel.Access.Main`, mais il est hors de L1–L3 : c'est le rendu des témoins.

**Modules généraux.**
- Aucun n'importe de module témoin : `Judge`, `JudgeProps`, `Sound` et `Compose` n'importent que `Designate`, `Props`, `Render` et le noyau.
- Les modules témoins importent `Ern.Corpus.Runner` et les bases témoins existantes.

## 8. Annexe

**Les 19 programmes.** Le plan calculé est le résultat de `designated` (politique `cond`) sur le plan de base (module `AnnexWitnesses`). Le verdict du noyau est celui de `ok` (exécuteur du corpus) sur le plan calculé. Chaque ligne est un théorème `decide +kernel`.

| Programme | Théorème | Plan calculé = plan attendu | Noyau |
|---|---|---|---|
| 1 `sel` | `sel_designated` (A301) | oui | accepté |
| 2 `ordO` | `ordO_designated` (A302) | oui | accepté |
| 2 `ordM` | `ordM_designated` (A303) | oui | accepté |
| 2 `aliM` | `aliM_designated` (A304) | oui | accepté |
| 3 source de `cy` | `cy_source_designated` (A305) | oui | accepté |
| 4 source de `cy`, puis dérivation | `cy_source_then_derive_designated` (A306) | oui | accepté |
| 5 `V1` | `V1_designated` (A307) | oui | accepté |
| 5 `V2` | `V2_designated` (A308) | oui | accepté |
| 6 `k5` | `k5_designated` (A309) | oui : `cyclicCohort [3, 4, 5]` | sans objet |
| 7 `fcP` | `fcP_designated` (A310) | oui | accepté |
| lecture par le pointeur de retour | `read_back_designated` (A311) | oui | accepté |
| fin écrite de la poignée, puis lecture | `written_release_then_read_designated` (A312) | oui : `usedAfterEnd [4]` | sans objet |
| fin écrite de la poignée, sans autre usage | `written_release_designated` (A313) | oui | accepté |
| transfert hors de l'unité | `transfer_out_designated` (A314) (+ `transfer_out_root_witness` (A315)) | oui | accepté |
| `fk5` | `fk5_designated` (A316) | oui : `cyclicCohort [2, 3, 4]` | sans objet |
| C2 (alias du détenteur, Observe) | `c2_designated` (A317) | oui | accepté |
| C4, puis lecture | `c4_read_designated` (A318) | oui | accepté |
| C4 | `c4_designated` (A319) | oui | accepté |
| jumeau de C2 | `c2twin_designated` (A320) | oui | accepté |

Aucun écart entre verdict attendu et verdict obtenu.

Les deux contrastes :
- `c2_without_suspended_route` (A321) : sans la route suspendue, `release 3` vient juste après `release 5`. Le noyau rejette ce `release` sous l'alias Observe. Sous l'alias Modify il l'accepte, mais par l'alias 4, pas par la racine (`write 2 [4]` rejeté, `write 4 [4]` accepté).
- `c2twin_without_premise` (A322) : sans la prémisse « encore requis », le pointeur 3 du jumeau est retenu jusqu'à la fin de l'alias 4, et le plan n'est plus celui de l'annexe.

Verdict du jugement de L4 sur l'annexe :
- tous les plans acceptés sont acceptés (`judge_ordinary` (A395), `judge_c2` (A396) Observe, `judge_annex_rest` (A397)) ;
- le plan « fin écrite puis lecture » est refusé à la désignation.

**Les 18 théorèmes joints, repris** (module `KernelWitnesses`, énoncés re-posés sur l'exécuteur du corpus, fichiers joints ni copiés ni importés) :
- `b3-temoins.lean` (11) : `ordinary_scope_needs_an_end` (A331), `release_restores_the_origin` (A332), `cy_source_first_steps` (A333), `cy_source_orders` (A334), `repair_recreates_cy` (A335), `sibling_order_decides` (A336), `sibling_releases` (A337), `newest_first_is_not_safe` (A338), `end_use_first_closes_k5` (A339), `frame_cycle_orders` (A340), `transfer_breaks_the_cycle` (A341) ;
- `b3-temoins-complement.lean` (1) : `release_of_a_stored_authority_uses_the_handle` (A342) ;
- `b3-verification-temoins.lean` (6) : `designated_after_transfer` (A343), `designated_when_the_handle_is_stored_later` (A344), `designated_on_both_branches` (A345), `designated_on_two_iterations` (A346), `frame_exit_alone_closes_a_cyclic_cohort` (A347), `alias_of_the_holder_outlives_the_last_use` (A348).

Les 18 sont prouvés, tous d'axiomes ⊆ `{propext, Quot.sound}`. Les plans des témoins de `b3-verification-temoins.lean` sont aussi produits par les règles formalisées quand les contrats correspondent :
- `transfer_out_designated` (A314) et `c4_designated` (A319) ;
- `designated_on_both_branches_derived` (A323) et `designated_on_two_iterations_derived` (A324) ;
- `fcP_designated` (A310) ;
- `c2_designated` (A317).

## 9. Corpus

| Cas | Exercé par | Jumeau |
|---|---|---|
| CF-T01 | jugement : `judge_init_one_branch` (A387) (refus, chemin rejeté par le noyau) | `initBoth` accepté |
| CF-T02 | non exercé (feuilles partielles d'un agrégat non modélisées dans les témoins) | — |
| CF-T03 | jugement : `judge_moved_then_reinit` (A389) (lecture après O4 refusée, noyau rejette) | réinitialisation acceptée, noyau accepte |
| CF-T04 | jugement : `judge_loop_fresh_vs_carried` (A391) ; désignation : `designated_on_two_iterations_derived` (A324) | plan désigné accepté sur 0, 1 et 3 itérations (`judged_paths_run` (A417)) |
| CF-T05 | non exercé (pas de `continue` dans les graphes témoins) | — |
| CF-T06 | non exercé (enregistrements différés : B3.7.2) | — |
| CF-T39 | non exercé (pins) ; distinct de B2-T39 | — |
| CF-T48 | non exercé | — |
| CF-T49 | non exercé (receveur B7) | — |
| CF-T50 | noyau : `cy_source_orders` (A334), `repair_recreates_cy` (A335) | ordre désigné `cy_source_designated` (A305) |
| CF-T53 | non exercé | — |
| CF-T54 | jugement : `judge_release_one_branch` (A390) ; désignation : `one_arm_alias_unresolved` (A325) | `relBoth` accepté |
| CF-T13/14 | non déplacés de B4 | — |
| Holder-residual, End-class choice | désignation : `independent_value_end` (A326) (classe O12 contre O3) | — |
| Owned value | désignation : `owned_death_refused` (A327) | — |
| Explicit provider kill | désignation : `written_release_then_read_designated` (A312) | `written_release_designated` (A313) |
| Join of holder routes | jugement : `judge_join_routes` (A392) (désignation `unresolved`) | route commune acceptée |
| Repeated creation | `designated_on_two_iterations_derived` (A324), `judge_loop_fresh_vs_carried` (A391) | — |
| Guard stability | jugement : `judge_two_tests` (A388) | lecture dans la branche acceptée |
| Reuse | `release_twice_rejected` (A418) (X) | — |
| Contents transfer | B1 `witness_transfer_needs_hxfer` (existant) | jumeau positif : open |
| Zero-footprint | jugement contre noyau : `compose_refuted` (A423) (accepté par le jugement, rejeté par le noyau) | plan désigné sous `aliases` : `release 3` inséré, accepté |
| Root granularity, Partial transfer, Replacement, Stale designation, Pin ownership, Abandoned grant, Mandatory termination, Ordinary observed effect, Eligibility history, Remote anchor, Partial preparation, Event/provenance | non exercés | — |

**Cas B3-T nouveaux**

| Cas | Programme | Théorème |
|---|---|---|
| B3-T01 | `initOne` / `initBoth` | `judge_init_one_branch` (A387) |
| B3-T02 | `twoTests` / `inBranch` | `judge_two_tests` (A388) |
| B3-T03 | `movedRead` / `reinit` | `judge_moved_then_reinit` (A389) |
| B3-T04 | `relOne` / `relBoth` | `judge_release_one_branch` (A390) |
| B3-T05 | `loop` désigné / porté | `judge_loop_fresh_vs_carried` (A391) |
| B3-T06 | `routes .root` / `routes (.via 4)` | `judge_join_routes` (A392) |
| B3-T07 | `c2 .modify` | `c2_modify_designated_refused` (A419) |
| B3-T08 | `branch`, `oneArm` | `designated_on_both_branches_derived` (A323), `one_arm_alias_unresolved` (A325) |
| B3-T09 | `indep`, `owning`, `fcS` | `independent_value_end` (A326), `owned_death_refused` (A327), `structural_class_kept_to_exit` (A328) |
| B3-T10 | `b4` à deux niveaux de fournisseurs | `two_level_providers` (A329), `two_level_provider_stored_later` (A330) |
| B3-T11 | `O3` répété | `release_twice_rejected` (A418) |
| B3-T12 | `zG` : alias `Modify` d'empreinte vide, puis `free` | `compose_refuted` (A423) |

## 10. Raccordements à B1 et à B2

- **Réutilisés tels quels.**
  - Les relations de pas du noyau `KernelOp.Step`, `Read3Pre`, `Write3Pre`, `releaseEff`, `write3Eff` et `S3.Usable` (`Ern.MemoryModel.Access`), dans `Sound` et `Compose`.
  - L'exécuteur `lrun` et `kB` (`Ern.Corpus.Runner`, `UnitKernelWitnesses`), dans les modules témoins.
  - Aucun théorème de B1 ou de B2 n'est invoqué dans une preuve générale de B3.
- **Correspondances construites.** `Gamma`/`AgreeA` relient l'état abstrait de L4 à `S3`, et `RoleMap` relie la liaison du rendu (`Bind`) aux identités du noyau.
- **Ne se raccorde pas.**
  - `ComposeB3` n'est pas relié à `acceptedInv_sound` (`AcceptInv.lean:152`), qui est énoncé sur `Config I`/`ERun` d'une interface `OpInterface`. Le fragment B3 n'a pas d'instance d'`OpInterface`. Le raccordement exige de construire l'interface des plans, ce qui n'est pas fait.
  - Témoin de l'écart : `ComposeB3` est énoncé sur `KernelOp.Step`, pas sur `Config.PendingReject` (`Status.lean:46`).

## 11. Constats sur les specs gelées

Aucun passage gelé n'a été trouvé à deux lectures changeant un verdict dans le périmètre exercé.

## 12. Constats

**A. Constats qui bloquent une règle du document joint**

Aucun dans le périmètre exercé. Les deux résultats négatifs ci-dessous tiennent à la formalisation, pas à une règle du document.

**B. Limites non bloquantes**

1. **`ComposeB3` réfuté pour le jugement formalisé** (`compose_refuted` (A423), cas B3-T12).
   - Cause : la clause de S1 §70 sur les descendants actifs, ici d'empreinte vide, n'est pas représentée dans le domaine de L4. Le jugement accepte un plan que le noyau rejette.
   - B3.6.1 demande que le domaine conserve owners, holders, origines, ancres et empreintes. Le cas « Zero-footprint » de B3.10.6 (A160(c), A163) l'anticipe.
   - C'est un défaut du jugement formalisé, à corriger par un domaine enrichi, pas un défaut de la règle.
2. **C2 avec un alias Modify du détenteur** (B3-T07, `c2_modify_designated_refused` (A419)).
   - La désignation donne exactement le suffixe corrigé de l'annexe, et le noyau exécute le plan.
   - Le jugement refuse le `derive 5 3 [3] .observe` du programme de base : il exerce le pointeur stocké 3 par la route de son entrée de détenteur (la racine), sans mode effectif sur la feuille 4 pendant que l'alias Modify 4 est actif (S1 §43). Le noyau justifie la requête par l'autorité 4.
   - C'est le coût de la décision de lecture 15 (pas de route par requête pour O1), plus restrictive que B3.2.2. Le propriétaire a conservé cette lecture le 2026-12-15 ; le refus de B3-T07 est donc le verdict retenu. Ce n'est pas un écart sur les 19 programmes : la ligne C2 de l'annexe est le cas Observe.
3. **Autres limites.**
   - Fragment à un seul frame : `enter` après une création est refusé.
   - Les transferts de valeurs indépendantes ne sont pas modélisés.
   - `designateP_ren` (A223) est partiel.
   - `ending_not_again` (A300) ne vaut que sur l'arête adjacente.
   - Le point fixe de Flow0 et celui de `solveJ` ne sont établis que par instance.
   - `exer_frame_sound` (A407) couvre le seul cas frame. Le cas `held` exige une clause de monde clos absente de `Gamma`.
   - `Judged` partage `roundJ`/`okAt` avec la décision (§ 6).
   - L'injectivité de la liaison du rendu n'est vérifiée que par instance.

## 13. Ce que le travail n'établit pas

- **Hors de portée.**
  - La soundness du jugement contre le noyau : `ComposeB3` est réfuté pour ce jugement, sa version restreinte est ouverte, et `TransferSound` est ouvert ; `gamma_release` et `gamma_write` en sont les parties prouvées.
  - La complétude : non revendiquée ; B3-T07 en montre la perte.
  - La composition avec B1 (`acceptedInv_sound`).
- **Obligations héritées.**
  - **B1-R02** : ouvert. Relevé fait ; `HXfer` non déchargé ; pas de jumeau positif.
  - **B1-R03** : ouvert. Relevé fait seulement.
  - **B2-R03** : ouvert. Préservation locale : seuls `gamma_release`, `gamma_write` et `read_sound` sont prouvés ; `compose_refuted` montre qu'il faut un domaine enrichi.
  - **B2-H16, B2-H17** : ouverts.
  - **A150** : partiel (instance de légalité de répétition).
  - **A160** : ouvert.
- **Cibles de B3.11.1.**
  - Rôles/routes : partiel.
  - Placement et plus petite solution : prouvé dans le fragment en ligne droite et graphes bornés.
  - Cohortes : prouvé.
  - Jugement avant : décision, monotonie et plus petit point fixe prouvés ; fixité générale ouverte ; soundness partielle.
  - Préservation, contenus, identités, concurrence, composition : ouverts, avec énoncés posés pour L5 et L9.


## Annexe A — définitions E48 à E384

Signature élaborée (`PrettyPrinter.ppSignature`, préfixe `Ern.ControlFlow.B3.` omis), module, ligne, lot.

| Id | Lot | Module:ligne | Signature |
|---|---|---|---|
| E48 | L1 | `Plan:27` | `AMode : Type` |
| E49 | L1 | `Plan:33` | `Route : Type` |
| E50 | L1 | `Plan:40` | `PElem : Type` |
| E51 | L1 | `Plan:49` | `POp : Type` |
| E52 | L1 | `Plan:84` | `Node : Type` |
| E53 | L1 | `Plan:91` | `Graph : Type` |
| E54 | L1 | `Plan:95` | `Contract : Type` |
| E55 | L1 | `Plan:113` | `Route.ren (σa : Nat → Nat) : Route → Route` |
| E56 | L1 | `Plan:118` | `PElem.ren (σa σp : Nat → Nat) (e : PElem) : PElem` |
| E57 | L1 | `Plan:122` | `POp.ren (σa σp : Nat → Nat) : POp → POp` |
| E58 | L1 | `Plan:140` | `Graph.ren (σa σp : Nat → Nat) (G : Graph) : Graph` |
| E59 | L1 | `Plan:144` | `Contract.ren (σa σp : Nat → Nat) (Γ : Contract) : Contract` |
| E60 | L1 | `Plan:150` | `POp.newA : POp → List Nat` |
| E61 | L1 | `Plan:157` | `POp.newP : POp → List Nat` |
| E62 | L1 | `Plan:163` | `Graph.sitesA (G : Graph) : List Nat` |
| E63 | L1 | `Plan:167` | `Graph.sitesP (G : Graph) : List Nat` |
| E64 | L1 | `Plan:170` | `idxIn (l : List Nat) (x : Nat) : Nat` |
| E65 | L1 | `Plan:173` | `Route.roles : Route → List Nat` |
| E66 | L1 | `Plan:178` | `POp.refA : POp → List Nat` |
| E67 | L1 | `Plan:189` | `POp.refP : POp → List Nat` |
| E68 | L1 | `Plan:199` | `Contract.refP (Γ : Contract) : List Nat` |
| E69 | L1 | `Plan:202` | `Contract.refA (Γ : Contract) : List Nat` |
| E70 | L1 | `Plan:206` | `shapeOK (ls : List PElem) : Bool` |
| E71 | L1 | `Plan:216` | `POp.sitesOK : POp → Bool` |
| E72 | L1 | `Plan:223` | `Formed (G : Graph) (Γ : Contract) : Bool` |
| E73 | L1 | `Plan:237` | `Graph.canon (G : Graph) : Graph` |
| E74 | L1 | `Plan:241` | `Contract.canon (G : Graph) (Γ : Contract) : Contract` |
| E75 | L1 | `Flow:27` | `modAt {α : Type} (l : List α) (i : Nat) (f : α → α) : List α` |
| E76 | L1 | `Flow:31` | `at! {α : Type} (l : List α) (i : Nat) (d : α) : α` |
| E77 | L1 | `Flow:36` | `PInfo : Type` |
| E78 | L1 | `Flow:46` | `AInfo : Type` |
| E79 | L1 | `Flow:56` | `POp.pinfos (i : Nat) : POp → List PInfo` |
| E80 | L1 | `Flow:62` | `POp.ainfos (i : Nat) : POp → List AInfo` |
| E81 | L1 | `Flow:69` | `Graph.pinfo (G : Graph) : List PInfo` |
| E82 | L1 | `Flow:73` | `Graph.ainfo (G : Graph) : List AInfo` |
| E83 | L1 | `Flow:77` | `Stat : Type` |
| E84 | L1 | `Flow:84` | `Graph.stat (G : Graph) : Stat` |
| E85 | L1 | `Flow:91` | `Stat.parent (S : Stat) (p : Nat) : Option Nat` |
| E86 | L1 | `Flow:94` | `Stat.kids (S : Stat) (p : Nat) : List Nat` |
| E87 | L1 | `Flow:97` | `Stat.under (S : Stat) : Nat → Nat → Nat → Bool` |
| E88 | L1 | `Flow:104` | `Stat.partOf (S : Stat) (q p : Nat) : Bool` |
| E89 | L1 | `Flow:107` | `Stat.subtree (S : Stat) (p : Nat) : List Nat` |
| E90 | L1 | `Flow:110` | `Stat.leaves (S : Stat) (p : Nat) : List Nat` |
| E91 | L1 | `Flow:113` | `Stat.rootPF (S : Stat) : Nat → Nat → Nat` |
| E92 | L1 | `Flow:120` | `Stat.rootP (S : Stat) (p : Nat) : Nat` |
| E93 | L1 | `Flow:123` | `Stat.rootA (S : Stat) (p : Nat) : Option Nat` |
| E94 | L1 | `Flow:126` | `Stat.ownerOf (S : Stat) (u : Nat) : Option Nat` |
| E95 | L1 | `Flow:129` | `Stat.ownedF (S : Stat) : Nat → Nat → List Nat` |
| E96 | L1 | `Flow:138` | `Stat.owned (S : Stat) (p : Nat) : List Nat` |
| E97 | L1 | `Flow:141` | `Stat.freed (S : Stat) (p : Nat) : List Nat` |
| E98 | L1 | `Flow:144` | `Stat.orig (S : Stat) (a : Nat) : Option Nat` |
| E99 | L1 | `Flow:147` | `Stat.isRoot (S : Stat) (a : Nat) : Bool` |
| E100 | L1 | `Flow:150` | `Stat.fp (S : Stat) (a : Nat) : List Nat` |
| E101 | L1 | `Flow:156` | `Stat.chainF (S : Stat) : Nat → Nat → List Nat` |
| E102 | L1 | `Flow:164` | `Stat.chain (S : Stat) (a : Nat) : List Nat` |
| E103 | L1 | `Flow:167` | `Stat.nodeA (S : Stat) (a : Nat) : Nat` |
| E104 | L1 | `Flow:170` | `Stat.nodeP (S : Stat) (p : Nat) : Nat` |
| E105 | L1 | `Flow:173` | `Stat.provider (S : Stat) (p : Nat) : Route → Option Nat` |
| E106 | L1 | `Flow:179` | `Stat.corrF (S : Stat) : Nat → Nat → Nat → Nat → Option Nat` |
| E107 | L1 | `Flow:189` | `Stat.corr (S : Stat) (src dst r : Nat) : Nat` |
| E108 | L1 | `Flow:196` | `HF : Type` |
| E109 | L1 | `Flow:206` | `PF : Type` |
| E110 | L1 | `Flow:214` | `HF.join (x y : HF) : HF` |
| E111 | L1 | `Flow:217` | `PF.join (x y : PF) : PF` |
| E112 | L1 | `Flow:220` | `FS : Type` |
| E113 | L1 | `Flow:228` | `union (l m : List Nat) : List Nat` |
| E114 | L1 | `Flow:231` | `FS.join (F G : FS) : FS` |
| E115 | L1 | `Flow:235` | `ojoin : Option FS → Option FS → Option FS` |
| E116 | L1 | `Flow:241` | `FS.init (S : Stat) : FS` |
| E117 | L1 | `Flow:245` | `FS.heldIn (F : FS) (ps : List Nat) : List Nat` |
| E118 | L1 | `Flow:253` | `FS.endA (F : FS) (xs : List Nat) : FS` |
| E119 | L1 | `Flow:259` | `FS.endP (F : FS) (ps : List Nat) : FS` |
| E120 | L1 | `Flow:269` | `flowStep (S : Stat) (op : POp) (F : FS) : FS` |
| E121 | L1 | `Flow:307` | `outF (S : Stat) (G : Graph) (n : Nat) (F : Option FS) : Option FS` |
| E122 | L1 | `Flow:311` | `flowRound (S : Stat) (G : Graph) (In : List (Option FS)) : List (Option FS)` |
| E123 | L1 | `Flow:319` | `iterFix {α : Type} [DecidableEq α] (f : α → α) : Nat → α → α` |
| E124 | L1 | `Flow:324` | `flowBound (S : Stat) (G : Graph) : Nat` |
| E125 | L1 | `Flow:329` | `flowIn (G : Graph) : List (Option FS)` |
| E126 | L1 | `Alpha:143` | `InjOn (σ : Nat → Nat) (l : List Nat) : Prop` |
| E127 | L1 | `Alpha:146` | `RefsIn (G : Graph) : Prop` |
| E128 | L1 | `Alpha:270` | `backTo (G : Graph) : Except FErr Graph → Except FErr Graph` |
| E129 | L2 | `Live:28` | `BS : Type` |
| E130 | L2 | `Live:31` | `BS.none (n : Nat) : BS` |
| E131 | L2 | `Live:34` | `BS.ofList (n : Nat) (xs : List Nat) : BS` |
| E132 | L2 | `Live:37` | `BS.mem (s : BS) (i : Nat) : Bool` |
| E133 | L2 | `Live:40` | `BS.or : BS → BS → BS` |
| E134 | L2 | `Live:46` | `BS.diff : BS → BS → BS` |
| E135 | L2 | `Live:52` | `BS.elems (s : BS) : List Nat` |
| E136 | L2 | `Live:55` | `closeStep (n : Nat) (sup : Nat → List Nat) (X : BS) : BS` |
| E137 | L2 | `Live:59` | `close (n : Nat) (sup : Nat → List Nat) (X : BS) : BS` |
| E138 | L2 | `Live:63` | `SuspPolicy : Type` |
| E139 | L2 | `Live:73` | `UCls : Type` |
| E140 | L2 | `Live:81` | `Ctx : Type` |
| E141 | L2 | `Live:93` | `Ctx.nU (C : Ctx) : Nat` |
| E142 | L2 | `Live:96` | `Ctx.pu (C : Ctx) (q : Nat) : Nat` |
| E143 | L2 | `Live:99` | `Ctx.node (C : Ctx) (n : Nat) : Node` |
| E144 | L2 | `Live:102` | `Ctx.fin (C : Ctx) (n : Nat) : Option FS` |
| E145 | L2 | `Live:105` | `Ctx.fout (C : Ctx) (n : Nat) : Option FS` |
| E146 | L2 | `Live:108` | `Ctx.indepW (C : Ctx) (q : Nat) : Option Route` |
| E147 | L2 | `Live:111` | `Ctx.indepOf (C : Ctx) (p : Nat) : Option Nat` |
| E148 | L2 | `Live:115` | `Ctx.clsA (C : Ctx) (F : FS) (x : Nat) : UCls` |
| E149 | L2 | `Live:130` | `Ctx.cls (C : Ctx) (F : FS) (u : Nat) : UCls` |
| E150 | L2 | `Live:135` | `Ctx.present (C : Ctx) (F : FS) (u : Nat) : Bool` |
| E151 | L2 | `Live:144` | `Ctx.provU (C : Ctx) (p : Nat) (w : Route) : List Nat` |
| E152 | L2 | `Live:147` | `Ctx.valueU (C : Ctx) (ls : List Nat) : List Nat` |
| E153 | L2 | `Live:152` | `Ctx.heldU (C : Ctx) (F : FS) (p : Nat) : List Nat` |
| E154 | L2 | `Live:155` | `Ctx.usesOp (C : Ctx) (F : FS) : POp → List Nat` |
| E155 | L2 | `Live:175` | `Ctx.defsOp (C : Ctx) (op : POp) : List Nat` |
| E156 | L2 | `Live:178` | `Ctx.killsOp (C : Ctx) (F : FS) : POp → List Nat` |
| E157 | L2 | `Live:192` | `Ctx.persistF (C : Ctx) (F : FS) : List Nat` |
| E158 | L2 | `Live:200` | `Ctx.uses (C : Ctx) (n : Nat) : List Nat` |
| E159 | L2 | `Live:206` | `Ctx.defs (C : Ctx) (n : Nat) : List Nat` |
| E160 | L2 | `Live:209` | `Ctx.kills (C : Ctx) (n : Nat) : List Nat` |
| E161 | L2 | `Live:215` | `Ctx.persist (C : Ctx) (n : Nat) : List Nat` |
| E162 | L2 | `Live:221` | `Ctx.suspends (C : Ctx) (F : FS) (c x : Nat) : Bool` |
| E163 | L2 | `Live:232` | `Ctx.witnessChain (C : Ctx) (q : Nat) (w : Route) : List Nat` |
| E164 | L2 | `Live:237` | `Ctx.supStatic (C : Ctx) (F : FS) (u : Nat) : List Nat` |
| E165 | L2 | `Live:264` | `STab : Type` |
| E166 | L2 | `Live:274` | `Ctx.stab (C : Ctx) (F : FS) : STab` |
| E167 | L2 | `Live:281` | `NT : Type` |
| E168 | L2 | `Live:296` | `Ctx.edges (C : Ctx) (n : Nat) : List (Option Nat)` |
| E169 | L2 | `Live:303` | `Ctx.nt (C : Ctx) (n : Nat) : NT` |
| E170 | L2 | `Live:311` | `Ctx.tab (C : Ctx) : List NT` |
| E171 | L2 | `Live:316` | `NT.empty : NT` |
| E172 | L2 | `Live:319` | `STab.sup (pol : SuspPolicy) (T : STab) (Sp : List BS) (u : Nat) : List Nat` |
| E173 | L2 | `Live:327` | `Eqs : Type` |
| E174 | L2 | `Live:338` | `Eqs.nd (E : Eqs) (n : Nat) : NT` |
| E175 | L2 | `Live:341` | `Eqs.closeT (E : Eqs) (T : STab) (Sp : List BS) (X : BS) : BS` |
| E176 | L2 | `Live:344` | `Eqs.edgeL (E : Eqs) (Lv Sp : List BS) (n : Nat) : Option Nat → BS` |
| E177 | L2 | `Live:351` | `Eqs.outL (E : Eqs) (Lv Sp : List BS) (n : Nat) : BS` |
| E178 | L2 | `Live:355` | `Eqs.liveIn (E : Eqs) (Lv Sp : List BS) (n : Nat) : BS` |
| E179 | L2 | `Live:362` | `Eqs.suspNew (E : Eqs) (Lv Sp : List BS) (c : Nat) : BS` |
| E180 | L2 | `Live:373` | `Eqs.round (E : Eqs) (st : List BS × List BS) : List BS × List BS` |
| E181 | L2 | `Live:379` | `Eqs.bot (E : Eqs) : List BS × List BS` |
| E182 | L2 | `Live:383` | `Eqs.bound (E : Eqs) : Nat` |
| E183 | L2 | `Live:387` | `Eqs.solve (E : Eqs) : List BS × List BS` |
| E184 | L2 | `Live:393` | `Ctx.eqs (C : Ctx) : Eqs` |
| E185 | L2 | `Designate:23` | `URole : Type` |
| E186 | L2 | `Designate:29` | `FErr : Type` |
| E187 | L2 | `Designate:50` | `URole.ren (σa σp : Nat → Nat) : URole → URole` |
| E188 | L2 | `Designate:55` | `FErr.ren (σa σp : Nat → Nat) : FErr → FErr` |
| E189 | L2 | `Designate:64` | `Res : Type` |
| E190 | L2 | `Designate:70` | `Ctx.res (C : Ctx) : Res` |
| E191 | L2 | `Designate:79` | `Ctx.role (C : Ctx) (u : Nat) : URole` |
| E192 | L2 | `Designate:82` | `Ctx.lE (R : Res) (n k : Nat) : BS` |
| E193 | L2 | `Designate:85` | `Ctx.outN (R : Res) (n : Nat) : BS` |
| E194 | L2 | `Designate:88` | `Ctx.indivDecl (C : Ctx) (u : Nat) : Bool` |
| E195 | L2 | `Designate:93` | `Ctx.ending (C : Ctx) (R : Res) (n k : Nat) : List Nat` |
| E196 | L2 | `Designate:102` | `Ctx.cohort (C : Ctx) (R : Res) (n k : Nat) : List Nat` |
| E197 | L2 | `Designate:109` | `Ctx.unresolvedEnd (C : Ctx) (R : Res) (n k : Nat) : List Nat` |
| E198 | L2 | `Designate:118` | `Ctx.request (C : Ctx) (u : Nat) : POp` |
| E199 | L2 | `Designate:124` | `Ctx.reachFrom (C : Ctx) (R : Res) (n a : Nat) : BS` |
| E200 | L2 | `Designate:127` | `Ctx.prec (cl : List (Nat × BS)) (a b : Nat) : Bool` |
| E201 | L2 | `Designate:135` | `Ctx.rank (C : Ctx) (u : Nat) : Nat × Nat` |
| E202 | L2 | `Designate:140` | `Ctx.rankGt (C : Ctx) (u v : Nat) : Bool` |
| E203 | L2 | `Designate:146` | `Ctx.maxRank (C : Ctx) : List Nat → Option Nat` |
| E204 | L2 | `Designate:153` | `Ctx.orderF (C : Ctx) (cl : List (Nat × BS)) : Nat → List Nat → List Nat → Except (List Nat) (List Nat)` |
| E205 | L2 | `Designate:164` | `Ctx.order (C : Ctx) (R : Res) (n k : Nat) : Except (List Nat) (List Nat)` |
| E206 | L2 | `Designate:169` | `Ctx.roles (C : Ctx) (us : List Nat) : List URole` |
| E207 | L2 | `Designate:173` | `Ctx.badUse (C : Ctx) (n : Nat) : List Nat × List Nat` |
| E208 | L2 | `Designate:186` | `Ctx.badRoute (C : Ctx) (n : Nat) : Bool` |
| E209 | L2 | `Designate:194` | `Ctx.useErr (C : Ctx) (n : Nat) : Option FErr` |
| E210 | L2 | `Designate:202` | `Ctx.nodeErr (C : Ctx) (R : Res) (n : Nat) : Option FErr` |
| E211 | L2 | `Designate:213` | `Ctx.edgeErr (C : Ctx) (R : Res) (n k : Nat) : Option FErr` |
| E212 | L2 | `Designate:224` | `Ctx.reach (C : Ctx) : List Nat` |
| E213 | L2 | `Designate:227` | `Ctx.check (C : Ctx) (R : Res) : Option FErr` |
| E214 | L2 | `Designate:234` | `Ctx.plan (C : Ctx) (R : Res) : List (Nat × Nat × List POp)` |
| E215 | L2 | `Designate:243` | `insertChain (G : Graph) (n k : Nat) (ops : List POp) : Graph` |
| E216 | L2 | `Designate:255` | `insertEnds (G : Graph) (cs : List (Nat × Nat × List POp)) : Graph` |
| E217 | L2 | `Designate:259` | `Graph.ctx (G : Graph) (Γ : Contract) (pol : SuspPolicy) : Ctx` |
| E218 | L2 | `Designate:263` | `designateC (G : Graph) (Γ : Contract) (pol : SuspPolicy) : Except FErr Graph` |
| E219 | L2 | `Designate:271` | `designateP (pol : SuspPolicy) (G : Graph) (Γ : Contract) : Except FErr Graph` |
| E220 | L2 | `Designate:282` | `designate (G : Graph) (Γ : Contract) : Except FErr Graph` |
| E221 | L2 | `Designate:285` | `Graph.lineF (G : Graph) : Nat → Nat → List POp` |
| E222 | L2 | `Designate:295` | `Graph.line (G : Graph) : List POp` |
| E223 | L2 | `Designate:298` | `Graph.ofLine (ops : List POp) : Graph` |
| E224 | L2 | `Props:22` | `BS.le (s t : BS) : Prop` |
| E225 | L2 | `Props:121` | `SupLe (sup sup' : Nat → List Nat) : Prop` |
| E226 | L2 | `Props:178` | `LLe (l l' : List BS) : Prop` |
| E227 | L2 | `Props:181` | `SLe (a b : List BS × List BS) : Prop` |
| E228 | L2 | `Props:306` | `Eqs.Shaped (E : Eqs) (st : List BS × List BS) : Prop` |
| E229 | L2 | `Props:312` | `Eqs.WF (E : Eqs) : Prop` |
| E230 | L2 | `Props:364` | `BS.count (s : BS) : Nat` |
| E231 | L2 | `Props:367` | `LCount (l : List BS) : Nat` |
| E232 | L1–L3 témoin | `Render:24` | `Graph.walkF (G : Graph) : Nat → List Nat → Nat → List Nat` |
| E233 | L1–L3 témoin | `Render:37` | `Bind : Type` |
| E234 | L1–L3 témoin | `Render:45` | `Bind.init : Bind` |
| E235 | L1–L3 témoin | `Render:48` | `upd (f : Nat → Nat) (x v : Nat) : Nat → Nat` |
| E236 | L1–L3 témoin | `Render:51` | `Bind.shape (B : Bind) (ls : List PElem) : Bind` |
| E237 | L1–L3 témoin | `Render:60` | `Bind.local (B : Bind) (ls : List PElem) : Ern.MemoryModel.Access.LocalShape` |
| E238 | L1–L3 témoin | `Render:64` | `AMode.toMode : AMode → Ern.MemoryModel.Access.Mode` |
| E239 | L1–L3 témoin | `Render:69` | `renderOp (B : Bind) : POp → Option Ern.MemoryModel.Access.KernelOp × Bind` |
| E240 | L1–L3 témoin | `Render:87` | `renderOps : Bind → List POp → List Ern.MemoryModel.Access.KernelOp` |
| E241 | L1–L3 témoin | `Render:92` | `renderPath (G : Graph) (f : Nat) (cs : List Nat) : List Ern.MemoryModel.Access.KernelOp` |
| E242 | L3 témoin | `AnnexWitnesses:25` | `Annex.toOp : Ern.MemoryModel.Access.KernelOp → Ern.Corpus.Op` |
| E243 | L3 témoin | `AnnexWitnesses:44` | `Annex.ok (os : List Ern.Corpus.Op) : Bool` |
| E244 | L3 témoin | `AnnexWitnesses:47` | `Annex.rl (p r : Nat) : PElem` |
| E245 | L3 témoin | `AnnexWitnesses:50` | `Annex.pp (p q : Nat) : PElem` |
| E246 | L3 témoin | `AnnexWitnesses:53` | `Annex.derived (ops : List POp) : List Nat` |
| E247 | L3 témoin | `AnnexWitnesses:59` | `Annex.aliases (ops : List POp) : Contract` |
| E248 | L3 témoin | `AnnexWitnesses:63` | `Annex.designatedP (pol : SuspPolicy) (ops : List POp) : Except FErr (List Ern.Corpus.Op)` |
| E249 | L3 témoin | `AnnexWitnesses:67` | `Annex.designated (ops : List POp) : Except FErr (List Ern.Corpus.Op)` |
| E250 | L3 témoin | `AnnexWitnesses:72` | `Annex.f2 : List POp` |
| E251 | L3 témoin | `AnnexWitnesses:75` | `Annex.b2 : List POp` |
| E252 | L3 témoin | `AnnexWitnesses:78` | `Annex.b3 : List POp` |
| E253 | L3 témoin | `AnnexWitnesses:81` | `Annex.k2 : List Ern.Corpus.Op` |
| E254 | L3 témoin | `AnnexWitnesses:84` | `Annex.k3 : List Ern.Corpus.Op` |
| E255 | L3 témoin | `AnnexWitnesses:87` | `Annex.cyP : List POp` |
| E256 | L3 témoin | `AnnexWitnesses:93` | `Annex.cyK : List Ern.Corpus.Op` |
| E257 | L3 témoin | `AnnexWitnesses:211` | `Annex.xferP : List POp` |
| E258 | L3 témoin | `AnnexWitnesses:216` | `Annex.xferK : List Ern.Corpus.Op` |
| E259 | L3 témoin | `AnnexWitnesses:244` | `Annex.c2 (m : AMode) : List POp` |
| E260 | L3 témoin | `AnnexWitnesses:248` | `Annex.c2K (m : Ern.MemoryModel.Access.Mode) : List Ern.Corpus.Op` |
| E261 | L3 témoin | `AnnexWitnesses:288` | `Annex.c2twin : List POp` |
| E262 | L1–L3 témoin | `GraphWitnesses:20` | `Graphs.nd (op : POp) (s : List Nat) : Node` |
| E263 | L1–L3 témoin | `GraphWitnesses:23` | `Graphs.pathOf (G : Graph) (Γ : Contract) (cs : List Nat) : Except FErr (List Ern.Corpus.Op)` |
| E264 | L1–L3 témoin | `GraphWitnesses:27` | `Graphs.al (G : Graph) : Contract` |
| E265 | L1–L3 témoin | `GraphWitnesses:32` | `Graphs.branch : Graph` |
| E266 | L1–L3 témoin | `GraphWitnesses:50` | `Graphs.loop : Graph` |
| E267 | L1–L3 témoin | `GraphWitnesses:66` | `Graphs.oneArm : Graph` |
| E268 | L1–L3 témoin | `GraphWitnesses:79` | `Graphs.indep : List POp` |
| E269 | L1–L3 témoin | `GraphWitnesses:84` | `Graphs.indepΓ : Contract` |
| E270 | L1–L3 témoin | `GraphWitnesses:100` | `Graphs.owning : List POp` |
| E271 | L1–L3 témoin | `GraphWitnesses:109` | `Graphs.fcS : List POp` |
| E272 | L1–L3 témoin | `GraphWitnesses:126` | `Graphs.b4 : List POp` |
| E273 | L1–L3 témoin | `GraphWitnesses:129` | `Graphs.k4 : List Ern.Corpus.Op` |
| E274 | L3 témoin | `KernelWitnesses:22` | `W.ok (os : List Ern.Corpus.Op) : Bool` |
| E275 | L3 témoin | `KernelWitnesses:25` | `W.allRej (os cands : List Ern.Corpus.Op) : Bool` |
| E276 | L3 témoin | `KernelWitnesses:28` | `W.u2 : List Ern.Corpus.Op` |
| E277 | L3 témoin | `KernelWitnesses:31` | `W.u3 : List Ern.Corpus.Op` |
| E278 | L3 témoin | `KernelWitnesses:34` | `W.ordO : List Ern.Corpus.Op` |
| E279 | L3 témoin | `KernelWitnesses:37` | `W.ordM : List Ern.Corpus.Op` |
| E280 | L3 témoin | `KernelWitnesses:40` | `W.aliM : List Ern.Corpus.Op` |
| E281 | L3 témoin | `KernelWitnesses:52` | `W.sel : List Ern.Corpus.Op` |
| E282 | L3 témoin | `KernelWitnesses:62` | `W.P : List Ern.Corpus.Op` |
| E283 | L3 témoin | `KernelWitnesses:98` | `W.V1 : List Ern.Corpus.Op` |
| E284 | L3 témoin | `KernelWitnesses:102` | `W.V2 : List Ern.Corpus.Op` |
| E285 | L3 témoin | `KernelWitnesses:106` | `W.others (q : Nat) : List Ern.Corpus.Op` |
| E286 | L3 témoin | `KernelWitnesses:129` | `W.k5 : List Ern.Corpus.Op` |
| E287 | L3 témoin | `KernelWitnesses:149` | `W.fcP : List Ern.Corpus.Op` |
| E288 | L3 témoin | `KernelWitnesses:160` | `W.F3 : List Ern.Corpus.Op` |
| E289 | L3 témoin | `KernelWitnesses:192` | `V.fk5 : List Ern.Corpus.Op` |
| E290 | L3 témoin | `KernelWitnesses:235` | `V.heldBy (m : Ern.MemoryModel.Access.Mode) : List Ern.Corpus.Op` |
| E291 | L1–L3 témoin | `InstanceWitnesses:22` | `Instances.sel : List POp` |
| E292 | L1–L3 témoin | `InstanceWitnesses:25` | `Instances.k5 : List POp` |
| E293 | L1–L3 témoin | `InstanceWitnesses:29` | `Instances.Flow0Fixed (G : Graph) : Bool` |
| E294 | L1–L3 témoin | `InstanceWitnesses:43` | `Instances.sh : Nat → Nat` |
| E295 | L4 | `Judge:31` | `aAbsent : Nat` |
| E296 | L4 | `Judge:33` | `aActive : Nat` |
| E297 | L4 | `Judge:35` | `aInactive : Nat` |
| E298 | L4 | `Judge:38` | `pAbsent : Nat` |
| E299 | L4 | `Judge:40` | `pUninit : Nat` |
| E300 | L4 | `Judge:42` | `pInit : Nat` |
| E301 | L4 | `Judge:44` | `pMoved : Nat` |
| E302 | L4 | `Judge:46` | `pDead : Nat` |
| E303 | L4 | `Judge:49` | `ps (w : Nat) (vs : List Nat) : BS` |
| E304 | L4 | `Judge:52` | `JS : Type` |
| E305 | L4 | `Judge:56` | `cA (r : Nat) : Nat` |
| E306 | L4 | `Judge:59` | `cP (nA q : Nat) : Nat` |
| E307 | L4 | `Judge:62` | `JS.init (S : Stat) : JS` |
| E308 | L4 | `Judge:66` | `JS.join : JS → JS → JS` |
| E309 | L4 | `Judge:72` | `jjoin : Option JS → Option JS → Option JS` |
| E310 | L4 | `Judge:78` | `pad (X : JS) (i : Nat) : JS` |
| E311 | L4 | `Judge:81` | `setC (X : JS) (i : Nat) (c : BS) : JS` |
| E312 | L4 | `Judge:84` | `orC (X : JS) (i : Nat) (c : BS) : JS` |
| E313 | L4 | `Judge:89` | `Graph.modeOf (G : Graph) (a : Nat) : AMode` |
| E314 | L4 | `Judge:95` | `JCtx : Type` |
| E315 | L4 | `Judge:105` | `JCtx.op (J : JCtx) (n : Nat) : POp` |
| E316 | L4 | `Judge:108` | `JCtx.fin (J : JCtx) (n : Nat) : Option FS` |
| E317 | L4 | `Judge:111` | `JCtx.mayHeldIn (F : FS) (ps : List Nat) : List Nat` |
| E318 | L4 | `Judge:119` | `JCtx.endUseA (J : JCtx) (F : FS) (p : Nat) : List Nat × List Nat` |
| E319 | L4 | `Judge:124` | `JCtx.freeA (J : JCtx) (F : FS) (p : Nat) : List Nat × List Nat` |
| E320 | L4 | `Judge:130` | `JCtx.endAs (X : JS) (xs ys : List Nat) : JS` |
| E321 | L4 | `Judge:135` | `JCtx.setPs (J : JCtx) (X : JS) (qs : List Nat) (v : Nat) : JS` |
| E322 | L4 | `Judge:139` | `JCtx.jstep (J : JCtx) (n : Nat) (F : FS) (X : JS) : JS` |
| E323 | L4 | `Judge:168` | `JCtx.Need : Type` |
| E324 | L4 | `Judge:171` | `JCtx.nAct (r : Nat) : JCtx.Need` |
| E325 | L4 | `Judge:174` | `JCtx.nInact (r : Nat) : JCtx.Need` |
| E326 | L4 | `Judge:177` | `JCtx.nUsable (nA q : Nat) : JCtx.Need` |
| E327 | L4 | `Judge:180` | `JCtx.nInit (nA q : Nat) : JCtx.Need` |
| E328 | L4 | `Judge:183` | `JCtx.nNotInit (nA q : Nat) : JCtx.Need` |
| E329 | L4 | `Judge:186` | `JCtx.desc (J : JCtx) (r : Nat) : List Nat` |
| E330 | L4 | `Judge:189` | `JCtx.effNeed (J : JCtx) (r l : Nat) (m : AMode) : Option (List JCtx.Need)` |
| E331 | L4 | `Judge:199` | `JCtx.allN : List (Option (List JCtx.Need)) → Option (List JCtx.Need)` |
| E332 | L4 | `Judge:206` | `JCtx.exerN (J : JCtx) (F : FS) : Nat → Nat → AMode → Option (List JCtx.Need)` |
| E333 | L4 | `Judge:223` | `JCtx.rightN (J : JCtx) (F : FS) (q : Nat) (w : Route) : Option (List JCtx.Need)` |
| E334 | L4 | `Judge:231` | `JCtx.exer (J : JCtx) (F : FS) (r : Nat) (m : AMode) : Option (List JCtx.Need)` |
| E335 | L4 | `Judge:234` | `JCtx.needOp (J : JCtx) (F : FS) (n : Nat) : Option (List JCtx.Need)` |
| E336 | L4 | `Judge:298` | `JCtx.sat (X : JS) (nd : JCtx.Need) : Bool` |
| E337 | L4 | `Judge:301` | `JCtx.okAt (J : JCtx) (n : Nat) (X : JS) : Bool` |
| E338 | L4 | `Judge:312` | `JCtx.outJ (J : JCtx) (n : Nat) (X : Option JS) : Option JS` |
| E339 | L4 | `Judge:318` | `JCtx.roundJ (J : JCtx) (A : List (Option JS)) : List (Option JS)` |
| E340 | L4 | `Judge:326` | `JCtx.boundJ (J : JCtx) : Nat` |
| E341 | L4 | `Judge:329` | `JCtx.solveJ (J : JCtx) : List (Option JS)` |
| E342 | L4 | `Judge:332` | `JCtx.failing (J : JCtx) : List Nat` |
| E343 | L4 | `Judge:340` | `Graph.jctx (G : Graph) : JCtx` |
| E344 | L4 | `Judge:343` | `judgeC (G : Graph) : Bool` |
| E345 | L4 | `Judge:347` | `judge (G : Graph) (Γ : Contract) : Bool` |
| E346 | L4 | `JudgeProps:24` | `JLe (X Y : JS) : Prop` |
| E347 | L4 | `JudgeProps:27` | `OLe : Option JS → Option JS → Prop` |
| E348 | L4 | `JudgeProps:33` | `ALe (A B : List (Option JS)) : Prop` |
| E349 | L4 | `JudgeProps:255` | `JCtx.Judged (J : JCtx) : Prop` |
| E350 | L4 | `JudgeProps:300` | `fixOK (G : Graph) (Γ : Contract) : Bool` |
| E351 | L4 témoin | `JudgeWitnesses:20` | `JudgeW.none0 : Contract` |
| E352 | L4 témoin | `JudgeWitnesses:24` | `JudgeW.initOne : Graph` |
| E353 | L4 témoin | `JudgeWitnesses:27` | `JudgeW.initBoth : Graph` |
| E354 | L4 témoin | `JudgeWitnesses:30` | `JudgeW.twoTests : Graph` |
| E355 | L4 témoin | `JudgeWitnesses:33` | `JudgeW.inBranch : Graph` |
| E356 | L4 témoin | `JudgeWitnesses:36` | `JudgeW.movedRead : Graph` |
| E357 | L4 témoin | `JudgeWitnesses:39` | `JudgeW.reinit : Graph` |
| E358 | L4 témoin | `JudgeWitnesses:42` | `JudgeW.relOne : Graph` |
| E359 | L4 témoin | `JudgeWitnesses:45` | `JudgeW.relBoth : Graph` |
| E360 | L4 témoin | `JudgeWitnesses:48` | `JudgeW.routes (w : Route) : Graph` |
| E361 | L4 témoin | `JudgeWitnesses:111` | `JudgeW.judgeL (ops : List POp) : Bool` |
| E362 | L5 | `Sound:29` | `RoleMap : Type` |
| E363 | L5 | `Sound:35` | `codeI : Ern.MemoryModel.Access.InitSt → Nat` |
| E364 | L5 | `Sound:41` | `GammaA (X : JS) (s : Ern.MemoryModel.Access.S3) (ρ : RoleMap) (r : Nat) : Prop` |
| E365 | L5 | `Sound:51` | `GammaP (nA : Nat) (X : JS) (s : Ern.MemoryModel.Access.S3) (ρ : RoleMap) (q : Nat) : Prop` |
| E366 | L5 | `Sound:58` | `Gamma (nA nP : Nat) (X : JS) (s : Ern.MemoryModel.Access.S3) (ρ : RoleMap) : Prop` |
| E367 | L5 | `Sound:131` | `AgreeA (J : JCtx) (F : FS) (s : Ern.MemoryModel.Access.S3) (ρ : RoleMap) (r : Nat) : Prop` |
| E368 | L5 | `Sound:230` | `RoleMap.InjA (ρ : RoleMap) (nA : Nat) : Prop` |
| E369 | L5 | `Sound:233` | `RoleMap.InjP (ρ : RoleMap) (nP : Nat) : Prop` |
| E370 | L5 témoin | `SoundWitnesses:28` | `SoundW.bindAfter : Bind → List POp → Bind` |
| E371 | L5 témoin | `SoundWitnesses:33` | `SoundW.stAt (ops : List POp) : Option Ern.MemoryModel.Access.S3` |
| E372 | L5 témoin | `SoundWitnesses:37` | `SoundW.gammaAt (sh : Nat) (G : Graph) (Γ : Contract) (k : Nat) : Bool` |
| E373 | L5 témoin | `SoundWitnesses:58` | `SoundW.pathLen (G : Graph) (Γ : Contract) : Nat` |
| E374 | L5 témoin | `SoundWitnesses:64` | `SoundW.allGamma (G : Graph) (Γ : Contract) : Bool` |
| E375 | L5 témoin | `SoundWitnesses:67` | `SoundW.cyRead : List POp` |
| E376 | L5 témoin | `SoundWitnesses:70` | `SoundW.xfer : List POp` |
| E377 | L5/L9 | `Compose:28` | `KRun (k : Ern.MemoryModel.Access.K) : Ern.MemoryModel.Access.S3 → List Ern.MemoryModel.Access.KernelOp → Ern.MemoryModel.Access.S3 → Prop` |
| E378 | L5/L9 | `Compose:34` | `AgreeAll (J : JCtx) (F : FS) (s : Ern.MemoryModel.Access.S3) (ρ : RoleMap) : Prop` |
| E379 | L5/L9 | `Compose:38` | `TransferSound (k : Ern.MemoryModel.Access.K) : Prop` |
| E380 | L5/L9 | `Compose:51` | `ComposeB3 (k : Ern.MemoryModel.Access.K) : Prop` |
| E381 | L9 témoin | `ComposeWitnesses:93` | `ComposeW.zG : Graph` |
| E382 | L9 témoin | `ComposeWitnesses:96` | `ComposeW.zH : Graph` |
| E383 | L9 témoin | `ComposeWitnesses:101` | `ComposeW.zR : List Ern.MemoryModel.Access.KernelOp` |
| E384 | L9 témoin | `ComposeWitnesses:104` | `ComposeW.zRejects : Bool` |

## Annexe B — énoncés A194 à A423

Signature élaborée et `#print axioms` (méthode : `collectAxioms`). Les 263 autres théorèmes des modules B3 (auxiliaires : équations de `match`, etc.) ont aussi des axiomes ⊆ `{propext, Quot.sound}`.

| Id | Lot | Module:ligne | Énoncé | Axiomes |
|---|---|---|---|---|
| A194 | L1 | `Alpha:22` | `Route.ren_comp (σ τ : Nat → Nat) (w : Route) : Route.ren τ (Route.ren σ w) = Route.ren (τ ∘ σ) w` | [] |
| A195 | L1 | `Alpha:25` | `PElem.ren_comp (σa σp τa τp : Nat → Nat) (e : PElem) : PElem.ren τa τp (PElem.ren σa σp e) = PElem.ren (τa ∘ σa) (τp ∘ σp) e` | [propext] |
| A196 | L1 | `Alpha:30` | `POp.ren_comp (σa σp τa τp : Nat → Nat) (op : POp) : POp.ren τa τp (POp.ren σa σp op) = POp.ren (τa ∘ σa) (τp ∘ σp) op` | [propext, Quot.sound] |
| A197 | L1 | `Alpha:34` | `Route.ren_congr {σ τ : Nat → Nat} (w : Route) (h : ∀ (r : Nat), r ∈ w.roles → σ r = τ r) : Route.ren σ w = Route.ren τ w` | [propext] |
| A198 | L1 | `Alpha:40` | `PElem.ren_congr {σa σp τa τp : Nat → Nat} (e : PElem) (ha : ∀ (r : Nat), r ∈ e.root.toList → σa r = τa r) (hp : ∀ (q : Nat), q ∈ e.place :: e.parent.toList → σp q = τp q) : PElem.ren σa σp e = PElem.ren τa τp e` | [propext, Quot.sound] |
| A199 | L1 | `Alpha:50` | `POp.ren_congr {σa σp τa τp : Nat → Nat} (op : POp) (ha : ∀ (r : Nat), r ∈ op.refA → σa r = τa r) (hp : ∀ (q : Nat), q ∈ op.refP → σp q = τp q) : POp.ren σa σp op = POp.ren τa τp op` | [propext, Quot.sound] |
| A200 | L1 | `Alpha:114` | `POp.newA_ren (σa σp : Nat → Nat) (op : POp) : (POp.ren σa σp op).newA = List.map σa op.newA` | [propext, Quot.sound] |
| A201 | L1 | `Alpha:118` | `POp.newP_ren (σa σp : Nat → Nat) (op : POp) : (POp.ren σa σp op).newP = List.map σp op.newP` | [propext] |
| A202 | L1 | `Alpha:121` | `Graph.sitesA_ren (σa σp : Nat → Nat) (G : Graph) : (Graph.ren σa σp G).sitesA = List.map σa G.sitesA` | [propext, Quot.sound] |
| A203 | L1 | `Alpha:125` | `Graph.sitesP_ren (σa σp : Nat → Nat) (G : Graph) : (Graph.ren σa σp G).sitesP = List.map σp G.sitesP` | [propext, Quot.sound] |
| A204 | L1 | `Alpha:129` | `idxOf_map_of_inj (σ : Nat → Nat) (x : Nat) (l : List Nat) : (∀ (y : Nat), y ∈ l → σ y = σ x → y = x) → List.idxOf (σ x) (List.map σ l) = List.idxOf x l` | [propext, Quot.sound] |
| A205 | L1 | `Alpha:150` | `Graph.canon_ren (G : Graph) (σa σp : Nat → Nat) (hR : RefsIn G) (ha : InjOn σa G.sitesA) (hp : InjOn σp G.sitesP) : (Graph.ren σa σp G).canon = G.canon` | [propext, Quot.sound] |
| A206 | L1 | `Alpha:166` | `Route.roles_ren (σ : Nat → Nat) (w : Route) : (Route.ren σ w).roles = List.map σ w.roles` | [] |
| A207 | L1 | `Alpha:169` | `POp.refA_ren (σa σp : Nat → Nat) (op : POp) : (POp.ren σa σp op).refA = List.map σa op.refA` | [propext, Quot.sound] |
| A208 | L1 | `Alpha:173` | `POp.refP_ren (σa σp : Nat → Nat) (op : POp) : (POp.ren σa σp op).refP = List.map σp op.refP` | [propext, Quot.sound] |
| A209 | L1 | `Alpha:177` | `nodup_map_inj {σ : Nat → Nat} (hσ : Function.Injective σ) (l : List Nat) : (List.map σ l).Nodup ↔ l.Nodup` | [propext, Quot.sound] |
| A210 | L1 | `Alpha:182` | `mem_map_inj {σ : Nat → Nat} (hσ : Function.Injective σ) (l : List Nat) (x : Nat) : σ x ∈ List.map σ l ↔ x ∈ l` | [propext, Quot.sound] |
| A211 | L1 | `Alpha:187` | `contains_map_inj {σ : Nat → Nat} (hσ : Function.Injective σ) (l : List Nat) (x : Nat) : (List.map σ l).contains (σ x) = l.contains x` | [propext, Quot.sound] |
| A212 | L1 | `Alpha:192` | `all_mem_map_inj {σ : Nat → Nat} (hσ : Function.Injective σ) (l m : List Nat) : ((List.map σ l).all fun x => decide (x ∈ List.map σ m)) = l.all fun x => decide (x ∈ m)` | [propext, Quot.sound] |
| A213 | L1 | `Alpha:196` | `shapeOK_ren {σa σp : Nat → Nat} (hp : Function.Injective σp) (ls : List PElem) : shapeOK (List.map (PElem.ren σa σp) ls) = shapeOK ls` | [propext, Quot.sound] |
| A214 | L1 | `Alpha:216` | `POp.sitesOK_ren {σa σp : Nat → Nat} (hp : Function.Injective σp) (op : POp) : (POp.ren σa σp op).sitesOK = op.sitesOK` | [propext, Quot.sound] |
| A215 | L1 | `Alpha:221` | `Contract.refA_ren (σa σp : Nat → Nat) (Γ : Contract) : (Contract.ren σa σp Γ).refA = List.map σa Γ.refA` | [propext, Quot.sound] |
| A216 | L1 | `Alpha:225` | `Contract.refP_ren (σa σp : Nat → Nat) (Γ : Contract) : (Contract.ren σa σp Γ).refP = List.map σp Γ.refP` | [propext] |
| A217 | L1 | `Alpha:229` | `Formed_ren (G : Graph) (Γ : Contract) {σa σp : Nat → Nat} (ha : Function.Injective σa) (hp : Function.Injective σp) : Formed (Graph.ren σa σp G) (Contract.ren σa σp Γ) = Formed G Γ` | [propext, Quot.sound] |
| A218 | L1 | `Alpha:243` | `idxIn_map_comp {σ : Nat → Nat} (hσ : Function.Injective σ) (l : List Nat) : idxIn (List.map σ l) ∘ σ = idxIn l` | [propext, Quot.sound] |
| A219 | L1 | `Alpha:248` | `Graph.canon_ren_inj (G : Graph) {σa σp : Nat → Nat} (ha : Function.Injective σa) (hp : Function.Injective σp) : (Graph.ren σa σp G).canon = G.canon` | [propext, Quot.sound] |
| A220 | L1 | `Alpha:258` | `Contract.ren_comp (σa σp τa τp : Nat → Nat) (Γ : Contract) : Contract.ren τa τp (Contract.ren σa σp Γ) = Contract.ren (τa ∘ σa) (τp ∘ σp) Γ` | [propext, Quot.sound] |
| A221 | L1 | `Alpha:262` | `Contract.canon_ren_inj (G : Graph) (Γ : Contract) {σa σp : Nat → Nat} (ha : Function.Injective σa) (hp : Function.Injective σp) : Contract.canon (Graph.ren σa σp G) (Contract.ren σa σp Γ) = Contract.canon G Γ` | [propext, Quot.sound] |
| A222 | L1 | `Alpha:276` | `designateP_eq (pol : SuspPolicy) (G : Graph) (Γ : Contract) : designateP pol G Γ = if Formed G Γ = true then backTo G (designateC G.canon (Contract.canon G Γ) pol) else Except.error FErr.malformed` | [propext, Quot.sound] |
| A223 | L1 | `Alpha:285` | `designateP_ren (pol : SuspPolicy) (G : Graph) (Γ : Contract) {σa σp : Nat → Nat} (ha : Function.Injective σa) (hp : Function.Injective σp) : designateP pol (Graph.ren σa σp G) (Contract.ren σa σp Γ) = if Formed G Γ = true then backTo (Graph.ren σa σp G) (designateC G.canon (Contract.canon G Γ) pol) else Except.error FErr.malformed` | [propext, Quot.sound] |
| A224 | L2 | `Fix:19` | `iterFix_le {α : Type} [DecidableEq α] (le : α → α → Prop) (f : α → α) (trans : ∀ (x y z : α), le x y → le y z → le x z) (mono : ∀ (x y : α), le x y → le (f x) (f y)) (y : α) (hy : le (f y) y) (k : Nat) (x : α) : le x y → le (iterFix f k x) y` | [] |
| A225 | L2 | `Fix:32` | `iterFix_fixed {α : Type} [DecidableEq α] (f : α → α) (P : α → Prop) (μ : α → Nat) (B : Nat) (bound : ∀ (x : α), P x → μ x ≤ B) (pres : ∀ (x : α), P x → P (f x)) (raise : ∀ (x : α), P x → f x ≠ x → μ x < μ (f x)) (k : Nat) (x : α) : P x → B < k + μ x → f (iterFix f k x) = iterFix f k x` | [propext, Quot.sound] |
| A226 | L2 | `Props:25` | `BS.le_refl (s : BS) : s.le s` | [propext] |
| A227 | L2 | `Props:27` | `BS.le_trans {s t u : BS} (h1 : s.le t) (h2 : t.le u) : s.le u` | [propext] |
| A228 | L2 | `Props:30` | `BS.mem_nil (i : Nat) : BS.mem [] i = false` | [propext] |
| A229 | L2 | `Props:33` | `BS.mem_cons_zero (a : Bool) (s : BS) : BS.mem (a :: s) 0 = a` | [propext] |
| A230 | L2 | `Props:36` | `BS.mem_cons_succ (a : Bool) (s : BS) (i : Nat) : BS.mem (a :: s) (i + 1) = s.mem i` | [propext] |
| A231 | L2 | `Props:40` | `BS.mem_or (s t : BS) (i : Nat) : (s.or t).mem i = (s.mem i \|\| t.mem i)` | [propext] |
| A232 | L2 | `Props:48` | `BS.mem_diff (s t : BS) (i : Nat) : (s.diff t).mem i = (s.mem i && !t.mem i)` | [propext] |
| A233 | L2 | `Props:57` | `BS.length_or (s t : BS) : List.length (s.or t) = max (List.length s) (List.length t)` | [propext] |
| A234 | L2 | `Props:65` | `BS.length_diff (s t : BS) : List.length (s.diff t) = List.length s` | [propext] |
| A235 | L2 | `Props:73` | `BS.length_ofList (n : Nat) (xs : List Nat) : List.length (BS.ofList n xs) = n` | [propext, Quot.sound] |
| A236 | L2 | `Props:76` | `BS.mem_none (n i : Nat) : (BS.none n).mem i = false` | [propext] |
| A237 | L2 | `Props:80` | `BS.mem_ofList (n : Nat) (xs : List Nat) (i : Nat) : (BS.ofList n xs).mem i = (decide (i < n) && xs.contains i)` | [propext, Quot.sound] |
| A238 | L2 | `Props:85` | `BS.mem_map_range (k : Nat) (f : Nat → Bool) (x : Nat) : BS.mem (List.map f (List.range k)) x = (decide (x < k) && f x)` | [propext] |
| A239 | L2 | `Props:90` | `BS.mem_elems (s : BS) (u : Nat) : u ∈ s.elems ↔ s.mem u = true` | [propext, Quot.sound] |
| A240 | L2 | `Props:103` | `BS.le_or_left (s t : BS) : s.le (s.or t)` | [propext] |
| A241 | L2 | `Props:105` | `BS.le_or_right (s t : BS) : t.le (s.or t)` | [propext] |
| A242 | L2 | `Props:107` | `BS.or_mono {s s' t t' : BS} (hs : s.le s') (ht : t.le t') : (s.or t).le (s'.or t')` | [propext] |
| A243 | L2 | `Props:114` | `BS.diff_mono {s s' : BS} (t : BS) (hs : s.le s') : (s.diff t).le (s'.diff t)` | [propext] |
| A244 | L2 | `Props:124` | `mem_closeStep (n : Nat) (sup : Nat → List Nat) (X : BS) (i : Nat) : (closeStep n sup X).mem i = true ↔ X.mem i = true ∨ i < n ∧ ∃ u, X.mem u = true ∧ i ∈ sup u` | [propext, Quot.sound] |
| A245 | L2 | `Props:130` | `closeStep_ext (n : Nat) (sup : Nat → List Nat) (X : BS) : X.le (closeStep n sup X)` | [propext, Quot.sound] |
| A246 | L2 | `Props:133` | `closeStep_mono (n : Nat) {sup sup' : Nat → List Nat} {X Y : BS} (hs : SupLe sup sup') (hX : X.le Y) : (closeStep n sup X).le (closeStep n sup' Y)` | [propext, Quot.sound] |
| A247 | L2 | `Props:141` | `repeat_closeStep_ext (n : Nat) (sup : Nat → List Nat) (X : BS) (k : Nat) : X.le (Nat.repeat (closeStep n sup) k X)` | [propext, Quot.sound] |
| A248 | L2 | `Props:146` | `close_ext (n : Nat) (sup : Nat → List Nat) (X : BS) : X.le (close n sup X)` | [propext, Quot.sound] |
| A249 | L2 | `Props:149` | `repeat_closeStep_mono (n : Nat) {sup sup' : Nat → List Nat} {X Y : BS} (hs : SupLe sup sup') (hX : X.le Y) (k : Nat) : (Nat.repeat (closeStep n sup) k X).le (Nat.repeat (closeStep n sup') k Y)` | [propext, Quot.sound] |
| A250 | L2 | `Props:155` | `close_mono (n : Nat) {sup sup' : Nat → List Nat} {X Y : BS} (hs : SupLe sup sup') (hX : X.le Y) : (close n sup X).le (close n sup' Y)` | [propext, Quot.sound] |
| A251 | L2 | `Props:159` | `close_least (n : Nat) (sup : Nat → List Nat) (X Y : BS) (hX : X.le Y) (hY : ∀ (u i : Nat), Y.mem u = true → i ∈ sup u → i < n → Y.mem i = true) : (close n sup X).le Y` | [propext, Quot.sound] |
| A252 | L2 | `Props:184` | `LLe.trans {a b c : List BS} (h1 : LLe a b) (h2 : LLe b c) : LLe a c` | [propext] |
| A253 | L2 | `Props:187` | `SLe.trans {a b c : List BS × List BS} (h1 : SLe a b) (h2 : SLe b c) : SLe a c` | [propext] |
| A254 | L2 | `Props:190` | `mem_getD_none (l : List BS) (m k i : Nat) : (l.getD m (BS.none k)).mem i = (l.getD m []).mem i` | [propext] |
| A255 | L2 | `Props:195` | `getD_map_range {β : Type} (k : Nat) (f : Nat → β) (d : β) (n : Nat) : (List.map f (List.range k)).getD n d = if n < k then f n else d` | [propext] |
| A256 | L2 | `Props:200` | `STab.sup_mono (pol : SuspPolicy) (T : STab) {Sp Sp' : List BS} (h : LLe Sp Sp') : SupLe (STab.sup pol T Sp) (STab.sup pol T Sp')` | [propext] |
| A257 | L2 | `Props:215` | `Eqs.closeT_mono (E : Eqs) (T : STab) {Sp Sp' : List BS} {X Y : BS} (hS : LLe Sp Sp') (hX : X.le Y) : (E.closeT T Sp X).le (E.closeT T Sp' Y)` | [propext, Quot.sound] |
| A258 | L2 | `Props:219` | `Eqs.edgeL_mono (E : Eqs) {Lv Lv' Sp Sp' : List BS} (hL : LLe Lv Lv') (hS : LLe Sp Sp') (n : Nat) (e : Option Nat) : (E.edgeL Lv Sp n e).le (E.edgeL Lv' Sp' n e)` | [propext, Quot.sound] |
| A259 | L2 | `Props:233` | `Eqs.foldl_or_mono {γ : Type} (g g' : γ → BS) (hg : ∀ (e : γ), (g e).le (g' e)) (es : List γ) (a a' : BS) : a.le a' → (List.foldl (fun acc e => acc.or (g e)) a es).le (List.foldl (fun acc e => acc.or (g' e)) a' es)` | [propext] |
| A260 | L2 | `Props:239` | `Eqs.outL_mono (E : Eqs) {Lv Lv' Sp Sp' : List BS} (hL : LLe Lv Lv') (hS : LLe Sp Sp') (n : Nat) : (E.outL Lv Sp n).le (E.outL Lv' Sp' n)` | [propext, Quot.sound] |
| A261 | L2 | `Props:243` | `Eqs.liveIn_mono (E : Eqs) {Lv Lv' Sp Sp' : List BS} (hL : LLe Lv Lv') (hS : LLe Sp Sp') (n : Nat) : (E.liveIn Lv Sp n).le (E.liveIn Lv' Sp' n)` | [propext, Quot.sound] |
| A262 | L2 | `Props:250` | `Eqs.suspNew_mono (E : Eqs) {Lv Lv' Sp Sp' : List BS} (hL : LLe Lv Lv') (hS : LLe Sp Sp') (c : Nat) : (E.suspNew Lv Sp c).le (E.suspNew Lv' Sp' c)` | [propext, Quot.sound] |
| A263 | L2 | `Props:261` | `Eqs.round_mono (E : Eqs) {a b : List BS × List BS} (h : SLe a b) : SLe (E.round a) (E.round b)` | [propext, Quot.sound] |
| A264 | L2 | `Props:281` | `Eqs.bot_le (E : Eqs) (y : List BS × List BS) : SLe E.bot y` | [propext] |
| A265 | L2 | `Props:286` | `Eqs.solve_least (E : Eqs) (y : List BS × List BS) (hy : SLe (E.round y) y) : SLe E.solve y` | [propext, Quot.sound] |
| A266 | L2 | `Props:294` | `length_closeStep (n : Nat) (sup : Nat → List Nat) (X : BS) (h : List.length X = n) : List.length (closeStep n sup X) = n` | [propext, Quot.sound] |
| A267 | L2 | `Props:298` | `length_close (n : Nat) (sup : Nat → List Nat) (X : BS) (h : List.length X = n) : List.length (close n sup X) = n` | [propext, Quot.sound] |
| A268 | L2 | `Props:315` | `length_getD_of_all {l : List BS} {w : Nat} (h : ∀ (s : BS), s ∈ l → List.length s = w) (m : Nat) : List.length (l.getD m (BS.none w)) = w` | [propext] |
| A269 | L2 | `Props:322` | `Eqs.length_edgeL (E : Eqs) {Lv Sp : List BS} (hL : ∀ (s : BS), s ∈ Lv → List.length s = E.nU) (n : Nat) (e : Option Nat) : List.length (E.edgeL Lv Sp n e) = E.nU` | [propext, Quot.sound] |
| A270 | L2 | `Props:332` | `length_foldl_or {γ : Type} (g : γ → BS) (w : Nat) (hg : ∀ (e : γ), List.length (g e) = w) (es : List γ) (a : BS) : List.length a = w → List.length (List.foldl (fun acc e => acc.or (g e)) a es) = w` | [propext, Quot.sound] |
| A271 | L2 | `Props:337` | `Eqs.length_liveIn (E : Eqs) (hW : E.WF) {Lv Sp : List BS} (hL : ∀ (s : BS), s ∈ Lv → List.length s = E.nU) (n : Nat) (hn : n < E.T.length) : List.length (E.liveIn Lv Sp n) = E.nU` | [propext, Quot.sound] |
| A272 | L2 | `Props:349` | `Eqs.round_shaped (E : Eqs) (hW : E.WF) {st : List BS × List BS} (h : E.Shaped st) : E.Shaped (E.round st)` | [propext, Quot.sound] |
| A273 | L2 | `Props:370` | `BS.count_le_length (s : BS) : s.count ≤ List.length s` | [propext] |
| A274 | L2 | `Props:372` | `BS.le_cons {a b : Bool} {s t : BS} (h : BS.le (a :: s) (b :: t)) : (a = true → b = true) ∧ s.le t` | [propext] |
| A275 | L2 | `Props:376` | `BS.count_mono (s t : BS) : List.length s = List.length t → s.le t → s.count ≤ t.count ∧ (s ≠ t → s.count < t.count)` | [propext, Quot.sound] |
| A276 | L2 | `Props:392` | `LCount_mono (l l' : List BS) : l.length = l'.length → (∀ (i : Nat) (h : i < l.length) (h' : i < l'.length), List.length l[i] = List.length l'[i]) → LLe l l' → LCount l ≤ LCount l' ∧ (l ≠ l' → LCount l < LCount l')` | [propext, Quot.sound] |
| A277 | L2 | `Props:415` | `LCount_le (l : List BS) (w : Nat) (h : ∀ (s : BS), s ∈ l → List.length s = w) : LCount l ≤ l.length * w` | [propext, Quot.sound] |
| A278 | L2 | `Props:427` | `Eqs.solve_fixed (E : Eqs) (hW : E.WF) : E.round E.solve = E.solve` | [propext, Quot.sound] |
| A279 | L2 | `Props:471` | `BS.mem_lt {s : BS} {i : Nat} (h : s.mem i = true) : i < List.length s` | [propext] |
| A280 | L2 | `Props:477` | `BS.full_of_count (s : BS) : s.count = List.length s → ∀ (i : Nat), i < List.length s → s.mem i = true` | [propext, Quot.sound] |
| A281 | L2 | `Props:494` | `BS.ext_le (s t : BS) : List.length s = List.length t → s.le t → t.le s → s = t` | [propext] |
| A282 | L2 | `Props:502` | `repeat_closeStep_length (n : Nat) (sup : Nat → List Nat) (X : BS) (h : List.length X = n) (k : Nat) : List.length (Nat.repeat (closeStep n sup) k X) = n` | [propext, Quot.sound] |
| A283 | L2 | `Props:507` | `repeat_closeStep_cases (n : Nat) (sup : Nat → List Nat) (X : BS) (h : List.length X = n) (k : Nat) : closeStep n sup (Nat.repeat (closeStep n sup) k X) = Nat.repeat (closeStep n sup) k X ∨ k ≤ (Nat.repeat (closeStep n sup) k X).count` | [propext, Quot.sound] |
| A284 | L2 | `Props:525` | `close_closed (n : Nat) (sup : Nat → List Nat) (X : BS) (h : List.length X = n) : closeStep n sup (close n sup X) = close n sup X` | [propext, Quot.sound] |
| A285 | L2 | `Props:543` | `nodup_range' (s n : Nat) : (List.range' s n).Nodup` | [propext, Quot.sound] |
| A286 | L2 | `Props:552` | `nodup_range (n : Nat) : (List.range n).Nodup` | [propext, Quot.sound] |
| A287 | L2 | `Props:555` | `getElem?_modAt {α : Type} (f : α → α) (l : List α) (i m : Nat) : (modAt l i f)[m]? = if m = i then Option.map f l[m]? else l[m]?` | [propext] |
| A288 | L2 | `Props:571` | `filter_nil_iff {α : Type} (p : α → Bool) (l : List α) : List.filter p l = [] ↔ ∀ (a : α), a ∈ l → ¬p a = true` | [propext] |
| A289 | L3 | `Order:22` | `erase_mem_spec (u : Nat) (l : List Nat) : u ∈ l → (l.erase u).length + 1 = l.length ∧ l.Perm (u :: l.erase u)` | [propext, Quot.sound] |
| A290 | L3 | `Order:40` | `Ctx.maxRank_none (C : Ctx) (l : List Nat) : C.maxRank l = none ↔ l = []` | [propext] |
| A291 | L3 | `Order:49` | `Ctx.maxRank_mem (C : Ctx) (l : List Nat) (u : Nat) : C.maxRank l = some u → u ∈ l` | [propext] |
| A292 | L3 | `Order:61` | `Ctx.orderF_ok (C : Ctx) (cl : List (Nat × BS)) (f : Nat) (rem acc out : List Nat) : rem.length ≤ f → C.orderF cl f rem acc = Except.ok out → ∃ σ, out = acc.reverse ++ σ ∧ σ.Perm rem ∧ List.Pairwise (fun x y => Ctx.prec cl y x = false) σ` | [propext, Quot.sound] |
| A293 | L3 | `Order:97` | `Ctx.orderF_error (C : Ctx) (cl : List (Nat × BS)) (f : Nat) (rem acc e : List Nat) : C.orderF cl f rem acc = Except.error e → e ≠ [] ∧ e ⊆ rem ∧ ∀ (b : Nat), b ∈ e → ∃ a, a ∈ e ∧ Ctx.prec cl a b = true` | [propext, Quot.sound] |
| A294 | L3 | `Order:127` | `Ctx.eqs_WF (C : Ctx) : C.eqs.WF` | [propext, Quot.sound] |
| A295 | L3 | `Order:135` | `Ctx.res_solution (C : Ctx) : C.eqs.round (C.res.Lv, C.res.Sp) = (C.res.Lv, C.res.Sp) ∧ ∀ (st : List BS × List BS), SLe (C.eqs.round st) st → SLe (C.res.Lv, C.res.Sp) st` | [propext, Quot.sound] |
| A296 | L3 | `Order:142` | `Ctx.uses_covered (C : Ctx) (n u : Nat) (hr : (C.res.E.nd n).reach = true) (hu : (C.res.E.nd n).gen.mem u = true) : (C.res.Lv.getD n (BS.none C.nU)).mem u = true` | [propext, Quot.sound] |
| A297 | L3 | `Order:165` | `Ctx.cohort_nodup (C : Ctx) (R : Res) (n k : Nat) : (C.cohort R n k).Nodup` | [propext, Quot.sound] |
| A298 | L3 | `Order:172` | `Ctx.order_spec (C : Ctx) (R : Res) (n k : Nat) : (∀ (out : List Nat), C.order R n k = Except.ok out → out.Perm (C.cohort R n k) ∧ List.Pairwise (fun x y => Ctx.prec (List.map (fun a => (a, C.reachFrom R n a)) (C.cohort R n k)) y x = false) out) ∧ ∀ (e : List Nat), C.order R n k = Except.error e → e ≠ [] ∧ e ⊆ C.cohort R n k ∧ ∀ (b : Nat), b ∈ e → ∃ a, a ∈ e ∧ Ctx.prec (List.map (fun a => (a, C.reachFrom R n a)) (C.cohort R n k)) a b = true` | [propext, Quot.sound] |
| A299 | L3 | `Order:187` | `Ctx.order_nodup (C : Ctx) (R : Res) (n k : Nat) (out : List Nat) (h : C.order R n k = Except.ok out) : out.Nodup` | [propext, Quot.sound] |
| A300 | L3 | `Order:193` | `Ctx.ending_not_again (C : Ctx) (n k m k' u : Nat) (hr : (C.res.E.nd n).reach = true) (he : (C.res.E.nd n).edges.getD k none = some m) (hu : u ∈ C.ending C.res n k) (hu' : u ∈ C.ending C.res m k') : (C.defs m).contains u = true` | [propext, Quot.sound] |
| A301 | L3 témoin | `AnnexWitnesses:99` | `Annex.sel_designated : Annex.designated (Annex.b3 ++ [POp.derive 3 2 [5] AMode.modify, POp.store 3 3 Route.root, POp.write 2 [5], POp.free 2 7]) = Except.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [5], Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [5], Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A302 | L3 témoin | `AnnexWitnesses:107` | `Annex.ordO_designated : Annex.designated (Annex.b2 ++ [POp.derive 3 2 [4] AMode.observe, POp.store 3 3 Route.root, POp.free 2 7]) = Except.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A303 | L3 témoin | `AnnexWitnesses:115` | `Annex.ordM_designated : Annex.designated (Annex.b2 ++ [POp.derive 3 2 [4] AMode.modify, POp.store 3 3 Route.root, POp.free 2 7]) = Except.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A304 | L3 témoin | `AnnexWitnesses:122` | `Annex.aliM_designated : Annex.designated (Annex.b2 ++ [POp.derive 3 2 [4] AMode.modify, POp.free 2 7]) = Except.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A305 | L3 témoin | `AnnexWitnesses:129` | `Annex.cy_source_designated : Annex.designated (Annex.cyP ++ [POp.free 2 7]) = Except.ok (Annex.cyK ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.cyK ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A306 | L3 témoin | `AnnexWitnesses:137` | `Annex.cy_source_then_derive_designated : Annex.designated (Annex.cyP ++ [POp.derive 6 3 [4] AMode.observe, POp.free 2 7]) = Except.ok (Annex.cyK ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.cyK ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A307 | L3 témoin | `AnnexWitnesses:147` | `Annex.V1_designated : Annex.designated (Annex.b3 ++ [POp.derive 3 2 [4] AMode.modify, POp.store 3 3 Route.root, POp.derive 4 3 [4] AMode.modify, POp.store 4 5 Route.root, POp.derive 5 2 [3] AMode.observe, POp.store 5 4 (Route.via 4), POp.free 2 7]) = Except.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A308 | L3 témoin | `AnnexWitnesses:158` | `Annex.V2_designated : Annex.designated (Annex.b3 ++ [POp.derive 3 2 [5] AMode.modify, POp.store 3 3 Route.root, POp.derive 4 3 [5] AMode.modify, POp.store 4 4 Route.root, POp.derive 5 2 [3] AMode.observe, POp.store 5 5 (Route.via 4), POp.free 2 7]) = Except.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.derive 3 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 4 4, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 5, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.derive 3 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 4 4, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 5, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A309 | L3 témoin | `AnnexWitnesses:169` | `Annex.k5_designated : Annex.designated (Annex.b2 ++ [POp.derive 3 2 [3] AMode.modify, POp.derive 4 2 [4] AMode.modify, POp.derive 5 3 [3] AMode.modify, POp.store 3 4 (Route.via 4), POp.store 4 3 (Route.via 5), POp.free 2 7]) = Except.error (FErr.cyclicCohort [URole.a 3, URole.a 4, URole.a 5])` | [propext, Quot.sound] |
| A310 | L3 témoin | `AnnexWitnesses:177` | `Annex.fcP_designated : Annex.designated [POp.enter [Annex.rl 0 0, Annex.rl 1 1], POp.derive 2 1 [1] AMode.modify, POp.store 2 0 Route.root, POp.derive 3 2 [1] AMode.modify, POp.derive 4 0 [0] AMode.observe, POp.store 4 1 (Route.via 3), POp.exit] = Except.ok [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.lf], Ern.Corpus.Op.derive 1 [1] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 2 0, Ern.Corpus.Op.derive 2 [1] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 0 [0] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 4 1, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.release 2, Ern.Corpus.Op.exit] ∧ Annex.ok [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.lf], Ern.Corpus.Op.derive 1 [1] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 2 0, Ern.Corpus.Op.derive 2 [1] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 0 [0] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 4 1, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.release 2, Ern.Corpus.Op.exit] = true` | [propext, Quot.sound] |
| A311 | L3 témoin | `AnnexWitnesses:188` | `Annex.read_back_designated : Annex.designated (Annex.cyP ++ [POp.read 5 [3], POp.free 2 7]) = Except.ok (Annex.cyK ++ [Ern.Corpus.Op.read 5 [3], Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.cyK ++ [Ern.Corpus.Op.read 5 [3], Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A312 | L3 témoin | `AnnexWitnesses:196` | `Annex.written_release_then_read_designated : Annex.designated (Annex.cyP ++ [POp.release 4, POp.read 5 [3], POp.free 2 7]) = Except.error (FErr.usedAfterEnd [URole.a 4])` | [propext, Quot.sound] |
| A313 | L3 témoin | `AnnexWitnesses:203` | `Annex.written_release_designated : Annex.designated (Annex.cyP ++ [POp.release 4, POp.free 2 7]) = Except.ok (Annex.cyK ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.cyK ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A314 | L3 témoin | `AnnexWitnesses:220` | `Annex.transfer_out_designated : Annex.designated (Annex.xferP ++ [POp.transfer 5 2 (Route.via 5) Route.root, POp.free 3 7]) = Except.ok (Annex.xferK ++ [Ern.Corpus.Op.transfer 5 2, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.free 3 7]) ∧ Annex.ok (Annex.xferK ++ [Ern.Corpus.Op.transfer 5 2, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.free 3 7]) = true` | [propext, Quot.sound] |
| A315 | L3 témoin | `AnnexWitnesses:229` | `Annex.transfer_out_root_witness : Annex.designated (Annex.xferP ++ [POp.transfer 5 2 Route.root Route.root, POp.free 3 7]) = Except.ok (Annex.xferK ++ [Ern.Corpus.Op.transfer 5 2, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.free 3 7])` | [propext, Quot.sound] |
| A316 | L3 témoin | `AnnexWitnesses:236` | `Annex.fk5_designated : Annex.designated [POp.enter [Annex.rl 0 0, Annex.rl 1 1], POp.derive 2 0 [0] AMode.modify, POp.derive 3 1 [1] AMode.modify, POp.derive 4 2 [0] AMode.modify, POp.store 2 1 (Route.via 3), POp.store 3 0 (Route.via 4), POp.exit] = Except.error (FErr.cyclicCohort [URole.a 2, URole.a 3, URole.a 4])` | [propext, Quot.sound] |
| A317 | L3 témoin | `AnnexWitnesses:252` | `Annex.c2_designated : Annex.designated (Annex.c2 AMode.observe) = Except.ok (Annex.c2K Ern.MemoryModel.Access.Mode.observe ++ [Ern.Corpus.Op.derive 4 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.c2K Ern.MemoryModel.Access.Mode.observe ++ [Ern.Corpus.Op.derive 4 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A318 | L3 témoin | `AnnexWitnesses:262` | `Annex.c4_read_designated : Annex.designated (Annex.b3 ++ [POp.derive 3 2 [4] AMode.modify, POp.store 3 3 Route.root, POp.derive 4 3 [4] AMode.modify, POp.derive 5 2 [3] AMode.observe, POp.store 5 4 (Route.via 4), POp.store 4 5 Route.root, POp.read 5 [3], POp.free 2 7]) = Except.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.read 5 [3], Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.read 5 [3], Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A319 | L3 témoin | `AnnexWitnesses:276` | `Annex.c4_designated : Annex.designated (Annex.b3 ++ [POp.derive 3 2 [4] AMode.modify, POp.store 3 3 Route.root, POp.derive 4 3 [4] AMode.modify, POp.derive 5 2 [3] AMode.observe, POp.store 5 4 (Route.via 4), POp.store 4 5 Route.root, POp.free 2 7]) = Except.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.release 5, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.release 5, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A320 | L3 témoin | `AnnexWitnesses:292` | `Annex.c2twin_designated : Annex.designated Annex.c2twin = Except.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 3 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 4 3, Ern.Corpus.Op.release 4, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 3 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 4 3, Ern.Corpus.Op.release 4, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A321 | L3 témoin | `AnnexWitnesses:304` | `Annex.c2_without_suspended_route : Annex.designatedP SuspPolicy.none (Annex.c2 AMode.observe) = Except.ok (Annex.c2K Ern.MemoryModel.Access.Mode.observe ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.derive 4 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 4, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.c2K Ern.MemoryModel.Access.Mode.observe ++ [Ern.Corpus.Op.release 3]) = false ∧ Annex.designatedP SuspPolicy.none (Annex.c2 AMode.modify) = Except.ok (Annex.c2K Ern.MemoryModel.Access.Mode.modify ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.derive 4 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 4, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.c2K Ern.MemoryModel.Access.Mode.modify ++ [Ern.Corpus.Op.release 3]) = true ∧ Annex.ok (Annex.c2K Ern.MemoryModel.Access.Mode.modify ++ [Ern.Corpus.Op.write 2 [4]]) = false ∧ Annex.ok (Annex.c2K Ern.MemoryModel.Access.Mode.modify ++ [Ern.Corpus.Op.write 4 [4]]) = true` | [propext, Quot.sound] |
| A322 | L3 témoin | `AnnexWitnesses:320` | `Annex.c2twin_without_premise : Annex.designatedP SuspPolicy.noReq Annex.c2twin = Except.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 3 4, Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 4 3, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.designated Annex.c2twin ≠ Except.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 3 4, Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 4 3, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7])` | [propext, Quot.sound] |
| A323 | L1–L3 témoin | `GraphWitnesses:37` | `Graphs.designated_on_both_branches_derived : Graphs.pathOf Graphs.branch (Graphs.al Graphs.branch) [0] = Except.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 3 [4], Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.free 2 7]) ∧ Graphs.pathOf Graphs.branch (Graphs.al Graphs.branch) [1] = Except.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 3 [4], Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.free 2 7]) = true ∧ Annex.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.free 2 7]) = true ∧ Annex.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 3 [4], Ern.Corpus.Op.write 2 [4]]) = false` | [propext, Quot.sound] |
| A324 | L1–L3 témoin | `GraphWitnesses:55` | `Graphs.designated_on_two_iterations_derived : Graphs.pathOf Graphs.loop (Graphs.al Graphs.loop) [0, 0, 1] = Except.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 3 [4], Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 4 [4], Ern.Corpus.Op.release 4, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 3 [4], Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 4 [4], Ern.Corpus.Op.release 4, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.free 2 7]) = true ∧ Annex.ok (Annex.k2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 3 [4], Ern.Corpus.Op.write 2 [4]]) = false` | [propext, Quot.sound] |
| A325 | L1–L3 témoin | `GraphWitnesses:71` | `Graphs.one_arm_alias_unresolved : designate Graphs.oneArm (Graphs.al Graphs.oneArm) = Except.error (FErr.unresolved [URole.a 3])` | [propext, Quot.sound] |
| A326 | L1–L3 témoin | `GraphWitnesses:88` | `Graphs.independent_value_end : Graphs.pathOf (Graph.ofLine Graphs.indep) Graphs.indepΓ [] = Except.ok [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.pt 1], Ern.Corpus.Op.write 0 [0], Ern.Corpus.Op.derive 0 [0] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 2 2, Ern.Corpus.Op.read 2 [0], Ern.Corpus.Op.endUse 1, Ern.Corpus.Op.write 0 [0], Ern.Corpus.Op.exit] ∧ Annex.ok [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.pt 1], Ern.Corpus.Op.write 0 [0], Ern.Corpus.Op.derive 0 [0] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 2 2, Ern.Corpus.Op.read 2 [0], Ern.Corpus.Op.endUse 1, Ern.Corpus.Op.write 0 [0], Ern.Corpus.Op.exit] = true ∧ Annex.ok [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.pt 1], Ern.Corpus.Op.write 0 [0], Ern.Corpus.Op.derive 0 [0] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 2 2, Ern.Corpus.Op.read 2 [0], Ern.Corpus.Op.write 0 [0]] = false` | [propext, Quot.sound] |
| A327 | L1–L3 témoin | `GraphWitnesses:104` | `Graphs.owned_death_refused : designate (Graph.ofLine Graphs.owning) { alias := [], residual := [], indep := [(1, Route.root)] } = Except.error (FErr.ownedDeath [URole.p 1])` | [propext, Quot.sound] |
| A328 | L1–L3 témoin | `GraphWitnesses:113` | `Graphs.structural_class_kept_to_exit : Graphs.pathOf (Graph.ofLine Graphs.fcS) { alias := [2, 3, 4], residual := [], indep := [] } [] = Except.ok [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.lf], Ern.Corpus.Op.derive 1 [1] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 2 0, Ern.Corpus.Op.derive 2 [1] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 0 [0] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 4 1, Ern.Corpus.Op.exit] ∧ Annex.ok [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.lf], Ern.Corpus.Op.derive 1 [1] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 2 0, Ern.Corpus.Op.derive 2 [1] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 0 [0] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 4 1, Ern.Corpus.Op.exit] = true` | [propext, Quot.sound] |
| A329 | L1–L3 témoin | `GraphWitnesses:132` | `Graphs.two_level_providers : Graphs.pathOf (Graph.ofLine (Graphs.b4 ++ [POp.derive 3 2 [5] AMode.modify, POp.derive 4 2 [4] AMode.modify, POp.store 4 5 (Route.via 3), POp.derive 5 2 [3] AMode.observe, POp.store 5 4 (Route.via 4), POp.free 2 7])) (Annex.aliases [POp.derive 3 2 [5] AMode.modify, POp.derive 4 2 [4] AMode.modify, POp.derive 5 2 [3] AMode.observe]) [] = Except.ok (Graphs.k4 ++ [Ern.Corpus.Op.derive 2 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Graphs.k4 ++ [Ern.Corpus.Op.derive 2 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A330 | L1–L3 témoin | `GraphWitnesses:144` | `Graphs.two_level_provider_stored_later : Graphs.pathOf (Graph.ofLine (Graphs.b4 ++ [POp.write 2 [3], POp.derive 3 2 [5] AMode.modify, POp.derive 4 2 [4] AMode.modify, POp.store 4 5 (Route.via 3), POp.derive 5 2 [3] AMode.observe, POp.store 5 4 (Route.via 4), POp.store 3 6 Route.root, POp.read 5 [3], POp.free 2 7])) (Annex.aliases [POp.derive 3 2 [5] AMode.modify, POp.derive 4 2 [4] AMode.modify, POp.derive 5 2 [3] AMode.observe]) [] = Except.ok (Graphs.k4 ++ [Ern.Corpus.Op.write 2 [3], Ern.Corpus.Op.derive 2 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.store 3 6, Ern.Corpus.Op.read 5 [3], Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Graphs.k4 ++ [Ern.Corpus.Op.write 2 [3], Ern.Corpus.Op.derive 2 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.store 3 6, Ern.Corpus.Op.read 5 [3], Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A331 | L3 témoin | `KernelWitnesses:43` | `W.ordinary_scope_needs_an_end : W.ok W.ordO = true ∧ W.ok (W.ordO ++ [Ern.Corpus.Op.free 2 7]) = false ∧ W.ok (W.ordO ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true ∧ W.ok W.ordM = true ∧ W.ok (W.ordM ++ [Ern.Corpus.Op.free 2 7]) = false ∧ W.ok (W.ordM ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true ∧ W.ok W.aliM = true ∧ W.ok (W.aliM ++ [Ern.Corpus.Op.free 2 7]) = false ∧ W.ok (W.aliM ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.ordO ++ [Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.ordM ++ [Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A332 | L3 témoin | `KernelWitnesses:55` | `W.release_restores_the_origin : W.ok W.sel = true ∧ W.ok (W.sel ++ [Ern.Corpus.Op.write 2 [5]]) = false ∧ W.ok (W.sel ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [5]]) = true ∧ W.ok (W.sel ++ [Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.write 2 [5]]) = true` | [propext, Quot.sound] |
| A333 | L3 témoin | `KernelWitnesses:67` | `W.cy_source_first_steps : W.ok W.P = true ∧ W.ok (W.P ++ [Ern.Corpus.Op.endUse 4]) = true ∧ W.ok (W.P ++ [Ern.Corpus.Op.release 4]) = true ∧ W.ok (W.P ++ [Ern.Corpus.Op.release 5]) = true ∧ W.allRej W.P [Ern.Corpus.Op.free 2 7, Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.release 3] = true` | [propext, Quot.sound] |
| A334 | L3 témoin | `KernelWitnesses:74` | `W.cy_source_orders : W.ok (W.P ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.P ++ [Ern.Corpus.Op.endUse 4, Ern.Corpus.Op.release 4, Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.P ++ [Ern.Corpus.Op.endUse 4, Ern.Corpus.Op.endUse 4]) = true ∧ W.ok (W.P ++ [Ern.Corpus.Op.endUse 4, Ern.Corpus.Op.endUse 3]) = false` | [propext, Quot.sound] |
| A335 | L3 témoin | `KernelWitnesses:82` | `W.repair_recreates_cy : W.ok (W.P ++ [Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe]) = false ∧ W.ok (W.P ++ [Ern.Corpus.Op.endUse 4, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe]) = false ∧ W.ok (W.P ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe]) = false ∧ W.ok (W.P ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe]) = true ∧ W.allRej (W.P ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe]) ([Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.endUse 4] ++ List.map Ern.Corpus.Op.release (List.range 6) ++ [Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.P ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6]) = true ∧ W.allRej (W.P ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6]) ([Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.endUse 4] ++ List.map Ern.Corpus.Op.release (List.range 7) ++ [Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.P ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A336 | L3 témoin | `KernelWitnesses:110` | `W.sibling_order_decides : W.ok W.V1 = true ∧ W.ok (W.V1 ++ [Ern.Corpus.Op.endUse 4]) = true ∧ W.ok (W.V1 ++ [Ern.Corpus.Op.endUse 5]) = true ∧ W.allRej W.V1 [Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.endUse 3] = true ∧ W.allRej W.V2 [Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.endUse 3] = true ∧ W.ok (W.V1 ++ [Ern.Corpus.Op.endUse 4, Ern.Corpus.Op.endUse 5, Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.free 2 7]) = true ∧ W.allRej (W.V1 ++ [Ern.Corpus.Op.endUse 5]) (W.others 5) = true ∧ W.ok (W.V1 ++ [Ern.Corpus.Op.endUse 5, Ern.Corpus.Op.endUse 5]) = true ∧ W.allRej (W.V1 ++ [Ern.Corpus.Op.endUse 5, Ern.Corpus.Op.endUse 5]) (W.others 5) = true ∧ W.ok W.V2 = true ∧ W.ok (W.V2 ++ [Ern.Corpus.Op.endUse 4]) = true ∧ W.ok (W.V2 ++ [Ern.Corpus.Op.endUse 5]) = true ∧ W.ok (W.V2 ++ [Ern.Corpus.Op.endUse 5, Ern.Corpus.Op.endUse 4, Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.free 2 7]) = true ∧ W.allRej (W.V2 ++ [Ern.Corpus.Op.endUse 4]) (W.others 4) = true ∧ W.ok (W.V2 ++ [Ern.Corpus.Op.endUse 4, Ern.Corpus.Op.endUse 4]) = true ∧ W.allRej (W.V2 ++ [Ern.Corpus.Op.endUse 4, Ern.Corpus.Op.endUse 4]) (W.others 4) = true` | [propext, Quot.sound] |
| A337 | L3 témoin | `KernelWitnesses:123` | `W.sibling_releases : W.ok (W.V1 ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.V2 ++ [Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A338 | L3 témoin | `KernelWitnesses:133` | `W.newest_first_is_not_safe : W.ok W.k5 = true ∧ W.ok (W.k5 ++ [Ern.Corpus.Op.release 5]) = true ∧ W.allRej (W.k5 ++ [Ern.Corpus.Op.release 5]) ([Ern.Corpus.Op.endUse 2, Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.endUse 4] ++ List.map Ern.Corpus.Op.release (List.range 6) ++ [Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.k5 ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A339 | L3 témoin | `KernelWitnesses:142` | `W.end_use_first_closes_k5 : W.ok (W.k5 ++ [Ern.Corpus.Op.endUse 3]) = true ∧ W.ok (W.k5 ++ [Ern.Corpus.Op.endUse 4]) = false ∧ W.ok (W.k5 ++ [Ern.Corpus.Op.endUse 2]) = false ∧ W.ok (W.k5 ++ [Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.endUse 4]) = false ∧ W.ok (W.k5 ++ [Ern.Corpus.Op.endUse 3, Ern.Corpus.Op.release 5, Ern.Corpus.Op.endUse 4, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A340 | L3 témoin | `KernelWitnesses:153` | `W.frame_cycle_orders : W.ok W.fcP = true ∧ W.ok (W.fcP ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.release 2, Ern.Corpus.Op.exit]) = true ∧ W.ok (W.fcP ++ [Ern.Corpus.Op.release 3]) = true ∧ W.ok (W.fcP ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.release 4]) = false ∧ W.ok (W.fcP ++ [Ern.Corpus.Op.exit]) = true ∧ W.ok (W.fcP ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.exit]) = true` | [propext, Quot.sound] |
| A341 | L3 témoin | `KernelWitnesses:164` | `W.transfer_breaks_the_cycle : W.ok W.F3 = true ∧ W.ok (W.F3 ++ [Ern.Corpus.Op.free 3 7]) = false ∧ W.ok (W.F3 ++ [Ern.Corpus.Op.transfer 5 2, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 4, Ern.Corpus.Op.free 3 7]) = true` | [propext, Quot.sound] |
| A342 | L3 témoin | `KernelWitnesses:177` | `W2.release_of_a_stored_authority_uses_the_handle : W.ok (W.P ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.read 5 [3]]) = true ∧ W.ok (W.P ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.read 5 [3], Ern.Corpus.Op.release 5]) = false ∧ W.ok (W.P ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.read 5 [3], Ern.Corpus.Op.endUse 4]) = false ∧ W.ok (W.P ++ [Ern.Corpus.Op.read 5 [3], Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A343 | L3 témoin | `KernelWitnesses:196` | `V.designated_after_transfer : W.ok [Ern.Corpus.Op.enter [] [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.lf], Ern.Corpus.Op.write 0 [0], Ern.Corpus.Op.alloc 0 1 [Ern.ControlFlow.B2.Lot14.lf, Ern.ControlFlow.B2.Lot14.pt 3, Ern.ControlFlow.B2.Lot14.pt 3], Ern.Corpus.Op.derive 3 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 4 4, Ern.Corpus.Op.derive 4 [5] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 6 5, Ern.Corpus.Op.transfer 5 2, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.free 3 7] = true` | [propext, Quot.sound] |
| A344 | L3 témoin | `KernelWitnesses:203` | `V.designated_when_the_handle_is_stored_later : W.ok (W.u3 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.release 5, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.u3 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.store 3 3, Ern.Corpus.Op.derive 3 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.derive 2 [3] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.store 5 4, Ern.Corpus.Op.store 4 5, Ern.Corpus.Op.read 5 [3], Ern.Corpus.Op.release 5, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A345 | L3 témoin | `KernelWitnesses:211` | `V.designated_on_both_branches : W.ok (W.u2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 3 [4], Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.u2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.u2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 3 [4], Ern.Corpus.Op.write 2 [4]]) = false` | [propext, Quot.sound] |
| A346 | L3 témoin | `KernelWitnesses:218` | `V.designated_on_two_iterations : W.ok (W.u2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 3 [4], Ern.Corpus.Op.release 3, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 4 [4], Ern.Corpus.Op.release 4, Ern.Corpus.Op.write 2 [4], Ern.Corpus.Op.free 2 7]) = true ∧ W.ok (W.u2 ++ [Ern.Corpus.Op.derive 2 [4] Ern.MemoryModel.Access.Mode.modify, Ern.Corpus.Op.write 3 [4], Ern.Corpus.Op.write 2 [4]]) = false` | [propext, Quot.sound] |
| A347 | L3 témoin | `KernelWitnesses:226` | `V.frame_exit_alone_closes_a_cyclic_cohort : W.ok V.fk5 = true ∧ W.ok (V.fk5 ++ [Ern.Corpus.Op.exit]) = true ∧ W.ok (V.fk5 ++ [Ern.Corpus.Op.release 3, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 2, Ern.Corpus.Op.exit]) = true ∧ W.ok (V.fk5 ++ [Ern.Corpus.Op.release 2]) = false ∧ W.ok (V.fk5 ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 2]) = false ∧ W.ok (V.fk5 ++ [Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3]) = false` | [propext, Quot.sound] |
| A348 | L3 témoin | `KernelWitnesses:240` | `V.alias_of_the_holder_outlives_the_last_use : W.ok (V.heldBy Ern.MemoryModel.Access.Mode.observe) = true ∧ W.ok (V.heldBy Ern.MemoryModel.Access.Mode.observe ++ [Ern.Corpus.Op.release 3]) = false ∧ W.ok (V.heldBy Ern.MemoryModel.Access.Mode.modify ++ [Ern.Corpus.Op.release 3]) = true ∧ W.ok (V.heldBy Ern.MemoryModel.Access.Mode.modify ++ [Ern.Corpus.Op.write 2 [4]]) = false ∧ W.ok (V.heldBy Ern.MemoryModel.Access.Mode.modify ++ [Ern.Corpus.Op.write 4 [4]]) = true ∧ ∀ (m : Ern.MemoryModel.Access.Mode), m ∈ [Ern.MemoryModel.Access.Mode.observe, Ern.MemoryModel.Access.Mode.modify] → W.ok (V.heldBy m ++ [Ern.Corpus.Op.derive 4 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 4, Ern.Corpus.Op.write 2 [4]]) = true ∧ W.ok (V.heldBy m ++ [Ern.Corpus.Op.derive 4 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true` | [propext, Quot.sound] |
| A349 | L1–L3 témoin | `InstanceWitnesses:34` | `Instances.flow0_fixed_sel : Instances.Flow0Fixed (Graph.ofLine Instances.sel) = true` | [propext, Quot.sound] |
| A350 | L1–L3 témoin | `InstanceWitnesses:37` | `Instances.flow0_fixed_branch : Instances.Flow0Fixed Graphs.branch = true` | [propext, Quot.sound] |
| A351 | L1–L3 témoin | `InstanceWitnesses:40` | `Instances.flow0_fixed_loop : Instances.Flow0Fixed Graphs.loop = true` | [propext, Quot.sound] |
| A352 | L1–L3 témoin | `InstanceWitnesses:46` | `Instances.designate_ren_sel : designate (Graph.ren Instances.sh Instances.sh (Graph.ofLine Instances.sel)) (Contract.ren Instances.sh Instances.sh (Annex.aliases Instances.sel)) = Except.map (Graph.ren Instances.sh Instances.sh) (designate (Graph.ofLine Instances.sel) (Annex.aliases Instances.sel))` | [propext, Quot.sound] |
| A353 | L1–L3 témoin | `InstanceWitnesses:52` | `Instances.designate_ren_loop : designate (Graph.ren Instances.sh Instances.sh Graphs.loop) (Contract.ren Instances.sh Instances.sh (Graphs.al Graphs.loop)) = Except.map (Graph.ren Instances.sh Instances.sh) (designate Graphs.loop (Graphs.al Graphs.loop))` | [propext, Quot.sound] |
| A354 | L1–L3 témoin | `InstanceWitnesses:57` | `Instances.designate_ren_k5 : designate (Graph.ren Instances.sh Instances.sh (Graph.ofLine Instances.k5)) (Contract.ren Instances.sh Instances.sh (Annex.aliases Instances.k5)) = Except.error (FErr.cyclicCohort [URole.a 10, URole.a 11, URole.a 12])` | [propext, Quot.sound] |
| A355 | L4 | `JudgeProps:36` | `JLe.refl (X : JS) : JLe X X` | [propext] |
| A356 | L4 | `JudgeProps:38` | `JLe.trans {X Y Z : JS} (h1 : JLe X Y) (h2 : JLe Y Z) : JLe X Z` | [propext] |
| A357 | L4 | `JudgeProps:40` | `OLe.refl (x : Option JS) : OLe x x` | [propext] |
| A358 | L4 | `JudgeProps:44` | `OLe.trans {x y z : Option JS} : OLe x y → OLe y z → OLe x z` | [propext] |
| A359 | L4 | `JudgeProps:50` | `ALe.refl (A : List (Option JS)) : ALe A A` | [propext] |
| A360 | L4 | `JudgeProps:52` | `ALe.trans {A B C : List (Option JS)} (h1 : ALe A B) (h2 : ALe B C) : ALe A C` | [propext] |
| A361 | L4 | `JudgeProps:57` | `getD_pad (X : JS) (i m : Nat) : List.getD (pad X i) m [] = List.getD X m []` | [propext] |
| A362 | L4 | `JudgeProps:66` | `length_pad (X : JS) (i : Nat) : i < List.length (pad X i)` | [propext, Quot.sound] |
| A363 | L4 | `JudgeProps:69` | `getD_setC (X : JS) (i m : Nat) (c : BS) : List.getD (setC X i c) m [] = if m = i then c else List.getD X m []` | [propext, Quot.sound] |
| A364 | L4 | `JudgeProps:80` | `getD_orC (X : JS) (i m : Nat) (c : BS) : List.getD (orC X i c) m [] = if m = i then (List.getD X i []).or c else List.getD X m []` | [propext, Quot.sound] |
| A365 | L4 | `JudgeProps:97` | `BS.or_nil (s : BS) : s.or [] = s` | [] |
| A366 | L4 | `JudgeProps:99` | `getD_join (X Y : JS) (m : Nat) : List.getD (X.join Y) m [] = (List.getD X m []).or (List.getD Y m [])` | [propext] |
| A367 | L4 | `JudgeProps:110` | `setC_JLe {X Y : JS} (h : JLe X Y) (i : Nat) (c : BS) : JLe (setC X i c) (setC Y i c)` | [propext, Quot.sound] |
| A368 | L4 | `JudgeProps:117` | `orC_JLe {X Y : JS} (h : JLe X Y) (i : Nat) (c : BS) : JLe (orC X i c) (orC Y i c)` | [propext, Quot.sound] |
| A369 | L4 | `JudgeProps:124` | `foldl_JLe {β : Type} (f : JS → β → JS) (hf : ∀ (b : β) (X Y : JS), JLe X Y → JLe (f X b) (f Y b)) (l : List β) (X Y : JS) : JLe X Y → JLe (List.foldl f X l) (List.foldl f Y l)` | [propext] |
| A370 | L4 | `JudgeProps:129` | `join_JLe {X X' Y Y' : JS} (hX : JLe X X') (hY : JLe Y Y') : JLe (X.join Y) (X'.join Y')` | [propext] |
| A371 | L4 | `JudgeProps:134` | `le_join_left (X Y : JS) : JLe X (X.join Y)` | [propext] |
| A372 | L4 | `JudgeProps:137` | `le_join_right (X Y : JS) : JLe Y (X.join Y)` | [propext] |
| A373 | L4 | `JudgeProps:140` | `jjoin_OLe {x x' y y' : Option JS} (hx : OLe x x') (hy : OLe y y') : OLe (jjoin x y) (jjoin x' y')` | [propext] |
| A374 | L4 | `JudgeProps:152` | `JCtx.setPs_JLe (J : JCtx) {X Y : JS} (h : JLe X Y) (qs : List Nat) (v : Nat) : JLe (J.setPs X qs v) (J.setPs Y qs v)` | [propext, Quot.sound] |
| A375 | L4 | `JudgeProps:159` | `JCtx.endAs_JLe {X Y : JS} (h : JLe X Y) (xs ys : List Nat) : JLe (JCtx.endAs X xs ys) (JCtx.endAs Y xs ys)` | [propext, Quot.sound] |
| A376 | L4 | `JudgeProps:167` | `JCtx.jstep_JLe (J : JCtx) (n : Nat) (F : FS) {X Y : JS} (h : JLe X Y) : JLe (J.jstep n F X) (J.jstep n F Y)` | [propext, Quot.sound] |
| A377 | L4 | `JudgeProps:191` | `JCtx.outJ_OLe (J : JCtx) (n : Nat) {x y : Option JS} (h : OLe x y) : OLe (J.outJ n x) (J.outJ n y)` | [propext, Quot.sound] |
| A378 | L4 | `JudgeProps:203` | `JCtx.foldl_OLe {β : Type} (f g : Option JS → β → Option JS) (hf : ∀ (b : β) (x y : Option JS), OLe x y → OLe (f x b) (g y b)) (l : List β) (x y : Option JS) : OLe x y → OLe (List.foldl f x l) (List.foldl g y l)` | [propext] |
| A379 | L4 | `JudgeProps:209` | `JCtx.roundJ_mono (J : JCtx) {A B : List (Option JS)} (h : ALe A B) : ALe (J.roundJ A) (J.roundJ B)` | [propext, Quot.sound] |
| A380 | L4 | `JudgeProps:222` | `JCtx.bot_ALe (k : Nat) (B : List (Option JS)) : ALe (List.replicate k none) B` | [propext] |
| A381 | L4 | `JudgeProps:227` | `JCtx.solveJ_least (J : JCtx) (B : List (Option JS)) (hB : ALe (J.roundJ B) B) : ALe J.solveJ B` | [propext, Quot.sound] |
| A382 | L4 | `JudgeProps:233` | `JCtx.okAt_anti (J : JCtx) (n : Nat) {X Y : JS} (h : JLe X Y) (hY : J.okAt n Y = true) : J.okAt n X = true` | [propext, Quot.sound] |
| A383 | L4 | `JudgeProps:260` | `JCtx.failing_of_judged (J : JCtx) (h : J.Judged) : J.failing = []` | [propext, Quot.sound] |
| A384 | L4 | `JudgeProps:279` | `JCtx.judged_of_failing (J : JCtx) (hfix : J.roundJ J.solveJ = J.solveJ) (h : J.failing = []) : J.Judged` | [propext, Quot.sound] |
| A385 | L4 | `JudgeProps:306` | `judge_of_judged (G : Graph) (Γ : Contract) (h : ∃ H, designate G Γ = Except.ok H ∧ H.canon.jctx.Judged) : judge G Γ = true` | [propext, Quot.sound] |
| A386 | L4 | `JudgeProps:315` | `judged_of_judge (G : Graph) (Γ : Contract) (h : judge G Γ = true) (hfix : fixOK G Γ = true) : ∃ H, designate G Γ = Except.ok H ∧ H.canon.jctx.Judged` | [propext, Quot.sound] |
| A387 | L4 témoin | `JudgeWitnesses:54` | `JudgeW.judge_init_one_branch : judge JudgeW.initOne JudgeW.none0 = false ∧ Except.map Annex.ok (Graphs.pathOf JudgeW.initOne JudgeW.none0 [1]) = Except.ok false ∧ judge JudgeW.initBoth JudgeW.none0 = true ∧ fixOK JudgeW.initBoth JudgeW.none0 = true` | [propext, Quot.sound] |
| A388 | L4 témoin | `JudgeWitnesses:62` | `JudgeW.judge_two_tests : judge JudgeW.twoTests JudgeW.none0 = false ∧ judge JudgeW.inBranch JudgeW.none0 = true ∧ fixOK JudgeW.inBranch JudgeW.none0 = true` | [propext, Quot.sound] |
| A389 | L4 témoin | `JudgeWitnesses:69` | `JudgeW.judge_moved_then_reinit : judge JudgeW.movedRead JudgeW.none0 = false ∧ Except.map Annex.ok (Graphs.pathOf JudgeW.movedRead JudgeW.none0 []) = Except.ok false ∧ judge JudgeW.reinit JudgeW.none0 = true ∧ Except.map Annex.ok (Graphs.pathOf JudgeW.reinit JudgeW.none0 []) = Except.ok true` | [propext, Quot.sound] |
| A390 | L4 témoin | `JudgeWitnesses:76` | `JudgeW.judge_release_one_branch : judge JudgeW.relOne JudgeW.none0 = false ∧ Except.map Annex.ok (Graphs.pathOf JudgeW.relOne JudgeW.none0 [1]) = Except.ok false ∧ judge JudgeW.relBoth JudgeW.none0 = true ∧ fixOK JudgeW.relBoth JudgeW.none0 = true` | [propext, Quot.sound] |
| A391 | L4 témoin | `JudgeWitnesses:84` | `JudgeW.judge_loop_fresh_vs_carried : judge Graphs.loop (Graphs.al Graphs.loop) = true ∧ fixOK Graphs.loop (Graphs.al Graphs.loop) = true ∧ judge Graphs.loop JudgeW.none0 = false ∧ Except.map Annex.ok (Graphs.pathOf Graphs.loop JudgeW.none0 [0, 0, 1]) = Except.ok false` | [propext, Quot.sound] |
| A392 | L4 témoin | `JudgeWitnesses:92` | `JudgeW.judge_join_routes : designate (JudgeW.routes Route.root) JudgeW.none0 = Except.error (FErr.unresolved [URole.a 3]) ∧ judge (JudgeW.routes Route.root) JudgeW.none0 = false ∧ judge (JudgeW.routes (Route.via 4)) JudgeW.none0 = true ∧ fixOK (JudgeW.routes (Route.via 4)) JudgeW.none0 = true` | [propext, Quot.sound] |
| A393 | L4 témoin | `JudgeWitnesses:100` | `JudgeW.judge_one_arm : judge Graphs.oneArm (Graphs.al Graphs.oneArm) = false` | [propext, Quot.sound] |
| A394 | L4 témoin | `JudgeWitnesses:104` | `JudgeW.loop_judged : ∃ H, designate Graphs.loop (Graphs.al Graphs.loop) = Except.ok H ∧ H.canon.jctx.Judged` | [propext, Quot.sound] |
| A395 | L4 témoin | `JudgeWitnesses:114` | `JudgeW.judge_ordinary : JudgeW.judgeL Instances.sel = true ∧ JudgeW.judgeL (Annex.b2 ++ [POp.derive 3 2 [4] AMode.observe, POp.store 3 3 Route.root, POp.free 2 7]) = true ∧ JudgeW.judgeL (Annex.b2 ++ [POp.derive 3 2 [4] AMode.modify, POp.store 3 3 Route.root, POp.free 2 7]) = true ∧ JudgeW.judgeL (Annex.b2 ++ [POp.derive 3 2 [4] AMode.modify, POp.free 2 7]) = true` | [propext, Quot.sound] |
| A396 | L4 témoin | `JudgeWitnesses:122` | `JudgeW.judge_c2 : JudgeW.judgeL (Annex.c2 AMode.observe) = true ∧ JudgeW.judgeL (Annex.c2 AMode.modify) = false` | [propext, Quot.sound] |
| A397 | L4 témoin | `JudgeWitnesses:129` | `JudgeW.judge_annex_rest : JudgeW.judgeL (Annex.cyP ++ [POp.free 2 7]) = true ∧ JudgeW.judgeL (Annex.cyP ++ [POp.derive 6 3 [4] AMode.observe, POp.free 2 7]) = true ∧ JudgeW.judgeL (Annex.b3 ++ [POp.derive 3 2 [4] AMode.modify, POp.store 3 3 Route.root, POp.derive 4 3 [4] AMode.modify, POp.store 4 5 Route.root, POp.derive 5 2 [3] AMode.observe, POp.store 5 4 (Route.via 4), POp.free 2 7]) = true ∧ JudgeW.judgeL (Annex.b3 ++ [POp.derive 3 2 [5] AMode.modify, POp.store 3 3 Route.root, POp.derive 4 3 [5] AMode.modify, POp.store 4 4 Route.root, POp.derive 5 2 [3] AMode.observe, POp.store 5 5 (Route.via 4), POp.free 2 7]) = true ∧ JudgeW.judgeL (Annex.cyP ++ [POp.read 5 [3], POp.free 2 7]) = true ∧ JudgeW.judgeL (Annex.cyP ++ [POp.release 4, POp.read 5 [3], POp.free 2 7]) = false ∧ JudgeW.judgeL (Annex.cyP ++ [POp.release 4, POp.free 2 7]) = true ∧ JudgeW.judgeL (Annex.xferP ++ [POp.transfer 5 2 (Route.via 5) Route.root, POp.free 3 7]) = true ∧ JudgeW.judgeL Annex.c2twin = true ∧ JudgeW.judgeL (Annex.b3 ++ [POp.derive 3 2 [4] AMode.modify, POp.store 3 3 Route.root, POp.derive 4 3 [4] AMode.modify, POp.derive 5 2 [3] AMode.observe, POp.store 5 4 (Route.via 4), POp.store 4 5 Route.root, POp.read 5 [3], POp.free 2 7]) = true ∧ JudgeW.judgeL (Annex.b3 ++ [POp.derive 3 2 [4] AMode.modify, POp.store 3 3 Route.root, POp.derive 4 3 [4] AMode.modify, POp.derive 5 2 [3] AMode.observe, POp.store 5 4 (Route.via 4), POp.store 4 5 Route.root, POp.free 2 7]) = true` | [propext, Quot.sound] |
| A398 | L5 | `Sound:68` | `sat_mem {X : JS} {nd : JCtx.Need} (h : JCtx.sat X nd = true) {v : Nat} (hv : (List.getD X nd.fst []).mem v = true) : nd.snd.mem v = true` | [propext, Quot.sound] |
| A399 | L5 | `Sound:73` | `act_of_sat {X : JS} {s : Ern.MemoryModel.Access.S3} {ρ : RoleMap} {r : Nat} (hg : GammaA X s ρ r) (h : JCtx.sat X (JCtx.nAct r) = true) : s.Active (ρ.a r)` | [propext, Quot.sound] |
| A400 | L5 | `Sound:88` | `inact_of_sat {X : JS} {s : Ern.MemoryModel.Access.S3} {ρ : RoleMap} {r : Nat} (hg : GammaA X s ρ r) (h : JCtx.sat X (JCtx.nInact r) = true) : ¬s.Active (ρ.a r)` | [propext, Quot.sound] |
| A401 | L5 | `Sound:97` | `usable_of_sat {nA : Nat} {X : JS} {s : Ern.MemoryModel.Access.S3} {ρ : RoleMap} {q : Nat} (hg : GammaP nA X s ρ q) (h : JCtx.sat X (JCtx.nUsable nA q) = true) : s.Usable (ρ.p q)` | [propext, Quot.sound] |
| A402 | L5 | `Sound:105` | `init_of_sat {nA : Nat} {X : JS} {s : Ern.MemoryModel.Access.S3} {ρ : RoleMap} {q : Nat} (hg : GammaP nA X s ρ q) (h : JCtx.sat X (JCtx.nInit nA q) = true) : s.Usable (ρ.p q) ∧ s.I (ρ.p q) = Ern.MemoryModel.Access.InitSt.init` | [propext, Quot.sound] |
| A403 | L5 | `Sound:117` | `notInit_of_sat {nA : Nat} {X : JS} {s : Ern.MemoryModel.Access.S3} {ρ : RoleMap} {q : Nat} (hg : GammaP nA X s ρ q) (h : JCtx.sat X (JCtx.nNotInit nA q) = true) : s.Usable (ρ.p q) ∧ s.I (ρ.p q) ≠ Ern.MemoryModel.Access.InitSt.init` | [propext, Quot.sound] |
| A404 | L5 | `Sound:147` | `allN_cons {x : Option (List JCtx.Need)} {xs : List (Option (List JCtx.Need))} {ns : List JCtx.Need} (h : JCtx.allN (x :: xs) = some ns) : ∃ a b, x = some a ∧ JCtx.allN xs = some b ∧ ns = a ++ b` | [propext] |
| A405 | L5 | `Sound:157` | `allN_mem {xs : List (Option (List JCtx.Need))} {ns : List JCtx.Need} {x : Option (List JCtx.Need)} : JCtx.allN xs = some ns → x ∈ xs → ∃ c, x = some c ∧ ∀ (nd : JCtx.Need), nd ∈ c → nd ∈ ns` | [propext] |
| A406 | L5 | `Sound:167` | `mode_le_of_check (m a : AMode) (h : (m == AMode.modify && a == AMode.observe) = false) : m.toMode.le a.toMode` | [] |
| A407 | L5 | `Sound:175` | `exer_frame_sound (J : JCtx) (F : FS) {X : JS} {s : Ern.MemoryModel.Access.S3} {ρ : RoleMap} {k r : Nat} {m : AMode} {ns : List JCtx.Need} (h : J.exerN F (k + 1) r m = some ns) (hF : F.a.getD r HF.absent = HF.frame) (hs : ns.all (JCtx.sat X) = true) (hg : GammaA X s ρ r) (ha : AgreeA J F s ρ r) : s.ExercisableAt (ρ.a r) m.toMode` | [propext, Quot.sound] |
| A408 | L5 | `Sound:196` | `read_sound (J : JCtx) {n a : Nat} {ls : List Nat} {F : FS} {X : JS} {s : Ern.MemoryModel.Access.S3} {ρ : RoleMap} (hop : J.op n = POp.read a ls) (hfin : J.fin n = some F) (hok : J.okAt n X = true) (hg : Gamma J.S.nA J.S.nP X s ρ) (hl : ∀ (l : Nat), l ∈ ls → l < J.S.nP) : (∀ (l : Nat), l ∈ ls → s.Usable (ρ.p l) ∧ s.I (ρ.p l) = Ern.MemoryModel.Access.InitSt.init) ∧ (a < J.S.nA → F.a.getD a HF.absent = HF.frame → AgreeA J F s ρ a → s.ExercisableAt (ρ.a a) Ern.MemoryModel.Access.Mode.observe)` | [propext, Quot.sound] |
| A409 | L5 | `Sound:236` | `cA_ne_cP (nA r q : Nat) (hr : r < nA) : cA r ≠ cP nA q` | [propext, Quot.sound] |
| A410 | L5 | `Sound:239` | `releaseEff_P (s : Ern.MemoryModel.Access.S3) (x : Nat) : (Ern.MemoryModel.Access.releaseEff s x).P = s.P ∧ (Ern.MemoryModel.Access.releaseEff s x).I = s.I ∧ (Ern.MemoryModel.Access.releaseEff s x).F = s.F ∧ (Ern.MemoryModel.Access.releaseEff s x).dead = s.dead` | [propext] |
| A411 | L5 | `Sound:245` | `usable_congr {s t : Ern.MemoryModel.Access.S3} (hP : t.P = s.P) (hF : t.F = s.F) (hd : t.dead = s.dead) (q : Nat) : t.Usable q ↔ s.Usable q` | [propext] |
| A412 | L5 | `Sound:257` | `gamma_release {nA nP : Nat} {X : JS} {s : Ern.MemoryModel.Access.S3} {ρ : RoleMap} (hρ : ρ.InjA nA) (hg : Gamma nA nP X s ρ) {a : Nat} (ha : a < nA) (hact : s.Active (ρ.a a)) : Gamma nA nP (setC X (cA a) (ps 3 [aInactive])) (Ern.MemoryModel.Access.releaseEff s (ρ.a a)) ρ` | [propext, Quot.sound] |
| A413 | L5 | `Sound:289` | `getD_setPs (J : JCtx) (v m : Nat) (qs : List Nat) (X : JS) : List.getD (J.setPs X qs v) m [] = if (qs.any fun q => m == cP J.S.nA q) = true then ps 5 [v] else List.getD X m []` | [propext, Quot.sound] |
| A414 | L5 | `Sound:309` | `gamma_write (J : JCtx) {nP : Nat} {X : JS} {s : Ern.MemoryModel.Access.S3} {ρ : RoleMap} (hρ : ρ.InjP nP) (hg : Gamma J.S.nA nP X s ρ) {ls : List Nat} (hl : ∀ (q : Nat), q ∈ ls → q < nP) (hu : ∀ (q : Nat), q ∈ ls → s.Usable (ρ.p q)) : Gamma J.S.nA nP (J.setPs X ls pInit) (Ern.MemoryModel.Access.write3Eff s (List.map ρ.p ls)) ρ` | [propext, Quot.sound] |
| A415 | L5 témoin | `SoundWitnesses:73` | `SoundW.gamma_along_annex : SoundW.pathLen (Graph.ofLine Instances.sel) (Annex.aliases Instances.sel) = 8 ∧ SoundW.allGamma (Graph.ofLine Instances.sel) (Annex.aliases Instances.sel) = true ∧ SoundW.pathLen (Graph.ofLine SoundW.cyRead) (Annex.aliases SoundW.cyRead) = 13 ∧ SoundW.allGamma (Graph.ofLine SoundW.cyRead) (Annex.aliases SoundW.cyRead) = true ∧ SoundW.pathLen (Graph.ofLine SoundW.xfer) (Annex.aliases SoundW.xfer) = 13 ∧ SoundW.allGamma (Graph.ofLine SoundW.xfer) (Annex.aliases SoundW.xfer) = true` | [propext, Quot.sound] |
| A416 | L5 témoin | `SoundWitnesses:86` | `SoundW.gamma_shifted_fails : SoundW.gammaAt 1 (Graph.ofLine Instances.sel) (Annex.aliases Instances.sel) 1 = false` | [propext, Quot.sound] |
| A417 | L9 témoin | `ComposeWitnesses:22` | `ComposeW.judged_paths_run : judge Graphs.branch (Graphs.al Graphs.branch) = true ∧ Except.map Annex.ok (Graphs.pathOf Graphs.branch (Graphs.al Graphs.branch) [0]) = Except.ok true ∧ Except.map Annex.ok (Graphs.pathOf Graphs.branch (Graphs.al Graphs.branch) [1]) = Except.ok true ∧ judge Graphs.loop (Graphs.al Graphs.loop) = true ∧ Except.map Annex.ok (Graphs.pathOf Graphs.loop (Graphs.al Graphs.loop) [1]) = Except.ok true ∧ Except.map Annex.ok (Graphs.pathOf Graphs.loop (Graphs.al Graphs.loop) [0, 1]) = Except.ok true ∧ Except.map Annex.ok (Graphs.pathOf Graphs.loop (Graphs.al Graphs.loop) [0, 0, 0, 1]) = Except.ok true ∧ judge JudgeW.reinit JudgeW.none0 = true ∧ Except.map Annex.ok (Graphs.pathOf JudgeW.reinit JudgeW.none0 []) = Except.ok true ∧ judge JudgeW.relBoth JudgeW.none0 = true ∧ Except.map Annex.ok (Graphs.pathOf JudgeW.relBoth JudgeW.none0 [0]) = Except.ok true ∧ Except.map Annex.ok (Graphs.pathOf JudgeW.relBoth JudgeW.none0 [1]) = Except.ok true ∧ judge JudgeW.initBoth JudgeW.none0 = true ∧ Except.map Annex.ok (Graphs.pathOf JudgeW.initBoth JudgeW.none0 [0]) = Except.ok true ∧ Except.map Annex.ok (Graphs.pathOf JudgeW.initBoth JudgeW.none0 [1]) = Except.ok true` | [propext, Quot.sound] |
| A418 | L9 témoin | `ComposeWitnesses:40` | `ComposeW.release_twice_rejected : Annex.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [5] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 3]) = true ∧ Annex.ok (Annex.k3 ++ [Ern.Corpus.Op.derive 2 [5] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 3, Ern.Corpus.Op.release 3]) = false` | [propext, Quot.sound] |
| A419 | L9 témoin | `ComposeWitnesses:47` | `ComposeW.c2_modify_designated_refused : Annex.designated (Annex.c2 AMode.modify) = Except.ok (Annex.c2K Ern.MemoryModel.Access.Mode.modify ++ [Ern.Corpus.Op.derive 4 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) ∧ Annex.ok (Annex.c2K Ern.MemoryModel.Access.Mode.modify ++ [Ern.Corpus.Op.derive 4 [4] Ern.MemoryModel.Access.Mode.observe, Ern.Corpus.Op.release 6, Ern.Corpus.Op.release 4, Ern.Corpus.Op.release 3, Ern.Corpus.Op.free 2 7]) = true ∧ JudgeW.judgeL (Annex.c2 AMode.modify) = false` | [propext, Quot.sound] |
| A420 | L9 témoin | `ComposeWitnesses:63` | `ComposeW.opRel_toOp (L : Ern.MemoryModel.Arena.LState) (o : Ern.MemoryModel.Access.KernelOp) (r : Ern.MemoryModel.Access.Outcome3 Ern.MemoryModel.Arena.LState) : Ern.Corpus.OpRel Ern.ControlFlow.B2.Lot14.kB L (Annex.toOp o) r = Ern.Corpus.KRel (Ern.MemoryModel.Access.KernelOp.Step Ern.ControlFlow.B2.Lot14.kB o L.kern) L.arenas r` | [propext, Quot.sound] |
| A421 | L9 témoin | `ComposeWitnesses:69` | `ComposeW.krun_of_lrun (os : List Ern.MemoryModel.Access.KernelOp) (L L' : Ern.MemoryModel.Arena.LState) : Ern.Corpus.lrun Ern.ControlFlow.B2.Lot14.kB L (List.map Annex.toOp os) = some L' → KRun Ern.ControlFlow.B2.Lot14.kB L.kern os L'.kern` | [propext, Quot.sound] |
| A422 | L9 témoin | `ComposeWitnesses:86` | `ComposeW.reject_of_lstep (L : Ern.MemoryModel.Arena.LState) (o : Ern.MemoryModel.Access.KernelOp) (h : Ern.Corpus.lstep Ern.ControlFlow.B2.Lot14.kB L (Annex.toOp o) = Ern.MemoryModel.Access.Outcome3.reject) : Ern.MemoryModel.Access.KernelOp.Step Ern.ControlFlow.B2.Lot14.kB o L.kern Ern.MemoryModel.Access.Outcome3.reject` | [propext, Quot.sound] |
| A423 | L9 témoin | `ComposeWitnesses:112` | `ComposeW.compose_refuted : ¬ComposeB3 Ern.ControlFlow.B2.Lot14.kB` | [propext, Quot.sound] |

## 14. Commits de rapport

- Premier commit de rapport : `82ac186073f80384bf877e8b478c5aa93f0c662f`.
- Second commit de rapport : `4770346d285024f0b474f219e92af0779f0c80c0`.
- Troisième commit de rapport : celui qui enregistre la décision du propriétaire sur la lecture 15. Un commit ne peut pas contenir son propre SHA ; il est donné par `git log -1 --format=%H -- formal/reports/spec3-b3.md`.
