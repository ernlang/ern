# Spec 2 v0.1 : reconstruction Lean de la candidate

Rapport de livraison, 7 décembre 2026. Branche `formal/spec2-v0.1`, locale ; aucun merge, push, PR ni étiquette.

Document de référence : `ERN_Concurrency_Model_Specification_v0.1_Candidate.md`, hors dépôt, jamais commité ; empreinte SHA-256 vérifiée avant le travail : `4d414cac84f0122fa1dab67559dd8023102439439640a376ec203d8fc9df17f1`.

Correction reconstruite : le conjoint 6 de `EventConsistent` passe de `acyclic(po ∪ rf)` à `acyclic(po ∪ sw ∪ rf)` (C34.6). L'ancienne condition reste définie (`Graph.NoThinAir`) comme condition comparative. Rien d'autre ne change dans le modèle. Aucun cas d'arrêt n'a été rencontré. Après la première livraison, deux théorèmes ont été ajoutés à la demande : le conjoint 6 sur les projections de `Ga` et `Gpt` (§7, §9).

## 1. État Git et build

| Élément | Valeur |
|---|---|
| Commit de base | `9cc731c0ce9666904e888d265b0bab341c6c0f7f` |
| Tête de code | `dc79d61ea776b9f3fb48488963c8b49dcba4c1d0` |
| Arbre de la tête de code | `03cf1bfbf331664743433b55c86bf2c666184667` |
| Correctif | `/Users/guygouri/Downloads/spec2-v0.1.patch`, SHA-256 `e37872034185b6222a49e3b573f1c03855bc811d0196f6611442a1cf17085cac` |
| Sortie de la comparaison | `/Users/guygouri/Downloads/spec2-v0.1.exactdiff.tsv`, SHA-256 `9af3c78b8f36ad0de7dfeab41f5fc08f94570c9421def5000c3d387a7c8bdf4c` |

Le correctif est `git diff --binary 9cc731c0ce9666904e888d265b0bab341c6c0f7f dc79d61`. Contrôle : arbre de travail détaché propre sur `9cc731c`, `git apply --binary --check` puis `git apply --binary`, `git add -A`, `git write-tree` → `03cf1bfbf331664743433b55c86bf2c666184667`, égal à `git rev-parse dc79d61^{tree}`. Cet arbre de contrôle a été retiré.

La sortie de la comparaison a été produite sur la tête de code `dc79d61`, contre une base recompilée (116 tâches, 0 avertissement). Par rapport à celle de la première livraison (tête `0b7d4f1`), elle n'a que des ajouts : 8 déclarations N de `Rc11Witnesses` (les deux théorèmes et six auxiliaires `match`) et 4 origines (`ga_frag`, `ga_proj`, `gpt_frag`, `gpt_proj`). Aucune ligne de classe ou d'origine n'a changé ni disparu ; seuls les comptes des lignes de synthèse changent.

Commits de code, de la base à la tête :

```
5a0440f feat(concurrency-model): make acyclic(po ∪ sw ∪ rf) conjunct 6 of EventConsistent
5e4039e refactor(concurrency-model): prove pair_ordered and no_race without classical case splits
d374a3f feat(concurrency-model): prove the restricted comparison and causal well-foundedness of conjunct 6
a34992f feat(concurrency-model): add witness CC, a cycle of po, sw and rf through context creation
6af3e8b feat(concurrency-model): add an encapsulated trace whose graph has a po, sw and rf cycle
4d09755 test(corpus): add case R60, a trace rejected by the consistency of its event graph alone
598640f docs(concurrency-model): state what the RC11 projection witnesses establish for conjunct 6
0b7d4f1 docs(concurrency-model): cite the clauses of the new declarations without one
dc79d61 feat(concurrency-model): prove conjunct 6 on the RC11 projections of Ga and Gpt
```

Le rapport est commité seul, après la tête de code. Une première version (`6a67514`) suivait `0b7d4f1`. Elle a été retirée de la branche, qui n'a jamais été poussée, pour que le rapport reste après le code ajouté en `dc79d61`.

`git diff --name-status 9cc731c0ce9666904e888d265b0bab341c6c0f7f dc79d61` :

```
M	formal/Ern.lean
M	formal/Ern/ConcurrencyModel/ControllerGraph.lean
A	formal/Ern/ConcurrencyModel/EventCausalCycle.lean
M	formal/Ern/ConcurrencyModel/EventDecide.lean
M	formal/Ern/ConcurrencyModel/EventErasure.lean
M	formal/Ern/ConcurrencyModel/EventFinitePast.lean
M	formal/Ern/ConcurrencyModel/EventFinitePastWitnesses.lean
M	formal/Ern/ConcurrencyModel/EventGraph.lean
M	formal/Ern/ConcurrencyModel/EventInfinite.lean
M	formal/Ern/ConcurrencyModel/EventLemmas.lean
M	formal/Ern/ConcurrencyModel/EventWitnesses.lean
M	formal/Ern/ConcurrencyModel/ExportedObligations.lean
M	formal/Ern/ConcurrencyModel/Rc11Projection.lean
M	formal/Ern/ConcurrencyModel/Rc11Witnesses.lean
M	formal/Ern/ConcurrencyModel/SafeTrace.lean
A	formal/Ern/ConcurrencyModel/WitnessSafeCycle.lean
M	formal/Ern/Corpus/ConcurrencySafe.lean
```

Tous les fichiers touchés sont dans le périmètre (`formal/Ern/ConcurrencyModel/`, `formal/Ern/Corpus/`, imports de `formal/Ern.lean`). `git status --short` à la tête de code : vide.

Build :

| | Base (`9cc731c`, arbre de travail détaché hors dépôt) | Tête de code (`dc79d61`) |
|---|---|---|
| Commande | `lake build` complet dans `formal/` | `lake build` complet dans `formal/`, après suppression de `.lake/build` |
| Tâches | 116 | 118 |
| Avertissements | 0 | 0 |
| Durée | 3 min 32 s | 3 min 21 s |

Fichiers d'environnement (SHA-256), identiques octet pour octet :

| Fichier | Base | Tête |
|---|---|---|
| `formal/lean-toolchain` (`leanprover/lean4:v4.35.0`) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` | idem |
| `formal/lake-manifest.json` | `b59eecd6b09c40c7a45e650437dadc9d25b3917911c48772a288eabc412d0847` | idem |
| `formal/lakefile.toml` | `4e5bbb4a601061edfdad9be81b7d2643d223cf02bd10c988c4c45a5b11220697` | idem |

## 2. Inventaire

Lignes de synthèse du script (`lake env lean --run exactdiff.lean <base>/formal . --lists`, code de sortie 0), telles quelles :

```
constants: base 80865, head 80989; declarations Ern.*: base 14893, head 15017
N: 124 (not auxiliary: 55)
M: 26 (not auxiliary: 16)
Mt: 0 (not auxiliary: 0)
A: 170 (not auxiliary: 106)
U: 14697 (not auxiliary: 9524)
R: 0 (not auxiliary: 0)
U identical up to bound names or binder annotations only: 0
declarations whose module changed: 1
external constants: changed 0, only in head 0, only in base 0
axiom constants present in the head environment: #[isScalarObj, lcAny, lcCast, lcErased, lcProof, lcUnreachable, lcVoid, propext, sorryAx, Classical.choice, Quot.lcInv, Quot.sound]
N, M, A with an axiom outside the allowed set: 0 #[]
N, M, A using an external carrier directly: 0 #[]
N, M, A where the two axiom computations disagree: 0 #[]
N, M, A depending on Classical.choice: 222
origins (U declarations carrying Classical.choice, used directly by N, M, A): 440 (not auxiliary: 49)
```

La ligne « axiom constants present in the head environment » énumère les axiomes déclarés dans l'environnement (dont `sorryAx`, déclaré par le cœur de Lean) ; elle ne dit pas qu'ils sont employés. L'emploi est la règle 1 (§3).

### Déclarations N hors auxiliaires (55), par module

- `EventCausalCycle` (9) : `Events.Witness.CC`, `Events.Witness.CCt`, `Events.Witness.cc_cycle`, `Events.Witness.cc_edges`, `Events.Witness.cc_finitePast`, `Events.Witness.cc_noRace`, `Events.Witness.cc_verdict`, `Events.Witness.cct_consistent`, `Events.Witness.cct_noRace`
- `EventDecide` (2) : `Events.Graph.instDecidableNoThinAirERN`, `Events.Graph.instDecidableRelPoSwRf`
- `EventErasure` (2) : `Events.Graph.erasePure_noThinAirERN_iff`, `Events.Graph.erase_noThinAirERN_iff`
- `EventFinitePast` (4) : `Events.Graph.acc_of_bounded`, `Events.Graph.noThinAirERN_iff_noThinAir`, `Events.Graph.tg_rf_of_chain`, `Events.Graph.wf_causal`
- `EventFinitePastWitnesses` (1) : `Events.G2.po_of_poSwRf_cycle`
- `EventGraph` (1) : `Events.Graph.NoThinAirERN`
- `EventLemmas` (4) : `Events.Graph.hbIrrefl_of_noThinAirERN`, `Events.Graph.noThinAir_of_noThinAirERN`, `Events.Graph.tg_poRf_of_not_sw`, `Events.Graph.tg_poSwRf`
- `Rc11Projection` (2) : `Rc11.Graph.proj_noThinAirERN`, `Rc11.Graph.sw_sbrf`
- `Rc11Witnesses` (2) : `Rc11.ga_proj_noThinAirERN`, `Rc11.gpt_proj_noThinAirERN`
- `WitnessSafeCycle` (26) : `scD`, `scG`, `scInit`, `scK`, `scL`, `scS1`, `scS10`, `scS2`, `scS3`, `scS5`, `scS6`, `scS7`, `scS9`, `scSid`, `sc_corresponds`, `sc_cycle`, `sc_edges`, `sc_run`, `sctD`, `sctG`, `sctL`, `sct_corresponds`, `sct_run`, `scσ`, `witness_cc_unsafe`, `witness_cct_safe`
- `Corpus.ConcurrencySafe` (2) : `R60`, `R60_twin`

### Déclarations M hors auxiliaires (16)

| Déclaration | Module | Texte modifié |
|---|---|---|
| `controller_graph` | `ControllerGraph` | oui : bloc `hnta`, trois branches |
| `Events.Graph.instDecidableEventConsistent` | `EventDecide` | non : `by unfold EventConsistent; infer_instance` déplie la conjonction, qui contient désormais `NoThinAirERN` |
| `Events.Graph.erasePure_consistent_iff` | `EventErasure` | oui : conjoint 6 par `erasePure_noThinAirERN_iff` |
| `Events.Graph.induced_judgments` | `EventFinitePast` | oui : conjoint 6, trois branches |
| `Events.G4.consistent` | `EventFinitePastWitnesses` | oui : conjoint 6 |
| `Events.witness_g2` | `EventFinitePastWitnesses` | oui : une ligne (conjoint 6) |
| `Events.witness_g3` | `EventFinitePastWitnesses` | oui : conjoint 6 |
| `Events.Graph.EventConsistent` | `EventGraph` | oui : conjoint 6 |
| `Events.Infinite.infinite_consistent` | `EventInfinite` | oui : conjoint 6 ; `-Nat.right_eq_add` dans deux `simp_all` |
| `Events.Infinite.infinite_not_finiteBetween` | `EventInfinite` | non : `obtain ⟨h1, h2, h3, -⟩ := infinite_consistent` ; le terme élaboré épelle la conjonction |
| `Events.Witness.Verdict` | `EventWitnesses` | oui : sixième conjoint sur `NoThinAirERN` |
| `Events.Witness.t13_erased_verdict` | `EventWitnesses` | oui : `erasePure_noThinAirERN_iff` |
| `Rc11.Graph.proj_consistent` | `Rc11Projection` | oui : `proj_noThinAirERN` |
| `no_race` | `SafeTrace` | oui : disjonction de cas constructive |
| `pair_ordered` | `SafeTrace` | oui : `by_cases` sur `IncompatModify` |
| `witness_w7` | `WitnessLock` | non : `hc.1`, `hc.2.2.1` projettent des conjoints de `EventConsistent` |

M auxiliaires (10) : `Events.Witness.tN_verdict._proof_1_1` pour `t2`, `t3`, `t4`, `t5`, `t6`, `t7`, `t8`, `t10`, `t13`, `t15a` (leur valeur contient `Verdict` déplié ; leur type est inchangé).

### Déclarations A hors auxiliaires (106), par module

- `EventErasure` (1) : `Events.NecessityMo.necessity_mo`
- `EventFinitePastWitnesses` (2) : `Events.witness_g1`, `Events.witness_g4`
- `EventWitnesses` (26) : `Events.Witness.t10_verdict`, `Events.Witness.t10t_consistent`, `Events.Witness.t11_consistent`, `Events.Witness.t12_consistent`, `Events.Witness.t13_verdict`, `Events.Witness.t14_consistent`, `Events.Witness.t14_erased_consistent`, `Events.Witness.t15_consistent`, `Events.Witness.t15a_verdict`, `Events.Witness.t1_consistent`, `Events.Witness.t1_erased_consistent`, `Events.Witness.t2_verdict`, `Events.Witness.t2t_consistent`, `Events.Witness.t3_verdict`, `Events.Witness.t3t_consistent`, `Events.Witness.t4_verdict`, `Events.Witness.t4t_consistent`, `Events.Witness.t5_verdict`, `Events.Witness.t5t_consistent`, `Events.Witness.t6_verdict`, `Events.Witness.t6t_consistent`, `Events.Witness.t7_verdict`, `Events.Witness.t7t_consistent`, `Events.Witness.t8_verdict`, `Events.Witness.t8t_consistent`, `Events.Witness.t9_consistent`
- `Rc11Witnesses` (3) : `Rc11.gc_proj`, `Rc11.gp_b`, `Rc11.gp_proj`
- `SafeTrace` (26) : `SafeConcurrentTrace`, `SafeConcurrentTrace.casesOn`, `SafeConcurrentTrace.confinedExcl`, `SafeConcurrentTrace.confinedHandoff`, `SafeConcurrentTrace.consistent`, `SafeConcurrentTrace.encapsulated`, `SafeConcurrentTrace.finitePast`, `SafeConcurrentTrace.handoff`, `SafeConcurrentTrace.inherited`, `SafeConcurrentTrace.lifecycle`, `SafeConcurrentTrace.lifetime`, `SafeConcurrentTrace.lockOrder`, `SafeConcurrentTrace.mk`, `SafeConcurrentTrace.orderLegal`, `SafeConcurrentTrace.ordinary`, `SafeConcurrentTrace.rec`, `SafeConcurrentTrace.recOn`, `SafeConcurrentTrace.run`, `SafeConcurrentTrace.stepOrders`, `SafeConcurrentTrace.synchronized`, `SafeConcurrentTrace.unitLeaf`, `pair_confined`, `pair_covered`, `pair_exclusive`, `pair_exhaustive`, `pair_synchronized`
- `WitnessHandoff` (6) : `witness_w1`, `witness_w2`, `witness_w3`, `witness_w4`, `witness_w5`, `witness_w6`
- `WitnessLock` (3) : `witness_w10`, `witness_w8`, `witness_w9`
- `WitnessRoles` (1) : `witness_roles`
- `WitnessSafe` (6) : `witness_s1`, `witness_s2_w2`, `witness_s2_w7`, `witness_s3_w10`, `witness_s3_w8`, `witness_s3_w9`
- `WitnessSafeShared` (10) : `witness_s4`, `witness_s4_twin`, `witness_s5`, `witness_s5_twin`, `witness_s6`, `witness_s6_twin`, `witness_s7`, `witness_s7_twin`, `witness_s8`, `witness_s8_twin`
- `Corpus.ConcurrencyExec` (8) : `R46`, `R46_twin`, `R47`, `R47_twin`, `R48`, `R48_twin`, `r48T_consistent`, `r48T_safe`
- `Corpus.ConcurrencySafe` (14) : `R49`, `R49_twin`, `R50`, `R50_twin`, `R51`, `R51_twin`, `R52`, `R53`, `R54`, `R55`, `R55_twin`, `R56`, `R57`, `R58`

### Retraits

R est vide, auxiliaires comprises.

### Déclarations M ou A hors cône

Le cône de la base est recalculé sur l'environnement de la base (clôture inverse par dépendances directes) : 173 déclarations dépendent de `EventConsistent`, dont 109 hors auxiliaires, dans 17 modules ; 21 de `Witness.Verdict` ; 194 de l'une ou de l'autre. Ce sont les repères du brief. Les 26 M et 170 A font 196 déclarations : les 194 du cône, toutes M ou A (aucune n'est restée U), et les deux racines elles-mêmes, `Events.Graph.EventConsistent` et `Events.Witness.Verdict`, les deux définitions dont la règle de conservation prévoit que la valeur change. Aucune autre déclaration M ou A n'est hors cône.

Les six déclarations de la base, hors auxiliaires, qui dépendent de `NoThinAir` hors du cône sont U : `Graph.erase_noThinAir_iff`, `Graph.erasePure_noThinAir_iff`, `Graph.instDecidableNoThinAir`, `Rc11.Graph.proj_noThinAir`, `Rc11.ga_proj`, `Rc11.gpt_proj` (aucune ligne N, M, A ou R de la sortie). Cinq d'entre elles ont une docstring modifiée (liste ci-dessous) ; elles restent U, la docstring n'étant pas un champ de `ConstantInfo`.

Une déclaration a changé de module : `Events.Graph.PoSwRf`, déplacée de `EventFinitePast` à `EventGraph`, nom, définition et docstring inchangés ; elle est U.

### Docstrings de la base modifiées

| Module | Docstring | Changement |
|---|---|---|
| `EventGraph` | `Graph.NoThinAir` | « Conjunct 6 … (C34.6) » devient la condition comparative `NoThinAir_RC11` de C34, qui n'est plus un conjoint |
| `EventErasure` | `Graph.erase_noThinAir_iff` | « Conjunct 6 (C34.6) » devient la condition comparative de C34 |
| `EventErasure` | `Graph.erasePure_noThinAir_iff` | « Theorem 10c, conjunct 6 » devient la condition comparative sous l'effacement |
| `EventFinitePast` | en-tête du module | deux puces : R03 et R11 |
| `EventLemmas` | en-tête du module | implications du conjoint 6 (conjoint 5, condition comparative) |
| `ExportedObligations` | `OB-C19` | `erasePure_noThinAir_iff` remplacé par `erasePure_noThinAirERN_iff` dans la liste des énoncés par conjoint |
| `ExportedObligations` | `OB-C22` | titre et puce : `NoThinAir_ERN`, `NoThinAirERN` conjoint de `EventConsistent` |
| `Rc11Projection` | `Rc11.Graph.proj_noThinAir` | « Conjunct 6 of the image » devient la condition comparative de l'image |
| `Rc11Projection` | `Rc11.Graph.proj_consistent` | conjoint 6 : `coherencermw`, `atomicity` et `no-thin-air` |
| `Rc11Witnesses` | en-tête, puces (a) et (b) et dernière phrase | « rejected by conjunct 7 alone » et « rejected by conjunct 4 alone » renvoient aux théorèmes qui l'établissent (`ga_proj` et `ga_proj_noThinAirERN`, `gpt_proj` et `gpt_proj_noThinAirERN`) ; le conjoint 6 des projections est obtenu par la comparaison restreinte, non par évaluation |
| `Rc11Witnesses` | `Rc11.ga_proj` | « rejected by conjunct 7 alone: conjuncts 1 to 6 hold » devient : conjoints 1 à 5 et condition comparative, `SCConsistent` faux |
| `Rc11Witnesses` | `Rc11.gpt_proj` | « rejected by conjunct 4 alone » devient : conjoint 4 faux, conjoints 1 à 3, 5, 7 et condition comparative vrais |
| `Corpus/ConcurrencySafe` | en-tête du module | plage de cas `R49`–`R58` et `R60` ; puce sur `R60` |

## 3. Audit

Règles appliquées à toute déclaration N, M ou A, auxiliaires comprises.

| Règle | Résultat | Preuve |
|---|---|---|
| 1. Axiomes | conforme | « N, M, A with an axiom outside the allowed set: 0 » ; « the two axiom computations disagree: 0 » |
| 2. Provenance | conforme | « N, M, A using an external carrier directly: 0 » ; `Classical.choice` n'entre que par 440 origines U (49 hors auxiliaires) |
| 3. Types | conforme | « Mt: 0 (not auxiliary: 0) » |
| 4. Retraits | conforme | « R: 0 (not auxiliary: 0) » |
| 5. Hors cône | conforme | seules les deux racines `EventConsistent` et `Verdict` (§2) |
| 6. Environnement | conforme | « external constants: changed 0, only in head 0, only in base 0 » ; aucun import hors `Ern` ajouté |
| 7. Identité stricte | conforme | « U identical up to bound names or binder annotations only: 0 » |

Règle 7 : une première version de `witness_g2` décalait de 1 les numéros d'hygiène des noms liés de trois auxiliaires restées U (`witness_g2._proof_1_10`, `witness_g2.match_1_8`, `witness_g2.match_1_11`). Le compteur de portées de macro d'une déclaration dépend du nombre d'arguments explicites des applications élaborées avant ses auxiliaires. La forme retenue garde le `refine` de la base et le bloc du conjoint 6 à l'identique, sauf sa dernière ligne, qui applique un lemme à trois arguments explicites (`G2.po_of_poSwRf_cycle key x h`, au lieu de `key x x h`) ; le compteur reprend la valeur de la base (849 après ce bloc, mesuré par une sonde dans les deux environnements).

Seconde méthode, indépendante : relevé par empreintes (`Expr.hash` du type et de la valeur, sorte, univers) et dépendances directes `Ern.*` sur la base et sur la tête, classes recalculées par clôture. Elle rend N 124, M 26, Mt 0, A 170, U 14 697, R 0 : 0 désaccord avec la comparaison exacte, aucune porteuse directe.

`grep` d'`AGENTS.md` (`grep -rnE '\b(sorry|admit|native_decide)\b|^\s*axiom\b' --include='*.lean' --exclude-dir=.lake .`, à la racine du dépôt) : aucune ligne. `grep -rn 'noncomputable' formal/Ern/ConcurrencyModel/ formal/Ern/Corpus/` : 0 ligne, comme à la base.

### Origines de `Classical.choice` hors auxiliaires (49)

Déclarations U, porteuses de `Classical.choice`, employées directement par une déclaration N, M ou A :

- `Controller` (2) : `grant_invariant`, `lock_order`
- `Corpus.ConcurrencyExec` (7) : `r48T_confined`, `r48T_handoff`, `r48T_lifetime`, `r48T_lock`, `r48T_q2`, `r48T_q3`, `r48T_sync`
- `Corpus.ConcurrencySafe` (3) : `r50D`, `r50TD`, `r57D`
- `EventDecide` (9) : `Events.instDecidableRelFinMoToGraph`, `Events.instDecidableRelFinRfToGraph`, `Events.Enum.decTransGen`, `Events.Graph.instDecidableCoherence`, `Events.Graph.instDecidableConflictOfDecidableEq`, `Events.Graph.instDecidableHbIrrefl`, `Events.Graph.instDecidableRace`, `Events.Graph.instDecidableRelHB`, `Events.Graph.instDecidableSCConsistent`
- `EventErasure` (5) : `Events.tg_cycle`, `Events.tg_restrict_iff`, `Events.Graph.erasePure_coherence_iff`, `Events.Graph.erasePure_hbIrrefl_iff`, `Events.Graph.erasePure_scConsistent_iff`
- `EventFinitePast` (2) : `Events.Graph.between_mem`, `Events.Graph.rsMember_iff_chain_fcp`
- `EventLemmas` (1) : `Events.Graph.chain_iff`
- `LossMarker` (2) : `loss_marker_confined`, `loss_marker_modify`
- `Rc11Projection` (6) : `Rc11.Graph.proj_coherence`, `Rc11.Graph.proj_hbIrrefl`, `Rc11.Graph.proj_rfWF`, `Rc11.Graph.proj_rmwAtomic`, `Rc11.Graph.proj_scConsistent`, `Rc11.Graph.proj_sw`
- `Rc11Witnesses` (11) : `Rc11.ga_frag`, `Rc11.ga_proj`, `Rc11.gc_frag`, `Rc11.gp_frag`, `Rc11.gp_rc11`, `Rc11.gpt_frag`, `Rc11.gpt_proj`, `Rc11.instDecidableRelFinMoToGraph`, `Rc11.instDecidableRelFinOfNatNatMoGp`, `Rc11.instDecidableRelFinOfNatNatRfGp`, `Rc11.instDecidableRelFinRfToGraph`
- `WitnessExec` (1) : `realizes_of_check`

### Les trois déclarations reprouvées

| Déclaration | `#print axioms`, base | `#print axioms`, tête | Porteuse externe directe, base | tête |
|---|---|---|---|---|
| `no_race` | `[propext, Classical.choice, Quot.sound]` | `[propext, Classical.choice, Quot.sound]` | `Classical.propDecidable` | aucune |
| `pair_ordered` | `[propext, Classical.choice, Quot.sound]` | `[propext, Classical.choice, Quot.sound]` | `Classical.propDecidable` | aucune |
| `Events.Infinite.infinite_consistent` | `[propext, Classical.choice, Quot.sound]` | `[propext, Quot.sound]` | `Nat.right_eq_add._simp_1` | aucune |

Énoncés inchangés (Mt = 0) ; les trois sont M. Pour `no_race` et `pair_ordered`, `Classical.choice` reste : il vient des déclarations qu'elles emploient, et n'entre que par des origines U (règle 2). Ce que la règle 2 exige est obtenu : aucune porteuse externe n'est employée directement.

- `no_race` : le but est `False` ; `refine (fun h : ¬ (p ∨ ¬ p) => h (.inr fun hs => h (.inl hs))) ?_` puis `rintro (hs | hs)`, avec `p := D.sid a = D.sid d`. Les deux branches sont celles de la base.
- `pair_ordered` : `by_cases hx : IncompatModify (cap (σ i).1 (σ i).2.1 (ctxAt lbls i) x.leaf) (usedMode ks σ lbls j y)`, forme dépliée de `ExclusivePair`, décidée par l'instance de `Capability`.
- `infinite_consistent` : `simp_all [G, rf, -Nat.right_eq_add] <;> omega` dans les deux branches concernées.

## 4. Critères

Énoncés élaborés par `#check`, axiomes par `#print axioms`, sur la tête de code `dc79d61` (sortie identique à celle de `0b7d4f1`). Les relevés de R08, R14 et du §6 ont été refaits sur `dc79d61` avec le même résultat.

**R01.** `@Graph.noThinAir_of_noThinAirERN : ∀ {E C U V S : Type} (G : Graph E C U V S), G.NoThinAirERN → G.NoThinAir`. Attendu : prouvé. Obtenu : prouvé (`EventLemmas`). Axiomes : `[propext]`.

**R02.** `@Graph.hbIrrefl_of_noThinAirERN : ∀ {E C U V S : Type} (G : Graph E C U V S), G.NoThinAirERN → G.HbIrrefl`. Attendu : prouvé. Obtenu : prouvé (`EventLemmas`). Axiomes : `[propext]`.

**R03.**

```
@Graph.noThinAirERN_iff_noThinAir : ∀ {E C U V S : Type} (G : Graph E C U V S),
  G.RfWF →
    G.MoTotal →
      G.RmwAtomic →
        G.FiniteCausalPast →
          (∀ (e : E) (c : C), G.sync? e ≠ some (SyncRole.spawn c) ∧ G.sync? e ≠ some (SyncRole.complete c)) →
            (G.NoThinAirERN ↔ G.NoThinAir)
```

Attendu : prouvé, sans autre hypothèse. Obtenu : prouvé (`EventFinitePast`), avec exactement ces cinq hypothèses. Sens direct : R01. Sens réciproque : une arête `sw` de source atomique va de la tête au lecteur, par `rf`, d'un membre de sa séquence de libération ; si le membre n'est pas la tête, `rsMember_iff_chain_fcp` (conjoints 1 à 3 et passé causal fini) en fait une chaîne `rf` (`tg_rf_of_chain`) ; les deux autres sources sont exclues par l'hypothèse sur `spawn` et `complete`. Axiomes : `[propext, Classical.choice, Quot.sound]`, `Classical.choice` hérité de `rsMember_iff_chain_fcp` (U).

**R04.** `cc_verdict : Verdict CC.toGraph true true true true true false true`. Attendu : prouvé. Obtenu : prouvé par `decide +kernel` (`EventCausalCycle`). Axiomes : `[propext, Classical.choice, Quot.sound]`.

**R05.** `cct_consistent : CCt.toGraph.EventConsistent`. Attendu : prouvé. Obtenu : prouvé par `decide +kernel`. Axiomes : `[propext, Classical.choice, Quot.sound]`.

`CC` et `CCt` sont ceux de l'investigation, à l'identique ; sont repris `cc_finitePast` (`[propext]`), `cc_noRace`, `cc_edges`, `cc_cycle`, `cct_noRace` (`[propext, Classical.choice, Quot.sound]`). `cc_consistent` n'existe pas.

**R06.**

```
@witness_cc_unsafe : ∀ {pm : ProviderMeta} (D : AccessData scG.toGraph scL scK),
  ¬SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ scL scG.toGraph scK D
```

Attendu : prouvé. Obtenu : prouvé (`WitnessSafeCycle`) : `fun _ h => h.consistent.2.2.2.2.2.1 6 sc_cycle`. Axiomes : `[propext, Classical.choice, Quot.sound]`. `scσ`, `scL`, `scG`, `scK` sont ceux de l'investigation, écritures initiales comprises ; sont repris `sc_run` et `sc_corresponds` (`[propext, Quot.sound]`), `sc_edges` et `sc_cycle` (`[propext, Classical.choice, Quot.sound]`).

**R07.**

```
@witness_cct_safe : ∀ {pm : ProviderMeta},
  SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD ∧
    CorrQ1 sctG.toGraph sctL scK sctD ∧
      CorrQ2 kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD ∧
        CorrQ3 sctD ∧
          CorrQ4 kAtomic mutexLayout refOrders scσ sctL scK ∧
            CtlAtomic kAtomic mutexLayout scσ sctL ∧ ∀ (a b : Fin 16), ¬sctG.toGraph.Race a b
```

Attendu : prouvé. Obtenu : prouvé ; l'absence de course vient de 14d (`no_race`). Axiomes : `[propext, Classical.choice, Quot.sound]`. La jumelle a les mêmes étapes et les mêmes états (`scσ`, `scK`) ; ses étiquettes `sctL` ne diffèrent de `scL` que par la valeur lue (0) ; dans `sctG`, chaque lecture lit l'écriture initiale de son unité, toutes valeurs à 0, comme `CCt`.

**R08.** Attendu : tous conservés, énoncés identiques. Obtenu : Mt = 0 et R = 0 sur les 14 893 déclarations de la base, et le build complet de la tête réussit : chaque théorème de la base garde son type et se prouve. Contrôle par relevé : le relevé des théorèmes dont l'énoncé, hors binders `Bool` ou `ProviderMeta`, est clos et mentionne `EventConsistent` en compte 59 dans la base. Les 59 sont présents dans la tête, avec le même énoncé. La tête en ajoute deux, `cct_consistent` et `R60`. Ce relevé compte des théorèmes, non des graphes : `R56`, par exemple, en porte deux. Je n'ai pas refait le décompte de 66.

**R09.** Les onze `tN_verdict` : `t2_verdict`, `t3_verdict`, `t4_verdict`, `t5_verdict`, `t6_verdict`, `t7_verdict`, `t8_verdict`, `t10_verdict`, `t13_verdict`, `t15a_verdict`, `t13_erased_verdict`. Attendu : énoncés et booléens identiques. Obtenu : identiques (Mt = 0 ; les booléens font partie du type) ; tous se prouvent. Les dix premiers sont A, leurs auxiliaires `_proof_1_1` sont M ; `t13_erased_verdict` est M. Booléens : `t2 f t t t t t t`, `t3 t f t t t t t`, `t4 t t f t t t t`, `t5 t t t f t t t`, `t6 t t t t t f t`, `t7 t t t t t t f`, `t8 t t t f f f t`, `t10 t t t f t t t`, `t13 t t t t t t f`, `t15a t t f t t t t`, `t13_erased t t t t t t f`.

**R10.** Voir §5. Comparatifs `erase_noThinAir_iff`, `erasePure_noThinAir_iff`, `Rc11.Graph.proj_noThinAir` : U, cône compris. Généraux `controller_graph`, `Graph.erasePure_consistent_iff`, `Graph.induced_judgments`, `Rc11.Graph.proj_consistent` : M, énoncés identiques, reprouvés. Nouveaux `Graph.erase_noThinAirERN_iff`, `Graph.erasePure_noThinAirERN_iff`, `Rc11.Graph.proj_noThinAirERN` : prouvés, hypothèses au §5.

**R11.** `@Graph.wf_causal : ∀ {E C U V S : Type} (G : Graph E C U V S), G.NoThinAirERN → G.FiniteCausalPast → WellFounded (Relation.TransGen G.PoSwRf)`. Attendu : prouvé. Obtenu : prouvé (`EventFinitePast`), par récurrence sur la longueur de la liste des prédécesseurs (`acc_of_bounded`) : la liste est coupée au prédécesseur `d` (`List.append_of_mem`), sans égalité décidable. Axiomes : `[propext, Quot.sound]`.

**R12.** `lake build` : 0 avertissement ; les deux `grep` : conformes ; audit : les sept règles conformes (§3).

**R13.** `@Graph.instDecidableNoThinAirERN : … [DecidableEq U] → [Enum E] → [DecidableEq E] → [DecidableEq C] → [DecidableRel G.po] → [DecidableRel G.rf] → [DecidableRel G.mo] → Decidable G.NoThinAirERN` (N) et `@Graph.instDecidableEventConsistent : … → Decidable G.EventConsistent` (M, même signature que dans la base) : présentes (`EventDecide`). S'y ajoute `instDecidableRelPoSwRf`. Axiomes : `[propext, Classical.choice, Quot.sound]` pour les deux premières.

**R14.** Les énoncés de la base qui concluent `FiniteCausalPast` : 29 déclarations de la base ont `FiniteCausalPast` dans leur conclusion. Le relevé est le même parcours qu'au §6.

- `Graph.erasePure_finiteCausalPast` et `Graph.finiteCausalPast_of_finite`.
- `witness_g1` à `witness_g4` : `g1` et `g3` le nient ; `g4` le nie de `G4.G` et l'affirme de son effacement.
- `SafeConcurrentTrace.finitePast` et `finitePast_fin`.
- `witness_s1`, `witness_s3_w8`, `witness_s3_w10` et `witness_s4` à `witness_s8`.
- `R46` à `R58`.

Trois autres ne l'ont qu'en hypothèse : `exists_closed_extension`, `past_bound` et `rsMember_iff_chain_fcp`. `Graph.FiniteCausalPast` et `Graph.PoSwRf` sont U. La tête ajoute `cc_finitePast` et `R60` en conclusion, `noThinAirERN_iff_noThinAir` et `wf_causal` en hypothèse. Attendu : inchangés. Obtenu : inchangés (Mt = 0).

## 5. Théorèmes généraux

Les énoncés de la base et de la tête des sept théorèmes existants sont identiques (Mt = 0) ; ils sont reproduits une fois.

**`Graph.erase_noThinAir_iff`** (classe U).

```
∀ {E C U V S : Type} (G : Graph E C U V S) {X : E → Prop},
  (∀ (x y : E), G.rf x y → ¬X x ∧ ¬X y) → ((G.erase X).NoThinAir ↔ G.NoThinAir)
```

**`Graph.erasePure_noThinAir_iff`** (classe U).

```
∀ {E C U V S : Type} {G : Graph E C U V S}, G.RfAvoidsPure → (G.erasePure.NoThinAir ↔ G.NoThinAir)
```

**`Rc11.Graph.proj_noThinAir`** (classe U).

```
∀ {E T V : Type} {G : Rc11.Graph E T V} (hF : G.Frag), G.NoThinAir → (G.proj hF).NoThinAir
```

**`controller_graph`** (classe M ; texte modifié : `hnta : G.NoThinAirERN`, l'arête `sw` étant croissante par `hhb`).

```
∀ {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {σ : Nat → SC × SyncReg × ArenaReg}
  {lbls : List Label} {i x : Nat} {R : CtlOrders} {v₀ v₁ : Nat},
  EncapRun pm ks L σ lbls →
    ∀ {n c g : Nat},
      lbls[n]? = some (Label.newMutex c g) →
        CtlStep L σ lbls i x n →
          (∀ (k : Nat), n < k → ProtoOn lbls i k → ctlOf L (σ k) i = some x) →
            R.Legal →
              v₀ ≠ v₁ →
                Realizes (ctlGraph L σ lbls i x R v₀ v₁) L σ lbls (ctlK L σ lbls i x) i x R v₀ v₁ ∧
                  (ctlGraph L σ lbls i x R v₀ v₁).OrderLegal ∧
                    (ctlGraph L σ lbls i x R v₀ v₁).EventConsistent ∧
                      Corresponds (ctlGraph L σ lbls i x R v₀ v₁) σ lbls (ctlK L σ lbls i x)
```

**`Graph.erasePure_consistent_iff`** (classe M).

```
∀ {E C U V S : Type} {G : Graph E C U V S},
  G.RfAvoidsPure → G.MoAvoidsPure → (G.erasePure.EventConsistent ↔ G.EventConsistent)
```

**`Graph.induced_judgments`** (classe M).

```
∀ {E C U V S : Type} (G : Graph E C U V S),
  G.EventConsistent →
    ∀ {P : E → Prop},
      (∃ l, ∀ (x : E), P x → x ∈ l) →
        (∀ (e d : E), P e → G.PoSwRf d e → P d) →
          (∀ (a b : { e // P e }), (G.induced P).SW a b ↔ G.SW a.val b.val) ∧
            (∀ (a b : { e // P e }), (G.induced P).HB a b ↔ G.HB a.val b.val) ∧
              (∀ (a b : { e // P e }), (G.induced P).Race a b ↔ G.Race a.val b.val) ∧ (G.induced P).EventConsistent
```

**`Rc11.Graph.proj_consistent`** (classe M).

```
∀ {E T V : Type} {G : Rc11.Graph E T V} (hF : G.Frag), Finite E → G.ConsistentAm → (G.proj hF).EventConsistent
```

Les trois nouveaux (classe N, absents de la base) :

**`Graph.erase_noThinAirERN_iff`**

```
∀ {E C U V S : Type} (G : Graph E C U V S) {X : E → Prop},
  (∀ (e : E), X e → G.Pure e) → (∀ (x y : E), G.rf x y → ¬X x ∧ ¬X y) → ((G.erase X).NoThinAirERN ↔ G.NoThinAirERN)
```

Hypothèses : `X ⊆ Pure` (`hX`) et aucune arête `rf` n'a d'extrémité dans `X` (`hrf`). Justification : le comparatif `erase_noThinAir_iff` n'a besoin que de `hrf`, car une arête de `po ∪ rf` qui touche `X` est alors une arête `po`. Ici une arête `sw` peut toucher `X` ; `hX` l'exclut (`sw_not_pure`) et fait que `sw` entre événements survivants est inchangé (`erase_sw_iff`, qui la demande). C'est la prémisse de C29 sur les marqueurs effacés (C34, `OB-C26`).

**`Graph.erasePure_noThinAirERN_iff`**

```
∀ {E C U V S : Type} {G : Graph E C U V S}, G.RfAvoidsPure → (G.erasePure.NoThinAirERN ↔ G.NoThinAirERN)
```

Hypothèse : `RfAvoidsPure` seule, comme le comparatif ; `hX` est vraie pour `erasePure`. `MoAvoidsPure` n'est pas nécessaire. C'est la prémisse sur `rf` de C34 (paragraphe de l'effacement des marqueurs, `OB-C26`).

**`Rc11.Graph.proj_noThinAirERN`**

```
∀ {E T V : Type} {G : Rc11.Graph E T V} (hF : G.Frag),
  Finite E → G.CoherenceRmw → G.Atomicity → G.NoThinAir → (G.proj hF).NoThinAirERN
```

Hypothèses : finitude, `coherencermw`, `atomicity`, `no-thin-air` de RC11. Justification : l'image a des arêtes `sw` (source atomique) qui ne sont pas dans `po ∪ rf` ; `proj_sw` les ramène à des arêtes `sw` de RC11 sous la finitude, `coherencermw` et `atomicity` (les hypothèses déjà employées par `proj_scConsistent` pour le conjoint 7), et `sw_sbrf` envoie une arête `sw` de RC11 sur un chemin de `(sb | rf)+`, que `no-thin-air` rend acyclique. Les quatre hypothèses sont des conséquences des prémisses de `proj_consistent` (finitude et `ConsistentAm`) : l'énoncé de `proj_consistent` ne change pas.

## 6. Changements de sens

Classement par parcours du type des théorèmes M et A hors auxiliaires (114), sans dépliage : connecteurs `¬`, `∧`, `∨`, `↔`, `∃` et implications suivis, hypothèses = binders de sorte `Prop`. Une occurrence de `EventConsistent` (ou de `SafeConcurrentTrace`, qui le contient par son champ `consistent`) positive dans une hypothèse, donc négative dans l'énoncé entier, veut dire que l'hypothèse se renforce ; positive dans la conclusion, que la conclusion se renforce ; négative dans la conclusion (par exemple `¬ SafeConcurrentTrace`), que la conclusion s'affaiblit ; sous `↔`, les deux sens. Le renforcement vient du conjoint 6 : `NoThinAirERN` implique `NoThinAir` (R01), donc le nouveau `EventConsistent` implique l'ancien.

Résultat sur les 114 théorèmes. Une hypothèse qui se renforce restreint le domaine du théorème : `no_race` ne porte plus que sur les traces dont le graphe satisfait aussi le nouveau conjoint 6. Une conclusion qui se renforce dit davantage du même domaine.

**Théorèmes généraux (27).**

| Théorème | Hypothèse | Conclusion |
|---|---|---|
| `no_race` | se renforce (`SafeConcurrentTrace`) | inchangée (`¬ Race`) |
| `pair_confined`, `pair_covered`, `pair_exclusive`, `pair_exhaustive`, `pair_ordered`, `pair_synchronized` | se renforce (`SafeConcurrentTrace`) | inchangée |
| `SafeConcurrentTrace.run`, `.finitePast`, `.ordinary`, `.orderLegal`, `.stepOrders`, `.unitLeaf`, `.confinedExcl`, `.confinedHandoff`, `.synchronized`, `.inherited`, `.handoff`, `.lifetime`, `.lifecycle`, `.lockOrder`, `.encapsulated` (15 projections) | se renforce | inchangée |
| `SafeConcurrentTrace.consistent` | se renforce | se renforce |
| `Graph.induced_judgments` | se renforce (`G.EventConsistent`) | se renforce (`(G.induced P).EventConsistent`) |
| `controller_graph` | inchangée | se renforce |
| `Rc11.Graph.proj_consistent` | inchangée (`Finite E`, `ConsistentAm`) | se renforce |
| `Graph.erasePure_consistent_iff` | inchangée (`RfAvoidsPure`, `MoAvoidsPure`) | les deux membres de `↔` se renforcent : dans chaque sens, prémisse et conclusion se renforcent |

**Énoncés sur un graphe ou une trace fixés (75).** Aucune hypothèse ne mentionne `EventConsistent` ni `SafeConcurrentTrace`. Chacune de leurs conclusions se renforce.

- `EventConsistent` positif seulement (40) : `G4.consistent`, `witness_g1`, `witness_g2`, `witness_g3`, `witness_g4`, `Infinite.infinite_consistent`, `NecessityMo.necessity_mo`, `Witness.t1_consistent`, `Witness.t1_erased_consistent`, `Witness.t2t_consistent`, `Witness.t3t_consistent`, `Witness.t4t_consistent`, `Witness.t5t_consistent`, `Witness.t6t_consistent`, `Witness.t7t_consistent`, `Witness.t8t_consistent`, `Witness.t9_consistent`, `Witness.t10t_consistent`, `Witness.t11_consistent`, `Witness.t12_consistent`, `Witness.t14_consistent`, `Witness.t14_erased_consistent`, `Witness.t15_consistent`, `Rc11.gc_proj`, `Rc11.gp_b`, `Rc11.gp_proj`, `witness_roles`, `witness_w1` à `witness_w10`, `r48T_consistent`, `R52`, `R55`.
- `SafeConcurrentTrace` positif (16) : `witness_s2_w2`, `witness_s2_w7`, `witness_s3_w9`, `witness_s4_twin` à `witness_s8_twin`, `R46_twin` à `R51_twin`, `R55_twin`, `r48T_safe`.
- `EventConsistent` positif et `¬ SafeConcurrentTrace` dans la même conclusion (19) : `witness_s1`, `witness_s3_w8`, `witness_s3_w10`, `witness_s4` à `witness_s8`, `R46` à `R51`, `R53`, `R54`, `R56`, `R57`, `R58`.
  - Isolée, l'occurrence négative s'affaiblit.
  - Un relevé mécanique (`same.lean`) vérifie pour chacun des 19 que la conclusion affirme `EventConsistent` du graphe (même expression) que reçoit `SafeConcurrentTrace`.
  - Sous le nouveau `EventConsistent` de ce graphe, l'ancienne et la nouvelle `SafeConcurrentTrace` sont équivalentes : seul le champ `consistent` dépend de `EventConsistent`, les types des autres champs étant U.
  - La conclusion entière se renforce donc : elle implique l'ancienne.
  - Le rejet de ces traces ne vient pas du conjoint 6.

**Verdicts (11).** Leur type mentionne `Verdict` et non `EventConsistent`. Le sixième conjoint de `Verdict` est `NoThinAirERN ↔ c6 = true`.

- Avec `c6 = true`, le sixième conjoint passe de `NoThinAir` à `NoThinAirERN` et la conclusion se renforce. C'est le cas de neuf verdicts : `t2_verdict`, `t3_verdict`, `t4_verdict`, `t5_verdict`, `t7_verdict`, `t10_verdict`, `t13_verdict`, `t15a_verdict` et `t13_erased_verdict`.
- Avec `c6 = false`, le conjoint devient `¬ NoThinAirERN`, plus faible que `¬ NoThinAir`, et la conclusion s'affaiblit sur ce conjoint. C'est le cas de `t6_verdict` et `t8_verdict`.

**Hors classement (1).** `Infinite.infinite_not_finiteBetween` est M parce que son terme de preuve élaboré épelle la conjonction. Son énoncé, `¬ G.FiniteBetween () .h (.v n)`, ne mentionne ni `EventConsistent` ni `SafeConcurrentTrace`. Son sens ne change pas.

## 7. Témoins et corpus

### Source de `Ern/ConcurrencyModel/EventCausalCycle.lean`

```lean
import Ern.ConcurrencyModel.EventWitnesses
import Ern.ConcurrencyModel.EventFinitePast

/-!
# Witness CC: a cycle of `po ∪ sw ∪ rf` through context creation (C28, C31, C32.2, C34)

The graph `CC` and its twin `CCt`, in the format of the witness graphs of `EventWitnesses`
(`lg`, `ini`, `rd`, `wr`, `sy`). Each verdict is computed on the definitions of C34 by evaluation
(`decide +kernel`, through `EventDecide`). A witness establishes the non-vacuity of a conjunction;
it replaces no general proof.

Events of `CC`, numbered in the order given; `po` is that order within each context (C28):

* `c0`: `0` initial write of `x`, `1` initial write of `y`, `2` `spawn(c1)`, `3` `spawn(c3)`;
* `c1`: `4` `start(c1)`, `5` `R_rlx(x) = 42`, `6` `spawn(c2)`;
* `c2`: `7` `start(c2)`, `8` `W_rlx(y, 42)`;
* `c3`: `9` `start(c3)`, `10` `R_rlx(y) = 42`, `11` `spawn(c4)`;
* `c4`: `12` `start(c4)`, `13` `W_rlx(x, 42)`.

`rf`: `13 → 5`, `8 → 10`. `mo`: `0 → 13`, `1 → 8`. Units: `x = 0`, `y = 1`. The cycle goes through
the two `spawn` to `start` edges of `sw` (C32.2).
-/

namespace Ern.ConcurrencyModel.Events

namespace Witness

open Relation

/-! ## The graph `CC` -/

/-- The graph `CC` (C28, C31, C32.2): the reads of `c1` and `c3` read by `rf` the writes of the
contexts `c4` and `c2`, which `c3` and `c1` create after their reads. -/
def CC : ListGraph 14 (Fin 5) (Fin 2) Nat Unit := lg 14
  [ini 0 0, ini 0 1, sy 0 (.spawn 1), sy 0 (.spawn 3),
   sy 1 (.start 1), rd 1 0 .relaxed 42, sy 1 (.spawn 2),
   sy 2 (.start 2), wr 2 1 .relaxed 42,
   sy 3 (.start 3), rd 3 1 .relaxed 42, sy 3 (.spawn 4),
   sy 4 (.start 4), wr 4 0 .relaxed 42]
  [(13, 5), (8, 10)] [(0, 13), (1, 8)]

/-- **`CC`** (C34.6): rejected by conjunct 6 alone. -/
theorem cc_verdict : Verdict CC.toGraph true true true true true false true := by decide +kernel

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

/-- **`CC`** (C34.6, `Graph.PoSwRf`): the edges of `cc_edges` form a cycle of `po ∪ sw ∪ rf`
through the read of `x`. -/
theorem cc_cycle : TransGen CC.toGraph.PoSwRf 5 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := cc_edges
  exact (((((((TransGen.single (.inl h1)).tail (.inr (.inl h2))).tail (.inl h3)).tail
    (.inr (.inr h4))).tail (.inl h5)).tail (.inr (.inl h6))).tail (.inl h7)).tail (.inr (.inr h8))

/-! ## The twin `CCt` -/

/-- The twin `CCt` (C28, C31, C32.2): the events of `CC`, each read reading by `rf` the initial
write of its unit, every value `0`. -/
def CCt : ListGraph 14 (Fin 5) (Fin 2) Nat Unit := lg 14
  [ini 0 0, ini 0 1, sy 0 (.spawn 1), sy 0 (.spawn 3),
   sy 1 (.start 1), rd 1 0 .relaxed 0, sy 1 (.spawn 2),
   sy 2 (.start 2), wr 2 1 .relaxed 0,
   sy 3 (.start 3), rd 3 1 .relaxed 0, sy 3 (.spawn 4),
   sy 4 (.start 4), wr 4 0 .relaxed 0]
  [(0, 5), (1, 10)] [(0, 13), (1, 8)]

/-- **Twin of `CC`** (C34): the seven conjuncts of `EventConsistent` hold. -/
theorem cct_consistent : CCt.toGraph.EventConsistent := by decide +kernel

/-- **Twin of `CC`** (C30, C33): no pair of events is in a race. -/
theorem cct_noRace : ∀ a b, ¬ CCt.toGraph.Race a b := by decide +kernel

end Witness

end Ern.ConcurrencyModel.Events
```

### Source de `Ern/ConcurrencyModel/WitnessSafeCycle.lean`

```lean
import Ern.ConcurrencyModel.WitnessSafeShared

/-!
# An encapsulated trace whose graph carries a cycle of `po ∪ sw ∪ rf` (C34.6; C51 item 2(a))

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

`rf`: `15 → 6`, `9 → 12`. `mo`: `0 → 15`, `1 → 9`. The graph has a cycle of `po ∪ sw ∪ rf`
(`sc_cycle`), so the execution is not a `SafeConcurrentTrace` (`witness_cc_unsafe`). Its twin has
the same steps and states; each read reads the initial write of its unit, every value `0`
(`sctL`, `sctG`); it is a `SafeConcurrentTrace` with no race (`witness_cct_safe`).

A witness establishes the non-vacuity of a conjunction; it replaces no general proof.
-/

namespace Ern.ConcurrencyModel

open Relation
open Ern.MemoryModel Ern.MemoryModel.Access Events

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

/-- The correspondence of the execution and of its twin (C26–C28): the event of each step and the
`start` marker of each created context. -/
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

/-- The execution is an `EncapsulatedTrace` with named states from the initial state (C51 item 1). -/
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

/-- The edges of `sc_edges` form a cycle of `po ∪ sw ∪ rf` through the read of `x` (C34.6,
`Graph.PoSwRf`). -/
theorem sc_cycle : TransGen scG.toGraph.PoSwRf 6 6 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sc_edges
  exact (((((((TransGen.single (.inl h1)).tail (.inr (.inl h2))).tail (.inl h3)).tail
    (.inr (.inr h4))).tail (.inl h5)).tail (.inr (.inl h6))).tail (.inl h7)).tail (.inr (.inr h8))

/-! ## The rejected trace -/

/-- **Encapsulated trace with a causal cycle** (C51 item 2(a); C34.6): for any data of reading 9,
the execution is not a `SafeConcurrentTrace`; its graph fails conjunct 6 of `EventConsistent`. -/
theorem witness_cc_unsafe : ∀ D : AccessData scG.toGraph scL scK,
    ¬ SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ scL scG.toGraph scK D :=
  fun _ h => h.consistent.2.2.2.2.2.1 6 sc_cycle

/-! ## The twin -/

/-- The labels of the twin (C4, C37, C39; Spec 1 §60): those of `scL`, each read of value `0`. -/
def sctL : List Label :=
  [.kernel 0 (.derive 0 [1, 2] .observe), .kernel 0 (.derive 0 [1, 2] .observe),
   .spawn 0 [1] [], .readShared 1 1 1 .relaxed 0, .spawn 1 [1] [],
   .writeShared 2 1 [2] (some .relaxed) .store, .spawn 0 [2] [],
   .readShared 3 2 2 .relaxed 0, .spawn 3 [2] [],
   .writeShared 4 2 [1] (some .relaxed) .store]

/-- The graph of the twin (C27, C28, C31): the events of `scG`, every value `0`; each read reads by
`rf` the initial write of its unit. -/
def sctG : ListGraph 16 Nat Nat Nat Nat where
  ev i := match i.val with
    | 0 => ⟨0, ⟨10, 0⟩, .marks (some (.unit 1 (.write 0))) none⟩
    | 1 => ⟨0, ⟨10, 1⟩, .marks (some (.unit 2 (.write 0))) none⟩
    | 2 => pEv 0 0 | 3 => pEv 0 1 | 4 => lEv 0 2 0 (.spawn 1)
    | 5 => lEv 1 2 1 (.start 1) | 6 => accEv 1 3 (.atomic 1 .relaxed (.read 0))
    | 7 => lEv 1 4 0 (.spawn 2)
    | 8 => lEv 2 4 1 (.start 2) | 9 => accEv 2 5 (.atomic 2 .relaxed (.write 0))
    | 10 => lEv 0 6 0 (.spawn 3)
    | 11 => lEv 3 6 1 (.start 3) | 12 => accEv 3 7 (.atomic 2 .relaxed (.read 0))
    | 13 => lEv 3 8 0 (.spawn 4)
    | 14 => lEv 4 8 1 (.start 4) | _ => accEv 4 9 (.atomic 1 .relaxed (.write 0))
  uRange := rLeaf
  rf := [(0, 6), (1, 12)]
  mo := [(0, 15), (1, 9)]

/-- The data of reading 9 of the twin (C29, C31): those of `scD`. -/
def sctD : AccessData sctG.toGraph sctL scK :=
  ⟨scSid, scInit, by decide +kernel, by decide +kernel,
    initOrigin_of_check (lbls := sctL) (listK_none (by decide)) (by decide +kernel)⟩

/-- The twin is an `EncapsulatedTrace` with named states from the initial state, the states of the
execution (C51 item 1). -/
theorem sct_run : EncapRun pm kAtomic mutexLayout scσ sctL := by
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

/-- The correspondence K1–K4 of the twin, with the provenance of roles (C26–C28, C32, C47). -/
theorem sct_corresponds : Corresponds sctG.toGraph scσ sctL scK :=
  corresponds_of_check _ _ _ [(2, 1), (4, 2), (6, 3), (8, 4)] _ _ _ (by decide +kernel) (by decide)
    (by decide +kernel)

/-- **Twin of the trace with a causal cycle** (C51 item 2; C52; C29–C31, C50; C33): the twin is a
`SafeConcurrentTrace`, Q1–Q4 and reading 12 hold, and no pair of events of its graph is in a race
(14d). -/
theorem witness_cct_safe :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD ∧
    CorrQ1 sctG.toGraph sctL scK sctD ∧
    CorrQ2 kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD ∧
    CorrQ3 sctD ∧ CorrQ4 kAtomic mutexLayout refOrders scσ sctL scK ∧
    CtlAtomic kAtomic mutexLayout scσ sctL ∧ ∀ a b, ¬ sctG.toGraph.Race a b := by
  have hS : SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD :=
    ⟨sct_run, by decide +kernel, finitePast_fin _, by decide,
      orderLegal_of_check (by decide +kernel),
      stepOrders_of_check (listK_none (by decide)) (by decide +kernel),
      unitLeaf_of_check (listK_none (by decide)) (by decide +kernel) (by decide +kernel)
        (by decide +kernel),
      confinedExcl_of_check [4] 5 kAtomic_conf (by decide) (by decide +kernel),
      confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
      by decide, handoffOrdered_of_check (by decide +kernel),
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, sct_corresponds.lifecycle,
      lockEdge_none (by decide)⟩
  have hq1 : CorrQ1 sctG.toGraph sctL scK sctD := by unfold CorrQ1; decide +kernel
  have hq2 : CorrQ2 kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD :=
    corrQ2_of_check (listK_none (by decide)) (by decide +kernel)
  have hq3 : CorrQ3 sctD := by unfold CorrQ3; decide +kernel
  have h12 : CtlAtomic kAtomic mutexLayout scσ sctL := ctlAtomic_of_check (by decide)
  exact ⟨hS, hq1, hq2, hq3, corrQ4_of_check (by decide +kernel), h12,
    no_race (testKS_dd _ _ _) atomicStatics_ok rfl sct_corresponds hS hq1 hq2 hq3 h12⟩

end Ern.ConcurrencyModel
```

### Lemme de `EventFinitePastWitnesses` ajouté pour `witness_g2`

```lean
/-- `sw` being empty on G2 (`not_sw`), a `po ∪ sw ∪ rf` cycle through `a` is a `po ∪ rf` cycle, which
`key` maps to `po`; used for conjunct 6 of `witness_g2` (C34). -/
theorem G2.po_of_poSwRf_cycle (key : ∀ a b, TransGen G2.G.PoRf a b → G2.po a b) (a : G2.Ev)
    (h : TransGen G2.G.PoSwRf a a) : G2.po a a := key a a (G2.G.tg_poRf_of_not_sw G2.not_sw h)
```

### Théorèmes ajoutés à `Rc11Witnesses` (conjoint 6 sur les projections de `Ga` et `Gpt`)

Énoncés élaborés (`#check`) et axiomes (`#print axioms`) sur `dc79d61` :

```
Rc11.ga_proj_noThinAirERN : ∀ (f : Bool), ((Ga f).toGraph.proj ⋯).NoThinAirERN
Rc11.gpt_proj_noThinAirERN : (Gpt.proj gpt_frag).NoThinAirERN
```

Axiomes des deux : `[propext, Classical.choice, Quot.sound]`. `Classical.choice` entre par `ga_proj`, `ga_frag`, `gpt_proj` et `gpt_frag` (U, désormais origines) et par R03 ; aucune porteuse externe n'est employée directement (règle 2, §3).

```lean
/-- **(a)**, ERN side, conjunct 6 (C34.6): `NoThinAirERN` holds on the projection of `Ga`, from the
conjuncts of `ga_proj` by the restricted comparison of C34 (`Graph.noThinAirERN_iff_noThinAir`):
the projection is finite and has no `sync` event. With `ga_proj`, the projection is rejected by
conjunct 7 alone. -/
theorem ga_proj_noThinAirERN (f : Bool) : ((Ga f).toGraph.proj (ga_frag f)).NoThinAirERN :=
  let ⟨h1, h2, h3, _, _, h6, _⟩ := ga_proj f
  (Events.Graph.noThinAirERN_iff_noThinAir _ h1 h2 h3
    (Events.Graph.finiteCausalPast_of_finite _ ⟨Enum.elems, Enum.complete⟩)
    (fun _ _ => ⟨nofun, nofun⟩)).2 h6

/-- **Twin of `Gp`**, conjunct 6 (C34.6): `NoThinAirERN` holds on the projection of `Gpt`, from the
conjuncts of `gpt_proj` by the restricted comparison of C34 (`Graph.noThinAirERN_iff_noThinAir`):
the projection is finite and has no `sync` event. With `gpt_proj`, the projection is rejected by
conjunct 4 alone. -/
theorem gpt_proj_noThinAirERN : (Gpt.proj gpt_frag).NoThinAirERN :=
  let ⟨h1, h2, h3, _, _, h6, _⟩ := gpt_proj
  (Events.Graph.noThinAirERN_iff_noThinAir _ h1 h2 h3
    (Events.Graph.finiteCausalPast_of_finite _ ⟨Enum.elems, Enum.complete⟩)
    (fun _ _ => ⟨nofun, nofun⟩)).2 h6
```

### Cas de corpus ajoutés (`Ern/Corpus/ConcurrencySafe.lean`)

`R60` et `R60_twin`. Le prochain numéro que la convention appelle est 60 : `R59` existe déjà, dans `Ern/Corpus/ConcurrencyEncap.lean` (W13, attribution de capacité selon le mode demandé, C43). `R60` a la forme de `R50` : chaque condition de `SafeConcurrentTrace` est énoncée, la condition (a) de C51 item 2 (`EventConsistent`) niée, avec K1–K4, Q1–Q4, la lecture 12 et l'absence de course (vérifiée sur le graphe par `decide +kernel`, 14d ne s'appliquant pas). `R60_twin` a la forme de `R50_twin` et se prouve par `witness_cct_safe`.

```lean
/-! ## R60: the consistency of the event graph (C34.6; C51 item 2(a)) -/

/-- **R60** (not safe: the consistency of the event graph alone fails; no race). The execution of
`WitnessSafeCycle`: `c0` derives two `Observe` authorities over `x` and `y` and creates `c1` and
`c3`; `c1` reads `x` and creates `c2`, which writes `y`; `c3` reads `y` and creates `c4`, which
writes `x`; the read of `c1` reads by `rf` the write of `c4`, the read of `c3` that of `c2`.
Expected (C34.6; C51 item 2(a)): the consistency of the event graph alone fails, through a cycle of
`po ∪ sw ∪ rf` whose `sw` edges are two context creations (C32.2); no race. Obtained:
`EventConsistent` fails (`sc_cycle`); every other condition of the safe trace holds, the finite
causal past included, and the correspondence K1–K4, Q1–Q4 and reading 12 hold; no pair of events
races. Twin: `R60_twin`. -/
theorem R60 :
    scσ 0 = (SC.ofS3 (S3.init atomicStatics), [], []) ∧
    EncapRun pm kAtomic mutexLayout scσ scL ∧ Corresponds scG.toGraph scσ scL scK ∧
    ¬ scG.toGraph.EventConsistent ∧ scG.toGraph.FiniteCausalPast ∧
    OrdinaryAtomicOK kAtomic scσ scL ∧ scG.toGraph.OrderLegal ∧
    StepOrders kAtomic mutexLayout refOrders scσ scL scG.toGraph scK ∧
    UnitLeaf kAtomic mutexLayout refOrders scσ scL scG.toGraph scK ∧
    ConfinedExcl kAtomic scσ scL ∧
    ConfinedHandoff kAtomic mutexLayout refOrders scσ scL scG.toGraph scK ∧
    SyncOrdered kAtomic mutexLayout refOrders scσ scL scG.toGraph scK ∧
    InheritedLegal kAtomic scL ∧
    HandoffOrdered kAtomic mutexLayout refOrders scσ scL scG.toGraph scK ∧
    LifetimeOrdered scG.toGraph scD ∧ LifecycleOK scG.toGraph scσ scL scK ∧
    LockEdge scG.toGraph scL scK ∧
    CorrQ1 scG.toGraph scL scK scD ∧
    CorrQ2 kAtomic mutexLayout refOrders scσ scL scG.toGraph scK scD ∧
    CorrQ3 scD ∧ CorrQ4 kAtomic mutexLayout refOrders scσ scL scK ∧
    CtlAtomic kAtomic mutexLayout scσ scL ∧ (∀ a b, ¬ scG.toGraph.Race a b) ∧
    ¬ SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ scL scG.toGraph scK scD := by
  have hno : ¬ scG.toGraph.EventConsistent := fun h => h.2.2.2.2.2.1 6 sc_cycle
  exact ⟨rfl, sc_run, sc_corresponds, hno, finitePast_fin _, by decide,
    orderLegal_of_check (by decide +kernel),
    stepOrders_of_check (listK_none (by decide)) (by decide +kernel),
    unitLeaf_of_check (listK_none (by decide)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel),
    confinedExcl_of_check [4] 5 kAtomic_conf (by decide) (by decide +kernel),
    confinedHandoff_of_check (by decide +kernel), syncOrdered_of_check (by decide +kernel),
    by decide, handoffOrdered_of_check (by decide +kernel),
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, sc_corresponds.lifecycle,
    lockEdge_none (by decide), by unfold CorrQ1; decide +kernel,
    corrQ2_of_check (listK_none (by decide)) (by decide +kernel),
    by unfold CorrQ3; decide +kernel, corrQ4_of_check (by decide +kernel),
    ctlAtomic_of_check (by decide), by decide +kernel, fun h => hno h.consistent⟩

/-- **R60, twin** (safe). The steps of `R60`, each read reading by `rf` the initial write of its
unit, every value `0`. Expected (C34; C51 item 2; C52): a safe trace. Obtained:
`SafeConcurrentTrace`, Q1–Q4 and reading 12 hold; 14d applies: no pair of events races
(`witness_cct_safe`). -/
theorem R60_twin :
    SafeConcurrentTrace pm kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD ∧
    CorrQ1 sctG.toGraph sctL scK sctD ∧
    CorrQ2 kAtomic mutexLayout refOrders scσ sctL sctG.toGraph scK sctD ∧
    CorrQ3 sctD ∧ CorrQ4 kAtomic mutexLayout refOrders scσ sctL scK ∧
    CtlAtomic kAtomic mutexLayout scσ sctL ∧ ∀ a b, ¬ sctG.toGraph.Race a b :=
  witness_cct_safe
```

## 8. Constats sur les specs

Aucun constat. La candidate n'a présenté ni contradiction, ni ambiguïté qui change une définition ou un verdict de cette reconstruction. Les passages de C34 sur la comparaison restreinte et sur la bonne fondation ont été formalisés avec exactement les hypothèses qu'ils énumèrent (R03, R11).

## 9. Ce que la reconstruction n'établit pas, et décisions de représentation

Non établi :

- Rien sur les cibles physiques, la compilation de `NoThinAir_ERN` ou son coût (`OB-C22`, `OB-C27`) : aucune cible n'est représentée.
- La comparaison restreinte (R03) ne couvre que les trois sources de référence de `sw` (C32), les seules que la formalisation déclare (lecture retenue 1) ; un mécanisme additionnel de C32 n'est pas représenté.
- R08 : le décompte « 66 graphes et la famille `Gc` » du brief n'a pas été refait graphe par graphe ; R08 repose sur Mt = 0, R = 0 et le build, et le relevé cité au §4 est un contrôle.

Décisions de représentation et écarts déclarés :

- Ajout hors brief, demandé après la première livraison : `Rc11.ga_proj_noThinAirERN` et `Rc11.gpt_proj_noThinAirERN` établissent le conjoint 6 sur les projections de `Ga` et `Gpt`. Ils l'obtiennent par R03, à partir des conjoints 1 à 3 et de la condition comparative que prouvent `ga_proj` et `gpt_proj` (U, énoncés inchangés). Avec eux, la projection de `Ga` est rejetée par le seul conjoint 7 et celle de `Gpt` par le seul conjoint 4, comme dans la base, et l'en-tête de `Rc11Witnesses` le dit de nouveau. Pour cela, `Rc11Witnesses` importe désormais `EventFinitePast`.
- Version du brief. Le brief collé dans la conversation et `brief-spec2-v0.1-reconstruction.md` (dans `~/Downloads`) diffèrent : le second contient `exactdiff.lean`, sept règles d'audit et les trois déclarations à reprouver, auxquels renvoient les précisions jointes. J'ai suivi le second, le plus strict, et appliqué le relevé par empreintes du premier comme seconde méthode (§3).
- Numéro du corpus : `R60` et `R60_twin`, non `R59` (déjà pris, §7).
- `G2.po_of_poSwRf_cycle` (`EventFinitePastWitnesses`) n'existe que pour la règle 7 : sa forme à trois arguments explicites rend au compteur d'hygiène de `witness_g2` sa valeur de la base (§3). Mathématiquement, il exprime que `sw` est vide sur G2.
- `Graph.PoSwRf` est déplacée de `EventFinitePast` à `EventGraph`, sans changement, pour être disponible avant `EventConsistent`.
- Le conjoint 6 s'applique à tout graphe, fini ou non, comme les six autres : `Acyclic G.PoSwRf` sur le graphe entier (C26, C34). Note de lecture, sans constat : un paragraphe de C34 dit l'axiome partie de `EventConsistent` « on arbitrary finite graph fragments » ; le paragraphe suivant l'applique aux graphes « finite and potentially unbounded ». Les deux sont compatibles. La définition `Graph.NoThinAirERN := Acyclic G.PoSwRf` est celle qu'impose le brief : elle porte sur le graphe entier, fini ou non, ce qui couvre les deux paragraphes. La base faisait de même pour l'ancien conjoint 6 (`infinite_consistent` porte sur un graphe infini). Je n'ai pas eu à choisir de lecture.
- `infinite_consistent` : `Nat.right_eq_add` est retiré des deux `simp_all`, où il apportait `Classical.choice` par `Nat.right_eq_add._simp_1`.
- Matériel de l'investigation non repris : les instances `decPoSwRf` et `decAcyclicPoSwRf` (remplacées par celles de `EventDecide`), `cc_not_acyclic`, `cct_acyclic`, `sc_init`, `sc_noConflictPair`, `ccEv`, `sc_cc`, `witness_cc_safe` (faux désormais) et `witness_cc_safe_drf`. L'en-tête de `WitnessSafeCycle` ne relie donc plus explicitement `scG` à `CC`.
- L'en-tête de `Corpus/ConcurrencySafe` renvoie, comme pour les autres cas, à `specs/ERN_Concurrency_Model_Specification_v0.md`, que le brief interdit de modifier. Sous le texte v0 de C34.6, la trace de `R60` serait admise : son verdict suit le conjoint 6 reconstruit ici, et les docstrings citent la clause par son numéro, commun aux deux éditions.
- Chaque commit porte le trailer `Entire-Checkpoint` ajouté par les crochets du dépôt ; aucun ne porte `Co-Authored-By`.
- L'arbre de travail de la base (`git worktree add --detach … 9cc731c`, hors dépôt) a été retiré à la fin.
