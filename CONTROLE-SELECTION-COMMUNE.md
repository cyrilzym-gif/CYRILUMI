# Contrôle de la sélection commune

**CYRILUMI · 26 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Ces compilations reprennent les dépendances précompilées du projet. Les sorties ci-dessous conservent les commandes, les relevés d’axiomes et les codes de retour. Les avertissements de style sont omis.

## [CyrilumiPrixEchelle](./CyrilumiPrixEchelle.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPrixEchelle.olean CyrilumiPrixEchelle.lean
'_private.CyrilumiPrixEchelle.0.Cyrilumi.Cotes.Representations.t2_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.CyrilumiPrixEchelle.0.Cyrilumi.Cotes.Representations.rank_budgets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.CyrilumiPrixEchelle.0.Cyrilumi.Cotes.Representations.entropy_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.CyrilumiPrixEchelle.0.Cyrilumi.Cotes.Representations.main_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.CyrilumiPrixEchelle.0.Cyrilumi.Cotes.Representations.scale_price_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Cyrilumi.Cotes.Representations.limit_by_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 77.5 s
```

## [CyrilumiVolumeCommun](./CyrilumiVolumeCommun.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiVolumeCommun.olean CyrilumiVolumeCommun.lean
'Formalism.MainNotions.StandardLattice.top_of_half_volumes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.aggregate_zero_iff_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Cyrilumi.CreditFinal.aggregate_iff_top_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.pair_of_top_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.pair_of_half_volumes' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 74.8 s
```

## [CyrilumiBaseCommune](./CyrilumiBaseCommune.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiBaseCommune.olean CyrilumiBaseCommune.lean
'Cyrilumi.Cotes.Representations.capacity_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.aligned_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.aligned_passage' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 75.4 s
```

## [CyrilumiSimultane](./CyrilumiSimultane.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiSimultane.olean CyrilumiSimultane.lean
'Cyrilumi.Cotes.Representations.score_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.worst' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.one_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.fixed_of_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 72.9 s
```

## [CyrilumiTemoin](./CyrilumiTemoin.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiTemoin.olean CyrilumiTemoin.lean
'Cyrilumi.Cotes.Representations.merge_constants' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.aligned_of_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.align_family' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 76.5 s
```

## [CyrilumiChoixCommun](./CyrilumiChoixCommun.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiChoixCommun.olean CyrilumiChoixCommun.lean
'Cyrilumi.CreditFinal.budget_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.select_common' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 72.3 s
```

## [CyrilumiMargePrix](./CyrilumiMargePrix.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiMargePrix.olean CyrilumiMargePrix.lean
'Cyrilumi.Cotes.Representations.price_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.scale_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.prices_iff_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 417.2 s
```

## Portée de la vérification

Ces sept modules ont compilé avec succès. Les 27 relevés d’axiomes ci-dessus et les 10 du [coût commun](CONTROLE-COUT-COMMUN.md) mentionnent uniquement `propext`, `Classical.choice` et `Quot.sound`. Les hypothèses arithmétiques présentes dans les types des théorèmes demeurent à fournir. Une liste d’axiomes ne les recense pas.

La seconde vérification groupée des neuf modules par Lean.Replay a été interrompue pour préserver la mémoire disponible. Aucun résultat de cette seconde vérification n’est revendiqué. Les imports précompilés n’ont pas été reconstruits à cette occasion.

## Empreintes des sources Lean

SHA-256 des fichiers au moment du contrôle, avec leurs fins de lignes et éventuelle marque UTF-8 locales. Un changement de convention de fin de ligne modifie ces empreintes.

```text
ce89dcd2b25c763dca61a8f47b30509330c6706e01a4cdbb727eaa310ced505e  CyrilumiCoutCommun.lean
66738a37491893c636ea7d919f5b9faddd061acd0c2056c01145e8c0698aa950  CyrilumiEchelleCommune.lean
64876dbe692235a6bd5560843e2a0bf775048553b4e91566fcce5cf8df24bca8  CyrilumiPrixEchelle.lean
9e5ba5109f5db5c5bceffec2157d0f957d09b3d2a1c5c13d924bd0c50aaf3594  CyrilumiVolumeCommun.lean
59b8eab4635a8456665809c875a4bae52a252728bda303a2d5ef83d51f08be2c  CyrilumiBaseCommune.lean
e3c5d0499b54d4f2094db25c3a1ded0509ee90b8353abb8f478eeace84e2c552  CyrilumiSimultane.lean
7078db4118eea31f98a74af39afb2d9b04a724d5db8a9cbc96ee939df7f52f6a  CyrilumiTemoin.lean
f0357bb7215cdc56c9a1b48b82c26b49eb3b76dd0d149aff44ce6822ca89d9e8  CyrilumiChoixCommun.lean
07d37b3aec2711666e032c78583096b1129fa57f314332c1c056b5ca8371d5a1  CyrilumiMargePrix.lean
```
