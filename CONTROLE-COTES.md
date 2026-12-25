# Journal des cinq résultats géométriques et du passage aux familles

**CYRILUMI · 25 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. La [note](H3-H9-cotes.md) détaille les hypothèses, les limites et les commandes de reproduction.

## 1. Sources contrôlées

Le générateur lit les 64 fichiers indiqués dans son [manifeste](extraire_tranches.py), issus de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Les imports directs sont regroupés et les corps de ces modules sont isolés dans des sections. Le calcul ne requiert pas de reprendre le module ReductionLemmaFirst ni sa dépendance SelectionLemmas. Le générateur omet aussi l’import direct TheoremFSharp. Cette réduction de la liste des imports directs ne suffit pas à exclure une dépendance transitive.

Résultat du contrôle des sept fichiers générés, suivi de l’empreinte de CoteComplet. Les fichiers de référence sont lus localement. Les lignes ci-dessous indiquent les empreintes des fichiers produits par les deux scripts, en UTF-8 avec fins de ligne LF.

```text
TrancheBase1.lean 1791 lignes 9c6464e697f926d7be769af6bea2773a01ec8ec068ef39e81bc6985f8c999e19
TrancheBase2.lean 1999 lignes bba40e8fa8326f56b95ef38e82123ad23ba352d7da00bd804099bbe635a1358e
TrancheBase3.lean 1869 lignes 7c48330d86c3bf68343c7dae9ed3f6dc9ce7b4cda387194a4528c7e29fb9d2bc
TrancheBase4.lean 1352 lignes 0dbc3bc10f492867b2a8bae8474ef74b70b53727c0bfb0c142c84eaaf2c7ff9a
TrancheBase5.lean 1828 lignes 72b867abb3e2e9c797710751d5aa6eb565946c2dff670a37f326b531c8b2bc70
TrancheBase6.lean 2138 lignes 5ab0c6f7f1784f9dc55c20f1d33d446e44ce49a57dd935f22fccac504b07da8e
TrancheBase7.lean 543 lignes c0ad028aa99bb495c87a0bcfb1962ff34d645644442a481f3697f5e6160d5801
CoteComplet.lean dded9749b75b6849db4d3f93427587ba824c2a8acc7542f2435e9f004d2a220f
```

## 2. Compilation

Les extraits suivants reprennent les commandes, les résultats des contrôles d’axiomes et les codes de sortie. Les avertissements, notamment ceux de style et de noms obsolètes, ne figurent pas dans ces extraits. Les contrôles d’axiomes ne retirent aucune prémisse des énoncés.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o TrancheBase1.olean TrancheBase1.lean
Exit = 0 | 62.4 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o TrancheBase2.olean TrancheBase2.lean
Exit = 0 | 73.1 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o TrancheBase3.olean TrancheBase3.lean
Exit = 0 | 61.0 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o TrancheBase4.olean TrancheBase4.lean
Exit = 0 | 53.2 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o TrancheBase5.olean TrancheBase5.lean
Exit = 0 | 70.8 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o TrancheBase6.olean TrancheBase6.lean
Exit = 0 | 86.7 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o TrancheBase7.olean TrancheBase7.lean
'Formalism.DivisorInequality.slope_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.DivisionValues.gram_determinant_quotient_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.DivisionValues.spectral_determinant_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.DivisionValues.lattice_gluing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.EigenvalueLevelCeiling.ramified_basic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.L2.Indef.IndefSide.boundsMu' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 45.7 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiCinq.olean CyrilumiCinq.lean
'Cyrilumi.AmontBase.side_five' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 39.2 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CoteComplet.olean CoteComplet.lean
'Cyrilumi.AmontBase.side_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.AmontBase.side_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.AmontBase.side_passage' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 43.0 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiCotes.olean CyrilumiCotes.lean
'Cyrilumi.Cotes.fixed_of_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.fixed_of_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.BasePlaces.dual_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.grid_of_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.limit_from_places' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.passage_from_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.passage_from_places' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.base_division_of_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 42.1 s
```

## 3. Relecture commune

Le [script de relecture](RelecturePortee.lean) soumet les déclarations des dix modules à Lean.Replay avec les imports extérieurs précompilés. Deux noms auxiliaires de la formalisation figuraient déjà dans l’environnement, `Formalism.HN.size.eq_1` et `Formalism.HN.muMaxDef.congr_simp`. Aucun nom de l’espace CYRILUMI n’est en double. Le contrôle ne compte pas les deux entrées déjà présentes comme des vérifications indépendantes.

```text
lean --tstack=131072 -j 2 --run RelecturePortee.lean TrancheBase1 TrancheBase2 TrancheBase3 TrancheBase4 TrancheBase5 TrancheBase6 TrancheBase7 CyrilumiCinq CoteComplet CyrilumiCotes
Lecture de TrancheBase1
Lecture de TrancheBase2
Lecture de TrancheBase3
Lecture de TrancheBase4
Lecture de TrancheBase5
Lecture de TrancheBase6
Lecture de TrancheBase7
Lecture de CyrilumiCinq
Lecture de CoteComplet
Lecture de CyrilumiCotes
Socle extérieur, 11260 modules. Aucun module cible déjà chargé.
Nom déjà présent dans le socle ou un module antérieur, Formalism.HN.size.eq_1
OK TrancheBase1 | déclarations soumises 125 | noms déjà présents 1 | non sûres ou partielles écartées 0
Nom déjà présent dans le socle ou un module antérieur, Formalism.HN.muMaxDef.congr_simp
OK TrancheBase2 | déclarations soumises 164 | noms déjà présents 1 | non sûres ou partielles écartées 0
OK TrancheBase3 | déclarations soumises 148 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK TrancheBase4 | déclarations soumises 100 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK TrancheBase5 | déclarations soumises 148 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK TrancheBase6 | déclarations soumises 600 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK TrancheBase7 | déclarations soumises 42 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiCinq | déclarations soumises 1 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CoteComplet | déclarations soumises 15 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiCotes | déclarations soumises 54 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 10 modules.

Exit = 0 | 32.3 s
```

## 4. Dépendances

Le [contrôle](AuditCotes.lean) suit les constantes mentionnées dans les types et les corps disponibles, dans les sept tranches, les modules de travail nommés, les modules et noms de CYRILUMI et les modules chargés sous Formalism, Development et ReciprocityTheory. Les résultats d’absence se limitent à ce périmètre et aux deux points de départ. Le contrôle ne certifie ni les données nécessaires aux familles ni l’indépendance logique entre deux énoncés.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditCotes.olean AuditCotes.lean
Départ Cyrilumi.Cotes.fixed_of_sides
Présent Formalism.DivisorInequality.slope_bounds
Présent Formalism.DivisionValues.gram_determinant_quotient_metric
Présent Formalism.DivisionValues.spectral_determinant_formula
Présent Formalism.DivisionValues.lattice_gluing
Présent Formalism.EigenvalueLevelCeiling.ramified_basic_bound
Présent Formalism.L2.Indef.IndefSide.boundsMu
Absent du parcours Formalism.L2.Indef.IndefExtra.fun0
Absent du parcours Formalism.L2.Indef.IndefCore.fun1
Absent du parcours Formalism.L2.Indef.IndefCore
Absent du parcours Formalism.L2.Indef.IndefData.FUN
Présent Cyrilumi.Cotes.SidePoint
Présent Cyrilumi.Cotes.SixPieces
Présent Cyrilumi.Cotes.BasePlaces.dual_le
Présent Cyrilumi.Cotes.passage_from_places
Présent Cyrilumi.AmontBase.side_passage
Présent Cyrilumi.Blocs.positive_target
Présent Cyrilumi.Blocs.passage_joint
Présent Cyrilumi.Blocs.combine_losses
Présent Cyrilumi.Portee.price_of_passage
Absent du parcours Cyrilumi.Cotes.grid_of_total
Absent du parcours Cyrilumi.Cotes.limit_from_places
Absent du parcours Cyrilumi.AmontBase.side_five
Départ Cyrilumi.AmontBase.side_five
Présent Formalism.DivisorInequality.slope_bounds
Présent Formalism.DivisionValues.gram_determinant_quotient_metric
Présent Formalism.DivisionValues.spectral_determinant_formula
Présent Formalism.DivisionValues.lattice_gluing
Présent Formalism.EigenvalueLevelCeiling.ramified_basic_bound
Présent Formalism.L2.Indef.IndefSide.boundsMu
Absent du parcours Formalism.L2.Indef.IndefExtra.fun0
Absent du parcours Formalism.L2.Indef.IndefCore.fun1
Absent du parcours Formalism.L2.Indef.IndefCore
Absent du parcours Formalism.L2.Indef.IndefData.FUN
'Cyrilumi.Cotes.fixed_of_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.AmontBase.side_five' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 42.3 s
```
