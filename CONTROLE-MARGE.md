# Journal de la marge de base

**CYRILUMI · 25 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Voir la [note sur la marge](H1-H9-marge.md) pour le calcul et les commandes de reproduction.

## 1. Périmètre

Les huit fichiers Lean de CYRILUMI contiennent quinze lemmes. Deux lemmes de raccord supplémentaires, `base_of_side` et `geometric_inputs`, figurent dans les générateurs. Les preuves amont des deux déterminants, de la ramification, du recollement et de la borne conditionnelle sur le dual proviennent de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522).

| Reconstruction locale | Générateur | SHA-256 du résultat en UTF-8, fins de ligne LF |
|---|---|---|
| AmontBase.lean | [extraire_base.py](extraire_base.py) | `bc39c29fa3a490aa64c9191918a92444d36c1c31103520d216f70fa98e4c413e` |
| GeoBase.lean | [mkgeobase.py](mkgeobase.py) | `3ebdf7eeb94658ee51f299aa70ae7eb77ec9a02d69a94eb04447a580f5cbefa5` |
| AmontGlue.lean | [mkglue.py](mkglue.py) | `9a3b6dad27b90ea0ac0bc32ebc75b55fd80b4a4864e80423c673f241d53ea21d` |

L’en-tête du fichier généré AmontBase conserve le nom de travail `mkbase.py`. Le script à utiliser est `extraire_base.py`. Les extractions regroupent des portions de fichiers. Elles isolent les espaces de noms et réduisent les imports. On ne vérifie ici que les déclarations soumises, relativement aux dépendances extérieures déjà compilées.

## 2. Conditions des implications

- `side_four` emploie les quatre résultats géométriques donnés dans la note. Les hypothèses comprennent encore `BoundsMu`, les données locales, la compatibilité des places, les bornes numériques et la règle de division.
- `side_grid` suppose le recollement, la régularité des données, une injection contrôlée vers un réseau auxiliaire, un majorant de pente et un budget sur l’erreur. Le recollement peut être fourni par `lattice_gluing`.
- `side_passage` reçoit le contrôle d’excès et les deux bornes pour chaque mot, en plus des hypothèses de représentation et de réseau. Il déduit le rang positif de la cible. La condition sur la marge ne remplace aucune de ces données.
- Aucun de ces résultats ne construit à lui seul un élément de la famille arithmétique.

## 3. Compilations

Extraits des journaux locaux. Les avertissements de style, d’arguments inutilisés et de noms obsolètes sont omis. Les commandes et les résultats de `#print axioms` concernent les déclarations indiquées. Les hypothèses mathématiques des théorèmes ne figurent pas dans cette liste d’axiomes.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AmontBase.olean AmontBase.lean
'Formalism.L2.Indef.IndefSide.boundsMu' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.AmontBase.base_of_side' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 44.0 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiNormalisations.olean CyrilumiNormalisations.lean
'Cyrilumi.Blocs.combine_losses' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.exact_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.log_group' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.log_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.kappa_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 39.8 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiGrilleMarge.olean CyrilumiGrilleMarge.lean
'Cyrilumi.Paliers.gain_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Paliers.shift_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Paliers.grid_with_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 40.3 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiMarge.olean CyrilumiMarge.lean
'Cyrilumi.Blocs.passage_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 40.8 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiRangPositif.olean CyrilumiRangPositif.lean
'Cyrilumi.Blocs.positive_target' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 401.6 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDeuxBornes.olean CyrilumiDeuxBornes.lean
'Cyrilumi.AmontBase.side_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.8 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiBaseEffective.olean CyrilumiBaseEffective.lean
'Cyrilumi.AmontBase.side_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.AmontBase.side_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 40.6 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPassageBase.olean CyrilumiPassageBase.lean
'Cyrilumi.AmontBase.side_passage' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 39.0 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o GeoBase.olean GeoBase.lean
'Formalism.DivisionValues.spectral_determinant_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.DivisionValues.gram_determinant_quotient_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.EigenvalueLevelCeiling.ramified_basic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.GeoBase.geometric_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 40.9 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AmontGlue.olean AmontGlue.lean
'Formalism.DivisionValues.lattice_gluing' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.5 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiQuatre.olean CyrilumiQuatre.lean
'Cyrilumi.AmontBase.side_four' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 36.2 s
```

## 4. Relecture commune

Le [script de contrôle](RelecturePortee.lean) vérifie que les onze modules cibles sont absents de l’environnement initial. Il rejoue leurs déclarations à l’aide de Lean.Replay dans l’ordre des dépendances. Aucun nom déjà présent ni aucune déclaration non sûre ou partielle écartée dans cette exécution. Le socle extérieur de 11 256 modules est chargé sous forme compilée. Ce test local ne constitue pas une expertise indépendante.

```text
lean --tstack=131072 -j 2 --run RelecturePortee.lean AmontBase CyrilumiNormalisations CyrilumiGrilleMarge CyrilumiMarge CyrilumiRangPositif CyrilumiDeuxBornes CyrilumiBaseEffective CyrilumiPassageBase GeoBase AmontGlue CyrilumiQuatre
Lecture de AmontBase
Lecture de CyrilumiNormalisations
Lecture de CyrilumiGrilleMarge
Lecture de CyrilumiMarge
Lecture de CyrilumiRangPositif
Lecture de CyrilumiDeuxBornes
Lecture de CyrilumiBaseEffective
Lecture de CyrilumiPassageBase
Lecture de GeoBase
Lecture de AmontGlue
Lecture de CyrilumiQuatre
Socle extérieur, 11256 modules. Aucun module cible déjà chargé.
OK AmontBase | déclarations soumises 234 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiNormalisations | déclarations soumises 12 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiGrilleMarge | déclarations soumises 4 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiMarge | déclarations soumises 1 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiRangPositif | déclarations soumises 1 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiDeuxBornes | déclarations soumises 1 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiBaseEffective | déclarations soumises 11 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiPassageBase | déclarations soumises 4 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK GeoBase | déclarations soumises 61 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK AmontGlue | déclarations soumises 7 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiQuatre | déclarations soumises 1 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 11 modules.

Exit = 0 | 22.9 s
```
