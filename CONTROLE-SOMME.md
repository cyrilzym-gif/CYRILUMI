# Journal de la comparaison des sommes locales

**CYRILUMI · 25 décembre 2026 · Contrôles sous Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Voir la [note sur les contributions locales](H3-H9-somme-locale.md) pour les hypothèses, les sources et les commandes de reproduction.

## 1. Les deux comparaisons

La première voie part de la somme locale de `IndefRows.stepB` et choisit ses bases locales dans `basisAt`. La seconde emploie les bases d’un témoin de `BasePlaces`. L’inégalité `compare_direct` compare le coût direct et le plafond précédent avec ce même témoin. Elle ne postule pas une égalité entre deux choix de bases. Les deux variantes emploient ensuite la même implication de transport `passage_from_cap`.

Les deux conditions ponctuelles `SignedPoint` et `DirectPoint` conservent les estimations d’excès et de prix pour chaque mot, les six autres clauses, l’identification des moyennes et les représentations. Le calcul de la grille fournit une condition suffisante distincte. Aucune hypothèse d’existence n’est supprimée par le seul contrôle d’axiomes.

## 2. Compilation des modules publics

Les vingt-trois lemmes ci-dessous ont été compilés localement. Les extraits reprennent les commandes, les résultats des contrôles d’axiomes et les codes de sortie. Les avertissements de style et de variables de section inutilisées sont omis.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiSommeLocale.olean CyrilumiSommeLocale.lean
'Cyrilumi.SommeLocale.isBasisAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.SommeLocale.finite_and_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.SommeLocale.finite_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.SommeLocale.dual_of_total' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.8 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDivisionSignee.olean CyrilumiDivisionSignee.lean
'Cyrilumi.SommeLocale.base_division_of_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.SommeLocale.fixed_of_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.9 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiSupport.olean CyrilumiSupport.lean
'Cyrilumi.Cotes.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.places_exist' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.BasePlaces.trim_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.BasePlaces.trim_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.BasePlaces.trim_improves' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.4 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AmontGrilleTest.olean AmontGrilleTest.lean
'Cyrilumi.Cotes.grid_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.grid_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.gridTarget_fg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.grid_of_matrices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.grid_of_values' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 41.8 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiComparaisonLocale.olean CyrilumiComparaisonLocale.lean
'Cyrilumi.Cotes.BasePlaces.dual_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.BasePlaces.compare_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.BasePlaces.direct_le' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 40.0 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDivisionDirecte.olean CyrilumiDivisionDirecte.lean
'Cyrilumi.Cotes.SideMaps.smaller' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.base_division_of_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.fixed_of_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.direct_of_side' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.8 s
```

## 3. Relecture des six modules

Le contrôle initial, qui refusait tout nom déjà présent, s’est arrêté à l’entrée du cinquième module. Lean a produit la même équation auxiliaire `Cyrilumi.Cotes.BasePlaces.gramValue.eq_1` dans deux branches de la compilation.

Le [script de relecture](RelectureIdentites.lean) refuse toujours un nom déjà présent sauf pour des théorèmes auxiliaires de suffixe `.eq_1` dans `Cyrilumi.Cotes.BasePlaces`. Il vérifie alors l’égalité des paramètres d’univers, du type et du terme de preuve dans Lean. Une seule déclaration répond à ce cas ici. Les deux occurrences ne comptent pas comme deux résultats indépendants.

Le script utilise `Lean.Replay` sur les six modules indiqués. Les imports extérieurs sont pris comme point de départ. Le contrôle n’établit pas à lui seul les prémisses des théorèmes conditionnels.

```text
lean --tstack=131072 -j 2 --run RelectureIdentites.lean CyrilumiSommeLocale CyrilumiDivisionSignee CyrilumiSupport AmontGrilleTest CyrilumiComparaisonLocale CyrilumiDivisionDirecte
Lecture de CyrilumiSommeLocale
Lecture de CyrilumiDivisionSignee
Lecture de CyrilumiSupport
Lecture de AmontGrilleTest
Lecture de CyrilumiComparaisonLocale
Lecture de CyrilumiDivisionDirecte
Socle extérieur, 11270 modules. Aucun module cible déjà chargé.
OK CyrilumiSommeLocale | déclarations soumises 10 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiDivisionSignee | déclarations soumises 8 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiSupport | déclarations soumises 10 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK AmontGrilleTest | déclarations soumises 8 | noms déjà présents 0 | non sûres ou partielles écartées 0
Nom déjà présent dans le socle ou un module antérieur, Cyrilumi.Cotes.BasePlaces.gramValue.eq_1
Même déclaration auxiliaire, univers, type et preuve identiques pour Cyrilumi.Cotes.BasePlaces.gramValue.eq_1
OK CyrilumiComparaisonLocale | déclarations soumises 9 | noms déjà présents 1 | non sûres ou partielles écartées 0
OK CyrilumiDivisionDirecte | déclarations soumises 10 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 6 modules.

Exit = 0 | 22.7 s
```
