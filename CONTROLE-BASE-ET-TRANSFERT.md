# Contrôle du prix de base et du relèvement intégral

**CYRILUMI · 26 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Ces compilations reprennent les dépendances précompilées du projet. Les sorties ci-dessous conservent les commandes, les relevés d’axiomes et les codes de retour. Les avertissements de style sont omis.

## [CyrilumiPrixSansExces](./CyrilumiPrixSansExces.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPrixSansExces.olean CyrilumiPrixSansExces.lean
'Cyrilumi.Cotes.Representations.no_loss_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.price_from_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.prices_from_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.aligned_from_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 81.6 s
```

## [CyrilumiReserveBase](./CyrilumiReserveBase.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiReserveBase.olean CyrilumiReserveBase.lean
'Cyrilumi.Cotes.Representations.reserve28' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.cell_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.full_price_of_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.prices_from_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.maps_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.windows_with_base' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 58.8 s
```

## [CyrilumiUneBase](./CyrilumiUneBase.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiUneBase.olean CyrilumiUneBase.lean
'Cyrilumi.Cotes.Representations.one_suffices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.select_one_base' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 57.0 s
```

## [CyrilumiPremiersDuTransfert](./CyrilumiPremiersDuTransfert.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPremiersDuTransfert.olean CyrilumiPremiersDuTransfert.lean
'Cyrilumi.Relevement.mem_iff_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Relevement.lift_width_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Relevement.twice_is_not_enough' depends on axioms: [propext]
Exit = 0 | 17.1 s
```

## Portée de ces vérifications

Les quinze relevés ci-dessus décrivent les axiomes des théorèmes compilés localement. Les hypothèses des implications figurent dans les types de ces théorèmes. La construction arithmétique qui doit les fournir reste à vérifier. La compilation des trois premiers fichiers réutilise les dépendances de travail précompilées de CYRILUMI et celles de la formalisation Alpöge et Claude, ab0b7522. Le dernier module importe uniquement des modules de Mathlib.

Le contrôle automatique de la branche principale et cette compilation locale se déroulent dans des environnements différents. Lors de la publication précédente, le [test automatique du dépôt](https://github.com/cyrilzym-gif/CYRILUMI/actions/runs/51921771477/job/160530457667) s’est arrêté avant Lean sur l’import local manquant **Agregat**. Le vérificateur de la partie rationnelle attend aussi des sources sans import historique direct de **Formalism**. Les contrôles existants n’ont pas été modifiés. Le dépôt ne suffit pas à lui seul pour reconstruire les modules de recherche.
