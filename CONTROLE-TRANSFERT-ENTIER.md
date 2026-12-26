# Contrôle du transfert entier par les blocs

**CYRILUMI · 26 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Ces compilations reprennent les dépendances précompilées du projet. Les sorties ci-dessous conservent les commandes, les relevés d’axiomes et les codes de retour. Les avertissements de style sont omis.

## [CyrilumiTransfertEntier](./CyrilumiTransfertEntier.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiTransfertEntier.olean CyrilumiTransfertEntier.lean
'Cyrilumi.Transfert.inverseImage_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.restrict_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.integral_of_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.2 s
```

## [CyrilumiLignesEntieres](./CyrilumiLignesEntieres.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiLignesEntieres.olean CyrilumiLignesEntieres.lean
'Cyrilumi.Transfert.shared_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 45.5 s
```

## [CyrilumiCibleEntiere](./CyrilumiCibleEntiere.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiCibleEntiere.olean CyrilumiCibleEntiere.lean
'Cyrilumi.Transfert.to_target' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 59.0 s
```

## Portée

Les cinq relevés concernent des théorèmes sous hypothèses. Les propriétés des blocs, les relations entre matrices et les données de représentation sont explicites dans les énoncés. La vérification réutilise notamment les dépendances de travail **BlocsLocaux** et **PassageRepresentations**. Elle ne recompile pas l’ensemble de la formalisation Alpöge et Claude, ab0b7522. Le dépôt public seul ne contient pas toutes ces dépendances. Les règles du contrôle automatique n’ont pas été modifiées.
