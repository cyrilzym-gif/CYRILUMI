# H9 · Vérifier les deux conditions d’intégralité

CYRILUMI · 25 décembre 2026 · Lean 4.33.1

Cyril Szymanski avec ChatGPT et Codex. Voir [la note sur les matrices et les inclusions](H9-matrices.md).

## Dépendances

Reprendre les quatre modules de calcul de [l’étape précédente](CONTROLE-LIGNES.md) avec leurs dépendances. Les adaptations locales du dernier passage aux familles ne sont pas nécessaires pour les trois modules de cette note. Deux modules supplémentaires de la preuve longue d’Alpöge et Claude, version [ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522), ont été compilés dans cet ordre.

1. `Formalism.QuotientMetricDivisors.Statement`
2. `Formalism.QuotientMetricDivisors.LatticeGlueUnique`

Conserver la même arborescence pour les modules compilés de Formalism. Au sein de celle-ci, la commande pour une source de chemin P.lean est `lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o P.olean P.lean`. Placer ensuite le dossier des nouveaux modules en tête de LEAN_PATH avec les dépendances précédentes et exécuter depuis ce dossier les commandes suivantes.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiLocal.olean CyrilumiLocal.lean
leanchecker --verbose CyrilumiLocal
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiMatrices.olean CyrilumiMatrices.lean
leanchecker --verbose CyrilumiMatrices
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiIndice.olean CyrilumiIndice.lean
leanchecker --verbose CyrilumiIndice
python exemple_inclusions.py
```

Le test en Python doit s’exécuter avec les assertions activées. Il vérifie le calcul exact du groupe fini et du rapport des carrés de normes. La déduction sur les pentes et l’application numérique du décalage global au budget sont sur papier.

## Axiomes relevés

```text
CyrilumiLocal
'Cyrilumi.Blocs.glue_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.avg_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.norm_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.from_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiMatrices
'Cyrilumi.Blocs.rows_of_glue' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiIndice
'Cyrilumi.Blocs.integral_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.height_index' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.index_total' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Relectures

```text
leanchecker.exe --verbose CyrilumiLocal
replaying CyrilumiLocal
Exit = 0 | 64.6 s

leanchecker.exe --verbose CyrilumiMatrices
replaying CyrilumiMatrices
Exit = 0 | 65.0 s

leanchecker.exe --verbose CyrilumiIndice
replaying CyrilumiIndice
Exit = 0 | 65.9 s
```

Le contrôle porte sur les trois modules indiqués et tient les dépendances importées pour acquises. `rows_of_glue` conclut à `Rows` sous les hypothèses matricielles écrites dans son type. `index_total` démontre une comparaison sur les sommes réelles avec un décalage qui dépend de l’entier choisi. Ces deux résultats n’impliquent pas l’existence de toutes les données d’une démonstration de l’hypothèse de Riemann.
