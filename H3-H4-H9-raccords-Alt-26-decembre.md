# H3, H4 et H9 · Conserver les mêmes lignes du comptage au transfert

**CYRILUMI · 26 décembre 2026 · Résultat conditionnel vérifié localement dans Lean 4.33.1**

Une famille peut admettre des lignes adaptées au comptage et d’autres adaptées aux hauteurs. Ces deux existences séparées ne garantissent pas qu’un même choix remplisse les deux fonctions. Pour rendre cette difficulté visible dans la preuve, nous fixons un sélecteur σ sur la classe large avant la restriction par le caractère. Pour une famille M de cette classe et une preuve h de son appartenance, la conclusion conserve explicitement l’égalité

**T = linesAt (σ M h).**

## Ce que l’on peut construire

1. **Compter avant la division.** Supposons donnés les deux niveaux, la stabilité, les conditions de bonne formation, une présentation de la ligne de départ et les identifications avec la réalisation complexe. On utilise en outre la multiplicité totale par fibre et les applications semi-linéaires dont les colonnes engendrent l’espace. Le lemme `Origin.exists_entry` construit ensemble une ligne identifiée à ces données et ses colonnes. En appliquant cette construction à chaque point, `source_count` obtient `CountRows` sans invoquer `DIVinN`. Cette indépendance évite un raisonnement circulaire.
2. **Préparer les lignes.** Les deux niveaux lisent les mêmes fonctions μ, κ et λ dans le même objet complexe. Lean vérifie ces trois identités par réduction des définitions. Pour le sélecteur issu des données de départ, `uniform_of_origins` réduit les entrées de `Uniform` à quatre groupes de conditions portant sur les hauteurs, le noyau arithmétique, le passage complexe et les métriques. Le lemme `prepare` en déduit la préparation sur les lignes choisies. Les seuils de validité peuvent différer.
3. **Obtenir le modèle.** Les hauteurs, les données du passage avec identification du réseau cible et deux identités de matrices de Gram suffisent pour `models_on`. On peut aussi tirer les conditions métriques de `Steps3` si l’on dispose de ce résultat. Seule sa définition a été reprise pour ce test.

## Revenir à la famille initiale pour LinkN

Le [critère de coût local](LinkN-cout-local-26-decembre.md) donne la constante A + 2C sur une famille munie des tables requises. Avec l’admissibilité et les deux majorations `NuBound` et `PointBound` prises comme hypothèses, on peut prendre A = 2000(C + 1)³.

Quand les tables sont disponibles sur une famille auxiliaire, le retour nécessite une correspondance des indices et des places sur le support tordu, la préservation des poids, des rangs et des échelles, ainsi qu’une borne de perte locale. Sous ces hypothèses de comparaison, `return_link` permet de revenir à M avec la constante A + 2C + c, où c mesure le surcoût. Les constantes sont communes aux points suffisamment grands de chaque famille.

## Conclusion commune et limite de la preuve

En combinant la préparation et l’une des voies numériques avec l’existence des familles à l’échelle demandée, la masse, le comptage global et la restriction de classe appropriée, `select_joint` rassemble les conclusions. Sa spécialisation `reference_tables` à l’exposant 2 donne, sur une même famille M et les mêmes lignes T, les cinq propriétés ci-dessous.

- `LinkN M` et `ModelsOn M T`.
- `DIVinN M`, `BridgeRowsF M T 2 H` et `Primitives M T (A₀ ε M.cOut)`, où A₀ désigne ici le seuil de hauteur.

Les estimations de transfert portent alors sur tous les indices de fenêtres [Y, Y^(3/2)] pour des Y arbitrairement grands.

**La réalisation arithmétique reste ouverte.** Il faut encore extraire les données de départ d’un choix de référence commun, vérifier les prédicats de classe et fournir uniformément les quatre groupes de conditions. Cela comprend la construction des faces de division, les bornes de hauteur et l’identification du réseau cible. Si l’on utilise la coupure de la preuve de référence, il faut aussi vérifier la comparaison pour cette coupure précise. Cette étape ne démontre ni H3, H4 et H9 sans hypothèses supplémentaires, ni l’hypothèse de Riemann.

## Périmètre des vérifications

Les trois fichiers initiaux se sont arrêtés au chargement des dépendances de `HefunFunTop` et de `CutPassage3`, puis du raccord primitif pour la sélection. Les versions décomposées de `RaccordPrimitifAlt`, `RaccordBlocsAlt` et `RaccordSelectionAlt` ont compilé localement, ainsi que les modules de synthèse. Le contrôle porte sur neuf modules du projet et six dépendances reconstruites à partir de 35 fichiers de la [révision ab0b7522 de la formalisation d’Alpöge et Claude](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Les 63 rapports d’axiomes ne signalent que les axiomes usuels de Lean, sans `sorryAx`. Ils ne constituent pas une compilation de l’arbre de référence complet.

Empreinte SHA-256 du module de synthèse `CyrilumiModeles26.lean`

`23c12301ec0f0c70466cc0dc1aca8bab6ba263ad1dfaddfec6de7ebfb2c2ee7e`

Cyril Szymanski, avec ChatGPT et Codex
