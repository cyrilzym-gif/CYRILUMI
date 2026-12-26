# Des périodes aux identifications intégrales sur une même ligne

CYRILUMI · 26 décembre 2026 · Cyril Szymanski, avec ChatGPT et Codex

**Résultat conditionnel.** On fixe une entrée P et les deux niveaux qu’elle détermine. La construction des colonnes conserve l’espace choisi, la ligne de base et la cible du second niveau. Pour identifier les réseaux entiers, deux inclusions sur des générateurs suffisent. Ces deux résultats ont été contrôlés séparément sous Lean 4.33.1 dans l’environnement local de travail.

## Pourquoi la colonne est bien définie

Au point de base, soit q une projection surjective et soit p la période pour un mot et une première variable fixés. Si p s’annule sur le noyau de q, on définit la valeur de la colonne en y par p(v), où q(v) = y. Pour deux antécédents v et w, leur différence appartient au noyau. On a donc p(v) = p(w). La formule ne dépend d’aucun choix de section.

Dans la formalisation locale, `valeur` établit cette identité. Sous les hypothèses géométriques de `Geometrie`, `Col28.paquet` reconstruit le paquet de colonnes. Les projections `niveau_base`, `niveau_col` et `formule_B` précisent quelles données sont conservées.

## Le test dans les deux sens

Soient K un corps de nombres, O son anneau d’entiers, e un isomorphisme K-linéaire et L, M les O-modules engendrés respectivement par deux ensembles finis S et T. Il suffit de vérifier les deux conditions suivantes.

1. Pour tout s dans S, e(s) appartient à M.
2. Pour tout t dans T, l’image réciproque de t par e appartient à L.

La première donne e(L) ⊆ M par linéarité sur O. La seconde donne M ⊆ e(L). L’isomorphisme se restreint donc aux réseaux entiers, même lorsqu’on ne dispose pas d’une base libre sur O. Pour voir la nécessité de contrôler le retour, la multiplication par 2 est inversible sur les rationnels et envoie les entiers dans les entiers, mais son image omet 1.

Le contrôle des métriques s’effectue par les coefficients des matrices de Gram à chaque place infinie. La sesquilinéarité propage l’égalité à tous les vecteurs. Le contrôle de l’accouplement bilinéaire procède de même sur les paires de vecteurs de base.

## Portée de la vérification

Les rapports d’axiomes de `tieTests`, `isoEntier`, `bkTests`, `depuis_colonnes_apply`, `valeur` et `paquet` ne mentionnent que `propext`, `Classical.choice` et `Quot.sound`. Le contrôle local utilise des extraits de la formalisation d’Alpöge et Claude, révision `ab0b7522`.

La production uniforme des vecteurs, les tests arithmétiques sur les familles de référence et les estimations de hauteur restent à établir ensemble. L’essai qui importe directement `ThirdPlaceSeries.Hyps` s’arrête avant l’examen de la preuve, faute de module compilé. La réalisation simultanée de H3, H4 et H9 reste ouverte.
