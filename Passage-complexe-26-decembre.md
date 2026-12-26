# Passage complexe sur une même sélection

CYRILUMI · 26 décembre 2026 · Cyril Szymanski, avec ChatGPT et Codex

**Résultat conditionnel.** On peut concentrer le contrôle de rationalité au niveau principal. Les deux niveaux associés à la ligne choisie en héritent lorsque les applications de coordonnées satisfont les hypothèses d’injectivité, d’image et d’inclusion rationnelle précisées ci-dessous. L’existence de familles arithmétiques vérifiant simultanément toutes les conditions de H3, H4 et H9 reste ouverte dans ce travail.

## Pourquoi un système complexe redescend au corps de départ

Fixons un plongement $σ$ du corps de nombres $K$ dans les complexes. Soient une matrice $A$ et un vecteur $q$ à coefficients dans $K$. Si $σ(A)z=σ(q)$ admet une solution complexe, on peut choisir une rétraction $K$-linéaire $u$ du plongement. Elle existe en complétant une base de son image. Appliquée à chaque coordonnée, elle donne $A u(z)=q$. Cette étape donne une solution dans le corps. Elle ne donne aucune garantie d’intégralité dans son anneau d’entiers.

## Des tests aux deux niveaux

1. On considère l’application principale de référence $F$ et les applications $G_t$ dont l’image est contenue dans celle de $F$. Un même système fini de formes linéaires $e$ doit rendre $eF$ injective et prendre des valeurs dans $σ(K)$ sur les colonnes de $F$ et des $G_t$.
2. Pour une colonne de $G_t$, on résout le système testé sur $K$ par la descente précédente. L’injectivité de $eF$ identifie la solution plongée à la coordonnée complexe de départ. C’est le contenu de **principal_from_tests**.
3. Pour chaque niveau, les inclusions rationnelles dans le niveau principal transportent ses colonnes. Les conditions sur les images assurent l’existence d’un antécédent complexe. Une seconde descente, puis l’injectivité de l’application du niveau, donnent les coordonnées sur $K$. Le lemme **rational_levels** traite les deux niveaux pour la même donnée.

## Ce que le contrôle Lean établit

Dans l’environnement local de Lean 4.33.1, **Origin.passFromTests** construit la donnée de passage sous ces conditions et sous les hypothèses restantes sur les représentations, les multiplicités, la normalisation et l’identification entière et métrique de la cible. Les preuves de référence **transferS_holds** et **invS_holds** ont également été recompilées localement à partir des sources d’Alpöge et Claude, révision ab0b7522, pour le transfert et l’invariance des formes de quotient. Ces vérifications utilisent des extraits de référence contrôlés. Les rapports d’axiomes de ces résultats ne signalent que l’extensionalité propositionnelle, le choix classique et la règle des quotients.

Le chargement natif du raccord à **HypsAlt** s’arrête avant l’examen de la preuve. Le premier essai requiert **Hyps.olean** et le portage séparé requiert dès son premier module **RecBridge.olean**. Ces deux objets manquent localement. Les tests séparateurs et les identifications de réseaux restent à produire uniformément sur les familles arithmétiques de référence.
