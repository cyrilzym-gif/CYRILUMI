# Rang du réseau de division et compatibilités géométriques

Cyril Szymanski, avec ChatGPT et Codex · CYRILUMI · 26 décembre 2026

Fixons une famille de référence M, une abscisse x strictement supérieure à son seuil initial, un indice i et un mot u. Toutes les quantités qui suivent concernent ce même membre. On note n la dimension de l’espace initial de colonnes, r le rang du réseau de division, T le premier associé au mot et f le nombre de conditions de norme.

## Combien de dimensions perd-on ?

Restreignons chaque opérateur de norme à l’espace initial et formons J en réunissant ces applications dans le produit de leurs images. On a exactement

$$
r+\dim_{\mathbb C}\operatorname{im}J=n.
$$

En effet, le noyau de J s’identifie à l’intersection de tous les noyaux dans l’espace initial. L’identification du réseau de division avec cet espace ramifié en donne la dimension. Le théorème du rang conclut. La positivité équivaut donc à la stricte inégalité entre la dimension de l’image commune et n. Il suffit que la somme des dimensions des images individuelles soit strictement inférieure à n. Si des contraintes se répètent, cette somme peut surestimer la perte.

## Ce que l’arithmétique impose déjà

Le niveau $A=Q_S q d(g_0 g_1)^2$ divise $T-1$ par la congruence de norme. Les conditions sur les facteurs donnent $A\ge 64$, donc $T\ge65$. Les paramètres de la famille donnent aussi $g_j\ge k^8$ pour les deux indices, d’où

$$
T-1\ge4k^{32}\ge4k^{31} f\ge 2f.
$$

Ces inégalités n’exigent aucune formule de dimension. Elles ne suffisent pas à exclure un noyau nul.

## Deux dimensions et un même facteur entier

Supposons maintenant la formule de dimension $r=n(1-1/(T-1))^f$ et la condition de sélection ChosenProviso avec constante strictement positive, à une abscisse où celle-ci s’applique. Elle assure $n>0$. En multipliant par $(T-1)^f$ et en utilisant la coprimalité de deux entiers consécutifs, on obtient un même entier $b>0$ tel que

$$
n=(T-1)^f b,\qquad r=(T-2)^f b.
$$

En particulier $r\ge (T-2)^f$. La divisibilité de n fournit aussi un contrôle nécessaire pour chaque exemple proposé.

## Géométrie sur la même entrée

Sous les hypothèses structurelles de la ligne et les relations de Hecke, H3 se ramène à vérifier l’inclusion sur les colonnes des projections. En effet, si x est dans l’espace propre de caractère p, chaque autre projection $P_q$ commute avec les opérateurs de Hecke. En choisissant un opérateur qui sépare p et q, on obtient $(\lambda_q-\lambda_p)P_q x=0$. Il reste donc $x=P_p x$.

Pour H4, il suffit ensuite de comparer les matrices de Gram sur les colonnes transportées et les vecteurs de la base. Pour l’orthogonalité aux autres places, on vérifie l’adjonction des projections sur les paires de vecteurs de base. La sesquilinéarité prolonge chaque identité à l’espace voulu.

## Portée

Les résultats locaux rang_exact, rang_positif, rang_par_somme, T_min, T_f, commun, minoration_niveau, compatibles et geometrie ont été contrôlés par Lean dans Defaut29, Rang29 et Geo29. Les rapports d’axiomes interrogés font seulement intervenir propext, Classical.choice et Quot.sound. Il faut encore justifier sur les familles de référence une condition qui garantit la positivité et fournir les vérifications géométriques concrètes. La compilation native du raccord à HypsAlt reste bloquée dès les imports. Cette étape ne démontre pas l’hypothèse de Riemann.

[Étape précédente sur les périodes et le budget](Periodes-et-bornes-26-decembre.md)
