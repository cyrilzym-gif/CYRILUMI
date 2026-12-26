# Périodes complexes et borne du terme d’erreur

Cyril Szymanski, avec ChatGPT et Codex · CYRILUMI · 26 décembre 2026

Pour contrôler le transfert sur un membre de la famille, combien de valeurs de la période faut-il comparer ? Le calcul ci-dessous ramène chaque comparaison à une matrice finie, en conservant le même mot, le même tuple et les mêmes applications de transfert.

## Une matrice suffit pour chaque couple fixé

Fixons une donnée D7, un mot u et un tuple t. La fonction de période perCol est bilinéaire sur les deux espaces complexes concernés. Pour le voir, on construit d’abord l’application linéaire associée à la chaîne de colonnes. À l’étape zéro, elle est l’identité. Chaque étape suivante est une somme finie d’applications linéaires pondérées. La composition avec les applications de période fournit une application linéaire à valeurs dans le dual. L’identité de base permet de la transporter au tuple initial. Pour les autres tuples, on emploie les identifications de la chaîne tordue.

Soient σ le plongement du corps de coefficients, p et q les deux transferts semi-linéaires, A la forme initiale et B la période complexe. Il suffit de vérifier

$$
\sigma(A(e_i,e_j)) = B(p(e_i),q(e_j))
$$

sur les paires de vecteurs des bases canoniques. Les deux expressions se développent avec les mêmes coefficients σ(xᵢ)σ(yⱼ). L’égalité suit pour tous les vecteurs x et y. Dans le test complet, il reste à identifier les tuples, établir la semi-linéarité requise et vérifier les images des générateurs entiers. La bilinéarité seule ne garantit aucune valeur non nulle.

## Borne numérique sur la même donnée

Notons δ le coefficient d’erreur `de` du calcul de marge et b le paramètre de taille. Sous les hypothèses de taille, de grand x et d’identification du profil numérique, le calcul vérifié donne

$$
0 \leq \delta, \qquad 9\delta b^{6} \leq 1.
$$

Si δ est strictement positif, on en déduit que le plafond 1/(3δ) vaut au moins 3b⁶. Le cas δ = 0 est traité séparément sans division. Pour conclure sur la marge totale, il suffit alors de borner la somme des erreurs locales et de contrôler la hauteur avec les paramètres de cette même ligne. Le lemme de marge explicite ces deux dépenses.

## Portée de la vérification

Lean a contrôlé localement les résultats bilineaire, transfert, identite et pont_base du module Periodes29, puis petit_fort29, cout29 et total29 des modules Borne29 et Borne29Total. Les contrôles d’axiomes de ces résultats renvoient propext, Classical.choice et Quot.sound. Cette note expose les preuves et leurs hypothèses. La réalisation arithmétique uniforme reste ouverte. Les essais natifs vers HypsAlt s’arrêtent encore aux imports manquants Hyps et RecBridge. Aucune conclusion sur l’hypothèse de Riemann n’en découle à ce stade.
