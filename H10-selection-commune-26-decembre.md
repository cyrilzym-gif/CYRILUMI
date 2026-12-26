# H10 sur une sélection arithmétique commune

Cyril Szymanski, avec ChatGPT et Codex · CYRILUMI · 26 décembre 2026

**Résultat conditionnel.** On déduit les neuf conclusions de H10 sur la même famille à partir d’hypothèses locales explicites. Leur réalisation sur les familles arithmétiques de référence reste ouverte.

Cette synthèse réunit les notes sur [les périodes](Matrice-commune-des-periodes-26-decembre.md), [les trois sommes](Trois-sommes-locales-26-decembre.md) et [les réseaux entiers](H10-reseaux-et-seuil-entier-26-decembre.md).

## Les hypothèses conservées

On fixe une famille $M$, une sélection $B$ et une constante $C\geq0$. Au-delà d’un seuil commun, les données suivantes portent sur le même indice $i$ et le même mot $u$ du membre $D=M.D(x,i)$.

| Domaine | Hypothèses encore nécessaires dans H10.Tronc |
|---|---|
| Actions, commutation et intégralité | DiaFi, CrossDia, UnfAll, UComm, IntAtT, IntOffT |
| Dimension et pentes | FreeT ou le critère de traces ci-dessous, SlopeLine, LemB |
| Niveaux | LatticeChainWithoutLast pour C, LevelChainUOperatorCommutation, KDia |

Il faut en outre les conclusions 6 et 9. Dans la définition de HypsAlt, aPt0 porte la sixième et aP10 contient la neuvième avec une estimation tordue. Pour une instance déjà fournie, leurs seuils peuvent être réunis en prenant leur maximum. Si l’on cherche à construire cette instance, il faut justifier ces deux champs indépendamment. La sixième conclusion peut aussi être obtenue par la comparaison des classes et un témoin Pend avec concordance des signatures archimédiennes. Cette voie conserve les obligations intégrales de Pend.

## Le calcul de dimension

Soit $W(S)$ l’intersection de l’espace initial et des noyaux des opérateurs de norme associés aux places de $S$. On demande que, pour toute partie non vide $S$, il existe $v\in S$ dont la norme agisse sur $W(S\setminus\{v\})$ avec une trace égale à la dimension de cet espace. Cet opérateur $P$ vérifie $P^2=(T-1)P$. En passant par son image, on obtient $\mathrm{tr}(P)=(T-1)\dim\mathrm{im}(P)$. La formule du rang donne le facteur $1-1/(T-1)$ à chaque étape. Après $f$ étapes, on obtient

$$
\dim W(\mathrm{toutes\ les\ places})=D.duS(u)\left(1-\frac1{T-1}\right)^f.
$$

La stabilité et la valeur de ces traces restent à vérifier. La positivité du rang utilise aussi ChosenProviso de l’étape précédente.

## Un budget de valuation par niveau

À une place $w$ au-dessus de $T$, posons $q_w=\lceil e_w m E_T(w)\rceil$, $r_w=\mathrm{expT}(w)$ et $b_w=((t+1)/2)\,\#VV(w)\,m(m+1)/2$. Le nombre $e_w$ est l’indice de ramification. Au niveau $i$, on cherche une borne entière $k_i$ pour la valuation d’un scalaire rendant l’image par $U_{i+1}K_i$ entière dans le réseau suivant. On peut le vérifier sur des générateurs. Sous les hypothèses de stabilité, de commutation et le cadre de Hida, la neuvième condition découle de

$$
\sum_{i=0}^{m-1} k_i+e_w b_w\leq q_w+e_w r_w.
$$

Le produit $a$ des coefficients a une valuation au plus égale à la somme des $k_i$. La commutation donne la puissance $T^{b_w}$. Pour un coefficient admissible $c$, le quotient $cT^{r_w}/(aT^{b_w})$ appartient à l’anneau local. On multiplie le dernier vecteur par ce quotient. L’inégalité laisse répartir les pertes entre niveaux. Les valeurs des $k_i$ restent à établir.

## Portée du raccord

H10.famille donne la constante finale $C+1$. Le théorème raccord30 conserve sur la même sélection la borne tordue, les conclusions de H10, la plénitude de RR, les rangs, la géométrie et les propriétés locales sous les hypothèses indiquées et les mesures de chaque ligne. Les deux matrices entières de présentation, la concordance des périodes, les déterminants de Gram et les indices locaux doivent encore être réalisés ensemble.

Le lot local de l’étape 30 comprend 13 modules compilés et 77 rapports d’axiomes limités aux axiomes usuels de Lean, en réutilisant des preuves de la révision ab0b7522 du projet de référence d’Alpöge et Claude. Le regroupement générique des deux champs compile sur les imports natifs disponibles. La spécialisation à HypsAlt s’arrête au chargement du module ThirdPlaceSeries.Hyps. Le portage complet s’arrête sur RecBridge. La compilation native du raccord reste donc à faire. Cette note ne revendique aucune preuve de l’hypothèse de Riemann.
