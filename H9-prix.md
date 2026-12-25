# H9 — Deux réseaux et un seuil choisi d’après les coûts des tests

**CYRILUMI · 25 décembre 2026 · Réduction conditionnelle**

Cyril Szymanski avec ChatGPT et Codex. Cette note part de la difficulté indiquée dans la [section 3 du calcul sur H4 et H9](H4-H9-passage.md). Les [tests de base](H9-base.md) peuvent porter sur un réseau différent du réseau de lignes utilisé à l’arrivée. Nous donnons une condition suffisante pour transporter leurs bornes en conservant les coûts individuels.

## 1. La borne

Soient $L$ le réseau de lignes à l’arrivée et $A$ un réseau de base, sur le même corps $K$. On note $d>0$ le rang réel de $L$ et $P_A(T)$ la somme des excès positifs des pentes normalisées de $A$ au-dessus de $T$.

Nous supposons que $n$ applications linéaires de l’espace de $L$ vers celui de $A$ envoient $L$ dans $A$, ont chacune une hauteur au plus $h$ et séparent les vecteurs dans l’espace engendré par $L$. Il suffit que leur noyau commun soit nul sur cet espace. Le sens des applications est important.

Pour le calcul de H9, on note $\sigma$ la moyenne pondérée des pentes sources diminuées des hauteurs après modification et $R$ la coupure finale. Le coût à majorer est $C(\sigma-R)$ dans les notations de la note précédente. La fraction $q$ des pentes du dual de $L$ strictement inférieures à $\sigma-R$ est mesurée au seuil final.

Pour tout $T$ on obtient

$$
C(\sigma-R)\le \frac{n}{d}P_A(T)+q(\sigma+T+h-R).
$$

En effet, la [comparaison par les images](H9-images.md) majore $P_L(T+h)$ par $n P_A(T)$. La [dualité](H9-primal.md) donne $C(-T-h)=P_L(T+h)/d$. On conclut par la majoration signée entre les seuils $-T-h$ et $\sigma-R$. C’est `signed_from_other` dans [CyrilumiNiveauxGrille.lean](CyrilumiNiveauxGrille.lean).

En particulier, si $P_A(T)=0$, le premier terme disparaît. On obtient la condition de rang de la note précédente au seuil $T+h$. Si $P_A(T)>0$, son coût est conservé dans la formule. La correction signée peut alors être négative.

## 2. Des tests avec des bornes différentes

Sur $A$, reprenons les [tests séparants](H9-tests.md) de coûts majorés respectivement par $p_j$. Pour le cadre ajusté par $\kappa$, la moyenne des logarithmes des facteurs est $m_\kappa$. Le calcul de base fournit pour chaque seuil $u$ l’inégalité

$$
P_A(u-m_\kappa)\le [K:\mathbb Q]\sum_j(p_j-u)_+.
$$

En posant

$$
c=\frac{n[K:\mathbb Q]}{d},\qquad z=\sigma+h-m_\kappa-R,
$$

on en déduit pour **tout** $u\in\mathbb R$

$$
\boxed{C(\sigma-R)\le F(u)=c\sum_j(p_j-u)_+ + q(u+z).}
$$

Le coefficient du premier terme tient compte à la fois du nombre d’applications entre les réseaux et des multiplicités réelles. Un choix utilisable sans calculer $q$ est $u=-z$. Il annule la correction. Un autre choix, $u\ge\max_j p_j$ lorsque la liste est non vide, annule la somme des excès. Ces deux possibilités ne donnent pas toujours la plus petite borne.

## 3. Comment choisir le seuil

Il suffit de choisir $u$ tel que

$$
c\,\#\{j:p_j>u\}\le q\le c\,\#\{j:p_j\ge u\}.
$$

En effet, pour $v\ge u$, chaque terme déjà positif peut baisser d’au plus $v-u$ et les autres restent nuls. Ainsi

$$
F(v)-F(u)\ge (q-c\,\#\{j:p_j>u\})(v-u)\ge0.
$$

Pour $v\le u$, chaque terme de prix supérieur **ou égal** à $u$ augmente de $u-v$. Les autres termes ne diminuent pas. On a donc

$$
F(v)-F(u)\ge (c\,\#\{j:p_j\ge u\}-q)(u-v)\ge0.
$$

Les deux inégalités expliquent pourquoi il faut traiter les égalités différemment des deux côtés. L’optimalité s’entend pour les applications et les prix choisis, parmi les majorants $F(v)$ de la section 2. Il s’agit du calcul usuel du minimum d’une fonction convexe affine par morceaux.

Si la liste compte $J$ prix, $c>0$ et $0<q\le cJ$, il suffit de trier les prix par ordre décroissant et de choisir celui de rang $\lceil q/c\rceil$, en numérotant à partir de $1$. Si $q=0$, prendre un seuil au moins égal à tous les prix. Dans l’application, $q\le cJ$ est automatique. En effet, pour $u$ inférieur à tous les prix, $F(u)=c\sum_j p_j+qz+(q-cJ)u$. Si $q>cJ$, cette expression tend vers $-\infty$ quand $u$ tend vers $-\infty$. Cela contredit $0\le C(\sigma-R)\le F(u)$ pour tout $u$. Le même raisonnement vaut pour une liste vide, avec une somme nulle. Si $c=0$, il impose $q=0$.

En notant $p_{(1)}\ge\cdots\ge p_{(J)}$ les prix triés et $k=\lceil q/c\rceil$ lorsque $c,q>0$, le minimum s’écrit donc

$$
qz+c\sum_{j<k} p_{(j)}+(q-c(k-1))p_{(k)}.
$$

Cette identité se lit en remplaçant $u$ par $p_{(k)}$ dans $F$. Pour $j<k$ les prix égaux au seuil contribuent pour zéro dans la différence. La sélection par tri, l’argument à $-\infty$ et cette réécriture sont donnés ici sur papier. La preuve Lean de `optimal` suppose la condition de comptage au seuil proposé.

**Exemple contrôlé dans Lean.** Pour les prix $0,2,10$, avec $c=1/3$, $q=1/2$ et $z=0$, le seuil $2$ vérifie $1/3\le1/2\le2/3$.

| Seuil $u$ | Somme pondérée des excès | Correction | Borne $F(u)$ |
|---|---:|---:|---:|
| $0$ | $4$ | $0$ | $4$ |
| $2$ | $8/3$ | $1$ | $11/3$ |
| $10$ | $0$ | $5$ | $5$ |

Le gain porte sur le majorant. Cet exemple scalaire ne prétend pas réaliser simultanément ces valeurs dans une famille arithmétique.

## 4. Application sur papier aux deux niveaux

Dans les notations du [critère commun à H1 et H9](H1-H9-critere.md), prenons ici $L=R_1$ et le réseau de base $R_0$. Supposons les identifications isométriques, les inclusions, l’orthogonalité à chaque place infinie et les propriétés des cartes du critère. On suppose que le réseau de départ $R_1$ engendre son espace. Écrivons $\ell=\log G$ et $N=\max_s n_s$.

**Pour H9, on peut passer de $(21/2)\ell$ à $10\ell$ sous les hypothèses initiales de ce critère.** La différence vient de l’estimation de la norme de chaque coordonnée. On conserve $N$ comme facteur dans le comptage des rangs.

En effet, pour $y\in R_1$, écrivons $G y=\sum_s b_s$ dans la somme orthogonale des $B_s$. La décomposition est unique, et ses projections se prolongent linéairement à l’espace engendré. Pour chaque $1\le j\le N$, prenons

$$
f_j(y)=h_0 G^3\sum_s x_{s,j}(b_s),
$$

où les cartes absentes sont nulles. L’intégralité par $G^3$ donne $f_j(y)\in h_0 C\subseteq R_0$. Si toutes les images sont nulles, l’orthogonalité des $U_s$ annule les images bloc par bloc. L’injectivité conjointe dans chaque bloc donne $b_s=0$ pour tout $s$, puis $y=0$.

À chaque place, les normes sur $R_i$ sont les normes ambiantes divisées par $\sqrt{h_i}$. Les cartes de bloc sont contractantes. Pour chaque $j$ fixé, on obtient

$$
\|f_j(y)\|_{R_0}^2
\le h_0 G^6\sum_s\|b_s\|^2
=h_0h_1G^8\|y\|_{R_1}^2
\le G^{10}\|y\|_{R_1}^2.
$$

Le même calcul s’applique à l’espace à chaque place par les projections linéaires. La [hauteur](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HarderNarasimhan/StatementPl.lean#L55-L62) est la moyenne des logarithmes des normes au carré, d’où $h\le10\ell$ pour chaque application non nulle. Les applications nulles peuvent être omises.

La comparaison des rangs intégrée donne donc, pour les moyennes $E_M$ du critère commun et les rangs sur le corps $r=r(R_0)$ et $S=r(R_1)$,

$$
E_{R_1}(B+10\ell)\le \frac{Nr}{S}E_{R_0}(B)\le 2E_{R_0}(B).
$$

Avec l’hypothèse renforcée d’intégralité par $G$, le même calcul remplace $G^8$ par $G^4$ et retrouve $6\ell$. Dans ces deux calculs, l’inégalité $n_s^2\le G$ n’a pas servi à estimer les normes individuelles. On utilise toujours $Nr/S\le2$ pour passer aux moyennes. La comparaison des moyennes de H1 requiert ses propres hypothèses de degré.

[Le contrôle par coordonnée](CyrilumiColonnes.lean) vérifie séparément deux implications. Le lemme `single_column` traduit les inégalités scalaires d’orthogonalité et de contraction en une borne au carré de facteur $G^{2e+4}$, où $e=3$ ou $1$ est l’exposant d’intégralité. Les lemmes `height_column` et `transfer_columns` passent d’une borne des normes d’opérateur au carré à la hauteur puis au degré positif. La construction des projections, leur intégralité et la déduction des bornes d’opérateur à partir des hypothèses géométriques sur les blocs restent données sur papier.

## 5. Insertion dans la réduction

Dans [CyrilumiFamillePrix.lean](CyrilumiFamillePrix.lean), `Offered` demande pour chaque translaté les applications entre réseaux, les tests de base, leurs propriétés et un majorant $v_i$ de la valeur $F_i(u_i)$. Le champ `PriceBudget` conserve les données de division `DivisionSansComparaison` et demande sur le groupe des translatés $\mathcal A$ la borne

$$
\frac{1}{|\mathcal A|}\sum_{i\in\mathcal A} v_i
\le 2m^2 b x^\varepsilon.
$$

La moyenne est uniforme. Les réseaux, applications, prix et seuils peuvent dépendre du translaté. Le résultat `division_of_prices` en déduit `DivisionBudget` et permet d’employer la même [réduction vers les zéros](REDUCTION-CONDITIONNELLE.md). Le choix optimal est facultatif. Pour atteindre le budget, n’importe quel seuil donnant une borne suffisante convient.

Le théorème `rh_of_prices` conserve les quatorze autres champs, les constantes, le contexte, les choix, les deux comparaisons de mesures et les hypothèses `Available` de la [voie commune à H4 et H9](H4-H9-passage.md). La condition sur les tests remplace le champ de division de cette voie.

## 6. Limite arithmétique et vérification

Le [passage entre deux niveaux de la preuve longue](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/GlobalTheory/DivPassageP.lean#L163-L207) d’Alpöge et Claude, version ab0b7522, compare les réseaux dans un espace commun, avec des changements de cadre. Il reste à construire ou à extraire les applications dans le sens requis avec une borne de hauteur tenant compte des dénominateurs. Il faut ensuite obtenir des tests sur le réseau de base et démontrer la borne moyenne. Rien dans le calcul d’optimisation ne produit ces données. La nouveauté par rapport à la littérature ne fait pas l’objet d’une revendication.

[CyrilumiPrix.lean](CyrilumiPrix.lean) contient le calcul du minimum, l’exemple et `test_envelope`. Les quatre modules ont été compilés sous Lean 4.33.1 et relus par `leanchecker`. Le [journal](CONTROLE-PRIX.md) donne les relevés d’axiomes et les résultats de [l’audit](AuditPrix.lean). Les trois modules de calcul s’appuient sur les fichiers publics des réseaux et des tests. Le module sur les coordonnées donne un moyen de justifier la borne de hauteur. L’implication finale garde cette borne en hypothèse. La réduction par familles utilise aussi les adaptations locales des étapes précédentes.

Il s’agit d’une implication conditionnelle. La démonstration complète de l’hypothèse de Riemann par CYRILUMI reste à établir.
