# H1 et H9 — Comparer les rangs dans les deux sens

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel démontré sur papier**

Cyril Szymanski avec ChatGPT et Codex. Constructions de référence par Alpöge et Claude, version `ab0b7522`. La note prolonge le [critère commun](H1-H9-critere.md), le [transfert entre les réseaux](H9-matrices.md) et le [calcul de la fenêtre](H1-H9-fenetre.md).

**Résultat.** Dans la situation de représentation ci-dessous, les applications de la base vers le second niveau contrôlent à la fois un sous-espace et son quotient. On en déduit une comparaison de moyennes à tout seuil. Avec les applications dans l’autre sens, on retrouve les deux conclusions de [`Passage`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/IndefSide.lean#L339-L343) sans utiliser `Deg0`, `Deg1` ou `MaxT` comme prémisses. Cette méthode conserve la représentation commune. Les seules données de deux réseaux abstraits ne suffisent pas.

## 1. Hypothèses et notations

Sur un corps de nombres totalement complexe $K$, soit $Z$ une représentation de dimension finie d’un groupe fini $\Gamma$ d’ordre $G$. On suppose qu’elle est unitaire à toute place infinie et qu’elle préserve un réseau plein $M$ sur $\mathcal O_K$. Pour $i=0,1$, soit $p_i$ le [projecteur de caractère](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/TransferStatement.lean#L30-L47) associé à un sous-groupe d’ordre $h_i$ et à un caractère à valeurs dans les unités de $\mathcal O_K$.

Les réseaux $R_i$ sont identifiés par leurs plongements à des réseaux pleins de $p_i Z$. On suppose les conditions [`EmbAt` et `SandAt`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/GlobalTheory/DivPassage.lean#L70-L81). Dans ces identifications,

$$
h_i(M\cap p_i Z)\ \subseteq\ R_i\ \subseteq\ M\cap p_i Z,\qquad
\|y\|_{i,v}=\|y\|_{Z,v}/\sqrt{h_i}.
$$

Notons $d_i=[K:\mathbb Q]\dim_K p_iZ>0$ et $k=d_1/d_0$. Supposons que pour chaque constituant irréductible $T$ de $Z$ sur $K$, avec deux constantes $0<a\le b$,

$$
a\dim p_0T\le\dim p_1T\le b\dim p_0T. \tag{1}
$$

Le cas visé est $\dim p_0 T=1$ et $a=(1-\delta)\bar n,\ b=(1+\delta)\bar n$, avec $\bar n>0$ et $0\le\delta\le1/3$. Ici $b$ désigne une borne de multiplicité. La taille arithmétique sera notée $b_x$.

**Vérification de la portée de (1).** Le projecteur $p_i$ appartient à l’algèbre du groupe. Pour tout sous-espace stable $U$, la suite des images par $p_i$ associée à $0\to U\to Z\to Z/U\to0$ est exacte. En effet, tout élément projeté du quotient admet un relèvement projeté, et $p_i Z\cap U=p_i U$. Par additivité des dimensions sur une suite de composition, (1) vaut donc sur $Z$, sur $U$ et sur $Z/U$. En particulier $a\le k\le b$.

Pour appliquer ce raisonnement à la liste de types de la preuve longue, il faut que celle-ci couvre les constituants. Sous `IsGood` et `eGood = id`, cela découle de la formule des projecteurs centraux. Pour un irréductible $T$ non isomorphe à un type $T_s$, la trace sur $T$ de $e_s$ vaut $\dim T_s$ fois la dimension de $\operatorname{Hom}_\Gamma(T_s,T)$. En effet la moyenne de l’action sur $\operatorname{Hom}_K(T_s,T)$ projette sur les entrelaceurs et sa trace est la moyenne des produits des caractères en $g^{-1}$ et $g$. Le terme est nul par irréductibilité. Si $T$ était absent de la liste, la somme des traces serait nulle, contrairement à la trace de l’identité sur $T$. L’identité passe aux sous-quotients. Cet argument utilise la caractéristique zéro.

## 2. Deux inégalités de comptage pour chaque seuil

Les pentes $\lambda_{i,j}$ sont les pentes de Harder–Narasimhan normalisées selon [`muDef`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HarderNarasimhan/StatementPl.lean#L64-L71), avec répétitions réelles. On note

$$
A_i(t)=\#\{j:\lambda_{i,j}\ge t\},\qquad
D_i(t)=d_i-A_i(t)=\#\{j:\lambda_{i,j}<t\}.
$$

Pour le sens $0\to1$ posons $H_{01}=\log(h_0 h_1^3)$ et pour le sens $1\to0$, $H_{10}=\log(h_1 h_0^3)$. Alors

$$
\boxed{A_1(t-H_{01})\ge aA_0(t),\qquad
D_1(t-H_{01})\le bD_0(t).} \tag{2}
$$

**Preuve.** Prenons les cartes $h_1^2p_1\rho(g)$ de $R_0$ vers $R_1$. Le premier facteur $h_1$ rend la moyenne entière dans $M$, par stabilité. Le second permet d’appliquer l’inclusion de gauche au niveau 1. Les caractères ont module un aux places infinies, car ils sont d’ordre fini. Ainsi $p_1$ est contractant, et le carré de la norme des cartes est au plus $h_1^4h_0/h_1=h_0h_1^3$. Par le [lemme sur les images des crans](CyrilumiImage.lean), elles envoient le cran de seuil normalisé $t$ dans celui de seuil $t-H_{01}$.

Soient $P$ et $P'$ les espaces sur $K$ engendrés par ces deux crans dans les niveaux respectifs. Formons $U=\sum_{g\in\Gamma}\rho(g)P$. Comme $P\subset p_0Z$, on a $P\subseteq p_0U$. Par le calcul sur les cartes, $p_1U\subseteq P'$. Le facteur entier non nul disparaît seulement ici, après extension au corps. On obtient

$$
\dim P'\ge\dim p_1U\ge a\dim p_0U\ge a\dim P.
$$

Pour les codimensions, l’exactitude et (1) donnent

$$
\dim p_1Z-\dim P'\le\dim p_1(Z/U)
\le b\dim p_0(Z/U)\le b(\dim p_0Z-\dim P).
$$

Multiplier par $[K:\mathbb Q]$ donne (2), par la [caractérisation des rangs](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HarderNarasimhan/Statement.lean#L74-L82). En échangeant les niveaux et en utilisant les bornes $1/b,1/a$, on obtient aussi

$$
A_1(t+H_{10})\le b A_0(t),\qquad D_1(t+H_{10})\ge a D_0(t). \tag{3}
$$

La borne sur les codimensions est essentielle. Une estimation sur les seules grandes pentes pourrait laisser une petite partie du rang avec des pentes arbitrairement négatives.

## 3. Moyenne et excès à un seuil libre

Soient $\mu_i$ la moyenne des pentes, $E_i(c)$ la moyenne des $(\lambda_{i,j}-c)_+$ et $F_i(c)$ la moyenne des $(c-\lambda_{i,j})_+$. Par intégration de (2) au-dessus et au-dessous de $c$,

$$
E_1(c-H_{01})\ge(a/k)E_0(c),\qquad
F_1(c-H_{01})\le(b/k)F_0(c).
$$

Ces intégrales sont des sommes finies de longueurs d’intervalles. Les valeurs aux points de saut ne changent pas leur résultat. Comme $\mu_i=c+E_i(c)-F_i(c)$, on conclut

$$
\boxed{\mu_0-\mu_1\le H_{01}
+\frac{b-a}{k}E_0(c)+\frac{b-k}{k}(c-\mu_0).} \tag{4}
$$

Le terme signé est conservé. Si $a=b$, la correction est nulle. Si $a<b$, un seuil minimisant ce majorant est un quantile tel que la fraction de pentes de base strictement supérieures à $c$ soit au plus $(b-k)/(b-a)$ et celle des pentes supérieures ou égales au moins ce nombre. En effet, les dérivées à gauche et à droite du second membre de (4) sont respectivement $(b-k)/k$ moins $(b-a)/k$ fois chacune des fractions large et stricte.

L’intégration de (3) donne en sens opposé

$$
\boxed{E_1(c+H_{10})\le(b/k)E_0(c).} \tag{5}
$$

### Retrouver les deux conclusions de Passage

Avec les bornes de multiplicité de la section 1,

$$
0\le (b-k)/k\le(b-a)/k\le 2\delta/(1-\delta)\le3\delta,\qquad b/k\le2 .
$$

Supposons $\log G\le\Lambda$. Alors $H_{01},H_{10}\le4\Lambda$. Si $\mu_{\max}(R_0)\le B$, (5) donne $\mu_{\max}(R_1)\le B+4\Lambda$. Prenons $c=B$ dans (4). Comme $E_0(B)=0$ et $B\ge\mu_0$, il vient

$$
-\mu_1\le-\mu_0+3\delta(B-\mu_0)+4\Lambda.
$$

Pour la métrique duale de la source, $\mu_{\rm CC,i}=-\mu_i$ par la [dualité des degrés normalisés](CyrilumiPrimal.lean). Ainsi on obtient les deux inégalités de `Passage` avec des majorants au plus égaux aux siens, qui utilisent $14\Lambda$ pour la première et $3\delta(B-\mu_0+28\Lambda)+28\Lambda$ pour la perte de la seconde. La preuve vaut pour tout $B$ satisfaisant la prémisse. Elle ne postule pas l’existence d’un majorant arithmétique particulier.

## 4. Quand la borne uniforme à la base est remplacée par une moyenne

Supposons maintenant

$$
E_0(B)\le\alpha,\qquad Q\ge(B-\mu_0)_+,\qquad
3\delta Q\le1,\qquad 3\delta\alpha\le24\Lambda .
$$

Les équations (4) et (5) donnent simultanément

$$
\mu_{\rm CC,1}\le\mu_{\rm CC,0}+1+28\Lambda,\qquad
E_1(B+4\Lambda)\le2\alpha . \tag{6}
$$

La condition sur $\delta\alpha$ est ponctuelle. Si $\delta=0$, elle ne coûte rien. Les deux réseaux ont la même moyenne logarithmique $m_\kappa$ de normalisation lorsqu’on garde l’égalité des facteurs de [`LevelLink`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/IndefSide.lean#L331-L337). Avec $B=N.\mathrm{hh}-m_\kappa$, le terme $B-\mu_0$ est alors $N.\mathrm{hh}+\mu_{\rm CC,0}-m_\kappa$.

### L’endroit précis où intervient le contrôle de H1

Le [calcul de division](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean#L211-L245) fait appel à `P.extra.fun0` à la ligne 216, via le second membre de `passage`. Pour éviter cette entrée, conserver la borne de base $\mu_{\rm CC,0}-m_\kappa\le\mathrm{boundBR}$ obtenue par `boundsMu`, ainsi que [`Qb`, `deQ` et les hypothèses numériques](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean#L91-L103). Elles donnent $Q\ge1$ et $Q\ge B-\mu_0+28\Lambda$ pour $\Lambda=N.\mathrm{la}$ et $\delta=N.\mathrm{de}$.

On peut alors appliquer (6) sous les conditions d’excès indiquées ci-dessus. Dans [`RecNums.divIneq`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean#L131-L134), prendre

$$
\mathrm{muC}=\mu_{\rm CC,1}-m_\kappa,\qquad
\mathrm{mu0}=\mu_{\rm CC,0}-m_\kappa,\qquad
L_{\rm pass}=1+28\Lambda.
$$

La première condition suit de (6). Celle sur $L_{\rm pass}$ suit de $\Lambda\le R.\mathrm{lam0}$, $R.\mathrm{m}\ge1$ et $R.\mathrm{C0}\ge28$. Les deux autres conditions sur la moyenne de base et l’erreur gardent les estimations `L3main` et `errB` de la source. Il faut toujours établir les données arithmétiques servant à ces estimations.

### La condition pour H9

Pour un translaté, soit $\sigma$ la moyenne des pentes sources diminuées de leurs hauteurs, recalculée après modification. Si $R_1$ s’identifie isométriquement au réseau de lignes correspondant de rang complet, le coût de H9 vaut $E_1(R-\sigma)$ par [dualité](H9-primal.md). Supposons que pour $W=x^E b_x$, $E\ge0$, $b_x>0$, on ait

$$
\sigma\le m_\kappa+4W,\qquad N.\mathrm{hh}\le W,\qquad
\Lambda\le4b_x,\qquad C_H\ge E+1,\qquad x\ge21 .
$$

La première borne s’obtient par [`four_mean`](H9-lignes.md) avec les quatre majorations pour tous les mots de rang positif. Alors $R=x^{C_H}b_x\ge21W\ge5W+16b_x\ge\sigma+B+4\Lambda$. La décroissance de $E_1$ donne un coût au plus $2\alpha$. Ici la taille et la coupure doivent coïncider avec celles du modèle. Dans un modèle de paramètre $m$ et de taille commune $b_x$, il suffit donc de vérifier

$$
\operatorname{moy}_t\alpha_t\le m^2 b_x x^\varepsilon
$$

pour retrouver le [budget de la réduction](REDUCTION-CONDITIONNELLE.md). Lorsque $\alpha=0$, le coût est nul. Dans ce cas la grille uniforme reste une manière d’établir la prémisse. La borne sur la moyenne des $\alpha_t$ ne remplace pas l’exigence ponctuelle sur $\delta\alpha$ pour H1.

## 5. Raccord avec les sept clauses conservées après H3

Le [théorème `linkDIV_at_words`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L327-L339) assemble neuf clauses. Les deux que la réduction écarte sont exactement celles produites aux lignes 333 et 337–339. Les sept autres se retrouvent comme suit.

| Donnée | Conséquence |
|---|---|
| Les [trois propriétés `WordFacts`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L128-L146) pour chaque mot | Inclusion de l’image, hauteur des applications non nulles, inégalité de division |
| [`zero_gain_above_family`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/WeightDegreeSizes.lean#L395-L400) | Annulation au-delà du seuil |
| Rationalité de `Bu` et [`adm13`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/LocalQuadraticParts.lean#L330-L332) | Identité de Bessel |
| `RRFull` | Plénitude du réseau de lignes |
| Première partie de [`adm11`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/LocalQuadraticParts.lean#L316-L321) et [`prod_gTypes`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/DivisionAdmissibleFamilyOfData.lean#L16-L22) | Borne de la somme des termes d’expansion |

Si les constantes de `WordFacts` et de `adm11` sont $C_1,C_2$, prendre $\max(C_1,C_2,0)$ avec les conditions de positivité de [`WordFacts.mono`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L477-L504), notamment $0\le L.\mathrm{La}$. Prendre le maximum des seuils de validité et de $F.\mathrm{x1}+1$. Aucune comparaison des hauteurs entre deux mots ne sert à cette projection.

**Point de vigilance.** La [structure amont](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/PairingConditionOfInverseMatrixIdentity.lean#L239-L266) contient `fun0` comme champ. Réutiliser `DivisionPackage` tel quel le garderait donc en hypothèse. Pour une construction sans cette entrée, il faut partir séparément des données de base et des colonnes, des identifications, des estimations locales et des hypothèses de représentation. On peut alors viser directement [`wordFacts_of`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L135-L166). Les deux premières conditions sur les applications demandent encore le [calcul d’intégralité et de hauteur](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean#L187-L209). La troisième est celle de la section 4.

## 6. Portée et contrôle

Le point de raccord des hypothèses de représentation se trouve dans [`passage_of_steps`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/CutPassage3SOfSteps.lean#L49-L108). Les identifications, la stabilité et les caractères figurent aux lignes 57–83, les conditions sur les plongements et les réseaux aux lignes 86–106. Le raisonnement des sections 1 à 3 propose de passer directement de ces données aux deux conclusions, en évitant les comparaisons de degré de la ligne 84 pour cet usage. Il ne concerne pas leurs éventuels autres usages.

Le [contrôle Python](controle_deux_sens.py) vérifie les calculs de seuil sur des profils finis en fractions exactes. La commande `python controle_deux_sens.py` a contrôlé 209 952 couples de profils et seuils, avec 1 500 égalités dans (4). Elle couvre des multiplicités variables et des égalités au seuil. Ces tests portent sur les formules scalaires. La preuve générale ci-dessus est sur papier. Les lemmes Lean publiés auparavant couvrent notamment les images des crans, la dualité et la borne de hauteur. Ils ne vérifient pas encore l’ensemble de cette note.

Il reste à réaliser simultanément toutes les entrées dans les familles, à contrôler leur dépendance aux constantes et à achever le raccord avec H4. Cette note ne revendique aucune priorité et ne conclut pas l’hypothèse de Riemann par CYRILUMI.
