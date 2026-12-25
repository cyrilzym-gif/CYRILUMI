# H9 — Combien coûtent les directions qui portent un dénominateur ?

**CYRILUMI · 25 décembre 2026 · Démonstration sur papier, sous hypothèses**

Cyril Szymanski avec ChatGPT et Codex. Cette note complète [le transfert par inclusions](H9-matrices.md) avec les mêmes conventions de représentation, de métrique et de pentes. Les constructions arithmétiques de référence sont celles d’Alpöge et Claude, version `ab0b7522`. Le calcul porte sur un quotient fini entre réseaux. Il ne suppose pas connue la pente maximale du réseau de lignes à l’arrivée.

## 1. Le quotient à mesurer

Écrivons $A=R_1$, $B=R_0$, $t_0=\log(h_0h_1)$. Conservons les hypothèses du [transfert global](H9-matrices.md), avec $r\ge1$ et $N\ge1$. Le rang réel de $A$ est $d>0$. Dans l’espace du réseau $B$, muni de sa métrique initiale, posons

$$
J_0 f_g=h_0p_0\rho(g)J_1,\qquad
B^+=B+\sum_{g\in\Gamma} f_g(A),\qquad Q=B^+/B .
$$

Les applications sont bien définies par les conditions sur les images et l’injectivité de $J_0$. La stabilité et l’inclusion globale donnent $r f_g(A)\subseteq B$. Ainsi $B^+$ est de type fini, $rQ=0$ et $Q$ est fini. Le quotient enregistre les images réellement utilisées. Il peut être nul même si le réseau principal permet des dénominateurs plus grands.

Pour $l$ entier positif, écrivons $B_l=B+lB^+$. Alors $B_l/B=lQ$ et $l f_g(A)\subseteq B_l$. Les calculs de [hauteur](CyrilumiIndice.lean) et de [séparation](H9-combinaisons.md) s’appliquent aux $l f_g$. Leur norme au carré est majorée par $l^2h_0h_1$ à chaque place infinie. La multiplication par $l$ ne change pas la séparation sur le corps. Pour tout réel $T$,

$$
P_A(T+t_0+2\log l)\le N P_{B_l}(T)
\le N P_B(T)+2N\log |lQ|. \tag{1}
$$

Pour la seconde inégalité, $B$ et $B_l$ ont même rang et même métrique. L’inclusion, de norme au plus un, envoie chaque cran de Harder–Narasimhan de $B$ dans le cran correspondant de $B_l$, par le [lemme sur les images](CyrilumiImage.lean). Les pentes triées de $B_l$ dominent donc terme à terme celles de $B$. Or leur somme normalisée augmente exactement de $2\log[B_l:B]$. En effet, la somme des pentes réelles est le degré, donc l’opposé du logarithme du covolume avec la même normalisation. Le covolume est divisé par l’indice. Le passage de $\lambda$ à $2\lambda+g_K$ double la différence et les termes constants s’annulent. Pour $a\ge b$, la différence $(a-T)_+-(b-T)_+$ est comprise entre zéro et $a-b$. La somme donne (1). L’indice est ici le cardinal du quotient **additif**, avec toutes ses multiplicités.

## 2. La meilleure correction donnée par ces entiers

Supposons les conditions de [dualité](H9-primal.md) et de [changement des données](H4-H9-passage.md), notamment le rang complet. Soit $s=\sigma_E-R$, $C(s)$ le coût moyen dans le dual de $A$, $q$ la part de ses pentes strictement inférieures à $s$. Pour la convention de somme réelle, $C(-u)=P_A(u)/d$. La majoration signée entre $-u$ et $s$ donne $C(s)\le P_A(u)/d+q(s+u)$. Avec (1) on obtient

$$
C(s)\le\frac{N}{d}P_B(T)+q(s+T+t_0)
+\frac{2N}{d}\left(\log |lQ|+\alpha\log l\right),\qquad \alpha=\frac{qd}{N}. \tag{2}
$$

Notons $e_1,e_2,\ldots$ les facteurs invariants du groupe abélien fini $Q$ en ordre décroissant, prolongés par des $1$. Ainsi $e_{i+1}\mid e_i$. Pour $k=\lfloor\alpha\rfloor$ et $\theta=\alpha-k$, posons

$$
D_Q(\alpha)=\sum_{i=1}^{k}\log e_i+\theta\log e_{k+1}.
$$

**Proposition.** Le minimum du terme entre parenthèses dans (2) vaut exactement $D_Q(\alpha)$. Il est atteint en $l=e_{k+1}$. On peut donc ajouter au majorant à prix variables de [H9-prix](H9-prix.md) la correction

$$
\boxed{\frac{2N}{d}D_Q(qd/N)}
$$

en utilisant le décalage initial $t_0$. Elle est au plus $\min(2q\log r,\,2N\log|Q|/d)$, les deux choix $l=r$ et $l=1$.

**Preuve.** Sur le facteur cyclique d’ordre $e_i$, la multiplication par $l$ a une image de cardinal $e_i/\gcd(e_i,l)$. Son logarithme est au moins $(\log e_i-\log l)_+$. Pour les $k$ premiers facteurs, gardons $\log e_i-\log l$, puis la fraction $\theta$ du terme suivant, puis zéro. En ajoutant $\alpha\log l$ on obtient $D_Q(\alpha)$. Pour $l=e_{k+1}$, les $k$ premiers facteurs ont tous $l$ pour diviseur, et tous les suivants divisent $l$. Chaque estimation devient une égalité. Cela couvre $\alpha=0$, $Q=0$ et les indices au-delà du dernier facteur non trivial.

Si la grille donne $P_B(T)=0$ et que $q$ est inconnu, on peut encore écrire

$$
C(s)\le (s+T+t_0)_+ + \frac{2N}{d}D_Q(d/N).
$$

Cela découle de $0\le q\le1$ et de la croissance de $D_Q$. Lorsque $Q=0$, on retrouve la borne de la grille sans perte supplémentaire.

## 3. Une amélioration en travaillant place par place

Soit $n=[K:\mathbb Q]$. Pour un idéal entier non nul $\mathfrak a$ de $\mathcal O_K$, posons $\delta_{\mathfrak a}=2\log \mathrm N\mathfrak a/n$. On a

$$
P_{B^+}(T+\delta_{\mathfrak a})\le P_{\mathfrak aB^+}(T)
\le P_{B+\mathfrak a B^+}(T)
\le P_B(T)+2\log|\mathfrak a Q|. \tag{3}
$$

En effet, le polygone de Harder–Narasimhan donne $P_L(T)$ comme maximum de $2\deg(J)+(g_K-T)\operatorname{rk}_{\mathbb R}J$ sur les sous-réseaux $J$ de $L$, zéro inclus. En effet, [les propriétés des pentes](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HarderNarasimhan/Statement.lean#L74-L82) majorent le degré de $J$ par la somme des premières pentes réelles jusqu’à son rang. Après normalisation et soustraction de $T$ par direction, cette somme est majorée par la somme des parties positives. Pour le [cran au seuil](CyrilumiAires.lean) $(T-g_K)/2$, les deux majorations sont des égalités. On considère les sous-modules sur $\mathcal O_K$, avec leurs rangs réels. Pour un tel $J$ de rang $j$ sur $K$, on a $[J:\mathfrak a J]=(\mathrm N\mathfrak a)^j$ car $J$ est libre de rang $j$ après localisation à chaque premier. Le degré baisse donc de $j\log\mathrm N\mathfrak a$ pour un rang réel $nj$. Prendre $\mathfrak a J$ dans le maximum relatif à $\mathfrak a B^+$ donne la première inégalité. Les suivantes viennent de l’inclusion puis du calcul d’indice de la section 1.

Appliquons (1) avec $l=1$ en conservant le terme intermédiaire $P_{B^+}$, au seuil $T+\delta_{\mathfrak a}$. Par (3) le terme à minimiser dans les parenthèses de (2) devient

$$
\log|\mathfrak a Q|+\frac{\alpha}{n}\log\mathrm N\mathfrak a.
$$

Les idéaux $l\mathcal O_K$ donnent exactement les choix entiers. Pour chaque idéal premier non nul $\mathfrak p$, écrivons la décomposition locale de $Q_{\mathfrak p}$ en facteurs cycliques sur l’anneau local, d’exposants décroissants $\lambda_{\mathfrak p,1},\lambda_{\mathfrak p,2},\ldots$ complétés par des zéros. Un facteur d’exposant $\lambda$ est le quotient par $\mathfrak p^\lambda$ dans cet anneau. Si $v$ est la valuation locale de $\mathfrak a$, la contribution à minimiser, divisée par $\log\mathrm N\mathfrak p$, est

$$
\sum_i(\lambda_{\mathfrak p,i}-v)_+ + (\alpha/n)v .
$$

Avec $j=\lfloor\alpha/n\rfloor$ et $\eta=\alpha/n-j$, prendre $v=\lambda_{\mathfrak p,j+1}$ minimise cette expression par le même calcul qu’en section 2. Ces valuations se choisissent indépendamment et sont nulles hors du support fini de $Q$. Ainsi dans la correction de (2) on peut remplacer $D_Q(\alpha)$ par

$$
D_{Q,K}(\alpha)=\sum_{\mathfrak p}\log \mathrm N\mathfrak p
\left(\sum_{i=1}^{j}\lambda_{\mathfrak p,i}
+\eta\lambda_{\mathfrak p,j+1}\right)\le D_Q(\alpha).
$$

Aucun choix de générateur principal n’est nécessaire.

## 4. Un exemple où les trois majorants diffèrent

Prenons $K=\mathbb Q(i)$, $\mathcal O=\mathbb Z[i]$, $\pi=2+i$, le groupe trivial, les plongements identiques et $h_0=h_1=N=1$. La représentation ambiante est la somme de trois copies de la triviale, avec un seul type irréductible. Posons

$$
M=A=\mathcal O^3,\qquad
B=\pi^3\mathcal O\oplus\pi^2\mathcal O\oplus\pi\mathcal O.
$$

Ici $f_1$ est l’identité, $B^+=A$ et $r=125$ convient. Le quotient $\mathcal O/(\pi^a)$ est cyclique d’ordre $5^a$ comme groupe additif. En effet, $5=\pi\bar\pi$ avec deux premiers distincts, donc $1$ a ordre additif $5^a$ dans ce quotient de cardinal $5^a$. Les facteurs invariants de $Q$ sont $125,25,5$.

Choisissons la même métrique dans les deux réseaux en rendant orthonormés les trois générateurs affichés de $B$. Si $\mu$ est la pente normalisée commune de $B$, les pentes de $A$ sont $\mu+3\log5,\mu+2\log5,\mu+\log5$, chacune répétée deux fois. Cela découle de la somme orthogonale des trois droites, dont les carrés des normes des générateurs de $A$ sont respectivement $5^{-3},5^{-2},5^{-1}$. Chaque droite sur $K$ est semi-stable et la filtration par sommes des droites en ordre décroissant a pour quotients ces mêmes droites.

Fixons $T=\mu$ et $s=-\mu-2\log5$. On a $P_B(T)=0$, $d=6$, $q=1/3$ et $\alpha=2$. La pente égale au seuil ne compte pas dans $q$. Le calcul direct donne $C(s)=P_A(-s)/6=(\log5)/3$.

| Choix à ce même seuil $T$ | Terme entre parenthèses de (2) en unités de $\log5$ | Majorant de $C(s)$ en unités de $\log5$ |
|---|---:|---:|
| $l=1$ ou $l=125$ | 6 | $4/3$ |
| Meilleur entier, par exemple $l=5$ | 5 | $1$ |
| Meilleur idéal, par exemple $(\pi^2)$ | 3 | $1/3$ |

Le calcul par idéaux atteint la valeur réelle dans cet exemple. Le [script en arithmétique exacte](exemple_facteurs.py) contrôle les minima et les valeurs du tableau. Exécuté avec `python exemple_facteurs.py`, il a également vérifié la formule de la section 2 sur 5 120 cas, y compris le quotient nul. Les expressions sont comparées en unités de $\log5$.

## 5. Portée

Les minima concernent les majorants de (2) et (3) à seuil fixé. La comparaison par idéaux fournit une économie possible dans le cas des inclusions globales. Lorsque la moyenne locale forte est déjà disponible, $Q=0$ et cette correction disparaît. Il n’y a alors aucun gain supplémentaire sur cette étape.

La preuve de cette note est sur papier. Les modules Lean des notes précédentes vérifient des étapes antérieures. Le script ne vérifie ni les théorèmes sur les pentes ni l’existence des familles arithmétiques. On ne déduit de cet exemple aucune économie effective dans les modèles `D7`, aucune priorité et aucune démonstration complète de l’hypothèse de Riemann par CYRILUMI.
