# H1, H3 et H9 — Conserver le déficit dans l’inégalité de division

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel**

Cyril Szymanski avec ChatGPT et Codex. L’argument prolonge le [recentrage de la phase V](https://doi.org/10.5281/zenodo.24564850), le [transfert entre les deux niveaux](H1-H9-deux-sens.md) et la [subdivision des profils](H1-H9-paliers.md). Les données de représentation et les notations arithmétiques sont celles de la [preuve longue d’Alpöge et Claude, version ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). La forme de la perte $UR/(U+R)$ reprend le calcul de twinheterodox, *Three simplifications in the Alpöge–Claude argument for Dirichlet GRH*, Hexagon 2611.00828v1, proposition 2.1.

**Résultat.** Une seule comparaison de codimensions entre les deux réseaux permet de conserver un terme supplémentaire dans la majoration de H1. Si l’on transporte ce terme dans chaque inégalité de division, on peut augmenter d’autant le plancher du recentrage de H3. La soustraction du terme à la fin absorbe le coût de H9. Cette implication exige une condition sur le seuil et la comparaison spectrale des rangs après recentrage.

Le [module Lean](CyrilumiCompensation.lean) vérifie le calcul sur des listes pondérées, de la comparaison des fréquences à la compensation. Les paragraphes sur la représentation et l’insertion dans le modèle expliquent les hypothèses géométriques et arithmétiques requises. Une preuve de ces hypothèses dans toutes les familles reste nécessaire.

## 1. Les pentes et la correction

Pour un translaté fixé, notons $X_0$ les pentes de la base et $X_1$ celles du réseau de lignes, de rangs réels $d_0,d_1>0$. Les pentes utilisées sont $2\lambda+g_K$, avec multiplicités. Pour ces deux listes, écrivons

$$
\mu_i=\mathbb E X_i,\quad E_i(c)=\mathbb E(X_i-c)_+,\quad
F_i(c)=\mathbb E(c-X_i)_+,\quad D_i(c)=\#\{X_i<c\}.
$$

La moyenne porte sur le rang entier. L’identité $F_i(c)=c-\mu_i+E_i(c)$ vaut à tout seuil. Soit $C$ la liste des pentes du dual du réseau de lignes, de moyenne $\mu_{CC}=-\mu_1$. Pour deux réels $c,H$, définissons

$$
d=H-c,\qquad Z=\mathbb E(d-C)_+=E_1(c-H).
$$

La dernière identité vient de la [dualité du coût](H9-primal.md) pour le réseau plein. Dans `quotientCost D s W`, la différence $s-W$ vaut ici $d$. La quantité $\mu_{CC}+Z$ est la moyenne des $\max(C,d)$. Les réseaux et les applications restent inchangés. Le maximum intervient seulement dans le calcul numérique de division.

## 2. Une comparaison de rang entre base et lignes

Supposons que, pour tout réel $t$,

$$
D_1(t-H)\le N D_0(t),\qquad N d_0\le (1+\beta)d_1,\quad \beta\ge0. \tag{1}
$$

Le rang de chaque cran compte les pentes supérieures ou égales au seuil. Le complément compte donc les pentes strictement inférieures. En intégrant la première inégalité jusqu’à $c$ et en divisant par $d_1$, on obtient

$$
F_1(c-H)\le (1+\beta)F_0(c).
$$

Le lemme `retain` effectue ce calcul par subdivision finie en utilisant `compare_defic`. Si $c-\mu_0\le Q$, il vient

$$
\begin{aligned}
\mu_{CC}+Z
&=H-c+F_1(c-H)\\
&\le -\mu_0+H+\beta(c-\mu_0)+(1+\beta)E_0(c)\\
&\le -\mu_0+H+\beta Q+(1+\beta)E_0(c).
\end{aligned}\tag{2}
$$

**Prix de cette réduction.** Le coefficient de l’excès de base est $1+\beta$. La [comparaison à trois inégalités](H1-H9-deux-sens.md) donne dans certains cas un coefficient plus petit pour la moyenne seule. Le choix dépend de l’excès disponible à la base.

Le coefficient dans (2) est nécessaire en général avec $Z$ conservé. Pour $X_0=(-2,-2,-2,1)$, $X_1$ formé de six copies de $-2$, $c=H=0$, $N=2$, $\beta=1/3$, on a $Q=5/4$, $Z=0$, $E_0(c)=1/4$. La perte $3/4$ vaut exactement $\beta Q+(1+\beta)E_0(c)$. Pour $\beta=0$, $H=0$ et $X_0=X_1$ avec une pente au-dessus de $c$, il faut aussi garder le coefficient un si on demande le terme $Z$.

### Obtention de (1) à partir des applications

Supposons les deux réseaux pleins dans $V,W$ sur $K$. Les applications simples $f_g:V\to W$ sont intégrales sur les réseaux et de hauteur au plus $H$. Pour chaque seuil $t$, le [lemme sur les images](CyrilumiImage.lean) envoie l’espace $P$ du cran source de seuil $t$ dans l’espace $T$ du cran cible de seuil $t-H$. On a étendu les crans au corps $K$.

Si $N$ combinaisons $L_i$ sur $K$ des $f_g$ ont des images engendrant $W$, l’application

$$
(V/P)^N\longrightarrow W/T,\qquad
([v_i])_i\longmapsto\Big[\sum_i L_i v_i\Big]
$$

est bien définie et surjective. La comparaison des dimensions puis la multiplication par $[K:\mathbb Q]$ donnent la première inégalité de (1). Les hauteurs des combinaisons n’interviennent pas.

Pour la représentation commune, conservons les identifications de $V,W$ avec $p_0\mathcal V,p_1\mathcal V$ de la [note sur les deux sens](H1-H9-deux-sens.md). Le réseau ambiant $M$ est stable, le réseau de base est contenu dans $M$, et le réseau de lignes contient $r(M\cap p_1\mathcal V)$ pour un entier $r>0$. Les cartes simples $r h_1p_1\rho(g)$ sont intégrales. Le facteur $h_1$ élimine le dénominateur de la moyenne et $r$ donne l’inclusion finale. Les identifications métriques de la note donnent $H=\log(h_0 h_1 r^2)$ par [`height_index`](CyrilumiIndice.lean). Le choix $r=h_1$ est possible sous l’inclusion `SandAt` du second niveau.

Supposons les hypothèses `IsGood`, `M1` et `eGood = id` de la représentation, avec $n_s\le N$ pour chaque type. Les projecteurs centraux $e_s$ sont orthogonaux au sens algébrique et commutent à $p_i$ ainsi qu’à $\rho(g)$. La [reconstruction de `CoreData`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/AllPartsTransfer.lean#L61-L81) fournit sur $p_1 e_s\mathcal V$ une écriture en somme de vecteurs

$$
p_1\rho(\gamma_{s,j})v_{s,j},\qquad
v_{s,j}\in p_0e_s\mathcal V,\quad 1\le j\le n_s.
$$

En effet, pour $y_s$ dans ce bloc, on prend $v_{s,j}=\sum_i(c_s^{-1})_{ji}\,p_0\rho(\delta_{s,i})y_s$. Pour $1\le j\le N$, former $L_j=\sum_s p_1\rho(\gamma_{s,j}) e_s$ sur $V$, les $\gamma_{s,j}$ inutilisés étant arbitraires. Le développement des $e_s$ dans l’algèbre du groupe et $r h_1\ne0$ placent les $L_j$ dans l’espace engendré par les cartes simples. En complétant les $v_{s,j}$ par zéro et en prenant $v_j=\sum_s v_{s,j}$, on obtient $\sum_j L_jv_j=\sum_s y_s$. Ce raisonnement inclut les blocs de multiplicité nulle.

Il reste à contrôler le rang total. Si $d_1\ge(1-\delta)p d_0$, $N\le(1+\delta)p$ et $0\le\delta\le1/3$, on peut prendre $\beta=3\delta$ puisque $(1+3\delta)(1-\delta)\ge1+\delta$. On peut aussi contrôler directement $N d_0/d_1$. Une minoration type par type peut servir à cette vérification.

## 3. Ce que l’on doit substituer dans le calcul de division

Une condition suffisante pour conserver la même marge de passage est

$$
H\le4\Lambda,\qquad \beta Q\le1,\qquad (1+\beta)E_0(c)\le24\Lambda.
$$

Alors $\mu_{CC}+Z\le-\mu_0+1+28\Lambda$ par `pass_credit`. Pour $\beta=3\delta$ les deux dernières conditions suivent de $3\delta Q\le1$ et $E_0(c)\le12\Lambda$ lorsque $0\le\delta\le1/3$ et $\Lambda\ge0$. La [grille uniforme](H9-base.md) donne $E_0(c)=0$ sous ses hypothèses. Les autres majorations arithmétiques restent à fournir.

Dans [`RecNums.divIneq`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/DivisionHeightBoundStatement.lean#L131-L134), utiliser le réel $\mu_{CC}+Z-m_\kappa$ comme premier argument et $-\mu_0-m_\kappa$ pour la base, avec le même $m_\kappa$. Le réel de passage est $1+28\Lambda$. Il convient si $\Lambda\le R_{\rm rec}.\mathrm{lam0}$, $R_{\rm rec}.\mathrm{lam0}\ge0$, $R_{\rm rec}.\mathrm m\ge1$ et $R_{\rm rec}.\mathrm{C0}\ge28$. Les autres termes de l’inégalité demeurent ceux de la [construction de division](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean#L211-L245).

La condition à obtenir au niveau de [`LinkDIV_at`, lignes 82–84](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalTheoremInputs.lean#L82-L84) est, pour **chaque mot** $u$,

$$
\mu_{CC}+Z+h_u-\mathrm{Fo}\le \mathrm{MAIN}_u+\mathrm{erreurs}_u.
\tag{3}
$$

Dans [`wordFacts_of`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/RecBridge.lean#L135-L153), les deux premières composantes concernent l’inclusion et la hauteur. Pour la troisième, garder l’identité $\mathrm{muC}=\mu_{CC}$ et utiliser séparément la version renforcée de `c3`. Si $\mathrm{muC}+Z-\mathrm{kap}+\mathrm{hu}-\mathrm{Fo2}\le\mathrm{rhs}$, les identifications $\mathrm{hu}-\mathrm{kap}=h_u$ et $\mathrm{Fo2}=\mathrm{Fo}$ donnent (3) dès que le second membre de (3) majore $\mathrm{rhs}$. Pour identifier la correction, appliquer le transfert au réseau de lignes effectif ou établir une isométrie des réseaux. L’égalité de deux pentes moyennes ne garantit pas celle des excès.

Le même $Z$ doit convenir à tous ces mots pour un translaté donné. L’inégalité initiale avec $\mu_{CC}$ seul n’entraîne pas (3).

## 4. Le recentrage et l’annulation exacte

Écrivons $K_\star=K_0+\mathrm{MLo}$ et

$$
q=\mathrm{Ga}+\mu_{CC}-\mathrm{Main}-K_\star,\qquad q^\star=q+Z.
$$

Pour la suite, il faut que la minoration mot par mot, obtenue avec (3) et les estimations de H4, donne $q^\star\le\mu_u-h_u$ pour chaque mot. On peut alors utiliser $h'_u=\mu_u-q^\star\ge h_u$ dans le transfert de rang. L’inégalité de division a été appliquée avec la hauteur initiale $h_u$.

Notons $X$ la liste des pentes sources diminuées de $h'_u$, avec les poids de rang. Chaque mot de rang positif a moyenne ajustée $q^\star$. Sous la borne de dispersion intrinsèque $U\ge0$, chaque pente ajustée est au plus $T=q^\star+U$. Les listes $C$ et $X$ ont chacune une masse un. Prenons $R>0$, $l=q^\star-R$ et supposons

$$
l\le d,\qquad
\Pr(C<t)\le\eta+8\Pr(X<t)\quad(l<t\le T),\qquad \eta R=12b.
\tag{4}
$$

C’est la comparaison issue du transfert spectral après le nouveau recentrage. La conclusion numérique de H8 prise isolément ne suffit pas. Cette comparaison est distincte de (1).

Posons $F_C(t)=\mathbb E(t-C)_+$. Comme $F_C(l)\le F_C(d)=Z$ et $F_C(T)\ge T-\mu_{CC}$,

$$
q-\mu_{CC}\le F_C(T)-F_C(l)-U.
\tag{5}
$$

L’intégrale du comptage source normalisé sur $(l,T]$ est au plus $\mathbb E(T-X)_+=U$. L’intégrale du comptage cible normalisé sur le même intervalle vaut $F_C(T)-F_C(l)$. La borne triviale par un et la comparaison (4) donnent donc

$$
q-\mu_{CC}\le\min\{R,\ \eta R+(7+\eta)U\}
\le \eta R+\frac{8UR}{U+R}.
$$

Pour la dernière inégalité, pondérer le premier majorant par $U/(U+R)$ et le second par $R/(U+R)$. On retrouve

$$
\boxed{\mathrm{Ga}-\mathrm{Main}\le K_\star+12b+\frac{8UR}{U+R}.}
$$

Avec $\mathrm{ASK}-\mathrm{Ga}\le\mathrm{LoP}$, il suffit d’ajouter $\mathrm{LoP}$ pour obtenir la borne sur $\mathrm{ASK}-\mathrm{Main}$. La compensation est ponctuelle, avant toute moyenne sur les translatés. Le déficit $Z$ peut être non nul. Il disparaît de (5) car il a déjà augmenté le plancher du même montant.

### Vérification du seuil

Si $c=T_0-m_\kappa$, $H\ge0$, $T_0\le W$ et $q^\star\le m_\kappa+4W$, alors $q^\star-d\le5W$. Il suffit donc de $R\ge5W$. Pour $W=x^E b$ et $R=x^{C_H}b$ avec $b>0$, $x\ge5$ et $C_H\ge E+1$, cette dernière comparaison est immédiate. Pour majorer $q^\star$, un mot dont la pente moyenne diminuée de sa hauteur initiale est au plus $m_\kappa+4W$ suffit grâce à la minoration de la section 4. Les identifications de $m_\kappa$, du paramètre de taille et des réseaux doivent porter sur les mêmes données.

Si `Adapts D E`, le réseau de lignes et sa métrique restent fixes. La correction est `quotientCost D H c`. Le lemme [`retained`](CyrilumiPassage.lean) donne donc la même correction après modification, **à $H,c$ fixés**. Cela permet de préparer (2) avant le changement des réseaux sources. Il reste à démontrer (3), la minoration par mot et la condition de portée sur les données finales.

## 5. Deux contrôles du signe et de la portée

**Cas d’égalité avec déficit positif.** Prenons $X_0=(0,24)$, $X_1=(0,80)$, $C=(-80,0)$, $H=0$, $c=24$, $N=1$ et $\beta=0$. L’inégalité (1) est vraie, $E_0(c)=0$ et $Z=28$. Ainsi $\mu_{CC}+Z=-40+28=-12=-\mu_0$. Posons $q=-28$, $q^\star=0$, $X=(0)$, $U=0$, $\eta=1/2$, $R=24$, $b=1$. Les conditions (4) sont satisfaites et $q-\mu_{CC}=12$ atteint le majorant. Pourtant $q-\min C=52>R$.

**Pourquoi la condition $l\le d$ compte.** Prenons $X_0=X_1=(-48,0)$, $C=(0,48)$, $c=H=0$, $N=1$, $\beta=0$. Alors $d=Z=0$. Si $X=(48)$, $q=q^\star=48$, $U=0$, $\eta=1/2$, $R=24$, la comparaison de rang dans (4) vaut sur tout l’intervalle demandé. Mais $l=24>d$ et $q-\mu_{CC}=24>12$. On ne peut donc pas simplement supprimer la condition de portée.

Ces exemples sont des profils numériques. Leur réalisation par les familles de la preuve longue n’est pas établie.

## 6. Portée du contrôle

Le script [controle_compensation.js](controle_compensation.js) vérifie les calculs par produits croisés sur des entiers de petite taille. Tous les comptages sont stricts. Les profils et seuils étant entiers, les vérifications sur les intervalles ouverts à gauche et fermés à droite incluent les sauts.

| Vérification | Nombre de cas |
|---|---:|
| Comparaison de départ puis (2) | 117 010 |
| Dont cas où $Z>0$ | 85 516 |
| Dont égalités dans (2) | 41 493 |
| Comparaison recentrée puis (5) et majorants finaux | 1 300 188 |
| Dont cas où $Z>0$ | 878 907 |
| Dont cas avec $q-\min C>R$ | 526 859 |
| Dont cas où le majorant final échouerait avec $q^\star$ à la place de $q$ | 63 705 |

Les deux séries de tests sont indépendantes. Les deux exemples de la section 5 donnent aussi un contrôle conjoint. La grille ne teste ni les représentations effectives ni les zéros de la fonction zêta.

### Reproduction dans Lean 4.33.1

Le module utilise [CyrilumiPaliers.lean](CyrilumiPaliers.lean), qui importe [CyrilumiDeuxSens.lean](CyrilumiDeuxSens.lean). Placer ces trois fichiers dans le même répertoire, inclus dans `LEAN_PATH`.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDeuxSens.olean CyrilumiDeuxSens.lean
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPaliers.olean CyrilumiPaliers.lean
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiCompensation.olean CyrilumiCompensation.lean
leanchecker --verbose CyrilumiCompensation
node controle_compensation.js
```

`interval_low` démontre la comparaison sur un intervalle par subdivision. `compensate` admet tout montant $z$ tel que $F_C(q+z-R)\le z$. `cancel_dual` l’applique à $z=F_C(d)$ avec la condition de portée. Sa conclusion, sans division, est $(U+R)(q-\mu_{CC}-\eta R)\le8RU$.

Les dix contrôles d’axiomes affichent les trois axiomes usuels. Extrait du journal local du 25 décembre 2026 pour les deux conclusions principales.

```text
'Cyrilumi.Paliers.retain' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Paliers.cancel_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 6.9 s
leanchecker.exe --verbose CyrilumiCompensation
replaying CyrilumiCompensation
Exit = 0 | 4.0 s
```

**À vérifier avant une conclusion arithmétique.** Il faut reporter (3) à travers les clauses de division, établir le plancher renforcé avec les deux conditions de niveau de H4, appliquer la comparaison spectrale aux hauteurs recentrées et vérifier les constantes pour une même famille. Cette démonstration conditionnelle ne suffit pas pour conclure l’hypothèse de Riemann par CYRILUMI. Elle ne revendique ni validation externe ni priorité.
