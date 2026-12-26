# H3, H4 et H9 sur une même famille

**CYRILUMI · 26 décembre 2026 · Théorème conditionnel de sélection**

Cyril Szymanski avec ChatGPT et Codex. Les objets arithmétiques et les règles de choix des paramètres proviennent de la [formalisation d’Alpöge et Claude, révision ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Cette note poursuit le [calcul du coût commun](H3-H9-cout-commun.md).

## 1. Ce que l’on peut choisir ensemble

Trois preuves d’existence séparées pourraient sélectionner trois familles incompatibles. Le théorème [select_common](CyrilumiChoixCommun.lean) donne une condition suffisante pour ne sélectionner qu’une famille par valeur de $\varepsilon$. Il sépare le choix de la famille, celui du réseau à chaque point et les comparaisons entre mots.

La conclusion concerne les versions de travail de CYRILUMI après recentrage. **LevelPairFCyrilumi** conserve les deux bornes individuelles de H4. **FixedDivision** conserve six clauses de division et demande, pour chaque mot, un majorant de la pente moyenne du dual. Dans la fenêtre, on y ajoute le coût des dépassements. Les anciennes comparaisons de hauteurs entre mots et le contrôle uniforme de toutes les pentes ne sont pas démontrés par ce résultat.

Fixons une classe de familles $\mathcal D$, les paramètres $C_0,e$, une fonction $A$ des constantes extérieures, une règle $R$ de sélection des réseaux et une propriété complémentaire $Q$. On suppose les entrées suivantes.

1. **Existence paramétrée.** Pour chaque $\varepsilon>0$ assez petit et chaque système admissible de seuils $K$, la construction **DesignExists** doit fournir une famille $F$ de $\mathcal D$ et un paramètre $C_H$ respectant ces seuils, avec les conditions **ChosenE**, **TuSize** et **DGamSize**.
2. **Degré.** Les deux énoncés externes **LargeGapExistence** et **HCFdegRGap** sont supposés pour identifier les degrés.
3. **Contrôles stables.** Sur les familles admissibles, le volume, la disponibilité des réseaux et leur prix satisfont les conditions ci-dessous au sens de **Closed**. On suppose aussi $Q$ stable en ce sens.

Ici **Closed** impose, pour chaque petit $\varepsilon$, un système de seuils tel que la propriété vaille pour **toute** famille admissible qui les respecte. Les seuils peuvent différer entre contrôles. La disponibilité des réseaux peut être démontrée sous la condition de volume. Le prix peut être démontré sous ces deux conditions.

Le lemme **budget_outer** impose aussi

$$
C_H\ge 1+\max\{A(F.\mathrm{cOut}),\,\mathrm{scalePower}(F.C_t)\}.
$$

Le paramètre $C_t$ est la première constante extérieure. On peut donc imposer cette borne au stade où se choisit $C_H$. On combine les seuils dans l’ordre prévu par **Closed.and**, puis on utilise **DesignExists une seule fois**. La propriété $Q$ est conservée pour cette même paire $(F,C_H)$.

**Conclusion.** Il existe $\delta>0$ tel que pour chaque $0<\varepsilon<\delta$, on obtienne une famille $F$, un $C_H$, une constante $C$ et un seuil $x_0$ communs. Pour tout $x\ge x_0$ et tout $i\in F.\mathrm{Ix}(x)$, les conditions **Aggregate** à perte nulle et **Aligned** sont réunies. Les deux conclusions **LevelPairFCyrilumi** et **FixedDivision** portent sur ce même $F$.

## 2. Le volume au point considéré

Sous les deux entrées de degré et pour $x$ assez grand, [aggregate_iff_top_eventually](CyrilumiVolumeCommun.lean) identifie la condition agrégée à perte nulle à

$$
(2/3)^f M_{\mathrm{ref}}\ \le\ V(Y_0).
$$

La preuve identifie les degrés et simplifie deux facteurs strictement positifs, l’indice et le produit des degrés. Les relations de la famille fournissent la positivité de l’indice. La [descente jusqu’à la signature définie](H4-signature-definie.md) suffit à cette minoration. Cette dernière reste à établir sur les points construits.

## 3. Le même réseau pour les deux contrôles

Au point $(x,i)$, on demande les six clauses de division et au moins un réseau $P$ satisfaisant la règle $R$, la régularité de ses données et les applications de transfert **ClassMaps** avec capacité $3b^8$ et paramètre $\Lambda=\log |G|$. Le [passage par blocs](CyrilumiBaseCommune.lean) donne une construction suffisante de ces applications à partir de réalisations compatibles, avec comparaison sur les paires diagonales de types.

Le prix doit être contrôlé sur **tout réseau ainsi admis**. On peut restreindre $R$ à une construction précise. Si aucun réseau ne vérifie $R$, le test de prix serait vide, mais la condition d’existence échouerait. Le [raccord des témoins](CyrilumiTemoin.lean) utilise le même réseau pour le transfert et pour le prix. Il remplace deux constantes obtenues indépendamment par $C=\max(C_3,C_9)$, grâce à la positivité des coefficients. Les seuils en $x$ sont réunis par maximum.

## 4. Un seul mot pour le prix

Écrivons $\ell_j(C,e)$ pour le plafond de division **limitAt** du mot $j$. La dépendance en $j$ de **MAIN** donne l’identité

$$
\ell_j(C,e)+S_j=\ell_k(C,e)+S_k,\qquad
S_j=h_j+\left(\sum_{u\in TT}a_u\right)\log T_j.
$$

Ainsi tout maximiseur $j_*$ de $S_j$ minimise le plafond, simultanément pour tous $C,e$. Le [lemme one_test](CyrilumiSimultane.lean) permet de choisir ce mot au point considéré avant de connaître le réseau. Il peut varier avec $(x,i)$. L’identité ne supprime pas les quantificateurs sur les mots dans les six autres clauses.

Posons $t=x^A b-\kappa$, avec $b=\exp(x^\varepsilon)$. Pour le coût $J_P$ de la [note précédente](H3-H9-cout-commun.md), il suffit de trouver $s\le t$ tel que

$$
J_P(s)+1+\Lambda\le\ell_{j_*}(C,e).
$$

En effet, $J_P(t)\le J_P(s)$ et $\ell_{j_*}\le\ell_j$ pour chaque mot. Réciproquement, l’estimation pour tous les mots à $t$ donne le test avec $s=t$. Sous **TuSize**, la [borne d’échelle](CyrilumiPrixEchelle.lean) donne uniformément $\ell_j(C,e)-\kappa\le b^8$ pour $x$ assez grand. Comme $x^A b\le b^8$, le prix accepté entraîne

$$
t+J_P(t)\le t+\ell_{j_*}(C,e)\le 2b^8\le 3b^8.
$$

La réserve de transport est alors acquise. La majoration du plafond ne donne à elle seule aucune majoration de $J_P$.

## 5. Une erreur autorisée dans le calcul

Le théorème [prices_iff_approx](CyrilumiMargePrix.lean) donne une équivalence au niveau de la famille lorsque $C$ et le seuil en $x$ sont libres. Fixons $B\in\mathbb R$ et $0\le\alpha<1$. Le test précédent peut être remplacé par

$$
J_P(s)\le \ell_{j_*}(C,e)+x^B b^\alpha,\qquad s\le t.
$$

Pour le sens utile, mettre $C+1$ à la place de $C$ augmente le plafond d’au moins $b\,x^{e\varepsilon}$. En effet, $m\ge2$, le budget $B_0=fmb\,x^\varepsilon$ est supérieur ou égal à $b$ et les autres contributions à l’incrément sont positives ou nulles. Pour $M=\max(B,16)$ et $x\ge 10$, la borne $\Lambda\le 8x^{16}$ entraîne

$$
x^B b^\alpha+1+\Lambda
\le 10 x^M b^\alpha
\le x^{M+1}b^\alpha
\le b\,x^{e\varepsilon}
$$

dès que $x^{(M+1-e\varepsilon)/(1-\alpha)}\le b$. Cette dernière inégalité vaut uniformément en $i$ à partir d’un seuil. Le sens réciproque utilise la positivité de $1+\Lambda$ et de l’erreur. Le raisonnement vaut pour tout $e$ réel fixé.

Par exemple, une estimation à $\sqrt b$ près suffit en prenant $B=0$ et $\alpha=1/2$. L’exposant de coupure, $C_H$, le réseau et la famille restent inchangés. Cette équivalence ne porte pas sur un $C$ imposé à l’avance et ne traite pas la frontière $\alpha=1$.

## 6. Une quantité à estimer sur les familles arithmétiques

Voici une conséquence algébrique des lemmes précédents. Elle explicite la question restante pour le prix. Elle n’a pas fait l’objet d’un théorème Lean distinct.

Fixons $F,R,A,e$. Pour chaque point, le coefficient de $C$ dans $\ell_j$ est indépendant de $j$. Écrivons

$$
W=|TT|\,a\,L_a + m(B_0+N_c)x^{e\varepsilon},
\qquad \ell_j(C,e)=\ell_j(0,e)+CW.
$$

La minoration de l’incrément montre que $W\ge b\,x^{e\varepsilon}>0$ sur la plage considérée. Pour chaque réseau admis au point, formons

$$
D_P(x,i)=\frac{J_P(x^A b-\kappa)-\ell_{j_*}(0,e)}{W}.
$$

**La condition de prix de la famille équivaut à une borne supérieure uniforme sur ces nombres pour $x$ assez grand.** Si le test passe avec $C$, la décroissance de $J_P$ et $1+\Lambda\ge 0$ donnent $D_P(x,i)\le C$. En sens inverse, si $D_P(x,i)\le K$ uniformément, on a $J_P(t)\le\ell_{j_*}(K,e)$. Le test approché de la section 5 passe avec $s=t$, $B=0$ et $\alpha=0$. On récupère le test complet avec $K+1$.

Cette reformulation donne aussi un critère d’échec précis. Pour les choix fixés, une suite de points et de réseaux admis où $x$ et $D_P(x,i)$ tendraient tous deux vers $+\infty$ exclurait la borne de prix. Elle laisserait ouverte la possibilité d’une autre règle $R$ ou d’une autre famille. Aucune telle suite n’est affirmée ici.

## 7. Portée et vérification

**Il reste à réaliser les hypothèses arithmétiques.** Il faut fournir la construction paramétrée, justifier les deux entrées de degré dans cette voie, établir la minoration de volume, construire les applications compatibles et prouver le test numérique sur les mêmes réseaux. La moindre précision exigée par la section 5 ne fournit pas cette estimation. Ni la satisfaction inconditionnelle des trois hypothèses initiales ni l’hypothèse de Riemann ne découlent de cette note.

Le [journal de contrôle](CONTROLE-SELECTION-COMMUNE.md) précise les compilations et les limites de la vérification. Le travail utilise les dépendances précompilées de CYRILUMI et de la formalisation de référence, notamment les modules de travail locaux **H4Demi**, **PisteNiveau** et **ReductionCredit**. Voir les [extraits du contrôle de la demi-descente](CONTROLE-H4-DEMI.md). Ces fichiers publics ne constituent pas une distribution autonome de l’environnement.

