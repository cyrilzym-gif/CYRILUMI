# Construction du transfert intégral dans les coordonnées du paquet arithmétique

**CYRILUMI · 26 décembre 2026 · Démonstration sur les données du paquet**

Cyril Szymanski avec ChatGPT et Codex. Les constructions arithmétiques sont celles de la [formalisation d’Alpöge et Claude, révision ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Les références de lignes ci-dessous concernent cette révision. La preuve écrite explique le raccord entre les modules de référence et les lemmes de CYRILUMI. Elle ne constitue pas un contrôle Lean de ce raccord complet.

## 1. Résultat et hypothèses

Fixons un point $D$, ses tailles $L$, le corps $K=D.\mathrm{what}_2.\mathrm{LL}$ totalement complexe et son anneau d’entiers $\mathcal O$. Conservons **une seule** réalisation indéfinie $Q$ de la famille de lignes $P$, les deux constantes de construction $C,H_*$ et les preuves **hOk**, **hsep**, **hP**, **hI** qui servent à former le paquet

$$
\mathcal P=\operatorname{packageOfPrimitiveLinks}(Q,\mathrm{hOk},\mathrm{hsep},C,H_*,\mathrm{hP},\mathrm{hI}).
$$

Ces entrées sont celles de **PtKOfReal**, lignes 19–25. En particulier, **hP** est la condition de covolume, de surjectivité et d’isométrie et **hI** est la condition **PassIn3**. On prend le groupe $G=P.\mathrm{Gp}$ et les sous-groupes $H_0=P.\mathrm{P0}$ et $H_1=P.\mathrm{Ps}$ avec leurs caractères $\psi_0,\psi_1$. Les indices 0 et 1 correspondent aux valeurs **false** et **true**.

Pour l’identification de la cible, supposons les données **DivRows3** de **HefunPointB**, lignes 18–25. Pour les bornes de **ClassMaps**, supposons **SizeG** au point, l’identité de cardinal de **P.tied.div.grp.card** et l’échelle **ZscFix3** du point, ou les mêmes identités de **ClosedScale3**. Les hypothèses portent sur les données de départ. Aucune hypothèse de relèvement du vecteur multiplié par l’ordre du sous-groupe n’est nécessaire.

Écrivons $A=\mathcal P.\mathrm{core.base}$, $B=\mathcal P.\mathrm{core.cols}$ et $L_\sharp=D.\mathrm{div.RR.L}$. On construira, pour chaque $g\in G$, une application $\mathcal O$-linéaire

$$
T_g:A.\mathrm{RR}\longrightarrow L_\sharp
$$

satisfaisant la clause **havg** de [ClassMaps](CyrilumiDivisionClasses.lean) avec le facteur exact

$$
w_g=[H_1:H_1\cap gH_0g^{-1}].
$$

La construction donne aussi les autres données de **ClassMaps** pour la capacité $3b^8$ et $\Lambda=\log |G|$, où $b=L.\mathrm{sc.b}$. Son domaine est le réseau dont la pente duale **muCC** et la pente maximale **muMaxRR** entrent dans le [calcul du prix](H3-H4-H9-une-base.md).

## 2. Identifier les deux niveaux avant le transfert

Déplions **primitivePackageFullHecke** dans **PrimitivePackageFullHecke**, lignes 24–37. On utilise les témoins choisis dans **hI** pour la famille de représentations $\tau$ et sa multiplicité de référence $\bar n$. Au même endroit, **base_lifts_package_of_primitive_links** fournit les données primitives à partir de **Q.charW** et **hP**. Le modèle complexe $X$ est celui de **Q.Rl.toCx3** et son action $g_E$ est celle de **Q.Rl.gEx** sur la même face. Voir **BaseLiftsPackageOfPrimitiveLinks**, lignes 288–324.

Construisons l’objet $\mathcal I$ de type **In3** avec ces données, exactement comme dans **CutPassage3SOfSteps**, lignes 118–124. Les champs nécessaires à $\mathcal I.\mathrm{Hyp}(s)$ sont réunis dans **NearConstantMultiplicities**, lignes 50–56. En particulier, la rationalité au niveau principal est **ratMuP**, issue de **PassIn3**. La régularité **WF** des deux niveaux découle de **MajorantAtBaseEqInnerOfPackage**, lignes 72–73.

Il faut vérifier que cette présentation décrit bien le paquet fixé. Dans **NearConstantMultiplicities**, lignes 58–61, puis **PackageFromPrimitiveStatements**, lignes 120–131, le constructeur conserve $X$ et les coordonnées **crdOf3**. Dans **CxCoreRG**, lignes 119–126, 151–157 et 171–189, les deux champs de données sous-jacents de $A,B$ sont donc

$$
S_0=X.\mathrm{data}(\mathcal I.\mathrm{cr},0),\qquad
S_1=X.\mathrm{data}(\mathcal I.\mathrm{cr},1).
$$

Ces identifications se font par les définitions. La preuve de passage déjà contenue dans le paquet n’intervient pas dans les calculs suivants. Les deux réseaux sont recollés selon **la même** fonction $\mu=X.\mu$ des places finies. Cette égalité, donnée par **PartsOrth**, lignes 171–177, permet de traiter uniquement les paires diagonales de types.

## 3. Comparer les blocs dans un espace commun

Notons $V$ l’espace de coordonnées du niveau principal $\mathcal I.\mathrm{Sg}$. Sur $V$, prenons la représentation $\rho$ définie par les matrices $\mathcal I.\rho_f(g)$ et les injections $J_b$ données par les matrices $\mathcal I.\mathrm{Jm}(b)$. Les résultats **pRho**, **pJ**, **pRange** sont utilisés dans **CutPassage3**, lignes 10–12. La réalisation comme représentation linéaire et la conversion des projecteurs figurent dans **CutPassage3SOfSteps**, lignes 19–39. En particulier,

$$
\operatorname{im} J_b=\operatorname{im} e_b,\qquad
e_b=\frac{1}{|H_b|}\sum_{h\in H_b}\psi_b(h)^{-1}\rho(h).
$$

Pour un type $t$, prendre le bloc $B_t=\mathcal I.\mathrm{A.fam.R}(t)$, l’ensemble de caractères $\mathcal X=\mathcal I.\mathrm{A.fam.X}$ et le sous-espace $Z_t=X.Z(t)$. L’hypothèse **ok.ok2** donne la conjugaison à la place distinguée, la régularité du bloc et l’irréductibilité des caractères de $\mathcal X$. Le lemme **hZ_of** dans **RowGSurj**, lignes 38–39, donne la stabilité de $Z_t$ sous $G$.

Écrivons $r_t$ pour la représentation du bloc, $F_{b,t}$ pour son application **toF** au niveau $(\mathcal X,H_b,\psi_b)$ et $R_{b,t}=X.\mathrm{rowMat}(\mathcal I.\mathrm{cr},b,t)$. Le réseau de type $t$ vaut exactement

$$
L_{b,t}=R_{b,t}\big(B_t.\mathrm{abelian}_2((\mathcal X,H_b,\psi_b),Z_t)\big).
$$

En effet, **InertRationalAdjoint**, lignes 125–131, identifie les champs **Mt**, **dQ** et **Pq**. La projection **Pq** est déjà incluse dans **abelian₂**, par **RowLat**, ligne 151, et **IndefSide**, ligne 68. Il ne faut donc pas l’appliquer une seconde fois. L’application **toR** devient $F_{b,t}$ par **FaceOf3**, lignes 22–27. Ceci donne les deux inclusions de réseaux demandées par [Shared.of_rows](CyrilumiBlocCommun.lean), avec égalité.

### Les deux identités de comparaison

Soit $\sigma$ le plongement de la place distinguée. Équipons l’espace complexe $W=X.\mathrm{EE}$ de la structure de $K$-espace obtenue par restriction le long de $\sigma$. Posons

$$
u(v)=\mathcal I.\mathrm{iCg}(\operatorname{cpt}_\sigma(v)),\qquad
j_t(f)=X.\Theta_t(X.\mathrm{jR}_t(f)).
$$

L’application **cpt** applique $\sigma$ coordonnée par coordonnée. Comme **jR** est semi-linéaire pour le même plongement, ces deux applications à valeurs dans $W$ sont $K$-linéaires. L’injectivité de $u$ est **inj_g** dans **RowGSurj**, lignes 53–62.

Notons $R_{\mathrm{pr},t}$ la matrice du niveau principal et $J_{b,t}$ la matrice **Jt** du changement de niveau au type $t$. Pour chaque vecteur de coordonnées $a$, on obtient

$$
\begin{aligned}
u(J_b R_{b,t}a)
 &=u(R_{\mathrm{pr},t} J_{b,t}a)\\
 &=j_t\big(\mathrm{toR}_{\mathrm{pr},t}(J_{b,t}a)\big)\\
 &=j_t(F_{b,t}a).
\end{aligned}
$$

La première ligne vient de la dernière égalité de **PJt**, la deuxième de **key_g**, la troisième de l’égalité intermédiaire de **PJt**. Voir **InBlock**, lignes 115–120, **RhoSpec**, lignes 196–206, et **RowGSurj**, lignes 41–51. Au niveau 1, c’est l’identité de droite de **Shared.of_rows**.

Au niveau 0, l’entrelacement de $\rho$ par $u$, puis l’équivariance de $j_t$, donnent

$$
u\big(\rho(g)J_0 R_{0,t}a\big)
=g_E(g)\,j_t(F_{0,t}a)
=j_t\big(r_t(g)F_{0,t}a\big).
$$

C’est l’identité de gauche. Les deux propriétés sont **PRho** dans **InBlock**, lignes 106–109, et **GEquiv3** dans **PrimitiveStatementsWithPassage**, lignes 58–59. L’opérateur indexé par $\mathrm{inr}(g)$ est précisément $r_t(g)$ selon **InertRationalAdjoint**, lignes 109–115. Ainsi les deux identités sont obtenues sans utiliser le transfert intégral à prouver.

## 4. Construire l’application intégrale

Pour $g$ fixé, définissons l’application $K$-linéaire sur l’espace de départ

$$
U_g= (J_1|^{\operatorname{im}J_1})^{-1}\circ
      \big(w_g e_1\rho(g)J_0\big).
$$

L’inverse désigne l’inverse de $J_1$ vu comme isomorphisme sur son image. Cette formule est bien définie puisque l’image du projecteur est celle de $J_1$.

**Au type $t$.** Le [lemme de transport des blocs](CyrilumiBlocsLocaux.lean) applique le facteur $w_g$ avant la projection orthogonale. L’intégralité à ce stade résulte de [raw_integral](CyrilumiMatrices.lean). Lorsque les caractères sont compatibles sur l’intersection conjuguée, les termes de la moyenne se regroupent en $w_g$ classes et la somme réduite a des coefficients entiers. S’ils sont incompatibles, la projection s’annule. Le lemme **projected_scaled** fait ensuite passer le résultat au réseau projeté.

Les identités de la section 3 permettent donc d’appliquer **Shared.test**. Pour tout $x\in L_{0,t}$, ce lemme fournit $y\in L_{1,t}$ tel que

$$
J_1 y=w_g e_1\rho(g)J_0x.
$$

L’injectivité de $J_1$ impose $y=U_g x$. En particulier, $U_g(L_{0,t})\subseteq L_{1,t}$ pour tout type. L’unicité est ce qui permet d’employer **une seule application** pour toutes les places.

**Sur les réseaux recollés.** Fixons $x\in A.\mathrm{RR}$. À chaque place finie $\mathfrak p$, la définition du recollement donne $c\in\mathcal O\setminus\mathfrak p$ avec $cx\in L_{0,\mu(\mathfrak p)}$. On a donc

$$
c\,U_gx=U_g(cx)\in L_{1,\mu(\mathfrak p)}.
$$

La caractérisation [glue_iff](CyrilumiLocal.lean) entraîne $U_gx\in B.\mathrm{RR}$. Voir aussi **IndefSide**, lignes 281–282, et [glued_classes](CyrilumiRaccordClasses.lean). Cette preuve ne divise aucun relèvement entier par l’ordre de l’intersection. Elle évite le problème de saturation signalé dans la [note précédente](H3-H4-H9-une-base.md).

**Dans la cible arithmétique.** La réalisation $Q$ donne **Q.zs** et **Q.s1**. On transporte d’abord par la première égalité, puis on identifie les données du niveau 1 par la seconde, une égalité hétérogène. Ce sont exactement les deux identifications de **HefunPointB**, lignes 29–30. L’application $\phi=P.\mathrm{I.eRR}$ est alors une équivalence linéaire de l’espace du niveau 1 sur $D.\mathrm{div.RR.V}$. Le champ **sharpRR** de **DivRows3** fournit

$$
\phi(B.\mathrm{RR})=L_\sharp
$$

et l’égalité des formes métriques à toutes les places. En effet, **DivisionCompatibleToSub2Indef2**, lignes 18–40 et 285–293, conserve la dimension, les matrices de lignes, la fonction de type et la métrique par **indefDown**. Les données **Mt** et **Pq** coïncident par **RowLat**, lignes 250–256, et **InertRationalAdjoint**, lignes 125–131. Enfin **PrincipalHermitianLattice**, ligne 131, identifie le réseau de **RowSide.sharp** et **RowSideTie**, lignes 19–25, précise les deux champs de **HLatTie**.

Il suffit donc de prendre

$$
\boxed{T_g=\phi\circ U_g|_{A.\mathrm{RR}}},\qquad I=J_1\circ\phi^{-1}.
$$

L’application $T_g$ est $\mathcal O$-linéaire par restriction des scalaires et vérifie $I(T_gx)=w_g e_1\rho(g)J_0x$ pour tout $x\in A.\mathrm{RR}$. C’est la clause **havg**, avec la même application $I$ pour tous les $g$.

## 5. Autres conditions de ClassMaps

On emploie la base canonique de $V$ et les matrices du niveau principal. Les propriétés **PFrames** et **PUni** donnent l’inversibilité et l’unitarité. Les caractères de $H_b$ se relèvent dans $\mathcal O^\times$ par **liftChar**. Les identités de projecteurs, le passage de **nOf** à **nS**, la multiplicité un au niveau 0 et l’identité **eGood** se déduisent comme dans **CutPassage3SOfSteps**, lignes 57–83, avec **isGood**, **chars** et **m1** du témoin de **PassIn3**. Il n’est pas nécessaire d’identifier $G$ à un second modèle de groupe.

L’égalité **PMet** de **InBlock**, lignes 125–129, emploie la matrice du niveau principal multipliée par $\sqrt{|H_b|}$. C’est le changement d’échelle de **BranchSandwichDivisors/StatementL**, lignes 25–26. Par [from_embedding](CyrilumiLocal.lean), on obtient

$$
\|J_b x\|_v^2=|H_b|\cdot\|x\|_{b,v}^2.
$$

Pour la cible, remplacer $x$ par $\phi^{-1}y$ et utiliser **sharpRR.metric**. L’équivalence $\phi$ conserve aussi l’injectivité et l’image requises pour $I$.

La positivité de $\bar n$ et l’encadrement des multiplicités par $(1\pm\delta)\bar n$ viennent de **NearConstantMultiplicities**, lignes 23–35. Pour $q=3b^8$, l’échelle choisie et [prime_budget_of_sizeG](CyrilumiTaillePremiers.lean) donnent

$$
\delta=\frac{8fr}{\min(g_0,g_1)}\geq0,\qquad
3\delta q=\frac{24frq}{\min(g_0,g_1)}\leq1.
$$

Voir **EigenvalueSumLeClosedOf**, lignes 30–48 et 119–138. Ici $g_0,g_1$ sont les deux premiers du point. Enfin, **HefunFunTop**, lignes 75–77, donne $\mathrm{lam0}(D)=\log |G|$ par l’identité de cardinal. On a ainsi fourni, sous les hypothèses de la section 1, tous les champs mathématiques de **ClassMaps** pour la base $A$.

## 6. Portée du raccord

Dans **Wire4F**, lignes 58–65 et 78–87, la construction garde la réalisation, les constantes et les témoins utilisés pour former le paquet. Pour combiner cette preuve avec une estimation numérique, il faut garder précisément ce paquet avant de passer à une simple assertion d’existence. On peut alors utiliser son champ **core.base** simultanément pour $T_g$, **muCC** et **muMaxRR**. Le calcul du transfert ne demande aucun choix supplémentaire de réseau, de famille ou d’exposant.

La démonstration porte sur un point muni des entrées arithmétiques indiquées. Pour conclure à l’échelle de la sélection, il faut disposer de ces entrées et des estimations numériques uniformes sur la même famille. Le contrôle intégral dans Lean doit encore relier les types de la construction de référence aux modules locaux, notamment la restriction des scalaires via $\sigma$ et le transport dépendant par **Q.zs**, **Q.s1** et **sharpRR**.

### Preuves vérifiées localement

Le lemme [shared_of_rows](CyrilumiLignesEntieres.lean) vérifie la comparaison de la section 3 en restreignant les scalaires des deux applications semi-linéaires. Les lemmes [restrict_integral et integral_of_blocks](CyrilumiTransfertEntier.lean) donnent le morphisme entier unique sur les réseaux recollés. Enfin [to_target](CyrilumiCibleEntiere.lean) donne, pour le même réseau, les applications entières à valeurs dans la cible et **ClassMaps**. Cette dernière preuve accepte toute capacité positive $q$ satisfaisant $3\delta q\leq 1$ avec les données métriques et de multiplicité requises. Elle peut donc aussi employer la capacité d’un mot de référence.

Le [journal de compilation](CONTROLE-TRANSFERT-ENTIER.md) précise les limites de ces vérifications. Le passage depuis les types de la preuve longue vers les hypothèses explicites de ces lemmes est argumenté ici sur les sources, sans compilation intégrale.

### Repères pour la lecture des sources

Les noms courts employés dans cette note se trouvent sous **src** dans la révision indiquée en tête.

| Répertoire | Modules concernés |
| --- | --- |
| Formalism/LocalToGlobal/IndefiniteReal | InBlock, FaceOf3, PartsOrth, RhoSpec, RowGSurj, CutPassage3, CutPassage3SOfSteps, PrimitiveStatementsWithPassage, PrimitivePackageFullHecke, BaseLiftsPackageOfPrimitiveLinks, NearConstantMultiplicities, MajorantAtBaseEqInnerOfPackage, PackageFromPrimitiveStatements, CxCoreRG |
| Formalism/LocalToGlobal/Divisibility | InertRationalAdjoint, RowLat, RowSideTie, DivisionCompatibleToSub2Indef2, EigenvalueSumLeClosedOf |
| Formalism/LocalToGlobal/IndefiniteForms | IndefSide |
| Formalism/LocalRingCardinality | PrincipalHermitianLattice |
| Formalism/BranchSandwichDivisors | StatementL |
| Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries | PtKOfReal, HefunPointB, HefunFunTop, Wire4F |
