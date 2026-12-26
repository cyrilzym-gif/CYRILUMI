# H3, H4 et H9 sur la même famille et bornes sur le même réseau

**CYRILUMI · 26 décembre 2026 · Démonstration conditionnelle sur les sources**

Cyril Szymanski avec ChatGPT et Codex. Les constructions citées sont celles de la [formalisation d’Alpöge et Claude, révision ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Les numéros de lignes se rapportent aux fichiers Lean de cette révision. Dans la suite, les modules de la voie Alt sont ceux de **ThirdPlaceSeries** et les modules numériques relèvent de **Formalism.LocalToGlobal**.

## 1. Énoncé et portée

On se place sous les données de sélection de **TopShape**, lignes 33–47, en particulier les réalisations primitives, la compatibilité des colonnes, les données de division, les hypothèses **hRB**, **hTw**, **hPA**, **hDivG**, **hDcPtG** et la stabilité **rRows**. Sur la classe **D3 3 𝒜**, on utilise aussi **DGamSize** et **DIVinN**. L’argument précise ce que ces données donnent avant que la preuve de référence oublie l’identité du paquet construit.

Il existe une fonction $f$ de $\varepsilon$ et des constantes extérieures de la famille. Après les seuils de sélection de la section 2, posons $a=f(\varepsilon,F.\mathrm{cOut})$. Il existe $C_*,x_*$ **indépendants de $x$, de l’indice et du mot** tels que, pour tout $x\geq x_*$ et tout indice, la base $S$ de la construction **packageOfPrimitiveLinks** est régulière et satisfait les conditions suivantes. On écrit $b=L.\mathrm{sc}.b$, $\Lambda=\log |G|$, $\kappa$ pour la moyenne logarithmique des facteurs de base, $t=x^a b-\kappa$, $\mu=S.\mathrm{muCC}$ et $\delta=N.\mathrm{de}$ pour la dispersion.

$$
\begin{aligned}
S.\mathrm{muMaxRR}&\leq t,\qquad J_S(t)=\mu,\\
J_S(t)+1+28\Lambda&\leq\ell_u(C_*,2)\quad\text{pour tout mot }u,\\
t+J_S(t)+28\Lambda&\leq Q,\qquad Q\geq1,\qquad
\delta\geq0,\qquad 3\delta Q\leq1 .
\end{aligned}
$$

Le même $Q$ convient pour tous les mots du point. $S$ et $Q$ peuvent dépendre du point. Cette démonstration utilise les théorèmes et les définitions de la voie longue. Le raccord des types de cette voie avec les fichiers de CYRILUMI n’a pas été compilé de bout en bout.

## 2. Fixer l’exposant avant la famille

Appliquer **closed_atMid** de **MidExp**, lignes 14–41, à la conjonction de **rRows** et de la condition stable $F.\mathrm{Csz}\geq0$. C’est l’opération de **HefunFunTop**, lignes 112–116. La fonction $f$ prend la valeur intermédiaire du système de seuils. La transformation du dernier seuil le réévalue à cet exposant. Elle permet donc d’utiliser les lignes à $a$ sur la famille choisie avec l’exposant final $H$. Il faut retenir le témoin $f$ au moment de cette construction.

On peut joindre aux seuils précédents ceux qui imposent la marge sur $H$, ceux de **LinkN**, du petit rang et des autres conditions de sélection. Sur la classe du caractère, **divinN_of_hypV** donne **DIVinN** sous les prémisses du [cadre direct](H3-H4-H9-cadre-direct.md). La positivité de $F.\mathrm{Csz}$ au sens large et les lignes à $a$ proviennent donc du même appel de sélection. Pour garder également la borne forte sur le réseau cible, on peut imposer

$$
H\geq 1+\max\{\max(a,1)+1,\ \mathrm{scalePower}(F.C_t)\}.
$$

Cette marge autorise le choix $a$ sur la base. Il est essentiel de conserver ce seuil précis pour utiliser le budget $Q$ ci-dessous.

## 3. Une constante uniforme et un paquet identifiable

Dans **WireSel**, lignes 34–50, la réalisation primitive fournit le rang de base et les données de lignes nécessaires à **wire4F_alt**, avec exposant de division $2$. Reprenons la construction de **Wire4F**, lignes 42–97, à $CH=a$. Notons $C_r,C_e,C_d$ les constantes fournies respectivement par les lignes à cet exposant, **DIVinN** et **DGamSize**. On pose

$$
\begin{aligned}
c_0&=\mathrm{c0F}(F.C_{\rm sz},F.C_c,F.C_{YL},F.C_t),\\
c_e&=\mathrm{ceF}(C_r,C_e,2+9\max(C_d,0),c_0),\\
C_*&=\max\{0,50c_0+10,60c_e\}.
\end{aligned}
$$

Pour $x_*$, prendre le maximum de $1$, de $F.x_1+1$, du seuil de la sélection **sel**, des quatre seuils associés aux lignes, à **oneMap**, à **DIVinN** et à **DGamSize**, et de $\mathrm{x0F}(\varepsilon,F.C_t,F.C_c,a,c_e)$. Les égalités des lignes 71–77 de **Wire4F** remplacent les constantes du point par celles de la famille. On peut ainsi fixer $C_*,x_*$ avant de choisir $x,i$. L’entrée **oneMap** provient de **hRB** par **TopShape**, lignes 38–39. La prémisse supplémentaire concernant **BuRational** de **Wire4Alt** figure dans **TopShape**, lignes 44–46. Le calcul des lignes 42–97 de **Wire4F** n’utilise pas cette prémisse.

Fixons alors $x,i$. Avec les lignes à $a$, construire le paquet $P$ de **PtKOfReal**, lignes 19–25, sur la réalisation du point, aux constantes $C_r,a$. La donnée **ra.pass** est conservée. Les lignes 58–65 de **Wire4F** fournissent les conditions de construction et identifient la base de $P$ aux données sélectionnées. Les lignes 78–97 construisent les entrées numériques de tous les mots pour ce paquet.

Pour vérifier l’identité du réseau, ouvrir **PtKOfReal**, lignes 61–73, puis **DIVRecBridgeSel**, lignes 138–158. Le transport des données de compatibilité fournit les entrées **inp** sur le cœur de $P$. La construction **DivisionPackageColumns.ofTied** de **RecBridgeSel**, lignes 63–89, emploie explicitement $P$. Enfin **RecBridgeMkF**, lignes 38–65, affecte à la face de division $p$ le champ $p.\mathrm{Pk}=P$ et les mêmes entrées **inp**. C’est cette face que l’on conserve. Choisir ensuite un témoin arbitraire de la seule conclusion **Nonempty** ne justifierait plus cette identité.

## 4. Normalisations et pente maximale

Posons $S=P.\mathrm{core.base}$ et notons $N$ les paramètres numériques du cœur. La régularité **WF** de la base se transporte par **hZs** à partir de **wf0**, comme dans **RecBridge**, lignes 633–640. La famille fournit un corps totalement complexe. On utilise les identifications suivantes.

| Donnée | Justification |
| --- | --- |
| $N.\mathrm{hh}=x^a b$ | **IndefiniteRealisationChoice**, lignes 32–38, ne modifie que les entrées de niveau six de l’échelle. **NumericScaleExponentEqExtended**, lignes 34–41, identifie $x,b$. **IndefSide**, lignes 224–232, définit la hauteur avec l’exposant du paquet. |
| $N.\mathrm{la}=\Lambda=\mathrm{lam0}(D)$ | Même identification de l’échelle, puis égalité des ordres de groupe de **HefunFunTop**, lignes 75–77. |
| $\kappa=\mathrm{kappaAt}(F,x,i)$ | Les facteurs de base et de colonnes coïncident par **LevelLink**. Appliquer **meanEmb_eq_meanLog** à l’identification des plongements, comme dans **HefunPointB**, lignes 38–40. |

Le champ **extra.fun0** de ce cœur donne $S.\mathrm{muMaxRR}\leq N.\mathrm{hh}-\kappa=t$ par **PairingConditionOfInverseMatrixIdentity**, lignes 239–256, et **IndefSide**, lignes 331–337. Le [lemme no_loss_iff](CyrilumiPrixSansExces.lean) donne donc $J_S(t)=\mu$.

## 5. Borne de division sur la base elle-même

Fixons un mot $u$. Notons $R=p.R(u)$ et $I=p.\mathrm{inp}(u)$. Posons $\Phi=\mathrm{FoOfR}(P.\mathrm{core})$ et

$$
\begin{aligned}
B_u&=\sum_j\sum_\rho R.\mathrm{pq}_j R.w_{j,\rho} R.\mathrm{logOm},\\
D_u&=\sum_j N.\mathrm{l3}_j+2\Phi+I.\mathrm{LG}
      +\sum_j(N.\mathrm{E1}_j+I.\mathrm{E2}_j)+I.\mathrm{E3},\\
E_u&=I.\mathrm{El3}+I.\mathrm{LG}
      +\sum_j(N.\mathrm{E1}_j+I.\mathrm{E2}_j)+I.\mathrm{E3}.
\end{aligned}
$$

Appliquer **IndefSide.boundsMu** de **IndefUse**, lignes 271–287, à la base régulière, à **extra.untw** et aux données locales de $I$. Ce sont les entrées des lignes 54–83 de **ConstantGeTwentyEight**. Les lignes 211–212 y donnent la spécialisation des lemmes de déterminants, de recollement et de ramification. On obtient

$$
\mu-\kappa\leq D_u\leq B_u+2\Phi+E_u,\qquad E_u\leq R.\mathrm{errB}.
$$

La seconde inégalité vient de **I.L3main** et la dernière de **I.errB**. Aucune borne de pente des colonnes n’intervient ici. Le champ supplémentaire **val2** employé ailleurs dans la preuve de division n’intervient pas dans ces trois inégalités.

Écrivons $M_u=1+R.C_0(R.m\,R.\mathrm{lam0})$. Le champ **I.la_le** compare $N.\mathrm{la}$ à $R.\mathrm{lam0}$. Avec **I.constant_ge_twenty_eight**, **R.p14** et $\Lambda\geq0$, on a $M_u\geq1+28\Lambda$.

Dans **DivisionHeightBoundStatement**, lignes 131–134, appliquer **RecNums.divIneq** avec les cinq arguments réels $\mu-\kappa+M_u,\mu-\kappa,\Phi,M_u,E_u$. Deux prémisses sont des égalités, les deux autres viennent des estimations précédentes. Ainsi

$$
\mu-\kappa+M_u+R.\mathrm{hu}-2\Phi\leq R.\mathrm{rhs}.
$$

Les champs **hTie**, **foTie** et **rhs** de la face $p$ donnent $R.\mathrm{hu}-\kappa=h_u$, $2\Phi=L.\mathrm{Fo}$ et le plafond du mot avec la constante $C_*$. Il vient

$$
J_S(t)+1+28\Lambda\leq\mu+M_u\leq\ell_u(C_*,2).
$$

Ces substitutions réalisent sur les sources les champs de [BaseInput](CyrilumiReserveBase.lean). La base, la moyenne logarithmique et $\Phi$ sont fixées avant le mot.

## 6. Une seule capacité pour tous les mots

Choisir le mot distingué $u_0$ de $D$, et prendre $Q=(p.\mathrm{inp}(u_0)).Q$. Les champs **de0**, **deQ**, **Q1**, **Qb** aux lignes 91–99 de **ConstantGeTwentyEight** donnent simultanément

$$
0\leq\delta,\qquad 3\delta Q\leq1,\qquad 1\leq Q,\qquad
D_{u_0}+N.\mathrm{hh}+28N.\mathrm{la}\leq Q .
$$

Par la première borne de la section 5,

$$
t+J_S(t)+28\Lambda
=N.\mathrm{hh}+(\mu-\kappa)+28\Lambda\leq Q .
$$

Le membre de gauche est indépendant du mot. On peut donc garder cette capacité locale et toutes les bornes individuelles de la section 5. On a aussi $\delta\leq1/3$. Un seuil de base plus grand garderait l’excès nul, mais il faudrait redémontrer la borne sur $t+J_S(t)$.

## 7. Le transfert et la borne ont la même source

Conserver la face $p$ de la section 3 et le paquet $P$ dont elle provient. Appliquer le [transfert par blocs](H3-H9-transfert-par-blocs.md) à la réalisation utilisée pour construire **ce** $P$. Les comparaisons des lignes semi-linéaires identifient les deux réseaux locaux après restriction des scalaires. La largeur de la classe fournit le multiplicateur entier du morphisme. L’identification finale de la colonne avec le réseau cible est celle de cette réalisation. Ni le changement de mot ni le choix du budget ne changent cette construction.

Dans [CyrilumiMemeSource.lean](CyrilumiMemeSource.lean), **Linked** demande les équations des lignes et l’équivariance. **Presentation S** demande ces données, les identifications de réseaux, les métriques et les multiplicités. Elle ne contient ni le transfert entier ni **ClassMaps** comme hypothèse. **Presentation.maps** les exploite pour fournir **ClassMaps** à une capacité admissible. Dans [CyrilumiBornesDuPaquet.lean](CyrilumiBornesDuPaquet.lean), **Packet L S C e** regroupe les hypothèses numériques des sections 4 à 6, y compris les majorations locales et la règle de division. Le même paramètre $S$ figure dans les deux types.

Le théorème **same_source** combine ces deux preuves, sous la condition de rang **RRFull** de la cible. Écrivons $\operatorname{Exc}_D(v)$ pour l’excès moyen du réseau cible au seuil $v$, dans la normalisation de **PassageAt**. Avec $Q$ de la section 6, la perte de dispersion est au plus $3\delta Q\leq1$. On obtient

$$
\mu_{\mathrm{dual}}(D)+\operatorname{Exc}_D(t-\Lambda)
\ \leq\ \mu+1+\Lambda
\ \leq\ \ell_u(C_*,2)\qquad\text{pour tout }u.
$$

La réserve de $28\Lambda$ obtenue sur la base couvre la perte $\Lambda$ du transfert. Il n’est pas nécessaire de comparer les hauteurs de deux mots pour cette étape.

**Seconde capacité.** La formule de **NumericScaleExponentEqExtended**, lignes 34–41, transportée à l’échelle du point, donne $\delta=8\,\mathrm{frg}(D)$ avec $\mathrm{frg}(D)=fr/\min(g_0,g_1)$, comme dans **PrimeDegreeVariant**, ligne 1055. La condition de taille **SizeG** donne alors $3\delta(3b^8)\leq1$. Le lemme **standard_capacity** réutilise la même présentation pour obtenir **ClassMaps** à $3b^8$ ainsi que **BaseInput** sur $S$. On n’a supposé aucun ordre entre $Q$ et $3b^8$. La preuve du passage ci-dessus utilise $Q$.

## 8. H3, H4 et H9 sur une seule famille

Dans [CyrilumiPaquetCommun.lean](CyrilumiPaquetCommun.lean), **ConstructedOn** exige une constante et un seuil uniformes, puis un réseau source par point avec sa présentation et ses données numériques. L’égalité $t=\mathrm{baseCut}(F,x,i,a)$ et la formule de dispersion y sont explicites. Le théorème **together_on** combine ces données avec les six conditions de division **PiecesOn**. Il prend le maximum des deux constantes, grâce à la monotonie des bornes au point. Le témoin **Together** garde sur un même $S$ les deux capacités, la valeur exacte du coût, les bornes par mot et le passage à la cible.

Le théorème **select_packet** suppose une construction de familles **DesignExists**, le caractère et quatre conditions stables sur la classe préparée **Ready**. Les trois premières fournissent les données de masse, le comptage **CountF** et **PiecesOn**. La quatrième fournit **ConstructedOn** une fois les trois premières acquises. La sélection prend le maximum des seuils, y compris la marge $H\geq1+\max(a,\mathrm{scalePower}(F.C_t))$, avant de choisir la famille. Pour tout $\varepsilon>0$ assez petit et tout système de seuils extérieur $K$, on obtient une famille $F$ et des constantes $H,C,C_4$. Pour tout $y$, il existe $Y\geq\max(y,4)$ tel que, sur tout l’intervalle $[Y,Y^{3/2}]$, les indices sont non vides et chacun vérifie simultanément

- la formule exacte de masse,
- le comptage **Count_at** avec $C_4$,
- la conclusion **Together** avec $C$.

La famille reste fixée quand $y$ varie. Les constantes de comptage et de division peuvent différer. On en déduit aussi **OneBaseOn**, **BaseDivision**, puis la forme recentrée **FixedDivision**. Le théorème ne déduit pas la comparaison générale entre mots de **LinkDIV** à partir de la seule borne recentrée.

### Ce qui reste à établir sur les familles arithmétiques de référence

Dans la [voie Alt](H3-H4-H9-familles-Alt.md), conserver la classe avec caractère de **TopShape** et son témoin **hE**. La projection vers **D3 3 𝒜** permet de réunir les conditions stables. Le comptage vient de la voie **GLmin**. On peut extraire **PiecesOn** de **LinkDIV** en conservant six de ses champs. Pour les données de masse, il faut garder les hypothèses de la formule de volume. Pour la quatrième condition, reprendre les sections 2 à 7 avant de réduire l’existence du paquet à **Nonempty**. L’exposant de base est $a$, même si une marge plus large est utilisée pour la cible.

Les [contrôles Lean](CONTROLE-PAQUET-COMMUN.md) portent sur les implications explicites décrites ici. Le raccord de la construction primitive aux types **Presentation** et **Packet**, en particulier les transports de réseaux et de métriques, reste à compiler avec la preuve de référence. Ni l’existence inconditionnelle d’une famille satisfaisant toutes ces entrées ni l’hypothèse de Riemann ne sont revendiquées.
