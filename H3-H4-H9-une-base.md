# H3, H4 et H9 avec un seul réseau de base par point

**CYRILUMI · 26 décembre 2026 · Résultats conditionnels**

Cyril Szymanski avec ChatGPT et Codex. Suite de la [sélection commune](H3-H4-H9-selection-commune.md) et des [fenêtres de la voie directe](H3-H4-H9-familles-Alt.md). Les objets de référence proviennent de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522).

La première formulation demandait de contrôler le prix de **tout** réseau admis par une règle fixée. Le théorème [select_one_base](CyrilumiUneBase.lean) donne une autre condition suffisante. À chaque point, il suffit d’exhiber **un** réseau qui porte à la fois le transfert et les données numériques ci-dessous. Le réseau peut varier avec le point. Une fois choisi, il doit convenir à tous les mots de ce point.

## 1. Le coût de la base

Pour un réseau de base $P$ satisfaisant la condition de régularité **WF**, notons $\mu=P.\mathrm{muCC}$ la pente moyenne du dual. Soient $\sigma_j$ les pentes normalisées de la base, $r$ son rang et $t=x^A b-\kappa$. Le [coût commun](H3-H9-cout-commun.md) est

$$
J_P(t)=\mu+\frac1r\sum_{j=1}^r(\sigma_j-t)_+.
$$

Le lemme [no_loss_iff](CyrilumiPrixSansExces.lean) établit l’équivalence exacte

$$
J_P(t)=\mu \quad\Longleftrightarrow\quad P.\mathrm{muMaxRR}\leq t.
$$

Le rang est strictement positif. La formule des crans donne la somme affichée. Dans le sens direct, sa nullité entraîne celle de chaque terme positif ou nul, en particulier de celui qui réalise le maximum. La réciproque est terme à terme. Ce seuil caractérise l’absence d’excès. Un prix admissible peut aussi tolérer un excès non nul.

## 2. Réserver la marge avant le transfert

Fixons un mot $u$. Posons $\Lambda=\log |G|\geq0$. On dispose de nombres $c\geq28$, $m\geq1$ et $l\geq\Lambda$. Posons $M=1+cml$. Les identifications nécessaires sont $h-\kappa=h_u$ et $2F=L.\mathrm{Fo}$. On suppose

$$
\mu-\kappa\leq B+2F+E,\qquad E\leq E_{\max}.
$$

L’entrée de division est une implication uniforme en cinq variables. Si $v\leq v_0+p$, $v_0\leq B+2f+a$, $p\leq M$ et $a\leq E_{\max}$, alors $v+h-2f\leq R_u$. On exige enfin $R_u-h_u+L.\mathrm{Fo}\leq\ell_u(C,e)$, avec le plafond **limitAt**.

**Choix des arguments.** Prendre $v_0=\mu-\kappa$, $v=v_0+M$, $p=M$, $f=F$ et $a=E$. Les première et troisième prémisses deviennent des égalités. Après substitution, on obtient

$$
\mu+1+28\Lambda\leq\mu+M\leq\ell_u(C,e).
$$

Ainsi, lorsque la pente maximale de cette même base est au plus $t$, le théorème [full_price_of_input](CyrilumiReserveBase.lean) donne

$$
J_P(t)+1+28\Lambda\leq\ell_u(C,e).
$$

On peut payer $1+\Lambda$ et conserver une marge d’au moins $27\Lambda$. Elle peut s’annuler pour le groupe trivial. La preuve utilise l’inégalité de division avec un premier argument choisi librement. Une borne de division portant seulement sur la pente des colonnes ne justifierait pas ce choix.

### D’où proviennent les entrées numériques

Dans les sources de référence, fixer un **DivisionPackageFace** et un mot $u$. Écrire $P$ pour le cœur du paquet, $N$ pour ses paramètres, $R$ pour la récurrence du mot et $I$ pour les données du mot. Les lignes ci-dessous indiquent la correspondance à contrôler dans l’intégration complète.

| Quantité | Donnée dans la formalisation |
| --- | --- |
| $\mu,\kappa,F$ | **P.base.muCC**, **meanLog P.base.κ**, **FoOfR P**. |
| $B$ et $E$ | Somme des termes **pq**, **w**, **logOm** et erreur **El3 + LG + Σ(E1 + E2) + E3**. Les lignes 211–224 et 240–244 de **ConstantGeTwentyEight** utilisent **boundsMu** et **L3main** pour la borne de base. |
| $c,m,l$ | **R.C0**, **R.m**, **R.lam0**. Voir **Inputs**, ligne 120, et **ConstantGeTwentyEight**, lignes 101–103. Il faut relier **N.la** à $\Lambda$ pour utiliser **I.la_le**. |
| Implication de division | **RecNums.divIneq**, **DivisionHeightBoundStatement**, lignes 131–134. |
| Identifications finales | Égalité des normalisations par **P.extra.level.2.1**, puis **hTie**, **foTie**, **rhs** dans **RecBridge**, lignes 626–629. |

La condition sur la pente maximale se lit dans **IndefSide**, lignes 230–231, 331–332 et 418. Le champ **fun0** fournit une borne à l’exposant employé pour construire le paquet. Pour en déduire la borne au seuil choisi, il faut identifier $\kappa$, $x$ et $b$ et vérifier que cet exposant est au plus $A$ pour $x\geq1$. Les lignes 38–40 de **HefunPointB** et 69–81, 113–116 de **HefunFunTop** indiquent où rechercher ces identifications et le choix intermédiaire d’exposant.

**RecStep** isole l’implication numérique. Le passage depuis un paquet effectif de la construction Alt jusqu’à toutes les prémisses de **BaseInput**, avec une constante uniforme et les bonnes identifications, reste à formaliser.

## 3. Deux énoncés de sélection à distinguer

**Si on garde une règle de réseaux.** Dans [windows_with_base](CyrilumiReserveBase.lean), on ajoute à la sélection directe la condition **InputsOn**. Elle exige au moins une base admise par point et les données de calcul précédentes pour toute base admise, uniformément au-delà d’un seuil. Les six clauses de division proviennent de **LinkDIV**. On obtient **MapsOn** et **PricesOn** pour cette règle. Les estimations de la [voie directe](H3-H4-H9-familles-Alt.md) et **Aligned** valent sur les mêmes intervalles de la même famille. L’exposant de base fourni en argument n’est pas identifié automatiquement à l’exposant de la sélection directe.

**Si on construit une base par point.** Le [sélecteur select_one_base](CyrilumiUneBase.lean) part de **DesignExists** avec la classe du caractère. Il reprend les deux entrées de degré de la [première voie](H3-H4-H9-selection-commune.md), **LargeGapExistence** et **HCFdegRGap**. Sur la classe munie des conditions de taille, il suppose stables les deux données de masse, les six clauses de division et la réalisation suivante, qui peut utiliser les deux précédentes.

Pour $\varepsilon$ fixé, poser $A=A(\varepsilon,F.\mathrm{cOut})$. Il existe $C_9,x_0$ tels que pour tout $x\geq x_0$ et tout indice, on trouve une base régulière $P$ avec **ClassMaps** à capacité $3b^8$ et **BaseInput** au seuil $x^A b-\kappa$, pour tous les mots. L’ordre est important. La constante $C_9$ précède les points et les réseaux. Le choix du réseau précède celui du mot.

Le sélecteur impose la marge sur $H$ avant de construire la famille. Il rassemble les systèmes de seuils et conserve tout système supplémentaire $K$. À chaque point, **one_suffices** prend la base fournie, applique le calcul de prix et réunit les constantes par $\max(C_3,C_9)$. La masse exacte donne la minoration de volume. Le lemme **simultaneous** conclut avec les deux hypothèses de degré.

Pour chaque petit $\varepsilon>0$ et chaque $K$, la famille et les constantes obtenues restent fixes lorsque $y$ varie. Pour tout $y$, il existe $Y\geq\max(y,4)$ tel que sur $[Y,Y^{3/2}]$ les indices sont non vides et chacun satisfait **volume exact**, **Aggregate** à perte nulle et **Aligned**. La famille satisfait **LevelPairFCyrilumi** et **FixedDivision**. Cette variante traite les versions recentrées. Elle ne donne pas une borne pour toutes les autres bases et ne fournit pas à elle seule les comparaisons entre mots de la voie directe.

## 4. Le point d’intégralité restant

Dans **ClassMaps**, le vecteur à relever est $wz$ où $z$ désigne la projection du translaté et où, pour les sous-groupes $H_0,H_1$ et l’élément $g$, on a

$$
d=|H_1\cap gH_0g^{-1}|,\qquad
w=[H_1:H_1\cap gH_0g^{-1}],\qquad wd=|H_1|.
$$

La dernière égalité est [width_mul](CyrilumiClasses.lean). Soient $L$ le réseau cible et $I$ son injection dans l’espace commun. **Supposons déjà établi que $|H_1|z\in I(L)$.** Alors [lift_width_iff](CyrilumiPremiersDuTransfert.lean) donne l’équivalence suivante.

$$
wz\in I(L)\quad\Longleftrightarrow\quad
\forall p\text{ premier divisant }d,\quad
\exists m\in\mathbb N,\quad p\nmid m\ \text{ et }\ m(wz)\in I(L).
$$

En effet, le plus petit entier strictement positif $a$ vérifiant $a(wz)\in I(L)$ existe puisque $d$ convient. Par division euclidienne, $a$ divise tout multiplicateur admissible, en particulier $d$. Si $a>1$, un premier divisant $a$ contredit le test. La réciproque prend $m=1$. Lorsque l’intersection est triviale, il n’y a plus de test à faire sous la prémisse indiquée.

Le seul relèvement d’un multiple ne permet pas de le diviser. Ainsi $2\cdot1\in2\mathbb Z$ et $1\notin2\mathbb Z$. Cet exemple illustre la difficulté logique sans fournir de contre-exemple arithmétique.

Dans **IndefiniteReal/InBlock**, lignes 142–146, **PSand** demande déjà que le vecteur à relever soit entier dans le réseau ambiant. Il faut donc vérifier cette entrée avant de l’utiliser. Si on dispose seulement d’un relèvement de $|H_1|(wz)$, le lemme général **mem_iff_prime** s’applique avec $n=|H_1|$. On ne peut pas restreindre ce test aux premiers de $d$ sans une justification supplémentaire. La voie par [blocs communs](CyrilumiBlocCommun.lean) demeure une autre possibilité.

## 5. État de la preuve

Les [contrôles locaux](CONTROLE-BASE-ET-TRANSFERT.md) concernent les implications et l’équivalence d’intégralité ci-dessus. Il reste à établir sur les mêmes données arithmétiques l’existence des applications **ClassMaps**, le relèvement intégral requis et la réalisation uniforme des entrées numériques. La condition **OneBaseOn** reste donc ouverte pour la construction visée. Aucun de ces résultats ne prouve l’hypothèse de Riemann.
