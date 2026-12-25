# H3, H4 et H9 — Une borne pour chaque translaté

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel**

Projet de Cyril Szymanski. Recherches, formalisation et rédaction réalisées avec ChatGPT et Codex. Les notations de la phase V sont celles de la [version r3](https://doi.org/10.5281/zenodo.24564850), prolongées par le [calcul avec reste](H9-depassements.md). Les renvois à la preuve longue concernent la version `ab0b7522` d'Alpöge et Claude.

**Le point à vérifier.** Dans [CoreGm, lignes 55–60](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AutomorphicArithmetic/PrimitiveCosets/CoreGm.lean#L55-L60), la majoration s'applique à chaque translaté qui recouvre un élément du sous-groupe considéré. La majoration de l'écart moyen sur tout le groupe ne donne pas cette conclusion. Nous montrons comment exploiter la positivité du reste de H9 avant de prendre la moyenne des écarts signés.

## 1. Une seule condition sur les quotients

Soit $A$ le groupe fini des translatés, $n=|A|\ge1$. Pour chaque $t$, notons $s_t$ la moyenne des pentes sources ajustées $\mu_{t,i}-h_{t,i}$, pondérée par les rangs positifs. Soit $C_{t,j}$ la liste des pentes normalisées du dual cible, avec répétitions de rang. Posons $R=x^{C_H}b>0$. Le coût est

$$
Z_t=\mathbb E_j[(s_t-R-C_{t,j})_+],\qquad
\frac1n\sum_{t\in A} Z_t\le 6b.
$$

C'est `quotientCost` au couple $(s_t,R)$, par [l'identité du quotient](H9-quotient.md). L'emploi de $s_t$ comme premier argument fixe ici le seuil. Il n'identifie pas $s_t$ à la moyenne des logarithmes de la métrique.

Le cas historique est inclus. Si $s_t+\mu_{\max}(RR_t)\le R$ et si la pente minimale du dual est l'opposée de cette pente maximale, alors $Z_t=0$. On retrouve ce majorant historique dans [LinkDIV_at, ligne 78](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalTheoremInputs.lean#L77-L87). Il n'est pas nécessaire de changer $C_H$, ni de séparer les cinq majorants, pour déduire le cas nul de cette entrée. Le [calcul à cinq termes](H1-H9-fenetre.md) demeure une autre condition suffisante pour l'estimation avec une demi-coupure.

## 2. Coupure complète

On conserve les hypothèses du calcul de rang, de la divisibilité et des deux estimations individuelles sur les niveaux. Le recentrage fournit, pour tout mot $i$, un plancher $q_t\le\mu_{t,i}-h_{t,i}$. Par moyenne pondérée, $q_t\le s_t$. Le même calcul fournit un plafond commun $U\ge0$ pour les écarts internes aux sources.

Dans le [calcul avec reste](H9-depassements.md), choisir maintenant

$$
H=U+R,\qquad c=\frac{R}{U+R},\qquad
\beta=12x^{-C_H},\qquad \beta R=12b.
$$

La troncature interpolée donne, pour l'écart signé $g_t=\mathrm{ASK}_t-\mathrm{Main}_t$, une fois les autres coûts regroupés en $J_{\rm fixe}$,

$$
g_t\le J_{\rm fixe}+(1-c+c\beta)H+8cU+z_t-U,
\qquad z_t=\mathbb E_j[(q_t+U-H-C_{t,j})_+].
$$

Puisque $q_t\le s_t$, on a $0\le z_t\le Z_t$. L'identité $(1-c+c\beta)H=U+\beta R$ donne

$$
g_t\le J+z_t,\qquad
J=J_{\rm fixe}+8\,\frac{UR}{U+R}+12b.
$$

Ici $J_{\rm fixe}$ est la somme `K0v5 + LoP + MLo5` avec les paramètres de la phase V. La demi-coupure fournit quant à elle $g_t\le J-6b+z_t$ sous ses propres hypothèses.

## 3. Payer la concentration du reste

L'inégalité ponctuelle $z_t\le\sum_v z_v\le6nb$ utilise le signe des **restes**. Elle n'exige aucun signe sur les $g_t$. La définition de $B_0$ donne, pour $m\ge2$ et $x^\varepsilon\ge1$,

$$
B_0=2nmbx^\varepsilon,\qquad mB_0=2nm^2bx^\varepsilon\ge8nb\ge6nb.
$$

Au seul stade de l'estimation numérique, augmentons le coefficient $c_E$ d'une unité. L'expression [K0v5](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean#L25-L27) augmente d'exactement $mB_0$. Ni $U$ ni les autres termes de $J$ ne changent. Il faut vérifier $c_E+1\le K$ dans la fenêtre numérique. Dans [LossesSmallShares, lignes 213–231](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean#L213-L231), le choix de $K$ laisse cette place si les autres constantes sont non négatives.

On applique la borne numérique à ces coefficients modifiés, après avoir calculé $q_t$ et les restes avec les coefficients initiaux. L'exposant `CErr` ne dépend que de $e_{\rm Div}$ et $e_{\rm Loss}$. On obtient

$$
\forall t,\qquad
g_t\le J+mB_0\le x^{(e_{\rm Div}+e_{\rm Loss}+3)\varepsilon}\operatorname{ErrText}.
$$

Enfin, les identifications des deux ensembles d'indices et les bornes sur $B_0,N_c$ donnent la majoration sur la somme décalée utilisée dans [ChTop, lignes 37–72](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChTop.lean#L37-L72). Le calcul permet à tout le reste d'être concentré sur un seul translaté.

## 4. Contrôles et limites

**Code public.** [CyrilumiEcarts.lean](CyrilumiEcarts.lean) vérifie la concentration des restes, le calcul sur $mB_0$, le cas à demi-coupure `pointwise`, l'identité des deux expressions de l'écart et le passage au majorant explicite. Pour le cas à coupure complète, utiliser directement `each_of_pos_mean` et `spare_mB` avec $g_t\le J+z_t$. Les deux conditions sur la fenêtre et le calcul de rang ne sont pas prouvés par ce seul fichier.

**Essai sur le modèle de la phase V.** Sur la copie locale, les théorèmes `model_gap_each`, `model_full_each`, `physical_full_each` et `physical_of_number` ont été compilés. Le premier utilise la demi-coupure, les suivants la coupure complète. Le dernier reprend la borne de cadre historique. Les modules `CyrilumiPonctuel` et `CyrilumiRecentrage` ont été relus par `leanchecker`. Ils dépendent du dossier de travail de la phase V et de sources adaptées. Cette note et le code public ne constituent pas une archive autonome de cette expérience.

Le recentrage évite ici la comparaison entre mots de H3 et celle de H4(iii). Les deux contrôles individuels de H4, les conditions de rang, les estimations de divisibilité et les autres données de la phase V restent nécessaires. Seule la déduction depuis les hypothèses indiquées est établie. Il reste à raccorder et vérifier les entrées sur toutes les familles. L'emploi de la borne historique comme cas particulier ne prouve pas une économie arithmétique sur ces familles. Aucune conclusion globale sur l'hypothèse de Riemann n'est revendiquée.

## Reproduction du module public

Utiliser Lean 4.33.1 et les dépendances compilées de [Formalism.SizeWindowBrackets.SChain](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SizeWindowBrackets/SChain.lean) de la preuve longue. Placer le répertoire courant et les répertoires compilés dans `LEAN_PATH`. Les cinq contrôles d'axiomes affichent uniquement `propext`, `Classical.choice` et `Quot.sound`. La compilation et la relecture du module public ont réussi localement.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiEcarts.olean CyrilumiEcarts.lean
leanchecker --verbose CyrilumiEcarts
```
