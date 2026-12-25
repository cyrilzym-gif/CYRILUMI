# H9 — Retrouver la borne de base à partir de la grille

**CYRILUMI · 25 décembre 2026 · Note de recherche**

Projet de Cyril Szymanski. Calculs, code Lean et rédaction réalisés avec ChatGPT et Codex. L'argument s'appuie sur la preuve longue d'Alpöge et Claude, version `ab0b7522`. Il vérifie une étape de H9 et laisse ouverte la validation de la chaîne CYRILUMI complète.

**Résultat.** Avec la matrice injective et les majorants arithmétiques de la construction initiale, le degré positif à la base s'annule au seuil $H-m_\kappa$. Le signe moins et le facteur deux attaché aux dénominateurs sont essentiels. La preuve par tests n'utilise aucune borne préalable sur la pente maximale du réseau de lignes. Elle conserve une borne de pente maximale sur le réseau auxiliaire.

## 1. Quel seuil mesure-t-on ?

Soient $K$ le corps de nombres totalement complexe, $A$ le réseau de base de cadre $X$, $d_A$ son rang réel et $g$ la constante de normalisation. Si $\lambda_j$ sont ses pentes réelles, posons

$$
P_X(T)=\sum_{j=1}^{d_A}(2\lambda_j+g-T)_+,\qquad
E_X(T)=P_X(T)/d_A\quad(d_A>0).
$$

Le terme $P_X$ est `positiveTotal` dans [CyrilumiAires.lean](CyrilumiAires.lean). Par rapport à la [note sur le critère commun](H1-H9-critere.md), le total est multiplié par $[K:\mathbb Q]$ et le rang aussi. La moyenne est inchangée.

Pour $\kappa_v>0$, posons $X_v^\circ=\sqrt{\kappa_v}X_v$ et $m_\kappa=\operatorname{moy}_v\log\kappa_v$. Dans [la convention de la source](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/QuotientMetricDivisors/PassageScaleFree.lean#L135-L137), il s'agit de `scaleFrame` appliqué à $\kappa^{-1}$. La métrique redimensionnée décale les pentes réelles de $m_\kappa/2$ dans cette convention de cadre.

Au cran de seuil normalisé $s$, le nombre de pentes de $X^\circ$ au moins égales à $s$ est celui des pentes de $X$ au moins égales à $s-m_\kappa$. C'est `kappa_count`, par `Formalism.HN.twist`. L'intégration donne en particulier

$$
P_X(H-m_\kappa)\le P_{X^\circ}(H).
$$

L'identité des comptages permettrait aussi l'égalité. Le code n'utilise que cette direction.

## 2. Grille et dénominateurs

On garde les hypothèses initiales fournissant les données suivantes.

- Un réseau auxiliaire $M$ de cadre $Y$, de type fini, non nul, tel que $\mu_{\max}(M)\le\mathrm{EMM}$.
- Une matrice injective $\Psi$, un ensemble fini de places $T$ et des exposants $a_w=v_w(\prod_{ij}r_{ij}(w))+d_F(w)$. On a $\Psi(A)\subseteq M'=I M$ avec $I=\prod_{w\in T}\mathfrak p_w^{-a_w}$.
- Le coût archimédien $\operatorname{ht}_{X^\circ,Y}(\Psi)\le\mathrm{bIP}$. La somme pondérée $A_f=\sum_{w\in T}\ell_w a_w$ se décompose en un terme de grille au plus $G_{\rm gr}$ et un terme au plus $\mathrm{bFP}/2$, où $\ell_w=\log N\mathfrak p_w/[K:\mathbb Q]$.

La formule de changement d'idéal donne $\mu_{\max}(M')=\mu_{\max}(M)+2A_f$. En effet, $\log N I=-[K:\mathbb Q]A_f$ et le changement de pente vaut $-2\log N I/[K:\mathbb Q]$. On obtient

$$
\mu_{\max}(M')+\operatorname{ht}_{X^\circ,Y}(\Psi)
\le \mathrm{EMM}+\mathrm{bIP}+2(G_{\rm gr}+\mathrm{bFP}/2)
\le H,\qquad H=x^{C_H}b.
$$

La dernière inégalité reprend `size_le` avec l'exposant de l'étape considérée. Dans l'assemblage, l'exposant intérieur et l'exposant final peuvent différer.

## 3. Application des tests

Dans le [lemme des tests](H9-tests.md), pour chaque coordonnée $j$ d'une base du but, prendre $f_j=\Psi$, $z_j$ la forme coordonnée et $p_j=H$. Toutes les coordonnées nulles impliquent $\Psi x=0$, donc $x=0$. Les hypothèses de coût sont réunies. Ainsi

$$
0\le P_X(H-m_\kappa)\le [K:\mathbb Q]\sum_j(p_j-H)_+=0.
$$

Plus généralement, `base_via_tests` autorise des applications, réseaux et majorants $p_j$ différents. Pour un excès moyen au plus $\alpha$, il suffit que la somme des $(p_j-H)_+$ soit au plus $\alpha\,\operatorname{rang}_K A$. L'annulation dans le cas uniforme reste équivalente à une borne sur toutes les pentes. Elle ne fournit pas un exemple arithmétique qui exploite des dépassements non nuls.

## 4. Ce qui a été vérifié

[CyrilumiBase.lean](CyrilumiBase.lean) vérifie la normalisation, l'implication scalaire `grid_bound`, le passage par tests, puis le cas uniforme `base_zero`. Les estimations sur $M'$, les inclusions, l'injectivité, les prix et les majorations de la grille sont des hypothèses des lemmes Lean. Les correspondances avec les lignes de la preuve longue ci-dessous sont une lecture mathématique. L'instanciation dans toute la famille n'a pas été compilée.

| Entrée | Emplacement dans la preuve longue |
|---|---|
| Paramètres, positivité, injectivité, inclusion locale puis globale et coût archimédien | [FunctionalLowerBoundOfConditionsNumeric, 940–997](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/FunctionalLowerBoundOfConditionsNumeric.lean#L940-L997) |
| Deux parts de la somme des valuations | [Calcul sur les places finies, 998–1029](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/FunctionalLowerBoundOfConditionsNumeric.lean#L998-L1029) et [GridSquaresIndexEstimate, 272–287](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/GridSquaresIndexEstimate.lean#L272-L287) |
| Changement d'idéal et norme | [FrameHeightOfDualSlope, 405–434](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/FrameHeightOfDualSlope.lean#L405-L434), en utilisant les lignes 407–409 et 423–433 pour la correction |
| Budget de la grille | [size_le, 421–426](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/FunctionalLowerBoundOfConditionsNumeric.lean#L421-L426) |
| Convention de cadre | [KappaNormalise, 386–405](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/QuotientMetricDivisors/HermitianTwistDivisors/KappaNormalise.lean#L386-L405) |

Le calcul repart des données qui précèdent la conclusion `S.FUN N`. Plusieurs structures d'assemblage de la source contiennent déjà `fun0`, en particulier [IndefExtraR](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/PairingConditionOfInverseMatrixIdentity.lean#L239-L248). Les réutiliser telles quelles ferait rentrer l'hypothèse ancienne. Il reste à séparer ces structures pour une substitution globale.

## Reproduction

Utiliser Lean 4.33.1 et les dépendances indiquées dans le [guide](RECHERCHE-2026-12-25.md), avec `CyrilumiTests` déjà compilé. Sur la copie de travail, la compilation et la relecture du module par `leanchecker` ont réussi. Les cinq contrôles d'axiomes affichent uniquement `propext`, `Classical.choice` et `Quot.sound`.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiBase.olean CyrilumiBase.lean
leanchecker --verbose CyrilumiBase
```

Suite · [Fenêtre de seuil pour H1 et H9](H1-H9-fenetre.md).
