# H9 — Compter les tests par leur gain de rang

**CYRILUMI · 25 décembre 2026 · Condition suffisante au niveau de base**

Projet de Cyril Szymanski. Recherche, rédaction et formalisation réalisées avec ChatGPT et Codex. L’objectif est de borner le coût $E$ du [critère commun H1 et H9](H1-H9-critere.md). Cette note établit un critère et ne prétend pas avoir vérifié ses hypothèses numériques sur toute la famille arithmétique.

## Une famille de tests qui sépare les directions

Sur un corps de nombres totalement complexe $K$, soit $A$ un réseau hermitien de rang $r>0$ sur $K$, de rang réel $d=[K:\mathbb Q]r$. Ses pentes normalisées sont $x_1,\ldots,x_d$. Pour chaque test $j$, on a une carte linéaire $f_j$ qui envoie $A$ dans un réseau $M_j$, et une forme linéaire $z_j$ sur l’espace du but. On suppose que les formes $z_j f_j$ séparent les vecteurs de l’espace engendré par $A$ et que

$$
\mu_{\max}(M_j)+\operatorname{ht}(f_j)\le p_j.
$$

La hauteur est celle de la carte entière. Aucune borne métrique sur la forme $z_j$ n’est requise. Plusieurs tests peuvent provenir du même bloc.

Pour tout seuil $B$,

$$
\boxed{E_A(B)=\frac{1}{d}\sum_k(x_k-B)_+
\le \frac{1}{r}\sum_j(p_j-B)_+.}
$$

Le dénominateur à droite est le rang sur $K$, et non le nombre de tests.

**Preuve.** Fixons $s$ réel. Soit $P$ le cran de Harder–Narasimhan de $A$ au seuil normalisé $s$. Si $f_j(P)$ est non nul, l’inégalité de pente minimale donne $s\le\mu_{\min}(P)\le\mu_{\max}(M_j)+\operatorname{ht}(f_j)\le p_j$. Les tests avec $p_j<s$ s’annulent donc sur $P$. Les autres forment une application injective de l’espace engendré par $P$ dans une puissance de $K$. Il en résulte

$$
\#\{k:x_k\ge s\}\le [K:\mathbb Q]\cdot\#\{j:p_j\ge s\}.
$$

L’intégration pour $s>B$ conclut, comme dans la [note sur les images](H9-images.md). Le raisonnement utilise l’inégalité de pente pour l’image non nulle d’une carte. Il ne faut pas supposer que chaque projection est injective.

## Garder uniquement les directions nouvelles

Soit maintenant une famille de cartes par blocs $f_i$ conjointement injectives, avec une borne $p_i$ par bloc. Ordonnons les blocs par coût croissant. Soit $r_i$ le rang sur $K$ de la carte réunissant les $i$ premiers blocs. On pose $r_0=0$ et le dernier rang vaut $r$.

À chaque étape, compléter la famille indépendante de formes déjà retenues avec des coordonnées du nouveau bloc jusqu’à obtenir une base de l’espace des formes disponibles. C’est possible parce que le rang d’une application est la dimension de l’image de sa transposée. On ajoute exactement $r_i-r_{i-1}$ formes. À la fin elles séparent tout l’espace. La proposition donne alors

$$
E_A(B)\le E_*=\frac{1}{r}\sum_i(r_i-r_{i-1})(p_i-B)_+ .
$$

Le choix d’un ordre à coût égal ne change pas la somme. Un bloc redondant n’ajoute aucun coût. Pour la variante renforcée du critère commun, il suffit donc de démontrer $E_*\le3b$ et $3\delta E_*\le22\Lambda$, sous ses autres hypothèses.

**Exemple.** Pour $r=100$, si des tests de coût au plus $B$ donnent déjà le rang 99, et si un dernier bloc de coût $B+80$ complète le rang, on obtient $E_*\le0{,}8$. Ce calcul illustre le critère. Il ne mesure pas les rangs réels des données de la preuve.

## Où l’appliquer dans la version longue

Dans [GridTestLatticeLargestSlopeBound](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Definitions/Divisors/GridTestLatticeLargestSlopeBound.lean#L80-L118), les indices de test sont des couples et le réseau de test est défini à partir d’une somme de blocs. Dans [ArchimedeanSumSizeBoundLargeDataFromFactors](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSumSizeBoundLargeDataFromFactors.lean#L632-L702), le couplage est estimé par bloc avant que les termes soient additionnés.

On voudrait prendre les projections de la matrice $\Psi$ sur ces blocs. Pour des projections qui préservent le réseau auxiliaire, on peut viser la même cible corrigée par l’idéal des dénominateurs. En métrique initiale, le coût candidat conserve alors la pente maximale du **réseau auxiliaire**, le terme fini $2\sum_w\ell_w a_w$ et la hauteur de la projection composée avec $\Psi$. Voir [la correction de dénominateurs](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/ExponentGrids/ExponentGridsProofs/FrameHeightOfDualSlope.lean#L405-L434) et [l’inclusion de l’image](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/FunctionalLowerBoundOfConditionsNumeric.lean#L968-L989).

**Limite.** Une seule enveloppe $p_i=P$ pour tous les blocs donne exactement $E_*=(P-B)_+$. Pour exploiter le gain de rang, il reste à établir les bornes individuelles et les rangs cumulés, avec les bons dénominateurs et la même normalisation. Cette note ne supprime pas les hypothèses relatives au réseau auxiliaire.

## Contrôle formel

[CyrilumiTests.lean](CyrilumiTests.lean) vérifie la majoration de rang, le comptage et la borne de degré avec les formes séparantes déjà fournies. Les cibles sont des sous-réseaux d’un même espace hermitien. La sélection des formes par rang cumulé est l’argument d’algèbre linéaire ci-dessus. L’instanciation arithmétique avec les projections reste à faire.

Compiler au préalable les modules de la [note sur les images](H9-images.md) sous Lean 4.33.1 et conserver le répertoire courant dans `LEAN_PATH`.

```console
lean -j 2 -DmaxHeartbeats=4000000 -o CyrilumiTests.olean CyrilumiTests.lean
leanchecker --verbose CyrilumiTests
```

Pour le cadre classique des filtrations, voir [Huayi Chen, proposition 2.2.4](https://www.cmls.polytechnique.fr/perso/chen/polygone.pdf#page=39). Aucune priorité n’est revendiquée pour la comparaison des pentes ni pour le choix d’une base par coûts croissants.
