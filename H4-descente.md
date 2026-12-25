# H4 — Une minoration globale avec pertes compensées

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel**

Cyril Szymanski avec ChatGPT et Codex. L’argument reprend les définitions de la [preuve longue d’Alpöge et Claude](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522) et sa [minoration de Vandermonde](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LogVandermondeBounds/LogRatioLowerBound.lean#L26-L45). Il précise quelles données suffisent à la [réduction de CYRILUMI](REDUCTION-CONDITIONNELLE.md). L’originalité éventuelle de cette adaptation par rapport à l’ensemble de la littérature reste à évaluer.

## 1. La nouvelle condition

La [note sur les masses](H4-masses.md) utilise les identités de rapports aux rangs $k+1,\ldots,r$ puis une minoration de volume au rang $r$. On peut s’affranchir de ces identités si l’on établit directement une inégalité sur le volume total.

Posons $r=k-1+m$, $a_k$ la masse définie au rang $k$, $R_i$ le facteur de transition explicite de la note précédente, $L=x^\varepsilon$ et

$$
A=a_k\prod_{i=k+1}^{r}R_i,\qquad
N=fk,\qquad E=L+\frac{m^2 L}{k}.
$$

Le scalaire $A$ est un produit de référence. Aucune égalité avec la masse arithmétique au rang $r$ n’est requise. Avec $I_\sigma$ l’indice des lignes et $D_\star$ le volume total pondéré, la nouvelle condition est

$$
A I_\sigma \left(\frac{2}{3}\right)^f\prod_\rho\dim V(\lambda_\rho)
\ \le\ D_\star \exp(N B E).
$$

Pour chaque famille, **une même constante réelle $B$ et un même seuil $x_0$** doivent convenir pour tout $x\ge x_0$ et tout indice réalisé. L’inégalité ne dépend pas du choix d’un mot. Une constante choisie après avoir vu $x$ serait insuffisante. Les deux conditions précédentes impliquent cette inégalité avec $B=0$ lorsque $v>0$, comme le vérifie `aggregate_of_band`.

## 2. Pourquoi cette marge est admissible

Pour un mot $u$, la famille identifie $d_\star(u)>0$ au produit de $a_k$, de l’indice des colonnes et des dimensions des colonnes. Si $a_k=0$, ce produit serait nul. La non-négativité de la masse donne donc $a_k>0$. Cette preuve est locale au mot utilisé. Si l’ensemble des mots est vide, la minoration par mot est vide elle aussi.

La minoration de Vandermonde prend comme arguments deux réels strictement positifs reliés par une identité de produit. On lui fournit $a_k$ et $A$. La relation de produit résulte alors de la définition de $A$. On conserve intégralement les facteurs d’Euler, les estimations d’indices et les hypothèses sur les paramètres locaux.

On lui fournit également $D_\star\exp(NBE)$ comme numérateur. Les identifications de la famille garantissent la positivité des deux volumes utilisés dans le logarithme. Ainsi

$$
\frac1N\log\frac{D_\star\exp(NBE)}{d_\star(u)}
=\frac1N\log\frac{D_\star}{d_\star(u)}+BE.
$$

La minoration attendue retranche déjà $CE$ au terme principal. Il suffit de remplacer $C$ par $C+B$. L’ordre de l’erreur reste le même. La constante n’est pas nécessairement meilleure.

## 3. Une condition suffisante par descente

La signature de départ est $(p,q)=(k+m/2-1,m/2)$. Au rang $i$ retenons la signature

$$
\left(\min(i,p),\ i-\min(i,p)\right).
$$

En descendant de $r$ à $k$, on enlève d’abord les $q$ directions négatives puis $p-k$ directions positives. Il y a $m-1$ étapes. Notons $V(Y)$ le volume d’un espace admissible et $Y_0$ l’espace initial au rang $r$. Considérons les conditions suivantes.

1. Au rang $k$, tout espace hermitien du modèle dont la signature est $(k,0)$ à chaque plongement satisfait $a_k\le V(Y)\exp(b)$.
2. Pour chaque $k<i\le r$ et tout espace $Y$ de la signature retenue à chaque plongement, il existe au rang précédent un espace admissible $Z$ de la signature retenue tel que
   $$
   V(Z)R_i\le V(Y)\exp(e_i).
   $$
3. Pour les degrés réalisés $d_\sigma(\rho)$, on a
   $$
   \left(\frac23\right)^f\prod_\rho\dim V(\lambda_\rho)
   \le \left(\prod_\rho d_\sigma(\rho)\right)\exp(t).
   $$
4. Les erreurs, éventuellement négatives, satisfont
   $$
   b+\sum_{i=k+1}^r e_i+t\le NBE.
   $$

La descente donne $A\le V(Y_0)\exp(b+\sum e_i)$. En multipliant par l’indice et en utilisant la condition sur les degrés, on retrouve la minoration globale puisque $D_\star=V(Y_0) I_\sigma\prod_\rho d_\sigma(\rho)$.

Ainsi deux erreurs locales $+\log 2$ et $-\log 2$ s’annulent dans la somme, même si la première comparaison ne satisfait pas la borne sans perte. C’est une illustration algébrique. Il reste à trouver un tel contrôle dans les familles arithmétiques.


La [conclusion 2 de la preuve longue](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/StandardLattice.lean#L265-L273) implique la deuxième condition avec toutes les erreurs $e_i$ nulles. En effet, au rang $i>p$ on demande un retrait négatif, puis au rang $i\le p$ un retrait positif. Le rang vaut la somme des deux composantes de la signature et $i\ge k+1\ge3$. Les deux choix sont donc licites lorsqu’on les utilise. Les volumes sont strictement positifs, ce qui permet de multiplier l’égalité de rapports par le dénominateur.

Cette implication donne un moyen de produire les étapes exactes si la conclusion 2 est disponible. La descente admet également des étapes approchées et ne demande ni plongement explicite ni identité de rapport.

## 4. Périmètre des vérifications

| Résultat Lean | Ce qui est établi |
|---|---|
| `aggregate_of_band` | L’ancienne paire de conditions implique la minoration globale à perte nulle, pour $v>0$. |
| `massK_word` | La positivité initiale se déduit du mot et de l’identification de son volume. |
| `lower_from_aggregate` | Sous les conditions de taille et les identifications, on retrouve la minoration par mot avec $C+B$. |
| `rh_of_aggregate` | Le champ `aggregate` remplace le champ `mass` de la réduction précédente. |
| `oneStep_of_second` | La conclusion 2 donne l’existence d’un prédécesseur avec perte nulle à chaque étape requise. |
| `aggregate_via_route` | Les quatre conditions de la section 3 donnent l’inégalité de la section 1 pour $v>0$. |
| `rh_of_route` | Le champ `path` fournit ces quatre conditions avec une constante $B$ et un seuil communs à chaque famille. |

Dans les deux réductions, les quinze autres champs, le contexte de la classe, l’existence des choix et les hypothèses numériques restent exigés. La preuve de la minoration globale, ou d’un jeu suffisant de comparaisons de volumes et de degrés pour les familles visées, reste à fournir. Le contrôle ne montre pas que l’une des voies est strictement plus faible dans les modèles arithmétiques effectivement réalisés.

## 5. Fichiers et reproduction

Le module [CyrilumiDescente.lean](CyrilumiDescente.lean) vérifie séparément la descente abstraite, la combinaison des erreurs et le décalage du logarithme. Dans un environnement Lean 4.33.1 avec Mathlib, exécuter

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDescente.olean CyrilumiDescente.lean
leanchecker --verbose CyrilumiDescente
```

[CyrilumiGeometrie.lean](CyrilumiGeometrie.lean) contient le passage aux espaces hermitiens et aux familles. Il requiert également le module de travail `Agregat`, qui adapte le [calcul de la preuve longue](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/ThickPlacesCorollaryOfAnyTranslate.lean#L1968-L2007) sur les modules locaux de CYRILUMI.

[AuditAgregat.lean](AuditAgregat.lean) et [AuditRoute.lean](AuditRoute.lean) suivent les dépendances des deux théorèmes. Le [journal](CONTROLE-DESCENTE.md) détaille les noms rencontrés. Le parcours des preuves concerne respectivement 27 et 29 modules. Le second parcours inclut aussi les types et les modules chargés sous les préfixes `Formalism`, `Development` et `ReciprocityTheory`. Les noms `MassBand` et `DstarLow` n’apparaissent dans aucun des deux parcours élargis. La vérification de `rh_of_route` passe par les deux lemmes publics `descend` et `combine`. Le lemme de compatibilité `oneStep_of_second` est contrôlé à part.

Les modules de preuve ajoutés ont été compilés et relus par `leanchecker`. Les deux théorèmes conditionnels ont pour axiomes répertoriés `propext`, `Classical.choice` et `Quot.sound`. L’exécution des audits nécessite les modules locaux de travail. Cette vérification repose sur les dépendances chargées et ne constitue pas un contrôle indépendant de la preuve longue ou une démonstration inconditionnelle de l’hypothèse de Riemann.
