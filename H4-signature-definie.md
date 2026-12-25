# H4 — S’arrêter à la première signature définie

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel**

Cyril Szymanski avec ChatGPT et Codex. Les espaces hermitiens, les facteurs arithmétiques et la formule du degré sont ceux de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Cette note compare deux jeux d’hypothèses pour la [borne de niveau](H4-H9-mesures.md). Les [extraits Lean et les contrôles](CONTROLE-H4-DEMI.md) accompagnent la démonstration.

## 1. Deux intervalles de rangs

Soit $D$ une donnée du modèle. Posons $p=k+m/2-1$ et $r=k+m-1$, avec $m$ pair et $m\ge2$. Sur le trajet choisi, la signature de rang $i$ est $(\min(i,p),i-p)$, où la soustraction du second terme est tronquée à zéro. Le départ est l’espace $Y_0$ de rang $r$.

On note $M_i$ la masse de référence au rang $i$, $V(W)>0$ le volume enregistré de $W$ et $R_i>0$ le facteur arithmétique `ratioH D i`. La comparaison cherchée est

$$
M_k\prod_{k<i\le r} R_i\ \le\ V(Y_0).
$$

| Rangs | Nombre de rangs | Condition suffisante |
|---|---:|---|
| $k<i\le p$ | $m/2-1$ | $M_i/M_{i-1}=R_i$ |
| $i=p$ | un rang de raccord | $M_p\le V(W)$ pour tout $W$ admissible de signature $(p,0)$ |
| $p<i\le r$ | $m/2$ | Pour tout $W$ admissible de signature $(p,i-p)$ il existe $Z$ admissible de signature $(p,i-p-1)$ tel que $V(Z)/V(W)\le R_i^{-1}$. |

La deuxième ligne porte sur le volume au rang de raccord, y compris si $p=k$. La première ligne porte seulement sur les masses. Les décomptes indiquent des rangs, **pas** le nombre d’espaces à tester. Par exemple, pour $m=6$, on demande deux identités de masses, la minoration au rang $k+2$ et trois rangs de comparaison pour les volumes. Au cas limite $m=2$, le premier produit est vide.

## 2. Démonstration

Sur le premier intervalle, la positivité de $R_i$ exclut un dénominateur nul dans l’identité du rapport. En multipliant les identités successives, on obtient

$$
M_k\prod_{k<i\le p}R_i=M_p.
$$

Au rang $p$, le membre droit est majoré par le volume de tout espace admissible de signature $(p,0)$. Pour $i>p$, il suffit de trouver un prédécesseur $Z$ de $W$ satisfaisant $V(Z)R_i\le V(W)$. Multiplier la borne au rang $i-1$ par le facteur positif $R_i$ donne la borne au rang $i$. Au rang $r$ on l’applique à $Y_0$.

La formalisation vérifie l’inversion du facteur dans la convention de volume de la source. Elle utilise ensuite l’identité de degré `DsigHC` et $(2/3)^f\le1$ pour déduire la condition agrégée à perte nulle. Avec l’hypothèse de taille des colonnes et $0<\varepsilon<1/52$, les deux bornes de niveau suivent pour la même famille. Le critère ci-dessus avec l’identité de degré est appelé `HalfInput`.

## 3. Comparaison avec les hypothèses précédentes

**Les conditions de mesure de la note précédente entraînent ce critère sans hypothèse supplémentaire de Siegel.** Pour l’établir, on descend d’abord depuis $Y_0$ en utilisant la formule complète de volumes. Cette descente fournit un espace de chaque rang utile. Pour $k<i\le p$, sa signature est $(i,0)$. On lui applique la formule du retrait d’une direction positive et on réécrit les deux volumes par leurs masses. Cela donne précisément $M_i/M_{i-1}=R_i$. Cette justification de la comparaison des critères emploie la formule complète. L’application du nouveau critère à des données qui vérifient déjà les rapports de masses peut s’en dispenser.

Dans l’autre sens, supposons qu’il existe au moins un enregistrement satisfaisant les hypothèses de mesure. Multiplier tous ses volumes par deux préserve les rapports et la minoration au rang $p$, mais rompt l’égalité avec la masse à ce rang. Il existe donc, sous cette supposition, un enregistrement brut qui vérifie le nouveau critère et ne vérifie pas l’ancien.

**Cette séparation ne prouve aucun gain strict sur les familles arithmétiques réalisées.** Quand les volumes initiaux sont les mesures de domaines fondamentaux avec la normalisation `VolTie`, leur double ne satisfait plus cette normalisation. Au contraire, si elle est fixée et si les deux théorèmes de mesure sont fournis, les deux critères sont équivalents. Le critère réduit précise ce qu’il suffit de contrôler sur les espaces effectivement nécessaires.

## 4. Ce qui reste à établir

Dans la [variante directe](H4-H9-mesures.md), on peut remplacer, à chaque point de la famille, `MeasuredPoint` par `HalfInput`. Toutes les autres obligations subsistent, y compris les conditions de représentation, de pente et de division. L’existence d’une famille satisfaisant ces exigences simultanément reste à démontrer. **La démonstration de l’hypothèse de Riemann par cette voie reste incomplète.**
