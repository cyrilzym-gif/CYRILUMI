# H1 et le transfert des moyennes entre deux niveaux

**Cyril Szymanski · CYRILUMI · 25 décembre 2026**

Étude conditionnelle avec assistance IA pour la recherche dans les sources, la rédaction et la formalisation sous Lean 4.33.1.

## Résultat

Pour transférer une moyenne de degrés entre deux niveaux, il suffit, dans le calcul scalaire étudié ici, de maîtriser la **moyenne des écarts positifs** des composantes. Un plafond commun sur leurs pentes implique ce contrôle. La réciproque échoue déjà avec deux composantes.

Le fichier [CyrilumiTransfert.lean](CyrilumiTransfert.lean) contient le calcul sur un corps totalement ordonné, pour une liste finie, avec le seul import `Init`. Le lien avec les réseaux arithmétiques suppose les comparaisons de degrés indiquées ci-dessous. La note ne démontre ni H1 dans son ensemble, ni l’hypothèse de Riemann.

## Données

Pour chaque composante $s$, notons $r_s\ge 0$ son rang, $d_s$ son degré et $w_s$ son multiplicateur normalisé. Au changement de niveau, on a en vue $w_s=n_s/\bar n$, avec $\bar n>0$. On suppose

$$
 R=\sum_s r_s>0,\qquad 0\le\delta\le\frac13,\qquad
 1-\delta\le w_s\le 1+\delta .
$$

Alors $S=\sum_s w_s r_s\ge (1-\delta)R>0$. On pose

$$
 m=\frac{\sum_s d_s}{R},\qquad n=\frac{\sum_s w_s d_s}{S},
 \qquad y_+=\max(y,0),
$$
$$
 V_0=\frac{\sum_s(d_s-mr_s)_+}{R},\qquad
 V_1=\frac{\sum_s w_s(d_s-nr_s)_+}{S}.
$$

Le symbole $n$ désigne la moyenne pondérée. Les $n_s$ sont les multiplicateurs de rang avant normalisation. Le paramètre $\delta$ mesure leur variation relative, indépendamment du défaut de projection intervenant dans l’inégalité de pentes.

## Calcul dans les deux sens

Pour $i=0,1$, on obtient

$$
 (1-\delta)|m-n|\le 2\delta V_i,\qquad
 |m-n|\le 3\delta V_i.
$$

En effet, les $x_s=d_s-mr_s$ ont une somme nulle. Par conséquent,

$$
 S|n-m|=\left|\sum_s(w_s-1)x_s\right|
 \le\delta\sum_s|x_s|=2\delta R V_0.
$$

La division par $S$ donne la première estimation. L’inégalité $2/(1-\delta)\le3$ donne la seconde. Pour voir apparaître $V_1$, on part des poids $w_s$ et on les multiplie par $(1-\delta^2)/w_s$. Ces nouveaux multiplicateurs appartiennent encore à $[1-\delta,1+\delta]$. Les poids résultants sont constants et donnent la moyenne initiale $m$.

Le théorème `change_weights` traite les deux signes sans division. Les spécialisations `direct` et `inverse` retiennent le sens $m-n$ utilisé ci-dessous. Elles acceptent une borne supérieure $V$ de l’écart correspondant.

Si $d_s\le B r_s$ et $m\le B$, alors $(d_s-mr_s)_+\le (B-m)r_s$. Le lemme `of_ceiling` donne ainsi $V_0\le B-m$.

## Conséquence conditionnelle pour H1

On note $\mu_0,\mu_1$ les pentes des réseaux de lignes aux deux niveaux, avant dualisation, et $L=\log G\ge 0$, où $G$ est l’ordre du groupe fini du changement de niveau. Les deux entrées à justifier sont

$$
 \mu_0\le m+3L,\qquad n\le\mu_1+\frac{19}{2}L.
$$

Dans la présentation historique, la première vient des coûts $2L$ et $L$ pour la somme de composantes puis la comparaison des réseaux. La seconde vient des coûts $17L/2$ et $L$. Sous ces deux hypothèses, `direct_H1` donne

$$
 -\mu_1\le-\mu_0+3\delta V_0+\frac{25}{2}L.
$$

Ainsi, pour réserver une unité au terme variable du transfert, il suffit que $3\delta V_0\le 1$. La majoration individuelle utilisée dans le calcul historique donne $B=HH_0+L$, donc $V_0\le HH_0+4L-\mu_0$. On retrouve alors son coût.

On peut aussi employer $V_1$. Si une estimation séparée fournit $V_1\le W+21L/2$, le théorème `inverse_H1` donne

$$
 -\mu_1\le-\mu_0+3\delta W+23L
$$

car $3\delta\le1$. L’identification éventuelle de $W$ à un écart de pentes du réseau cible demande une preuve supplémentaire. En particulier, ces calculs ne permettent pas de supprimer les hypothèses relatives aux dénominateurs. Pour éviter une dépendance circulaire, toute estimation de $W$ utilisée pour obtenir H1 doit être indépendante de H1.

## Séparation en arithmétique exacte

Prenons $\delta=1/10$, $\bar n=10$ et les deux composantes suivantes.

| Composante | Rang | Degré | Multiplicateur $n_s$ | Poids $w_s$ | Pente |
|---|---:|---:|---:|---:|---:|
| 1 | 1 | 99 | 9 | $9/10$ | 99 |
| 2 | 99 | −99 | 11 | $11/10$ | −1 |

Les poids sont les deux extrémités de l’intervalle permis. Les rangs sont positifs. Les masses sont $R=100$ et $S=549/5$. On calcule

$$
 m=0,\quad n=-11/61,\quad V_0=99/100,\quad V_1=3025/3721.
$$
$$
 \frac{11}{61}
 \le 3\delta V_1=\frac{1815}{7442}
 \le 3\delta V_0=\frac{297}{1000}
 <1<\frac{297}{10}=3\delta(99-m).
$$

Le plus petit plafond individuel $B$ vaut 99. Le critère $3\delta(B-m)\le1$ échoue alors que chacun des deux critères moyens est satisfait. Le théorème `separation` vérifie les valeurs et la chaîne de comparaison sur les rationnels par réduction dans le noyau Lean. Cet exemple porte sur les hypothèses scalaires et ne prétend pas réaliser les deux composantes par des formes automorphes.

## Sources et vérification

Le [dépôt de conservation de la preuve initiale](https://github.com/homeowmorphism/riemann-hypothesis-original) reproduit l’archive du 20 novembre 2026. La comparaison vise les fichiers suivants, sous `src/Formalism/`.

- `BranchSandwichDivisors/BranchIsometryProofs/TransferMean.lean`, lignes 19 à 64. La démonstration de `meanTransferBound` emploie la borne individuelle sur les degrés.
- `BranchSandwichDivisors/StatementL.lean`, lignes 182 à 211. Les énoncés `LevelCompare` et `PassageLat` fixent les erreurs de niveau.
- `LocalToGlobal/GlobalTheory/DivPassageP.lean`, lignes 163 à 228, et `LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean`, lignes 211 à 245. La comparaison des moyennes intervient dans la majoration de la pente duale.
- Le nom H1 renvoie au [guide de la preuve initiale, partie III, section 11](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf).

Pour reproduire le contrôle, utiliser la distribution officielle de Lean 4.33.1 depuis le dossier contenant le module. Ajouter le répertoire courant à `LEAN_PATH`.

```console
lean -DmaxHeartbeats=4000000 -o CyrilumiTransfert.olean CyrilumiTransfert.lean
leanchecker --verbose CyrilumiTransfert
```

Les deux calculs de moyenne sont élémentaires. Le présent travail explicite leur emploi à cette étape du transfert et ne revendique aucune priorité générale.
