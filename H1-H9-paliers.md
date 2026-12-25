# H1 et H9 — Des rangs aux moyennes par subdivision finie

**CYRILUMI · 25 décembre 2026 · Calcul vérifié dans Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Cette étape complète [la comparaison des rangs dans les deux sens](H1-H9-deux-sens.md) et [le calcul algébrique](CONTROLE-DEUX-SENS.md). Le nouveau théorème [`from_counts`](CyrilumiPaliers.lean) prend comme entrées trois comparaisons de rang à tout seuil. Il en déduit les trois comparaisons de sommes et les deux identités de moyenne qui figuraient parmi les hypothèses de `two_bounds`.

## 1. Conventions de comptage

Une liste $X$ contient des couples $(x,w)$ de pente et de poids. Dans l’application visée, on répète chaque pente selon son rang réel et on donne à chaque entrée le poids $1/d_0$ à la base, $1/d_1$ au second niveau. On peut aussi regrouper les pentes égales en additionnant leurs poids. Posons

$$
A_X(t)=\sum_{x\ge t}w,\quad D_X(t)=\sum_{x<t}w,\quad
E_X(t)=\sum w(x-t)_+,\quad F_X(t)=\sum w(t-x)_+ .
$$

Les deux premiers symboles désignent ici des **fractions du rang** lorsque les poids sont normalisés. Dans la [note initiale](H1-H9-deux-sens.md), ils désignaient des effectifs. Le facteur $k=d_1/d_0$ reste donc présent dans les comparaisons. Le code accepte des poids dans un corps ordonné et exige que chaque liste ait masse un. Pour la conclusion, seuls les poids de la base doivent être positifs ou nuls. Dans l’application géométrique les deux listes ont des poids positifs.

## 2. Le calcul à une extrémité

Soit $l\le r$ et supposons qu’aucune pente de $X$ ne soit strictement comprise entre $l$ et $r$. Alors

$$
E_X(l)-E_X(r)=(r-l)A_X(r),\qquad
F_X(r)-F_X(l)=(r-l)D_X(r).
$$

Une pente égale à $r$ donne le terme $w(r-l)$ dans la première différence et zéro dans la seconde. Une pente égale à $l$, si $l<r$, donne zéro dans la première et $w(r-l)$ dans la seconde. L’intervalle de longueur nulle ne contribue à aucune différence.

Le lemme `on_segment` prouve ces formules avec une translation des seuils. Le lemme `subdivision` découpe un intervalle à l’un des points intérieurs, puis applique la même règle sur les deux morceaux. Il fonctionne sur une liste quelconque de points, avec répétitions. Pour les deux profils, on réunit leurs listes de pentes translatées. Aux extrémités, `at_ends` annule l’excès au-dessus de toutes les valeurs et le déficit au-dessous de toutes les valeurs. On obtient ainsi `compare_gain` et `compare_defic` sans intégrale ni hypothèse de continuité.

## 3. Application aux deux niveaux

Soient $X,Y$ les deux listes, $\mu_X,\mu_Y$ leurs moyennes et $H,J$ les deux décalages respectifs $H_{01},H_{10}$. Les trois hypothèses de comptage, pour tout réel $t$, sont

$$
a A_X(t)\le k A_Y(t-H),\qquad
k D_Y(t-H)\le b D_X(t),\qquad
k A_Y(t+J)\le b A_X(t).
$$

Elles donnent, pour toute coupure $c$,

$$
a E_X(c)\le k E_Y(c-H),\qquad
k F_Y(c-H)\le b F_X(c),\qquad
k E_Y(c+J)\le b E_X(c).
$$

Le lemme `balance` donne l’identité $\mu_X=c+E_X(c)-F_X(c)$ à masse un, et de même pour $Y$ à $c-H$. En supposant

$$
k>0,\quad p\ge0,\quad 0\le\delta\le1/3,\quad
(1-\delta)p\le a\le k\le b\le(1+\delta)p,
$$

$$
Q\ge0,\quad c-\mu_X\le Q,\quad H\le4\Lambda,\quad
3\delta Q\le1,\quad 3\delta E_X(c)\le24\Lambda,
$$

`from_counts` applique [`two_bounds`](CyrilumiDeuxSens.lean) et conclut

$$
\boxed{-\mu_Y\le-\mu_X+1+28\Lambda,\qquad E_Y(c+J)\le2E_X(c).}
$$

Le second seuil est exactement $c+J$. Il faut encore justifier $J\le4\Lambda$ pour utiliser la décroissance de l’excès au seuil $c+4\Lambda$.

## 4. Reproduction et limites

Les deux modules utilisent uniquement Lean et son module `Init`. Placer les deux sources dans un même répertoire et inclure ce répertoire dans `LEAN_PATH`.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDeuxSens.olean CyrilumiDeuxSens.lean
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPaliers.olean CyrilumiPaliers.lean
leanchecker --verbose CyrilumiPaliers
```

La compilation puis la relecture du nouveau module ont réussi. Les dix contrôles d’axiomes affichent les mêmes trois axiomes usuels. Voici le relevé pour la conclusion.

```text
'Cyrilumi.Paliers.from_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 9.2 s
leanchecker.exe --verbose CyrilumiPaliers
replaying CyrilumiPaliers
Exit = 0 | 9.5 s
```

Le résultat s’applique à des listes finies. Il reste à formaliser les comparaisons des rangs des espaces de Harder–Narasimhan à partir de la représentation et à identifier ces rangs aux listes normalisées. Les hypothèses arithmétiques sur l’excès à la base, les constantes et les familles restent nécessaires. Cette vérification ne suffit pas à démontrer l’hypothèse de Riemann par CYRILUMI.
