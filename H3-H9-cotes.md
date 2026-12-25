# H3 et H9 — Le coût des places dans la division à seuil fixe

**CYRILUMI · 25 décembre 2026 · Réduction conditionnelle**

Cyril Szymanski avec ChatGPT et Codex. Les théorèmes de géométrie des nombres et les données de départ proviennent de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522).

La [version courte](H1-H9-marge.md) laissait une cinquième hypothèse générale, `BoundsMu`. Cette version la fournit par le théorème [slope_bounds](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/DivisorInequality/DivisorInequalityProofs/BaseLevelBoundsWithCovolumeHolds.lean). La preuve de ce théorème appartient à la formalisation de référence. Les données propres à chaque point de la famille restent à construire.

## 1. Deux utilisations des cinq théorèmes

Le [lemme side_five](CyrilumiCinq.lean) donne les deux inégalités de la note précédente à partir des hypothèses locales, de la réserve et de la règle de division. Les cinq théorèmes de référence y sont appliqués directement.

Le [calcul sur les côtés](CyrilumiCotes.lean) emploie les mêmes cinq résultats avec un autre choix de données. Le but est de calculer une seule borne avant de choisir un mot. On fixe le côté de base $P$, sa dimension $d>0$, les bases locales $e$, un ensemble fini $S$ contenant les places tordues $T_w$ et le support des valuations du déterminant de Gram. Écrivons $v_y(G_e)$ pour la valuation à la place $y$ du déterminant correspondant au type de cette place et $j_y(k)$ pour la quantité locale `jw` de la composante $k$. On choisit

$$
g_y=\frac{v_y(G_e)}{d},\qquad
\eta_{y,k}=j_y(k)-r_y\,J_0(\mu_y,y,k)\,d .
$$

Ici $r_y$ est l’indice de ramification. Les deux inégalités locales de `IndefSide.boundsMu` sont alors des égalités, même si les résidus sont négatifs. Avec $\ell_y$ le poids logarithmique et $p_y$ le nombre premier sous la place, posons $q_y=p_y/\sqrt{r_y}$ conformément à `ellw`. On utilise

$$
L_G=\sum_{y\in S}\ell_y g_y,\qquad
E_{2,k}=\sum_{y\in T_w}\frac{\ell_y\eta_{y,k}}{d},\qquad
E_3=\sum_{y\in S}\ell_y \frac{2}{q_y^2}.
$$

Le plafond commun est

$$
B=\kappa+\sum_k l_{3,k}
+2\sum_k\sum_{y\in T_w}\ell_y r_y F_0(y,k)
+L_G+\sum_k(E_{1,k}+E_{2,k})+E_3 .
$$

À la différence du $B$ de la note précédente, celui-ci inclut $\kappa$. Le lemme `BasePlaces.dual_le` établit $\mu_A\le B$ où $\mu_A$ est la pente moyenne du dual. Il ne faut donc plus proposer un majorant pour chacun des termes locaux. Il reste à majorer leur somme dans le budget de chaque mot.

## 2. Le passage à un seuil indépendant du mot

On garde les hypothèses de représentation de la [note sur la marge](H1-H9-marge.md). Le seuil de base est $t=x^A b-\kappa$. Pour le plafond $B$ ci-dessus, on prend

$$
Q=\max(1,t+B+28\Lambda).
$$

C’est le plus petit réel qui satisfait les deux contraintes numériques $Q\ge1$ et $Q\ge t+B+28\Lambda$. La comparaison des multiplicités doit encore donner $3\delta Q\le1$. Le passage utilise $E_A(t)\le24\Lambda$ sur le réseau de base et

$$
B+1+28\Lambda\le L_u\qquad\text{pour chaque mot }u.
$$

Le lemme `grid_of_total` donne un critère suffisant pour la première de ces bornes à partir de la somme de la pente maximale de la cible auxiliaire et de la hauteur de l’injection. Le lemme `limit_from_places` donne un critère suffisant pour la seconde à partir de la règle de division, des identifications et des estimations numériques.

La définition `SidePoint` réunit ces bornes et les données de passage en un point. Elle demande aussi les six clauses de `SixPieces`, à savoir l’application dans le dual, l’annulation au-dessus du seuil, l’identité de Bessel, le caractère plein du réseau de lignes, la borne de hauteur des applications et la borne d’erreur locale.

Pour des constantes $A,C$ fixées, supposons `SidePoint` pour tout $x$ assez grand et tout indice de la famille en $x$. Avec la [condition sur les exposants](H3-H9-portee.md)

$$
C_H\ge\max\big(A,9(\max(C_t,5)+3)+1\big)+1,
$$

le théorème `fixed_of_sides` établit `FixedDivision`. Hors de la fenêtre on a la division ordinaire. Dans la fenêtre, le coût de quotient au seuil commun est inclus dans la même borne pour chaque mot. Le code rend explicite le passage de la constante $A$ à $C_H$. L’existence d’une famille pour laquelle ces constantes et les conditions de niveau sont compatibles reste ouverte dans ce travail.

## 3. Ce que le contrôle établit

Le [parcours des dépendances](AuditCotes.lean) vérifie séparément `fixed_of_sides` et `side_five`. Dans le périmètre examiné, les deux preuves utilisent les cinq théorèmes de référence. Ni la clause de pente maximale `IndefExtra.fun0`, ni `IndefCore.fun1`, ni le type `IndefCore`, ni `IndefData.FUN` n’apparaissent dans ces parcours. Ces déclarations existent bien dans les modules chargés.

Les deux critères suffisants `grid_of_total` et `limit_from_places` ne sont pas invoqués par `fixed_of_sides`, qui reçoit leurs conclusions sous forme d’hypothèses. Cette distinction permet de voir où restent les estimations. Le [journal](CONTROLE-COTES.md) donne les résultats de compilation et le périmètre du contrôle.

**Limite.** Cette étape remplace les cinq hypothèses générales par leurs preuves de référence. Elle conserve les conditions locales, les données de représentation et les six clauses décrites plus haut. Elle ne démontre ni les autres hypothèses arithmétiques de CYRILUMI ni l’hypothèse de Riemann. Aucune revendication d’antériorité n’est attachée à ces raccords.

## 4. Reproduction

Utiliser Lean 4.33.1 et les bibliothèques de la révision indiquée. Préparer les dépendances de [CyrilumiPlaces](CyrilumiPlaces.lean), de [CyrilumiNormalisations](CyrilumiNormalisations.lean), de [CyrilumiGrilleMarge](CyrilumiGrilleMarge.lean), de [CyrilumiMarge](CyrilumiMarge.lean) et de [CyrilumiRangPositif](CyrilumiRangPositif.lean), puis ces modules. Les bibliothèques et le répertoire de travail doivent être dans `LEAN_PATH`.

Dans un répertoire séparé, placer les sources CYRILUMI et les deux scripts. [extraire_tranches.py](extraire_tranches.py) lit 64 modules d’origine, vérifie leurs empreintes et reconstitue sept fichiers de travail. [assembler_cote.py](assembler_cote.py) reprend les deux preuves de [CyrilumiBaseEffective](CyrilumiBaseEffective.lean) et celle de [CyrilumiPassageBase](CyrilumiPassageBase.lean), à la [révision 5d8a11e1](https://github.com/cyrilzym-gif/CYRILUMI/commit/5d8a11e188cda1aded9375459512d4d5106b9c0d), avec les nouveaux imports. Ne pas charger dans le même environnement les sept fichiers et les modules d’origine qu’ils reprennent, ni les extractions courtes AmontBase, GeoBase ou AmontGlue.

```console
python extraire_tranches.py chemin/vers/riemann-hypothesis/src
python extraire_tranches.py chemin/vers/riemann-hypothesis/src --check
python assembler_cote.py
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o TrancheBase1.olean TrancheBase1.lean
```

Compiler les neuf modules suivants dans l’ordre de la commande de relecture, avec les mêmes options et les noms de fichier correspondants. Compiler ensuite le contrôle séparé.

```console
lean --tstack=131072 -j 2 --run RelecturePortee.lean TrancheBase1 TrancheBase2 TrancheBase3 TrancheBase4 TrancheBase5 TrancheBase6 TrancheBase7 CyrilumiCinq CoteComplet CyrilumiCotes
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditCotes.olean AuditCotes.lean
```
