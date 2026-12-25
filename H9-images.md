# H9 — Du rang des images au degré positif

**CYRILUMI · 25 décembre 2026 · Complément formel**

Projet de Cyril Szymanski. Recherche, formalisation et rédaction avec ChatGPT et Codex. Cette note explique ce qui est formalisé du transport utilisé dans [le critère commun H1 et H9](H1-H9-critere.md). Elle ne donne pas une preuve de l’hypothèse de Riemann.

## Énoncé

Soient $A$ et $B$ deux réseaux hermitiens de type fini sur le même corps de nombres totalement complexe. Notons $d_A,d_B$ leurs rangs réels et $x_j,y_k$ leurs pentes normalisées, obtenues à partir des pentes réelles par $\nu\mapsto 2\nu+g$. Soient $N$ applications linéaires $f_i$ qui envoient $A$ dans $B$, chacune de hauteur au plus $h$. On demande que l’intersection des noyaux soit nulle sur l’espace engendré par $A$.

Pour tout seuil réel $s$,

$$
\boxed{\sum_{j=1}^{d_A}(x_j-s-h)_+\le N\sum_{k=1}^{d_B}(y_k-s)_+.}
$$

Si les rangs sont positifs, le coût moyen au seuil $s+h$ est au plus $Nd_B/d_A$ fois le coût moyen au seuil $s$. Le décalage ne comporte aucune perte additionnelle en $\log N$. La hauteur utilise le logarithme du carré de la norme dans les conventions de la preuve longue.

## Preuve

Chaque carte envoie le cran de $A$ au seuil normalisé $a+h$ dans celui de $B$ au seuil $a$. Cela découle de l’inégalité sur la pente minimale appliquée à l’image si elle est non nulle. L’inclusion est immédiate si l’image est nulle. Le produit des cartes restreintes est injectif. En comparant les rangs puis en revenant aux pentes, on obtient

$$
\#\{j:x_j\ge a+h\}\le N\,\#\{k:y_k\ge a\}.
$$

On pose $a=s+t$ et on intègre pour $t>0$. Chaque direction contribue la longueur d’un intervalle $]0,x_j-s-h]$ ou $]0,y_k-s]$, vide quand l’extrémité droite est négative ou nulle. Les égalités au seuil n’introduisent aucun terme supplémentaire.

Le principe de transport des filtrations est antérieur à ce travail. Voir [Huayi Chen, *Convergence des polygones de Harder–Narasimhan*, proposition 2.2.4, page 31](https://www.cmls.polytechnique.fr/perso/chen/polygone.pdf#page=39). Dans le développement initial, une comparaison d’images apparaît dans [TheoremFSharp](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/TheoremFSharp.lean#L292-L296). Le résultat présenté ici explicite le calcul pour plusieurs cartes et le raccord au coût du quotient D7.

## Application conditionnelle à H9

Pour $A=\mathrm{RR}$, la [dualité des pentes](H9-primal.md) identifie le coût du quotient dual au coût positif de $A$ au seuil $W-\kappa$. Le théorème `cost_from_maps` donne alors

$$
\operatorname{quotientCost}(D,\kappa,W)
\le \frac{N}{d_A}\sum_k\bigl(y_k-(W-\kappa-h)\bigr)_+.
$$

Dans la variante à $6\log G$ du critère commun, on vise $A=R_1$, $B=R_0$, $h=6\log G$ et $Nd_B/d_A\le2$. Si le coût moyen de base est au plus $3b$ au seuil requis, on obtient la borne $6b$ sur la cible.

Le théorème Lean suppose les cartes, l’inclusion, la hauteur sur l’espace ambiant et l’injectivité conjointe. La construction par blocs de la note commune travaille sur les espaces engendrés. Pour instancier directement le théorème, il faut présenter les cartes dans les espaces ambiants avec les mêmes bornes, ou choisir des réalisations compatibles des espaces engendrés. Il faut aussi établir l’estimation de base et les identifications de niveaux pour les données arithmétiques. Le résultat ne présuppose pas de borne sur la pente maximale de $A$.

## Reproduction

Utiliser Lean 4.33.1 et les dépendances compilées de [la preuve longue](https://github.com/homeowmorphism/riemann-hypothesis-original). Placer ces dépendances ainsi que le dossier courant dans `LEAN_PATH`. Compiler dans l’ordre [CyrilumiQuotientHN](CyrilumiQuotientHN.lean), [CyrilumiPrimal](CyrilumiPrimal.lean), [CyrilumiImage](CyrilumiImage.lean) et [CyrilumiAires](CyrilumiAires.lean).

```console
lean -j 2 -DmaxHeartbeats=4000000 -o CyrilumiImage.olean CyrilumiImage.lean
leanchecker --verbose CyrilumiImage
lean -j 2 -DmaxHeartbeats=4000000 -o CyrilumiAires.olean CyrilumiAires.lean
leanchecker --verbose CyrilumiAires
```

Le premier module de ce complément vérifie l’inclusion des crans et les rangs. Le second intègre les comptages, identifie le degré positif total et spécialise le résultat au quotient D7. Ces contrôles sont locaux et ne concernent pas les deux éditions de Sernau.
