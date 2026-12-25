# H9 — Une borne sur la somme des dépassements

**CYRILUMI · 25 décembre 2026 · Note de recherche 1**

Projet de Cyril Szymanski. Les calculs, le code Lean et la rédaction de cette note ont été produits avec ChatGPT et Codex. Cette note présente une réduction conditionnelle. Elle ne démontre ni l’hypothèse de Riemann ni sa généralisation et ne revendique pas de priorité. Le code associé est indépendant des dépôts de la preuve courte.

## Ce qui change par rapport à r3

La [prépublication r3](https://doi.org/10.5281/zenodo.24564850) conserve la borne uniforme H9. On isole ici une condition de remplacement qui permet des dépassements individuels, y compris au-dessous du plancher recentré. Le résultat porte sur des profils de rang finis. L’établissement de la nouvelle condition pour les familles arithmétiques reste ouvert dans ce travail.

### Données

Fixons une référence $q$, une borne $U\geq0$, un budget de portée $R>0$ et un paramètre $b>0$. Posons $\beta R=12b$, avec $0<\beta\leq1$. Les espérances sont pondérées par les multiplicités de rang. Soient $Z$ les pentes sources ajustées et $C$ les pentes cibles. On suppose

$$
X=q+U-Z\geq0,\qquad \mathbb{E}X\leq U,\qquad Y=q+U-C.
$$

On demande, pour **tout** $t\geq0$, y compris les seuils correspondant à des pentes supérieures à $q$,

$$
Q(t)=\Pr(Y>t)\leq\min\{1,\beta+8A(t)\},\qquad A(t)=\Pr(X>t).
$$

Le lemme `from_rank` explique la réduction de $dQ\leq g+4A$ sous $d\geq1/2$ et $2g\leq\beta$. La seule connaissance de la conclusion numérique de H8 ne fournit pas ces comparaisons.

### Proposition

Supposons $10W\leq R$ et $q\leq\kappa+4W$. Si

$$
\mathbb E[(\kappa-W-C)_+] \leq 6b,
$$

alors

$$
q-\mathbb E[C] \leq \beta R+\frac{8UR}{U+R}.
$$

Quand $U,R,b$ sont communs, il suffit que la condition sur les dépassements tienne **en moyenne sur les translatés** pour obtenir la conclusion en moyenne. Les valeurs de $q$ et $\kappa$ peuvent alors varier.

### Démonstration

Posons $V=U+R$, $\theta=(U+\beta R)/V$ et $H=U+R/2$. L’interpolation de $Q\leq1$ avec le poids $U/V$ et $Q\leq\beta+8A$ avec le poids $R/V$ donne

$$
Q(t)\leq\theta+\frac{8R}{V} A(t).
$$

Sur $[0,H]$, l’intégrale est donc majorée par $\theta H+8RU/V$. Au-delà de $H$, l’intégrale vaut $\mathbb E[(Y-H)_+]$. Or $q-R/2\leq\kappa-W$, d’où $\mathbb E[(Y-H)_+]\leq6b$. Puisque $\theta\geq\beta$, on a $6b=\beta R/2\leq\theta R/2$. Ainsi

$$
q-\mathbb E C\leq \mathbb E[Y_+]-U
\leq \theta(U+R)+8RU/V-U=\beta R+8RU/V.
$$

La démonstration fonctionne sous moyenne par linéarité. Le nombre $6b$ est un choix suffisant. Le calcul autorise en fait $\theta R/2$. Aucune optimalité du choix $6b$ n’est alléguée.

### D’où vient la borne sur q ?

Dans le recentrage de r3, $q\leq\mu_w-h_w$ pour chaque mot. Pour le contrôle supérieur de $q$, un seul mot suffit. Si $\mu_w\leq a+g+e$ et si chacun des quatre termes $a,g,e,-h_w-\kappa$ est au plus $W$, on obtient $q\leq\kappa+4W$. Le lemme `four_costs` formalise cette implication. Les autres usages des données sur tous les mots demeurent.

Ce découpage s’inspire du traitement de `hhRest_of_parts` dans [la source initiale, lignes 80 à 134](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/SlopeExcess/HeightBoundOfComponentBounds.lean#L80-L134). Dans cette lecture, $\kappa$ est la moyenne des logarithmes des facteurs de normalisation des lignes. Le cinquième terme historique fait intervenir la pente maximale du réseau de lignes. La proposition demande à la place une somme de déficits du dual. Il resterait à démontrer cette estimation sans recycler la borne uniforme. Elle ne dispense pas de contrôler les dénominateurs utilisés ailleurs.

### Exemple de séparation

Prenons $q=40$, $\kappa=0$, $W=10$, $R=120$, $U=b=1$ et $Z=40$. Sur vingt directions cibles de même poids, prenons une pente $-90$ et dix-neuf pentes $41$. Alors $\beta=1/10$ et $Q(t)\leq1/20$ à tout seuil positif ou nul. Le plus grand déficit vaut $130>120$, tandis que le dépassement moyen vaut $80/20=4\leq6$. La perte signée vaut $111/20$. Ces nombres illustrent une distinction logique dans le modèle scalaire. Ils ne constituent pas une famille arithmétique.

## Vérification et limites

- `CyrilumiH9.lean` utilise uniquement `Init` de Lean 4.33.1. Le théorème `half_budget` prouve l’étape discrète après fourniture des aires, de la largeur à gauche et du coût à droite. Les bandes représentent des intervalles où les fonctions de répartition sont constantes. La traduction des lois en bandes et les identités d’intégration sont expliquées ci-dessus. Le lemme `shift` donne le changement de seuil.
- `CyrilumiRangs.lean` vérifie un autre exemple, à 24 directions. Deux listes ont la même moyenne et les mêmes sommes extrêmes aux rangs 21 à 24. Les neuf plus grands déficits de référence 24 ont pour sommes 270 et 330. Ces quatre rangs ne déterminent donc pas l’issue du test au seuil moyen 30. Aucune conclusion directe sur les réseaux de Sernau ne s’ensuit.
- Les commandes ci-dessous ne nécessitent pas Mathlib. Pour `leanchecker`, placer le répertoire courant dans `LEAN_PATH`.

```text
lean -o CyrilumiH9.olean CyrilumiH9.lean
leanchecker --verbose CyrilumiH9
lean -o CyrilumiRangs.olean CyrilumiRangs.lean
leanchecker --verbose CyrilumiRangs
```

La fonction $UR/(U+R)$ et l’argument de troncature de la perte source sont antérieurs à cette note. Voir [twinheterodox, proposition 2.1](https://hexagonmath.org/pdf/2611.00828v1#page=3). Pour H9 et M7, voir le [guide v2 hébergé par M. Rubinstein, p. 206 et 209–210](https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/zeta-paper_v2.pdf#page=206). Les [vérifications d’Andrew Sutherland](https://math.mit.edu/~drew/shortgrh/) portent sur les deux éditions de la preuve courte. Elles ne couvrent pas les calculs de CYRILUMI.
