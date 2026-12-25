# H1 et H9 — La réserve de la base dans la division renforcée

**CYRILUMI · 25 décembre 2026 · Calcul sous hypothèses**

Cyril Szymanski avec ChatGPT et Codex. Les théorèmes et les données de départ sont ceux de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). La question est de fournir le prix demandé dans la [note sur le seuil commun](H3-H9-portee.md).

## 1. Ce que la réserve permet

Notons $\mu_A$ la moyenne du dual du réseau de base, $E_A(t)$ l’excès moyen du réseau initial au seuil $t$, et $\mu_L$ et $E_L$ les quantités correspondantes sur le réseau de lignes. La [comparaison par blocs](CyrilumiPresqueConstant.lean) donne, sous ses hypothèses de représentation et pour $t+\mu_A\le Q'$,

$$
\mu_L+E_L(t-H)\le\mu_A+H+3\delta Q'+(1+3\delta)E_A(t).
$$

On veut que le second membre soit au plus $\mu_A+1+28\Lambda$. Pour le transport avec $r_1=|H_1|$ et $\Lambda=\log |G|$, le coût de passage est

$$
H=\log(|H_1|^3|H_0|)\in[0,4\Lambda].
$$

Ici $H_0,H_1$ sont les deux sous-groupes de $G$. On suppose $0\le\delta$, $1\le Q$ et $3\delta Q\le1$, ce qui entraîne $\delta\le1/3$.

Le [calcul précédent](H1-H4-H9-points.md) employait $Q'=Q$ et demandait $(1+3\delta)E_A(t)\le24\Lambda$. Une condition suffisante uniforme était $E_A(t)\le12\Lambda$.

La [clause Qb de la source](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/Divisibility/ConstantGeTwentyEight.lean#L91-L103) laisse une réserve. Dès que

$$
t+\mu_A+28\Lambda\le Q ,
\tag{1}
$$

on peut choisir $Q'=Q-28\Lambda$. Pour ce choix, l’inégalité sur le second membre équivaut exactement à

$$
E_A(t)\le28\Lambda+\frac{1-H-3\delta Q}{1+3\delta}.
\tag{2}
$$

Le terme de droite est au moins $24\Lambda$. **Sous (1), une borne uniforme de $24\Lambda$ suffit.** Le gain vient de l’information supplémentaire (1). À elle seule, la condition plus faible $t+\mu_A\le Q$ ne justifie pas cette substitution.

Pour voir la différence, prenons $\Lambda=1$, $Q=1$, $\delta=1/3$, $H=4$ et $t+\mu_A=-27$. Avec un excès de $24$, la nouvelle majoration de la perte vaut $4-27+48=25$, sous le plafond de $29$. Évaluer les termes séparément avec $Q'=1$ donnerait $4+1+48=53$. Ce sont des valeurs illustratives pour les inégalités scalaires.

## 2. Combien d’erreur la grille peut-elle tolérer ?

Pour $\eta\ge0$, une pente réelle normalisée $v$ vérifie

$$
(v-t)_+ \le (v-t-\eta)_+ + \eta\,\mathbf{1}_{v\ge t}.
$$

En sommant, si $\theta_t$ est la fraction de rang au cran de seuil $t$,

$$
E_A(t)\le E_A(t+\eta)+\eta\theta_t,\qquad 0\le\theta_t\le 1 .
$$

Le [calcul par la grille](H9-base.md) donne $E_A(t+\eta)=0$ quand le majorant combiné de la hauteur, du réseau auxiliaire et des dénominateurs tient au seuil décalé. Il suffit alors de vérifier $\eta\theta_t\le24\Lambda$. En l’absence d’une estimation du rang au cran, $\eta\le24\Lambda$ suffit. Si au plus un quart des directions se trouvent au cran et que cette proportion est prouvée, on peut accepter $\eta=96\Lambda$.

Les lemmes correspondants sont [gain_shift, shift_rank et grid_with_slack](CyrilumiGrilleMarge.lean). La preuve utilise l’injection et le réseau auxiliaire de la grille. Elle ne les construit pas.

## 3. Pourquoi les deux bornes portent sur le même réseau

Le point délicat est de garder le même réseau hermitien dans la formule de $t$, la moyenne duale et le calcul de l’excès. Prenons le côté de base `IndefSide` muni des données locales de la source et notons $A$ son réseau recollé, de cadre $X_E$. On pose $\kappa$ égal à la moyenne des logarithmes des facteurs d’échelle aux places infinies. La [conversion de moyennes](CyrilumiNormalisations.lean) compte les deux plongements de chaque place complexe sous l’hypothèse de compatibilité des facteurs. Avec $t=T-\kappa$, les [estimations de la source](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/IndefUse.lean#L271-L334) donnent

$$
\mu_A\le\kappa+B,\qquad
B=\sum_j l_{3,j}+2 F_0+LG+\sum_j(E_{1,j}+E_{2,j})+E_3.
$$

La clause $B+T+28\Lambda\le Q$ donne (1). D’autre part, le [calcul sur les places](CyrilumiPlaces.lean) donne $2F_0=\mathrm{Fo}$. En ajoutant les inégalités de partie principale et d’erreur puis la règle de division, on obtient

$$
\mu_A+1+28\Lambda\le L_u .
$$

Le lemme [side_bounds](CyrilumiDeuxBornes.lean) livre ces deux conclusions ensemble. Il faut l’appliquer avec les données de chaque mot pour disposer de toutes les bornes $L_u$. Le calcul prend séparément les clauses de la source. Le paquet global `IndefCoreR` inclut déjà `fun0`, qui n’est pas utilisé dans ce calcul.

## 4. Du réseau de base au réseau de lignes

Le [lemme de rang](CyrilumiRangPositif.lean) se sert de la stricte positivité de $n$ et de $\delta\le1/3$. Les multiplicités entières, minorées par $(1-\delta)n>0$, sont au moins égales à un. Le théorème de comparaison des rangs s’applique alors avec les paramètres $1$ et $0$. Si les deux réseaux sont pleins et si le rang de la base est positif, celui de la cible l’est aussi.

Dans [side_full et side_grid](CyrilumiBaseEffective.lean), la positivité du rang de base vient de la dimension du côté de base et du recollement. La grille porte sur ce même réseau. Le [passage conjoint](CyrilumiMarge.lean) utilise le calcul de la section 1. Enfin, [side_passage](CyrilumiPassageBase.lean) donne, à partir de la borne d’excès, des deux bornes de la section 3 pour chaque mot et des données de représentation,

$$
\exists H\ge0,\ \exists p,\qquad
\mu_L+E_L(T-\kappa-H)\le p,\qquad
\forall u,\ p\le L_u .
$$

Le témoin choisi est $p=\mu_A+1+28\Lambda$. Il est indépendant du mot. Les contraintes de représentation incluent les identités de projecteurs, les comparaisons de normes, la stabilité du réseau ambiant et la condition d’indice dans la cible. Elles figurent dans l’énoncé Lean.

Pour en déduire le test de la note précédente, il faut en particulier réaliser $T=x^A b$, vérifier que la moyenne $\kappa$ est celle de la famille et prendre le même réseau cible pour les deux calculs. La compatibilité des facteurs d’échelle suffit pour l’égalité des moyennes par [kappa_eq](CyrilumiNormalisations.lean).


## 5. Provenance et hypothèses restantes

La preuve de `IndefSide.boundsMu` prend cinq énoncés généraux en arguments. Le [lemme side_four](CyrilumiQuatre.lean) en fournit quatre à partir des preuves de la formalisation de référence.

| Argument | Théorème utilisé |
|---|---|
| Déterminant spectral | `spectral_determinant_formula` |
| Déterminant de Gram du quotient | `gram_determinant_quotient_metric` |
| Recollement | `lattice_gluing` |
| Ramification | `ramified_basic_bound` |

Ces quatre preuves sont dues aux auteurs de la formalisation de référence. Notre travail consiste à les raccorder au calcul de marge et à expliciter les conditions du passage. **La cinquième prémisse, `BoundsMu`, demeure explicite dans cette version courte.** Les contrôles portent sur les implications énoncées. Ils n’établissent ni l’existence des familles, ni les conditions de niveau H4, ni l’hypothèse de Riemann. Aucune priorité sur une méthode ou une constante n’est revendiquée.

## 6. Reproduction

Utiliser Lean 4.33.1 et les dépendances compilées de la version de référence dans un environnement séparé. Préparer les modules de la [note sur la portée](H3-H9-portee.md), [CyrilumiBase](CyrilumiBase.lean), [CyrilumiProfils](CyrilumiProfils.lean) et leurs dépendances. Placer le répertoire de travail dans `LEAN_PATH` en plus des bibliothèques nécessaires. Les trois générateurs lisent le répertoire `src` à la révision indiquée et vérifient les empreintes des fichiers complets avant extraction.

```console
python extraire_base.py chemin/vers/riemann-hypothesis/src
python mkgeobase.py chemin/vers/riemann-hypothesis/src
python mkglue.py chemin/vers/riemann-hypothesis/src
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AmontBase.olean AmontBase.lean
```

Compiler les dix autres modules dans l’ordre de la commande ci-dessous, en adaptant les deux noms de fichier sur le modèle de la dernière ligne. Éviter de charger en même temps les modules reconstitués et les sources originales qui définissent les mêmes noms.

```console
lean --tstack=131072 -j 2 --run RelecturePortee.lean AmontBase CyrilumiNormalisations CyrilumiGrilleMarge CyrilumiMarge CyrilumiRangPositif CyrilumiDeuxBornes CyrilumiBaseEffective CyrilumiPassageBase GeoBase AmontGlue CyrilumiQuatre
```

Le [journal de contrôle](CONTROLE-MARGE.md) précise les hypothèses, les empreintes des trois reconstructions et le périmètre de la relecture.
