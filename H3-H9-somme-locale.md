# H3 et H9 — Garder le signe des contributions locales

**CYRILUMI · 25 décembre 2026 · Comparaison sous hypothèses**

Cyril Szymanski avec ChatGPT et Codex. L’inégalité de covolume [IndefRows.stepB](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteForms/IndefUse.lean#L235-L269) et les théorèmes de géométrie des nombres employés ci-dessous viennent de la formalisation d’Alpöge et Claude, révision ab0b7522. Notre question est de comparer deux majorations de la pente moyenne du dual pour les **mêmes** données de départ, puis de reporter le gain éventuel dans la [division à seuil fixe](H3-H9-cotes.md).

## 1. La somme avant les majorations

Soit $d>0$ la dimension de la base, $\kappa$ la moyenne des logarithmes d’échelle et $C_j$ le logarithme de covolume normalisé de la composante $j$, dans la convention `lcv` de la source. À chaque place finie $y$ on évalue le déterminant de Gram $G_e(y)$ dans une base locale. La quantité $A_j(y)$ de la source additionne deux indices locaux, l’un à $y$, l’autre à sa conjuguée, et le terme hermitien local `jw`. On garde le signe de ces quantités.

Posons

$$
a_y=\ell_y\left(v_y(G_e(y))+\sum_j A_j(y)\right),
\qquad B_e=\kappa+\frac{\sum_j C_j+\sum_y a_y}{d}.
$$

Le poids $\ell_y$ est le logarithme de la norme de l’idéal premier divisé par le degré du corps. Le théorème de référence donne simultanément la finitude du support de $a$ et une borne sur le covolume du réseau recollé. L’identité de la moyenne duale donne

$$
\mu_A\le B_e .
$$

Le [module sur la somme locale](CyrilumiSommeLocale.lean) construit un choix de bases par le théorème d’existence semi-locale de la source, pour un objet `IndefRows` régulier. Il n’exige ni une liste des places ni l’annulation de chaque terme séparément. Pour tout ensemble fini $S$ contenant le support, le test de la borne $B_e\le M$ équivaut exactement à

$$
\sum_j C_j+\sum_{y\in S}a_y\le d(M-\kappa).
$$

Le choix des bases dans Lean est non calculable. La finitude ne donne à elle seule ni une liste effective de toutes les places ni une majoration numérique de la somme.

## 2. Comparaison à bases locales fixées

Dans la situation de la [note sur les places](H3-H9-cotes.md), l’ensemble $S$ contient les places tordues $T_w$ et le support des valuations de Gram. Chaque $A_j$ s’annule en dehors de $T_w$. Pour les bases $e$ de ce jeu de données, la même expression se lit

$$
B_{\rm dir}=\kappa+\frac{\sum_j C_j+\sum_{y\in T_w}\ell_y\sum_j A_j(y)}{d}+L_G .
$$

Le calcul reprend les bases fournies sans les identifier au choix du premier module. Soit $B$ le plafond de la note précédente. Avec $q_y=p_y/\sqrt{r_y}$ où $p_y$ est le premier sous la place et $r_y$ son indice de ramification, écrivons

$$
R(U)=\sum_{y\in U}\ell_y\frac{2}{q_y^2}.
$$

La [comparaison locale](CyrilumiComparaisonLocale.lean) donne

$$
\boxed{\quad\mu_A\le B_{\rm dir}\le B-\bigl(R(S)-R(T_w)\bigr)\le B.\quad}
$$

Pour la première inégalité, le terme de Gram est sommé sur $S$ et celui des indices sur $T_w$. Pour la deuxième, on applique le théorème `divisor_bounds_sum` de la source sur $T_w$ avec les contributions de Gram du théorème mises à zéro. En effet, leur montant est déjà compté à part dans $L_G$. On paie donc $R(T_w)$ à cette étape, alors que le calcul antérieur payait $R(S)$. La dernière inégalité résulte de $T_w\subseteq S$ et de la positivité des poids.

**Le gain certifié est au moins $R(S)-R(T_w)$.** Il peut être nul, en particulier lorsque $S=T_w$. Aucun gain strict uniforme n’en découle. Le [contrôle du support](CyrilumiSupport.lean) montre aussi comment retirer les places non tordues de valuation de Gram nulle. Cela ne change pas $L_G$ et n’augmente pas la borne précédente.

## 3. Conséquence pour la division

Pour le même seuil $t$ et le même groupe, la réserve $Q(B)=\max(1,t+B+28\Lambda)$ décroît ou reste constante quand on remplace $B$ par $B_{\rm dir}$. La condition $3\delta Q\le1$ est donc préservée lorsque $\delta\ge0$. Les bornes par mot sont préservées elles aussi.

Le théorème [direct_of_side](CyrilumiDivisionDirecte.lean) traduit cette implication en gardant les applications, les bases et les représentations. Le théorème `fixed_of_direct` déduit la division au seuil commun de la condition directe vérifiée sur chaque point assez grand. On peut aussi employer [fixed_of_signed](CyrilumiDivisionSignee.lean) avec le choix de bases de la section 1. Cette dernière formulation se passe des hypothèses de support et d’annulation séparée de `BasePlaces`. Elle utilise toujours `IndefSide` pour la représentation et le passage entre réseaux.

## 4. Grille et limites

Le [calcul matriciel](AmontGrilleTest.lean) donne une manière de construire la cible auxiliaire pour contrôler l’excès. Au type de base $t_0$, on suppose $c(t_0)=1$. On demande, au type de base et aux types rencontrés,

$$
\Psi\,\iota_t P_t = c(t)^{-1} V_t,
\qquad \ker V_{t_0}\subseteq\ker P_{t_0},
$$

où $P_t$ est la projection de la source. La surjectivité de $P_{t_0}$ et la bijectivité de $\iota_{t_0}$ donnent l’injectivité de $\Psi$. Le réseau auxiliaire peut être construit par recollement des images locales pondérées de $V_t$. Son type fini et l’inclusion de l’image du réseau de base sont vérifiés dans `grid_of_values` et les lemmes qui le précèdent.

Il reste à réaliser ces données matricielles et à majorer la somme de la pente maximale de cette cible et de la hauteur de $\Psi$. Le critère de grille de la [note sur la marge](H1-H9-marge.md) s’applique alors avec le budget d’excès indiqué dans cette note. La comparaison des plafonds ne produit ni cette estimation ni les familles arithmétiques elles-mêmes. **La conclusion sur l’hypothèse de Riemann reste conditionnelle.** Aucune priorité sur le calcul de la somme locale n’est revendiquée.

## 5. Contrôle

Préparer les dépendances de la [version à cinq théorèmes](H3-H9-cotes.md) avec Lean 4.33.1. Compiler les six modules suivants dans l’ordre donné, avec la même commande que pour CyrilumiCotes, en adaptant les noms des deux fichiers. Rejouer les modules ensemble avec le [script de contrôle](RelectureIdentites.lean).

```console
lean --tstack=131072 -j 2 --run RelectureIdentites.lean CyrilumiSommeLocale CyrilumiDivisionSignee CyrilumiSupport AmontGrilleTest CyrilumiComparaisonLocale CyrilumiDivisionDirecte
```

Le [journal de contrôle](CONTROLE-SOMME.md) précise les conditions et le périmètre des vérifications.
