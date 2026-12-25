# H9 — Le coût exact du quotient de Harder–Narasimhan

**CYRILUMI · 25 décembre 2026 · Note de recherche 2**

Projet de Cyril Szymanski. Recherches, rédaction et formalisation réalisées avec ChatGPT et Codex. Cette note précise la [condition de dépassement de la note 1](H9-depassements.md) pour le réseau dual des données D7. Elle ne démontre ni l’hypothèse de Riemann ni la borne arithmétique qui reste à établir. Aucune priorité n’est revendiquée pour les propriétés du polygone de Harder–Narasimhan.

## Un quotient qui mesure toute la perte

Soit $L$ la réalisation réelle du réseau dual des lignes, de rang réel $d>0$. Notons $\nu_1\ge\cdots\ge\nu_d$ ses pentes et $C_j=2\nu_j+g$ ses pentes normalisées. La constante $g$ est ici celle du corps de nombres. Elle est distincte du terme de défaut de rang de la note 1.

Pour une référence $\kappa$ et une largeur $W$, posons

$$
a=\frac{\kappa-W-g}{2},\qquad T=\operatorname{hnStep}(L,a),\qquad Q=L/T.
$$

On munit $Q$ de la métrique quotient. Le sous-réseau saturé $T$ comprend les pentes égales au seuil. Le coût est donc nul sur ces égalités. Avec $z_+=\max(z,0)$, on a l’identité

$$
\boxed{\displaystyle
\frac1d\sum_{j=1}^d(\kappa-W-C_j)_+
=\frac{2}{d}\bigl(a\,\operatorname{rk} Q-\deg Q\bigr).}
$$

Le dénominateur est le rang du réseau **entier**. En particulier, la formule garde son sens si le quotient est nul.

**Preuve.** Soit $k$ le nombre de pentes au moins égales à $a$. La caractérisation du polygone donne $\operatorname{rk}T=k$, $\deg T=\sum_{j\le k}\nu_j$ et $\deg L=\sum_j\nu_j$. L’additivité du rang et du degré pour le quotient métrique fournit

$$
\sum_j(a-\nu_j)_+=a(d-k)-(\deg L-\deg T)=a\,\operatorname{rk}Q-\deg Q.
$$

La normalisation introduit le facteur deux. C’est le contenu de `low_sum_eq_quotient` et `overflow_eq_quotient`. Pour les données D7 vérifiant `RRFull`, `overD_eq_quotientCost` applique cette identité à `D.div.RR.dualL`.

## Ce que demande exactement la réduction

Pour chaque translaté $t$, la référence $\kappa_t$ est la moyenne des logarithmes des facteurs de normalisation des lignes. Les rangs $d_t$, seuils $a_t$ et quotients $Q_t$ sont propres à ce translaté. Le critère suffisant de la note 1 devient

$$
\boxed{\displaystyle
\mathbb E_t\!\left[\frac{a_t\operatorname{rk} Q_t-\deg Q_t}{d_t}\right]\le 3b.}
$$

On divise par $d_t$ avant de moyenner. Le $3b$ correspond à $6b$ en pentes normalisées. L’intérêt de cette formulation est de localiser la difficulté dans le degré d’un quotient canonique. Remplacer la somme des déficits par une expression égale ne donne aucune majoration automatique.

Pour le choix de la référence supérieure, `word_from_parts` combine `SlopesN_at` et `Lat_at` avec quatre contrôles sur un même mot $i$, choisi pour chaque translaté. On suppose que chacun des termes suivants est au plus $W$.

$$
\mu_{\max}((\mathrm{fm}\ i).\mathrm{lat}\ 0),\qquad
\mathrm{Ga}+\mathrm{Fo}-\mathrm{Ee}(i),\qquad
c\,m\,\mathrm{B0},\qquad -h_i-\kappa_t.
$$

On obtient $\mu(\mathrm{Nu}_i)-h_i\le\kappa_t+4W$. Cela suffit pour ce seul contrôle de $q$. La portée $R$ doit toujours vérifier $10W\le R$. Les autres estimations qui portent sur tous les mots, en particulier la divisibilité, gardent leurs propres quantificateurs.

Le cinquième contrôle du découpage de [la preuve initiale](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/SlopeExcess/HeightBoundOfComponentBounds.lean#L80-L134) fait intervenir $\mu_{\max}(\mathrm{RR})+\kappa_t\le W$. Sous `Lat_at` et `RRFull`, il entraîne l’annulation du coût, comme le prouve `quotient_zero_of_fifth`. Pour profiter de la marge positive de $3b$, il reste à établir une estimation indépendante de ce cinquième contrôle sur les familles arithmétiques.

## Périmètre du contrôle

Le module [CyrilumiQuotientHN.lean](CyrilumiQuotientHN.lean) contient les cinq résultats cités et dépend de trois imports de [l’archive longue](https://github.com/homeowmorphism/riemann-hypothesis-original). Aucun module privé de CYRILUMI n’est requis pour ce fichier. Il faut disposer de Lean 4.33.1 et des imports compilés avec leurs dépendances Mathlib. Ajouter ces répertoires et le répertoire courant à `LEAN_PATH`.

```console
lean -j 2 -DmaxHeartbeats=4000000 -o CyrilumiQuotientHN.olean CyrilumiQuotientHN.lean
leanchecker --verbose CyrilumiQuotientHN
```

Compilation et relecture du module réussies localement. Les cinq commandes `#print axioms` n’indiquent que `propext`, `Classical.choice` et `Quot.sound`. La relecture porte sur ce module dans son environnement de dépendances.

Un essai séparé dans la phase V de CYRILUMI a vérifié la compatibilité de la réduction avec la conclusion intermédiaire (M) sous les conditions indiquées et les autres hypothèses de cette phase. Le module public ci-dessus s’arrête aux cinq résultats annoncés. Il ne contient pas l’assemblage de la phase V. Les [contrôles publiés par Andrew Sutherland au MIT](https://math.mit.edu/~drew/shortgrh/) concernent les deux éditions de la preuve courte de Sernau et ne certifient pas les variantes de CYRILUMI.
