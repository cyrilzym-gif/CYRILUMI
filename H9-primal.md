# H9 — Le coût du quotient dual vu depuis le réseau de lignes

**CYRILUMI · 25 décembre 2026**

Projet de Cyril Szymanski. Recherche, formalisation et rédaction avec ChatGPT et Codex. Cette note complète [le calcul du quotient](H9-quotient.md). L’identité de dualité est exacte. L’application arithmétique demeure conditionnelle.

## Un seul sous-réseau à examiner

Soit $A$ le réseau de lignes initial. On note $A^\vee$ son dual sur l’anneau des entiers du corps de nombres $K$, supposé totalement complexe. On utilise les réalisations réelles et les conventions de degré de la [formalisation initiale](https://github.com/homeowmorphism/riemann-hypothesis-original). Tous les rangs ci-dessous sont réels. Écrivons

$$
d=\operatorname{rk} A>0,\qquad
g=-\log 2 + \frac{\log|\operatorname{disc} K|}{[K:\mathbb Q]} .
$$

Les pentes normalisées sont $2\nu_j+g$, où les $\nu_j$ sont les pentes réelles. Prenons les deux seuils et les deux crans de Harder–Narasimhan

$$
a=\frac{\kappa-W-g}{2},\qquad t=-a-g=\frac{W-\kappa-g}{2},
\qquad T=(A^\vee)_{\ge a},\qquad P=A_{\ge t}.
$$

Pour le quotient métrique $Q=A^\vee/T$, on obtient

$$
\boxed{\frac{2(a\,\operatorname{rk} Q-\deg Q)}{d}
=\frac{2\deg P+(g+\kappa-W)\operatorname{rk} P}{d}.}
$$

Le dénominateur est le rang du réseau entier. Le membre de droite ne demande aucune division par le rang de $P$. Les directions de pente égale au seuil contribuent pour zéro. En particulier, l’argument ne suppose pas que les rangs de $P$ et de $Q$ coïncident au seuil.

## Démonstration

Posons $F_c(N)=\deg N-c\,\operatorname{rk} N$. Pour tout réseau $L$, le maximum de $F_c(N)$ sur les sous-réseaux $N\subseteq L$ est atteint en $L_{\ge c}$. En effet, si $N$ a rang $k$, son degré est au plus la somme des $k$ premières pentes de $L$ dans l’ordre décroissant. Après soustraction de $ck$, la somme est maximale lorsque $k$ est le nombre de pentes au moins égales à $c$, éventuellement nul. Le cran correspondant atteint le polygone.

Pour tout $N$ saturé dans $A$, notons $N^\perp$ l’intersection de son annulateur avec $A^\vee$. Les formules du module `DualPl` donnent

$$
F_a(N^\perp)-F_a(A^\vee)=F_t(N).
$$

En appliquant cette identité à $P$ et la maximalité à $T$, on trouve $F_t(P)\le F_a(T)-F_a(A^\vee)$. Dans l’autre sens, le lemme `DualPolygon.corr_R` fournit un $N$ saturé tel que $N^\perp$ ait même rang que $T$ et un degré au moins égal. On obtient donc

$$
F_a(T)-F_a(A^\vee)\le F_t(N)\le F_t(P).
$$

L’additivité du rang et du degré pour le quotient métrique conclut.

## Ce qui reste à prouver

Pour chaque translaté, la condition sur les dépassements de la [première note](H9-depassements.md) se déduit de

$$
2\deg P+(g+\kappa-W)\operatorname{rk}P\le 6bd .
$$

Pour la version moyennée, il suffirait de majorer par $6b$ la moyenne des membres de gauche divisés chacun par le rang $d$ correspondant. La dualité fournit une manière de viser cette estimation directement sur le réseau de lignes. La note ne donne pas encore cette estimation sur toute la famille arithmétique et ne démontre pas l’hypothèse de Riemann. Aucune priorité n’est revendiquée pour la dualité des polygones.

## Reproduction du calcul

Le théorème `score_le_step` établit la maximalité. Le théorème `dual_quotient_primal` prouve l’identité générale, `quotientCost_primal` la spécialise aux données D7 et `quotientCost_le_of_primal` déduit le contrôle du quotient d’une inégalité de degré donnée en hypothèse.

Le module [CyrilumiPrimal.lean](CyrilumiPrimal.lean) dépend de [CyrilumiQuotientHN.lean](CyrilumiQuotientHN.lean). La preuve utilise en particulier les résultats `corr_R`, `deg_R` et `deg_dual` du [module de dualité](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/DualPl.lean#L1291-L1400). Une fois les dépendances compilées sous Lean 4.33.1 et le dossier courant ajouté à `LEAN_PATH`, exécuter

```console
lean -DmaxHeartbeats=4000000 -o CyrilumiPrimal.olean CyrilumiPrimal.lean
leanchecker --verbose CyrilumiPrimal
```
