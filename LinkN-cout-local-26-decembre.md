# Du coût des places tordues à LinkN

**CYRILUMI · 26 décembre 2026 · Résultat conditionnel vérifié localement dans Lean**

Dans la [note sur la sélection commune](H3-H4-H9-selection-commune-26-decembre.md), l’estimation `LinkN` était une hypothèse. On peut désormais la déduire d’un ensemble d’estimations locales avec une constante explicite. La preuve porte sur la famille M que l’on a fixée au départ.

## Le critère

On ne conserve que les caractéristiques résiduelles des places du support où le type diffère du type de base. Cet ensemble fini S compte chaque nombre premier une seule fois. La normalisation utilisée est

$$
B=f m b L^2+(\log x)^2 N_c.
$$

On suppose disponibles les données locales de la table, les conditions d’admissibilité, la compatibilité des signatures, les bornes polynomiales de paramètre C et le contrôle aux premiers générateurs. Pour chaque premier ordinaire de S, on demande une majorante positive ou nulle q qui vaut pour toutes les places tordues au-dessus de ce premier. Elle couvre les longueurs locales, le terme de valuation, le reste local et la correction $2/p^2$. Aux premiers générateurs, on utilise $C x^C\eta_{\rm sz}+2/p^2$ à sa place. Notons F cette fonction définie sur S.

Si, au-delà d’un seuil, les données requises sont disponibles aux indices soumis à la condition de finitude et si

$$
\sum_{p\in S}(\log p)F(p)\le A B,
$$

alors **LinkN est satisfaite avec la constante A + 2C**. Les constantes A et C sont communes aux points de la famille au-delà du seuil.

## Pourquoi deux fois C

Après sommation, il reste le logarithme du nombre de classes, le logarithme du cardinal du groupe fini et la série figurant dans LinkN. Pour chaque exposant positif fixé, $x^C$ est finalement majoré par $\exp(x^\varepsilon)$. Les deux logarithmes coûtent alors chacun au plus $CB$. La série demeure dans la borne sous sa forme initiale.

## Portée

Les lemmes locaux `finite_estimate`, `link_at`, `of_tables` et `closed_of_tables` ont été compilés avec les définitions et résultats nécessaires de la [formalisation de référence](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). La stabilité au sens de `Closed` passe des tables à LinkN sur la même classe. La vérification locale ne prouve pas encore que les familles Alt fournissent ces tables et ce budget. Elle ne démontre pas l’hypothèse de Riemann.

Cyril Szymanski, avec ChatGPT et Codex
