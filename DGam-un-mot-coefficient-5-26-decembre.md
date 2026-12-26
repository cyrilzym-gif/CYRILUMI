# DGam · Un seul mot à vérifier et une borne de coefficient 5

**CYRILUMI · 26 décembre 2026 · Note de calcul vérifiée localement avec Lean 4.33.1**

Dans la [sélection commune](H3-H4-H9-raccords-Alt-26-decembre.md), plusieurs contrôles arithmétiques portent sur chaque indice d’une même famille. Nous précisons ici ce qu’une seule divisibilité permet d’obtenir au point considéré.

## Résultat

Fixons une famille de type `FamP`, un paramètre x au-delà de son seuil initial et un indice i. Pour les données D de ce point, écrivons n = f N(m), d(u) pour la valeur de `DGam` au mot u, et M(r) pour le nombre de Minkowski en dimension r. Supposons que d(u₀) divise M(2n) pour le mot de base u₀.

Alors, simultanément pour tous les mots u du point,

$$\log d(u) \leq 5n\log n, \qquad p\mid d(u),\ p\ \text{premier} \Longrightarrow p\leq 2n+1.$$

Les ordres des stabilisateurs intervenant dans les chaînes tordues, à tous les niveaux j ≤ m, divisent également M(2n). La constante 5 remplace 12 dans la majoration `FactDGam` utilisée dans cette étape. Aucune optimalité n’est revendiquée.

## Preuve

**Un seul mot.** Au point (x,i), la donnée `err.dgam` de la famille identifie la valeur de chaque chaîne tordue à celle du mot u₀. Le lemme `DGamDef.one` identifie aussi cette valeur à d(u). La divisibilité au mot de base se transmet donc à tous les mots. La réciproque s’obtient en prenant u = u₀. Les stabilisateurs divisent la valeur de leur chaîne par la condition `GamMult`. Enfin, les facteurs premiers de M(2n) sont au plus 2n + 1 par sa définition.

**Rang minimal.** On a m ≥ 2, k ≥ m + 3 et k pair, donc k ≥ 6. L’inégalité k + m − 1 + 5 ≤ t donne t + 1 ≥ 13. Il en résulte N(m) = k + m(t + 1) ≥ 32. Comme f ≥ m, on a n ≥ 64.

**Deux moitiés de la factorielle.** Le théorème de référence donne M(2n) ∣ (4n)!. Les 2n premiers facteurs sont au plus 2n, les 2n suivants au plus 4n. Ainsi

$$(4n)! \leq (2n)^{2n}(4n)^{2n} = (64n^4)^n \leq n^{5n}.$$

La dernière inégalité utilise exactement n ≥ 64. La positivité de M(2n) et la divisibilité donnent 0 < d(u) ≤ M(2n). La croissance du logarithme conclut.

**Passage aux familles.** Si la divisibilité du mot de base vaut pour tout x ≥ r et tout i, il suffit de prendre le maximum de r et de x₁ + 1 pour accéder aux identités de la famille. Les deux bornes et les divisibilités des stabilisateurs sont simultanées au-delà de ce seuil. La valeur de n peut varier avec le point.

## Portée de la vérification

Le module `CyrilumiEffectif26.lean` contient notamment `test_one`, `fact_split`, `log_five`, `points` et `effective_design`. Ses quatorze contrôles d’axiomes signalent uniquement les axiomes usuels de Lean. La preuve utilise des définitions et des résultats recompilés à partir de la [révision ab0b7522 de la formalisation d’Alpöge et Claude](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522), notamment `DataErr`, `MinkowskiNumberDvdFactorial` et `DesignExistsOfChoices`, lignes 28 à 52 pour la comparaison avec 12.

La divisibilité de départ reste à fournir. Elle figure dans les données de choix `DesignChoices`. L’existence de ces choix avec les autres conditions de sélection demeure à établir dans l’intégration native. Le coefficient 5 concerne uniquement la borne de DGam. Cette note laisse ouvertes la réalisation complète de H3, H4 et H9 et l’hypothèse de Riemann.

Empreinte SHA-256 du module contrôlé

`5595f0575ca0aed7c012eb07f492c41786b8dc8f5313d8b806e225e40d0b79cb`

Cyril Szymanski, avec ChatGPT et Codex
