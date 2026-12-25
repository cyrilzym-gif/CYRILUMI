# CYRILUMI — Résultats du 25 décembre 2026

**État du travail.** Une réduction conditionnelle de deux estimations de la preuve longue à un coût moyen au niveau de base. La borne arithmétique sur ce coût, ainsi que l’instanciation complète, restent à établir. Ce dossier ne contient aucune nouvelle démonstration complète de l’hypothèse de Riemann.

Projet de Cyril Szymanski. Recherches, formalisation, contrôles et rédaction réalisés avec ChatGPT et Codex. Ces notes prolongent la [version r3 sur Zenodo](https://doi.org/10.5281/zenodo.24564850).

## Pourquoi examiner H9 après H3 et H4 ?

Dans la voie de r3, le recentrage exploite un plancher commun au niveau de l’estimation intermédiaire (M). Il évite à cette étape la comparaison entre mots de H3 et celle de H4(iii). Les deux estimations individuelles de H4 restent utilisées. Ce recentrage ne fournit pas à lui seul un contrôle de toutes les pentes basses de la cible. D’où la question traitée ici. Quelle somme de dépassements peut-on tolérer ?

**Point d’entrée conseillé** · [Le critère commun H1 et H9](H1-H9-critere.md). Il expose le seuil à $6\log G$ sous les hypothèses renforcées, un exemple avec coût positif et un contre-exemple si l’on oublie les comparaisons de degrés.

| Étape | Résultat et portée |
|---|---|
| [Dépassements](H9-depassements.md) | Une condition moyenne de $6b$ suffit pour le calcul de perte sous les hypothèses de rang et d’échelle. |
| [Quotient de la cible](H9-quotient.md) | Le coût est une expression exacte en rang et degré d’un quotient. |
| [Réseau de lignes](H9-primal.md) | La dualité ramène ce coût à un seul sous-réseau du réseau de lignes. |
| [Transfert de moyenne](H1-transfert.md) | Un écart positif moyen suffit pour le changement de poids de H1. |
| [Transport par images](H9-images.md) | Des cartes intégrales de hauteur contrôlée et conjointement injectives transportent une borne d’excès. |
| [Tests au niveau de base](H9-tests.md) | Des tests de coûts différents permettent de viser une borne pondérée par les rangs nouveaux. Le profil de coûts reste à établir. |
| [Test de compatibilité](H9-compatibilite.md) | Une variante qui conserve le plancher historique est acceptée localement jusqu’à `frameF_of`. |

## Quelle différence avec la preuve courte ?

Les [deux éditions publiées par Sernau](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) ont les mêmes cinq énoncés terminaux. L’[inégalité principale de l’édition lisible](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean) encadre un covolume corrigé par un indice. Les calculs de ce dossier portent sur les pentes de la [formalisation longue d’Alpöge et Claude](https://github.com/homeowmorphism/riemann-hypothesis-original). Aucun raccourcissement des deux éditions de Sernau n’est établi ici. Les [contrôles publiés par Andrew Sutherland au MIT](https://math.mit.edu/~drew/shortgrh/) ne portent pas sur CYRILUMI.

## Ce qui a été vérifié avec Lean

Sous Lean 4.33.1, les modules ci-dessous ont été compilés et rejoués localement avec `leanchecker`. Cette relecture s’effectue avec les dépendances compilées. Chaque note distingue ses résultats formalisés, ses arguments sur papier et ses hypothèses.

- Avec `Init` et les imports locaux indiqués, compiler séparément `CyrilumiH9`, `CyrilumiRangs` et `CyrilumiTransfert`, puis `CyrilumiCommun` après `CyrilumiTransfert`.
- Avec les dépendances de la preuve longue et Mathlib, compiler successivement `CyrilumiQuotientHN`, `CyrilumiPrimal`, `CyrilumiImage`, `CyrilumiAires` et `CyrilumiTests`.

Le test de compatibilité est une expérience locale séparée. Le contrôle arithmétique des tests de base et le raccord de tous les résultats à l’énoncé terminal restent à réaliser. Les notes ne revendiquent aucune priorité pour la théorie des filtrations ou du degré positif.
