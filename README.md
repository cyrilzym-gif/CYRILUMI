<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# CYRILUMI

**Formalisation Lean d’une borne rationnelle, recentrage des hauteurs et assemblage numérique.**

Cyril Szymanski · Recherche indépendante · DOI : [10.5281/zenodo.24564850](https://doi.org/10.5281/zenodo.24564850)

## Français

Ce dépôt accompagne la prépublication du 27 novembre 2026. Il réunit ses quatre PDF et une sélection de petits modules Lean pouvant être examinés avec Mathlib, sans les modules historiques `Formalism`.

La borne rationnelle est antérieure à CYRILUMI : elle figure dans la proposition 2.1 de twinheterodox, *Three simplifications in the Alpöge–Claude argument for Dirichlet GRH* (21 novembre 2026). Notre note en examine la formalisation et un recentrage de majorants de hauteur.

### Sources publiques

| Fichier | Portée |
| --- | --- |
| `RationalEnvelope_verifie.lean` | Borne ponctuelle, enveloppe d’une moyenne pondérée et comparaison avec le logarithme. |
| `MeanEnvelope.lean` | Extension à une moyenne au moins égale au plancher, y compris pour un intervalle de longueur nulle. |
| `RationalAssembly.lean` | Recentrage et assemblage numérique, avec les estimations arithmétiques prises comme hypothèses explicites. |
| `PrintAxioms.lean` | Affichage des dépendances axiomatiques de douze résultats. |
| `verify_rationals.py` | Illustrations finies en arithmétique rationnelle exacte et contrôle des fichiers publiés. |

**Le théorème `centered_m7` suppose notamment un cadre `frame` valable pour les majorants admissibles. Ce fichier ne construit pas à lui seul ce cadre géométrique.**

La sélection publique ne contient pas le raccordement arithmétique complet de phase V. Elle ne constitue pas une preuve de RH/GRH. L’originalité et la priorité du recentrage, ainsi que l’équivalence avec des réécritures ultérieures, restent ouvertes.

### Reproduire et interpréter

Python 3.11+ : `python verify_rationals.py`

Lean 4.33.1 et Mathlib à la révision fixée dans `lakefile.toml` :

```text
lake update
lake exe cache get
lake build
lake env lean PrintAxioms.lean
```

Les tests rationnels finis ne prouvent pas le théorème général. Les journaux historiques et un nouveau résultat d’exécution doivent être distingués. Voir [VERIFICATION.md](VERIFICATION.md) et les contrôles du dépôt, lorsqu’ils sont disponibles.

### Documents

- [Article français](CYRILUMI-Article-FR-r3.pdf)
- [English article](CYRILUMI-Article-EN-r3.pdf)
- [Déclaration d’assistance IA](CYRILUMI-Declaration-assistance-IA-r3.pdf)
- [Notice historique de reproduction](CYRILUMI-Notice-de-reproduction-r3.pdf)

Les PDF r3 sont conservés sans modification. Leur notice décrit le lot historique privé ; les sources limitées publiées ici en décembre sont décrites séparément dans [PROVENANCE.md](PROVENANCE.md).

## English

This repository accompanies the November 27, 2026 CYRILUMI preprint. It publishes the four original PDFs and selected standalone Lean modules for a known rational envelope, a lower-mean corollary and a conditional numerical centering argument.

The bound is credited to twinheterodox, Proposition 2.1. The files do not reproduce the full historical arithmetic extension and do not prove RH or GRH. The centering argument keeps its geometric frame and arithmetic estimates as explicit assumptions. Novelty, priority and equivalence to later rewrites remain open.

Lean and Mathlib are pinned. Run the commands above. Exact finite rational examples are illustrations, not a general proof. A successful build concerns these selected modules only. AI assistance and the limits of independent review are disclosed.

## Contributions et licences

Les signalements précis, explications et relectures sont bienvenus. Merci d’indiquer le fichier, le théorème, les versions utilisées et le résultat réellement obtenu.

- Code de cette sélection : MIT, voir [LICENSE](LICENSE).
- Textes et PDF dont l’auteur détient les droits : CC BY 4.0, voir [LICENSE-DOCUMENTS.md](LICENSE-DOCUMENTS.md).
- Mathlib est une dépendance externe avec sa propre licence. Les copies historiques amont et les anciens journaux personnels ne sont pas redistribués ici.

## Références

1. twinheterodox, *Three simplifications in the Alpöge–Claude argument for Dirichlet GRH*, section 2, Proposition 2.1, 21 novembre 2026. https://hexagonmath.org/2611.00828v1
2. CYRILUMI, prépublication r3, 27 novembre 2026. https://doi.org/10.5281/zenodo.24564850
3. Les références complètes et les antériorités figurent dans les articles joints.
