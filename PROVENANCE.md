<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Provenance de la sélection publique

Préparation : 15 décembre 2026.

L’archive historique de phase V a été récupérée depuis les fichiers enregistrés de l’auteur. Son SHA-256 est :

`68ea84aba043f767d190a443f5fad3fbc8413689c42cbedb4e1af549d4d3b554`

Les 51 entrées de son manifeste interne ont été contrôlées. Le 52e fichier est le manifeste. Ce contrôle atteste les octets reçus, pas la validité mathématique des preuves.

## Transformations de cette sélection

- `RationalEnvelope_verifie.lean` : corps historique conservé, avec un en-tête d’attribution et de licence ajouté.
- `MeanEnvelope.lean` : extraction du seul théorème `rational_envelope_of_mean_ge` de `IntegratedSourceProfile.lean`. L’import de `Formalism` et les autres résultats intégrés ne sont pas repris ; le théorème sélectionné utilise l’enveloppe et Mathlib.
- `RationalAssembly.lean` : corps historique conservé ; l’import `RationalProfile` est remplacé par `Mathlib`, avec la définition `loss` et les preuves `loss_mono` et `loss_le_left` issues de `RationalProfile.lean`.
- `Cyrilumi.lean`, `PrintAxioms.lean`, le projet Lake, le script Python et la documentation de dépôt sont préparés pour cette publication.

Les adaptations d’import doivent être recompilées : les succès historiques ne leur sont pas transférés automatiquement.

Les quatre PDF r3 sont copiés à l’identique. Les empreintes de tous les fichiers livrés, sauf le manifeste lui-même, figurent dans `SHA256SUMS.txt`.

## Périmètre conservé hors dépôt

Les copies amont `Formalism`, les quinze extraits historiques, les modules complets de phase V et les anciens journaux ne sont pas inclus. Les droits des copies et adaptations amont demandent une vérification propre à leur version ; les journaux historiques contiennent des chemins personnels.

Cette sélection vise les petits noyaux scalaires et numériques rédigés pour CYRILUMI. Elle ne remplace pas l’édition maître privée.
