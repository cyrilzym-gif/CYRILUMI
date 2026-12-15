<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Vérification et portée

## Contrôles de préparation

- Empreinte de l’archive de phase V : conforme à la notice.
- Manifeste historique : 51 entrées vérifiées.
- PDF : copies sans modification.
- Sélection publique : aucune copie du répertoire amont `Formalism`, aucun ancien journal.
- Vérification finie : exécuter `python verify_rationals.py`. Le script contrôle aussi les empreintes des fichiers du dépôt, les imports locaux et l’absence de marqueurs de preuves incomplètes.

## Contrôle Lean

Chaîne visée : `leanprover/lean4:v4.33.1`.
Révision Mathlib : `0df444a360eaa60ab8c11dca51a86af692955474`.

La configuration fixe Mathlib directement. Le fichier `lake-manifest.json` reprend les révisions transitives du manifeste publié à cette révision exacte de Mathlib et ajoute la dépendance directe Mathlib. Le contrôle automatisé doit confirmer que Lake accepte cet assemblage.

Un contrôle formel de cette sélection demande un `lake build` réussi puis la lecture des résultats de `lake env lean PrintAxioms.lean`. Les douze théorèmes affichés ne devraient dépendre que de `propext`, `Classical.choice` et `Quot.sound` (ou d’un sous-ensemble).

À la préparation locale, Lean n’était pas disponible dans les commandes de cet environnement. **Aucune compilation locale nouvelle n’est revendiquée.** Un workflow de vérification peut produire un résultat public distinct. Consulter son statut et ses journaux avant de conclure à un succès.

## Ce qu’un succès ne démontre pas

Un succès sur ces modules ne vérifie ni toutes les hypothèses géométriques de `frame`, ni les données arithmétiques du raccordement de phase V, ni RH/GRH. Il n’établit pas non plus la nouveauté ou la priorité du recentrage.

Les implications conditionnelles restent conditionnelles après compilation. Les tests rationnels sont des illustrations finies. L’évaluation mathématique indépendante de l’extension complète reste à documenter.
