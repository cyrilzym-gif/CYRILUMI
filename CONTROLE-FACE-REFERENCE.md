# Contrôle des faces de référence, des pentes et de la sélection

**CYRILUMI · 26 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Ces compilations reprennent les dépendances précompilées du projet. Les sorties ci-dessous conservent les commandes, les relevés d’axiomes et les codes de retour. Les avertissements de style sont omis.

## [CyrilumiCibleColonnes](./CyrilumiCibleColonnes.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiCibleColonnes.olean CyrilumiCibleColonnes.lean
'Cyrilumi.Transfert.to_target_data' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 41.1 s
```

## [CyrilumiDonneesDeFace](./CyrilumiDonneesDeFace.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDonneesDeFace.olean CyrilumiDonneesDeFace.lean
'Cyrilumi.Transfert.Face.regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.mean_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.base_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.dispersion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.log_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.places' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.row' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.packet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.target_identifications' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 39.2 s
```

## [CyrilumiTransfertDeFace](./CyrilumiTransfertDeFace.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiTransfertDeFace.olean CyrilumiTransfertDeFace.lean
'Cyrilumi.Transfert.Face.Geometry.maps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.joint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.pass_of_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.from_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.7 s
```

## [CyrilumiLignesDeFace](./CyrilumiLignesDeFace.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiLignesDeFace.olean CyrilumiLignesDeFace.lean
'Cyrilumi.Transfert.Face.rows_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.BaseAt.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.common_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.reuse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Face.from_common_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.1 s
```

## [CyrilumiSelectionDesFaces](./CyrilumiSelectionDesFaces.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiSelectionDesFaces.olean CyrilumiSelectionDesFaces.lean
'Cyrilumi.Transfert.Face.select_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.4 s
```

## Dépendances locales de référence

Les définitions et preuves conservées dans les deux dépendances ont été extraites de la formalisation Alpöge et Claude, révision ab0b7522. Le [script de reproduction](reproduire_faces.py) donne les dix-huit modules, leurs empreintes, les intervalles de lignes et les délimitations de sections. Les deux fichiers de travail reproduits à partir de ces indications sont identiques octet pour octet à ceux des essais.

### FaceReference.lean

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o FaceReference.olean FaceReference.lean
Exit = 0 | 589.1 s
SHA-256 25d26d64d25129ec00d3059604ff6be12326ef2918e32805da9b42fcd805a2c7
```

### PentesReference.lean

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o PentesReference.olean PentesReference.lean
Exit = 0 | 73.6 s
SHA-256 934a47d397effae33770fddf0360231e793055706c59bf76efca57834e1f1dac
```

## Limites

Les vingt-trois relevés sur les cinq modules de CYRILUMI utilisent uniquement les axiomes usuels indiqués plus haut. Une prémisse explicite peut rester difficile à réaliser même lorsque le relevé ne contient aucun axiome supplémentaire.

Le contrôle est local. Les dépendances antérieures du projet, en particulier les tranches de base, sont réutilisées sous forme précompilée. Le script ne reconstruit pas cet environnement antérieur. Les deux modules extraits ne doivent pas être importés en même temps que les modules originaux qui définissent les mêmes noms. Le contrôle automatique du dépôt reste distinct de la compilation présentée ici.

Voir [la démonstration et les conditions restant à réaliser](H3-H4-H9-face-de-reference.md).
