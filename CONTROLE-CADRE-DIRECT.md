# Contrôle du passage direct aux deux coupures

**CYRILUMI · 26 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Ces compilations reprennent les dépendances précompilées du projet. Les sorties ci-dessous conservent les commandes, les relevés d’axiomes et les codes de retour. Les avertissements de style sont omis.

## [CyrilumiCadreCommun](./CyrilumiCadreCommun.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiCadreCommun.olean CyrilumiCadreCommun.lean
'Cyrilumi.Cadre.count_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.ordinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.zero_at_both' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.priced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.credit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.together' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 56.4 s
```

## [CyrilumiCadreFixe](./CyrilumiCadreFixe.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiCadreFixe.olean CyrilumiCadreFixe.lean
'Cyrilumi.Cadre.ordinary_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.fixed_from_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.lat_from_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 57.0 s
```

## [CyrilumiSelectionDirecte](./CyrilumiSelectionDirecte.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiSelectionDirecte.olean CyrilumiSelectionDirecte.lean
'Cyrilumi.Selection.margin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Selection.keep' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 56.7 s
```

## [CyrilumiTransmission](./CyrilumiTransmission.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiTransmission.olean CyrilumiTransmission.lean
'Cyrilumi.Cadre.transmit' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 52.2 s
```

## Portée

Les douze relevés portent sur les résultats nommés des quatre modules. Aucun des fichiers ne déclare d’axiome ni de preuve admise. La vérification utilise les imports précompilés. La liste d’axiomes ne recense pas les prémisses des implications. En particulier, le résultat de sélection conserve les hypothèses détaillées dans [la note](H3-H4-H9-cadre-direct.md). L’instanciation par les sources intégrales de la preuve longue ne fait pas partie de cette compilation.

## Empreintes locales SHA-256

```text
f2287041fa2dcf046ad4e67011c6e4a2c5199f876334b0ba5eacb14f72af9dd3  CyrilumiCadreCommun.lean
26d4465e73a578b6daf6278830e92627280822f6066bb7df24da3a04914f04ad  CyrilumiCadreFixe.lean
9ccd1722c13dc7539177533c7242265285b8798fc9936734813b34fb4d12b15b  CyrilumiSelectionDirecte.lean
19bf16687fc4186616c190faac8ba8bd2bc0fe0c2d46dcf9fd0c338c59a5b54f  CyrilumiTransmission.lean
```
