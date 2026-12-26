# Contrôle du coût et des échelles

**CYRILUMI · 26 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Ces compilations reprennent les dépendances précompilées du projet. Les sorties ci-dessous conservent les commandes, les relevés d’axiomes et les codes de retour. Les avertissements de style sont omis.

## [CyrilumiCoutCommun](./CyrilumiCoutCommun.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiCoutCommun.olean CyrilumiCoutCommun.lean
'Cyrilumi.Cotes.joint_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.joint_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.reserve_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.passage_joint_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.joint_of_separate' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 111.9 s
```

## [CyrilumiEchelleCommune](./CyrilumiEchelleCommune.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiEchelleCommune.olean CyrilumiEchelleCommune.lean
'Cyrilumi.Cotes.Representations.power_by_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.CyrilumiEchelleCommune.0.Cyrilumi.Cotes.Representations.gl_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Cyrilumi.Cotes.Representations.level_log_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.common_scale_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.common_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 210.6 s
```
