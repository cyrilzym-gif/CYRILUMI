# Contrôle de la capacité minimale et du rapport des niveaux

**CYRILUMI · 26 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Ces compilations reprennent les dépendances précompilées du projet. Les sorties ci-dessous conservent les commandes, les relevés d’axiomes et les codes de retour. Les avertissements de style sont omis.

## [CyrilumiNiveauxDuPaquet](./CyrilumiNiveauxDuPaquet.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiNiveauxDuPaquet.olean CyrilumiNiveauxDuPaquet.lean
'Cyrilumi.Transfert.room_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.packetAtFloor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Packet.floor_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.stable_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.prime_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Packet.levels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.ArithmeticRows.presentation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.RowsOn.constructed' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 61.7 s
```

## Portée

Le [complément sur les niveaux](H3-H9-niveaux-du-paquet.md) précise les conditions et le rôle du mot distingué. Les contrôles portent sur le module local et réutilisent les dépendances précompilées de [la sélection commune](CONTROLE-PAQUET-COMMUN.md). Les hypothèses arithmétiques ne sont pas des axiomes ajoutés. Elles figurent dans les types des résultats et restent à réaliser.

La compilation publique du dépôt reste distincte. Le [contrôle du dépôt précédent](https://github.com/cyrilzym-gif/CYRILUMI/actions/runs/51928159659) s’est arrêté avant Lean sur une dépendance locale absente du dépôt. Le module de géométrie fait appel à Agregat, adapté localement de la preuve longue. Les règles de vérification sont inchangées.
