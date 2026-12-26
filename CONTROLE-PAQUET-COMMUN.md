# Contrôle du transfert et des estimations sur la même base

**CYRILUMI · 26 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Ces compilations reprennent les dépendances précompilées du projet. Les sorties ci-dessous conservent les commandes, les relevés d’axiomes et les codes de retour. Les avertissements de style sont omis.

## [CyrilumiBornesDuPaquet](./CyrilumiBornesDuPaquet.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiBornesDuPaquet.olean CyrilumiBornesDuPaquet.lean
'Cyrilumi.Transfert.dual_from_places' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.word_from_places' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.point_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.point_passage' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 57.2 s
```

## [CyrilumiMemeSource](./CyrilumiMemeSource.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiMemeSource.olean CyrilumiMemeSource.lean
'Cyrilumi.Transfert.Linked.shared' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Presentation.maps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.same_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Packet.base_input' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.standard_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 61.0 s
```

## [CyrilumiPaquetCommun](./CyrilumiPaquetCommun.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPaquetCommun.olean CyrilumiPaquetCommun.lean
'Cyrilumi.Transfert.to_one_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.together_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.Together.aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Transfert.select_packet' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 58.0 s
```

## Portée de la vérification

Les trois fichiers ont été compilés localement avec les dépendances disponibles. Les treize relevés d’axiomes ne font apparaître que propext, Classical.choice et Quot.sound. Les hypothèses arithmétiques sont des paramètres explicites des théorèmes. Un relevé d’axiomes ne prouve pas l’existence de ces paramètres.

La compilation inclut le [transfert entier par blocs](CONTROLE-TRANSFERT-ENTIER.md) et les modules antérieurs de CYRILUMI via leurs objets précompilés. Elle ne reconstitue pas l’ensemble de la formalisation d’Alpöge et Claude, révision ab0b7522. Elle ne vérifie pas le raccord intégral des données de la voie Alt aux structures locales. Le contrôle automatique du dépôt est distinct de ces essais Lean.

Voir la [démonstration et ses hypothèses](H3-H9-paquet-numerique.md).
