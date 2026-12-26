# Contrôle de la conservation, du volume et des fenêtres

**CYRILUMI · 26 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Ces compilations reprennent les dépendances précompilées du projet. Les sorties ci-dessous conservent les commandes, les relevés d’axiomes et les codes de retour. Les avertissements de style sont omis.

## [CyrilumiConservation](./CyrilumiConservation.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiConservation.olean CyrilumiConservation.lean
'Cyrilumi.Selection.enrich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Selection.retain' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 59.5 s
```

## [CyrilumiVolumeExact](./CyrilumiVolumeExact.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiVolumeExact.olean CyrilumiVolumeExact.lean
'Cyrilumi.Cadre.exact_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.exact_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.retain_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 58.8 s
```

## [CyrilumiFenetresCommunes](./CyrilumiFenetresCommunes.lean)

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiFenetresCommunes.olean CyrilumiFenetresCommunes.lean
'Cyrilumi.Cadre.double_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.windows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cadre.one_windows' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 60.9 s
```

## Contrôle distinct du raccord arithmétique

Le [générateur](generer_selection_alt.py) vérifie les empreintes des six fichiers sources qu’il lit. Utiliser Python 3 et donner comme premier argument le dossier de référence qui contient **Development** et **Formalism**, puis comme second argument un nouveau nom de fichier.

```text
python generer_selection_alt.py chemin/vers/src CyrilumiAmontAlt.lean
```

Le test sur la révision ab0b7522 a produit un fichier en UTF-8 avec fins de ligne LF dont le SHA-256 est `edd89c7189f72fe56e2946a97c4a9446d04391148af91968cb0cca465571b555`. Le script refuse un fichier de sortie préexistant ou une source différente. Le fichier produit incorpore des extraits de la formalisation d’Alpöge et Claude et se génère localement.

Le [lecteur syntaxique](LireAmont.lean) exécuté dans le même répertoire a donné le message suivant.

```text
Syntaxe acceptée pour CyrilumiAmontAlt.lean
Exit = 0 | 84.2 s
```

Ce lecteur ne valide aucun type du module lu. La compilation de ce dernier, avec **CyrilumiSelectionDirecte** et **CyrilumiConservation** disponibles, a donné le résultat suivant, résumé sans chemin local.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiAmontAlt.olean CyrilumiAmontAlt.lean
Import manquant — Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.HefunFunTop.olean
Exit = 1 | 26.5 s
```

Le relevé des imports des six modules arithmétiques, arrêté aux objets compilés trouvés localement, recense environ 174 450 modules sources distincts encore à couvrir dans cet environnement. C’est une estimation par lecture statique des lignes d’import. Le contrôle n’a pas atteint le corps de **trivialCharacter** et ne fournit aucun relevé d’axiomes pour ce résultat.

Pour contrôler le raccord, compiler d’abord **CyrilumiSelectionDirecte** et **CyrilumiConservation** dans l’environnement de référence complet, puis le module généré. Il reste ensuite à contrôler la jonction avec **one_windows**. Les trois compilations locales ci-dessus utilisent des dépendances de travail précompilées, dont **H4Demi**, **RaccordMots** et **ReductionCredit**. Le dépôt ne fournit pas un environnement autonome.
