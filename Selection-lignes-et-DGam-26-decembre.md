# Une même sélection pour le transfert et la borne de DGam

**CYRILUMI · 26 décembre 2026 · Résultat conditionnel vérifié localement dans Lean 4.33.1**

La [note sur les trois raccords](H3-H4-H9-raccords-Alt-26-decembre.md) fixait les lignes communes. Le théorème `Effectif.linked` y ajoute désormais la [borne numérique de coefficient 5](DGam-un-mot-coefficient-5-26-decembre.md). Il conserve la famille, les lignes et l’indice du point jusqu’aux estimations de transfert.

## Où interviennent les choix ?

Une fois la source arithmétique donnée, on choisit une présentation de la ligne initiale en gardant la réalisation complexe, son groupe et ses deux niveaux. Lean vérifie leurs identités par définition. Le seuil des lignes est le seuil initial de la famille. Les estimations sur ces lignes peuvent, elles, ne valoir qu’au-delà d’un seuil supérieur.

Le comptage des lignes est obtenu avant la division. L’argument de sélection reprend les cinq conditions de `WithChN`. Il dérive le lissage et la taille de DGam de la divisibilité et conserve le prédicat de torsion fourni. Le caractère est identifié par réduction de la définition de `GChi` à l’exposant 3/2.

## Deux voies pour les hauteurs

On vérifie dans les deux cas l’identification du cardinal du groupe, de l’échelle et des facteurs aux plongements.

- Si la majoration `FUN` est disponible sur la donnée de départ, `slope_source` transporte cette estimation sur la ligne choisie. Le lemme `at_source_heights` permet de l’utiliser après `DIVinN`.
- On peut aussi projeter le réseau sur chacune de ses coordonnées et munir chaque cible du réseau image. Ces applications sont alors intégrales et séparent les vecteurs. Il suffit de borner, pour chaque coordonnée, la somme de la pente maximale du réseau image et de la hauteur de la projection. Pour une échelle de paramètres x et b, une borne commune C x^q b suffit si q + 1 ≤ a, où a est l’exposant demandé. On relève le seuil pour avoir x ≥ C. L’existence de cette borne reste une hypothèse.

## Métriques et changement de seuil

Au plongement distingué, les hypothèses du passage complexe donnent directement les deux identités de Gram. Ailleurs, on peut vérifier les identités locales ou s’appuyer sur trois résultats généraux concernant la bonne formation du niveau principal, le transfert des formes de quotient et leur invariance. Les trois résultats restent des prémisses dans la seconde voie.

Sous les hypothèses de sélection et les estimations précisées ci-dessous, la même famille M et ses lignes T vérifient ensemble `LinkN M`, `ModelsOn M T`, `DIVinN M`, `BridgeRowsF M T 2 H` et `Primitives M T (A ε M.cOut)`.

Soit r le seuil du contrôle de DGam. Pour toute borne y, on demande à la famille déjà choisie une fenêtre commençant au-delà de max(y,r). Pour tout x de cette fenêtre [Y, Y^(3/2)] et tout indice i au-dessus de x, le coefficient 5, le contrôle des facteurs premiers, la divisibilité des ordres des stabilisateurs, la masse exacte, le comptage et les estimations de transfert s’appliquent au même point. Aucun second choix de famille n’intervient.

## Limites de la vérification

Il faut encore réaliser la source sur la classe arithmétique de référence et y fournir les hypothèses de choix, de taille, de compatibilité et de rareté. Il faut également y établir les contrôles de masse, de comptage global et de `LinkN`, les bornes du noyau de division, ses faces, les identifications de hauteur et le passage vers le réseau cible. Le raccord de la sélection brute de `HypsAlt` aux objets locaux est écrit à titre de candidat et reste à compiler dans l’environnement natif.

Les sept modules de cette étape ont compilé localement. Les 52 rapports d’axiomes ne signalent que les axiomes usuels de Lean, sans `sorryAx`. Trois modules ont été reconstruits à l’identique à partir de fragments du projet et de 17 fichiers de la [révision ab0b7522 de la formalisation d’Alpöge et Claude](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Ces contrôles laissent ouvertes la réalisation complète de H3, H4 et H9 et l’hypothèse de Riemann.

Empreinte SHA-256 du module de synthèse `CyrilumiRealisation26.lean`

`f7276622dd2cf49c5865aac35893adc2942370c20615bacfb4894667e039a2e4`

Cyril Szymanski, avec ChatGPT et Codex
