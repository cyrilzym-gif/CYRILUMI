# Deux sens de comparaison — Contrôle des inégalités de moyenne

CYRILUMI · 25 décembre 2026 · Cyril Szymanski avec ChatGPT et Codex.

Ce contrôle complète la [note sur les rangs aux deux niveaux](H1-H9-deux-sens.md). Le [module Lean](CyrilumiDeuxSens.lean) vérifie la partie algébrique des formules (4) et (6). Il importe uniquement `Init` et se place sur un corps ordonné.

## Ce qui entre dans le calcul

Le rapport des rangs est $k=d_1/d_0>0$, encadré par $a$ et $b$. Fixons un seuil $c$ à la base. Pour alléger le code, les variables du théorème `two_bounds` suivent cette table.

| Variable du code | Définition dans la note |
|---|---|
| `H` | Décalage $H_{01}$ |
| `E`, `D₀` | Moyennes $E_0(c), F_0(c)$ |
| `E₁`, `D₁` | Moyennes $E_1(c-H_{01}), F_1(c-H_{01})$ |
| `D` | Moyenne $E_1(c+H_{10})$ |
| `μ₀`, `μ₁` | Moyennes des pentes normalisées |
| `p` | Multiplicité de référence $\bar n$ |

Le code prend en hypothèses les deux identités de moyenne et les trois comparaisons d’aires $aE\le kE_1$, $kD_1\le bD_0$ et $kD\le bE$. Il demande aussi les bornes sur les paramètres affichées dans la signature. Il ne contient pas la construction des crans ni l’intégration des comptages. Ces deux étapes restent sur papier pour cette nouvelle comparaison.

## Ce que le module démontre

- `signed` établit la formule (4) multipliée par $k$ en conservant le signe de $c-\mu_0$.
- `width` donne $b-a\le3\delta k$ sous les contraintes de multiplicité.
- `mean` donne $\mu_0-\mu_1\le H+3\delta(Q+E)$.
- `right_cost` donne $D\le2E$ à partir de $b\le2k$ et de la comparaison des aires du retour.
- `two_bounds` déduit lui-même $b\le2k$ et conclut $-\mu_1\le-\mu_0+1+28\Lambda$ et $D\le2E$. Pour (6), prendre $c=B$. La décroissance de l’excès donne ensuite la borne à $B+4\Lambda$ dès que $H_{10}\le4\Lambda$.

Il reste à faire le raccord avec les données de représentation et les familles arithmétiques. Ce contrôle ne porte pas sur une démonstration complète de l’hypothèse de Riemann.

## Reproduction avec Lean 4.33.1

Depuis le répertoire du fichier, ajouter le répertoire courant à `LEAN_PATH` et exécuter les deux commandes suivantes.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDeuxSens.olean CyrilumiDeuxSens.lean
leanchecker --verbose CyrilumiDeuxSens
```

La compilation et la relecture ont chacune renvoyé le code de sortie zéro. La liste des axiomes concerne les preuves de ces implications et laisse leurs prémisses explicites.

```text
'Cyrilumi.DeuxSens.signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.DeuxSens.width' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.DeuxSens.mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.DeuxSens.right_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.DeuxSens.two_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 5.6 s
leanchecker.exe --verbose CyrilumiDeuxSens
replaying CyrilumiDeuxSens
Exit = 0 | 73.7 s
```
