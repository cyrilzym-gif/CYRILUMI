# H9 — Test de compatibilité avec la preuve longue

**CYRILUMI · 25 décembre 2026 · Compte rendu d’un essai local**

Projet de Cyril Szymanski. Essai, code et rédaction réalisés avec ChatGPT et Codex. L’expérience porte sur une copie de travail de la [preuve longue d’Alpöge et Claude](https://github.com/homeowmorphism/riemann-hypothesis-original) sous Lean 4.33.1. Elle est distincte du [critère commun H1 et H9](H1-H9-critere.md), qui cherche à utiliser une borne moyenne.

**Question.** Peut-on redémontrer le lemme `theoremFSharp_of` de la preuve longue en choisissant d’abord librement un seuil et en comptabilisant le dépassement, puis conserver son énoncé et les termes des preuves qui en dépendent localement ?

**Résultat.** Oui pour les sept modules testés, en réutilisant la borne uniforme de l’énoncé initial. Cette expérience vérifie la compatibilité locale du calcul. Elle n’élimine pas la borne uniforme et ne vérifie pas une nouvelle preuve complète de l’hypothèse de Riemann.

## Argument

Sous les hypothèses structurelles du [lemme de départ](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/HarderNarasimhan/HarderNarasimhanProofs/TheoremFSharp.lean#L168-L402), notons $s$ la référence, $u\ge0$ la tolérance source, $\mu$ la pente moyenne cible, $C_j$ les pentes cibles normalisées et $g=\eta+4\sqrt e$. La troncature à hauteur $H\ge0$ et l’interpolation avec $0\le c\le1$ donnent

$$
s+u-\left((1-c)H+\frac{c}{1-\delta}(4u+gH)\right)
\le \mu+\mathbb E_j[(s+u-H-C_j)_+].
$$

C’est le principe de la [note sur les dépassements](H9-depassements.md), avant majoration des constantes de rang. Pour revenir aux hypothèses initiales, on dispose du plancher $C_j\ge s-R$ pour $R\ge0$. Avec $H=u+R$ et $c=R/(u+R)$, le reste s’annule. Ainsi

$$
s-\frac{4uR/(u+R)+gR}{1-\delta}\le\mu.
$$

Pour $u>0$, l’inégalité $1-1/x\le\log x$ appliquée à $x=1+R/u$ donne $uR/(u+R)\le u\log(1+R/u)$. Le cas $u=0$ est traité séparément, avec la convention de division par zéro de Lean. On retrouve l’inégalité logarithmique du lemme initial.

L’expression rationnelle et le principe de troncature de la perte source apparaissent déjà dans [twinheterodox, proposition 2.1](https://hexagonmath.org/pdf/2611.00828v1#page=3). L’objet de l’essai est la réintroduction de l’énoncé historique à partir d’une inégalité avec reste explicite.

## Étendue du test

La copie modifiée conserve le type initial `FrameLA1 → TheoremFSharp`. Son corps utilise `TheoremFWithTail`. La compilation a réussi et les contrôles d’axiomes sur ce chemin ont renvoyé `propext`, `Classical.choice` et `Quot.sound`.

Le script local fondé sur `Lean.Replay` a construit un environnement à partir des imports extérieurs, excluant les sept modules ci-dessous. Il a soumis au noyau les déclarations du module modifié puis celles de six modules compilés de la version initiale, sans changer leurs termes. Le noyau a accepté cette suite.

| Module | Entrées | Noms déjà présents |
|---|---:|---:|
| TheoremFSharp | 46 | 2 |
| ShiftInvariance | 27 | 0 |
| RankBoundMonotoneInDimension | 274 | 8 |
| JointDModelAppliesUnitLattice | 29 | 0 |
| QuadraticLogDerivCongr | 276 | 1 |
| Lemmas, sous LocalRingCardinality | 104 | 0 |
| TopDensityNGeSixteen | 246 | 0 |

Les 1 002 entrées incluent 11 noms déjà présents, traités selon les règles de `Lean.Replay` sur les doublons. Aucun axiome nouveau, aucune déclaration partielle ou non sûre dans les sept lots. Le script contrôle dix références consécutives dans les corps du noyau, de `frameF_of` à `Cyrilumi.Tail.clipped_mean` en passant par `theoremF`, `theoremFSharp_of` et `TheoremFWithTail`.

Le socle extérieur de 11 196 modules est chargé comme dépendance. Il n’a pas été rejoué intégralement. Le contrôle s’arrête à [`frameF_of`](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/TopDensityNGeSixteen.lean#L606-L646). La copie modifiée de la source initiale n’est pas distribuée ici. Cette note documente un essai local et ne constitue pas un paquet de reproduction autonome.

Les vérifications [de l’original](https://math.mit.edu/~drew/grh/) et [des deux éditions courtes](https://math.mit.edu/~drew/shortgrh/) publiées par Andrew Sutherland ne couvrent pas cet essai.
