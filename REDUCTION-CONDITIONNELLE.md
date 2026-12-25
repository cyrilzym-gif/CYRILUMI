# H3, H4 et H9 — De la moyenne à une réduction conditionnelle de l’hypothèse de Riemann

**CYRILUMI · 25 décembre 2026 · Résultat conditionnel**

Projet de Cyril Szymanski, avec ChatGPT et Codex pour l’exploration, la formalisation et la rédaction. Cette note prolonge la [phase V](https://doi.org/10.5281/zenodo.24564850) et le [calcul par translaté](H9-translates.md). Elle utilise les objets et la partie analytique de la [preuve longue d’Alpöge et Claude](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Les deux versions courtes de Sernau ne sont pas modifiées.

**Ce qui est démontré.** À partir de familles arithmétiques vérifiant les conditions ci-dessous, le calcul de CYRILUMI donne une estimation de Chebyshev sur des fenêtres arbitrairement éloignées, puis une région sans zéros pour le caractère trivial, puis l’hypothèse de Riemann. La réduction conserve deux bornes de niveau pour chaque mot. Elle remplace une borne uniforme de hauteur par une borne moyenne sur les pentes qui dépassent le seuil.

**Ce qui reste ouvert dans ce travail.** Il faut produire de telles familles à partir des entrées arithmétiques et justifier toutes les estimations simultanément. La réduction ne prouve pas cette existence. Elle ne contient pas de nouvelle preuve complète de l’hypothèse de Riemann.

## 1. Quelle marge reste-t-il pour H9 ?

On conserve les notations de la [coupure complète](H9-translates.md). Pour un modèle fixé, $n$ est le nombre de translatés, $m\ge 2$, $b>0$, $x\ge 1$ et $\varepsilon>0$. Pour chaque translaté $t$, la moyenne $s_t$ des pentes sources diminuées des hauteurs est pondérée par les rangs. Les pentes normalisées du dual cible $C_{t,j}$ sont répétées selon leur multiplicité. Avec $R=x^{C_H}b$, on pose

$$
Z_t=\mathbb E_j\big[\max(s_t-R-C_{t,j},0)\big].
$$

Ce coût tient compte de l’ampleur et de la fréquence des dépassements. La condition historique sur la pente extrême suffit pour avoir $Z_t=0$ pour tout $t$. La [note précédente](H9-translates.md) utilisait $\mathbb E_t Z_t\le 6b$.

**Une borne plus large suffit.** Le reste réel $z_t$ du calcul centré vérifie $0\le z_t\le Z_t$. Le budget disponible pour chaque écart est $mB_0$, avec $B_0=2nmbx^\varepsilon$. D’où l’implication

$$
\boxed{\mathbb E_t Z_t\le 2m^2 b x^\varepsilon}
\quad\Longrightarrow\quad
z_t\le \sum_v Z_v\le mB_0 \quad\text{pour tout }t .
$$

Le gain sur le seuil suffisant est un facteur $m^2x^\varepsilon/3$. La dépense reste une unité supplémentaire dans le coefficient numérique $c_E$, sous $c_E+1\le K$. L’exposant d’erreur reste le même.

**Exemple limite.** Si $n=10$, $m=2$, $b=1$ et $x^\varepsilon=2$, alors $B_0=80$. Un coût de $160$ sur un translaté et zéro sur les neuf autres a pour moyenne $16$. Il atteint exactement le budget individuel, bien qu’il dépasse l’ancien seuil moyen de $6$. C’est un exemple de profil numérique. On n’a pas montré qu’une famille arithmétique réalise ce profil.

Pour une moyenne $a>0$, le profil $(na,0,\ldots,0)$ montre aussi qu’une borne moyenne supérieure à $2m^2 b x^\varepsilon$ ne garantit plus à elle seule $Z_t\le mB_0$. Cette optimalité ne concerne que les profils non négatifs arbitraires avec ce budget fixé.

## 2. Conditions sur les familles

Fixons $\lambda>1$, $e_D,e_L\ge0$ et $\varepsilon_1>0$. Il faut que pour **tout** $0<\varepsilon<\varepsilon_1$ il existe une famille $F$ et des constantes $C_H>0$, $C_5\in\mathbb R$, $c_6>0$ et $C_0\ge1$. La construction amont demande en outre $C_5>0$. Les constantes globales et l’exposant des fenêtres sont choisis avant $\varepsilon$.

Le niveau est $\Lambda=\mathrm{cyc}(\mathbf 1)$. Les [fenêtres](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/FamCore.lean#L155-L157) contiennent, pour tout seuil $y$, un intervalle complet $[Y,Y^\lambda]$ avec $Y\ge y$. Une suite de points isolés ne donnerait pas cet énoncé.

| Ensemble d’hypothèses | Conditions utilisées dans la réduction |
|---|---|
| Niveau et fenêtres | `EFamC` au niveau $\Lambda$ et `Windows` pour la même famille |
| H4 et pentes | `LevelPairFCyrilumi`, les deux premières estimations de [Count_at](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L167-L175), puis `SlopesMF` et `SlopesNF` |
| Rangs et matrices | `LatF`, `NodesF`, [MatRealF](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/TopDensityNGeSixteen.lean#L691-L694), `NuFullF` |
| Choix des paramètres | `ChosenProviso`, `ChosenCode`, `ChosenTT`, `ChosenQD` et `ChosenThin` |
| Pertes et caractères | `LossFSCyrilumi`, `CharF`, `WinF` et `LinkIRR` |
| Division et H9 | Les sept clauses de `DivisionSansComparaison` et le contrôle moyen sur les modèles des bonnes fenêtres |

Dans [LinkDIV_at](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalTheoremInputs.lean#L77-L92), on garde l’inclusion de l’image, la condition de nullité, l’identité de Bessel, la condition sur le dual, la majoration de hauteur des applications et les deux estimations de division et d’expansion. On écarte la dernière comparaison de hauteurs entre mots (H3). Pour H4, on écarte la comparaison des niveaux entre deux mots (iii). Pour H9, on demande la borne moyenne ci-dessus pour tout $x$ suffisamment grand dans la fenêtre avec $x>F.x_1$ et pour **tout modèle** `Mod F x`. Chaque modèle peut avoir ses propres $n,m,b$.

## 3. Comment la réduction arrive jusqu’à l’énoncé terminal

Le calcul centré contrôle chaque différence $\mathrm{ASK}_t-\mathrm{Main}_t$. Le certificat transmis à la [majoration de Chebyshev](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ChTop.lean#L37-L72) a la forme

$$
\mathrm{LargeX}\ \Longrightarrow\
\forall t,\quad\mathrm{ASK}_t-\mathrm{Main}_t
\le x^{(e_D+e_L+3)\varepsilon}\mathrm{ErrText}.
$$

Le raccord à [CoreGm](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AutomorphicArithmetic/PrimitiveCosets/CoreGm.lean) puis aux [fenêtres de la preuve longue](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/TopWin.lean) donne, pour tout $x$ assez grand dans ces fenêtres,

$$
\Lambda.\mathrm{Gm}(x)\le x^{1/2+(e_D+e_L+7)\varepsilon}.
$$

On applique le passage analytique de la preuve longue pour le caractère de conducteur un. Sa fonction $L$ s’identifie à $\zeta$. La [réduction au demi-plan](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/ZetaNonvanishing/RHofHalfPlane.lean#L44-L60) conclut. La portée ici se limite à l’hypothèse classique.

## 4. Ce que l’on sait construire en amont

Le second théorème part d’une classe de familles, de [DesignExists](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/ParamsHeightRankConstant.lean#L157-L190), de la condition `HypV` de [DivinNOfHypV](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AutomorphicArithmetic/CharacterBoxes/DivinNOfHypV.lean#L10-L18), de la condition de niveau, des fenêtres et de quatorze estimations. Il fixe $e_L=0$ et suppose $C_0\ge3$. La construction adapte [DesWin](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Development/AutomorphicArithmetic/CharacterBoxes/DesWin.lean#L11-L31) et une partie de [LinkMin](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/GlobalSchurBounds/LinkMin.lean#L693-L721).

Le problème logique est que les estimations fournies séparément peuvent être valides à des seuils différents. On forme d’abord leur majorant commun, puis on sélectionne **une seule famille** au-dessus de ce majorant. La première entrée de `cMid` assure $C_H>0$. Les rangs, le contrôle spectral, les bornes sur les pertes et les conditions de fenêtre s’appliquent alors aux mêmes données.

Les quatorze prémisses sont reproduites ici dans la notation de Lean. `Closed` signifie que la condition est disponible au-delà d’un seuil qui peut dépendre de $\varepsilon$. `Ready` conserve les témoins de taille et de choix. Les champs qui sont des implications, par exemple `slopes`, restent à démontrer avec les entrées indiquées.

```lean
abbrev Ready (𝒟 : FamClass) (C0 : ℝ) : FamClass := fun Fm =>
  𝒟 Fm ∧ (∃ CH : ℝ, ChosenE Fm C0 CH) ∧ TuSize Fm ∧ DGamSize Fm

theorem positiveCH (𝒞 : FamClass) : Closed 𝒞 (fun _ CH => 0 < CH) := by
  refine ⟨1,one_pos,fun _ _ _ => ⟨⟨1,fun _ => 1,fun _ => 1,fun _ => 1⟩,?_⟩⟩
  intro Fm CH _ h
  exact lt_of_lt_of_le one_pos (h.2.2.1 CH (by simp [FamP.cMid]))

/-- Les estimations ont des seuils a priori différents. -/
structure Estimates (𝒞 : FamClass) (Cabs C0 : ℝ) : Prop where
  number : Closed 𝒞 fun Fm _ => LinkN Fm
  eta : Closed 𝒞 fun Fm _ => LinkEta Fm
  irr : Closed 𝒞 fun Fm _ => LinkIRR Fm
  small : Closed 𝒞 fun Fm _ => SmallLevelRankEq Fm
  division : Closed 𝒞 fun Fm CH => TuSize Fm → DGamSize Fm → LinkEta Fm →
    DIVinN Fm → DivisionBudget Fm Cabs CH
  rank : Closed 𝒞 fun Fm CH => ChosenE Fm C0 CH → NuFullF Fm ∧ J.MuRank Fm
  gr : Closed 𝒞 fun Fm _ => LinkG Fm
  spec : Closed 𝒞 fun Fm _ => TuSize Fm → LinkS Fm C0
  wall : Closed 𝒞 fun Fm _ => ChosenWall Fm
  ram : Closed 𝒞 fun Fm _ => TuSize Fm → RamRankF Fm
  pair : Closed 𝒞 fun Fm _ => LevelPairFCyrilumi Fm
  slopes : Closed 𝒞 fun Fm _ => ∀ C5, ChosenQD Fm C5 → LevelPairFCyrilumi Fm → SlopesMF Fm
  places : Closed 𝒞 fun Fm _ => TuSize Fm → NuFullF Fm → J.MuRank Fm → LinkG Fm → LinkMu Fm → PlacesF Fm
  losses : Closed 𝒞 fun Fm _ => ∀ Cb, 0 < Cb → ChosenTT Fm → ChosenBad Fm Cb → LinkG Fm → LossesSmallSharesCyrilumi Fm
```

Un essai distinct, `Cyrilumi.Reduction.rh_of_earlier`, conserve les hypothèses fortes `CountF` et `LinkDIV`. Il permet de contrôler le raccord avec l’ancienne présentation. L’économie d’hypothèses porte sur les énoncés réduits et n’établit pas à elle seule une économie dans la construction des objets.

## 5. Contrôles effectués et périmètre

**Calcul numérique public.** [CyrilumiConcentration.lean](CyrilumiConcentration.lean) contient `budget_iff`, `each_with_budget`, `saturation` et `sharp`. Les quatre théorèmes ont été compilés et le module a été rejoué par `leanchecker`. Après avoir compilé [CyrilumiEcarts.lean](CyrilumiEcarts.lean) et placé ses dépendances et le répertoire courant dans `LEAN_PATH`, utiliser Lean 4.33.1.

```console
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiConcentration.olean CyrilumiConcentration.lean
leanchecker --verbose CyrilumiConcentration
```

**Réduction sur la phase V.** Les théorèmes locaux `Cyrilumi.BudgetFinal.rh_of_families` et `Cyrilumi.BudgetFinal.rh_of_design` sont compilés et leur module a été rejoué. Le dernier énoncé s’écrit, dans les espaces de noms du dossier de travail,

```lean
def contextOne (𝒟 : FamClass) (la : ℝ) : Prop :=
  ∀ {eps : ℝ} (Fm : FamP eps), 𝒟 Fm → EFamC (Level.cyc PChar.one) Fm.toFamCore ∧
    Fm.toFamCore.Windows la ∧ HypV Fm.toFamCore

theorem rh_of_design (𝒟 : FamClass) (la Cabs C0 : ℝ)
    (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0)
    (ctx : contextOne 𝒟 la) (design : DesignExists 𝒟 C0)
    (s : Estimates (Ready 𝒟 C0) Cabs C0) : RiemannHypothesis :=
  rh_of_families (families_of_design 𝒟 la Cabs C0 hla hCabs hC0 ctx design s)
```

[AuditBudget.lean](AuditBudget.lean) suit le terme de preuve de `rh_of_design` à travers 22 modules nommés. Le second parcours inspecte aussi les types et suit les modules dont les noms commencent par `Formalism`, `Development` ou `ReciprocityTheory`. Il retrouve `DesignExists`, `DivisionBudget`, `LevelPairFCyrilumi`, `quotientCost`, `frameMean` et `TheoremFWithTail`. Il ne rencontre notamment ni `CountF`, ni `LinkDIV`, ni l’ancien `ChainTied`. Le [journal de contrôle](CONTROLE-REDUCTION.md) donne les résultats, y compris les signatures complètes. Ce parcours vérifie l’emploi de déclarations nommées dans le périmètre indiqué. Il ne prouve pas l’indépendance logique de toutes les propositions.

Les contrôles d’axiomes indiquent seulement `propext`, `Classical.choice` et `Quot.sound`. Les prémisses d’un théorème conditionnel restent des paramètres même lorsque la liste des axiomes est standard.

**Limites de reproduction.** Le contrôle de dépendances exige le module de travail `BudgetFinal`, avec les adaptations de la preuve longue et les fichiers de phase V. Le présent dépôt contient la note, le calcul numérique et la trace de contrôle. Il ne suffit pas à lui seul pour reconstruire les modules de travail. Les dépendances précompilées n’ont pas toutes été rejouées. Les vérifications externes des preuves de référence ne s’étendent pas à CYRILUMI. Aucune priorité sur une méthode générale, ni simplification des deux éditions courtes, n’est revendiquée.
