# H4 et H9 — Les hypothèses de volume au même point que la division

**CYRILUMI · 25 décembre 2026 · État d’une démonstration conditionnelle**

Cyril Szymanski avec ChatGPT et Codex. Les identités de masse, les formules de degré et les estimations de niveau sont issues de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Cette note précise le raccord à la [division à seuil fixe](H3-H9-cotes.md). La question ouverte dans ce travail est de fournir les données d’une même famille avec les quantificateurs ci-dessous.

## 1. Les trois données ponctuelles

Pour chaque $x>x_1$ et chaque indice $i$ de la famille en $x$, notons $D$ la donnée arithmétique en ce point. On demande

| Condition sur $D$ | Rôle |
|---|---|
| `DefiniteVolumeEqMass` | Le volume d’un espace défini de signature admissible est égal à sa masse de référence. |
| `VolumeRatio₂` | Pour les signatures admissibles de rang au moins trois et chaque signe autorisé, il existe un vecteur de norme signée prescrite et un complément orthogonal avec le rapport de volumes requis. |
| `DsigHC` | À chaque plongement considéré, le degré enregistré coïncide avec la formule de Harish-Chandra du modèle. |

Ces trois conditions sont regroupées dans `MeasuredPoint`. La condition de rapport porte encore sur toutes les signatures indiquées dans sa définition, y compris celles qui pourraient ne pas intervenir dans une descente particulière.

La preuve de `route_of_measured` emploie la formule du cas défini, la descente d’un rang et l’identité des degrés. La [perte agrégée](H4-descente.md) peut alors être prise égale à zéro. Cette voie est suffisante. La condition agrégée d’origine peut aussi être utile lorsque les trois identités exactes ne sont pas toutes disponibles.

## 2. Deux bornes avec la même constante

Pour $0<\varepsilon<1/52$, la minoration de Vandermonde et la borne de taille supérieure des colonnes donnent les deux inégalités de niveau avec

$$
C'=\max(\max(C,C_{Tu}),0)+2,
\qquad x\ge\max(t,3,x_1+1).
$$

Ici $C$ est fourni par la minoration et $t$ est le seuil de `TuSize`. Dans `pair_bounds_of_measured`, seule la seconde composante de la borne de taille intervient pour la majoration. Le contrôle demande la même constante et le même seuil pour tous les indices. La réduction globale emploie également `TuSize` pour la portée de H3.

## 3. Dépendances encore requises

L’extrait suivant reproduit les conditions du module de travail. On cherche $\lambda>1$, des exposants $e_D,e_L$ et un seuil $\varepsilon_1>0$ valables pour toute la plage des petits $\varepsilon$. À chaque $\varepsilon$ la même famille doit fournir H4, les conditions locales de H9 et les autres données arithmétiques. La preuve restreint au besoin le seuil à $\min(\varepsilon_1,1/52)$.

```lean
def MeasuredPoint (D : D7) : Prop :=
  DefiniteVolumeEqMass D ∧ VolumeRatio₂ D ∧ DsigHC D

def inputSides (eD eL la eps : ℝ) : Prop :=
  ∃ (Fm : FamP eps) (CH C5 c6 C0 : ℝ),
    EFamC (Level.cyc PChar.one) Fm.toFamCore ∧ Fm.toFamCore.Windows la ∧
    0 ≤ eD ∧ 0 < CH ∧ 0 ≤ eL ∧ 0 < c6 ∧ 1 ≤ C0 ∧
    (∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, MeasuredPoint (Fm.D x i)) ∧ SlopesMF Fm ∧ SlopesNF Fm ∧ LatF Fm ∧ NodesF Fm ∧
    MatRealF Fm CH ∧ NuFullF Fm ∧ ChosenProviso Fm C0 ∧ ChosenCode Fm C0 CH ∧
    LossFSCyrilumi Fm eL ∧ CharF Fm ∧ WinF Fm ∧ ChosenTT Fm ∧ ChosenQD Fm C5 ∧
    ChosenThin Fm c6 ∧ LinkIRR Fm ∧ TuSize Fm ∧ (∃ A C x₀ : ℝ,
      max A (scalePower Fm.Ct) + 1 ≤ CH ∧ ∀ x ≥ x₀, ∀ i : Fm.Ix x,
        Cyrilumi.Cotes.SidePoint Fm x i A C eD)

def sideFamilies : Prop :=
  ∃ la eD eL ε₁ : ℝ, 1 < la ∧ 0 < ε₁ ∧
    ∀ eps : ℝ, 0 < eps → eps < ε₁ → inputSides eD eL la eps


theorem rh_of_sides (h : sideFamilies) : RiemannHypothesis := by
  obtain ⟨la,eD,eL,ε₁,hla,hε,ar⟩ := h
  apply rh_of_fixed
  refine ⟨la,eD,eL,min ε₁ (1/52),hla,lt_min hε (by norm_num),?_⟩
  intro e hp hs
  obtain ⟨Fm,CH,C5,c6,C0,he,hwin,hD,hCH,hL,h6,h0,meas,hsm,hsn,hl,hn,hmat,hfull,
    hpr,hco,hloss,hchar,hw,htt,hqd,hthin,hi,ht,A,C,x₀,hpow,hsides⟩ := ar e hp (lt_of_lt_of_le hs (min_le_left _ _))
  have hlv := pair_of_measured Fm hp (lt_of_lt_of_le hs (min_le_right _ _)) ht meas
  have hd : FixedDivision Fm eD CH := Cyrilumi.Cotes.fixed_of_sides Fm hpow hsides
  exact ⟨Fm,CH,C5,c6,C0,he,hwin,hD,hCH,hL,h6,h0,hlv,hsm,hsn,hl,hn,hmat,hfull,
    hpr,hco,hloss,hchar,hw,htt,hqd,hthin,hi,ht,hd⟩
```

La conclusion ne fournit aucun témoin de `sideFamilies`. En particulier, ni les conditions de volume, ni les familles portant les représentations et les estimations de pente, ni l’ensemble des hypothèses de construction et de perte ne sont déduits ici des seules entrées arithmétiques. **Nous ne disposons pas d’une démonstration complète de l’hypothèse de Riemann par cette voie.**

## 4. Variante à somme signée

Dans une seconde réduction, seule la condition du côté de base change. On remplace `SidePoint` par [DirectPoint](CyrilumiDivisionDirecte.lean) et `fixed_of_sides` par `fixed_of_direct`. Les conditions de volume et les quantificateurs restent identiques. La [comparaison](H3-H9-somme-locale.md) donne `SidePoint → DirectPoint` avec les mêmes paramètres et les mêmes applications.

Le second parcours part de `rh_of_direct`. Il passe par la somme locale `IndefRows.stepB`. Les déclarations `IndefSide.boundsMu` et `slope_bounds` ne figurent pas dans ce deuxième parcours, bien que leurs modules soient chargés. Leur utilisation pour comparer les bornes constitue une étape distincte.

## 5. Contrôle de travail

Ces extraits ont été compilés dans l’environnement de travail de CYRILUMI, avec les adaptations locales de la formalisation de référence. Les définitions et les résultats de contrôle sont donnés pour lecture. Plusieurs imports de cette réduction restent locaux. La reproduction à partir des seuls fichiers publics est limitée aux calculs dont les dépendances sont disponibles, notamment le [calcul sur les côtés](CONTROLE-COTES.md).

Le premier parcours part de `rh_of_sides`. Il suit les types et les corps disponibles dans les modules de travail désignés par [le script](AuditReductionCotes.lean), les modules de CYRILUMI et les dépendances chargées sous Formalism, Development et ReciprocityTheory. Le [second script](AuditReductionDirecte.lean) adapte ce parcours à la variante directe. Les résultats d’absence se limitent à ce périmètre. La relecture des deux modules utilise les imports extérieurs précompilés. La liste des axiomes techniques ne répertorie pas les hypothèses mathématiques des énoncés.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o PisteNiveau.olean PisteNiveau.lean
'Cyrilumi.CreditFinal.route_of_measured' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.pair_bounds_of_measured' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.pair_of_measured' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.pair_of_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 40.2 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o ReductionCotes.olean ReductionCotes.lean
'Cyrilumi.CreditFinal.rh_of_sides' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 39.8 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean PisteNiveau ReductionCotes
Lecture de PisteNiveau
Lecture de ReductionCotes
Socle extérieur, 11316 modules. Aucun module cible déjà chargé.
OK PisteNiveau | déclarations soumises 5 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK ReductionCotes | déclarations soumises 3 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 2 modules.

Exit = 0 | 23.0 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditReductionCotes.olean AuditReductionCotes.lean
Outside project traversal Formalism.L2.Indef.IndefExtra.fun0
Outside project traversal Formalism.L2.Indef.IndefData.FUN
Outside project traversal Formalism.L2.Indef.IndefCore
Outside project traversal Formalism.MainNotions.LinkDIV
Outside project traversal Formalism.MainNotions.LinkDIV_at
Outside project traversal Formalism.MainNotions.Lnk.CountF
Outside project traversal Formalism.MainNotions.Lnk.Count_at
Outside project traversal Formalism.MainNotions.Lnk.Mod.data_HComp
Outside project traversal Formalism.MainNotions.Lnk.Mod.data_HHBound
Outside project traversal Formalism.MainNotions.Lnk.Mod.data_Count5
Outside project traversal Formalism.MainNotions.ChainTied
Outside project traversal Formalism.HN.TheoremFSharpRational
Outside project traversal Formalism.MainNotions.Lnk.moyenne_of_majorant
Outside project traversal Cyrilumi.PhaseV.frameMean
Outside project traversal Cyrilumi.PhaseV.full_cost_old
Outside project traversal Cyrilumi.PhaseV.record_comparison
Reached in project traversal Cyrilumi.Cotes.fixed_of_sides
Reached in project traversal Cyrilumi.Cotes.BasePlaces.dual_le
Reached in project traversal Cyrilumi.Cotes.SideMaps
Reached in project traversal Cyrilumi.Cotes.SidePoint
Reached in project traversal Formalism.DivisorInequality.slope_bounds
Reached in project traversal Cyrilumi.CreditFinal.pair_of_measured
Reached in project traversal Cyrilumi.CreditFinal.route_of_measured
Reached in project traversal Cyrilumi.CreditFinal.MeasuredPoint
Reached in project traversal Cyrilumi.CreditFinal.rh_of_fixed
Reached in project traversal Formalism.MainNotions.Lnk.DivisionCredit
Reached in project traversal Formalism.MainNotions.Lnk.LevelPairFCyrilumi
Reached in project traversal Cyrilumi.CreditFinal.FixedDivision
Reached in project traversal Cyrilumi.Portee.SourceBound
Reached in project traversal Cyrilumi.Paliers.StepCheck
Reached in project traversal Cyrilumi.QuotientHN.quotientCost
Reached in project traversal Cyrilumi.PhaseV.creditAt
Reached in project traversal Formalism.HN.TheoremFWithTail
'Cyrilumi.CreditFinal.rh_of_sides' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 44.1 s
```

### Variante directe

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o ReductionDirecte.olean ReductionDirecte.lean
'Cyrilumi.CreditFinal.rh_of_direct' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 39.1 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditReductionDirecte.olean AuditReductionDirecte.lean
Outside project traversal Formalism.DivisorInequality.slope_bounds
Outside project traversal Formalism.L2.Indef.IndefSide.boundsMu
Outside project traversal Formalism.L2.Indef.IndefExtra.fun0
Outside project traversal Formalism.L2.Indef.IndefData.FUN
Outside project traversal Formalism.L2.Indef.IndefCore
Outside project traversal Formalism.MainNotions.LinkDIV
Outside project traversal Formalism.MainNotions.LinkDIV_at
Outside project traversal Formalism.MainNotions.Lnk.CountF
Outside project traversal Formalism.MainNotions.Lnk.Count_at
Outside project traversal Formalism.MainNotions.Lnk.Mod.data_HComp
Outside project traversal Formalism.MainNotions.Lnk.Mod.data_HHBound
Outside project traversal Formalism.MainNotions.Lnk.Mod.data_Count5
Outside project traversal Formalism.MainNotions.ChainTied
Outside project traversal Formalism.HN.TheoremFSharpRational
Outside project traversal Formalism.MainNotions.Lnk.moyenne_of_majorant
Outside project traversal Cyrilumi.PhaseV.frameMean
Outside project traversal Cyrilumi.PhaseV.full_cost_old
Outside project traversal Cyrilumi.PhaseV.record_comparison
Reached in project traversal Cyrilumi.Cotes.fixed_of_direct
Reached in project traversal Cyrilumi.Cotes.BasePlaces.dual_direct
Reached in project traversal Cyrilumi.Cotes.SideMaps
Reached in project traversal Cyrilumi.Cotes.DirectPoint
Reached in project traversal Formalism.L2.Indef.IndefRows.stepB
Reached in project traversal Cyrilumi.CreditFinal.pair_of_measured
Reached in project traversal Cyrilumi.CreditFinal.route_of_measured
Reached in project traversal Cyrilumi.CreditFinal.MeasuredPoint
Reached in project traversal Cyrilumi.CreditFinal.rh_of_fixed
Reached in project traversal Formalism.MainNotions.Lnk.DivisionCredit
Reached in project traversal Formalism.MainNotions.Lnk.LevelPairFCyrilumi
Reached in project traversal Cyrilumi.CreditFinal.FixedDivision
Reached in project traversal Cyrilumi.Portee.SourceBound
Reached in project traversal Cyrilumi.Paliers.StepCheck
Reached in project traversal Cyrilumi.QuotientHN.quotientCost
Reached in project traversal Cyrilumi.PhaseV.creditAt
Reached in project traversal Formalism.HN.TheoremFWithTail
'Cyrilumi.CreditFinal.rh_of_direct' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 44.3 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean ReductionDirecte
Lecture de ReductionDirecte
Socle extérieur, 11319 modules. Aucun module cible déjà chargé.
OK ReductionDirecte | déclarations soumises 3 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 1 modules.

Exit = 0 | 22.8 s
```
