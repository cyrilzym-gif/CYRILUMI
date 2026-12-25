# Journal de la portée uniforme

**CYRILUMI · 25 décembre 2026 · Contrôle local sous Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Les sources arithmétiques sont celles de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Voir la [note sur la portée](H3-H9-portee.md) pour les notations et les instructions de reproduction.

## 1. Contrat mathématique

Voici les définitions de la borne de source et de la portée. L’erreur locale est une hypothèse ponctuelle. L’uniformité du seuil en $x$ vaut pour une constante $C$ fixée.

```lean
def kappaAt (x : ℝ) (i : Fm.Ix x) :=
  DV.meanE (Fm.D x i) (fun e => Real.log ((Fm.X x i).kapR e))

def baseCut (x : ℝ) (i : Fm.Ix x) (A : ℝ) : ℝ :=
  x ^ A * (Fm.L x i).sc.b - kappaAt Fm x i

def Reach (C A CH : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, LocalError (Fm.L x i) C →
    ∀ H : ℝ, 0 ≤ H → ∀ u : (Fm.D x i).what₂.Word,
      sourceValue (Fm.D x i) u - x ^ CH * (Fm.L x i).sc.b ≤ H - baseCut Fm x i A

def SourceBound (C : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, LocalError (Fm.L x i) C →
    ∀ u : (Fm.D x i).what₂.Word,
      sourceValue (Fm.D x i) u - kappaAt Fm x i ≤
        6 * (x ^ scalePower Fm.Ct * (Fm.L x i).sc.b)

def cutoff (x : ℝ) (i : Fm.Ix x) (CH : ℝ) : ℝ :=
  kappaAt Fm x i + 6 * (x ^ scalePower Fm.Ct * (Fm.L x i).sc.b) -
    x ^ CH * (Fm.L x i).sc.b
```

Le théorème public `source_of_family` déduit `SourceBound` de `TuSize`, `SlopesMF`, `SlopesNF` et `LatF`. Le théorème `uniform_test` l’applique au réseau plein avec l’hypothèse de prix au seuil `cutoff`.

## 2. Conditions sur les familles dans la réduction locale

Les termes `SixPieces` et `limitAt` sont donnés en [section 4 du précédent journal](CONTROLE-CREDIT.md). La condition `FixedDivision` distingue le prix sur la fenêtre et la division ordinaire à l’extérieur. Le lemme `fixed_of_base` donne un critère suffisant séparé, `BaseDivision`. Celui-ci demande une estimation de passage au seuil de base pour tous les points requis.

```lean
def FixedDivision (Fm : FamP eps) (e CH : ℝ) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
    SixPieces (Fm.L x i) C e ∧
    (x ∉ Fm.Win → ∀ u, (Fm.D x i).div.RR.muDual ≤ limitAt (Fm.L x i) C e u) ∧
    (x ∈ Fm.Win → ∀ u, (Fm.D x i).div.RR.muDual +
      Cyrilumi.QuotientHN.quotientCost (Fm.D x i) (cutoff Fm x i CH) 0 ≤ limitAt (Fm.L x i) C e u)

def BaseDivision (Fm : FamP eps) (e CH : ℝ) : Prop :=
  ∃ A C x0 : ℝ, max A (scalePower Fm.Ct) + 1 ≤ CH ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x,
    SixPieces (Fm.L x i) C e ∧ ∃ H p : ℝ, 0 ≤ H ∧
      PassageAt (Fm.D x i) (baseCut Fm x i A) H p ∧
      ∀ j, p ≤ limitAt (Fm.L x i) C e j

def inputFixed (eD eL la eps : ℝ) : Prop :=
  ∃ (Fm : FamP eps) (CH C5 c6 C0 : ℝ),
    EFamC (Level.cyc PChar.one) Fm.toFamCore ∧ Fm.toFamCore.Windows la ∧
    0 ≤ eD ∧ 0 < CH ∧ 0 ≤ eL ∧ 0 < c6 ∧ 1 ≤ C0 ∧
    LevelPairFCyrilumi Fm ∧ SlopesMF Fm ∧ SlopesNF Fm ∧ LatF Fm ∧ NodesF Fm ∧
    MatRealF Fm CH ∧ NuFullF Fm ∧ ChosenProviso Fm C0 ∧ ChosenCode Fm C0 CH ∧
    LossFSCyrilumi Fm eL ∧ CharF Fm ∧ WinF Fm ∧ ChosenTT Fm ∧ ChosenQD Fm C5 ∧
    ChosenThin Fm c6 ∧ LinkIRR Fm ∧ TuSize Fm ∧ FixedDivision Fm eD CH

def fixedFamilies : Prop :=
  ∃ la eD eL ε₁ : ℝ, 1 < la ∧ 0 < ε₁ ∧
    ∀ eps : ℝ, 0 < eps → eps < ε₁ → inputFixed eD eL la eps
```

L’énoncé terminal est `fixedFamilies → RiemannHypothesis`. Aucune construction de `fixedFamilies` n'est fournie. Les contrôles de niveau, les paramètres du transfert spectral et l’existence des familles continuent à intervenir. Le calcul du seuil n’établit pas le paiement de la marge.

## 3. Compilations locales

Le fichier de travail `AmontGa.lean` provient de [l’extracteur](extraire_jauges.py). Les deux déclarations de référence sur les jauges sont vérifiées dans cet environnement avec des imports réduits. L’empreinte SHA-256 du fichier de travail généré est `0c99294b63e5070cebd119fc95d3ca4aa08165aeef31ac8f0488b03868fcd86c`. La reconstruction ne porte pas sur l’intégralité du dépôt amont.

Extraits des journaux, avec les commandes, les contrôles d’axiomes et les codes de sortie. Des avertissements de style et de noms obsolètes dans les sources ne figurent pas dans ces extraits.


```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/FourMulQLeCondN.olean Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/FourMulQLeCondN.lean
Exit = 0 | 34.6 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.olean Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean
Exit = 0 | 70.6 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.olean Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/Conclusion1OfGainBoundAll.lean
Exit = 0 | 35.4 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/TsumTruncatedShiftLe.olean Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/TsumTruncatedShiftLe.lean
Exit = 0 | 36.5 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.olean Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/NotSingularOfCentral.lean
Exit = 0 | 45.5 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AmontGa.olean AmontGa.lean
'Formalism.MainNotions.DIV.HookProducts.Row4.ga_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.fo_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Exit = 0 | 44.4 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiHauteurs.olean CyrilumiHauteurs.lean
'Cyrilumi.Portee.source_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Portee.error_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Portee.seven' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 35.2 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiSept.olean CyrilumiSept.lean
'Cyrilumi.Portee.source_of_gauges' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Portee.reach_of_source' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 34.1 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiOrigine.olean CyrilumiOrigine.lean
'Cyrilumi.Portee.step_of_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Portee.cutoff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Portee.price_of_passage' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 33.7 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiJauges.olean CyrilumiJauges.lean
'Cyrilumi.Portee.gauges_of_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Portee.source_of_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Portee.reach_of_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Portee.uniform_test' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 33.1 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiIdentification.olean CyrilumiIdentification.lean
'Cyrilumi.Blocs.identify_target' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 34.4 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiPlaces.olean CyrilumiPlaces.lean
'Cyrilumi.Places.prime_below' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Places.vAdd_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Places.ramw_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Places.sum_supported' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Places.sum_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Places.two_sum_eq_Fo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Places.base_from_places' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 34.2 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o DivisionFixe.olean DivisionFixe.lean
'Cyrilumi.CreditFinal.fixed_of_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.steps_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.rh_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 35.9 s
```

## 4. Relecture commune

Le [script de contrôle](RelecturePortee.lean) vérifie que les modules cibles sont absents de l’environnement initial, puis présente leurs déclarations à Lean.Replay dans l’ordre des dépendances. Les quatre noms déjà présents sont des équations de définitions amont dont le nom finit par eq_1. Aucun nom de l’espace Cyrilumi n’est en double. Les trois modules sur les sommes logarithmiques sont repris directement des sources amont. Les deux modules de hauteur en amont d’AmontGa, FourMulQLeCondN et ConstRankBaseLePolyFourth, ont aussi été soumis séparément à leanchecker. Le module DivisionFixe emploie les adaptations de travail décrites en section 2. La commande de la [note](H3-H9-portee.md) se limite aux modules publics et au fichier produit par extraction. Ce sont des contrôles internes au système Lean, avec dépendances externes compilées.

```text
lean --tstack=131072 -j 2 --run RelecturePortee.lean Formalism.SharpRestriction.GrowthBounds.LogarithmicSums.Conclusion1OfGainBoundAll Formalism.SharpRestriction.GrowthBounds.LogarithmicSums.TsumTruncatedShiftLe Formalism.SharpRestriction.GrowthBounds.LogarithmicSums.NotSingularOfCentral AmontGa CyrilumiHauteurs CyrilumiSept CyrilumiOrigine CyrilumiJauges CyrilumiIdentification CyrilumiPlaces DivisionFixe
Lecture de Formalism.SharpRestriction.GrowthBounds.LogarithmicSums.Conclusion1OfGainBoundAll
Lecture de Formalism.SharpRestriction.GrowthBounds.LogarithmicSums.TsumTruncatedShiftLe
Lecture de Formalism.SharpRestriction.GrowthBounds.LogarithmicSums.NotSingularOfCentral
Lecture de AmontGa
Lecture de CyrilumiHauteurs
Lecture de CyrilumiSept
Lecture de CyrilumiOrigine
Lecture de CyrilumiJauges
Lecture de CyrilumiIdentification
Lecture de CyrilumiPlaces
Lecture de DivisionFixe
Socle extérieur, 11276 modules. Aucun module cible déjà chargé.
OK Formalism.SharpRestriction.GrowthBounds.LogarithmicSums.Conclusion1OfGainBoundAll | déclarations soumises 32 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK Formalism.SharpRestriction.GrowthBounds.LogarithmicSums.TsumTruncatedShiftLe | déclarations soumises 16 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK Formalism.SharpRestriction.GrowthBounds.LogarithmicSums.NotSingularOfCentral | déclarations soumises 67 | noms déjà présents 0 | non sûres ou partielles écartées 0
Nom déjà présent dans le socle ou un module antérieur, Formalism.BasicNotions.Scale.b'.eq_1
Nom déjà présent dans le socle ou un module antérieur, Formalism.BasicNotions.Scale.w''.eq_1
Nom déjà présent dans le socle ou un module antérieur, Formalism.BasicNotions.Scale.X''.eq_1
OK AmontGa | déclarations soumises 66 | noms déjà présents 3 | non sûres ou partielles écartées 0
Nom déjà présent dans le socle ou un module antérieur, Formalism.BasicNotions.SizeData₂.lifts.eq_1
OK CyrilumiHauteurs | déclarations soumises 10 | noms déjà présents 1 | non sûres ou partielles écartées 0
OK CyrilumiSept | déclarations soumises 12 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiOrigine | déclarations soumises 5 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiJauges | déclarations soumises 4 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiIdentification | déclarations soumises 1 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiPlaces | déclarations soumises 13 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK DivisionFixe | déclarations soumises 8 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 11 modules.

Exit = 0 | 23.3 s
```

## 5. Parcours des dépendances

Le [script](AuditFixe.lean) est compilé avec le module de travail DivisionFixe. Le premier parcours suit les corps de déclarations dans 35 modules nommés. Le second inclut les types et suit également les modules chargés dont les noms commencent par Formalism, Development ou ReciprocityTheory. Les lignes qui indiquent une absence concernent uniquement ce périmètre.

La réduction part du prix au seuil fixe. Le passage depuis la base est une voie suffisante contrôlée à part. Les deux calculs sur les places et les changements de coordonnées n’entrent pas dans cette implication. Aucun de ces parcours ne démontre l’existence des familles.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditFixe.olean AuditFixe.lean
Uses Cyrilumi.CreditFinal.rh_of_families
Uses Cyrilumi.CreditFinal.rh_of_steps
Uses Cyrilumi.CreditFinal.steps_of_fixed
Uses Cyrilumi.CreditFinal.steps_iff
Uses Cyrilumi.Blocs.ordinary_of_passage
Uses Cyrilumi.Portee.uniform_test
Uses Cyrilumi.Portee.source_of_family
Uses Cyrilumi.Portee.source_of_gauges
Uses Cyrilumi.Portee.source_bound
Uses Cyrilumi.Portee.error_bound
Uses Cyrilumi.Portee.rank_cost
Uses Cyrilumi.Portee.step_of_source
Uses Cyrilumi.Portee.gauges_of_family
Uses Formalism.MainNotions.DIV.HookProducts.Row4.ga_pow
Uses Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.fo_pow
Uses Formalism.MainNotions.DIV.Proofs.hExpl6_lower_pow
Uses Cyrilumi.Paliers.step_check_iff
Uses Cyrilumi.Paliers.two_minima
Uses Formalism.MainNotions.Lnk.linkCoreCredit
Uses Cyrilumi.PhaseV.model_credit_each
Uses Cyrilumi.QuotientHN.overD_eq_quotientCost
Uses Cyrilumi.QuotientHN.low_sum_eq_quotient
Uses Cyrilumi.PhaseV.model_price_m7
Uses Cyrilumi.PhaseV.model_credit_m7
Uses Cyrilumi.PhaseV.record_tail
Uses Cyrilumi.PhaseV.ramified_tail
Uses Cyrilumi.PhaseV.flat_tail
Uses Formalism.HN.frame_centered_tail
Uses Formalism.HN.TheoremFWithTail
Uses Cyrilumi.Tail.clipped_mean
Uses Cyrilumi.PhaseV.arithmetic_inputs
Uses Cyrilumi.PhaseV.centered_window
Uses UpperTheory.Comparison₂.zeroFreeOn_of_chainTied
Uses UpperTheory.Comparison₂.tiedCore_of_chainTied
Uses UpperTheory.Comparison₂.core_gm_cyr
Uses Deduction.ch_top_cyr
Uses Deduction.ch_core
Uses Formalism.riemannHypothesis_of_zero_free_halfPlane
No call along audited paths to Cyrilumi.CreditFinal.of_points
No call along audited paths to Cyrilumi.CreditFinal.point_to_step
No call along audited paths to Cyrilumi.PhaseV.floor_frame
No call along audited paths to Cyrilumi.PhaseV.model_tail_m7
No call along audited paths to Cyrilumi.PhaseV.quotient_zero_of_fifth
No call along audited paths to Formalism.MainNotions.Lnk.moyenne_of_majorant
No call along audited paths to Cyrilumi.PhaseV.full_cost_old
No call along audited paths to Formalism.MainNotions.Lnk.linkCoreCyrilumi
No call along audited paths to Formalism.MainNotions.Lnk.linkCoreMoyen
No call along audited paths to Cyrilumi.PhaseV.model_full_each
No call along audited paths to Formalism.MainNotions.Lnk.latF
No call along audited paths to Formalism.MainNotions.Lnk.rrRankF_of
No call along audited paths to Formalism.MainNotions.Lnk.matKF_of
No call along audited paths to Formalism.MainNotions.J.linkMu_of_linkDIV
No call along audited paths to Cyrilumi.PhaseV.model_centered_m7
No call along audited paths to Cyrilumi.PhaseV.record_comparison
No call along audited paths to Cyrilumi.PhaseV.model_quotient_assembly
No call along audited paths to Formalism.MainNotions.Lnk.Mod.data_HHBound
No call along audited paths to Formalism.MainNotions.Lnk.Mod.data_HComp
No call along audited paths to Formalism.MainNotions.Lnk.Mod.data_Count5
No call along audited paths to Formalism.HN.TheoremFSharpRational
No call along audited paths to Cyrilumi.centered_m7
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
Reached in project traversal Formalism.MainNotions.Lnk.DivisionCredit
Reached in project traversal Formalism.MainNotions.Lnk.LevelPairFCyrilumi
Reached in project traversal Cyrilumi.CreditFinal.FixedDivision
Reached in project traversal Cyrilumi.Portee.SourceBound
Reached in project traversal Cyrilumi.Paliers.StepCheck
Reached in project traversal Cyrilumi.QuotientHN.quotientCost
Reached in project traversal Cyrilumi.PhaseV.creditAt
Reached in project traversal Formalism.HN.TheoremFWithTail
Cyrilumi.CreditFinal.rh_of_fixed (h : fixedFamilies) : RiemannHypothesis
'Cyrilumi.CreditFinal.rh_of_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.CreditFinal.rh_of_steps (h : stepFamilies) : RiemannHypothesis
'Cyrilumi.CreditFinal.rh_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.CreditFinal.steps_of_fixed {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) {e CH : ℝ}
  (ht : Formalism.MainNotions.TuSize Fm) (hm : SlopesMF Fm) (hn : SlopesNF Fm) (hl : LatF Fm)
  (hfix : FixedDivision Fm e CH) : DivisionStep Fm e CH
Cyrilumi.CreditFinal.steps_iff {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cabs CH : ℝ) :
  DivisionStep Fm Cabs CH ↔ DivisionCredit Fm Cabs CH

Exit = 0 | 42.1 s
```
