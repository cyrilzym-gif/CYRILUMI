# H4 · Contrôle de la minoration globale et de la descente

CYRILUMI · 25 décembre 2026 · Lean 4.33.1

La [note](H4-descente.md) précise les quantificateurs et les hypothèses restantes. Les sorties qui suivent concernent les modules locaux et leurs dépendances chargées. Le premier parcours suit les preuves. Le second tient également compte des types dans le périmètre défini par chaque script. Le relevé des noms ne prouve pas l’indépendance mathématique des hypothèses.

## 1. Minoration globale

Sortie de [AuditAgregat.lean](AuditAgregat.lean).

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditAgregat.olean AuditAgregat.lean
Uses Cyrilumi.BudgetFinal.rh_of_volume
Uses Cyrilumi.BudgetFinal.volume_of_aggregate
Uses Formalism.MainNotions.StandardLattice.lower_from_aggregate
Uses Formalism.MainNotions.StandardLattice.adjusted_log
Uses Formalism.MainNotions.StandardLattice.massK_word
Uses Formalism.MainNotions.StandardLattice.levelRowCard_holds
Uses Formalism.HermitianLattices.GenusMassVolumes.log_l_value_field_bound
Uses Formalism.HermitianLattices.GenusMassVolumes.index_ratio_bound
Uses Formalism.LogVandermondeBounds.vandermonde_place_lower_bound
Uses Formalism.MainNotions.GlobalTheoryTheory.JDB.dataB_fam
Uses Cyrilumi.BudgetFinal.rh_of_design
Uses Cyrilumi.BudgetFinal.rh_of_prior
Uses Cyrilumi.BudgetFinal.pair_of_lower
Uses Cyrilumi.BudgetFinal.pair_lower_at
Uses Cyrilumi.BudgetFinal.slopes_from_upper
Uses Cyrilumi.BudgetFinal.slopes_field
Uses Cyrilumi.BudgetFinal.rh_of_families
Uses Cyrilumi.BudgetFinal.families_of_design
Uses Formalism.MainNotions.Lnk.linkCoreBudget
Uses Cyrilumi.PhaseV.model_budget_each
Uses Formalism.MainNotions.Lnk.latPieces
Uses Formalism.MainNotions.Lnk.rankPieces
Uses Formalism.MainNotions.Lnk.matKPieces
Uses Formalism.MainNotions.Lnk.linkMuPieces
Uses UpperTheory.Top.divinN_of_hypV
Uses Cyrilumi.PhaseV.overD_eq_quotientCost
Uses Cyrilumi.PhaseV.floor_frame
Uses Cyrilumi.PhaseV.low_sum_eq_quotient
Uses Cyrilumi.PhaseV.model_tail_m7
Uses Cyrilumi.PhaseV.record_tail
Uses Cyrilumi.PhaseV.ramified_tail
Uses Cyrilumi.PhaseV.flat_tail
Uses Formalism.HN.frame_centered_tail
Uses Formalism.HN.TheoremFWithTail
Uses Cyrilumi.Tail.clipped_mean
Uses Cyrilumi.PhaseV.arithmetic_inputs
Uses Cyrilumi.PhaseV.centered_window
Uses Cyrilumi.Translates.each_with_budget
Uses Cyrilumi.Translates.budget_iff
Uses UpperTheory.Comparison₂.zeroFreeOn_of_chainTied
Uses UpperTheory.Comparison₂.tiedCore_of_chainTied
Uses UpperTheory.Comparison₂.core_gm_cyr
Uses Deduction.ch_top_cyr
Uses Deduction.ch_core
Uses Formalism.riemannHypothesis_of_zero_free_halfPlane
No call along audited paths to Cyrilumi.BudgetFinal.rh_of_mass
No call along audited paths to Formalism.MainNotions.StandardLattice.mass_band_product
No call along audited paths to Formalism.MainNotions.StandardLattice.aggregate_of_band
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
Outside project traversal Formalism.MainNotions.StandardLattice.MassBand
Outside project traversal Formalism.MainNotions.StandardLattice.DstarLow
Outside project traversal Formalism.MainNotions.StandardLattice.MassRatio₂
Outside project traversal Formalism.MainNotions.StandardLattice.PartFourSectionBData
Outside project traversal Formalism.MainNotions.StandardLattice.VandermondeVariationBound
Outside project traversal Formalism.MainNotions.StandardLattice.PartFiveFamilyBounds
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
Outside project traversal Cyrilumi.PhaseV.full_cost_old
Outside project traversal Cyrilumi.PhaseV.record_comparison
Reached in project traversal Formalism.MainNotions.StandardLattice.Aggregate
Reached in project traversal Formalism.MainNotions.StandardLattice.referenceMass
Reached in project traversal Formalism.MainNotions.StandardLattice.scaleError
Reached in project traversal Cyrilumi.BudgetFinal.VolumeLower
Reached in project traversal Formalism.MainNotions.flipTwoThree.LevelUpper
Reached in project traversal Formalism.MainNotions.Lnk.DivisionBudget
Reached in project traversal Formalism.MainNotions.Lnk.LevelPairFCyrilumi
Reached in project traversal Formalism.MainNotions.DesignExists
Reached in project traversal Cyrilumi.PhaseV.quotientCost
Reached in project traversal Cyrilumi.PhaseV.frameMean
Reached in project traversal Formalism.HN.TheoremFWithTail
Cyrilumi.BudgetFinal.rh_of_aggregate (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ) (hla : 1 < la)
  (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : AggregateEstimates (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.BudgetFinal.rh_of_volume (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ) (hla : 1 < la)
  (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : VolumeEstimates (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.BudgetFinal.rh_of_design (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ) (hla : 1 < la)
  (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : Estimates (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_design' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.BudgetFinal.rh_of_families (h : families) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_families' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 58.0 s
```

## 2. Descente sur les signatures

Sortie de [AuditRoute.lean](AuditRoute.lean).

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditRoute.olean AuditRoute.lean
Uses Cyrilumi.BudgetFinal.rh_of_aggregate
Uses Cyrilumi.BudgetFinal.aggregate_from_route
Uses Formalism.MainNotions.StandardLattice.aggregate_via_route
Uses Formalism.MainNotions.StandardLattice.volume_via_route
Uses Cyrilumi.Descente.descend
Uses Cyrilumi.Descente.combine
Uses Cyrilumi.BudgetFinal.rh_of_volume
Uses Cyrilumi.BudgetFinal.volume_of_aggregate
Uses Formalism.MainNotions.StandardLattice.lower_from_aggregate
Uses Formalism.MainNotions.StandardLattice.adjusted_log
Uses Formalism.MainNotions.StandardLattice.massK_word
Uses Formalism.MainNotions.StandardLattice.levelRowCard_holds
Uses Formalism.HermitianLattices.GenusMassVolumes.log_l_value_field_bound
Uses Formalism.HermitianLattices.GenusMassVolumes.index_ratio_bound
Uses Formalism.LogVandermondeBounds.vandermonde_place_lower_bound
Uses Formalism.MainNotions.GlobalTheoryTheory.JDB.dataB_fam
Uses Cyrilumi.BudgetFinal.rh_of_design
Uses Cyrilumi.BudgetFinal.rh_of_prior
Uses Cyrilumi.BudgetFinal.pair_of_lower
Uses Cyrilumi.BudgetFinal.pair_lower_at
Uses Cyrilumi.BudgetFinal.slopes_from_upper
Uses Cyrilumi.BudgetFinal.slopes_field
Uses Cyrilumi.BudgetFinal.rh_of_families
Uses Cyrilumi.BudgetFinal.families_of_design
Uses Formalism.MainNotions.Lnk.linkCoreBudget
Uses Cyrilumi.PhaseV.model_budget_each
Uses Formalism.MainNotions.Lnk.latPieces
Uses Formalism.MainNotions.Lnk.rankPieces
Uses Formalism.MainNotions.Lnk.matKPieces
Uses Formalism.MainNotions.Lnk.linkMuPieces
Uses UpperTheory.Top.divinN_of_hypV
Uses Cyrilumi.PhaseV.overD_eq_quotientCost
Uses Cyrilumi.PhaseV.floor_frame
Uses Cyrilumi.PhaseV.low_sum_eq_quotient
Uses Cyrilumi.PhaseV.model_tail_m7
Uses Cyrilumi.PhaseV.record_tail
Uses Cyrilumi.PhaseV.ramified_tail
Uses Cyrilumi.PhaseV.flat_tail
Uses Formalism.HN.frame_centered_tail
Uses Formalism.HN.TheoremFWithTail
Uses Cyrilumi.Tail.clipped_mean
Uses Cyrilumi.PhaseV.arithmetic_inputs
Uses Cyrilumi.PhaseV.centered_window
Uses Cyrilumi.Translates.each_with_budget
Uses Cyrilumi.Translates.budget_iff
Uses UpperTheory.Comparison₂.zeroFreeOn_of_chainTied
Uses UpperTheory.Comparison₂.tiedCore_of_chainTied
Uses UpperTheory.Comparison₂.core_gm_cyr
Uses Deduction.ch_top_cyr
Uses Deduction.ch_core
Uses Formalism.riemannHypothesis_of_zero_free_halfPlane
No call along audited paths to Formalism.MainNotions.StandardLattice.oneStep_of_second
No call along audited paths to Cyrilumi.BudgetFinal.rh_of_mass
No call along audited paths to Formalism.MainNotions.StandardLattice.mass_band_product
No call along audited paths to Formalism.MainNotions.StandardLattice.aggregate_of_band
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
Outside project traversal Formalism.MainNotions.StandardLattice.Conclusion2
Outside project traversal Formalism.MainNotions.StandardLattice.MassBand
Outside project traversal Formalism.MainNotions.StandardLattice.DstarLow
Outside project traversal Formalism.MainNotions.StandardLattice.MassRatio₂
Outside project traversal Formalism.MainNotions.StandardLattice.PartFourSectionBData
Outside project traversal Formalism.MainNotions.StandardLattice.VandermondeVariationBound
Outside project traversal Formalism.MainNotions.StandardLattice.PartFiveFamilyBounds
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
Outside project traversal Cyrilumi.PhaseV.full_cost_old
Outside project traversal Cyrilumi.PhaseV.record_comparison
Reached in project traversal Formalism.MainNotions.StandardLattice.RouteInput
Reached in project traversal Formalism.MainNotions.StandardLattice.Aggregate
Reached in project traversal Formalism.MainNotions.StandardLattice.referenceMass
Reached in project traversal Formalism.MainNotions.StandardLattice.scaleError
Reached in project traversal Cyrilumi.BudgetFinal.VolumeLower
Reached in project traversal Formalism.MainNotions.flipTwoThree.LevelUpper
Reached in project traversal Formalism.MainNotions.Lnk.DivisionBudget
Reached in project traversal Formalism.MainNotions.Lnk.LevelPairFCyrilumi
Reached in project traversal Formalism.MainNotions.DesignExists
Reached in project traversal Cyrilumi.PhaseV.quotientCost
Reached in project traversal Cyrilumi.PhaseV.frameMean
Reached in project traversal Formalism.HN.TheoremFWithTail
Cyrilumi.BudgetFinal.rh_of_route (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ) (hla : 1 < la) (hCabs : 0 ≤ Cabs)
  (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : RouteEstimates (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_route' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.BudgetFinal.rh_of_aggregate (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ) (hla : 1 < la)
  (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : AggregateEstimates (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_aggregate' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.BudgetFinal.rh_of_volume (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ) (hla : 1 < la)
  (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : VolumeEstimates (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_volume' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.BudgetFinal.rh_of_design (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ) (hla : 1 < la)
  (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : Estimates (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_design' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.BudgetFinal.rh_of_families (h : families) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_families' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 57.7 s
```
