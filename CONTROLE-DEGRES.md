# H4 · Contrôle des degrés et des volumes

CYRILUMI · 25 décembre 2026 · Lean 4.33.1

La [note](H4-degres.md) précise les deux implications et leurs conditions. Les présences et absences portent sur les dépendances parcourues par [AuditDegres.lean](AuditDegres.lean). La lecture des noms ne prouve pas l’indépendance mathématique des hypothèses.

## Relevés des axiomes

Extraits des six journaux de compilation, avec les listes présentées sur une ligne.

```text
EcartDegre
'Formalism.MainNotions.StandardLattice.sufficient_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.line_param_harish_chandra' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.formal_degree_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]

Orthogonalite
'Formalism.MainNotions.BridgeCSchur.fdeg_of_DS' depends on axioms: [propext, Classical.choice, Quot.sound]
'PI.UnitaryGroupMassFormula.HCFdegRGap.dsigEx_at' depends on axioms: [propext, Classical.choice, Quot.sound]

Mesures
'Formalism.MainNotions.RT.volTie_of_realTied' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.volumeMass_of_unfolding' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiReserve
'Cyrilumi.Reserve.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Reserve.factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Reserve.minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Reserve.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiDegres
'Formalism.MainNotions.StandardLattice.exact_degree_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.exact_degree_fam' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.realize_credit' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiRealisation
'Formalism.MainNotions.StandardLattice.route_with_credit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.recorded_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.approx_of_measures' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.rh_of_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.rh_of_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Audit des deux implications

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditDegres.olean AuditDegres.lean
Only in recorded proof Cyrilumi.BudgetFinal.path_recorded
Only in recorded proof Formalism.MainNotions.StandardLattice.recorded_degree
Only in recorded proof Formalism.MainNotions.StandardLattice.approx_of_measures
Only in recorded proof Formalism.MainNotions.StandardLattice.start_of_definite
Only in recorded proof Formalism.MainNotions.StandardLattice.oneStep_of_second
Only in recorded proof Formalism.MainNotions.StandardLattice.volumeMass_of_unfolding
Only in recorded proof Formalism.MainNotions.RT.volTie_of_realTied
Only in gap proof Cyrilumi.BudgetFinal.path_gaps
Only in gap proof Formalism.MainNotions.StandardLattice.exact_degree_fam
Only in gap proof Formalism.MainNotions.StandardLattice.exact_degree_at
Only in gap proof Formalism.MainNotions.StandardLattice.sufficient_gap
Only in gap proof Formalism.MainNotions.StandardLattice.sufficient_for_both
Only in gap proof Formalism.MainNotions.StandardLattice.formal_degree_of_eq
Only in gap proof Formalism.MainNotions.BridgeCSchur.fdeg_of_DS
Only in gap proof PI.UnitaryGroupMassFormula.HCFdegRGap.dsigEx_at
Both proofs Cyrilumi.BudgetFinal.final_from_path
Both proofs Formalism.MainNotions.StandardLattice.route_with_credit
Both proofs Formalism.MainNotions.StandardLattice.realize_credit
Both proofs Cyrilumi.Reserve.uniform
Both proofs Cyrilumi.Reserve.factor
Both proofs Cyrilumi.BudgetFinal.rh_of_route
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
Formalism.L2.Theta.DsigHC / recorded true / gaps false
Cyrilumi.BudgetFinal.Recorded / recorded true / gaps false
Formalism.MainNotions.RT.MassRatioUnderVolume / recorded true / gaps false
Formalism.MainNotions.RT.GenusMassUnderVolume / recorded true / gaps false
Cyrilumi.BudgetFinal.Approximated / recorded false / gaps true
ReciprocityTheory.ChartRestriction.DS.G2.LargeGapExistence / recorded false / gaps true
PI.UnitaryGroupMassFormula.HCFdegRGap.HCFdegRGap / recorded false / gaps true
Reached in project traversal Formalism.MainNotions.StandardLattice.Conclusion2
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
Cyrilumi.BudgetFinal.rh_of_recorded (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ) (hla : 1 < la)
  (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : Remaining (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0)
  (hv : ∀ (D : Formalism.BasicNotions.D7), Formalism.MainNotions.RT.GenusMassUnderVolume D)
  (hu : ∀ (D : Formalism.BasicNotions.D7), Formalism.MainNotions.RT.MassRatioUnderVolume D)
  (h : Recorded fun {eps} => 𝒟) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_recorded' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.BudgetFinal.rh_of_gaps (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ) (hla : 1 < la) (hCabs : 0 ≤ Cabs)
  (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : Remaining (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0)
  (hEx : ReciprocityTheory.ChartRestriction.DS.G2.LargeGapExistence)
  (hHC : PI.UnitaryGroupMassFormula.HCFdegRGap.HCFdegRGap) (h : Approximated fun {eps} => 𝒟) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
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

Exit = 0 | 75.8 s
```
