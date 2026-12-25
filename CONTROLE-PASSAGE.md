# H4 et H9 · Contrôle du changement de réseaux sources

CYRILUMI · 25 décembre 2026 · Lean 4.33.1

La [note](H4-H9-passage.md) détaille les hypothèses du calcul signé et de sa spécialisation à la grille. Le module de comparaison Changement contient les lignes 25 à 31 de la définition amont, puis les vérifications de l’égalité des opérations et de la projection. Sa source est générée localement.

## Relevés des axiomes

Extraits des journaux des six compilations, avec les listes présentées sur une ligne.

```text
CyrilumiVariation
'Cyrilumi.Variation.support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Variation.two_sided' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Variation.same_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Variation.total' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Variation.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiPassage
'Cyrilumi.Passage.cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.retained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.exact_of_same' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.share_as_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.family' depends on axioms: [propext, Classical.choice, Quot.sound]

Changement
'GlobalTheory.EX.OB.same_change' depends on axioms: [propext, Classical.choice, Quot.sound]
'GlobalTheory.EX.OB.built_projection' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiRemontee
'Cyrilumi.BudgetFinal.stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.path_before' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.division_before' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.prior_to_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.rh_of_before' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiGrille
'Cyrilumi.Passage.clean_of_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.clean_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.charge_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.clean_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.grid_clean' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiFamilleGrille
'Cyrilumi.BudgetFinal.before_of_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.grid_to_prior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.rh_of_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Dépendances

La première partie de [l’audit](AuditPassage.lean) suit les corps de preuves dans 46 modules identifiés. La seconde partie parcourt également les types et les modules chargés sous les préfixes Formalism, Development, ReciprocityTheory et PI. Elle examine la voie de la grille. La présence ou l’absence d’un nom concerne ce parcours et ne démontre pas une indépendance mathématique.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditPassage.olean AuditPassage.lean
Both proofs Cyrilumi.BudgetFinal.rh_of_before
Both proofs Cyrilumi.BudgetFinal.division_before
Both proofs Cyrilumi.BudgetFinal.prior_to_remaining
Both proofs Cyrilumi.BudgetFinal.path_before
Both proofs Cyrilumi.BudgetFinal.stable
Both proofs Cyrilumi.Passage.sandwich
Both proofs Cyrilumi.Passage.retained
Both proofs Cyrilumi.Passage.cost_eq
Both proofs Cyrilumi.Variation.two_sided
Both proofs Cyrilumi.Variation.support
Both proofs Cyrilumi.QuotientHN.overD_eq_quotientCost
Both proofs Cyrilumi.QuotientHN.low_sum_eq_quotient
Both proofs Formalism.MainNotions.StandardLattice.recorded_degree
Both proofs Formalism.MainNotions.StandardLattice.approx_of_measures
Both proofs Formalism.MainNotions.StandardLattice.route_with_credit
Both proofs Cyrilumi.Reserve.uniform
Both proofs Cyrilumi.BudgetFinal.final_from_path
Both proofs Cyrilumi.BudgetFinal.rh_of_route
Grid proof only Cyrilumi.BudgetFinal.grid_to_prior
Grid proof only Cyrilumi.BudgetFinal.before_of_grid
Grid proof only Cyrilumi.Passage.clean_of_grid
Grid proof only Cyrilumi.Passage.grid_clean
Grid proof only Cyrilumi.Passage.clean_zero
Grid proof only Cyrilumi.Passage.charge_eq
Grid proof only Cyrilumi.QuotientHN.quotientCost_primal
Grid proof only Cyrilumi.QuotientHN.base_zero
Grid proof only Cyrilumi.QuotientHN.base_via_tests
Grid proof only Cyrilumi.QuotientHN.degree_from_tests
Grid proof only Cyrilumi.QuotientHN.count_from_tests
Grid proof only Cyrilumi.QuotientHN.kappa_count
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
Reached in project traversal Cyrilumi.BudgetFinal.GridBudget
Reached in project traversal Cyrilumi.BudgetFinal.BeforeBudget
Reached in project traversal Cyrilumi.BudgetFinal.Available
Reached in project traversal Cyrilumi.Passage.HasGrid
Reached in project traversal Cyrilumi.Passage.Adapts
Reached in project traversal Cyrilumi.Passage.rankCharge
Reached in project traversal Cyrilumi.Variation.share
Reached in project traversal Formalism.L2.Theta.DsigHC
Reached in project traversal Formalism.MainNotions.RT.MassRatioUnderVolume
Reached in project traversal Formalism.MainNotions.RT.GenusMassUnderVolume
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
Cyrilumi.BudgetFinal.rh_of_grid (P : BudgetFinal.Origin) (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ)
  (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : GridInputs (fun {eps} => P) (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0)
  (hv : ∀ (D : Formalism.BasicNotions.D7), Formalism.MainNotions.RT.GenusMassUnderVolume D)
  (hu : ∀ (D : Formalism.BasicNotions.D7), Formalism.MainNotions.RT.MassRatioUnderVolume D)
  (ha : Available (fun {eps} => P) fun {eps} => 𝒟) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.BudgetFinal.rh_of_before (P : BudgetFinal.Origin) (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ)
  (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : Prior (fun {eps} => P) (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0)
  (hv : ∀ (D : Formalism.BasicNotions.D7), Formalism.MainNotions.RT.GenusMassUnderVolume D)
  (hu : ∀ (D : Formalism.BasicNotions.D7), Formalism.MainNotions.RT.MassRatioUnderVolume D)
  (ha : Available (fun {eps} => P) fun {eps} => 𝒟) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_before' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.Passage.share_as_rank {R V E : Type} [Ring R] [AddCommGroup V] [_root_.Module R V] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ρ : V →+ E) (L : Submodule R V) (hL : Formalism.HN.IsLat ρ L)
  (s g : ℝ) :
  Variation.share (fun j => 2 * Formalism.HN.slopeList ρ L j + g) s =
    have Q := Formalism.F.quot (Formalism.HN.zl ρ L) (Formalism.HN.zl ρ (Formalism.HN.hnStep ρ L ((s - g) / 2)));
    ↑(Formalism.F.rk Q) / ↑(Formalism.HN.rk ρ L)
'Cyrilumi.Passage.share_as_rank' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 62.1 s
```
