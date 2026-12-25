# H9 · Contrôle du transfert par les réseaux de lignes

CYRILUMI · 25 décembre 2026 · Lean 4.33.1

Cyril Szymanski avec ChatGPT et Codex. Voir les [combinaisons](H9-combinaisons.md) et la [réduction par familles](H9-lignes.md). Les cinq modules CYRILUMI ont été compilés et relus. Huit modules supplémentaires de la version ab0b7522 de la preuve longue ont été compilés comme dépendances. Les relectures ci-dessous portent sur nos cinq modules.

## Axiomes

Extraits des journaux, avec les listes d’axiomes regroupées sur une ligne. Les prémisses d’une implication sont visibles dans son type. Une liste d’axiomes standard ne prouve pas ses prémisses.

```text
CyrilumiCombinaisons
'Cyrilumi.QuotientHN.span_ev' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.QuotientHN.rank_in_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.QuotientHN.step_span_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.QuotientHN.count_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.QuotientHN.transport_span' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiSeparation
'Cyrilumi.Blocs.slice_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.separate' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiRecollement
'Cyrilumi.Blocs.descend' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.sq_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.height_simple' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiLignes
'Cyrilumi.Blocs.rows_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.rows_grid_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.rows_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.rows_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiFamilleLignes
'Cyrilumi.Passage.four_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.five_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.rows_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.division_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.rows_to_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.rh_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Relectures

```text
leanchecker.exe --verbose CyrilumiCombinaisons
replaying CyrilumiCombinaisons
Exit = 0 | 64.2 s

leanchecker.exe --verbose CyrilumiSeparation
replaying CyrilumiSeparation
Exit = 0 | 64.6 s

leanchecker.exe --verbose CyrilumiRecollement
replaying CyrilumiRecollement
Exit = 0 | 64.9 s

leanchecker.exe --verbose CyrilumiLignes
replaying CyrilumiLignes
Exit = 0 | 64.9 s

leanchecker.exe --verbose CyrilumiFamilleLignes
replaying CyrilumiFamilleLignes
Exit = 0 | 72.5 s
```

## Deux parcours des dépendances

[AuditLignes.lean](AuditLignes.lean) vérifie un premier parcours depuis `rh_of_rows` en suivant les corps des déclarations d’une liste déterminée de modules. Il exige que les étapes de séparation, de recollement et de hauteur soient effectivement utilisées. La vérification négative porte uniquement sur les appels indiqués et sur les chemins explorés.

Le second parcours inclut aussi les types et plusieurs espaces de noms de la preuve longue. Il contrôle notamment que les preuves de représentation sont atteintes. Ce parcours n’est pas une analyse de toutes les équivalences mathématiques possibles. La non-apparition du nom d’un théorème ne garantit pas l’indépendance logique vis-à-vis de son contenu. Les résultats sont donnés ci-dessous à partir de la première ligne de contrôle.

```text
Used in proof Cyrilumi.BudgetFinal.rows_to_remaining
Used in proof Cyrilumi.BudgetFinal.division_of_rows
Used in proof Cyrilumi.Passage.rows_bound
Used in proof Cyrilumi.Passage.rows_envelope
Used in proof Cyrilumi.Passage.rows_signed
Used in proof Cyrilumi.Passage.sandwich
Used in proof Cyrilumi.Variation.two_sided
Used in proof Cyrilumi.Blocs.rows_total
Used in proof Cyrilumi.Blocs.separate
Used in proof Cyrilumi.Blocs.descend
Used in proof Cyrilumi.Blocs.height_simple
Used in proof Cyrilumi.Passage.height_column
Used in proof Cyrilumi.QuotientHN.transport_span
Used in proof Cyrilumi.QuotientHN.step_span_rank
Used in proof Cyrilumi.QuotientHN.image_step
Used in proof Cyrilumi.QuotientHN.quotientCost_primal
Used in proof Cyrilumi.QuotientHN.base_via_tests
Used in proof Cyrilumi.QuotientHN.count_from_tests
Used in proof Cyrilumi.QuotientHN.kappa_count
Used in proof Cyrilumi.BudgetFinal.path_before
Used in proof Cyrilumi.BudgetFinal.stable
Used in proof Cyrilumi.BudgetFinal.final_from_path
Used in proof Cyrilumi.BudgetFinal.rh_of_route
Used in proof Cyrilumi.BudgetFinal.rh_of_aggregate
Used in proof Cyrilumi.BudgetFinal.rh_of_volume
Used in proof Cyrilumi.BudgetFinal.rh_of_design
Used in proof Cyrilumi.BudgetFinal.rh_of_families
Used in proof Formalism.MainNotions.Lnk.linkCoreBudget
Used in proof Cyrilumi.PhaseV.model_budget_each
Used in proof Cyrilumi.Translates.each_with_budget
Used in proof UpperTheory.Comparison₂.zeroFreeOn_of_chainTied
Used in proof Formalism.riemannHypothesis_of_zero_free_halfPlane
No call along audited paths to Cyrilumi.BudgetFinal.rh_of_before
No call along audited paths to Cyrilumi.BudgetFinal.division_before
No call along audited paths to Cyrilumi.Passage.four_mean
No call along audited paths to Cyrilumi.Passage.five_budget
No call along audited paths to Cyrilumi.Passage.rows_grid_cap
No call along audited paths to Cyrilumi.Passage.test_envelope
No call along audited paths to Cyrilumi.QuotientHN.cost_from_maps
No call along audited paths to Cyrilumi.Passage.signed_from_other
No call along audited paths to Cyrilumi.Passage.clean_zero
No call along audited paths to Cyrilumi.Passage.grid_clean
No call along audited paths to Cyrilumi.Passage.optimal
No call along audited paths to Cyrilumi.QuotientHN.base_zero
No call along audited paths to Cyrilumi.PhaseV.full_cost_old
No call along audited paths to Cyrilumi.QuotientHN.quotient_zero_of_fifth
No call along audited paths to Cyrilumi.PhaseV.quotient_zero_of_fifth
Reached in project traversal Cyrilumi.BudgetFinal.RowsBudget
Reached in project traversal Cyrilumi.BudgetFinal.Available
Reached in project traversal Cyrilumi.Blocs.Rows
Reached in project traversal Formalism.IndefR.LatticeTransfer.core_of
Reached in project traversal Formalism.IndefR.LatticeTransfer.metric
Reached in project traversal Formalism.IndefR.LatticeTransfer.idemE
Reached in project traversal Formalism.IndefR.LatticeTransfer.idemP_of
Reached in project traversal Cyrilumi.Passage.OfferedRows
Reached in project traversal Cyrilumi.Passage.envelope
Reached in project traversal Cyrilumi.Passage.Adapts
Reached in project traversal Cyrilumi.Variation.share
Reached in project traversal Formalism.MainNotions.Lnk.DivisionBudget
Reached in project traversal Formalism.L2.Theta.DsigHC
Reached in project traversal Formalism.MainNotions.RT.MassRatioUnderVolume
Reached in project traversal Formalism.MainNotions.RT.GenusMassUnderVolume
Present in project traversal Formalism.MainNotions.LinkDIV = false
Present in project traversal Formalism.MainNotions.LinkDIV_at = false
Present in project traversal Cyrilumi.Passage.HasGrid = false
Present in project traversal Cyrilumi.BudgetFinal.BeforeBudget = false
Present in project traversal Cyrilumi.Passage.clean = false
Cyrilumi.BudgetFinal.rh_of_rows (P : BudgetFinal.Origin) (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ)
  (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : RowsInputs (fun {eps} => P) (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0)
  (hv : ∀ (D : Formalism.BasicNotions.D7), Formalism.MainNotions.RT.GenusMassUnderVolume D)
  (hu : ∀ (D : Formalism.BasicNotions.D7), Formalism.MainNotions.RT.MassRatioUnderVolume D)
  (ha : Available (fun {eps} => P) fun {eps} => 𝒟) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.Passage.optimal {m : ℕ} (p : Fin m → ℝ) (c q z u : ℝ) (hc : 0 ≤ c) (hb : Passage.balanced p c q u) (v : ℝ) :
  Passage.envelope p c q z u ≤ Passage.envelope p c q z v
'Cyrilumi.Passage.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 59.8 s
```

Le calcul repose notamment sur `RowsInputs`, `Available`, les hypothèses de mesure et les données de famille affichées. Le module de raccord et l’audit supposent les adaptations locales de la réduction conditionnelle. Les quatre premiers modules de calcul peuvent être vérifiés indépendamment de ces adaptations avec les dépendances publiques indiquées dans leurs imports.
