# H9 · Contrôle des applications entre réseaux et des coûts des tests

CYRILUMI · 25 décembre 2026 · Lean 4.33.1

La [note](H9-prix.md) donne les hypothèses de l’estimation et du passage aux familles. Le critère de choix d’un seuil optimal est démontré séparément. La réduction n’exige qu’un seuil satisfaisant le budget.

## Relevés des axiomes

Extraits des journaux des quatre compilations, avec les listes présentées sur une ligne.

```text
CyrilumiNiveauxGrille
'Cyrilumi.Passage.clean_from_other' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.charged_from_other' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.signed_from_other' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiColonnes
'Cyrilumi.Passage.single_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.height_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.transfer_columns' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiPrix
'Cyrilumi.Passage.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.example_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Passage.test_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]

CyrilumiFamillePrix
'Cyrilumi.Passage.offered_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.division_of_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.prices_to_remaining' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.BudgetFinal.rh_of_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Dépendances

Les lemmes sur les coordonnées sont vérifiés séparément de la réduction. La première partie de [l’audit](AuditPrix.lean) suit les corps de preuves dans 48 modules identifiés. La seconde partie parcourt également les types et les modules chargés sous les préfixes Formalism, Development, ReciprocityTheory et PI. Elle examine la voie des tests à prix variables. La présence ou l’absence d’un nom concerne ce parcours et ne démontre pas une indépendance mathématique.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditPrix.olean AuditPrix.lean
Used in proof Cyrilumi.BudgetFinal.prices_to_remaining
Used in proof Cyrilumi.BudgetFinal.division_of_prices
Used in proof Cyrilumi.Passage.offered_bound
Used in proof Cyrilumi.Passage.test_envelope
Used in proof Cyrilumi.Passage.signed_from_other
Used in proof Cyrilumi.Passage.sandwich
Used in proof Cyrilumi.Variation.two_sided
Used in proof Cyrilumi.QuotientHN.cost_from_maps
Used in proof Cyrilumi.QuotientHN.transport_total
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
No call along audited paths to Cyrilumi.Passage.clean_zero
No call along audited paths to Cyrilumi.Passage.grid_clean
No call along audited paths to Cyrilumi.Passage.optimal
No call along audited paths to Cyrilumi.QuotientHN.base_zero
No call along audited paths to Cyrilumi.PhaseV.full_cost_old
No call along audited paths to Cyrilumi.QuotientHN.quotient_zero_of_fifth
No call along audited paths to Cyrilumi.PhaseV.quotient_zero_of_fifth
Reached in project traversal Cyrilumi.BudgetFinal.PriceBudget
Reached in project traversal Cyrilumi.BudgetFinal.Available
Reached in project traversal Cyrilumi.Passage.Offered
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
Cyrilumi.BudgetFinal.rh_of_prices (P : BudgetFinal.Origin) (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ)
  (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : PriceInputs (fun {eps} => P) (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0)
  (hv : ∀ (D : Formalism.BasicNotions.D7), Formalism.MainNotions.RT.GenusMassUnderVolume D)
  (hu : ∀ (D : Formalism.BasicNotions.D7), Formalism.MainNotions.RT.MassRatioUnderVolume D)
  (ha : Available (fun {eps} => P) fun {eps} => 𝒟) : RiemannHypothesis
'Cyrilumi.BudgetFinal.rh_of_prices' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.Passage.optimal {m : ℕ} (p : Fin m → ℝ) (c q z u : ℝ) (hc : 0 ≤ c) (hb : Passage.balanced p c q u) (v : ℝ) :
  Passage.envelope p c q z u ≤ Passage.envelope p c q z v
'Cyrilumi.Passage.optimal' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 58.5 s
```
