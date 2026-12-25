# Contrôle du passage par doubles classes

**CYRILUMI · 25 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. [Note mathématique](H3-H9-classes.md) · [Formalisation de référence d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522)

## 1. Sept modules publiés

Préparer les dépendances des [types locaux](H9-types-locaux.md) et des [orbites](CONTROLE-ORBITES.md), dont PassageRepresentations via [le script d’extraction](extraire_representations.py). Rendre les modules précompilés accessibles dans LEAN_PATH, puis compiler les sept fichiers dans l’ordre du journal. Les avertissements de style et de variables de section inutilisées sont omis.

La [relecture](RelecturePortee.lean) soumet au noyau les déclarations des sept modules dans un environnement dont ils ont d’abord été exclus. Les imports extérieurs restent précompilés. Les 65 déclarations soumises comprennent 28 théorèmes nommés dans les sources, des définitions et des déclarations produites par Lean. Le relevé individuel des axiomes porte sur 27 théorèmes. La caractérisation de l’appartenance au stabilisateur, `mem_inter`, est incluse dans la relecture du premier module.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiClasses.olean CyrilumiClasses.lean
'Cyrilumi.Cosets.width_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cosets.width_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cosets.width_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cosets.class_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cosets.width_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cosets.sum_cosets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cosets.right_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 44.0 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiTransfertClasses.olean CyrilumiTransfertClasses.lean
'Cyrilumi.Blocs.class_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.class_credit' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 43.5 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiMargeClasses.olean CyrilumiMargeClasses.lean
'Cyrilumi.Blocs.class_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.passage_class' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 42.7 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDivisionClasses.olean CyrilumiDivisionClasses.lean
'Cyrilumi.AmontBase.side_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.passage_class_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.base_division_of_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.fixed_of_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 40.6 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiReleves.olean CyrilumiReleves.lean
'Cyrilumi.Cosets.sum_reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cosets.integral_reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cosets.project_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cosets.from_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 37.7 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiTaillePremiers.olean CyrilumiTaillePremiers.lean
'Cyrilumi.Cotes.Representations.prime_budget_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.prime_budget_of_sizeG' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.sizeG_of_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.prime_budget_of_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.scale_and_levels_of_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.prime_budget_of_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 38.1 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiRaccordClasses.olean CyrilumiRaccordClasses.lean
'Cyrilumi.Cotes.Representations.glued_classes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.class_maps_of_types' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 39.4 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean CyrilumiClasses CyrilumiTransfertClasses CyrilumiMargeClasses CyrilumiDivisionClasses CyrilumiReleves CyrilumiTaillePremiers CyrilumiRaccordClasses
Lecture de CyrilumiClasses
Lecture de CyrilumiTransfertClasses
Lecture de CyrilumiMargeClasses
Lecture de CyrilumiDivisionClasses
Lecture de CyrilumiReleves
Lecture de CyrilumiTaillePremiers
Lecture de CyrilumiRaccordClasses
Socle extérieur, 11281 modules. Aucun module cible déjà chargé.
OK CyrilumiClasses | déclarations soumises 24 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiTransfertClasses | déclarations soumises 2 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiMargeClasses | déclarations soumises 2 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiDivisionClasses | déclarations soumises 18 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiReleves | déclarations soumises 4 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiTaillePremiers | déclarations soumises 8 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiRaccordClasses | déclarations soumises 7 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 7 modules.

Exit = 0 | 23.3 s
```

## 2. Réduction de travail vers l’hypothèse de Riemann

L’implication contrôlée est `classFamilies → RiemannHypothesis`. Aucun témoin de `classFamilies` n’est fourni. Le même objet `Fm` doit satisfaire les hypothèses pour H4, les conditions de division et toutes les autres exigences de `inputClass`. Les paramètres de la famille peuvent dépendre de ε selon les quantificateurs ci-dessous.

Voici les définitions et la preuve dans le contexte de travail. Plusieurs imports de la réduction globale restent locaux. Le dépôt seul ne permet donc pas de rejouer toute cette seconde partie.

```lean
def inputClass (eD eL la eps : ℝ) : Prop :=
  ∃ (Fm : FamP eps) (CH C5 c6 C0 : ℝ),
    EFamC (Level.cyc PChar.one) Fm.toFamCore ∧ Fm.toFamCore.Windows la ∧
    0 ≤ eD ∧ 0 < CH ∧ 0 ≤ eL ∧ 0 < c6 ∧ 1 ≤ C0 ∧
    (∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.StandardLattice.HalfInput (Fm.D x i)) ∧ SlopesMF Fm ∧ SlopesNF Fm ∧ LatF Fm ∧ NodesF Fm ∧
    MatRealF Fm CH ∧ NuFullF Fm ∧ ChosenProviso Fm C0 ∧ ChosenCode Fm C0 CH ∧
    LossFSCyrilumi Fm eL ∧ CharF Fm ∧ WinF Fm ∧ ChosenTT Fm ∧ ChosenQD Fm C5 ∧
    ChosenThin Fm c6 ∧ LinkIRR Fm ∧ TuSize Fm ∧ (∃ A C x₀ : ℝ,
      max A (scalePower Fm.Ct) + 1 ≤ CH ∧ ∀ x ≥ x₀, ∀ i : Fm.Ix x,
        Cyrilumi.Cotes.ClassPoint Fm x i A C eD)

def classFamilies : Prop :=
  ∃ la eD eL ε₁ : ℝ, 1 < la ∧ 0 < ε₁ ∧
    ∀ eps : ℝ, 0 < eps → eps < ε₁ → inputClass eD eL la eps


theorem rh_of_classes (h : classFamilies) : RiemannHypothesis := by
  obtain ⟨la,eD,eL,ε₁,hla,hε,ar⟩ := h
  apply rh_of_fixed
  refine ⟨la,eD,eL,min ε₁ (1/52),hla,lt_min hε (by norm_num),?_⟩
  intro e hp hs
  obtain ⟨Fm,CH,C5,c6,C0,he,hwin,hD,hCH,hL,h6,h0,meas,hsm,hsn,hl,hn,hmat,hfull,
    hpr,hco,hloss,hchar,hw,htt,hqd,hthin,hi,ht,A,C,x₀,hpow,hsides⟩ := ar e hp (lt_of_lt_of_le hs (min_le_left _ _))
  have hlv := pair_of_half Fm hp (lt_of_lt_of_le hs (min_le_right _ _)) ht meas
  have hd : FixedDivision Fm eD CH := Cyrilumi.Cotes.fixed_of_classes Fm hpow hsides
  exact ⟨Fm,CH,C5,c6,C0,he,hwin,hD,hCH,hL,h6,h0,hlv,hsm,hsn,hl,hn,hmat,hfull,
    hpr,hco,hloss,hchar,hw,htt,hqd,hthin,hi,ht,hd⟩
```

Le [script de parcours](AuditReductionClasses.lean) suit les constantes des types et des corps disponibles dans les modules énumérés, l’espace de noms Cyrilumi et les modules de préfixes Cyrilumi, Formalism, Development et ReciprocityTheory. Les constats d’absence sont limités à ce parcours. L’ancienne déclaration OrbitMaps n’est même pas importée dans cet environnement.

La réduction passe par `ClassPoint`, `ClassMaps` et `HalfInput`. Les lemmes `from_lifts` et `class_maps_of_types` fournissent des critères suffisants en amont. L’implication finale reçoit déjà les données de transfert et ne les construit pas. La liste des axiomes logiques utilisés ne garantit pas la réalisation des hypothèses.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o ReductionClasses.olean ReductionClasses.lean
'Cyrilumi.CreditFinal.rh_of_classes' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 37.5 s


lean --tstack=131072 -j 2 --run RelecturePortee.lean ReductionClasses
Lecture de ReductionClasses
Socle extérieur, 11328 modules. Aucun module cible déjà chargé.
OK ReductionClasses | déclarations soumises 3 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 1 modules.

Exit = 0 | 30.8 s


lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditReductionClasses.olean AuditReductionClasses.lean
OrbitMaps imported: false
Outside project traversal Cyrilumi.Blocs.orbit_credit
Outside project traversal Cyrilumi.Cotes.OrbitMaps
Outside project traversal Cyrilumi.Blocs.index_credit
Outside project traversal Cyrilumi.Blocs.almost_constant
Outside project traversal Cyrilumi.Cotes.SideMaps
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
Reached in project traversal Cyrilumi.Cotes.fixed_of_classes
Reached in project traversal Cyrilumi.Cotes.BasePlaces.dual_direct
Reached in project traversal Cyrilumi.Cotes.ClassMaps
Reached in project traversal Cyrilumi.Blocs.class_credit
Reached in project traversal Cyrilumi.Blocs.passage_class
Reached in project traversal Cyrilumi.Cotes.ClassPoint
Reached in project traversal Formalism.L2.Indef.IndefRows.stepB
Reached in project traversal Cyrilumi.CreditFinal.pair_of_half
Reached in project traversal Formalism.MainNotions.StandardLattice.aggregate_via_negative
Reached in project traversal Formalism.MainNotions.StandardLattice.HalfInput
Reached in project traversal Cyrilumi.CreditFinal.rh_of_fixed
Reached in project traversal Formalism.MainNotions.Lnk.DivisionCredit
Reached in project traversal Formalism.MainNotions.Lnk.LevelPairFCyrilumi
Reached in project traversal Cyrilumi.CreditFinal.FixedDivision
Reached in project traversal Cyrilumi.Portee.SourceBound
Reached in project traversal Cyrilumi.Paliers.StepCheck
Reached in project traversal Cyrilumi.QuotientHN.quotientCost
Reached in project traversal Cyrilumi.PhaseV.creditAt
Reached in project traversal Formalism.HN.TheoremFWithTail
'Cyrilumi.CreditFinal.rh_of_classes' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 60.4 s
```
