# Contrôle des moyennes sur les orbites

**CYRILUMI · 25 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Voir la [note sur la moyenne de groupe](H3-H4-H9-orbites.md). Les constructions amont sont celles de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Les commandes supposent que les dépendances de la [somme locale](H3-H9-somme-locale.md) sont prêtes et que le chemin de recherche de Lean contient leurs fichiers compilés.

## 1. Reconstruction des multiplicités

Le [script Python](extraire_representations.py) requiert les sources de la révision indiquée. Il vérifie les empreintes des deux modules lus et de chacun des deux extraits utilisés. Il assemble ces extraits et les lemmes de raccord dans le répertoire courant. Aucune source distante n’est téléchargée par le script. Il refuse de remplacer un fichier différent.

Il faut également avoir compilé le module [PrimeDegreeVariant](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean) et disposer du fichier [IndefiniteEpsilonOperator](https://github.com/leanprover-community/riemann-hypothesis/blob/ab0b7522/src/Formalism/LocalToGlobal/IndefiniteReal/IndefiniteEpsilonOperator.lean) sous son chemin de module. Lancer les commandes depuis la racine de travail où ce chemin est disponible. Les deux appels à Python emploient le même répertoire de sources.

```console
python -B extraire_representations.py chemin/vers/riemann-hypothesis/src
python -B extraire_representations.py chemin/vers/riemann-hypothesis/src --check
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o Formalism/LocalToGlobal/IndefiniteReal/IndefiniteEpsilonOperator.olean Formalism/LocalToGlobal/IndefiniteReal/IndefiniteEpsilonOperator.lean
lean --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o PassageRepresentations.olean PassageRepresentations.lean
```

Résultat du contrôle d’identité du fichier généré, puis extraits des journaux de compilation et de relecture. Seuls les avertissements de style et de variables inutilisées ont été retirés des extraits de compilation.

```text
PassageRepresentations.lean 355 lignes c791e80005a22b611375b4c60b12cc3c676d8e66832c1e369c449685d593a07f

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o Formalism/LocalToGlobal/IndefiniteReal/IndefiniteEpsilonOperator.olean Formalism/LocalToGlobal/IndefiniteReal/IndefiniteEpsilonOperator.lean
Exit = 0 | 62.6 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o PassageRepresentations.olean PassageRepresentations.lean
'Cyrilumi.Cotes.Representations.good_of_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.count_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.reserve_le_of_places' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.scale_and_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.multiplicities' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.target_of_averages' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.side_maps_of_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 44.4 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean Formalism.LocalToGlobal.IndefiniteReal.IndefiniteEpsilonOperator PassageRepresentations
Lecture de Formalism.LocalToGlobal.IndefiniteReal.IndefiniteEpsilonOperator
Lecture de PassageRepresentations
Socle extérieur, 11270 modules. Aucun module cible déjà chargé.
OK Formalism.LocalToGlobal.IndefiniteReal.IndefiniteEpsilonOperator | déclarations soumises 55 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK PassageRepresentations | déclarations soumises 22 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 2 modules.

Exit = 0 | 22.3 s
```

## 2. Moyenne entière, hauteur et division

Les modules [CyrilumiOrbites](CyrilumiOrbites.lean), [CyrilumiMargeOrbites](CyrilumiMargeOrbites.lean), [CyrilumiDivisionOrbites](CyrilumiDivisionOrbites.lean) et [CyrilumiMoyennes](CyrilumiMoyennes.lean) ont été compilés dans cet ordre. Les commandes et les résultats de la relecture suivent.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiOrbites.olean CyrilumiOrbites.lean
'_private.CyrilumiOrbites.0.Cyrilumi.Blocs.orbit_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.orbit_credit' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 44.4 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiMargeOrbites.olean CyrilumiMargeOrbites.lean
'Cyrilumi.Blocs.orbit_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.log_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.passage_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 45.3 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDivisionOrbites.olean CyrilumiDivisionOrbites.lean
'Cyrilumi.AmontBase.side_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.passage_orbit_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.base_division_of_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.fixed_of_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 43.4 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiMoyennes.olean CyrilumiMoyennes.lean
'Cyrilumi.Cotes.Representations.all_averages' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.identify_average' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Cotes.Representations.orbit_maps_of_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 41.7 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean CyrilumiOrbites CyrilumiMargeOrbites CyrilumiDivisionOrbites CyrilumiMoyennes
Lecture de CyrilumiOrbites
Lecture de CyrilumiMargeOrbites
Lecture de CyrilumiDivisionOrbites
Lecture de CyrilumiMoyennes
Socle extérieur, 11274 modules. Aucun module cible déjà chargé.
OK CyrilumiOrbites | déclarations soumises 2 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiMargeOrbites | déclarations soumises 4 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiDivisionOrbites | déclarations soumises 18 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiMoyennes | déclarations soumises 8 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 4 modules.

Exit = 0 | 23.0 s
```

## 3. Application à une même famille

Voici les conditions et le corps de la réduction de travail dans `Cyrilumi.CreditFinal`. Le résultat en sortie est une implication à partir de `orbitFamilies`. Ni cette proposition ni les données nécessaires pour en produire un témoin ne sont déduites par le contrôle d’axiomes. Le niveau H4 est demandé au-delà du seuil de la famille et la condition sur les orbites à partir du seuil commun indiqué dans l’énoncé.

```lean
def inputOrbit (eD eL la eps : ℝ) : Prop :=
  ∃ (Fm : FamP eps) (CH C5 c6 C0 : ℝ),
    EFamC (Level.cyc PChar.one) Fm.toFamCore ∧ Fm.toFamCore.Windows la ∧
    0 ≤ eD ∧ 0 < CH ∧ 0 ≤ eL ∧ 0 < c6 ∧ 1 ≤ C0 ∧
    (∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.StandardLattice.HalfInput (Fm.D x i)) ∧ SlopesMF Fm ∧ SlopesNF Fm ∧ LatF Fm ∧ NodesF Fm ∧
    MatRealF Fm CH ∧ NuFullF Fm ∧ ChosenProviso Fm C0 ∧ ChosenCode Fm C0 CH ∧
    LossFSCyrilumi Fm eL ∧ CharF Fm ∧ WinF Fm ∧ ChosenTT Fm ∧ ChosenQD Fm C5 ∧
    ChosenThin Fm c6 ∧ LinkIRR Fm ∧ TuSize Fm ∧ (∃ A C x₀ : ℝ,
      max A (scalePower Fm.Ct) + 1 ≤ CH ∧ ∀ x ≥ x₀, ∀ i : Fm.Ix x,
        Cyrilumi.Cotes.OrbitPoint Fm x i A C eD)

def orbitFamilies : Prop :=
  ∃ la eD eL ε₁ : ℝ, 1 < la ∧ 0 < ε₁ ∧
    ∀ eps : ℝ, 0 < eps → eps < ε₁ → inputOrbit eD eL la eps


theorem rh_of_orbit (h : orbitFamilies) : RiemannHypothesis := by
  obtain ⟨la,eD,eL,ε₁,hla,hε,ar⟩ := h
  apply rh_of_fixed
  refine ⟨la,eD,eL,min ε₁ (1/52),hla,lt_min hε (by norm_num),?_⟩
  intro e hp hs
  obtain ⟨Fm,CH,C5,c6,C0,he,hwin,hD,hCH,hL,h6,h0,meas,hsm,hsn,hl,hn,hmat,hfull,
    hpr,hco,hloss,hchar,hw,htt,hqd,hthin,hi,ht,A,C,x₀,hpow,hsides⟩ := ar e hp (lt_of_lt_of_le hs (min_le_left _ _))
  have hlv := pair_of_half Fm hp (lt_of_lt_of_le hs (min_le_right _ _)) ht meas
  have hd : FixedDivision Fm eD CH := Cyrilumi.Cotes.fixed_of_orbits Fm hpow hsides
  exact ⟨Fm,CH,C5,c6,C0,he,hwin,hD,hCH,hL,h6,h0,hlv,hsm,hsn,hl,hn,hmat,hfull,
    hpr,hco,hloss,hchar,hw,htt,hqd,hthin,hi,ht,hd⟩
```

Le [script d’audit](AuditReductionOrbites.lean) parcourt les types et les corps disponibles dans les modules énumérés par le script, les modules du projet et les espaces de noms spécifiés. La liste des déclarations non rencontrées se limite à ce parcours. Les modules de la réduction globale utilisent des imports locaux. Le dépôt seul ne permet pas de rejouer la réduction intégrale. Toutes les relectures prennent les imports extérieurs précompilés comme point de départ.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o ReductionOrbites.olean ReductionOrbites.lean
'Cyrilumi.CreditFinal.rh_of_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 39.8 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean ReductionOrbites
Lecture de ReductionOrbites
Socle extérieur, 11323 modules. Aucun module cible déjà chargé.
OK ReductionOrbites | déclarations soumises 3 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 1 modules.

Exit = 0 | 24.1 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditReductionOrbites.olean AuditReductionOrbites.lean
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
Reached in project traversal Cyrilumi.Cotes.fixed_of_orbits
Reached in project traversal Cyrilumi.Cotes.BasePlaces.dual_direct
Reached in project traversal Cyrilumi.Cotes.OrbitMaps
Reached in project traversal Cyrilumi.Blocs.orbit_credit
Reached in project traversal Cyrilumi.Blocs.passage_orbit
Reached in project traversal Cyrilumi.Cotes.OrbitPoint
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
'Cyrilumi.CreditFinal.rh_of_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 45.5 s
```

## 4. Facteurs métriques et relecture commune

Le [module sur les facteurs](CyrilumiFacteurs.lean) donne une variante de la seule estimation de hauteur. Il n’est pas requis pour l’implication de la section 3. La dernière relecture ci-dessous réunit le module amont d’opérateurs, les multiplicités, les quatre modules de la section 2 et cette variante de hauteur.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiFacteurs.olean CyrilumiFacteurs.lean
'Cyrilumi.Blocs.budget_of_sizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.height_factors_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.height_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.height_index_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Blocs.height_orbit_free' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 40.6 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean Formalism.LocalToGlobal.IndefiniteReal.IndefiniteEpsilonOperator PassageRepresentations CyrilumiOrbites CyrilumiMargeOrbites CyrilumiDivisionOrbites CyrilumiMoyennes CyrilumiFacteurs
Lecture de Formalism.LocalToGlobal.IndefiniteReal.IndefiniteEpsilonOperator
Lecture de PassageRepresentations
Lecture de CyrilumiOrbites
Lecture de CyrilumiMargeOrbites
Lecture de CyrilumiDivisionOrbites
Lecture de CyrilumiMoyennes
Lecture de CyrilumiFacteurs
Socle extérieur, 11272 modules. Aucun module cible déjà chargé.
OK Formalism.LocalToGlobal.IndefiniteReal.IndefiniteEpsilonOperator | déclarations soumises 55 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK PassageRepresentations | déclarations soumises 22 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiOrbites | déclarations soumises 2 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiMargeOrbites | déclarations soumises 4 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiDivisionOrbites | déclarations soumises 18 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiMoyennes | déclarations soumises 8 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK CyrilumiFacteurs | déclarations soumises 5 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 7 modules.

Exit = 0 | 23.0 s
```

## 5. Doubles classes et générateurs

Le [module complémentaire](CyrilumiDoubles.lean) importe `CyrilumiOrbites`. Il démontre les deux identités de covariance, l’équivalence sur les représentants, l’annulation des termes incompatibles et l’équivalence sur les générateurs. Le test suppose un ensemble qui rencontre chaque double classe et une famille qui engendre le réseau. Le module a été compilé et relu séparément.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o CyrilumiDoubles.olean CyrilumiDoubles.lean
'Cyrilumi.Doubles.vanishes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Doubles.on_generators' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Doubles.left_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Doubles.right_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.Doubles.on_representatives' depends on axioms: [propext, Classical.choice, Quot.sound]
Exit = 0 | 42.5 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean CyrilumiDoubles
Lecture de CyrilumiDoubles
Socle extérieur, 11236 modules. Aucun module cible déjà chargé.
OK CyrilumiDoubles | déclarations soumises 7 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 1 modules.

Exit = 0 | 22.1 s
```

Le [script d’exemple](verifier_orbites.py) emploie la bibliothèque standard de Python et numérote les coordonnées à partir de zéro. Il vérifie la décomposition en deux classes et les deux calculs de moyenne par énumération exacte. L’exemple demeure distinct de la preuve générale dans Lean.

```text
python -B verifier_orbites.py
classe (0, 1, 2) taille 2 somme sur v (2, 2, -4) somme sur w (0, 0, 0)
classe (0, 2, 1) taille 4 somme sur v (-1, -1, 2) somme sur w (1, 1, -2)
OK pour les six permutations et les deux générateurs.
```
