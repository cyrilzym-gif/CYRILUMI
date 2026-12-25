# Contrôle de la division renforcée dans le modèle de la phase V

**CYRILUMI · 25 décembre 2026 · Journal de vérification locale**

Cyril Szymanski avec ChatGPT et Codex. L’argument reprend les définitions du [développement d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522) et l’interpolation de twinheterodox. Le code de la phase V fournit les données de départ. Le [script de parcours](AuditCredit.lean) vérifie les dépendances nommées lors de sa compilation dans l’environnement de travail.

**Les énoncés terminaux sont conditionnels.** Les trois axiomes usuels de Lean ne tiennent pas lieu de preuve des hypothèses des théorèmes. La liste de ces hypothèses figure ci-dessous. Le nom `rh_of_design` désigne l’implication depuis un jeu de données et d’estimations à construire.

## 1. Modèle et réduction

Extraits de compilation et relecture des deux modules de travail sous Lean 4.33.1. La relecture contrôle les déclarations de chaque module à partir de ses imports compilés.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o ModeleCredit.olean ModeleCredit.lean
'Cyrilumi.PhaseV.model_price_m7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.PhaseV.model_credit_m7' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 119.7 s

leanchecker.exe --verbose ModeleCredit
replaying ModeleCredit

Exit = 0 | 47.9 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o ReductionCredit.olean ReductionCredit.lean
'Cyrilumi.PhaseV.model_credit_each' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.Lnk.linkCoreCredit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.rh_of_families' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.families_of_design' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.rh_of_design' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 58.0 s

leanchecker.exe --verbose ReductionCredit
replaying ReductionCredit

Exit = 0 | 49.0 s
```

## 2. Déclarations des hypothèses

Extraits des définitions locales, avec leurs notations et leurs espaces de noms respectifs. Le réel `creditAt M d t` vaut `Cyrilumi.QuotientHN.quotientCost (Fm.D x (M.pt t)) (d t) 0`. La condition `DivisionSansComparaison` est détaillée dans la [première réduction](REDUCTION-CONDITIONNELLE.md).

```lean
def DivisionCredit (Fm : FamP eps) (Cabs CH : ℝ) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0,
    (∀ i : Fm.Ix x, DivisionSansComparaison (Fm.L x i) C Cabs) ∧
    (Fm.x1 < x → x ∈ Fm.Win → ∀ M : Mod Fm x,
      ∃ d : M.e.A → ℝ,
        (∀ t : M.e.A, ∃ i, ((Fm.D x (M.pt t)).div.Nu i).mu - (Fm.D x (M.pt t)).div.h i ≤
          d t + x ^ CH * (Fm.L x M.i0).sc.b) ∧
        (∀ u0 : M.e.A, ∀ u, (Fm.D x (M.pt u0)).div.RR.muDual + creditAt M d u0 + (Fm.D x (M.pt u0)).div.h u - (Fm.L x (M.pt u0)).Fo ≤
      (Fm.L x (M.pt u0)).MAIN u +
      C * ((Fm.D x (M.pt u0)).host.TT.card : ℝ) * (Fm.L x (M.pt u0)).sc.a * (Fm.L x (M.pt u0)).La +
      C * ((Fm.D x (M.pt u0)).R.m : ℝ) * ((Fm.L x (M.pt u0)).B0 + (Fm.L x (M.pt u0)).Nc) *
        (Fm.L x (M.pt u0)).sc.x ^ (Cabs * (Fm.L x (M.pt u0)).sc.eps)))

def input (eD eL la eps : ℝ) : Prop :=
  ∃ (Fm : FamP eps) (CH C5 c6 C0 : ℝ),
    EFamC (Level.cyc PChar.one) Fm.toFamCore ∧ Fm.toFamCore.Windows la ∧
    0 ≤ eD ∧ 0 < CH ∧ 0 ≤ eL ∧ 0 < c6 ∧ 1 ≤ C0 ∧
    LevelPairFCyrilumi Fm ∧ SlopesMF Fm ∧ SlopesNF Fm ∧ LatF Fm ∧ NodesF Fm ∧
    MatRealF Fm CH ∧ NuFullF Fm ∧ ChosenProviso Fm C0 ∧ ChosenCode Fm C0 CH ∧
    LossFSCyrilumi Fm eL ∧ CharF Fm ∧ WinF Fm ∧ ChosenTT Fm ∧ ChosenQD Fm C5 ∧
    ChosenThin Fm c6 ∧ LinkIRR Fm ∧ DivisionCredit Fm eD CH

def families : Prop :=
  ∃ la eD eL ε₁ : ℝ, 1 < la ∧ 0 < ε₁ ∧
    ∀ eps : ℝ, 0 < eps → eps < ε₁ → input eD eL la eps

structure Estimates (𝒞 : FamClass) (Cabs C0 : ℝ) : Prop where
  number : Closed 𝒞 fun Fm _ => LinkN Fm
  eta : Closed 𝒞 fun Fm _ => LinkEta Fm
  irr : Closed 𝒞 fun Fm _ => LinkIRR Fm
  small : Closed 𝒞 fun Fm _ => SmallLevelRankEq Fm
  division : Closed 𝒞 fun Fm CH => TuSize Fm → DGamSize Fm → LinkEta Fm →
    DIVinN Fm → DivisionCredit Fm Cabs CH
  rank : Closed 𝒞 fun Fm CH => ChosenE Fm C0 CH → NuFullF Fm ∧ J.MuRank Fm
  gr : Closed 𝒞 fun Fm _ => LinkG Fm
  spec : Closed 𝒞 fun Fm _ => TuSize Fm → LinkS Fm C0
  wall : Closed 𝒞 fun Fm _ => ChosenWall Fm
  ram : Closed 𝒞 fun Fm _ => TuSize Fm → RamRankF Fm
  pair : Closed 𝒞 fun Fm _ => LevelPairFCyrilumi Fm
  slopes : Closed 𝒞 fun Fm _ => ∀ C5, ChosenQD Fm C5 → LevelPairFCyrilumi Fm → SlopesMF Fm
  places : Closed 𝒞 fun Fm _ => TuSize Fm → NuFullF Fm → J.MuRank Fm → LinkG Fm → LinkMu Fm → PlacesF Fm
  losses : Closed 𝒞 fun Fm _ => ∀ Cb, 0 < Cb → ChosenTT Fm → ChosenBad Fm Cb → LinkG Fm → LossesSmallSharesCyrilumi Fm

def contextOne (𝒟 : FamClass) (la : ℝ) : Prop :=
  ∀ {eps : ℝ} (Fm : FamP eps), 𝒟 Fm → EFamC (Level.cyc PChar.one) Fm.toFamCore ∧
    Fm.toFamCore.Windows la ∧ HypV Fm.toFamCore

```

## 3. Dépendances et signatures

Les lignes `Uses` et `No call` concernent le parcours des termes de preuve dans 23 modules désignés. Les lignes `Reached` et `Outside` concernent le second parcours, qui inclut les types et suit aussi les modules chargés dont les noms commencent par `Formalism`, `Development` ou `ReciprocityTheory`. Un nom absent de ce parcours ne prouve pas l’indépendance logique d’un énoncé. Ce contrôle ne porte pas sur les futures preuves des hypothèses. Les modules de travail `ModeleCredit` et `ReductionCredit` et les adaptations antérieures de la phase V sont requis pour relancer le script. Les fichiers publics seuls ne permettent pas cette reconstruction.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditCredit.olean AuditCredit.lean
Uses Cyrilumi.CreditFinal.rh_of_families
Uses Cyrilumi.CreditFinal.families_of_design
Uses Formalism.MainNotions.Lnk.linkCoreCredit
Uses Cyrilumi.PhaseV.model_credit_each
Uses Formalism.MainNotions.Lnk.latPieces
Uses Formalism.MainNotions.Lnk.rankPieces
Uses Formalism.MainNotions.Lnk.matKPieces
Uses Formalism.MainNotions.Lnk.linkMuPieces
Uses UpperTheory.Top.divinN_of_hypV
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
Reached in project traversal Formalism.MainNotions.DesignExists
Reached in project traversal Cyrilumi.QuotientHN.quotientCost
Reached in project traversal Cyrilumi.PhaseV.creditAt
Reached in project traversal Formalism.HN.TheoremFWithTail
Cyrilumi.PhaseV.model_price_m7 {eps : ℝ} {Fm : Formalism.MainNotions.FamP eps} {x : ℝ}
  (M : Formalism.MainNotions.Lnk.Mod Fm x) (hx : Fm.x1 < x) (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
  (C : Formalism.RankGapBounds.WeightedMeanData.Consts) (t : M.e.A) (C0 de : ℝ) (hC0 : 1 ≤ C0) (Z : M.e.A → ℝ)
  (hpay :
    (∀ (i : (Fm.D x (M.pt t)).what₂.Word),
        (M.data N CH etaB eB ηv ev).Ga t + ((M.data N CH etaB eB ηv ev).muCC t + Z t) -
                (M.data N CH etaB eB ηv ev).Main t -
              Formalism.LFunctionChainParameters.WeightedSlopeBounds.K0v5 (M.data N CH etaB eB ηv ev) C -
            Formalism.LFunctionChainParameters.WeightedSlopeBounds.MLo5 (M.data N CH etaB eB ηv ev) C
              ((Fm.L x M.i0).sc.X'' (Fm.D x M.i0).R.n) ≤
          (M.data N CH etaB eB ηv ev).muN t i - (M.data N CH etaB eB ηv ev).h t i) →
      overD (Fm.D x (M.pt t))
          ((M.data N CH etaB eB ηv ev).Ga t + ((M.data N CH etaB eB ηv ev).muCC t + Z t) -
                  (M.data N CH etaB eB ηv ev).Main t -
                Formalism.LFunctionChainParameters.WeightedSlopeBounds.K0v5 (M.data N CH etaB eB ηv ev) C -
              Formalism.LFunctionChainParameters.WeightedSlopeBounds.MLo5 (M.data N CH etaB eB ηv ev) C
                ((Fm.L x M.i0).sc.X'' (Fm.D x M.i0).R.n) -
            x ^ CH * (M.data N CH etaB eB ηv ev).b)
          0 0 ≤
        Z t)
  (hS : (M.data N CH etaB eB ηv ev).HidaSetting C)
  (hDiv :
    ∀ (u0 : M.e.A) (u : (Fm.D x (M.pt u0)).what₂.Word),
      (Fm.D x (M.pt u0)).div.RR.muDual + Z u0 + (Fm.D x (M.pt u0)).div.h u - (Fm.L x (M.pt u0)).Fo ≤
        (Fm.L x (M.pt u0)).MAIN u +
            C.cDiv * ↑(Fm.D x (M.pt u0)).host.TT.card * (Fm.L x (M.pt u0)).sc.a * (Fm.L x (M.pt u0)).La +
          C.cDiv * ↑(Fm.D x (M.pt u0)).R.m * ((Fm.L x (M.pt u0)).B0 + (Fm.L x (M.pt u0)).Nc) *
            (Fm.L x (M.pt u0)).sc.x ^ (C.eDiv * (Fm.L x (M.pt u0)).sc.eps))
  (hExp :
    ∀ (u0 : M.e.A) (u : (Fm.D x (M.pt u0)).what₂.Word),
      ∀ j ∈ Formalism.BasicNotions.SizeData₂.lifts (Fm.D x (M.pt u0)),
        |∑ w ∈ (Fm.L x (M.pt u0)).supp, Formalism.BasicNotions.SizeData₂.sz w ((Fm.L x (M.pt u0)).E u j w) -
              (∑ t, ↑((Fm.L x (M.pt u0)).aT t)) * lgG (Fm.D x (M.pt u0))| ≤
          C.cE * (Fm.L x (M.pt u0)).B0)
  (hCount : LevelPairAt (Fm.L x (M.pt t)) C.cCount)
  (hM : ∀ (i : (Fm.D x M.i0).R.A), SlopesM_at (Fm.L x (M.pt i)) C.cSlope)
  (hN : ∀ (i : (Fm.D x M.i0).R.A), SlopesN_at (Fm.L x (M.pt i)) C.cSl1)
  (hLoss : ∀ (i : (Fm.D x M.i0).R.A), Loss_at (Fm.L x (M.pt i)) C.cLoss C.eLoss)
  (hcut :
    ∀ (i : M.e.A) (j : Fin M.m) (a : M.e.A) (ρ : Formalism.D5.E0 × M.e.A),
      a ∈ M.TT → Formalism.D5.InPhi ρ → M.a a / M.w i j ρ ≤ ↑N)
  (hLat : ∀ (i : M.e.A), Lat_at (Fm.D x (M.pt i))) (hRR : (Fm.D x (M.pt t)).RRFull) (hFull : (Fm.D x (M.pt t)).NuFull)
  (hOne : (Fm.D x (M.pt t)).div.OneMapIntoCC)
  (hht :
    ∀ (i : (Fm.D x (M.pt t)).what₂.Word),
      (Fm.D x (M.pt t)).div.Bk i ≠ 0 →
        Formalism.HN.htMap ((Fm.D x (M.pt t)).div.Nu i).b ((Fm.D x (M.pt t)).div.Nu i).X (Fm.D x (M.pt t)).div.RR.dualB
            (Fm.D x (M.pt t)).div.RR.dualX ((Fm.D x (M.pt t)).div.Bk i) ≤
          (Fm.D x (M.pt t)).div.h i)
  (hd0 : 0 ≤ (Fm.D x (M.pt t)).what₂.delp) (hdhalf : (Fm.D x (M.pt t)).what₂.delp ≤ 1 / 2)
  (hP : Formalism.MainNotions.ChProviso_at (Fm.L x (M.pt t)) C0)
  (hCo : Formalism.MainNotions.ChCode_at (Fm.L x (M.pt t)) C0 CH) (hSmall : x ^ (-CH) ≤ 1 / 20) (hdE : 0 ≤ de)
  (hdE4 : de ≤ 1 / 4) (hMat : MatReal_at (Fm.D x (M.pt t)) (x ^ (-CH)) de eB)
  (hspectral : (3 * √de + 4 * √eB) * x ^ CH ≤ 1) :
  (M.data N CH etaB eB ηv ev).ASK t - (M.data N CH etaB eB ηv ev).Main t ≤
    Formalism.LFunctionChainParameters.WeightedSlopeBounds.K0v5 (M.data N CH etaB eB ηv ev) C +
            (M.data N CH etaB eB ηv ev).LoP C +
          Formalism.LFunctionChainParameters.WeightedSlopeBounds.MLo5 (M.data N CH etaB eB ηv ev) C
            ((Fm.L x M.i0).sc.X'' (Fm.D x M.i0).R.n) +
        8 *
          loss (intrinsicCap (M.data N CH etaB eB ηv ev) C ((Fm.L x M.i0).sc.X'' (Fm.D x M.i0).R.n))
            (x ^ CH * (M.data N CH etaB eB ηv ev).b) +
      12 * (M.data N CH etaB eB ηv ev).b
Cyrilumi.PhaseV.model_credit_m7 {eps : ℝ} {Fm : Formalism.MainNotions.FamP eps} {x : ℝ}
  (M : Formalism.MainNotions.Lnk.Mod Fm x) (hx : Fm.x1 < x) (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
  (C : Formalism.RankGapBounds.WeightedMeanData.Consts) (t : M.e.A) (C0 de : ℝ) (hC0 : 1 ≤ C0) (d : M.e.A → ℝ)
  (hreach :
    ∃ i,
      (M.data N CH etaB eB ηv ev).muN t i - (M.data N CH etaB eB ηv ev).h t i ≤
        d t + x ^ CH * (M.data N CH etaB eB ηv ev).b)
  (hS : (M.data N CH etaB eB ηv ev).HidaSetting C)
  (hDiv :
    ∀ (u0 : M.e.A) (u : (Fm.D x (M.pt u0)).what₂.Word),
      (Fm.D x (M.pt u0)).div.RR.muDual + creditAt M d u0 + (Fm.D x (M.pt u0)).div.h u - (Fm.L x (M.pt u0)).Fo ≤
        (Fm.L x (M.pt u0)).MAIN u +
            C.cDiv * ↑(Fm.D x (M.pt u0)).host.TT.card * (Fm.L x (M.pt u0)).sc.a * (Fm.L x (M.pt u0)).La +
          C.cDiv * ↑(Fm.D x (M.pt u0)).R.m * ((Fm.L x (M.pt u0)).B0 + (Fm.L x (M.pt u0)).Nc) *
            (Fm.L x (M.pt u0)).sc.x ^ (C.eDiv * (Fm.L x (M.pt u0)).sc.eps))
  (hExp :
    ∀ (u0 : M.e.A) (u : (Fm.D x (M.pt u0)).what₂.Word),
      ∀ j ∈ Formalism.BasicNotions.SizeData₂.lifts (Fm.D x (M.pt u0)),
        |∑ w ∈ (Fm.L x (M.pt u0)).supp, Formalism.BasicNotions.SizeData₂.sz w ((Fm.L x (M.pt u0)).E u j w) -
              (∑ t, ↑((Fm.L x (M.pt u0)).aT t)) * lgG (Fm.D x (M.pt u0))| ≤
          C.cE * (Fm.L x (M.pt u0)).B0)
  (hCount : LevelPairAt (Fm.L x (M.pt t)) C.cCount)
  (hM : ∀ (i : (Fm.D x M.i0).R.A), SlopesM_at (Fm.L x (M.pt i)) C.cSlope)
  (hN : ∀ (i : (Fm.D x M.i0).R.A), SlopesN_at (Fm.L x (M.pt i)) C.cSl1)
  (hLoss : ∀ (i : (Fm.D x M.i0).R.A), Loss_at (Fm.L x (M.pt i)) C.cLoss C.eLoss)
  (hcut :
    ∀ (i : M.e.A) (j : Fin M.m) (a : M.e.A) (ρ : Formalism.D5.E0 × M.e.A),
      a ∈ M.TT → Formalism.D5.InPhi ρ → M.a a / M.w i j ρ ≤ ↑N)
  (hLat : ∀ (i : M.e.A), Lat_at (Fm.D x (M.pt i))) (hRR : (Fm.D x (M.pt t)).RRFull) (hFull : (Fm.D x (M.pt t)).NuFull)
  (hOne : (Fm.D x (M.pt t)).div.OneMapIntoCC)
  (hht :
    ∀ (i : (Fm.D x (M.pt t)).what₂.Word),
      (Fm.D x (M.pt t)).div.Bk i ≠ 0 →
        Formalism.HN.htMap ((Fm.D x (M.pt t)).div.Nu i).b ((Fm.D x (M.pt t)).div.Nu i).X (Fm.D x (M.pt t)).div.RR.dualB
            (Fm.D x (M.pt t)).div.RR.dualX ((Fm.D x (M.pt t)).div.Bk i) ≤
          (Fm.D x (M.pt t)).div.h i)
  (hd0 : 0 ≤ (Fm.D x (M.pt t)).what₂.delp) (hdhalf : (Fm.D x (M.pt t)).what₂.delp ≤ 1 / 2)
  (hP : Formalism.MainNotions.ChProviso_at (Fm.L x (M.pt t)) C0)
  (hCo : Formalism.MainNotions.ChCode_at (Fm.L x (M.pt t)) C0 CH) (hSmall : x ^ (-CH) ≤ 1 / 20) (hdE : 0 ≤ de)
  (hdE4 : de ≤ 1 / 4) (hMat : MatReal_at (Fm.D x (M.pt t)) (x ^ (-CH)) de eB)
  (hspectral : (3 * √de + 4 * √eB) * x ^ CH ≤ 1) :
  (M.data N CH etaB eB ηv ev).ASK t - (M.data N CH etaB eB ηv ev).Main t ≤
    Formalism.LFunctionChainParameters.WeightedSlopeBounds.K0v5 (M.data N CH etaB eB ηv ev) C +
            (M.data N CH etaB eB ηv ev).LoP C +
          Formalism.LFunctionChainParameters.WeightedSlopeBounds.MLo5 (M.data N CH etaB eB ηv ev) C
            ((Fm.L x M.i0).sc.X'' (Fm.D x M.i0).R.n) +
        8 *
          loss (intrinsicCap (M.data N CH etaB eB ηv ev) C ((Fm.L x M.i0).sc.X'' (Fm.D x M.i0).R.n))
            (x ^ CH * (M.data N CH etaB eB ηv ev).b) +
      12 * (M.data N CH etaB eB ηv ev).b
Cyrilumi.CreditFinal.rh_of_design (𝒟 : Formalism.MainNotions.FamClass) (la Cabs C0 : ℝ) (hla : 1 < la)
  (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0) (ctx : contextOne (fun {eps} => 𝒟) la)
  (design : Formalism.MainNotions.DesignExists (fun {eps} => 𝒟) C0)
  (s : Estimates (fun {eps} => Ready (fun {eps} => 𝒟) C0) Cabs C0) : RiemannHypothesis
'Cyrilumi.CreditFinal.rh_of_design' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.CreditFinal.rh_of_families (h : families) : RiemannHypothesis
'Cyrilumi.CreditFinal.rh_of_families' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 41.1 s
```

## 4. Du test sur un cran aux conditions ponctuelles

La [note sur les points](H1-H4-H9-points.md) présente la condition suffisante. Voici les changements apportés à la dernière clause de division. Les autres entrées de la famille restent en place. `SixPieces` conserve le paramètre d’exposant `Cabs` pour uniformiser les signatures. Il n’intervient pas dans ces six clauses, ce qui explique l’avertissement du compilateur.

```lean
def limitAt {D : D7} (L : SizeData₂ D) (C e : ℝ) (i : D.what₂.Word) : ℝ :=
  L.MAIN i + C * (D.host.TT.card : ℝ) * L.sc.a * L.La +
    C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (e * L.sc.eps) - D.div.h i + L.Fo

def DivisionStep (Fm : FamP eps) (Cabs CH : ℝ) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0,
    (∀ i : Fm.Ix x, DivisionSansComparaison (Fm.L x i) C Cabs) ∧
    (Fm.x1 < x → x ∈ Fm.Win → ∀ M : Mod Fm x, ∀ t : M.e.A,
      StepCheck (Fm.D x (M.pt t)) (limitAt (Fm.L x (M.pt t)) C Cabs)
        (x ^ CH * (Fm.L x M.i0).sc.b))

def SixPieces {D : D7} (L : SizeData₂ D) (C Cabs : ℝ) : Prop :=
  D.div.OneMapIntoCC ∧ L.ZeroAbove ∧ BesselId D ∧ D.RRFull ∧
  (∀ u, D.div.Bk u ≠ 0 → Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X D.div.RR.dualB D.div.RR.dualX (D.div.Bk u) ≤
    D.div.h u) ∧
  (∀ u, ∀ j ∈ SizeData₂.lifts D, |(∑ w ∈ L.supp, SizeData₂.sz w (L.E u j w)) -
    (∑ t : D.host.TT, (L.aT t : ℝ)) * Real.log ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ))| ≤ C * L.B0)


def PointProof {D : D7} (L : SizeData₂ D) (C e R : ℝ) (win : Prop) : Prop :=
  SixPieces L C e ∧ ∃ t H μ Λ : ℝ,
    PassageAt D t H (μ+1+28*Λ) ∧
    (∀ i : D.what₂.Word, ∃ w err h rhs κ c m lam : ℝ,
      DivisionRule w err (1+c*(m*lam)) h rhs ∧
      μ-κ ≤ w + L.Fo + err ∧
      28 ≤ c ∧ 1 ≤ m ∧ 0 ≤ lam ∧ Λ ≤ lam ∧ h-κ = D.div.h i ∧
      rhs ≤ L.MAIN i + C * (D.host.TT.card : ℝ) * L.sc.a * L.La +
        C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (e * L.sc.eps)) ∧
    (win → ∃ i : D.what₂.Word, sourceValue D i-R ≤ H-t)

def DivisionOnPoints (Fm : FamP eps) (e CH : ℝ) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
    PointProof (Fm.L x i) C e (x ^ CH * (Fm.L x i).sc.b) (x ∈ Fm.Win)

def inputPoint (eD eL la eps : ℝ) : Prop :=
  ∃ (Fm : FamP eps) (CH C5 c6 C0 : ℝ),
    EFamC (Level.cyc PChar.one) Fm.toFamCore ∧ Fm.toFamCore.Windows la ∧
    0 ≤ eD ∧ 0 < CH ∧ 0 ≤ eL ∧ 0 < c6 ∧ 1 ≤ C0 ∧
    LevelPairFCyrilumi Fm ∧ SlopesMF Fm ∧ SlopesNF Fm ∧ LatF Fm ∧ NodesF Fm ∧
    MatRealF Fm CH ∧ NuFullF Fm ∧ ChosenProviso Fm C0 ∧ ChosenCode Fm C0 CH ∧
    LossFSCyrilumi Fm eL ∧ CharF Fm ∧ WinF Fm ∧ ChosenTT Fm ∧ ChosenQD Fm C5 ∧
    ChosenThin Fm c6 ∧ LinkIRR Fm ∧ DivisionOnPoints Fm eD CH

def pointFamilies : Prop :=
  ∃ la eD eL ε₁ : ℝ, 1 < la ∧ 0 < ε₁ ∧
    ∀ eps : ℝ, 0 < eps → eps < ε₁ → inputPoint eD eL la eps
```

La division requise sur la fenêtre dans `DivisionStep` porte sur les translatés des modèles. Dans `DivisionOnPoints`, on impose la portée pour **tous** les points de la fenêtre. Cette seconde condition est suffisante. La réciproque n’est pas utilisée.

Le [second script](AuditLocal.lean) part de l’implication `rh_of_points`. Il vérifie d’abord les appels dans les corps des déclarations de 28 modules, puis parcourt aussi les types et les modules des trois espaces de noms indiqués en section 3. Ce contrôle n’explore pas tout l’environnement de Lean. Les lemmes `passage_at` et `step_at_word` fournissent des critères suffisants contrôlés séparément. La réduction part des hypothèses affichées ci-dessus, elle ne construit ni les représentations ni les familles.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o RaccordMots.olean RaccordMots.lean
'Cyrilumi.CreditFinal.steps_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.rh_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 34.8 s
leanchecker.exe --verbose RaccordMots
replaying RaccordMots

Exit = 0 | 47.1 s
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o DivisionLocale.olean DivisionLocale.lean
DivisionLocale.lean:25:44: warning: Variable name `Cabs` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _Cabs

Note: This linter can be disabled with `set_option linter.unusedVariables false`
'Cyrilumi.CreditFinal.point_to_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.of_points' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.rh_of_points' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 50.2 s
leanchecker.exe --verbose DivisionLocale
replaying DivisionLocale

Exit = 0 | 48.9 s
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditLocal.olean AuditLocal.lean
Uses Cyrilumi.CreditFinal.rh_of_families
Uses Cyrilumi.CreditFinal.rh_of_steps
Uses Cyrilumi.CreditFinal.of_points
Uses Cyrilumi.CreditFinal.point_to_step
Uses Cyrilumi.CreditFinal.steps_iff
Uses Cyrilumi.Blocs.ordinary_of_passage
Uses Cyrilumi.Blocs.limit_of_record
Uses Cyrilumi.Blocs.step_of_passage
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
Reached in project traversal Cyrilumi.CreditFinal.DivisionOnPoints
Reached in project traversal Cyrilumi.CreditFinal.PointProof
Reached in project traversal Cyrilumi.Paliers.StepCheck
Reached in project traversal Cyrilumi.QuotientHN.quotientCost
Reached in project traversal Cyrilumi.PhaseV.creditAt
Reached in project traversal Formalism.HN.TheoremFWithTail
Cyrilumi.CreditFinal.rh_of_points (h : pointFamilies) : RiemannHypothesis
'Cyrilumi.CreditFinal.rh_of_points' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.CreditFinal.rh_of_steps (h : stepFamilies) : RiemannHypothesis
'Cyrilumi.CreditFinal.rh_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
Cyrilumi.CreditFinal.point_to_step {D : Formalism.BasicNotions.D7} (L : Formalism.BasicNotions.SizeData₂ D) (C e R : ℝ)
  (win : Prop) (hp : PointProof L C e R win) :
  DivisionSansComparaison L C e ∧ (win → Paliers.StepCheck D (limitAt L C e) R)
Cyrilumi.CreditFinal.steps_iff {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cabs CH : ℝ) :
  DivisionStep Fm Cabs CH ↔ DivisionCredit Fm Cabs CH

Exit = 0 | 37.9 s
```
