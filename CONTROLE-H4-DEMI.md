# Contrôle de la descente jusqu’à la signature définie

**CYRILUMI · 25 décembre 2026 · Lean 4.33.1**

Cyril Szymanski avec ChatGPT et Codex. Voir la [démonstration et ses limites](H4-signature-definie.md). Le modèle des volumes, des masses et des degrés provient de la [formalisation d’Alpöge et Claude, ab0b7522](https://github.com/leanprover-community/riemann-hypothesis/tree/ab0b7522). Les extraits originaux ci-dessous dépendent des modules de travail locaux et des adaptations de la formalisation. Ils ne constituent pas une distribution autonome de la preuve.

## 1. Le raccord des masses et la descente

Extraits de `H4Demi` dans `Formalism.MainNotions.StandardLattice`. La formule de rapport pour tous les corps CM fournit une option indépendante, omise dans ce premier extrait. La comparaison de la section 2 ne l’utilise pas.

```lean
theorem demi_ranks (D : D7) :
    D.R.k ≤ pY D ∧ pY D ≤ D.R.r ∧
      (Ico (D.R.k+1) (pY D+1)).card = D.R.m / 2 - 1 ∧
      (Ico (pY D+1) (D.R.r+1)).card = D.R.m / 2 := by
  have hr := rank_eq_sum D
  have hm := D.R.two_le_m
  have hk := D.R.k_ge
  have hs := D.R.rS_two
  rw [Nat.card_Ico, Nat.card_Ico]
  have hp : pY D = D.R.k + D.R.rS := rfl
  omega

def MassToP (D : D7) : Prop :=
  ∀ i, D.R.k < i → i ≤ pY D → massI D i / massI D (i-1) = ratioH D i

/-- Le cas p = k est permis. Le produit vide vaut 1. -/
theorem product_to_p (D : D7) (h : MassToP D) :
    massI D D.R.k * ∏ i ∈ Ico (D.R.k+1) (pY D+1), ratioH D i = massI D (pY D) := by
  have aux (n : ℕ) (hk : D.R.k ≤ n) : n ≤ pY D →
      massI D D.R.k * ∏ i ∈ Ico (D.R.k+1) (n+1), ratioH D i = massI D n := by
    induction n, hk using Nat.le_induction with
    | base => simp
    | succ n hk ih =>
      intro hn
      have hq := h (n+1) (by omega) hn
      rw [Nat.add_sub_cancel] at hq
      have hp := mass_ratio_pos D (host_v_pos D) (n+1) (by have := D.R.k_ge; omega)
      have hne : massI D n ≠ 0 := by
        intro hz
        rw [hz, div_zero] at hq
        exact hp.ne hq
      rw [prod_Ico_succ_top (show D.R.k+1 ≤ n+1 by omega), ← mul_assoc, ih (by omega)]
      exact (mul_comm _ _).trans ((div_eq_iff hne).mp hq).symm
  exact aux _ (demi_ranks D).1 le_rfl

def DefiniteAtP (D : D7) : Prop :=
  letI := D.host.cmStar
  ∀ W : HSpace D.host.E, W.SigOK → (∀ τ, W.sig τ = (pY D,0)) →
    massI D (pY D) ≤ D.vol W

theorem definiteAtP_of_all (D : D7) (h : DefiniteVolumeEqMass D) : DefiniteAtP D := by
  let _ := D.host.cmStar
  intro W hw hs
  have hr := rank_on_route D (pY D) W ⟨hw,fun τ => by rw [hs τ]; simp [route]⟩
  have hv := h W hw (fun τ => by rw [hs τ,hr])
  rw [hr] at hv
  exact hv.ge

/-- Facteur écrit dans le sens V(Z)/V(W) de la seconde clause de volumes. -/
def inverseStep (D : D7) (i : ℕ) : ℝ :=
  letI := D.host.cmStar
  ((2 * Real.pi) ^ i / ((i-1).factorial : ℝ)) ^ D.R.f *
    ((2 * D.host.v) ^ D.R.f) ^ ((1 : ℝ) / 2 - i) /
      Formalism.HermitianLatticesTheory.lValEta D.host.E i

def NegativeRatios (D : D7) : Prop :=
  letI := D.host.cmStar
  ∀ i, pY D < i → i ≤ D.R.r →
    ∀ W : HSpace D.host.E, W.SigOK → (∀ τ, W.sig τ = (pY D,i-pY D)) →
      ∃ Z : HSpace D.host.E, Z.SigOK ∧ (∀ τ, Z.sig τ = (pY D,i-pY D-1)) ∧
        D.vol Z / D.vol W ≤ inverseStep D i

theorem negativeRatios_of_all (D : D7) (h : VolumeRatio₂ D) : NegativeRatios D := by
  let _ := D.host.cmStar
  intro i hi _ W hw hs
  have hr := rank_on_route D i W
    ⟨hw,fun τ => by rw [hs τ]; simp [route, min_eq_right hi.le]⟩
  have h3 : 3 ≤ W.rank := by
    have hk := (demi_ranks D).1
    have hk2 := D.R.k_ge
    omega
  obtain ⟨_,_,Z,_,_,_,hz,hsz,hv⟩ :=
    h W (pY D) (i-pY D) hw hs h3 false (by simp; omega)
  rw [hr] at hv
  exact ⟨Z,hz,fun τ => by simpa using hsz τ,hv.le⟩

theorem negative_step (D : D7) (h : NegativeRatios D) :
    letI := D.host.cmStar
    ∀ i, pY D < i → i ≤ D.R.r → ∀ W, onRoute D i W →
      ∃ Z, onRoute D (i-1) Z ∧ D.vol Z * ratioH D i ≤ D.vol W := by
  let _ := D.host.cmStar
  intro i hi hu W hw
  obtain ⟨Z,hz,hs,hv⟩ := h i hi hu W hw.1 (fun τ => by
    rw [hw.2 τ]; simp [route, min_eq_right hi.le])
  refine ⟨Z,⟨hz,fun τ => ?_⟩,?_⟩
  · rw [hs τ]
    unfold route
    apply Prod.ext <;> simp only <;> omega
  · have hk := (demi_ranks D).1
    have h3 : 3 ≤ i := by have := D.R.k_ge; omega
    have hp := mass_ratio_pos D (host_v_pos D) i h3
    have hk' : (inverseStep D i)⁻¹ = ratioH D i :=
      Formalism.HermitianLattices.GenusMassVolumes.global_arithmetic_identity D.R.f i D.host.v
        (Formalism.HermitianLatticesTheory.lValEta D.host.E i)
        (by omega) (host_v_pos D) (lVal_pos D i h3)
    have he : inverseStep D i = (ratioH D i)⁻¹ := by rw [← hk',inv_inv]
    have hdiv := (div_le_iff₀ (D.vol_pos W)).mp hv
    rw [he, mul_comm, ← div_eq_mul_inv] at hdiv
    exact (le_div_iff₀ hp).mp hdiv

theorem volume_via_negative (D : D7) (hm : MassToP D) (hb : DefiniteAtP D)
    (hn : NegativeRatios D) : referenceMass D ≤ volY0 D := by
  let _ := D.host.cmStar
  have hk := (demi_ranks D).1
  have aux (i : ℕ) (hi : pY D ≤ i) : i ≤ D.R.r → ∀ W, onRoute D i W →
      massI D D.R.k * ∏ j ∈ Ico (D.R.k+1) (i+1), ratioH D j ≤ D.vol W := by
    induction i, hi using Nat.le_induction with
    | base =>
      intro _ W hw
      rw [product_to_p D hm]
      exact hb W hw.1 (fun τ => by rw [hw.2 τ]; simp [route])
    | succ i hi ih =>
      intro hu W hw
      obtain ⟨Z,hz,hv⟩ := negative_step D hn (i+1) (by omega) hu W hw
      rw [Nat.add_sub_cancel] at hz
      have hp := mass_ratio_pos D (host_v_pos D) (i+1) (by have := D.R.k_ge; omega)
      rw [prod_Ico_succ_top (show D.R.k+1 ≤ i+1 by omega), ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (ih (by omega) Z hz) hp.le).trans hv
  unfold referenceMass
  rw [← rank_eq_sum D]
  exact aux _ (demi_ranks D).2.1 le_rfl _ (route_top D)

def HalfInput (D : D7) : Prop :=
  MassToP D ∧ DefiniteAtP D ∧ NegativeRatios D ∧ DsigHC D

theorem aggregate_via_negative (D : D7) (sc : Scale) (h : HalfInput D) : Aggregate D sc 0 := by
  let _ := D.host.cmStar
  obtain ⟨hm,hb,hn,hd⟩ := h
  have hvol := volume_via_negative D hm hb hn
  have hI : 0 ≤ idxSig D (D.host.g 0) (D.host.g 1) := by
    unfold idxSig idxRowLoc idxLoc
    positivity
  have hw : 0 ≤ ∏ ρ, D.dsig ρ := Finset.prod_nonneg fun ρ _ => (D.dsig_pos ρ).le
  have hy : 0 ≤ volY0 D := (D.vol_pos _).le
  have ht : (2/3 : ℝ)^D.R.f ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold Aggregate adjusted DstarD DstarP
  rw [zero_mul,mul_zero,Real.exp_zero,mul_one]
  simp_rw [← recorded_degree D hd]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hI) hw
  have ht0 : 0 ≤ (2/3 : ℝ)^D.R.f := by positivity
  exact (mul_le_mul_of_nonneg_left hvol ht0).trans (mul_le_of_le_one_left hy ht)
```

Le passage à la famille se fait dans `Cyrilumi.CreditFinal`.

```lean
theorem pair_of_half {eps : ℝ} (Fm : FamP eps) (hp : 0 < eps)
    (he : eps < 1 / 52) (ht : TuSize Fm)
    (h : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, HalfInput (Fm.D x i)) :
    LevelPairFCyrilumi Fm := by
  refine pair_of_lower Fm (volume_of_aggregate Fm hp he ?_) ht
  refine ⟨0,Fm.x1+1,fun x hx i => ?_⟩
  exact aggregate_via_negative _ _ (h x (by linarith) i)
```

## 2. Déduction depuis la formule complète

Extraits de `H4Pont`. Le premier bloc est dans le même espace de noms que les formules de la section 1, le second dans `Cyrilumi.CreditFinal`. Il faut distinguer `half_of_measured_local` de la version auxiliaire `half_of_measured` qui prend la formule générale de Siegel comme argument.

```lean
theorem exists_on_route (D : D7) (h : Conclusion2 D) (i : ℕ)
    (hk : D.R.k ≤ i) (hr : i ≤ D.R.r) :
    letI := D.host.cmStar
    ∃ W, onRoute D i W := by
  let _ := D.host.cmStar
  have step := oneStep_of_second D h
  have aux (n : ℕ) : n ≤ D.R.r - D.R.k → ∃ W, onRoute D (D.R.r-n) W := by
    induction n with
    | zero =>
      intro _
      exact ⟨D.sp.Y 0,route_top D⟩
    | succ n ih =>
      intro hn
      obtain ⟨W,hw⟩ := ih (by omega)
      obtain ⟨Z,hz,_⟩ := step (D.R.r-n) (by omega) (by omega) W hw
      rw [show D.R.r - n.succ = D.R.r - n - 1 by omega]
      exact ⟨Z,hz⟩
  have hi := aux (D.R.r-i) (by omega)
  rw [show D.R.r - (D.R.r-i) = i by omega] at hi
  exact hi

theorem definite_on_route (D : D7) (h : DefiniteVolumeEqMass D) (i : ℕ)
    (hi : i ≤ pY D) :
    letI := D.host.cmStar
    ∀ W, onRoute D i W → D.vol W = massI D i := by
  let _ := D.host.cmStar
  intro W hw
  have hr := rank_on_route D i W hw
  have he := h W hw.1 (fun τ => by
    rw [hw.2 τ,hr]
    simp [route,min_eq_left hi,Nat.sub_eq_zero_of_le hi])
  rw [hr] at he
  exact he

theorem massToP_of_volumes (D : D7) (hd : DefiniteVolumeEqMass D)
    (h : Conclusion2 D) : MassToP D := by
  let _ := D.host.cmStar
  intro i hk hi
  have hr := hi.trans (demi_ranks D).2.1
  obtain ⟨W,hw⟩ := exists_on_route D h i hk.le hr
  have he := rank_on_route D i W hw
  have hs : ∀ τ, W.sig τ = (i,0) := fun τ => by
    rw [hw.2 τ]
    simp [route,min_eq_left hi,Nat.sub_eq_zero_of_le hi]
  obtain ⟨_,_,Z,_,_,_,hz,hsz,hv⟩ :=
    h W i 0 hw.1 hs (by have := D.R.k_ge; omega) true (by change 1 ≤ i; omega)
  have hi' : i-1 ≤ pY D := by omega
  have hz' : onRoute D (i-1) Z := by
    refine ⟨hz,fun τ => ?_⟩
    rw [hsz τ]
    simp [route,min_eq_left hi',Nat.sub_eq_zero_of_le hi']
  rw [definite_on_route D hd i hi W hw, definite_on_route D hd (i-1) hi' Z hz',
    he,mass_ratio_eq] at hv
  exact hv
```

```lean
theorem half_of_measured_local (D : D7) (h : MeasuredPoint D) : HalfInput D :=
  ⟨massToP_of_volumes D h.1 (volumeMass_of_unfolding D h.2.1),
    definiteAtP_of_all D h.1,negativeRatios_of_all D h.2.1,h.2.2⟩
```

## 3. Portée de la réciproque

Extrait de `H4Ecart`. Le témoin construit dépend d’un point de mesure donné. La preuve vérifie séparément le défaut de normalisation et l’équivalence sous les deux hypothèses de mesure.

```lean
def twiceVolumes (D : D7) : D7 :=
  { D with
    vol := fun W => 2 * D.vol W
    vol_pos := fun W => mul_pos (by norm_num) (D.vol_pos W) }

theorem half_twice (D : D7) (h : HalfInput D) : HalfInput (twiceVolumes D) := by
  let _ := D.host.cmStar
  obtain ⟨hm,hp,hn,hd⟩ := h
  refine ⟨hm,?_,?_,hd⟩
  · intro W hw hs
    change massI D (pY D) ≤ 2 * D.vol W
    exact (hp W hw hs).trans (by linarith [D.vol_pos W])
  · intro i hi hu W hw hs
    obtain ⟨Z,hz,hsz,hv⟩ := hn i hi hu W hw hs
    refine ⟨Z,hz,hsz,?_⟩
    change (2 * D.vol Z) / (2 * D.vol W) ≤ inverseStep D i
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hv

theorem twice_not_definite (D : D7) (h : MeasuredPoint D) :
    ¬ DefiniteVolumeEqMass (twiceVolumes D) := by
  let _ := D.host.cmStar
  intro h'
  obtain ⟨W,hw⟩ := exists_on_route D (volumeMass_of_unfolding D h.2.1)
    (pY D) (demi_ranks D).1 (demi_ranks D).2.1
  have hv := definite_on_route D h.1 (pY D) le_rfl W hw
  have hv' := definite_on_route (twiceVolumes D) h' (pY D) le_rfl W hw
  change 2 * D.vol W = massI D (pY D) at hv'
  linarith [D.vol_pos W]

theorem separation_if_measured (D : D7) (h : MeasuredPoint D) :
    ∃ D' : D7, HalfInput D' ∧ ¬ MeasuredPoint D' :=
  ⟨twiceVolumes D,half_twice D (half_of_measured_local D h),
    fun h' => twice_not_definite D h h'.1⟩

/-- Le même domaine fondamental mesurerait deux volumes distincts. -/
theorem twice_not_volTie (D : D7) (h : VolTie D) : ¬ VolTie (twiceVolumes D) := by
  let _ := D.host.cmStar
  intro h'
  let W := D.sp.Y 0
  let P := (route D D.R.r).1
  let Q := (route D D.R.r).2
  have hw := route_top D
  obtain ⟨⟨μ,hμ⟩,hall⟩ := h W P Q hw.1 hw.2
  obtain ⟨⟨F,hF⟩,hvol⟩ := hall μ hμ
  have hv' := ((h' W P Q hw.1 hw.2).2 μ hμ).2 F hF
  have he : ENNReal.ofReal (D.vol W) = ENNReal.ofReal (2 * D.vol W) :=
    (hvol F hF).symm.trans hv'
  have ht := congrArg ENNReal.toReal he
  have hv := D.vol_pos W
  have hv2 : 0 < 2 * D.vol W := by positivity
  rw [ENNReal.toReal_ofReal hv.le, ENNReal.toReal_ofReal hv2.le] at ht
  linarith

/-- Avec les deux théorèmes de mesure au point considéré, VolTie rétablit
    précisément les deux obligations de MeasuredPoint. -/
theorem half_iff_measured_under_volume (D : D7) (ht : VolTie D)
    (hv : RT.GenusMassUnderVolume D) (hu : RT.MassRatioUnderVolume D) :
    HalfInput D ↔ MeasuredPoint D :=
  ⟨fun h => ⟨hv ht,hu ht,h.2.2.2⟩,half_of_measured_local D⟩
```

## 4. Implication finale dans le modèle

Extrait de `ReductionDemi`. L’hypothèse `halfFamilies` reste à établir. La [vérification du parcours des dépendances](AuditReductionDemi.lean) porte sur les types et les corps disponibles dans les modules listés, les déclarations de CYRILUMI et les dépendances couvertes par ce script.

```lean
def inputHalf (eD eL la eps : ℝ) : Prop :=
  ∃ (Fm : FamP eps) (CH C5 c6 C0 : ℝ),
    EFamC (Level.cyc PChar.one) Fm.toFamCore ∧ Fm.toFamCore.Windows la ∧
    0 ≤ eD ∧ 0 < CH ∧ 0 ≤ eL ∧ 0 < c6 ∧ 1 ≤ C0 ∧
    (∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.StandardLattice.HalfInput (Fm.D x i)) ∧ SlopesMF Fm ∧ SlopesNF Fm ∧ LatF Fm ∧ NodesF Fm ∧
    MatRealF Fm CH ∧ NuFullF Fm ∧ ChosenProviso Fm C0 ∧ ChosenCode Fm C0 CH ∧
    LossFSCyrilumi Fm eL ∧ CharF Fm ∧ WinF Fm ∧ ChosenTT Fm ∧ ChosenQD Fm C5 ∧
    ChosenThin Fm c6 ∧ LinkIRR Fm ∧ TuSize Fm ∧ (∃ A C x₀ : ℝ,
      max A (scalePower Fm.Ct) + 1 ≤ CH ∧ ∀ x ≥ x₀, ∀ i : Fm.Ix x,
        Cyrilumi.Cotes.DirectPoint Fm x i A C eD)

def halfFamilies : Prop :=
  ∃ la eD eL ε₁ : ℝ, 1 < la ∧ 0 < ε₁ ∧
    ∀ eps : ℝ, 0 < eps → eps < ε₁ → inputHalf eD eL la eps


theorem rh_of_half (h : halfFamilies) : RiemannHypothesis := by
  obtain ⟨la,eD,eL,ε₁,hla,hε,ar⟩ := h
  apply rh_of_fixed
  refine ⟨la,eD,eL,min ε₁ (1/52),hla,lt_min hε (by norm_num),?_⟩
  intro e hp hs
  obtain ⟨Fm,CH,C5,c6,C0,he,hwin,hD,hCH,hL,h6,h0,meas,hsm,hsn,hl,hn,hmat,hfull,
    hpr,hco,hloss,hchar,hw,htt,hqd,hthin,hi,ht,A,C,x₀,hpow,hsides⟩ := ar e hp (lt_of_lt_of_le hs (min_le_left _ _))
  have hlv := pair_of_half Fm hp (lt_of_lt_of_le hs (min_le_right _ _)) ht meas
  have hd : FixedDivision Fm eD CH := Cyrilumi.Cotes.fixed_of_direct Fm hpow hsides
  exact ⟨Fm,CH,C5,c6,C0,he,hwin,hD,hCH,hL,h6,h0,hlv,hsm,hsn,hl,hn,hmat,hfull,
    hpr,hco,hloss,hchar,hw,htt,hqd,hthin,hi,ht,hd⟩
```

## 5. Journaux

Les commandes ci-dessous ont été exécutées dans l’environnement de travail. La relecture utilise les imports extérieurs précompilés. Une liste d’axiomes usuels ne démontre pas les hypothèses figurant dans le type du théorème.

```text
lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o H4Demi.olean H4Demi.lean
'Formalism.MainNotions.StandardLattice.product_to_p' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.negative_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.volume_via_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.aggregate_via_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Cyrilumi.CreditFinal.half_of_measured' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.pair_of_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.pair_field_of_half' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 41.8 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o H4Pont.olean H4Pont.lean
'Formalism.MainNotions.StandardLattice.exists_on_route' depends on axioms: [propext, Classical.choice, Quot.sound]
'Formalism.MainNotions.StandardLattice.massToP_of_volumes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.half_of_measured_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.pair_field_of_half_local' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 42.3 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o H4Ecart.olean H4Ecart.lean
'Cyrilumi.CreditFinal.half_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.twice_not_definite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.separation_if_measured' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.twice_not_volTie' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cyrilumi.CreditFinal.half_iff_measured_under_volume' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 41.1 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o ReductionDemi.olean ReductionDemi.lean
'Cyrilumi.CreditFinal.rh_of_half' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 40.1 s

lean --tstack=131072 -j 2 --run RelecturePortee.lean H4Demi ReductionDemi
Lecture de H4Demi
Lecture de ReductionDemi
Socle extérieur, 11319 modules. Aucun module cible déjà chargé.
OK H4Demi | déclarations soumises 35 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK ReductionDemi | déclarations soumises 3 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 2 modules.

Exit = 0 | 24.0 s

lean.exe --tstack=131072 -j 2 -DmaxHeartbeats=4000000 -o AuditReductionDemi.olean AuditReductionDemi.lean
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
'Cyrilumi.CreditFinal.rh_of_half' depends on axioms: [propext, Classical.choice, Quot.sound]

Exit = 0 | 43.3 s
```

```text
lean --tstack=131072 -j 2 --run RelecturePortee.lean H4Demi H4Pont H4Ecart
Lecture de H4Demi
Lecture de H4Pont
Lecture de H4Ecart
Socle extérieur, 11248 modules. Aucun module cible déjà chargé.
OK H4Demi | déclarations soumises 35 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK H4Pont | déclarations soumises 14 | noms déjà présents 0 | non sûres ou partielles écartées 0
OK H4Ecart | déclarations soumises 9 | noms déjà présents 0 | non sûres ou partielles écartées 0
Relecture terminée pour 3 modules.

Exit = 0 | 23.7 s
```
