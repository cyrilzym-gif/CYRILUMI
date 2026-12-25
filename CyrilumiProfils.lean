import CyrilumiAires
import CyrilumiCompensation

/-!
CYRILUMI · Des pentes de Harder–Narasimhan à la compensation
Cyril Szymanski avec ChatGPT et Codex.
Conventions de la formalisation Alpöge et Claude, version ab0b7522.
Le rang du réseau entier est strictement positif à chaque niveau.
La comparaison des codimensions reste une prémisse géométrique.
-/

open Finset NumberField Module Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.Paliers
open Cyrilumi.QuotientHN

/-- La normalisation dépend du cardinal de l'ensemble total, même pendant
l'induction sur les sous-ensembles. L'ordre des entrées est sans importance. -/
theorem finite_profile {n : ℕ} (u : Fin n → ℝ) (s : Finset (Fin n)) :
    ∃ x : Profile ℝ, (∀ z ∈ x, 0 ≤ z.2) ∧
      ∀ f : ℝ → ℝ, total f x = (∑ j ∈ s, f (u j)) / (n:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, fun f => by simp [total]⟩
  | @insert j s hj ih =>
    obtain ⟨x,hw,h⟩ := ih
    refine ⟨(u j,1/(n:ℝ)) :: x, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with he|he
      · subst z
        change 0 ≤ 1 / (n:ℝ)
        positivity
      · exact hw _ he
    · intro f
      rw [total,h f,sum_insert hj]
      ring

section One
variable {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : V →+ E) (A : Submodule R V)

def rDim : ℝ := (rk ρ A : ℝ)
def dimCut (g t : ℝ) : ℝ := (rk ρ (hnStep ρ A ((t-g)/2)) : ℝ)
def muHN (g : ℝ) : ℝ := 2 * (deg ρ A / rDim ρ A) + g
def avgExcess (g t : ℝ) : ℝ := positiveTotal ρ A t g / rDim ρ A

/-- La partie strictement sous le seuil est le complément du rang
du cran. Les pentes égales au seuil sont comptées dans le cran. -/
theorem hn_profile (hA : IsLat ρ A) (hr : 0 < rDim ρ A) (g : ℝ) :
    ∃ x : Profile ℝ, (∀ z ∈ x, 0 ≤ z.2) ∧ mass x = 1 ∧ avg x = muHN ρ A g ∧
      (∀ t, above x t = dimCut ρ A g t / rDim ρ A) ∧
      (∀ t, below x t = (rDim ρ A - dimCut ρ A g t) / rDim ρ A) ∧
      (∀ t, gain x t = avgExcess ρ A g t) := by
  obtain ⟨x,hw,h⟩ := finite_profile (fun j => 2 * slopeList ρ A j + g) univ
  have hn : (rk ρ A : ℝ) ≠ 0 := hr.ne'
  have hm : mass x = 1 := by
    unfold mass
    rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hn]
  have ha (t : ℝ) : above x t = dimCut ρ A g t / rDim ρ A := by
    unfold above dimCut rDim
    rw [h]
    simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, normalised_at ρ A hA t g]
  refine ⟨x,hw,hm,?_,ha,?_,?_⟩
  · unfold avg muHN rDim
    rw [h, sum_add_distrib, ← mul_sum,
      (polygon_slopes_characterization R V E ρ A hA).2.2.1, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    <;> ring
  · intro t
    have hu := split_mass x t
    rw [hm, ha] at hu
    rw [sub_div, div_self hr.ne']
    linarith only [hu]
  · intro t
    unfold gain avgExcess rDim positiveTotal
    rw [h, ← excess_step_eq ρ A hA]
    apply congrArg (fun z : ℝ => z / (rk ρ A : ℝ))
    refine sum_congr rfl fun j _ => ?_
    split
    · next hj => exact (max_eq_left (sub_nonneg.mpr hj)).symm
    · next hj => exact (max_eq_right (sub_nonpos.mpr (le_of_not_ge hj))).symm

theorem excess_anti (hA : IsLat ρ A) (g : ℝ) : Antitone (avgExcess ρ A g) := by
  intro s t hst
  unfold avgExcess rDim positiveTotal
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← excess_step_eq ρ A hA, ← excess_step_eq ρ A hA]
  exact sum_le_sum fun j _ => max_le_max (sub_le_sub_left hst _) le_rfl

theorem excess_nonneg (hA : IsLat ρ A) (g t : ℝ) : 0 ≤ avgExcess ρ A g t := by
  unfold avgExcess rDim positiveTotal
  rw [← excess_step_eq ρ A hA]
  exact div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) (Nat.cast_nonneg _)

end One

section Hermitian
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (A : Submodule (𝓞 K) V)

omit [IsTotallyComplex K] in
theorem muHN_eq : muHN (realize b X) A (slopeNormalisingConstant K) = muDef b X A := by
  change 2 * slope (realize b X) A + slopeNormalisingConstant K = muDef b X A
  unfold muDef slopeNormalisingConstant
  ring

theorem dual_muHN (hX : ∀ v, IsUnit (X v).det) (hA : A.FG)
    (hsp : Submodule.span K (A : Set V) = ⊤) (hr : 0 < rDim (realize b X) A) :
    muDef b.dualBasis (dualFrame X) (dualLat A) =
      - muHN (realize b X) A (slopeNormalisingConstant K) := by
  obtain ⟨hd,hd'⟩ := DualPolygon.deg_dual b X hX A hA hsp
  have hn : (rk (realize b X) A : ℝ) ≠ 0 := hr.ne'
  have hc (v : ℝ) : v * (rk (realize b X) A : ℝ) / (rk (realize b X) A : ℝ) = v := by
    rw [mul_div_assoc, div_self hn, mul_one]
  rw [← muHN_eq]
  unfold muHN rDim slopeNormalisingConstant logDisc
  rw [hd,hd',add_div,hc,neg_div]
  ring

end Hermitian

theorem cost_eq (D : D7) (hRR : D.RRFull) (s W : ℝ) :
    quotientCost D s W =
      avgExcess (realize D.div.RR.b D.div.RR.X) D.div.RR.L
        (slopeNormalisingConstant D.what₂.LL) (W-s) := by
  rw [quotientCost_primal D s W hRR]
  rfl

section Two
variable {R V E S W F : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Ring S] [AddCommGroup W] [Module S W]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (ρ : V →+ E) (A : Submodule R V) (σ : W →+ F) (B : Submodule S W)
    (hA : IsLat ρ A) (hB : IsLat σ B) (hr : 0 < rDim ρ A) (hs : 0 < rDim σ B)
    {g H c β Q : ℝ}

include hA hB hr hs in
theorem retain_ranks
    (lo : ∀ t, rDim ρ A * (rDim σ B - dimCut σ B g (t-H)) ≤
      (1+β)*rDim σ B * (rDim ρ A - dimCut ρ A g t))
    (hβ : 0 ≤ β) (hq : c-muHN ρ A g ≤ Q) :
    -muHN σ B g + avgExcess σ B g (c-H) ≤
      -muHN ρ A g + H + β*Q + (1+β)*avgExcess ρ A g c := by
  obtain ⟨x,_,mx,ax,_,lx,ex⟩ := hn_profile ρ A hA hr g
  obtain ⟨y,_,my,ay,_,ly,ey⟩ := hn_profile σ B hB hs g
  have hh (t : ℝ) : below y (t-H) ≤ (1+β)*below x t := by
    rw [ly,lx,← mul_div_assoc]
    apply (div_le_div_iff₀ hs hr).mpr
    linarith only [lo t]
  have h := retain x y mx my hh hβ (show c-avg x ≤ Q by rw [ax]; exact hq)
  rw [ax,ay,ex,ey] at h
  exact h
end Two

#print axioms finite_profile
#print axioms hn_profile
#print axioms excess_anti
#print axioms excess_nonneg
#print axioms muHN_eq
#print axioms dual_muHN
#print axioms cost_eq
#print axioms retain_ranks
end Cyrilumi.Paliers
end
