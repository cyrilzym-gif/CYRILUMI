import CyrilumiColonnes
import Formalism.LocalRingCardinality.Lemmas
import Formalism.HarderNarasimhan.HarderNarasimhanProofs.HtGram
import Formalism.HarderNarasimhan.HarderNarasimhanProofs.SlopeIneqMean

/-!
CYRILUMI · 25 décembre 2026 · Recollement et hauteur des applications simples
Cyril Szymanski avec ChatGPT et Codex. L'interface locale est inspirée de
RowGSurj.lean, l. 19–30 et 159–166, dans la preuve Alpöge et Claude.
Les propriétés locales, les identifications métriques et la contraction
ambiante sont des hypothèses explicites.
-/

open Finset NumberField Module Formalism.HN Formalism.BasicNotions
open Formalism.HermitianLatticesTheory (majAt normAt)
noncomputable section
namespace Cyrilumi.Blocs

variable {K V W Z G Ω : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [AddCommGroup Z] [Module K Z]

/-- Les ensembles locaux peuvent être les images par les matrices de lignes.
Les dénominateurs sont choisis séparément à chaque place. -/
theorem descend (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (P : Z →ₗ[K] Z)
    (r : G → Z →ₗ[K] Z) (a : K) (hi : Function.Injective I)
    (hr : LinearMap.range P ≤ LinearMap.range I)
    (D : Ω → Set K) (M : Ω → Set Z) (L : Ω → Set W)
    (hsrc : ∀ g, ∀ x ∈ A, ∀ w, ∃ d ∈ D w, d • r g (J x) ∈ M w)
    (havg : ∀ w, ∀ z ∈ M w, ∃ y ∈ L w, I y = a • P z)
    (hglue : ∀ y, (∀ w, ∃ d ∈ D w, d • y ∈ L w) → y ∈ B) :
    ∃ f : G → V →ₗ[K] W, (∀ g x, I (f g x) = a • P (r g (J x))) ∧
      ∀ g, A.map ((f g).restrictScalars (𝓞 K)) ≤ B := by
  obtain ⟨U,hu⟩ := LinearMap.exists_leftInverse_of_injective I (LinearMap.ker_eq_bot.mpr hi)
  let f (g : G) := U ∘ₗ (a • (P ∘ₗ r g ∘ₗ J))
  have he (g : G) (x : V) : I (f g x) = a • P (r g (J x)) := by
    change I (U (a • P (r g (J x)))) = _
    have ht : a • P (r g (J x)) ∈ LinearMap.range I :=
      (LinearMap.range I).smul_mem _ (hr ⟨_,rfl⟩)
    obtain ⟨y,hy⟩ := ht
    rw [← hy]
    exact congrArg I (show U (I y) = y from LinearMap.congr_fun hu y)
  refine ⟨f, he, ?_⟩
  intro g y hy
  obtain ⟨x,hx,rfl⟩ := hy
  change f g x ∈ B
  apply hglue
  intro w
  obtain ⟨d,hd,hz⟩ := hsrc g x hx w
  obtain ⟨z,hz',h⟩ := havg w _ hz
  have eq : d • f g x = z := by
    apply hi
    rw [map_smul, he, h, map_smul, smul_comm d a]
  exact ⟨d, hd, eq.symm ▸ hz'⟩

variable [StarRing K] [IsTotallyComplex K]
    {ι κ ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ξ] [DecidableEq ξ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (u : Basis ξ K Z) (U : InfinitePlace K → Matrix ξ ξ ℂ)

theorem sq_nat (v : InfinitePlace K) (a : ℕ) (z : Z) :
    normAt u U v ((a:K) • z) ^ 2 = (a:ℝ)^2 * normAt u U v z ^ 2 := by
  rw [normAt_sq_eq_majAt, normAt_sq_eq_majAt, HeightGram.majAt_smul]
  simp only [map_natCast, star_natCast, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, sub_zero, add_zero, pow_two]

theorem height_simple (hX : ∀ v, IsUnit (X v).det) (hU : ∀ v, IsUnit (U v).det)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (Q : Z →ₗ[K] Z) (f : V →ₗ[K] W)
    (h₀ h₁ : ℕ) (h0 : 0 < h₀) (h1 : 0 < h₁)
    (hj : ∀ v x, normAt u U v (J x) ^ 2 = (h₁:ℝ) * normAt b X v x ^ 2)
    (hi : ∀ v y, normAt u U v (I y) ^ 2 = (h₀:ℝ) * normAt c Y v y ^ 2)
    (hf : ∀ x, I (f x) = (h₀:K) • Q (J x))
    (hq : ∀ v, opNormAt u U u U v Q ≤ 1) :
    htMap b X c Y f ≤ Real.log ((h₀:ℝ) * h₁) := by
  have h0' : 0 < (h₀ : ℝ) := by exact_mod_cast h0
  have hg : 1 ≤ (h₀:ℝ) * h₁ := by
    have he : 1 ≤ h₀ * h₁ := Nat.mul_pos h0 h1
    exact_mod_cast he
  have hsq (v : InfinitePlace K) : opNormAt b X c Y v f ^ 2 ≤ ((h₀:ℝ) * h₁)^1 := by
    rw [pow_one]
    apply opNormAt_sq_le b X c Y hX v (IsTotallyComplex.isComplex v) f _
      (by positivity)
    intro x
    rw [← normAt_sq_eq_majAt, ← normAt_sq_eq_majAt]
    have hn : normAt u U v (Q (J x)) ≤ normAt u U v (J x) := by
      exact (PlaceOperatorNorms.normAt_map_le u U u U hU v Q (J x)).trans
        ((mul_le_mul_of_nonneg_right (hq v) (normAt_nonneg _ _ _ _)).trans (one_mul _).le)
    apply le_of_mul_le_mul_left _ h0'
    rw [← hi, hf, sq_nat]
    calc
      _ ≤ (h₀:ℝ)^2 * normAt u U v (J x)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normAt_nonneg _ _ _ _) hn 2) (sq_nonneg _)
      _ = _ := by rw [hj]; ring
  simpa only [Nat.cast_one,one_mul] using
    Cyrilumi.Passage.height_column b X c Y f _ hg 1 hsq

#print axioms descend
#print axioms sq_nat
#print axioms height_simple
end Cyrilumi.Blocs
end
