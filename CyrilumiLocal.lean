import CyrilumiLignes
import Formalism.QuotientMetricDivisors.LatticeGlueUnique

/-!
CYRILUMI · 25 décembre 2026 · Témoins locaux du réseau recollé
Cyril Szymanski avec ChatGPT et Codex. Les constructions glueLat, matLat,
localization₂ et l'identité de changement de cadre proviennent des travaux
d'Alpöge et Claude, version ab0b7522. L'interface emploie la forme de
avg_b et PJt. Les hypothèses arithmétiques qui les donnent restent à fournir.
-/

open Module NumberField IsDedekindDomain
open scoped Matrix
open Formalism.DivisionValues
open Formalism.HermitianLatticesTheory (majAt fcoord normAt)
open Formalism.IndefR.TransferLatticeStatement
open Formalism.BasicNotions (normAt_sq_eq_majAt)
open Cyrilumi.QuotientHN (kFrame)

noncomputable section
namespace Cyrilumi.Blocs

variable {K : Type} [Field K] [NumberField K]

abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

def allowed (w : Place K) : Set K :=
  (fun a : 𝓞 K => (a : K)) '' (w.asIdeal.primeCompl : Set (𝓞 K))

theorem glue_iff {d : ℕ} (L : Place K → Submodule (𝓞 K) (Fin d → K)) (x : Fin d → K) :
    x ∈ glueLat L ↔ ∀ w, ∃ a ∈ allowed w, a • x ∈ L w := by
  unfold glueLat
  rw [Submodule.mem_iInf]
  constructor
  · intro hx w
    obtain ⟨d,hd,hy⟩ := hx w
    exact ⟨(d:K), ⟨d,hd,rfl⟩, by
      rw [show (d:K) • x = d • x from IsScalarTower.algebraMap_smul K d x]
      exact hy⟩
  · intro hx w
    obtain ⟨_,⟨d,hd,rfl⟩,hy⟩ := hx w
    exact ⟨d,hd, by
      rw [← IsScalarTower.algebraMap_smul K d x]
      exact hy⟩

theorem avg_image {g d p q : ℕ}
    (U : Matrix (Fin g) (Fin p) K) (M : Submodule (𝓞 K) (Fin p → K))
    (V : Matrix (Fin d) (Fin q) K) (L : Submodule (𝓞 K) (Fin q → K))
    (I : (Fin d → K) →ₗ[K] (Fin g → K)) (P : Module.End K (Fin g → K))
    (Jt : Matrix (Fin p) (Fin q) K) (a : K)
    (hjt : ∀ t, I (V *ᵥ t) = U *ᵥ (Jt *ᵥ t))
    (havg : ∀ t ∈ M, ∃ y ∈ L, a • P (U *ᵥ t) = U *ᵥ (Jt *ᵥ y)) :
    ∀ z ∈ matLat U M, ∃ y ∈ matLat V L, I y = a • P z := by
  intro z hz
  obtain ⟨t,ht,rfl⟩ := hz
  obtain ⟨y,hy,he⟩ := havg t ht
  exact ⟨V *ᵥ y, ⟨y,hy,rfl⟩, (hjt y).trans he.symm⟩

variable [StarRing K]

theorem norm_scaled {V ι : Type} [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (hX : ∀ v, IsUnit (X v).det) (h : ℝ) (hh : 0 < h) (v : InfinitePlace K) (x : V) :
    normAt b X v x ^ 2 = h * normAt b (kFrame (fun _ => h) X) v x ^ 2 := by
  let c := Real.sqrt h
  have hc : 0 < c := Real.sqrt_pos.mpr hh
  have hu : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hi : ((c:ℂ) • X v)⁻¹ = (c:ℂ)⁻¹ • (X v)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hu,
      one_smul, Matrix.nonsing_inv_mul _ (hX v)]
  have he : fcoord b (kFrame (fun _ => h) X) v x = (c:ℂ)⁻¹ • fcoord b X v x := by
    change ((c:ℂ) • X v)⁻¹ *ᵥ Formalism.HermitianLatticesTheory.vecAt b v x = _
    rw [hi]
    exact Matrix.smul_mulVec _ _ _
  unfold normAt
  rw [he, Formalism.HN.PlaceOperatorNorms.cnorm_eq,
    Formalism.HN.PlaceOperatorNorms.cnorm_eq]
  have hnorm (z : ι → ℂ) :
      ‖(WithLp.toLp 2 ((c:ℂ)⁻¹ • z) : EuclideanSpace ℂ ι)‖ =
      c⁻¹ * ‖(WithLp.toLp 2 z : EuclideanSpace ℂ ι)‖ := by
    change ‖(c:ℂ)⁻¹ • (WithLp.toLp 2 z : EuclideanSpace ℂ ι)‖ = _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
  rw [hnorm, mul_pow, inv_pow, show c^2 = h from Real.sq_sqrt hh.le,
    ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]

theorem from_embedding {V ι Z ξ : Type}
    [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
    [AddCommGroup Z] [Module K Z] [Fintype ξ] [DecidableEq ξ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (u : Basis ξ K Z) (U : InfinitePlace K → Matrix ξ ξ ℂ)
    (hU : ∀ v, IsUnit (U v).det) (J : V →ₗ[K] Z) (h : ℕ) (hh : 0 < h)
    (he : ∀ v x y, majAt b X v x y =
      majAt u (kFrame (fun _ => (h:ℝ)) U) v (J x) (J y)) :
    ∀ v x, normAt u U v (J x) ^ 2 = (h:ℝ) * normAt b X v x ^ 2 := by
  intro v x
  rw [norm_scaled u U hU h (by positivity) v (J x),
    normAt_sq_eq_majAt, normAt_sq_eq_majAt, he]

#print axioms glue_iff
#print axioms avg_image
#print axioms norm_scaled
#print axioms from_embedding
end Cyrilumi.Blocs
end
