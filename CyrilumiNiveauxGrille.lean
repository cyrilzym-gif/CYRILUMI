import CyrilumiGrille

/-!
CYRILUMI · 25 décembre 2026 · Passage d'un réseau de base distinct à RR
Cyril Szymanski avec ChatGPT et Codex. Les applications et leurs coûts
sont des données à justifier arithmétiquement.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.Passage
open Cyrilumi.QuotientHN

variable (D : D7) (hr : D.RRFull)
    {V ι I : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V] [Fintype ι] [DecidableEq ι] [Fintype I]
    (b : Basis ι D.what₂.LL V) (X : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (A : Submodule (𝓞 D.what₂.LL) V) (hX : ∀ v, IsUnit (X v).det) (hA : A.FG)
    (f : I → D.div.RR.V →ₗ[D.what₂.LL] V) (h : ℝ)
    (hmap : ∀ i, D.div.RR.L.map ((f i).restrictScalars (𝓞 D.what₂.LL)) ≤ A)
    (hht : ∀ i, htMap D.div.RR.b D.div.RR.X b X (f i) ≤ h)
    (hinj : ∀ x ∈ Submodule.span D.what₂.LL (D.div.RR.L : Set D.div.RR.V),
        (∀ i, f i x = 0) → x = 0)

include hr hX hA hmap hht hinj in
theorem clean_from_other (T : ℝ)
    (ht : positiveTotal (realize b X) A T (slopeNormalisingConstant D.what₂.LL) = 0) :
    clean D (T+h) := by
  have hb := transport_total D.div.RR.b D.div.RR.X b X D.div.RR.L A D.div_good.1 hX hr.1 hA
    f h hmap hht hinj T
  rw [ht, mul_zero] at hb
  refine le_antisymm hb ?_
  unfold positiveTotal
  rw [← excess_step_eq _ _ (place_lattice_structure _ _ _ D.div.RR.b D.div.RR.X
    D.div_good.1 D.div.RR.L hr.1).1]
  exact sum_nonneg fun _ _ => le_max_right _ _

include hr hX hA hmap hht hinj in
theorem charged_from_other (E : D7) (he : Adapts D E) (R T : ℝ)
    (ht : positiveTotal (realize b X) A T (slopeNormalisingConstant D.what₂.LL) = 0) :
    bill E R ≤ rankCharge D E (T+h) R :=
  clean_bound he hr (clean_from_other D hr b X A hX hA f h hmap hht hinj T ht) R

include hr hX hA hmap hht hinj in
theorem signed_from_other (E : D7) (he : Adapts D E) (R T : ℝ) :
    bill E R ≤
      (Fintype.card I : ℝ) * positiveTotal (realize b X) A T (slopeNormalisingConstant D.what₂.LL) /
        (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L : ℝ) +
        rankCharge D E (T+h) R := by
  have ht := cost_from_maps D (frame D) (frame D + (T+h)) hr b X A hX hA f h hmap hht hinj
  rw [show frame D + (T+h) - frame D - h = T by ring] at ht
  have hu := (sandwich he hr (frame D + (T+h)) R).2
  have ha : adjustment D E (frame D + (T+h)) R = rankCharge D E (T+h) R := by
    unfold adjustment rankCharge
    ring
  rw [ha] at hu
  unfold bill at hu ⊢
  linarith only [hu,ht]

#print axioms clean_from_other
#print axioms charged_from_other
#print axioms signed_from_other
end Cyrilumi.Passage
end