import CyrilumiCotes
import CyrilumiSommeLocale

/-!
CYRILUMI · Passage avec les contributions locales signées.
Cyril Szymanski avec ChatGPT et Codex. L'interface de représentation est
celle de CyrilumiCotes. La pente de la base vient de IndefRows.stepB
de la formalisation Alpöge et Claude, ab0b7522. Les données géométriques
et les bornes numériques restent à établir à chaque point.
-/
open Module NumberField IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (realize)
open Formalism.L2.Indef
open Cyrilumi.Cotes Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee
noncomputable section
namespace Cyrilumi.SommeLocale

variable {eps : ℝ} (Fm : FamP eps)

def SignedPoint (x : ℝ) (i : Fm.Ix x) (A C e : ℝ) : Prop :=
  SixPieces (Fm.L x i) C e ∧
  ∃ (Bs : DefBase (Fm.D x i).what₂.LL) (Df : DefSide Bs) (N : IndefNum Bs)
      (P : IndefSide Df N) (wf : Df.WF) (Λ : ℝ),
    kappaAt Fm x i = kMean P.κ ∧
    SideMaps (Fm.D x i) P (max 1 (baseCut Fm x i A + budget P.toIndefRows wf + 28*Λ)) Λ ∧
    avgExcess (realize (Pi.basisFun (Fm.D x i).what₂.LL (Fin P.D)) P.XE) P.RR
      (slopeNormalisingConstant (Fm.D x i).what₂.LL) (baseCut Fm x i A) ≤ 24*Λ ∧
    ∀ j, budget P.toIndefRows wf + 1 + 28*Λ ≤ limitAt (Fm.L x i) C e j

set_option maxHeartbeats 12000000 in
theorem base_division_of_signed
    {A C e CH x₀ : ℝ} (ha : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (sides : ∀ x ≥ x₀, ∀ i : Fm.Ix x, SignedPoint Fm x i A C e) :
    BaseDivision Fm e CH := by
  refine ⟨A, C, x₀, ha, fun x hx i => ?_⟩
  obtain ⟨six, Bs, Df, N, P, wf, Λ, hk, maps, he, words⟩ := sides x hx i
  have ht : baseCut Fm x i A = x ^ A * (Fm.L x i).sc.b - kMean P.κ := by
    unfold baseCut
    rw [hk]
  refine ⟨six, ?_⟩
  rw [ht] at maps he ⊢
  exact passage_from_cap (D := Fm.D x i) (P := P) wf six.2.2.2.1
    (budget P.toIndefRows wf) (finite_and_dual P.toIndefRows wf).2
    (x ^ A * (Fm.L x i).sc.b) Λ maps he (limitAt (Fm.L x i) C e) words

theorem fixed_of_signed {A C e CH x₀ : ℝ} (ha : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (sides : ∀ x ≥ x₀, ∀ i : Fm.Ix x, SignedPoint Fm x i A C e) :
    FixedDivision Fm e CH :=
  fixed_of_base Fm (base_division_of_signed Fm ha sides)

#print axioms base_division_of_signed
#print axioms fixed_of_signed
end Cyrilumi.SommeLocale
end
