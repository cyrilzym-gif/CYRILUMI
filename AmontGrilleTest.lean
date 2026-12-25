import CyrilumiCotes

/-!
CYRILUMI · Grille de la base par recollement des images locales
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.

Les données matricielles sont celles de LeafC, LeafKer, LeafOneSquare et
de la partie locale de LeafFP dans la formalisation Alpöge et Claude,
révision ab0b7522. Ici c t représente le produit des rq au type t.
F w est la cible locale avant multiplication par l'inverse de ce produit.

La cible recollée est de type fini même lorsque le module M ne remplit
pas son espace ambiant. La somme de la pente maximale de cette cible et
de la hauteur de Ψ reste à majorer au seuil de la famille.
-/

open Module NumberField IsDedekindDomain
open scoped Matrix
open Formalism.HN Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.Indef
open Formalism.HermitianLatticesTheory (localization₂ realize)
open Cyrilumi.QuotientHN Cyrilumi.Paliers

noncomputable section
namespace Cyrilumi.Cotes

variable {K : Type} [Field K] [NumberField K] [StarRing K]
    {Bs : DefBase K} {Df : DefSide Bs} {N : IndefNum Bs} (P : IndefSide Df N)
    {n : ℕ} (c : Bs.Tup → K) (V : ∀ t, Matrix (Fin n) (Fin (Df.nV t)) K)
    (Ψ : Matrix (Fin n) (Fin P.D) K)
    (F : HeightOneSpectrum (𝓞 K) → Submodule (𝓞 K) (Fin n → K))

/-- Le noyau au type de base suffit. Une inclusion dans U remplace l'égalité. -/
theorem grid_injective (wf : Df.WF) (hc : c Bs.μ0 = 1)
    (hcomp : Ψ * P.ι Bs.μ0 * Df.Pq Bs.μ0 = (c Bs.μ0)⁻¹ • V Bs.μ0)
    (hker : LinearMap.ker (V Bs.μ0).mulVecLin ≤ Df.U Bs.μ0) :
    Function.Injective Ψ.mulVecLin := by
  rw [hc, inv_one, one_smul] at hcomp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨q,rfl⟩ := (P.l1c.1 Bs.μ0).2 x
  obtain ⟨a,rfl⟩ := wf.Pq_surj Bs.μ0 q
  have hv : a ∈ LinearMap.ker (V Bs.μ0).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hcomp]
    simp only [← Matrix.mulVec_mulVec]
    exact hx
  have hq : a ∈ LinearMap.ker (Df.Pq Bs.μ0).mulVecLin := hker hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hq
  rw [hq, Matrix.mulVec_zero]

def gridTarget : Submodule (𝓞 K) (Fin n → K) :=
  glueLat fun w => smulLat (c (P.μ w))⁻¹ (F w)

/-- Deux dénominateurs locaux suffisent, l'un pour RR, l'autre pour F. -/
theorem grid_image
    (hcomp : ∀ w, Ψ * P.ι (P.μ w) * Df.Pq (P.μ w) =
      (c (P.μ w))⁻¹ • V (P.μ w))
    (hfp : ∀ w : HeightOneSpectrum (𝓞 K),
      localization₂ w.asIdeal (matLat (V (P.μ w)) (Df.Mt (P.μ w))) ≤
      localization₂ w.asIdeal (F w)) :
    P.RR.map (Ψ.mulVecLin.restrictScalars (𝓞 K)) ≤ gridTarget P c F := by
  rintro _ ⟨x,hx,rfl⟩
  change x ∈ P.RR at hx
  unfold IndefData.RR glueLat at hx
  unfold gridTarget glueLat
  rw [Submodule.mem_iInf] at hx ⊢
  intro w
  obtain ⟨s,hs,hsx⟩ := hx w
  have him : s • (Ψ.mulVecLin.restrictScalars (𝓞 K)) x ∈
      matLat ((c (P.μ w))⁻¹ • V (P.μ w)) (Df.Mt (P.μ w)) := by
    rw [← hcomp w, matLat_mul, matLat_mul,
      ← (Ψ.mulVecLin.restrictScalars (𝓞 K)).map_smul s x]
    exact ⟨s • x, hsx, rfl⟩
  obtain ⟨z,hz,hz'⟩ := him
  change ((c (P.μ w))⁻¹ • V (P.μ w)).mulVec z =
    s • (Ψ.mulVecLin.restrictScalars (𝓞 K)) x at hz'
  rw [Matrix.smul_mulVec] at hz'
  have hv : (V (P.μ w)).mulVec z ∈ localization₂ w.asIdeal (F w) := by
    apply hfp w
    refine ⟨1, w.asIdeal.primeCompl.one_mem, ?_⟩
    rw [one_smul]
    exact ⟨z,hz,rfl⟩
  obtain ⟨r,hr,hvr⟩ := hv
  refine ⟨r * s, mul_mem hr hs, ?_⟩
  rw [mul_smul, ← hz']
  refine ⟨r • (V (P.μ w)).mulVec z, hvr, ?_⟩
  change (c (P.μ w))⁻¹ • (r • (V (P.μ w)).mulVec z) =
    r • ((c (P.μ w))⁻¹ • (V (P.μ w)).mulVec z)
  simp only [← IsScalarTower.algebraMap_smul K r]
  exact smul_comm _ _ _

/-- On majore toutes les cibles locales par une somme finie. Le passage
local-global et la noethérianité donnent le type fini de la cible recollée. -/
theorem gridTarget_fg (M : Submodule (𝓞 K) (Fin n → K)) (hM : M.FG)
    (hF : ∀ w, (F w).FG) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hout : ∀ w, w ∉ T → F w = M) :
    (gridTarget P c F).FG := by
  classical
  let L := fun w => smulLat (c (P.μ w))⁻¹ (F w)
  let L₀ := smulLat (c Bs.μ0)⁻¹ M
  have hL : ∀ w, (L w).FG := fun w => (hF w).map _
  have cover (S : Finset (HeightOneSpectrum (𝓞 K))) :
      ∃ U : Submodule (𝓞 K) (Fin n → K), U.FG ∧ L₀ ≤ U ∧ ∀ w ∈ S, L w ≤ U := by
    induction S using Finset.induction_on with
    | empty => exact ⟨L₀, hM.map _, le_rfl, by simp⟩
    | insert y S _ ih =>
      obtain ⟨U,hu,h₀,hS⟩ := ih
      refine ⟨L y ⊔ U, (hL y).sup hu, h₀.trans le_sup_right, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact le_sup_left
      · exact (hS w hw).trans le_sup_right
  obtain ⟨U,hU,h₀,hS⟩ := cover (P.Tw ∪ T)
  have hle (w) : L w ≤ U := by
    by_cases hw : w ∈ P.Tw ∪ T
    · exact hS w hw
    have hm : P.μ w = Bs.μ0 := by
      by_contra hn
      exact hw (Finset.mem_union.mpr (Or.inl ((P.h0.2 w).mpr hn)))
    have ht : w ∉ T := fun ht => hw (Finset.mem_union.mpr (Or.inr ht))
    unfold L
    rw [hm, hout w ht]
    exact h₀
  have hN := isNoetherian_of_fg_of_noetherian U hU
  refine isNoetherian_submodule.mp hN _ ?_
  intro x hx
  apply GluingInclusion.lg (NumberField.RingOfIntegers.not_isField K)
  intro w
  unfold gridTarget glueLat at hx
  obtain ⟨s,hs,hsx⟩ := (Submodule.mem_iInf _).mp hx w
  exact ⟨s,hs,hle w hsx⟩

set_option maxHeartbeats 4000000 in
theorem grid_of_matrices [IsTotallyComplex K] (wf : Df.WF)
    (hc : c Bs.μ0 = 1)
    (hcomp : ∀ t, (t = Bs.μ0 ∨ ∃ w, P.μ w = t) →
      Ψ * P.ι t * Df.Pq t = (c t)⁻¹ • V t)
    (hker : LinearMap.ker (V Bs.μ0).mulVecLin ≤ Df.U Bs.μ0)
    (hfp : ∀ w : HeightOneSpectrum (𝓞 K),
      localization₂ w.asIdeal (matLat (V (P.μ w)) (Df.Mt (P.μ w))) ≤
      localization₂ w.asIdeal (F w))
    (M : Submodule (𝓞 K) (Fin n → K)) (hM : M.FG)
    (hF : ∀ w, (F w).FG) (T : Finset (HeightOneSpectrum (𝓞 K)))
    (hout : ∀ w, w ∉ T → F w = M)
    (Y : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (hY : ∀ v, IsUnit (Y v).det)
    {T₀ η Λ : ℝ} (hη : 0 ≤ η)
    (ht : muMaxDef (Pi.basisFun K (Fin n)) Y (gridTarget P c F) +
      htMap (Pi.basisFun K (Fin P.D)) (kFrame P.κ P.XE)
        (Pi.basisFun K (Fin n)) Y Ψ.mulVecLin ≤ T₀ + η)
    (hs : η ≤ 24*Λ ∨ η *
      (dimCut (realize (Pi.basisFun K (Fin P.D)) P.XE) P.RR
        (slopeNormalisingConstant K) (T₀ - kMean P.κ) /
        rDim (realize (Pi.basisFun K (Fin P.D)) P.XE) P.RR) ≤ 24*Λ) :
    avgExcess (realize (Pi.basisFun K (Fin P.D)) P.XE) P.RR
      (slopeNormalisingConstant K) (T₀ - kMean P.κ) ≤ 24*Λ :=
  grid_of_total P wf (Pi.basisFun K (Fin n)) Y hY (gridTarget P c F)
    (gridTarget_fg P c F M hM hF T hout) Ψ.mulVecLin
    (grid_image P c V Ψ F (fun w => hcomp _ (Or.inr ⟨w,rfl⟩)) hfp)
    (grid_injective P c V Ψ wf hc (hcomp _ (Or.inl rfl)) hker) hη ht hs

/-- On peut choisir comme cibles les images locales elles-mêmes. Le contrôle
des dénominateurs n'intervient alors que dans l'estimation de la pente. -/
def gridValues : Submodule (𝓞 K) (Fin n → K) :=
  gridTarget P c (fun w => matLat (V (P.μ w)) (Df.Mt (P.μ w)))

set_option maxHeartbeats 4000000 in
theorem grid_of_values [IsTotallyComplex K] (wf : Df.WF)
    (hc : c Bs.μ0 = 1)
    (hcomp : ∀ t, (t = Bs.μ0 ∨ ∃ w, P.μ w = t) →
      Ψ * P.ι t * Df.Pq t = (c t)⁻¹ • V t)
    (hker : LinearMap.ker (V Bs.μ0).mulVecLin ≤ Df.U Bs.μ0)
    (Y : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) (hY : ∀ v, IsUnit (Y v).det)
    {T₀ η Λ : ℝ} (hη : 0 ≤ η)
    (ht : muMaxDef (Pi.basisFun K (Fin n)) Y (gridValues P c V) +
      htMap (Pi.basisFun K (Fin P.D)) (kFrame P.κ P.XE)
        (Pi.basisFun K (Fin n)) Y Ψ.mulVecLin ≤ T₀ + η)
    (hs : η ≤ 24*Λ ∨ η *
      (dimCut (realize (Pi.basisFun K (Fin P.D)) P.XE) P.RR
        (slopeNormalisingConstant K) (T₀ - kMean P.κ) /
        rDim (realize (Pi.basisFun K (Fin P.D)) P.XE) P.RR) ≤ 24*Λ) :
    avgExcess (realize (Pi.basisFun K (Fin P.D)) P.XE) P.RR
      (slopeNormalisingConstant K) (T₀ - kMean P.κ) ≤ 24*Λ := by
  have hfg (t : Bs.Tup) : (matLat (V t) (Df.Mt t)).FG :=
    (wf.Mt_lat t).fg.map _
  refine grid_of_matrices P c V Ψ (fun w => matLat (V (P.μ w)) (Df.Mt (P.μ w)))
    wf hc hcomp hker (fun _ => le_rfl) _ (hfg Bs.μ0) (fun w => hfg (P.μ w))
    P.Tw ?_ Y hY hη ht hs
  intro w hw
  have hm : P.μ w = Bs.μ0 := by
    by_contra hn
    exact hw ((P.h0.2 w).mpr hn)
  rw [hm]

#print axioms grid_injective
#print axioms grid_image
#print axioms gridTarget_fg
#print axioms grid_of_matrices
#print axioms grid_of_values

end Cyrilumi.Cotes
end
