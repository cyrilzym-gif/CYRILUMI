import CyrilumiChoixCommun
import CyrilumiTransmission

/-!
CYRILUMI · Les deux entrées de masse donnent le volume exact
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
On déplie fam0, FlipTwoThree (476–477), et BaseVolumeEqualsMass,
TheoremThreeOfExplicitAndCompact (89), formalisation Alpöge et Claude
ab0b7522. Les preuves utilisent les calculs locaux de Masse et H4Demi.
-/
noncomputable section
namespace Cyrilumi.Cadre
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Cyrilumi.CreditFinal Cyrilumi.Selection

def OnFamily {eps : ℝ} (Fm : FamP eps) (P : D7 → Prop) : Prop :=
  ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, P (Fm.D x i)

def MassInputs : FamClass := fun Fm =>
  OnFamily Fm MassRatio₂ ∧ OnFamily Fm (fun D => volY0 D = massI D D.R.r)

def ExactOn : FamClass := fun Fm =>
  ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x,
    volY0 (Fm.D x i) = referenceMass (Fm.D x i) ∧ VolumeAtTop (Fm.D x i)

theorem exact_at (D : D7) (h : MassRatio₂ D) (v : volY0 D = massI D D.R.r) :
    volY0 D = referenceMass D ∧ VolumeAtTop D := by
  have hm : volY0 D = referenceMass D :=
    v.trans (mass_band_product D (band_of_mass D h) (host_v_pos D)).2.2
  refine ⟨hm,?_⟩
  unfold VolumeAtTop
  rw [← hm]
  exact mul_le_of_le_one_left (D.vol_pos _).le (pow_le_one₀ (by norm_num) (by norm_num))

theorem exact_on {eps : ℝ} (Fm : FamP eps) (h : MassInputs Fm) : ExactOn Fm := by
  obtain ⟨⟨a,ha⟩,b,hb⟩ := h
  refine ⟨max (max a b) (Fm.x1+1),?_⟩
  intro x hx i
  simp only [max_le_iff] at hx
  have hx1 : Fm.x1 < x := by linarith only [hx.2]
  exact exact_at _ (ha x hx.1.1 hx1 i) (hb x hx.1.2 hx1 i)

theorem retain_volume (ℰ : FamClass)
    (h : Selected (fun Fm => ℰ Fm ∧ MassInputs Fm)) :
    Joint (fun Fm => ℰ Fm ∧ ExactOn Fm ∧ TopOn Fm) := by
  apply transmit
  obtain ⟨𝒟,A,δ,hδ,sel⟩ := h
  refine ⟨𝒟,A,δ,hδ,?_⟩
  intro eps he hs K
  obtain ⟨Fm,H,hD,⟨host,hm⟩,rest⟩ := sel eps he hs K
  have hv := exact_on Fm hm
  refine ⟨Fm,H,hD,⟨host,hv,?_⟩,rest⟩
  obtain ⟨a,ha⟩ := hv
  exact ⟨a,fun x hx i => (ha x hx i).2⟩

#print axioms exact_at
#print axioms exact_on
#print axioms retain_volume
end Cyrilumi.Cadre
end
