import CyrilumiCadreFixe
import CyrilumiSelectionDirecte

/-!
CYRILUMI · Conservation des données de sélection dans les deux seuils
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Les hypothèses arithmétiques sont celles de la formalisation Alpöge
et Claude (ab0b7522). On garde les conditions originales et leurs témoins.
-/
noncomputable section
namespace Cyrilumi.Cadre
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk
open Cyrilumi.Portee Cyrilumi.Cotes Cyrilumi.Selection Cyrilumi.PhaseV
open Cyrilumi.Paliers

def Joint (ℰ : FamClass) : Prop :=
  ∃ (𝒟 : FamClass) (δ : ℝ), 0 < δ ∧
  ∀ eps : ℝ, 0 < eps → eps ≤ δ → ∀ K : TransportedAlt,
    ∃ (Fm : FamP eps) (H : ℝ), 𝒟 Fm ∧ ℰ Fm ∧ Fm.Large K H ∧ 0 < H ∧
      ChosenE Fm 3 H ∧ TuSize Fm ∧ DGamSize Fm ∧
      LinkDIV Fm 2 H ∧ CountF Fm ∧ LatF Fm ∧ LevelPairFCyrilumi Fm ∧
      DivisionCredit Fm 2 H ∧ FixedDivision Fm 2 H ∧
      ∃ C₃ C₄ x₀ : ℝ, 0 ≤ C₄ ∧ ∀ x ≥ x₀, ∀ i : Fm.Ix x,
        LinkDIV_at (Fm.L x i) C₃ 2 H ∧ Count_at (Fm.L x i) C₄ ∧ Lat_at (Fm.D x i) ∧
        ByWord (Fm.D x i) (limitAt (Fm.L x i) C₃ 2) (x ^ H * (Fm.L x i).sc.b) ∧
        Cyrilumi.QuotientHN.quotientCost (Fm.D x i)
          (frameMean (Fm.D x i) - x ^ H * (Fm.L x i).sc.b) 0 = 0 ∧
        Cyrilumi.QuotientHN.quotientCost (Fm.D x i) (cutoff Fm x i H) 0 = 0

theorem transmit (ℰ : FamClass) (h : Selected ℰ) : Joint ℰ := by
  obtain ⟨𝒟,A,δ,hδ,sel⟩ := h
  refine ⟨𝒟,δ,hδ,?_⟩
  intro eps he hs K
  obtain ⟨Fm,H,hd,host,hk,hpos,ch,tu,dg,marginA,sharp,div,count,lat⟩ := sel eps he hs K
  obtain ⟨pair,cred,C,C',a,hC,ha⟩ := together Fm div lat count
  have parts : ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x,
      DivisionSansComparaison (Fm.L x i) C 2 := by
    obtain ⟨c,r,h⟩ := div
    exact ⟨c,r,fun x hx i => ordinary (h x hx i)⟩
  obtain ⟨fixe,b,hb⟩ := fixed_from_parts Fm (A := A eps Fm.cOut) (H := H) marginA parts sharp lat
  refine ⟨Fm,H,hd,host,hk,hpos,ch,tu,dg,div,count,lat,pair,cred,fixe,C,C',max a b,hC,?_⟩
  intro x hx i
  obtain ⟨h₃,h₄,hl,hp,hz⟩ := ha x (le_of_max_le_left hx) i
  exact ⟨h₃,h₄,hl,hp,hz,hb x (le_of_max_le_right hx) i⟩

#print axioms transmit
end Cyrilumi.Cadre
end
