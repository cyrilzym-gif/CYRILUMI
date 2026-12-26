import RaccordMots
import CyrilumiSimultane

/-!
CYRILUMI · Du cadre de la preuve longue à la division avec crédit
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Les énoncés LinkDIV, CountF et LatF sont ceux d'Alpöge et Claude, ab0b7522.
La preuve ne suppose ni FixedDivision ni l'existence des témoins ClassMaps.
Le seuil utilisé est propre au point. Le théorème ne construit pas la famille.
-/
noncomputable section
namespace Cyrilumi.Cadre
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.Lnk
open Cyrilumi.PhaseV Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.CreditFinal
open Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost
open Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
open Formalism.RankGapBounds.WeightedMeanData
open Formalism.LFunctionChainParameters.WeightedSlopeBounds
open Formalism.LFunctionChainParameters.characterSumData
open Formalism.LFunctionChainParameters.ThickSetMeanBounds

variable {eps : ℝ} {D : D7} {L : SizeData₂ D} {C e H : ℝ}

theorem count_pair (Fm : FamP eps) (h : CountF Fm) : LevelPairFCyrilumi Fm := by
  obtain ⟨C,x₀,hC,h⟩ := h
  exact ⟨C,x₀,hC,fun x hx i u => ⟨(h x hx i u).1,(h x hx i u).2.1⟩⟩

theorem ordinary (h : LinkDIV_at L C e H) : DivisionSansComparaison L C e := by
  obtain ⟨a,_,b,c,d,f,g,k,_⟩ := h
  exact ⟨a,b,c,d,f,g,k⟩

/-- La coupure s-R est admissible. La coupure optimale m-R coûte
également zéro, où m est le minimum des valeurs sources et s leur moyenne. -/
theorem zero_at_both (h : LinkDIV_at L C e H) (hl : Lat_at D) :
    ∃ i, (∀ k, sourceValue D i ≤ sourceValue D k) ∧ sourceValue D i ≤ frameMean D ∧
      Cyrilumi.QuotientHN.quotientCost D (frameMean D - L.sc.x ^ H * L.sc.b) 0 = 0 ∧
      Cyrilumi.QuotientHN.quotientCost D (sourceValue D i - L.sc.x ^ H * L.sc.b) 0 = 0 := by
  obtain ⟨i,_,hi,_⟩ := word_minima D (limitAt L C e)
  have hmin : sourceValue D i ≤ frameMean D := floor_frame D hl hi
  have hh : frameMean D + D.div.RR.muMax ≤ L.sc.x ^ H * L.sc.b := h.2.1
  have hr := (ordinary h).2.2.2.1
  refine ⟨i,hi,hmin,Cyrilumi.QuotientHN.quotient_zero_of_fifth D _ 0 hr hl ?_,
    Cyrilumi.QuotientHN.quotient_zero_of_fifth D _ 0 hr hl ?_⟩ <;> linarith only [hmin,hh]

theorem priced (h : LinkDIV_at L C e H) (hl : Lat_at D) :
    ByWord D (limitAt L C e) (L.sc.x ^ H * L.sc.b) := by
  obtain ⟨i,_,hi,hz,_⟩ := zero_at_both h hl
  refine ⟨frameMean D - L.sc.x ^ H * L.sc.b,⟨i,by rwa [sub_add_cancel]⟩,fun j => ?_⟩
  rw [hz,add_zero]
  unfold limitAt
  linarith only [(ordinary h).2.2.2.2.2.1 j]

/-- Le témoin Fm et les deux exposants sont conservés sans augmentation. -/
theorem credit (Fm : FamP eps) (hd : LinkDIV Fm e H) (hl : LatF Fm) :
    DivisionCredit Fm e H := by
  obtain ⟨C,a,ha⟩ := hd
  obtain ⟨b,hb⟩ := hl
  apply (steps_iff Fm e H).mp
  refine ⟨C,max a b,fun x hx => ⟨fun i => ordinary (ha x (le_of_max_le_left hx) i),?_⟩⟩
  intro hx1 _ M t
  have h := ha x (le_of_max_le_left hx) (M.pt t)
  apply (step_check_iff _ _ _ (ordinary h).2.2.2.1).mpr
  have hp := priced h (hb x (le_of_max_le_right hx) (M.pt t))
  rw [M.s_sc hx1 t,M.s_x hx1] at hp
  exact hp

theorem together (Fm : FamP eps) (hd : LinkDIV Fm e H) (hl : LatF Fm) (hc : CountF Fm) :
    LevelPairFCyrilumi Fm ∧ DivisionCredit Fm e H ∧
    ∃ C₃ C₄ x₀ : ℝ, 0 ≤ C₄ ∧ ∀ x ≥ x₀, ∀ i : Fm.Ix x,
      LinkDIV_at (Fm.L x i) C₃ e H ∧ Count_at (Fm.L x i) C₄ ∧ Lat_at (Fm.D x i) ∧
      ByWord (Fm.D x i) (limitAt (Fm.L x i) C₃ e) (x ^ H * (Fm.L x i).sc.b) ∧
      Cyrilumi.QuotientHN.quotientCost (Fm.D x i) (frameMean (Fm.D x i) - x ^ H * (Fm.L x i).sc.b) 0 = 0 := by
  refine ⟨count_pair Fm hc,credit Fm hd hl,?_⟩
  obtain ⟨C,a,ha⟩ := hd
  obtain ⟨C',b,hc',hb⟩ := hc
  obtain ⟨r,hr⟩ := hl
  refine ⟨C,C',max (max a b) (max r (Fm.x1+1)),hc',?_⟩
  intro x hx i
  simp only [max_le_iff] at hx
  have hl := hr x hx.2.1 i
  have hd := ha x hx.1.1 i
  have hx1 : Fm.x1 < x := by linarith only [hx.2.2]
  obtain ⟨_,_,_,hz,_⟩ := zero_at_both hd hl
  have hp := priced hd hl
  rw [Fm.L_x x i hx1] at hz hp
  exact ⟨hd,hb x hx.1.2 i,hl,hp,hz⟩

#print axioms count_pair
#print axioms ordinary
#print axioms zero_at_both
#print axioms priced
#print axioms credit
#print axioms together
end Cyrilumi.Cadre
end
