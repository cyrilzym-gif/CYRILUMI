import CyrilumiSelectionDirecte

/-!
CYRILUMI · Ajouter une propriété stable sans perdre la liberté de choix
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Utilise DesignExists, Closed et FamP.large_sup de la formalisation Alpöge
et Claude (ParamsHeightRankConstant, ab0b7522).
-/
noncomputable section
namespace Cyrilumi.Selection
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk

theorem enrich (𝒟 𝒞 𝒳 : FamClass) (build : DesignExists 𝒟 3)
    (liftC : ∀ {eps : ℝ} (Fm : FamP eps) (H : ℝ), 𝒟 Fm → ChosenE Fm 3 H →
      TuSize Fm → DGamSize Fm → 𝒞 Fm)
    (extra : Closed 𝒞 fun Fm _ => 𝒳 Fm) :
    DesignExists (fun Fm => 𝒟 Fm ∧ 𝒳 Fm) 3 := by
  obtain ⟨a,ha,rows⟩ := extra
  obtain ⟨b,hb,build⟩ := build
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro eps he hs K
  obtain ⟨T,hT⟩ := rows eps he (hs.trans (min_le_left _ _))
  obtain ⟨Fm,H,hD,h0,hKT,ch,tu,dg⟩ := build eps he (hs.trans (min_le_right _ _)) (K.sup T)
  obtain ⟨hk,ht⟩ := (Fm.large_sup K T H).mp hKT
  exact ⟨Fm,H,⟨hD,hT Fm H (liftC Fm H hD ch tu dg) ht⟩,h0,hk,ch,tu,dg⟩

theorem retain (𝒟 𝒞 ℰ 𝒳 : FamClass)
    (build : DesignExists 𝒟 3)
    (liftC : ∀ {eps : ℝ} (Fm : FamP eps) (H : ℝ), 𝒟 Fm → ChosenE Fm 3 H →
      TuSize Fm → DGamSize Fm → 𝒞 Fm)
    (liftE : ∀ {eps : ℝ} (Fm : FamP eps), 𝒟 Fm → ℰ Fm)
    (aux : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → ℰ Fm →
      LinkN Fm → SmallLevelRankEq Fm → DIVinN Fm)
    (num : Closed 𝒞 fun Fm _ => LinkN Fm)
    (eta : Closed 𝒞 fun Fm _ => LinkEta Fm)
    (irr : Closed 𝒞 fun Fm _ => LinkIRR Fm)
    (small : Closed 𝒞 fun Fm _ => SmallLevelRankEq Fm)
    (div : Closed 𝒞 fun Fm H => TuSize Fm → DGamSize Fm → LinkDIVt Fm 2 H)
    (rank : Closed 𝒞 fun Fm H => ChosenE Fm 3 H → NuFullF Fm ∧ J.MuRank Fm)
    (spec : Closed 𝒞 fun Fm _ => TuSize Fm → LinkS Fm 3)
    (count : Closed 𝒞 fun Fm _ => CountF Fm)
    (sharp : ∃ A : ℝ → List ℝ → ℝ, Closed 𝒞 fun {eps} Fm _ => 𝒞 Fm →
      TuSize Fm → DGamSize Fm → DIVinN Fm → Sharp Fm (A eps Fm.cOut))
    (extra : Closed 𝒞 fun Fm _ => 𝒳 Fm) :
    Selected (fun Fm => ℰ Fm ∧ 𝒳 Fm) :=
  keep (fun Fm => 𝒟 Fm ∧ 𝒳 Fm) 𝒞 (fun Fm => ℰ Fm ∧ 𝒳 Fm)
    (enrich 𝒟 𝒞 𝒳 build liftC extra)
    (fun Fm H h => liftC Fm H h.1)
    (fun Fm h => ⟨liftE Fm h.1,h.2⟩)
    (fun Fm he h => aux Fm he h.1)
    num eta irr small div rank spec count sharp

#print axioms enrich
#print axioms retain
end Cyrilumi.Selection
end
