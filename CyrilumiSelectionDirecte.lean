import Formalism.SharpRestriction.GlobalTheoremInputs
import Formalism.SharpRestriction.GlobalSchurBounds.TopDensityNGeSixteen

/-!
CYRILUMI · Sélection directe avec conservation des seuils extérieurs
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
On reprend le principe de DesWin (23–30), Alpöge et Claude, ab0b7522.
On impose la marge avant la sélection et on conserve les témoins.
Ce module ne dépend que des imports de référence indiqués ci-dessus.
-/
noncomputable section
namespace Cyrilumi.Selection
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk

def power (t : ℝ) := 9 * (max t 5 + 3) + 1

def Sharp {eps : ℝ} (Fm : FamP eps) (A : ℝ) : Prop :=
  ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (_ : Fm.x1 < x) (i : Fm.Ix x),
    (Fm.D x i).div.RR.muMax + DV.meanE (Fm.D x i) (fun u => Real.log ((Fm.X x i).kapR u)) ≤
      (Fm.L x i).sc.x ^ A * (Fm.L x i).sc.b

theorem margin (𝒞 : FamClass) (A : ℝ → List ℝ → ℝ) :
    Closed 𝒞 (fun {eps} Fm H => max (A eps Fm.cOut) (power Fm.Ct) + 1 ≤ H) := by
  refine ⟨1,one_pos,fun eps _ _ =>
    ⟨⟨1,fun _ => 1,fun l => max (A eps l) (power (l.getD 0 0)) + 1,fun _ => 1⟩,?_⟩⟩
  intro Fm H _ h
  exact h.2.2.1 H (by simp [FamP.cMid])

/-- Le système K est arbitraire, même après fixation de δ, de la classe
arithmétique et de la fonction d'exposants. Les objets de la conclusion
ne proviennent pas de sélections séparées. -/
def Selected (ℰ : FamClass) : Prop :=
  ∃ (𝒟 : FamClass) (A : ℝ → List ℝ → ℝ) (δ : ℝ), 0 < δ ∧
  ∀ eps : ℝ, 0 < eps → eps ≤ δ → ∀ K : TransportedAlt,
    ∃ (Fm : FamP eps) (H : ℝ), 𝒟 Fm ∧ ℰ Fm ∧ Fm.Large K H ∧ 0 < H ∧
      ChosenE Fm 3 H ∧ TuSize Fm ∧ DGamSize Fm ∧
      max (A eps Fm.cOut) (power Fm.Ct) + 1 ≤ H ∧
      Sharp Fm (A eps Fm.cOut) ∧ LinkDIV Fm 2 H ∧ CountF Fm ∧ LatF Fm

theorem keep (𝒟 𝒞 ℰ : FamClass)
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
      TuSize Fm → DGamSize Fm → DIVinN Fm → Sharp Fm (A eps Fm.cOut)) :
    Selected ℰ := by
  obtain ⟨A,hA⟩ := sharp
  have joined := (margin 𝒞 A).and (hA.and (num.and (eta.and (irr.and
    (small.and (div.and (rank.and (spec.and count))))))))
  obtain ⟨a,ha,rows⟩ := joined
  obtain ⟨b,hb,build⟩ := build
  refine ⟨𝒟,A,min a b,lt_min ha hb,?_⟩
  intro eps he hs K
  obtain ⟨T,hT⟩ := rows eps he (hs.trans (min_le_left _ _))
  obtain ⟨Fm,H,hD,_,hKT,chosen,tu,dg⟩ := build eps he (hs.trans (min_le_right _ _)) (K.sup T)
  obtain ⟨hk,ht⟩ := (Fm.large_sup K T H).mp hKT
  have hc := liftC Fm H hD chosen tu dg
  have host := liftE Fm hD
  obtain ⟨ha',hs',hn,heta,hi,hz,hd,hr,hsp,hcount⟩ := hT Fm H hc ht
  have hN := aux Fm he host hn hz
  have hdiv := hd tu dg heta hN
  obtain ⟨hnf,hmr⟩ := hr chosen
  have hlat : LatF Fm := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cp,_⟩ := chosen
    exact latF Fm hdiv hnf hmr (rrRankF_of Fm 2 H 3 (by norm_num) (hsp tu) cp hi hdiv)
  have hpos : 0 < H := by
    have hu := le_max_right (A eps Fm.cOut) (power Fm.Ct)
    unfold power at hu ha'
    linarith only [hu,ha',le_max_right Fm.Ct (5 : ℝ)]
  exact ⟨Fm,H,hD,host,hk,hpos,chosen,tu,dg,ha',hs' hc tu dg hN,hdiv,hcount,hlat⟩

#print axioms margin
#print axioms keep
end Cyrilumi.Selection
end
