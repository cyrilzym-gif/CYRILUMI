import CyrilumiLignesDeFace

/-!
CYRILUMI · Les mêmes lignes de référence sur les fenêtres communes
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Sélection conditionnelle aux données arithmétiques sur la classe préparée.
Les types de référence sont ceux d'Alpöge et Claude, ab0b7522.
-/
noncomputable section
namespace Cyrilumi.Transfert.Face
open Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism Formalism.HC Formalism.MainNotions Formalism.BasicNotions
open Formalism.MainNotions.Lnk UpperTheory.Top
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Cyrilumi.BudgetFinal Cyrilumi.PhaseV Formalism.FrobeniusOrbits
open Cyrilumi.Portee Cyrilumi.Cadre Cyrilumi.CreditFinal Cyrilumi.Selection
open Cyrilumi.Cotes Cyrilumi.Cotes.Representations
open Cyrilumi.Blocs Cyrilumi.QuotientHN Cyrilumi.Paliers
open Formalism.MainNotions.PrimeDegreeVariant (frg)


theorem select_faces
    (𝒟 : FamClass) (ψ : PChar) (e : ℝ) (A : ℝ → List ℝ → ℝ)
    (build : DesignExists 𝒟 3)
    (char : ∀ {eps : ℝ} (Fm : FamP eps), 𝒟 Fm → CharacterClass ψ Fm)
    (mass : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun Fm _ => Cyrilumi.Cadre.MassInputs Fm)
    (count : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun Fm _ => CountF Fm)
    (six : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun Fm _ => PiecesOn Fm e)
    (packets : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun {eps} Fm _ =>
      Cyrilumi.Cadre.MassInputs Fm → CountF Fm → PiecesOn Fm e → CommonRowsOn Fm (A eps Fm.cOut) e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℝ, 0 < eps → eps < δ → ∀ K : TransportedAlt,
      ∃ (Fm : FamP eps) (H C C₄ : ℝ), 𝒟 Fm ∧ Fm.Large K H ∧ 0 < H ∧ 0 ≤ C₄ ∧
        ChosenE Fm 3 H ∧ TuSize Fm ∧ DGamSize Fm ∧ CharacterClass ψ Fm ∧
        max (max (A eps Fm.cOut) 0 + 1) (scalePower Fm.Ct) + 1 ≤ H ∧
        CountF Fm ∧ LevelPairFCyrilumi Fm ∧ BaseDivision Fm e H ∧ FixedDivision Fm e H ∧
        CommonRowsOn Fm (A eps Fm.cOut) e ∧
        ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ 4 ≤ Y ∧ 2 * Y ≤ Y ^ (3/2 : ℝ) ∧
          ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (3/2 : ℝ) → x ∈ Fm.Win ∧ Nonempty (Fm.Ix x) ∧
            ∀ i : Fm.Ix x, volY0 (Fm.D x i) = referenceMass (Fm.D x i) ∧
              Count_at (Fm.L x i) C₄ ∧
              ∃ Rw : DivisionRowsFace (Fm.L x i),
                Nonempty (DivisionPackageFace Rw C e) ∧ BaseAt Rw (A eps Fm.cOut) ∧
                (Fm.D x i).div.RR.muMax ≤ baseCut Fm x i (A eps Fm.cOut) + 14 * lam0 (Fm.D x i) ∧
                (Fm.D x i).div.RR.muDual ≤ Rw.what₂.muCC + 1 + 28 * lam0 (Fm.D x i) ∧
                ∀ u, Rw.what₂.muCC + 1 + 28 * lam0 (Fm.D x i) ≤
                  Cyrilumi.Cotes.limitAt (Fm.L x i) C e u := by
  obtain ⟨a,ha,rows⟩ := (margin (Cyrilumi.CreditFinal.Ready 𝒟 3)
    (fun eps c => max (A eps c) 0 + 1)).and
    (mass.and (count.and (six.and packets)))
  obtain ⟨b,hb,build⟩ := build
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro eps he hs K
  obtain ⟨T,hT⟩ := rows eps he (hs.le.trans (min_le_left _ _))
  obtain ⟨Fm,H,hD,_,hKT,hch,htu,hdg⟩ := build eps he
    (hs.le.trans (min_le_right _ _)) (K.sup T)
  obtain ⟨hk,ht⟩ := (Fm.large_sup K T H).mp hKT
  obtain ⟨hm,hv,h4,h6,bp⟩ := hT Fm H ⟨hD,⟨H,hch⟩,htu,hdg⟩ ht
  have made := bp hv h4 h6
  obtain ⟨p,hp⟩ := exact_on Fm hv
  obtain ⟨div,fix⟩ := from_common_rows Fm h6 made hm
  obtain ⟨C,q,hq⟩ := id made
  have hpos : 0 < H := by
    have hu := le_max_right (max (A eps Fm.cOut) 0 + 1) (power Fm.Ct)
    unfold power at hu hm
    linarith only [hu,hm,le_max_right Fm.Ct (5 : ℝ)]
  have hc := char Fm hD
  obtain ⟨C₄,d,hn,hd⟩ := id h4
  refine ⟨Fm,H,C,C₄,hD,hk,hpos,hn,hch,htu,hdg,hc,hm,h4,count_pair Fm h4,div,
    fix,made,?_⟩
  intro y
  obtain ⟨Y,hY,hw⟩ := hc.1 (max (max y 4) (max p (max d q)))
  simp only [max_le_iff] at hY
  refine ⟨Y,hY.1.1,hY.1.2,double_interval hY.1.2,?_⟩
  intro x hx hx'
  have win := hw x hx hx'
  refine ⟨win,Fm.Ix_win x win,fun i =>
    ⟨(hp x (hY.2.1.trans hx) i).1,hd x (hY.2.2.1.trans hx) i,?_⟩⟩
  obtain ⟨Rw,hF,hA,hl,hscale,hb',hk'⟩ := hq x (hY.2.2.2.trans hx) i
  obtain ⟨ht,hdual,hu⟩ := of_nonempty hF hA hl
  rw [hscale,hb',hk'] at ht
  exact ⟨Rw,hF,hA,ht,hdual,hu⟩

#print axioms select_faces
end Cyrilumi.Transfert.Face
end
