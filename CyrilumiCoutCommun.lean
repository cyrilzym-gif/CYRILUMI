import CyrilumiDivisionClasses

/-!
CYRILUMI · H3 et H9, un seul coût sur le réseau de base.
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Conventions de la formalisation Alpöge et Claude, révision ab0b7522.
La preuve garde le terme d'excès dans la réserve. Aucun plafond séparé
sur cet excès, aucune famille arithmétique particulière ne sont postulés ici.
-/
open Finset NumberField Module IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (normAt realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee Cyrilumi.Blocs Cyrilumi.AmontBase

noncomputable section
namespace Cyrilumi.Cotes

section Point
variable {D : D7} {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {N : IndefNum Bs}
    {P : IndefSide Df N}


local notation "b₀" => Pi.basisFun D.what₂.LL (Fin P.D)

def jointCost {K : Type} [Field K] [NumberField K] [StarRing K]
    {B : DefBase K} {F : DefSide B} {M : IndefNum B} (R : IndefSide F M) (t : ℝ) : ℝ :=
  R.muCC + avgExcess (realize (Pi.basisFun K (Fin R.D)) R.XE) R.RR
    (slopeNormalisingConstant K) t

/-- La quantité qui paie la dispersion est la moyenne des déficits.
Le même profil sert simultanément pour tous les seuils. -/
theorem joint_profile (wf : Df.WF) :
    ∃ z : Profile ℝ, (∀ a ∈ z, 0 ≤ a.2) ∧ mass z = 1 ∧
      ∀ t : ℝ, t + jointCost P t = defic z t := by
  obtain ⟨hA,hsp,hr⟩ := side_full P lattice_gluing wf
  have ha := (place_lattice_structure _ _ _ b₀ P.XE P.frames.1 P.RR hA).1
  obtain ⟨z,hw,hm,havg,_,_,hg⟩ := hn_profile _ _ ha hr (slopeNormalisingConstant D.what₂.LL)
  have he : P.muCC = -avg z := by
    rw [havg]
    exact dual_muHN b₀ P.XE P.RR P.frames.1 hA hsp hr
  refine ⟨z,hw,hm,fun t => ?_⟩
  unfold jointCost
  rw [he, ← hg t]
  linarith only [unit_balance hm t]

theorem joint_antitone (wf : Df.WF) : Antitone (jointCost P) := by
  obtain ⟨hA,_,_⟩ := side_full P lattice_gluing wf
  have ha := (place_lattice_structure _ _ _ b₀ P.XE P.frames.1 P.RR hA).1
  exact fun _ _ h => add_le_add le_rfl (excess_anti _ _ ha _ h)

theorem reserve_monotone (wf : Df.WF) : Monotone (fun t => t + jointCost P t) := by
  obtain ⟨z,hw,_,hz⟩ := joint_profile (P := P) wf
  intro s t h
  exact (hz s).le.trans ((defic_mono z hw h).trans (hz t).ge)

set_option maxHeartbeats 13000000 in
/-- Les applications, les multiplicités et le réseau sont les mêmes
que pour le passage par classes. Seul le traitement des termes change. -/
theorem passage_joint_cost (wf : Df.WF) (hRR : D.RRFull)
    {t Q Λ : ℝ} (maps : ClassMaps D P Q Λ) (hQ : 1 ≤ Q)
    (room : t + jointCost P t ≤ Q) :
    0 ≤ Λ ∧ PassageAt D t Λ (jointCost P t + 1 + Λ) := by
  obtain ⟨hA,hsp,hr⟩ := side_full P lattice_gluing wf
  cases maps with
  | @of_maps Z G zadd zm zom ztower gg fg ξ fξ dξ u U S fS T ta tm tfd τ ρ
      H₀ χ₀ H χ J I hτ hm hgood n δ hn hd hnear hU hun hj hi
      h0 h1 hs0 hs1 havg hla hdq =>
    letI : AddCommGroup Z := zadd
    letI : Module D.what₂.LL Z := zm
    letI : Module (𝓞 D.what₂.LL) Z := zom
    letI : IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z := ztower
    letI : Group G := gg
    letI : Fintype G := fg
    letI : Fintype ξ := fξ
    letI : DecidableEq ξ := dξ
    letI : Fintype S := fS
    letI : ∀ s, AddCommGroup (T s) := ta
    letI : ∀ s, Module D.what₂.LL (T s) := tm
    letI : ∀ s, FiniteDimensional D.what₂.LL (T s) := tfd

    have hd3 : δ ≤ 1/3 := by
      linarith only [mul_le_mul_of_nonneg_left hQ hd,hdq]
    have hs := positive_target D b₀ P.XE u P.RR P.frames.1 hA hsp hRR hr
      τ ρ H₀ χ₀ H χ J I hτ hm hgood n δ hn hd3 hnear hj hi h0 h1
    have hc := class_constant b₀ P.XE D.div.RR.b D.div.RR.X u U P.RR D.div.RR.L
      P.frames.1 D.div_good.1 hA hRR.1 hsp hRR.2 hr hs τ ρ H₀ χ₀ H χ J I
      hτ hm hgood n δ hn.le hd hd3 hnear hU hun hj hi h0 h1 hs0 hs1 havg t (t+P.muCC) le_rfl
    rw [← hla] at hc
    have hp := (mul_le_mul_of_nonneg_left room (show 0 ≤ 3*δ by positivity)).trans hdq
    refine ⟨by rw [hla]; exact Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos),?_⟩
    unfold PassageAt
    refine hc.trans ?_
    unfold jointCost at hp ⊢
    change P.muCC + Λ + 3*δ*(t+P.muCC) +
      (1+3*δ)*avgExcess (realize b₀ P.XE) P.RR (slopeNormalisingConstant D.what₂.LL) t ≤ _
    linarith only [hp]

/-- Les deux contrôles antérieurs sur la base suffisent pour le nouveau prix. -/
theorem joint_of_separate (b : BasePlaces P) (wf : Df.WF) {t Λ L : ℝ}
    (he : avgExcess (realize b₀ P.XE) P.RR (slopeNormalisingConstant D.what₂.LL) t ≤ 27*Λ)
    (hw : b.direct + 1 + 28*Λ ≤ L) :
    jointCost P t + 1 + Λ ≤ L := by
  unfold jointCost
  linarith only [b.dual_direct wf,he,hw]

end Point
#print axioms joint_profile
#print axioms joint_antitone
#print axioms reserve_monotone
#print axioms passage_joint_cost
#print axioms joint_of_separate
end Cyrilumi.Cotes
end
