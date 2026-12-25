import CyrilumiProfils

/-!
CYRILUMI · Plafond de division sur le réseau de lignes
Cyril Szymanski avec ChatGPT et Codex. Conventions de la formalisation
Alpöge et Claude, ab0b7522. Le réseau est plein de rang positif.
Le résultat est une équivalence, sans majoration arithmétique uniforme.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.Paliers
open Cyrilumi.QuotientHN

section Generic
variable {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : V →+ E) (A : Submodule R V)

/-- Inégalité sur les degrés, exprimée avant le choix d'une coupure. -/
def DegreeAt (g b r p : ℝ) (P : Submodule R V) : Prop :=
  2 * (deg ρ P - deg ρ A) ≤
    (r-b) * rDim ρ P + (p+g) * (rDim ρ A - rDim ρ P)

theorem degree_mono (hA : IsLat ρ A) {P : Submodule R V} (hp : P ≤ A)
    {g b r p s : ℝ} (h : DegreeAt ρ A g b r p P) (hs : p ≤ s) :
    DegreeAt ρ A g b r s P := by
  have hh := ((saturation_basic_properties R V E ρ A hA).2.1 P A hp le_rfl).1
  have hd : 0 ≤ rDim ρ A - rDim ρ P := sub_nonneg.mpr (by unfold rDim; exact_mod_cast hh)
  unfold DegreeAt at *
  linarith only [h, mul_le_mul_of_nonneg_right hs hd]

theorem degree_score (P : Submodule R V) (g b r p : ℝ) :
    DegreeAt ρ A g b r p P ↔
      2 * score ρ P ((r-(b+p)-g)/2) ≤ 2*deg ρ A + (p+g)*rDim ρ A := by
  unfold DegreeAt score rDim
  constructor <;> intro h <;> linarith only [h]

theorem degree_at_cut (hA : IsLat ρ A) (g b r p : ℝ) :
    DegreeAt ρ A g b r p (hnStep ρ A ((r-(b+p)-g)/2)) ↔
      ∀ P : Submodule R V, P ≤ A → DegreeAt ρ A g b r p P := by
  constructor
  · intro h P hp
    rw [degree_score] at h ⊢
    exact le_trans (mul_le_mul_of_nonneg_left
      (score_le_step ρ A hA _ P hp) (by norm_num : (0:ℝ) ≤ 2)) h
  · intro h
    exact h _ (frameB_hnStep _ _ _ _ A hA _).1.1

theorem degree_sat (hA : IsLat ρ A) (g b r p : ℝ) :
    (∀ P : Submodule R V, P ≤ A → DegreeAt ρ A g b r p P) ↔
    (∀ P : Submodule R V, IsSat ρ A P → DegreeAt ρ A g b r p P) := by
  constructor
  · exact fun h P hp => h P hp.1
  · intro h
    apply (degree_at_cut ρ A hA g b r p).mp
    exact h _ (frameB_hnStep _ _ _ _ A hA _).1

theorem degree_quotient {P : Submodule R V} (hA : IsLat ρ A) (hp : IsSat ρ A P)
    (g b r p : ℝ) :
    DegreeAt ρ A g b r p P ↔
      let Q := Formalism.F.quot (zl ρ A) (zl ρ P)
      0 ≤ 2*Formalism.F.deg Q + (p+g)*(Formalism.F.rk Q : ℝ) + (r-b)*rDim ρ P := by
  let Q := Formalism.F.quot (zl ρ A) (zl ρ P)
  obtain ⟨_,hr,hd⟩ := Formalism.F.degQuot E (zl ρ A) (zl ρ P) hA.2 hp.2
  have h1 : rDim ρ A = rDim ρ P + (Formalism.F.rk Q : ℝ) := by
    unfold rDim
    exact_mod_cast (show rk ρ A = rk ρ P + Formalism.F.rk Q from hr)
  have h2 : deg ρ A = deg ρ P + Formalism.F.deg Q := hd
  change DegreeAt ρ A g b r p P ↔
    0 ≤ 2*Formalism.F.deg Q + (p+g)*(Formalism.F.rk Q : ℝ) + (r-b)*rDim ρ P
  unfold DegreeAt
  rw [h1,h2]
  constructor <;> intro h <;> linarith only [h]

end Generic

private theorem scale_price {a v n g p : ℝ} (hn : 0 < n) :
    -(2*(a/n)+g) + 2*v/n ≤ p ↔ 2*v ≤ 2*a+(p+g)*n := by
  constructor <;> intro h
  · field_simp at h
    linarith only [h]
  · field_simp
    linarith only [h]

section Actual
variable (D : D7)
local notation "φ" => realize D.div.RR.b D.div.RR.X
local notation "L₁" => D.div.RR.L
local notation "g₁" => slopeNormalisingConstant D.what₂.LL

/-- Une seule coupure du réseau initial suffit. -/
theorem price_at_cut (hRR : D.RRFull) (hr : 0 < rDim φ L₁) (b r p : ℝ) :
    D.div.RR.muDual + quotientCost D (b+p) r ≤ p ↔
      DegreeAt φ L₁ g₁ b r p (primalStep D (b+p) r) := by
  rw [quotientCost_primal D _ _ hRR, degree_score]
  have hmu : D.div.RR.muDual = -muHN φ L₁ g₁ :=
    dual_muHN D.div.RR.b D.div.RR.X L₁ D.div_good.1 hRR.1 hRR.2 hr
  rw [hmu]
  exact scale_price hr

theorem price_all (hRR : D.RRFull) (hr : 0 < rDim φ L₁) (b r p : ℝ) :
    D.div.RR.muDual + quotientCost D (b+p) r ≤ p ↔
      ∀ P, P ≤ L₁ → DegreeAt φ L₁ g₁ b r p P := by
  rw [price_at_cut D hRR hr]
  exact degree_at_cut φ L₁
    (place_lattice_structure _ _ _ D.div.RR.b D.div.RR.X D.div_good.1 L₁ hRR.1).1 _ _ _ _

/-- Équivalence avec le choix d'un montant de division, sans quantifier
sur tous les seuils. Le minimum des plafonds doit être atteint. -/
theorem division_iff {ι : Type} (limits : ι → ℝ) {s b r : ℝ}
    (least : ∀ i, s ≤ limits i) (attained : ∃ i, limits i = s)
    (hRR : D.RRFull) (hr : 0 < rDim φ L₁) :
    (∃ p, D.div.RR.muDual ≤ p ∧ (∀ i, p ≤ limits i) ∧
      D.div.RR.muDual + quotientCost D (b+p) r ≤ p) ↔
    (∀ P, IsSat φ L₁ P → DegreeAt φ L₁ g₁ b r s P) := by
  have hA := (place_lattice_structure _ _ _ D.div.RR.b D.div.RR.X D.div_good.1 L₁ hRR.1).1
  rw [← degree_sat φ L₁ hA]
  constructor
  · rintro ⟨p,_,h,hp⟩ P hP
    obtain ⟨i,hi⟩ := attained
    have hs : p ≤ s := (h i).trans hi.le
    exact degree_mono φ L₁ hA hP ((price_all D hRR hr b r p).mp hp P hP) hs
  · intro h
    have hs := (price_all D hRR hr b r s).mpr h
    have hq : 0 ≤ quotientCost D (b+s) r := by
      rw [cost_eq D hRR]
      exact excess_nonneg φ L₁ hA _ _
    exact ⟨s, (le_add_of_nonneg_right hq).trans hs, least, hs⟩

end Actual

#print axioms degree_mono
#print axioms degree_score
#print axioms degree_at_cut
#print axioms degree_sat
#print axioms degree_quotient
#print axioms price_at_cut
#print axioms price_all
#print axioms division_iff
end Cyrilumi.Paliers
end
