import CyrilumiDoubles
import CyrilumiFacteurs

/-!
CYRILUMI · Nombre de termes distincts dans une moyenne sur une double classe
Cyril Szymanski avec ChatGPT et Codex. L'intersection conjuguée est le
stabilisateur usuel de gH₀ pour l'action de H. La notation des projecteurs
est celle de la formalisation Alpöge et Claude, ab0b7522.
-/
open NumberField Formalism.IndefR.TransferLatticeStatement
open Cyrilumi.Doubles
noncomputable section
namespace Cyrilumi.Cosets
variable {G : Type} [Group G] [Fintype G]

def inter (H H₀ : Subgroup G) (g : G) : Subgroup H :=
  (H₀.comap (MulAut.conj g⁻¹).toMonoidHom).comap H.subtype

def width (H H₀ : Subgroup G) (g : G) : ℕ := Nat.card (H ⧸ inter H H₀ g)

theorem mem_inter (H H₀ : Subgroup G) (g : G) (h : H) :
    h ∈ inter H H₀ g ↔ g⁻¹ * (h : G) * g ∈ H₀ := by
  change g⁻¹ * (h : G) * (g⁻¹)⁻¹ ∈ H₀ ↔ _
  rw [inv_inv]

theorem width_pos (H H₀ : Subgroup G) (g : G) : 0 < width H H₀ g :=
  Nat.card_pos

theorem width_mul (H H₀ : Subgroup G) (g : G) :
    width H H₀ g * Nat.card (inter H H₀ g) = Nat.card H :=
  (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

theorem width_le (H H₀ : Subgroup G) (g : G) : width H H₀ g ≤ Nat.card H :=
  (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := inter H H₀ g))).trans_eq (width_mul H H₀ g)

theorem class_le (H H₀ : Subgroup G) (g : G) :
    width H H₀ g * Nat.card H₀ ≤ Fintype.card G := by
  let C := inter H H₀ g
  let f : (H ⧸ C) × H₀ → G := fun p => (p.1.out : G) * g * (p.2 : G)
  have hi : Function.Injective f := by
    rintro ⟨q,a⟩ ⟨r,b⟩ he
    change (q.out : G) * g * (a:G) = (r.out : G) * g * (b:G) at he
    have hh : q.out⁻¹ * r.out ∈ C := by
      apply (mem_inter H H₀ g _).mpr
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      have h : g⁻¹ * ((q.out : G)⁻¹ * (r.out : G)) * g = (a:G) * (b:G)⁻¹ := by
        calc
          _ = ((q.out:G)*g)⁻¹ * ((r.out:G)*g*(b:G)) * (b:G)⁻¹ := by group
          _ = _ := by rw [← he]; group
      rw [h]
      exact H₀.mul_mem a.property (H₀.inv_mem b.property)
    have hq : q = r := by
      have ht : (q.out : H ⧸ C) = r.out := QuotientGroup.eq.mpr hh
      simpa only [QuotientGroup.out_eq'] using ht
    subst r
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  unfold width
  rw [← Nat.card_prod, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective f hi

theorem width_budget (H H₀ : Subgroup G) (g : G) :
    (width H H₀ g : ℝ)^2 * (Nat.card H₀ : ℝ) ≤
      (Nat.card H : ℝ) * (Fintype.card G : ℝ) := by
  have hc : width H H₀ g ^ 2 * Nat.card H₀ ≤ Nat.card H * Fintype.card G := by
    rw [sq,mul_assoc]
    exact Nat.mul_le_mul (width_le H H₀ g) (class_le H H₀ g)
  exact_mod_cast hc

section Sum
variable {K Z : Type} [Field K] [NumberField K] [AddCommGroup Z] [Module K Z]

open Classical in
theorem sum_cosets {L : Type} [Group L] [Fintype L] (C : Subgroup L)
    (F : L → Z) (hc : ∀ l : L, ∀ k : C, F (l * (k : L)) = F l) :
    ∑ l : L, F l = (Nat.card C : K) • ∑ q : L ⧸ C, F q.out := by
  classical
  let E : L ≃ (L ⧸ C) × C := Subgroup.groupEquivQuotientProdSubgroup
  have hs : ∑ l : L, F l = ∑ p : (L ⧸ C) × C, F p.1.out := by
    apply Fintype.sum_equiv E
    intro l
    change F l = F (QuotientGroup.mk l : L ⧸ C).out
    obtain ⟨k,hk⟩ := QuotientGroup.mk_out_eq_mul C l
    rw [hk,hc]
  rw [hs,Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change (∑ _y : C, F q.out) = (Nat.card C : K) • F q.out
  rw [Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,Nat.cast_smul_eq_nsmul]

theorem right_fixed (ρ : Representation K G Z) (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ)
    (H : Subgroup G) (χ : H →* (𝓞 K)ˣ) (g : G) (hc : compatible H₀ χ₀ H χ g)
    (u : Z) (hu : ∀ k : H₀, ρ (k:G) u = coeff χ₀ k • u)
    (h : H) (l : inter H H₀ g) :
    coeff χ (h * (l:H))⁻¹ • ρ (((h*(l:H):H):G) * g) u =
      coeff χ h⁻¹ • ρ ((h:G)*g) u := by
  let k : H₀ := ⟨g⁻¹ * ((l:H):G) * g, (mem_inter H H₀ g _).mp l.property⟩
  have he : ((l:H):G) * g = g * (k:G) := by change _ = g * (g⁻¹ * _ * g); group
  rw [Subgroup.coe_mul,mul_assoc,he,← mul_assoc,map_mul ρ,Module.End.mul_apply,
    hu,map_smul,smul_smul,← hc (l:H) k he, mul_comm (coeff χ _),← map_mul,mul_inv_rev,
    ← mul_assoc,mul_inv_cancel,one_mul]

end Sum
#print axioms width_pos
#print axioms width_mul
#print axioms width_le
#print axioms class_le
#print axioms width_budget
#print axioms sum_cosets
#print axioms right_fixed
end Cyrilumi.Cosets
end
