import CyrilumiClasses
import CyrilumiTypesLocaux

/-!
CYRILUMI · Test fini de l’intégralité avec indice variable
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.
Les groupes, projecteurs et réseaux sont ceux des modules importés.
L’équivalence porte sur les inclusions avant recollement.
-/
open NumberField Module Formalism.IndefR.TransferLatticeStatement
open Formalism.DivisionValues Formalism.L2.Indef
open Cyrilumi.Doubles Cyrilumi.TypesLocaux
noncomputable section
namespace Cyrilumi.Cosets
variable {G : Type} [Group G] [Fintype G]

/-- La conjugaison par h identifie les deux stabilisateurs. -/
theorem inter_card_mul (H H₀ : Subgroup G) (d : G) (h : H) (k : H₀) :
    Nat.card (inter H H₀ d) = Nat.card (inter H H₀ ((h:G)*d*(k:G))) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (MulAut.conj h).toEquiv
  intro l
  change l ∈ inter H H₀ d ↔ h*l*h⁻¹ ∈ inter H H₀ ((h:G)*d*(k:G))
  rw [mem_inter, mem_inter, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  have eq : ((h:G)*d*(k:G))⁻¹ * ((h:G)*(l:G)*(h:G)⁻¹) * ((h:G)*d*(k:G)) =
      (k:G)⁻¹ * (d⁻¹*(l:G)*d) * (k:G) := by group
  rw [eq]
  constructor
  · intro hm
    exact H₀.mul_mem (H₀.mul_mem (H₀.inv_mem k.property) hm) k.property
  · intro hm
    have hh := H₀.mul_mem (H₀.mul_mem k.property hm) (H₀.inv_mem k.property)
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at hh

theorem width_mul_left_right (H H₀ : Subgroup G) (d : G) (h : H) (k : H₀) :
    width H H₀ ((h:G)*d*(k:G)) = width H H₀ d := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := inter H H₀ d))
  rw [width_mul H H₀ d, inter_card_mul H H₀ d h k, width_mul]

#print axioms inter_card_mul
#print axioms width_mul_left_right
end Cyrilumi.Cosets
end
