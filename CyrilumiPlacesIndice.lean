import CyrilumiDivisibiliteIndice

/-!
CYRILUMI · Les seules places à contrôler après le test global à |H|
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.
On travaille avec le réseau global recollé. Pour un témoin global déjà
établi, les places où l'ordre du stabilisateur est inversible sont gratuites.
-/
open NumberField Module IsDedekindDomain Formalism.DivisionValues
open Cyrilumi.Blocs
noncomputable section
namespace Cyrilumi.Cosets
variable {K Z : Type} [Field K] [NumberField K] [AddCommGroup Z] [Module K Z]
    {n : ℕ}

def bad (K : Type) [Field K] [NumberField K] (c : ℕ) : Set (Place K) :=
  {w | (c : 𝓞 K) ∈ w.asIdeal}

theorem finite_bad (c : ℕ) (hc : 0 < c) : (bad K c).Finite := by
  have hn : (c : 𝓞 K) ≠ 0 := by exact_mod_cast hc.ne'
  have hI : Ideal.span {(c : 𝓞 K)} ≠ 0 := by
    intro he
    have hm := Ideal.mem_span_singleton_self (c : 𝓞 K)
    rw [he, Ideal.zero_eq_bot] at hm
    exact hn hm
  apply (Ideal.finite_factors hI).subset
  intro w hw
  exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem w.asIdeal).mpr hw)

theorem bad_one : bad K 1 = ∅ := by
  ext w
  simp only [bad, Set.mem_ofPred_eq, Nat.cast_one, Set.notMem_empty, iff_false]
  exact Ideal.one_notMem w.asIdeal

theorem allowed_mul_nat (w : Place K) {a : K} (ha : a ∈ allowed w)
    (c : ℕ) (hw : w ∉ bad K c) : a * (c : K) ∈ allowed w := by
  obtain ⟨b,hb,rfl⟩ := ha
  have hc : (c : 𝓞 K) ∈ w.asIdeal.primeCompl := hw
  refine ⟨b * (c : 𝓞 K), w.asIdeal.primeCompl.mul_mem hb hc, ?_⟩
  change algebraMap (𝓞 K) K (b * (c : 𝓞 K)) = algebraMap (𝓞 K) K b * (c : K)
  rw [map_mul, map_natCast]

/-- Test local exact de la divisibilité d'un élément du réseau recollé. -/
theorem glue_division_iff (L : Place K → Submodule (𝓞 K) (Fin n → K))
    (c : ℕ) (hc : 0 < c) (y : Fin n → K) (hy : y ∈ glueLat L) :
    (∃ v ∈ glueLat L, y = (c : K) • v) ↔
      (∀ w ∈ bad K c, ∃ a ∈ allowed w, a • ((c : K)⁻¹ • y) ∈ L w) := by
  have hn : (c : K) ≠ 0 := by exact_mod_cast hc.ne'
  constructor
  · rintro ⟨v,hv,rfl⟩ w _
    rw [inv_smul_smul₀ hn]
    exact (glue_iff L v).mp hv w
  · intro test
    refine ⟨(c : K)⁻¹ • y, (glue_iff L _).mpr ?_, (smul_inv_smul₀ hn y).symm⟩
    intro w
    by_cases hw : w ∈ bad K c
    · exact test w hw
    · obtain ⟨a,ha,hay⟩ := (glue_iff L y).mp hy w
      exact ⟨a*(c:K),allowed_mul_nat w ha c hw, by rw [mul_smul, smul_inv_smul₀ hn]; exact hay⟩

#print axioms finite_bad
#print axioms bad_one
#print axioms allowed_mul_nat
#print axioms glue_division_iff
end Cyrilumi.Cosets
end

