import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
CYRILUMI · Relèvement intégral par les premiers du multiplicateur
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Ce module ne dépend que de Mathlib. Les groupes sont écrits additivement.
-/
namespace Cyrilumi.Relevement
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Si un multiple est déjà dans T, seuls les premiers du multiplicateur
sont à tester. Un multiplicateur auxiliaire peut dépendre de p et de v. -/
theorem mem_iff_prime (T : AddSubgroup V) (v : V) {n : ℕ} (hn : 0 < n)
    (h : n • v ∈ T) :
    v ∈ T ↔ ∀ p : ℕ, p.Prime → p ∣ n → ∃ m : ℕ, ¬p ∣ m ∧ m • v ∈ T := by
  classical
  constructor
  · intro hv p hp _
    exact ⟨1,hp.not_dvd_one,by simpa using hv⟩
  intro loc
  have hex : ∃ k : ℕ, 0 < k ∧ k • v ∈ T := ⟨n,hn,h⟩
  let d := Nat.find hex
  have hd : 0 < d ∧ d • v ∈ T := Nat.find_spec hex
  have div (k : ℕ) (hk : k • v ∈ T) : d ∣ k := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    by_contra hne
    have hm : (k % d) • v ∈ T := by
      have hh := T.nsmul_mem hd.2 (k / d)
      have eq : k • v = (k % d) • v + (k / d) • (d • v) := by
        rw [← mul_nsmul, ← add_nsmul, Nat.mod_add_div]
      rw [eq] at hk
      simpa using T.sub_mem hk hh
    exact Nat.find_min hex (show k % d < d from Nat.mod_lt k hd.1) ⟨Nat.pos_of_ne_zero hne,hm⟩
  have hd1 : d = 1 := by
    by_contra hne
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨m,hm,hT⟩ := loc p hp (hpd.trans (div n h))
    exact hm (hpd.trans (div m hT))
  simpa only [hd1,one_nsmul] using hd.2

/-- Pour v = w • z et n = w * d, un relèvement de n • z permet de
restreindre le test aux premiers de d. Dans l'application visée, w
est la largeur et d l'ordre de l'intersection conjuguée. -/
theorem lift_width_iff (L : AddSubgroup W) (I : W →+ V) (z : V)
    {w d : ℕ} (hd : 0 < d) (full : ∃ y ∈ L, I y = (w * d) • z) :
    (∃ y ∈ L, I y = w • z) ↔
      ∀ p : ℕ, p.Prime → p ∣ d → ∃ m : ℕ, ¬p ∣ m ∧ ∃ y ∈ L, I y = m • (w • z) := by
  have h : d • (w • z) ∈ L.map I := by
    rw [← mul_nsmul]
    exact full
  exact mem_iff_prime (L.map I) (w • z) hd h

/-- Un multiple entier ne suffit pas à lui seul. -/
theorem twice_is_not_enough :
    (∃ y : ℤ, 2 * y = 2 • (1 : ℤ)) ∧ ¬ ∃ y : ℤ, 2 * y = 1 := by
  constructor
  · exact ⟨1,by decide⟩
  · rintro ⟨y,hy⟩
    exact (show ¬ (2 : ℤ) ∣ 1 by decide) ⟨y,hy.symm⟩

#print axioms mem_iff_prime
#print axioms lift_width_iff
#print axioms twice_is_not_enough
end Cyrilumi.Relevement
