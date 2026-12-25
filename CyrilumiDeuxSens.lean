import Init

/-!
CYRILUMI · H1 et H9 · Comparaison des deux moyennes
Cyril Szymanski avec ChatGPT et Codex. L'entrée est constituée des
deux estimations d'aires du transfert aller et de celle du retour.
Les inégalités de rang et leur intégration ne sont pas prouvées ici.
-/

open Std Lean.Grind
namespace Cyrilumi.DeuxSens

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]

/-- Forme sans division de la borne signée. E désigne la partie
supérieure et D la partie inférieure, en moyenne sur chaque rang. -/
theorem signed {a b k H c μ₀ μ₁ E₀ E₁ D₀ D₁ : F}
    (m0 : μ₀ = c + E₀ - D₀) (m1 : μ₁ = c - H + E₁ - D₁)
    (hi : a * E₀ ≤ k * E₁) (lo : k * D₁ ≤ b * D₀) :
    k * (μ₀ - μ₁ - H) ≤ (b-a)*E₀ + (b-k)*(c-μ₀) := by
  rw [m0, m1]
  grind

/-- La même largeur vaut pour le terme signé et le coût de la base. -/
theorem width {a b k p δ : F} (hp : 0 ≤ p) (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1)
    (hmin : (1-δ)*p ≤ a) (hmax : b ≤ (1+δ)*p) (hak : a ≤ k) :
    b-a ≤ 3*δ*k := by
  have h1 : 2*δ ≤ 3*δ*(1-δ) := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hd3 hd
    grind
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 hp
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left
    (show (1-δ)*p ≤ k by grind) (show 0 ≤ 3*δ by grind)
  grind

theorem mean {a b k H c μ₀ μ₁ E Q δ : F} (hk : 0 < k)
    (hak : a ≤ k) (hkb : k ≤ b) (hw : b-a ≤ 3*δ*k)
    (he : 0 ≤ E) (hq : 0 ≤ Q) (hc : c-μ₀ ≤ Q)
    (hs : k * (μ₀ - μ₁ - H) ≤ (b-a)*E + (b-k)*(c-μ₀)) :
    μ₀ - μ₁ ≤ H + 3*δ*(Q+E) := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hc (show 0 ≤ b-k by grind)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right (show b-k ≤ 3*δ*k by grind) hq
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right hw he
  apply Classical.byContradiction
  intro hn
  have h4 := OrderedRing.mul_lt_mul_of_pos_left
    (show H + 3*δ*(Q+E) < μ₀ - μ₁ by grind) hk
  grind

theorem right_cost {b k E D : F} (hk : 0 < k) (hb : b ≤ 2*k)
    (he : 0 ≤ E) (h : k*D ≤ b*E) : D ≤ 2*E := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hb he
  apply Classical.byContradiction
  intro hn
  have h2 := OrderedRing.mul_lt_mul_of_pos_left (show 2*E < D by grind) hk
  grind

/-- Remplacement du coût du passage dans la clause de division.
Le coût E est mesuré au seuil c. D est la partie supérieure au niveau 1
au seuil c + H₁₀. E₁ et D₁ sont mesurés au seuil c - H. -/
theorem two_bounds {a b k p δ H c μ₀ μ₁ E E₁ D₀ D₁ D Q Λ : F}
    (hk : 0 < k) (hp : 0 ≤ p) (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1)
    (hmin : (1-δ)*p ≤ a) (hmax : b ≤ (1+δ)*p) (hak : a ≤ k) (hkb : k ≤ b)
    (m0 : μ₀ = c + E - D₀) (m1 : μ₁ = c - H + E₁ - D₁)
    (hi : a*E ≤ k*E₁) (lo : k*D₁ ≤ b*D₀) (ret : k*D ≤ b*E)
    (he : 0 ≤ E) (hq : 0 ≤ Q) (hc : c-μ₀ ≤ Q)
    (hH : H ≤ 4*Λ) (hQ : 3*δ*Q ≤ 1) (hE : 3*δ*E ≤ 24*Λ) :
    -μ₁ ≤ -μ₀ + 1 + 28*Λ ∧ D ≤ 2*E := by
  have hw := width hp hd hd3 hmin hmax hak
  have hm := mean hk hak hkb hw he hq hc (signed m0 m1 hi lo)
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hd3 (show 0 ≤ k by grind)
  exact ⟨by grind, right_cost hk (by grind) he ret⟩

#print axioms signed
#print axioms width
#print axioms mean
#print axioms right_cost
#print axioms two_bounds
end Cyrilumi.DeuxSens
