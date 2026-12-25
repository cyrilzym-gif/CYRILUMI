import CyrilumiCombinaisons
import CyrilumiSeparation
import CyrilumiRecollement
import CyrilumiPrix
import Formalism.LocalToGlobal.IndefiniteReal.OpNormAtLeOfPoints
import Formalism.LocalToGlobal.IndefiniteReal.FinrankIntSelf
import Formalism.LocalToGlobal.IndefiniteReal.ExistsStrictHenselianAbsolutelyClosedLocalRing

/-!
CYRILUMI · 25 décembre 2026 · Transport par les moyennes locales
Cyril Szymanski avec ChatGPT et Codex. L'interface Rows ci-dessous ne
postule aucune application de transfert ni sa hauteur. Elle demande les
données locales et les identifications. Les résultats de représentation
sont instanciés par les preuves d'Alpöge et Claude, version ab0b7522.
-/

open Finset NumberField Module Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (normAt realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
noncomputable section
namespace Cyrilumi.Blocs
open Cyrilumi.QuotientHN

variable {K V W ι κ : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W) (N h₀ h₁ : ℕ)

def Rows : Prop :=
  ∃ (Z G Ω S ξ : Type) (_ : AddCommGroup Z) (_ : Module K Z) (_ : Module (𝓞 K) Z)
    (_ : IsScalarTower (𝓞 K) K Z) (_ : Group G) (_ : Fintype G) (_ : Fintype S)
    (_ : Fintype ξ) (_ : DecidableEq ξ)
    (T : S → Type) (_ : ∀ s, AddCommGroup (T s)) (_ : ∀ s, Module K (T s))
    (_ : ∀ s, FiniteDimensional K (T s))
    (τ : ∀ s, Representation K G (T s)) (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (u : Basis ξ K Z) (U : InfinitePlace K → Matrix ξ ξ ℂ)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z)
    (D : Ω → Set K) (M : Ω → Set Z) (L : Ω → Set W),
    IsGood τ ∧ M1 τ H₀ χ₀ ∧ eGood τ ρ = LinearMap.id ∧
    (∀ s, nS (τ s) H χ ≤ N) ∧ h₀ = Nat.card H₀ ∧ h₁ = Nat.card H ∧
    (∀ v, IsUnit (U v).det) ∧ IsUnitaryRep u U ρ ∧
    Function.Injective J ∧ Function.Injective I ∧
    LinearMap.range J ≤ LinearMap.range (epP H χ ρ) ∧
    LinearMap.range (epP H₀ χ₀ ρ) ≤ LinearMap.range I ∧
    (∀ v x, normAt u U v (J x) ^ 2 = (h₁:ℝ) * normAt b X v x ^ 2) ∧
    (∀ v y, normAt u U v (I y) ^ 2 = (h₀:ℝ) * normAt c Y v y ^ 2) ∧
    (∀ g, ∀ x ∈ A, ∀ w, ∃ d ∈ D w, d • ρ g (J x) ∈ M w) ∧
    (∀ w, ∀ z ∈ M w, ∃ y ∈ L w, I y = (h₀:K) • epP H₀ χ₀ ρ z) ∧
    (∀ y, (∀ w, ∃ d ∈ D w, d • y ∈ L w) → y ∈ B)

def loss (h₀ h₁ : ℕ) := Real.log ((h₀:ℝ) * h₁)

set_option maxHeartbeats 8000000 in
theorem rows_total (hX : ∀ v, IsUnit (X v).det) (hY : ∀ v, IsUnit (Y v).det)
    (hA : A.FG) (hB : B.FG) (rows : Rows b X c Y A B N h₀ h₁) (s : ℝ) :
    positiveTotal (realize b X) A (s + loss h₀ h₁) (slopeNormalisingConstant K) ≤
      (N:ℝ) * positiveTotal (realize c Y) B s (slopeNormalisingConstant K) := by
  have hE : IdemE := idemE
  have hP : IdemP := idemP_of charFacts
  have hC : Core := core_of charFacts keyZero schur hP
  have hQ : Formalism.IndefR.LatticeTransfer.Metric := Formalism.IndefR.LatticeTransfer.metric
  obtain ⟨Z,G,Ω,S,ξ,az,mz,mo,tz,gg,fg,fs,fx,dx,T,at',mt,ft,
    τ,ρ,H₀,χ₀,H,χ,u,U,J,I,D,M,L,hτ,hm,hgood,hn,hh0,hh1,hU,hun,hj,hi,
    hr1,hr0,hs1,hs0,hsrc,havg,hglue⟩ := rows
  have h0 : 0 < h₀ := by rw [hh0]; exact Nat.card_pos
  have h1 : 0 < h₁ := by rw [hh1]; exact Nat.card_pos
  have hfix (x : V) : epP H χ ρ (J x) = J x := by
    have hu : J x ∈ LinearMap.range (epP H χ ρ) := hr1 ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hu
    rw [← hy]
    exact LinearMap.congr_fun (((hP K G Z ρ).2 H χ).1) y
  obtain ⟨f,hf,hmap⟩ := descend A B J I (epP H₀ χ₀ ρ) (fun g => ρ g) (h₀:K)
    hi hr0 D M L hsrc havg hglue
  have hht (g : G) : htMap b X c Y (f g) ≤ loss h₀ h₁ :=
    height_simple b X c Y u U hX hU J I (epP H₀ χ₀ ρ ∘ₗ ρ g) (f g)
      h₀ h₁ h0 h1 hs1 hs0 (hf g) ((hQ K G Z ξ u U ρ hU hun).2 H₀ χ₀ g)
  have ha : (h₀:K) ≠ 0 := by exact_mod_cast h0.ne'
  obtain ⟨F,hmix,hinj⟩ := separate hE hP hC τ ρ H₀ χ₀ H χ hτ hm hgood
    J I hj hfix f (h₀:K) ha hf N hn
  have hc := transport_span b X c Y A B hX hY hA hB f _ hmap hht F hmix
    (fun x _ => hinj x) s
  rw [Fintype.card_fin] at hc
  exact hc

#print axioms rows_total
end Cyrilumi.Blocs
end

noncomputable section
namespace Cyrilumi.Passage
open Cyrilumi.QuotientHN Cyrilumi.Variation Cyrilumi.Blocs
variable {m : ℕ}

variable (D : D7) (hr : D.RRFull)
    {V ι : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V] [Fintype ι] [DecidableEq ι]
    (b : Basis ι D.what₂.LL V) (X : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (A : Submodule (𝓞 D.what₂.LL) V) (hX : ∀ v, IsUnit (X v).det) (hA : A.FG)
    (n h₀ h₁ : ℕ) (rows : Rows D.div.RR.b D.div.RR.X b X D.div.RR.L A n h₀ h₁)

include hr hX hA rows in
theorem rows_signed (E : D7) (he : Adapts D E) (R T : ℝ) :
    bill E R ≤
      (n : ℝ) * positiveTotal (realize b X) A T (slopeNormalisingConstant D.what₂.LL) /
        (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L : ℝ) +
        rankCharge D E (T+loss h₀ h₁) R := by
  let h := loss h₀ h₁
  have hb := rows_total D.div.RR.b D.div.RR.X b X D.div.RR.L A n h₀ h₁
    D.div_good.1 hX hr.1 hA rows T
  have ht : quotientCost D (frame D) (frame D + (T+h)) ≤
      (n : ℝ) * positiveTotal (realize b X) A T (slopeNormalisingConstant D.what₂.LL) /
        (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L : ℝ) := by
    rw [quotientCost_primal D _ _ hr]
    unfold primalStep primalCut
    rw [show frame D + (T+h) - frame D = T+h by ring]
    exact div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
  have hu := (sandwich he hr (frame D + (T+h)) R).2
  have ha : adjustment D E (frame D + (T+h)) R = rankCharge D E (T+loss h₀ h₁) R := by
    unfold adjustment rankCharge h
    ring
  rw [ha] at hu
  unfold bill at hu ⊢
  linarith only [hu,ht]

include hr hX hA rows in
theorem rows_envelope (E : D7) (he : Adapts D E) (R u : ℝ)
    {W κ : Type} [AddCommGroup W] [Module D.what₂.LL W] [Module (𝓞 D.what₂.LL) W]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL W] [Fintype κ] [DecidableEq κ]
    (k : InfinitePlace D.what₂.LL → ℝ) (hk : ∀ v, 0 < k v)
    (c : Basis κ D.what₂.LL W) (Y : InfinitePlace D.what₂.LL → Matrix κ κ ℂ)
    (hY : ∀ v, IsUnit (Y v).det) (B : Fin m → Submodule (𝓞 D.what₂.LL) W)
    (hB : ∀ j, (B j).FG) (g : Fin m → V →ₗ[D.what₂.LL] W)
    (z : Fin m → W →ₗ[D.what₂.LL] D.what₂.LL)
    (p : Fin m → ℝ)
    (hg : ∀ j, A.map ((g j).restrictScalars (𝓞 D.what₂.LL)) ≤ B j)
    (hp : ∀ j, muMaxDef c Y (B j) + htMap b (kFrame k X) c Y (g j) ≤ p j)
    (hi : ∀ x ∈ Submodule.span D.what₂.LL (A : Set V), (∀ j, z j (g j x) = 0) → x = 0) :
    bill E R ≤ envelope p (coeff D n) (share (profile D) (frame E - R))
      (frame E + loss h₀ h₁ - kMean k - R) u := by
  have hb := base_via_tests b X A k hX hA hk c Y hY B hB g z p u hg hp hi
  refine le_trans (rows_signed D hr b X A hX hA n h₀ h₁ rows E he R (u - kMean k)) ?_
  have htr := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n))
    (Nat.cast_nonneg (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L))
  unfold envelope coeff rankCharge
  refine add_le_add (htr.trans (le_of_eq ?_)) (le_of_eq ?_)
  · ring
  · ring

private theorem share_cap {d : ℕ} (x : Fin d → ℝ) (s z : ℝ) :
    share x s * z ≤ max z 0 := by
  have hp : 0 ≤ share x s := by unfold share; positivity
  have ht : share x s ≤ 1 := by
    by_cases hd : d = 0
    · simp [share,hd]
    unfold share
    have hp' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
    rw [div_le_iff₀ hp',one_mul]
    have hc : (univ.filter fun j => x j < s).card ≤ (univ : Finset (Fin d)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [card_univ, Fintype.card_fin] at hc
    exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_left (le_max_left z 0) hp).trans
    ((mul_le_mul_of_nonneg_right ht (le_max_right z 0)).trans (one_mul _).le)

include hr hX hA rows in
/-- Grille uniforme au niveau de base. Le nombre de coordonnées et
la fraction de pentes sous le seuil disparaissent du majorant. -/
theorem rows_grid_cap (E : D7) (he : Adapts D E) (R : ℝ)
    {W κ : Type} [AddCommGroup W] [Module D.what₂.LL W] [Module (𝓞 D.what₂.LL) W]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL W] [Fintype κ] [DecidableEq κ]
    (k : InfinitePlace D.what₂.LL → ℝ) (hk : ∀ v, 0 < k v)
    (c : Basis κ D.what₂.LL W) (Y : InfinitePlace D.what₂.LL → Matrix κ κ ℂ)
    (hY : ∀ v, IsUnit (Y v).det) (B : Submodule (𝓞 D.what₂.LL) W)
    (hB : B.FG) (f : V →ₗ[D.what₂.LL] W)
    (hmap : A.map (f.restrictScalars (𝓞 D.what₂.LL)) ≤ B)
    (hi : Function.Injective f)
    (EM IP U G d a q H : ℝ) (hu : U ≤ EM)
    (hf : htMap b (kFrame k X) c Y f ≤ IP)
    (ha : a ≤ G) (hq : q ≤ d/2) (hc : muMaxDef c Y B ≤ U + 2*(a+q))
    (ht : EM + IP + 2*(G + d/2) ≤ H) :
    bill E R ≤ max (frame E + (H - kMean k + loss h₀ h₁) - R) 0 := by
  have hb := base_zero b X A k hX hA hk c Y hY B hB f hmap hi
    EM IP U G d a q H hu hf ha hq hc ht
  have hs := rows_signed D hr b X A hX hA n h₀ h₁ rows E he R (H - kMean k)
  rw [hb,mul_zero,zero_div,zero_add] at hs
  exact hs.trans (share_cap _ _ _)

#print axioms rows_grid_cap
#print axioms rows_signed
#print axioms rows_envelope
end Cyrilumi.Passage
end
