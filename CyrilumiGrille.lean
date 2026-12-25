import CyrilumiBase
import CyrilumiPassage

/-!
CYRILUMI · 25 décembre 2026 · Seuil obtenu par les tests de base
Cyril Szymanski avec ChatGPT et Codex. L'estimation est conditionnelle
aux données de la grille. Elle ne postule pas la pente maximale de RR.
-/

open Finset NumberField Module Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.Passage
open Cyrilumi.QuotientHN Cyrilumi.Variation

def clean (D : D7) (T : ℝ) : Prop :=
  positiveTotal (realize D.div.RR.b D.div.RR.X) D.div.RR.L T
    (slopeNormalisingConstant D.what₂.LL) = 0

def rankCharge (D E : D7) (T R : ℝ) : ℝ :=
  share (profile D) (frame E - R) * (frame E + T - R)

theorem clean_zero {D : D7} (hr : D.RRFull) {T : ℝ} (ht : clean D T) :
    bill D (frame D + T) = 0 := by
  unfold bill
  rw [quotientCost_primal D _ _ hr]
  unfold primalStep primalCut
  rw [show frame D + T - frame D = T by ring]
  unfold clean positiveTotal at ht
  rw [ht,zero_div]

theorem charge_eq {D : D7} (hr : D.RRFull) {T : ℝ} (ht : clean D T) (E : D7) (R : ℝ) :
    bill D (frame D + T) + adjustment D E (frame D + T) R = rankCharge D E T R := by
  rw [clean_zero hr ht,zero_add]
  unfold adjustment rankCharge
  ring

theorem clean_bound {D E : D7} (he : Adapts D E) (hr : D.RRFull) {T : ℝ} (ht : clean D T)
    (R : ℝ) : bill E R ≤ rankCharge D E T R := by
  rw [← charge_eq hr ht E R]
  linarith only [(sandwich he hr (frame D + T) R).2]

theorem grid_clean (D : D7) (hr : D.RRFull)
    {V ι : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V] [Fintype ι] [DecidableEq ι]
    (k : InfinitePlace D.what₂.LL → ℝ) (hk : ∀ v, 0 < k v)
    (c : Basis ι D.what₂.LL V) (Y : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (hY : ∀ v, IsUnit (Y v).det) (B : Submodule (𝓞 D.what₂.LL) V) (hB : B.FG)
    (f : D.div.RR.V →ₗ[D.what₂.LL] V)
    (hmap : D.div.RR.L.map (f.restrictScalars (𝓞 D.what₂.LL)) ≤ B)
    (hi : Function.Injective f)
    (EM IP U G d a q H : ℝ) (hu : U ≤ EM)
    (hf : htMap D.div.RR.b (kFrame k D.div.RR.X) c Y f ≤ IP)
    (ha : a ≤ G) (hq : q ≤ d/2) (hc : muMaxDef c Y B ≤ U + 2*(a+q))
    (ht : EM + IP + 2*(G + d/2) ≤ H) : clean D (H - kMean k) :=
  base_zero D.div.RR.b D.div.RR.X D.div.RR.L k D.div_good.1 hr.1 hk c Y hY B hB f hmap hi
    EM IP U G d a q H hu hf ha hq hc ht

def HasGrid (D : D7) (T : ℝ) : Prop :=
  ∃ (V ι : Type) (_ : AddCommGroup V) (_ : Module D.what₂.LL V) (_ : Module (𝓞 D.what₂.LL) V)
    (_ : IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V) (_ : Fintype ι) (_ : DecidableEq ι)
    (k : InfinitePlace D.what₂.LL → ℝ)
    (c : Basis ι D.what₂.LL V) (Y : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (B : Submodule (𝓞 D.what₂.LL) V) (f : D.div.RR.V →ₗ[D.what₂.LL] V)
    (EM IP U G d a q H : ℝ),
    (∀ v, 0 < k v) ∧ (∀ v, IsUnit (Y v).det) ∧ B.FG ∧
    D.div.RR.L.map (f.restrictScalars (𝓞 D.what₂.LL)) ≤ B ∧ Function.Injective f ∧
    U ≤ EM ∧ htMap D.div.RR.b (kFrame k D.div.RR.X) c Y f ≤ IP ∧
    a ≤ G ∧ q ≤ d/2 ∧ muMaxDef c Y B ≤ U + 2*(a+q) ∧
    EM + IP + 2*(G + d/2) ≤ H ∧ T = H - kMean k

theorem clean_of_grid {D : D7} (hr : D.RRFull) {T : ℝ} (ht : HasGrid D T) : clean D T := by
  obtain ⟨V,ι,add,modK,modO,tower,fin,dec,k,c,Y,B,f,EM,IP,U,G,d,a,q,H,
    hk,hY,hB,hmap,hi,hu,hf,ha,hq,hc,he,rfl⟩ := ht
  exact grid_clean D hr k hk c Y hY B hB f hmap hi EM IP U G d a q H hu hf ha hq hc he

#print axioms clean_of_grid
#print axioms clean_zero
#print axioms charge_eq
#print axioms clean_bound
#print axioms grid_clean
end Cyrilumi.Passage
end