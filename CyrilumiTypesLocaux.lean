import CyrilumiDoubles
import CyrilumiMoyennes

/-!
CYRILUMI · Des tests par types locaux aux moyennes entières globales
Cyril Szymanski avec ChatGPT et Codex. L'interface IndefData et les réseaux
recollés proviennent de la formalisation d'Alpöge et Claude, ab0b7522.
La condition de la dernière section est suffisante. On ne suppose pas
que le type abstrait de tous les profils locaux est fini.
-/
open NumberField Module Formalism.IndefR.TransferLatticeStatement
open Formalism.DivisionValues Formalism.L2.Indef
open Cyrilumi.Blocs Cyrilumi.Doubles
noncomputable section
namespace Cyrilumi.TypesLocaux

variable {K Z G : Type} [Field K] [NumberField K]
    [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z]
    [Group G] [Fintype G]

section Stable
variable {V W : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]

theorem stable_iff (ρ : Representation K G Z) (A : Submodule (𝓞 K) V)
    (B : Submodule (𝓞 K) W) (J : V →ₗ[K] Z) (I : W →ₗ[K] Z)
    (P : Z →ₗ[K] Z) (a : K) :
    (∀ g x, x ∈ A → ∃ y ∈ B, I y = a • P (ρ g (J x))) ↔
    ∃ M : Submodule (𝓞 K) Z, (∀ g, ∀ z ∈ M, ρ g z ∈ M) ∧
      (∀ x ∈ A, J x ∈ M) ∧ (∀ z ∈ M, ∃ y ∈ B, I y = a • P z) := by
  constructor
  · intro test
    let L := B.map (I.restrictScalars (𝓞 K))
    let F (g : G) := ((a • P) ∘ₗ ρ g).restrictScalars (𝓞 K)
    let M := ⨅ g, L.comap (F g)
    have mem (z : Z) : z ∈ M ↔ ∀ g, ∃ y ∈ B, I y = a • P (ρ g z) := by
      unfold M
      rw [Submodule.mem_iInf]
      rfl
    refine ⟨M,?_,fun x hx => (mem _).mpr (fun g => test g x hx),?_⟩
    · intro g z hz
      exact (mem _).mpr (fun d => by
        simpa only [map_mul ρ, Module.End.mul_apply] using (mem z).mp hz (d*g))
    · intro z hz
      simpa only [map_one ρ, Module.End.one_apply] using (mem z).mp hz 1
  · rintro ⟨M,stable,sub,avg⟩ g x hx
    exact avg _ (stable g _ (sub x hx))
end Stable

section Places
variable [StarRing K] {Bs : DefBase K} {Df Dt : DefSide Bs}

def localLat (A : IndefData Df) (t : Bs.Tup) :=
  matLat (A.ι t) (Df.abelian₂ t)

open Classical in
def pairs (A : IndefData Df) (B : IndefData Dt) : Finset (Bs.Tup × Bs.Tup) :=
  insert (Bs.μ0,Bs.μ0) ((A.Tw ∪ B.Tw).image fun w => (A.μ w,B.μ w))

open Classical in
theorem pairs_card (A : IndefData Df) (B : IndefData Dt) :
    (pairs A B).card ≤ (A.Tw ∪ B.Tw).card + 1 := by
  classical
  exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_image_le 1)

theorem mem_pairs (A : IndefData Df) (B : IndefData Dt)
    (ha : A.H0) (hb : B.H0) (w : Place K) : (A.μ w, B.μ w) ∈ pairs A B := by
  classical
  by_cases hw : w ∈ A.Tw ∪ B.Tw
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw)
  · have hx : A.μ w = Bs.μ0 := by
      by_contra hn
      exact hw (Finset.mem_union.mpr (.inl ((ha.2 w).mpr hn)))
    have hy : B.μ w = Bs.μ0 := by
      by_contra hn
      exact hw (Finset.mem_union.mpr (.inr ((hb.2 w).mpr hn)))
    rw [hx,hy]
    exact Finset.mem_insert_self _ _

theorem finite_generators (A : IndefData Df) (wf : Df.WF) :
    ∃ T : Bs.Tup → Finset (Fin A.D → K),
      ∀ t, Submodule.span (𝓞 K) (T t : Set (Fin A.D → K)) = localLat A t := by
  classical
  have fg (t : Bs.Tup) : (localLat A t).FG := by
    exact (wf.Lam_lat t).fg.map ((A.ι t).mulVecLin.restrictScalars (𝓞 K))
  exact Classical.skolem.mp fg

set_option maxHeartbeats 6000000 in
theorem glued_orbits (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (A : IndefData Df) (B : IndefData Dt) (ha : A.H0) (hb : B.H0)
    (J : (Fin A.D → K) →ₗ[K] Z) (I : (Fin B.D → K) →ₗ[K] Z) (a : K)
    (hJ : LinearMap.range J ≤ LinearMap.range (epP H₀ χ₀ ρ))
    (hi : Function.Injective I) (hI : LinearMap.range (epP H χ ρ) ≤ LinearMap.range I)
    (S : Finset G) (cover : ∀ g : G, ∃ d ∈ S, ∃ (h : H) (k : H₀), g = (h:G)*d*(k:G))
    (T : Bs.Tup → Finset (Fin A.D → K))
    (span : ∀ t, Submodule.span (𝓞 K) (T t : Set (Fin A.D → K)) = localLat A t)
    (test : ∀ p ∈ pairs A B, ∀ d ∈ S, compatible H₀ χ₀ H χ d → ∀ x ∈ T p.1,
      ∃ y ∈ localLat B p.2, I y = a • epP H χ ρ (ρ d (J x))) :
    ∀ g x, x ∈ A.RR → ∃ y ∈ B.RR, I y = a • epP H χ ρ (ρ g (J x)) := by
  intro g x hx
  obtain ⟨u,hu⟩ := hI (show epP H χ ρ (ρ g (J x)) ∈ LinearMap.range (epP H χ ρ) from ⟨_,rfl⟩)
  refine ⟨a • u,(glue_iff (fun w => localLat B (B.μ w)) _).mpr ?_,by rw [map_smul,hu]⟩
  intro w
  obtain ⟨c,hc,hx'⟩ := (glue_iff (fun v => localLat A (A.μ v)) x).mp hx w
  have hh := (on_generators ρ H₀ χ₀ H χ (localLat A (A.μ w)) (localLat B (B.μ w))
    J I a hJ S cover (T (A.μ w)) (span (A.μ w))).mpr
    (test _ (mem_pairs A B ha hb w))
  obtain ⟨v,hv,he⟩ := hh g _ hx'
  have eq : c • (a • u) = v := by
    apply hi
    rw [map_smul,map_smul,hu,he,map_smul,map_smul,map_smul,smul_comm c a]
  exact ⟨c,hc,eq.symm ▸ hv⟩

#print axioms stable_iff
#print axioms pairs_card
#print axioms mem_pairs
#print axioms finite_generators
#print axioms glued_orbits
end Places
end Cyrilumi.TypesLocaux
end
