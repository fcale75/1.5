import ACSP.FiniteIsometries
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! # Integral quaternion coordinates and their finite completions -/
namespace ACSP.Arithmetic.IntegralRows
open Hermitian Hermitian.QuaternionModel Module NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)

def entry (z : J → ℤ) : F :=
  algebraMap (𝓞 F) F ((R).equivFun.symm z)

def embed : (T → ℤ) →ₗ[ℤ] (I → D) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun z i => B.vector fun k => entry (F := F) (fun j => z (i,k,j))
    map_zero' := by
      funext i
      change B.vector (fun _ => entry (F := F) 0) = 0
      simp [entry]
      rfl
    map_add' := by
      intro z w
      funext i
      change B.vector (fun k => entry (F := F)
        ((fun j => z (i,k,j)) + (fun j => w (i,k,j)))) =
        B.vector (fun k => entry (F := F) (fun j => z (i,k,j))) +
        B.vector (fun k => entry (F := F) (fun j => w (i,k,j)))
      rw [← map_add]
      apply congrArg B.vector
      funext k
      rw [Pi.add_apply,entry,map_add,map_add]
      rfl }

theorem components (z : T → ℤ) (i : I) (k : Fin 4) :
    B.vector.symm (embed B I z i) k = entry (F := F) (fun j => z (i,k,j)) :=
  congrFun (B.vector.symm_apply_apply _) k

theorem faithful : Function.Injective (embed B I) := by
  intro z w h
  funext ⟨i,k,j⟩
  have a := congrArg (fun x : I → D => B.vector.symm (x i) k) h
  simp only [components,entry] at a
  exact congrFun ((R).equivFun.symm.injective (IsFractionRing.injective (𝓞 F) F a)) j

theorem at_prime (x : D) (v : Pl) :
    integralCoefficients B v (B.toLocal (algebraMap F (v.adicCompletion F)) x) ↔
      ∀ k, algebraMap F (v.adicCompletion F) (B.vector.symm x k) ∈ v.adicCompletionIntegers F := by
  constructor
  · rintro ⟨a,b,c,d⟩ k
    fin_cases k
    · exact a
    · exact b
    · exact c
    · exact d
  exact fun h => ⟨h 0,h 1,h 2,h 3⟩

theorem membership (x : I → D) :
    (∃ y, x = embed B I y) ↔ ∀ (v : Pl) i,
      integralCoefficients B v (B.toLocal (algebraMap F (v.adicCompletion F)) (x i)) := by
  constructor
  · rintro ⟨z,rfl⟩ v i
    rw [at_prime]
    intro k
    rw [components]
    exact coe_algebraMap_mem (𝓞 F) F v _
  intro h
  have a (i : I) (k : Fin 4) : B.vector.symm (x i) k ∈ (algebraMap (𝓞 F) F).range := by
    apply mem_integers_of_valuation_le_one
    intro v
    rw [← adicCompletion.valued_coe F v]
    exact (at_prime B _ _).mp (h v i) k
  choose y hy using a
  refine ⟨fun p => (R).equivFun (y p.1 p.2.1) p.2.2,?_⟩
  funext i
  apply B.vector.symm.injective
  funext k
  rw [components]
  change _ = algebraMap (𝓞 F) F ((R).equivFun.symm ((R).equivFun (y i k)))
  rw [LinearEquiv.symm_apply_apply]
  exact (hy i k).symm

theorem axes [Fintype I] (i : I) : ∃ z, embed B I z = Pi.basisFun D I i := by
  apply (show (∃ z, Pi.basisFun D I i = embed B I z) → _ from fun ⟨z,h⟩ => ⟨z,h.symm⟩)
  rw [membership]
  classical
  intro v j
  rw [Pi.basisFun_apply,Pi.single_apply]
  split
  · rw [map_one]; exact LocalAlgebras.integral_one v
  rw [map_zero]
  exact LocalAlgebras.integral_zero v

end
end ACSP.Arithmetic.IntegralRows
