import ACSP.NormOneBasis
import ACSP.SmallIntegralVector

/-!
# Finiteness of reduced norms for small vectors

The lattice with coordinates 1, i, j, ij need not be an order at every
prime. Clear the three coefficients in the norm form once and for all.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

open HeightOneSpectrum

namespace NormValues
variable (B : QuaternionModel F D)

def represented (r : F) : Prop := ∀ v : Pl, ∃ z : B.completed v,
  integralCoefficients B v z ∧
  algebraMap F (v.adicCompletion F) r = (z * star z).re

theorem clear :
    ∃ c : F, c ≠ 0 ∧ ∀ r, represented B r → IsIntegral ℤ (c * r) := by
  let a : Fin 4 → F := ![1,B.a,B.b,B.a*B.b]
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) a
  let c := algebraMap (𝓞 F) F d.val
  refine ⟨c,(map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr
    (nonZeroDivisors.ne_zero d.property),fun r hr => ?_⟩
  suffices mem : c*r ∈ (algebraMap (𝓞 F) F).range by
    obtain ⟨y,hy⟩ := mem
    rw [← hy]
    exact y.property
  apply mem_integers_of_valuation_le_one
  intro v
  let σ := algebraMap F (v.adicCompletion F)
  let O := (v.adicCompletionIntegers F).toSubring
  have h (j) : σ (c * a j) ∈ O := by
    obtain ⟨y,hy⟩ := hd j
    rw [Algebra.smul_def] at hy
    rw [show c * a j = _ from hy.symm]
    exact coe_algebraMap_mem (𝓞 F) F v y
  obtain ⟨z,⟨hr,hi,hj,hk⟩,eq⟩ := hr v
  rw [← adicCompletion.valued_coe F v]
  change σ (c*r) ∈ O
  have e : σ (c*r) = σ (c * a 0) * z.re^2 - σ (c * a 1) * z.imI^2 -
      σ (c * a 2) * z.imJ^2 + σ (c * a 3) * z.imK^2 := by
    change σ r = _ at eq
    rw [map_mul,eq]
    simp [QuaternionAlgebra.re_mul,a,σ]
    ring
  rw [e]
  exact O.add_mem (O.sub_mem (O.sub_mem (O.mul_mem (h 0) (O.pow_mem hr 2))
    (O.mul_mem (h 1) (O.pow_mem hi 2))) (O.mul_mem (h 2) (O.pow_mem hj 2)))
    (O.mul_mem (h 3) (O.pow_mem hk 2))

open SmallVector

def limit (φ : F →+* ℂ) :=
  bound φ ^ 2 + ‖φ B.a‖ * bound φ ^ 2 + ‖φ B.b‖ * bound φ ^ 2 +
    ‖φ B.a‖ * ‖φ B.b‖ * bound φ ^ 2

theorem bounded (y : Fin 4 → F)
    (h : ∀ i j, |(integralBasis F).repr (y i) j| < 2) (φ : F →+* ℂ) :
    ‖φ (B.nrd (B.vector y))‖ ≤ limit B φ := by
  have le (i) : ‖φ (y i)‖ ^ 2 ≤ bound φ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (embedding _ _ (h i)) _
  have e : B.equiv (B.vector y) = (QuaternionAlgebra.linearEquivTuple B.a 0 B.b).symm y :=
    B.equiv.apply_symm_apply _
  rw [B.nrd_formula,e]
  change ‖φ (y 0^2 + -B.a * y 1^2 + -B.b * y 2^2 + -B.a * -B.b * y 3^2)‖ ≤ _
  simp only [map_add,map_mul,map_neg,map_pow]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
  all_goals simp only [norm_mul,norm_neg,norm_pow]
  · exact le 0
  · exact mul_le_mul_of_nonneg_left (le 1) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (le 2) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left (le 3) (by positivity)

def candidates : Set F := {r | represented B r ∧ ∀ φ : F →+* ℂ, ‖φ r‖ ≤ limit B φ}

theorem finite : (candidates B).Finite := by
  obtain ⟨c,nc,hc⟩ := clear B
  obtain ⟨M,hM⟩ := (Set.finite_range fun φ : F →+* ℂ => ‖φ c‖ * limit B φ).bddAbove
  refine ((Embeddings.finite_of_norm_le F ℂ M).preimage
    (mul_right_injective₀ nc).injOn).subset ?_
  intro r hr
  refine ⟨hc _ hr.1,fun φ => ?_⟩
  rw [map_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hr.2 φ) (norm_nonneg _)).trans (hM ⟨φ,rfl⟩)

end NormValues
end
end ACSP.Arithmetic
