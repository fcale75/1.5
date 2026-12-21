import ACSP.IntegerCompletion

/-! # The integral rational vectors span the local lattice at every place -/
namespace ACSP.Arithmetic.IntegralRows
open Topology Filter Hermitian Hermitian.QuaternionModel Module NumberField IsDedekindDomain HeightOneSpectrum
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (I : Type)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "R" => RingOfIntegers.basis F
local notation "J" => Free.ChooseBasisIndex ℤ (𝓞 F)
local notation "T" => (I × Fin 4 × J)
variable [Fintype I] [DecidableEq I] (d : I → Fˣ)
local notation "H" => B.hermitian d
local notation "u" => embed B I
local notation "δ" => FiniteIsometries.diagonal B d
local notation "M" => FiniteIsometries.factors B d

local notation "U" => (LocalGroups.Box.level (standardBox B I d))
local notation "Γ" => lattice (FiniteIsometries.diagonal B d) (LocalGroups.Box.level (standardBox B I d))
open scoped Classical
variable (v : HeightOneSpectrum (𝓞 F))
local notation "K" => HeightOneSpectrum.adicCompletion F v
local notation "O" => HeightOneSpectrum.adicCompletionIntegers F v
local notation "f" => B.toLocal (algebraMap F (HeightOneSpectrum.adicCompletion F v))
local notation "Dᵥ" => B.completed v
local notation "Λ" => IntegralCoefficients.lattice B v
local notation "L" => FiniteIsometries.groups B d

local notation "C" => B.localModel (algebraMap F (HeightOneSpectrum.adicCompletion F v))
local notation "b" => Pi.basisFun D I
local notation "e" => Pi.basisFun (B.completed v) I

def unitRow (i : I) (k : Fin 4) : I → D :=
  (B.vector (Pi.single k 1)) • b i

theorem unitRow_integral (i : I) (k : Fin 4) :
    ∃ y, unitRow B I i k = u y := by
  rw [membership]
  intro w j
  rw [at_prime]
  intro l
  rw [unitRow,Pi.smul_apply,smul_eq_mul,Pi.basisFun_apply,Pi.single_apply]
  split
  · rw [mul_one,LinearEquiv.symm_apply_apply,Pi.single_apply]
    split
    · rw [map_one]; exact one_mem _
    rw [map_zero]; exact zero_mem _
  rw [mul_zero,map_zero,Pi.zero_apply,map_zero]
  exact zero_mem _

theorem unitRow_local (i : I) (k : Fin 4) :
    f ∘ unitRow B I i k = ((C).vector (Pi.single k 1)) • e i := by
  have eq : f (B.vector (Pi.single k 1)) = (C).vector (Pi.single k 1) := by
    rw [local_vector]
    congr 1
    funext j
    simp [Pi.single_apply]
  rw [← basis_map f i,← eq]
  funext j
  simp only [Function.comp_apply,unitRow,Pi.smul_apply,smul_eq_mul,map_mul]

theorem expand_row (x : I → Dᵥ) :
    x = ∑ i : I, ∑ k : Fin 4, ((C).vector.symm (x i) k) • (f ∘ unitRow B I i k) := by
  conv_lhs => rw [← (e).sum_repr x]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.basisFun_repr]
  have eq : ∑ k : Fin 4, ((C).vector.symm (x i) k) • (C).vector (Pi.single k 1) = x i := by
    have a := congrArg (C).vector ((Pi.basisFun K (Fin 4)).sum_repr ((C).vector.symm (x i)))
    simpa only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,
      LinearEquiv.apply_symm_apply] using a
  simp_rw [unitRow_local,← smul_assoc]
  rw [← Finset.sum_smul,eq]

theorem row_coefficients (x : Dᵥ) (hx : x ∈ Λ) (k : Fin 4) :
    (C).vector.symm x k ∈ O := by
  obtain ⟨a,b₁,c,e₁⟩ := hx
  fin_cases k
  · exact a
  · exact b₁
  · exact c
  exact e₁

end
end ACSP.Arithmetic.IntegralRows
