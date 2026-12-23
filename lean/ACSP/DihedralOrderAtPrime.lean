import ACSP.DihedralIntegralSplit
import Mathlib.Algebra.Module.Lattice

/-! # Enlarging an order at one prime inside a given integral matrix ring -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]

variable (S : Subalgebra ℤ D) (f : D →+* Matrix (Fin 2) (Fin 2) ℚ_[p])

def scalarMatrix (p : ℕ) [Fact p.Prime] :
    Matrix (Fin 2) (Fin 2) ℤ_[p] →+* Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix

theorem scalarMatrix_injective : Function.Injective (scalarMatrix p) :=
  Matrix.map_injective (show Function.Injective (algebraMap ℤ_[p] ℚ_[p]) from Subtype.val_injective)

def atPrime : Subalgebra ℤ D where
  carrier := {x | (∃ n : ℕ, (p ^ n) • x ∈ S) ∧ ∃ M, scalarMatrix p M = f x}
  one_mem' := ⟨⟨0,by simp⟩,1,by rw [map_one,map_one]⟩
  zero_mem' := ⟨⟨0,by simp⟩,0,by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro x y ⟨⟨m,hx⟩,M,e⟩ ⟨⟨n,hy⟩,N,h⟩
    refine ⟨⟨m+n,?_⟩,M+N,by rw [map_add,map_add,e,h]⟩
    rw [smul_add]
    apply S.add_mem
    · rw [add_comm,pow_add,mul_smul]
      exact S.toSubmodule.nsmul_mem hx _
    rw [pow_add,mul_smul]
    exact S.toSubmodule.nsmul_mem hy _
  mul_mem' := by
    rintro x y ⟨⟨m,hx⟩,M,e⟩ ⟨⟨n,hy⟩,N,h⟩
    refine ⟨⟨m+n,?_⟩,M*N,by rw [map_mul,map_mul,e,h]⟩
    rw [pow_add,mul_smul,← mul_smul_comm,← smul_mul_assoc]
    exact S.mul_mem hx hy
  algebraMap_mem' z := by
    refine ⟨⟨0,by simp⟩,z,?_⟩
    simp

omit [Algebra ℚ D] [StarRing D] in
theorem le_atPrime (integral : ∀ x ∈ S, ∃ M, scalarMatrix p M = f x) :
    S ≤ atPrime S f :=
  fun x hx => ⟨⟨0,by simpa using hx⟩,integral x hx⟩

end
end ACSP.Hermitian.Orders
