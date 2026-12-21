import ACSP.QuaternionPerpendicular
import ACSP.RationalNorm

/-! # The traceless self-adjoint matrices of a quaternionic plane

For the form ⟨k,1⟩ on rows, right multiplication by H(s,x) is a
similitude of multiplier s²+k N(x), provided this is nonzero. -/
namespace ACSP.Hermitian.QuaternionModel
open Matrix
open scoped Matrix
noncomputable section
namespace PlaneClifford
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (k : F)
local notation "ι" => algebraMap F D
abbrev Mat (D : Type) := Matrix (Fin 2) (Fin 2) D

def block (k : F) (s : F) (x : D) : Mat D :=
  !![ι s, ι k * x; star x, -ι s]

def length (s : F) (x : D) := s^2 + k * B.nrd x

theorem square (s : F) (x : D) :
    block k s x * block k s x = length B k s x • (1 : Mat D) := by
  have eq : star x * x = x * star x := by
    by_cases n : x = 0
    · simp [n]
    apply mul_left_cancel₀ n
    rw [← mul_assoc,← B.nrd_scalar,Algebra.commutes]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block,length,Matrix.mul_apply,Fin.sum_univ_two,Algebra.smul_def,
      B.nrd_scalar,Algebra.commutes k x,Algebra.commutes s (star x),sq] <;>
    simp only [mul_assoc,← Algebra.commutes k x,← Algebra.commutes s x]
  · rw [← mul_assoc,← mul_assoc,← map_mul,← map_mul,mul_comm s k,add_neg_cancel]
  · rw [← mul_assoc,← Algebra.commutes k (star x),mul_assoc,eq,add_comm]

theorem pure_anticommute {p : D} (hp : star p = -p) (s : F) :
    block k 0 (1:D) * block k s p = -(block k s p * block k 0 (1:D)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block,Matrix.mul_apply,Fin.sum_univ_two,hp,← map_mul,mul_comm k s,Algebra.commutes k p] <;>
    simp [Algebra.smul_def]

include B in
theorem block_linear (s t r : F) (x : D) :
    t • block k 0 (1:D) + r • block k s x = block k (r*s) (ι t + ι r * x) := by
  ext i j
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [block,Algebra.smul_def,star_add,B.star_scalar,mul_add,← mul_assoc,← map_mul,
      mul_comm t k,mul_comm r k,Algebra.commutes r (star x)]

end PlaneClifford
end
end ACSP.Hermitian.QuaternionModel
