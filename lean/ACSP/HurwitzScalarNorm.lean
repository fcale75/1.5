import ACSP.HurwitzProjectiveRanks

/-! # Integral scalars of prime norm for the two towers -/
namespace ACSP.Hurwitz.Arithmetic
open Matrix
noncomputable section
open Quaternion Words FiniteModel
open Hermitian Hermitian.QuaternionModel
open scoped Matrix
local notation "G₀" => Form.group (hamilton.hermitian signature)
local notation "V₀" => Fin 3 → Q

structure PrimeScalar (p : ℕ) where
  b : Q
  mem : b ∈ order
  norm : b * star b = (p : Q)
  rev : star b * b = (p : Q)

def scalarThree : PrimeScalar 3 :=
  ⟨1 + i + j,integral_of_test (by decide +kernel),by decide +kernel,by decide +kernel⟩

def scalarFive : PrimeScalar 5 :=
  ⟨1 + 2*i,integral_of_test (by decide +kernel),by decide +kernel,by decide +kernel⟩

namespace PrimeScalar
variable {p : ℕ} (B : PrimeScalar p)

def conjugate : PrimeScalar p :=
  ⟨star B.b,conjugate_integral B.mem,by rw [star_star,B.rev],by rw [star_star,B.norm]⟩

theorem exists_of_prime (h : p = 3 ∨ p = 5) : Nonempty (PrimeScalar p) := by
  rcases h with rfl | rfl
  · exact ⟨scalarThree⟩
  exact ⟨scalarFive⟩

variable {K : Type} [Field K] [CharP K 2] (f : order →+* K)

theorem residue_ne (odd : Odd p) : f ⟨B.b,B.mem⟩ ≠ 0 := by
  have e : (⟨B.b,B.mem⟩ : order) * ⟨star B.b,conjugate_integral B.mem⟩ = (p : order) := by
    apply Subtype.ext
    simpa using B.norm
  have one : (p : K) = 1 := by
    obtain ⟨n,rfl⟩ := odd
    simp [CharTwo.two_eq_zero]
  intro h
  have t := congrArg f e
  rw [map_mul,h,zero_mul,map_natCast,one] at t
  exact zero_ne_one t

end PrimeScalar

end
end ACSP.Hurwitz.Arithmetic
