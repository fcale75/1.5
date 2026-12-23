import ACSP.DihedralPureNorm

/-! # Representing n on the pure norm form at every finite place -/
namespace ACSP.LocalQuaternion
open Hermitian Module IsLocalRing
noncomputable section

open NumberField IsDedekindDomain HeightOneSpectrum QuadraticForms
open scoped Quaternion
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "K" => v.adicCompletion ℚ
local notation "O" => v.adicCompletionIntegers ℚ
variable {r n : ℕ} [Fact r.Prime] [Fact (2 < r)]

theorem split_value {L : Type} (t : L) [Field L] [CharZero L] {a b : L} (na : a ≠ 0) (nb : b ≠ 0)
    {u w : L} (h : u^2 - a*w^2 = b) : Three (-a) (-b) (a*b) t := by
  have f : Two (-b) (a*b) (-(-a)) := by
    refine ⟨a*w/b,u/b,?_⟩
    field_simp
    linear_combination h
  obtain ⟨y,z,x,e⟩ := f.universal (neg_ne_zero.mpr na) t
  exact ⟨x,y,z,by linear_combination e⟩


theorem local_pure_value {a b : K} (na : a ≠ 0) (nb : b ≠ 0)
    (ram : NoZeroDivisors ℍ[K,a,b] → (r : 𝓞 ℚ) ∈ v.asIdeal)
    (ns : ¬ IsSquare (-(n : ZMod r))) :
    Three (-a) (-b) (a*b) (n : K) := by
  rcases Arithmetic.BinarySplit.norm_or_division (standard a b) na with ⟨x,y,e⟩|div
  · exact split_value _ na nb (u := x) (w := y) e
  let : IsDomain ℍ[K,a,b] := NoZeroDivisors.to_isDomain _
  let := divisionRingOfFiniteDimensional (K) ℍ[K,a,b]
  obtain ⟨p,hp,eq⟩ := pure_norm_at_prime v (standard a b) (ram div) ns
  have z : p.re = 0 := by
    have hh : p.re = -p.re := by simpa using congrArg QuaternionAlgebra.re hp
    linear_combination hh/2
  rw [QuaternionModel.nrd_formula] at eq
  change p.re^2 + -a*p.imI^2 + -b*p.imJ^2 + -a * -b * p.imK^2 = (n : K) at eq
  rw [z,zero_pow (by decide : 2 ≠ 0),zero_add,neg_mul_neg] at eq
  exact ⟨_,_,_,eq⟩

end
end ACSP.LocalQuaternion
