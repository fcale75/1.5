import ACSP.PureThree

/-! # The pure norm form represents three when the ramification agrees -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open QuadraticForms
open scoped Quaternion

theorem split_three {L : Type} [Field L] [CharZero L] {a b : L} (na : a ≠ 0) (nb : b ≠ 0)
    {u w : L} (h : u^2 - a*w^2 = b) : Three (-a) (-b) (a*b) 3 := by
  have f : Two (-b) (a*b) (-(-a)) := by
    refine ⟨a*w/b,u/b,?_⟩
    field_simp
    linear_combination h
  obtain ⟨y,z,x,e⟩ := f.universal (neg_ne_zero.mpr na) 3
  exact ⟨x,y,z,by linear_combination e⟩

open NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F

theorem local_three {a b : K} (na : a ≠ 0) (nb : b ≠ 0)
    (h : NoZeroDivisors ℍ[K,a,b] ↔ NoZeroDivisors ℍ[K,-1,-1]) :
    Three (-a) (-b) (a*b) 3 := by
  rcases Arithmetic.BinarySplit.norm_or_division (standard a b) na with ⟨x,y,e⟩|div
  · exact split_three na nb (u := x) (w := y) e
  let : IsDomain ℍ[K,a,b] := NoZeroDivisors.to_isDomain _
  let := divisionRingOfFiniteDimensional (K) ℍ[K,a,b]
  obtain ⟨p,hp,n⟩ := pure_three v (standard a b) (h.mp div)
  have z : p.re = 0 := by
    have hh : p.re = -p.re := by simpa using congrArg QuaternionAlgebra.re hp
    linear_combination hh/2
  rw [QuaternionModel.nrd_formula] at n
  change p.re^2 + -a*p.imI^2 + -b*p.imJ^2 + -a * -b * p.imK^2 = 3 at n
  rw [z,zero_pow (by decide : 2 ≠ 0),zero_add,neg_mul_neg] at n
  exact ⟨_,_,_,n⟩

end
end ACSP.LocalQuaternion

