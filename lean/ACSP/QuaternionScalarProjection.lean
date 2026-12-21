import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-! # Injectivity for a presentation by quaternion generators -/
namespace ACSP.LocalQuaternion
open Module
noncomputable section

open scoped Quaternion
variable {L A : Type} [Field L] [CharZero L] [Ring A] [Nontrivial A] [Algebra L A]
    {a b : L}
local notation "D" => ℍ[L,a,b]

set_option maxHeartbeats 600000 in
theorem quaternion_injective (na : a ≠ 0) (nb : b ≠ 0) (f : (D) →ₐ[L] A) :
    Function.Injective f := by
  let i : D := ⟨0,1,0,0⟩
  let j : D := ⟨0,0,1,0⟩
  let k : D := ⟨0,0,0,1⟩
  have scalar (q : D) (h : f q = 0) : q.re = 0 := by
    let r := i*q*i+a • q
    have e : j*r*j+b • r = algebraMap L (D) (4*a*b*q.re) := by
      change j*r*j+b • r = (⟨4*a*b*q.re,0,0,0⟩ : D)
      ext <;> simp [r,i,j,smul_eq_mul] <;> ring
    have hr : f r = 0 := by simp [r,h]
    have z := congrArg f e
    rw [map_add,map_mul,map_mul,hr,mul_zero,zero_mul,map_smul,hr,smul_zero,
      add_zero,f.commutes,eq_comm,map_eq_zero_iff _ (algebraMap L A).injective] at z
    exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) na) nb)
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have hi := scalar (i*x) (by rw [map_mul,h,mul_zero])
  have hj := scalar (j*x) (by rw [map_mul,h,mul_zero])
  have hk := scalar (k*x) (by rw [map_mul,h,mul_zero])
  exact QuaternionAlgebra.ext (scalar _ h)
    (by simpa [i,na] using hi) (by simpa [j,nb] using hj) (by simpa [k,na,nb] using hk)

theorem presentation (na : a ≠ 0) (nb : b ≠ 0) (dim : finrank L A = 4)
    {i j : A} (hi : i*i = algebraMap L A a) (hj : j*j = algebraMap L A b)
    (anti : j*i = -(i*j)) : Nonempty ((D) ≃ₐ[L] A) := by
  let q : QuaternionAlgebra.Basis A a 0 b :=
    ⟨i,j,i*j,by rw [hi,zero_smul,add_zero,Algebra.smul_def,mul_one],
      by rw [hj,Algebra.smul_def,mul_one],rfl,by rw [zero_smul,zero_sub,anti]⟩
  have : FiniteDimensional L A := FiniteDimensional.of_finrank_pos (by rw [dim]; decide)
  have inj := quaternion_injective na nb q.liftHom
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := q.liftHom.toLinearMap)
    (by rw [QuaternionAlgebra.finrank_eq_four,dim])).mp inj
  exact ⟨AlgEquiv.ofBijective q.liftHom ⟨inj,sur⟩⟩

end
end ACSP.LocalQuaternion

