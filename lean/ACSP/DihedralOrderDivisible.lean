import ACSP.DihedralOrderSaturation
import ACSP.DihedralOrderResidue

/-! # Saturation of a maximal order in integral split coordinates -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]

theorem matrix_divisible (M : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (h : PadicInt.toZMod.mapMatrix M = 0) :
    ∃ N, M = p • N := by
  have hd (i j) : (p : ℤ_[p]) ∣ M i j := by
    rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,
      RingHom.mem_ker]
    exact congrArg (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X i j) h
  choose N e using hd
  refine ⟨Matrix.of N,?_⟩
  ext i j
  rw [Matrix.smul_apply,nsmul_eq_mul,Matrix.of_apply,e]

variable (B : QuaternionModel ℚ D) (S : Subalgebra ℤ D)
    (f : D →+* Matrix (Fin 2) (Fin 2) ℚ_[p])
    (adj : ∀ x, f (star x) = (f x).adjugate)
    (integral : ∀ x ∈ S, ∃ M, scalarMatrix p M = f x)

include B adj integral in
theorem order_divisible (maximal : MaximalOrder S)
    (x : D) (hx : x ∈ S) (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) (hm : scalarMatrix p M = f x)
    (zero : PadicInt.toZMod.mapMatrix M = 0) :
    ∃ y ∈ S, x = p • y := by
  obtain ⟨N,rfl⟩ := matrix_divisible M zero
  have : CharZero D := (RingHom.charZero_iff (algebraMap ℚ D).injective).mp inferInstance
  let y := (p : D)⁻¹ * x
  have e : p • y = x := by
    rw [nsmul_eq_mul]
    exact mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) x
  refine ⟨y,maximal_at_prime B S f maximal adj integral ?_,e.symm⟩
  refine ⟨⟨1,by rw [pow_one,e]; exact hx⟩,N,?_⟩
  rw [map_nsmul,← e,map_nsmul] at hm
  ext i j
  have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℚ_[p] => X i j) hm
  simp only [Matrix.smul_apply,nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h

end
end ACSP.Hermitian.Orders
