import ACSP.EllipticPowerDegree
import ACSP.BlockTraceIndex

/-! # Degrees after clearing denominators in the endomorphism ring -/
namespace ACSP.Inversion.Index
open Matrix
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
    {R : Type} [Ring R] (ι : Matrix I I ℤ →+* R)

/-- The endomorphism is given up to isogeny by the scalar matrix entries of T. -/
def represents (φ : R) (T : Matrix I I ℝ) : Prop :=
  ∃ (m : ℕ) (_ : m ≠ 0) (A : Matrix I I ℤ), ι A = (m : R) * φ ∧
    (Int.castRingHom ℝ).mapMatrix A = (m : ℝ) • T

variable {ι} {φ : R} {T : Matrix I I ℝ}

theorem represents.twist (h : represents ι φ T) (n : ℕ) :
    represents ι ((n : R) + φ) (scalar I (n : ℝ) + T) := by
  obtain ⟨m,hm,A,a,e⟩ := h
  refine ⟨m,hm,(m : Matrix I I ℤ) * n + A,?_,?_⟩
  · rw [map_add,map_mul,map_natCast,map_natCast,a,mul_add]
  · rw [map_add,map_mul,map_natCast,map_natCast,e,smul_add,map_natCast (scalar I) n]
    rw [Nat.cast_smul_eq_nsmul ℝ m (n : Matrix I I ℝ),nsmul_eq_mul m (n : Matrix I I ℝ)]

theorem represents.scale (h : represents ι φ T) (n : ℕ) :
    represents ι (n • φ) ((n : ℝ) • T) := by
  obtain ⟨m,hm,A,a,e⟩ := h
  refine ⟨m,hm,n • A,?_,?_⟩
  · rw [map_nsmul,a,mul_smul_comm]
  · rw [map_nsmul,e,smul_comm,Nat.cast_smul_eq_nsmul ℝ n T]

variable (ι)
variable (δ : R →* ℕ)
    (diag : ∀ d : I → ℤ, (δ (ι (diagonal d)) : ℤ) = ∏ i, (d i)^2)

include diag

theorem degree_real (A : Matrix I I ℤ) :
    (δ (ι A) : ℝ) = ((Int.castRingHom ℝ).mapMatrix A).det ^ 2 := by
  have h := elliptic_power_degree (δ.comp ι.toMonoidHom) diag A
  change (δ (ι A) : ℤ) = A.det ^ 2 at h
  rw [← RingHom.map_det, ← map_pow, ← h, Int.coe_castRingHom]
  exact (Int.cast_natCast _).symm

theorem represents.degree (h : represents ι φ T) : (δ φ : ℝ) = T.det ^ 2 := by
  obtain ⟨m,hm,A,a,e⟩ := h
  have hm' := degree_real ι δ diag (m : Matrix I I ℤ)
  rw [map_natCast ι,map_natCast (Int.castRingHom ℝ).mapMatrix] at hm'
  have g := degree_real ι δ diag A
  rw [a,map_mul,Nat.cast_mul,e,det_smul,mul_pow] at g
  have sc : (m : Matrix I I ℝ) = (m : ℝ) • (1 : Matrix I I ℝ) := by
    rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_one]
  rw [sc,det_smul,det_one,mul_one] at hm'
  rw [hm'] at g
  exact mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm))) g

end
end ACSP.Inversion.Index
