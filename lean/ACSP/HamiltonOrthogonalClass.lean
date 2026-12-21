import ACSP.HamiltonSquareClass
import ACSP.HamiltonRationalSigns

/-! # A symmetric class with vanishing polarization is killed by doubling -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Matrix
open scoped Quaternion Matrix
noncomputable section
variable {F I J : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {O : Subring (Matrix (I × J) (I × J) Rational)}
    {P : Type} [AddCommGroup P]
set_option maxHeartbeats 1200000

theorem SquareClass.orthogonal (C : SquareClass O P) (u v : O)
    (split : u.valᴴ * C.polar C.L * u.val + v.valᴴ * C.polar C.L * v.val = C.polar C.L) :
    C.pull u (C.L+C.L) + C.pull v (C.L+C.L) = C.L+C.L := by
  let x := C.pull u C.L + C.pull v C.L - C.L
  have zero : C.polar x = 0 := by
    unfold x
    rw [map_sub,map_add,C.adjoint,C.adjoint,split,sub_self]
  have fixed : C.inv x = x := by
    unfold x
    rw [map_sub,map_add,C.comm,C.comm,C.symmetric]
  have h : x+x = 0 := neg_eq_iff_add_eq_zero.mp ((C.negate x zero).symm.trans fixed)
  rw [map_add,map_add,add_add_add_comm]
  apply sub_eq_zero.mp
  unfold x at h
  rwa [sub_add_sub_comm] at h

theorem projection_polarization (b : Basis J ℚ F) (d : I → Fˣ) (i : I) :
    let E := factorProjection J i
    let H := polarization b d
    Eᴴ * H * E + (1-E)ᴴ * H * (1-E) = H := by
  intro E H
  have hc : Eᴴ = E := by
    unfold E factorProjection
    rw [diagonal_conjTranspose]
    congr 1
    funext t
    simp only [Pi.star_apply]
    split <;> simp
  have he : E * E = E := by
    unfold E factorProjection
    rw [diagonal_mul_diagonal]
    congr 1
    funext t
    split <;> simp
  have comm : E * H = H * E := by
    apply Matrix.ext
    intro p q
    unfold E H factorProjection
    rw [diagonal_mul,mul_diagonal]
    by_cases eq : p.1 = q.1
    · rw [eq]
      split <;> simp
    · simp [polarization,Hamilton.value,eq]
  rw [conjTranspose_sub,conjTranspose_one,hc,sub_mul,one_mul,comm,
    mul_assoc,he,mul_sub,mul_one,sub_mul,mul_assoc,he,sub_self,sub_zero,add_sub_cancel]

end
end ACSP.Arithmetic.HamiltonSplit
