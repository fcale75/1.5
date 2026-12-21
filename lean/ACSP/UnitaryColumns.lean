import ACSP.PointReflection
import ACSP.QuaternionPlaces
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The commutator has determinant one over the ground field

Use the basis e,w,z, with z perpendicular to the first two vectors.
If the image of e spans the line of e+w and the first two lengths
are d,c, write A = 2d/(d+c), B = 2c/(d+c). The first two columns
are (A-1,A) and (-B,1-B). Their determinant is A+B-1.
-/
namespace ACSP.Hermitian.Form
open Matrix
open scoped Matrix commutatorElement

variable {F D V : Type*} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [AddCommGroup V] [Module D V] {H : Form D V} {e w z : V}

def planeMatrix (a b : F) : Matrix (Fin 3) (Fin 3) F :=
  !![a-1, -b, 0; a, 1-b, 0; 0, 0, 1]

theorem plane_det {a b : F} (sum : a+b = 2) : (planeMatrix a b).det = 1 := by
  rw [det_fin_three]
  simp [planeMatrix]
  calc
    _ = a+b-1 := by ring
    _ = 1 := by rw [sum]; ring

def Columns (g : H.group) (v : Fin 3 → V) (M : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∀ j, g.val (v j) = ∑ i, algebraMap F D (M i j) • v i

theorem columns_of_action {g : H.group} {a b : F}
    (one : g.val e = algebraMap F D a • (e+w) - e)
    (two : g.val w = -algebraMap F D b • (e+w) - -w)
    (three : g.val z = z) : Columns g ![e,w,z] (planeMatrix a b) := by
  intro j
  fin_cases j <;> simp [planeMatrix,Fin.sum_univ_three,one,two,three,smul_add,sub_smul] <;> abel

variable [CharZero D] [CharZero F]

theorem ground_columns (B : QuaternionModel F D)
    (he : H.h e e ≠ 0) (ew : H.h e w = 0) (ze : H.h z e = 0) (zw : H.h z w = 0)
    (g : H.group) {r : D} (nr : r ≠ 0) (line : g.val e = r • (e+w)) :
    ∃ M : SpecialLinearGroup (Fin 3) F,
      Columns (⁅g,point he⁆ : H.group) ![e,w,z] M.val := by
  obtain ⟨d,hd⟩ := B.fixed (H.symm e e).symm
  obtain ⟨c,hc⟩ := B.fixed (H.symm w w).symm
  have we : H.h w e = 0 := by rw [H.symm e w,ew,star_zero]
  have norm : H.h (e+w) (e+w) = algebraMap F D (d+c) := by
    rw [H.add,H.add_right,H.add_right,ew,we,zero_add,add_zero,map_add,hd,hc]
  have n : d+c ≠ 0 := by
    intro h
    apply he
    rw [← g.property e e,line,H.mul,H.mul_right,norm,h,map_zero,zero_mul,mul_zero]
  let a := 2 * (d * (d+c)⁻¹)
  let b := 2 * (c * (d+c)⁻¹)
  have sum : a+b = 2 := by
    unfold a b
    rw [← mul_add,← add_mul,mul_inv_cancel₀ n,mul_one]
  refine ⟨⟨planeMatrix a b,plane_det sum⟩,columns_of_action ?_ ?_ ?_⟩
  · rw [commutator_apply he g nr line,flip_self he,flip,H.add_right,ew,add_zero,norm]
    unfold a
    rw [map_mul,map_mul,map_ofNat,map_inv₀,hd]
  · rw [commutator_apply he g nr line,flip_perp we,flip,← neg_one_smul D w,H.mul,
      neg_one_mul,H.add_right,we,zero_add,norm]
    unfold b
    rw [map_mul,map_mul,map_ofNat,map_inv₀,hc,neg_mul,mul_neg,neg_one_smul]
  rw [commutator_apply he g nr line,flip_perp ze,
    flip_perp (show H.h (-z) (e+w) = 0 by
      rw [← neg_one_smul D z,H.mul,H.add_right,ze,zw,zero_add,mul_zero]),neg_neg]

end ACSP.Hermitian.Form
