import ACSP.AlbertSpace

/-! # The group of quaternionic isometries in column coordinates -/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}

def isometries (h : Mat D) : Subgroup (Mat D)ˣ where
  carrier := {g | g.valᴴ * h * g.val = h}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (a*b).valᴴ * h * (a*b).val = h
    change a.valᴴ * h * a.val = h at ha
    rw [Units.val_mul,conjTranspose_mul,Matrix.mul_assoc _ _ h,← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ a.val,ha]
    exact hb
  inv_mem' := by
    intro a ha
    change a.invᴴ * h * a.inv = h
    calc
      _ = a.invᴴ * (a.valᴴ * h * a.val) * a.inv := by rw [show a.valᴴ * h * a.val = h from ha]
      _ = h := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc _ a.val,a.val_inv,Matrix.mul_one,← Matrix.mul_assoc,
          ← conjTranspose_mul,a.val_inv,conjTranspose_one,Matrix.one_mul]

omit [StarRing D] in
theorem act_one (z : Mat D × Col D) : act 1 z = z := by
  simp [act,conjugate]

omit [StarRing D] in
theorem act_mul (g k : (Mat D)ˣ) (z : Mat D × Col D) :
    act (g*k) z = act g (act k z) := by
  simp [act,conjugate,Matrix.mul_assoc,mulVec_mulVec]

omit [StarRing D] in
theorem act_add (g : (Mat D)ˣ) (z w : Mat D × Col D) :
    act g (z+w) = act g z + act g w := by
  simp [act,conjugate_add,mulVec_add]

omit [StarRing D] in
theorem act_smul (g : (Mat D)ˣ) (a : F) (z : Mat D × Col D) :
    act g (a • z) = a • act g z := by
  simp [act,conjugate_smul,mulVec_smul]

variable {O : Type} [NonAssocRing O] [Module F O] [StarRing O]
namespace Coordinates
variable (C : Coordinates F D O)

include B C in
theorem scalar_star : ScalarStar F O := by
  intro a x
  apply C.pair.injective
  rw [C.conj,map_smul,map_smul,C.conj]
  change (star (a • (C.pair x).1),-(a • (C.pair x).2)) = (a • star (C.pair x).1,a • -(C.pair x).2)
  rw [star_scale B,smul_neg]

theorem encode_add (z w : Mat D × Col D) :
    C.encode d (z+w) = C.encode d z + C.encode d w := by
  ext i j
  apply C.pair.injective
  rw [Matrix.add_apply,map_add,encode,encode,encode,C.join_pair,C.join_pair,C.join_pair]
  fin_cases i <;> fin_cases j <;> simp [skew,smul_add] <;> exact add_comm _ _

include B in
theorem encode_smul (a : F) (z : Mat D × Col D) :
    C.encode d (a • z) = a • C.encode d z := by
  ext i j
  apply C.pair.injective
  rw [Matrix.smul_apply,map_smul,encode,encode,C.join_pair,C.join_pair]
  fin_cases i <;> fin_cases j <;> simp [skew,star_scale B,smul_comm (d : F)]

end Coordinates
end
end ACSP.Cayley.Double
