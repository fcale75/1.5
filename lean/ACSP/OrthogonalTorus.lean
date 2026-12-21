import ACSP.ScalarRotation

/-!
# The common rotation and a noncentral point reflection

The last two coordinates support an orthogonal torus. Where -d
is a square its eigenvalues can be prescribed as t and t⁻¹.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}

def rot (d a b : F) : Mat F := !![1,0,0; 0,a,-d*b; 0,b,a]

variable {a b : F}
theorem rot_det (h : a^2 + (d:F) * b^2 = 1) : (rot (d:F) a b).det = 1 := by
  simp [rot,Matrix.det_fin_three]
  linear_combination h

theorem rot_inverse (h : a^2 + (d:F) * b^2 = 1) :
    rot (d:F) a b * rot (d:F) a (-b) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot,Matrix.mul_apply,Fin.sum_univ_three] <;>
    first | ring1 | linear_combination h

def rotation (h : a^2 + (d:F) * b^2 = 1) : (Mat F)ˣ where
  val := rot (d:F) a b
  inv := rot (d:F) a (-b)
  val_inv := rot_inverse h
  inv_val := by
    simpa using rot_inverse (a := a) (b := -b) (d := d) (by simpa using h)

theorem rot_form (h : a^2 + (d:F) * b^2 = 1) :
    (rot (d:F) a b)ᵀ * gram (D := F) (d:F) * rot (d:F) a b = gram (D := F) (d:F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot,gram,Matrix.mul_apply,Fin.sum_univ_three,diagonal_apply] <;>
    first | ring1 | linear_combination h | linear_combination (d:F)*h

local notation "ι" => over (F := F) D
local notation "H" => gram (D := D) (d : F)

omit [StarRing D] in
theorem gram_over (d : Fˣ) : ι (gram (D := F) (d:F)) = gram (D := D) (d:F) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [over,gram]

include B in
theorem preserves_rot (h : a^2 + (d:F) * b^2 = 1) :
    (ι (rot (d:F) a b))ᴴ * H * ι (rot (d:F) a b) = H := by
  rw [transpose_over B,← gram_over,← map_mul,← map_mul,rot_form h]

def localRotation (h : a^2 + (d:F) * b^2 = 1) : isometries H :=
  ⟨Units.map (ι).toMonoidHom (rotation h),preserves_rot B h⟩

variable {O : Type} [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O] [CharZero F]

theorem common_rotation (C : Coordinates F D O) {S : ScalarStar F O}
    (h : a^2 + (d:F) * b^2 = 1) (p : space (weights d) S) :
    ((C.subgroup B d S (localRotation B h)).val p).val =
      scalarProduct (rot (d:F) a b) (rot (d:F) a (-b)) p.val :=
  C.scalar_action B (rot_det h) rfl rfl p

theorem eigenvalues {r : F} (root : r^2 = -(d : F)) {t : F} (nt : t ≠ 0) :
    ∃ a b : F, a^2 + (d:F) * b^2 = 1 ∧
      rot (d:F) a b *ᵥ ![0,r,1] = t • ![0,r,1] ∧
      rot (d:F) a b *ᵥ ![0,-r,1] = t⁻¹ • ![0,-r,1] := by
  have nr : r ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0)] at root
    exact (neg_ne_zero.mpr d.ne_zero) root.symm
  have e : (d:F) = -r^2 := by rw [root,neg_neg]
  refine ⟨(t+t⁻¹)/2,(t-t⁻¹)/(2*r),?_,?_,?_⟩
  · rw [e]
    field_simp
    ring
  · funext i
    fin_cases i <;> simp [rot,mulVec,dotProduct,Fin.sum_univ_three,e] <;> field_simp <;> ring
  · funext i
    fin_cases i <;> simp [rot,mulVec,dotProduct,Fin.sum_univ_three,e] <;> field_simp <;> ring

end
end ACSP.Cayley.Double
