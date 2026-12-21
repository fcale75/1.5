import ACSP.AlbertAxis

/-!
# Lines approaching the first axis inside one quaternionic plane

Reflect in the line through (1,tu,tv) and compose with the reflection
in the first axis. The two off-diagonal entries of the moved point
are scalar multiples of u and v* with both multipliers nonzero for
small nonzero t.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : Fˣ}
local notation "H" => gram (D := D) (d : F)

include B in
theorem gram_star (d : Fˣ) : (gram (D := D) (d:F))ᴴ = gram (D := D) (d:F) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram,B.star_scalar]

def length (d : Fˣ) (w : Col D) : F :=
  real B (star w ⬝ᵥ (gram (D := D) (d:F) *ᵥ w))

def project (d : Fˣ) (w : Col D) : Mat D :=
  (length B d w)⁻¹ • rankOne (gram (D := D) (d:F)) w

variable [CharZero F]

omit [CharZero F] in
theorem project_hermitian (w : Col D) :
    (project B d w)ᴴ * H = H * project B d w := by
  have cs : ∀ (a : F) (X : Mat D), (a • X)ᴴ = a • Xᴴ := by
    intro a X
    ext i j
    exact star_scale B a (X j i)
  rw [project,cs,Matrix.smul_mul,Matrix.mul_smul,rankOne,conjTranspose_mul,gram_star B,
    conjTranspose_vecMulVec,star_star,Matrix.mul_assoc]

theorem length_scalar (d : Fˣ) (w : Col D) :
    algebraMap F D (length B d w) = star w ⬝ᵥ (gram (D := D) (d:F) *ᵥ w) := by
  apply real_scalar B
  rw [← star_dotProduct,star_mulVec,gram_star B,dotProduct_mulVec]

theorem rank_square (w : Col D) :
    rankOne H w * rankOne H w = length B d w • rankOne H w := by
  rw [rankOne,← Matrix.mul_assoc,Matrix.mul_assoc _ H,Matrix.mul_vecMulVec,
    vecMulVec_mul_vecMulVec,← length_scalar B]
  have eq : algebraMap F D (length B d w) • star w = length B d w • star w := by
    funext i
    exact (Algebra.smul_def _ _).symm
  rw [eq,vecMulVec_smul,Matrix.smul_mul]

theorem project_sq {w : Col D} (h : length B d w ≠ 0) :
    project B d w * project B d w = project B d w := by
  rw [project,Matrix.smul_mul,Matrix.mul_smul,rank_square B,inv_smul_smul₀ h]

def ray (u v : D) (t : F) : Col D := ![1,t • u,t • v]

omit [CharZero F] in
theorem length_zero (u v : D) : length B d (ray u v (0:F)) = 1 := by
  simp [length,real,ray,gram,mulVec,dotProduct,Fin.sum_univ_three]

omit [CharZero F] in
theorem project_zero (u v : D) : project B d (ray u v (0:F)) = first D := by
  rw [project,length_zero,inv_one,one_smul]
  ext i j
  rw [rankOne,mul_gram,vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp [ray,first]

def along {u v : D} {t : F} (h : length B d (ray u v t) ≠ 0) : isometries H :=
  reflect (project_hermitian B _) (project_sq B h) * axis d

omit [StarRing D] in
theorem sandwich (A : Mat D) (i j : Fin 3) : (A * first D * A) i j = A i 0 * A 0 j := by
  simp [Matrix.mul_apply,Fin.sum_univ_three,first]

theorem along_first {u v : D} {t : F} (h : length B d (ray u v t) ≠ 0) :
    let P := project B d (ray u v t)
    conjugate (along B h).val (first D) = symm P * first D * symm P := by
  intro P
  have one : symm (first D) * first D = first D := by
    rw [symm,Matrix.sub_mul,Matrix.add_mul,first_sq,Matrix.one_mul,add_sub_cancel_right]
  have two : first D * symm (first D) = first D := by
    rw [symm,Matrix.mul_sub,Matrix.mul_add,first_sq,Matrix.mul_one,add_sub_cancel_right]
  change symm P * symm (first D) * first D * (symm (first D) * symm P) = _
  rw [Matrix.mul_assoc _ _ (first D),one,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (first D) (symm (first D)),two]

theorem along_entries {u v : D} {t : F} (h : length B d (ray u v t) ≠ 0) :
    let c := (length B d (ray u v t))⁻¹
    let a := 2 * c * t * (2 * c - 1)
    let p := conjugate (along B h).val (first D)
    p 1 0 = a • u ∧ p 0 2 = (a * (d : F)) • star v := by
  intro c a p
  have e : symm (project B d (ray u v t)) 0 0 = (2*c-1) • (1 : D) := by
    simp only [symm,project,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,rankOne,
      mul_gram,vecMulVec_apply,Pi.star_apply]
    simp [ray,c,sub_smul,two_mul,add_smul]
  have l : symm (project B d (ray u v t)) 1 0 = (2*c*t) • u := by
    simp only [symm,project,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,rankOne,
      mul_gram,vecMulVec_apply,Pi.star_apply]
    simp [ray,c,two_mul,add_mul,add_smul,smul_smul]
  have r : symm (project B d (ray u v t)) 0 2 = (2*c*t*(d:F)) • star v := by
    simp only [symm,project,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,rankOne,
      mul_gram,vecMulVec_apply,Pi.star_apply]
    simp [ray,star_scale B,c]
    module
  unfold p
  rw [along_first B h,sandwich,sandwich,e,l,r,smul_mul_assoc,mul_smul_comm,mul_one,
    smul_mul_assoc,one_mul,smul_smul,smul_smul]
  exact ⟨rfl,by unfold a; congr 1; ring⟩

end
end ACSP.Cayley.Double
