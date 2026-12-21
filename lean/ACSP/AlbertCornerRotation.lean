import ACSP.AlbertLift

/-! # The product of two reflections of equal length in quaternionic coordinates -/
namespace ACSP.Cayley.Double.Corner
open Matrix Hermitian
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [Ring D] [Algebra F D] {q : F} {P Q X Y Z : Mat D}

def lastAxis (D : Type) [Ring D] : Mat D := Matrix.single 2 2 1
local notation "T" => lastAxis D
local notation "E" => (1 - lastAxis D)

theorem last_sq : T * T = T := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lastAxis,Matrix.mul_apply,Fin.sum_univ_three]

def rotation (q : F) (P Q : Mat D) := q⁻¹ • (P*Q) + T

theorem rotation_inv (nz : q ≠ 0) (pp : P*P = q • E) (qq : Q*Q = q • E)
    (pt : P*T = 0) (qt : Q*T = 0) (tq : T*Q = 0) :
    rotation q P Q * rotation q Q P = 1 := by
  have a : P*Q*(Q*P) = q • q • E := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc P Q Q,qq,Matrix.mul_smul,
      Matrix.mul_sub,Matrix.mul_one,pt,sub_zero,Matrix.smul_mul,pp]
  rw [rotation,rotation,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,a,
    inv_smul_smul₀ nz,inv_smul_smul₀ nz,Matrix.mul_assoc P Q,qt,Matrix.mul_zero,
    ← Matrix.mul_assoc T Q,tq,Matrix.zero_mul,smul_zero,add_zero,zero_add,last_sq,sub_add_cancel]

variable [StarRing D] (B : QuaternionModel F D) {d : Fˣ}
local notation "H" => gram (D := D) (d:F)

theorem last_form : Tᴴ * H = H * T := by
  ext i j
  rw [mul_gram,gram_mul]
  fin_cases i <;> fin_cases j <;> simp [lastAxis]

include B in
theorem rotation_exists (nz : q ≠ 0) (pp : P*P = q • E) (qq : Q*Q = q • E)
    (pt : P*T = 0) (tp : T*P = 0) (qt : Q*T = 0) (tq : T*Q = 0)
    (hp : Pᴴ * H = H * P) (hq : Qᴴ * H = H * Q) :
    ∃ g : isometries H, g.val.val = rotation q P Q := by
  have a : (q⁻¹ • (P*Q))ᴴ = q⁻¹ • (Qᴴ*Pᴴ) := by
    rw [← conjTranspose_mul]
    ext i j
    rw [conjTranspose_apply,Matrix.smul_apply,star_scale B,Matrix.smul_apply,conjTranspose_apply]
  refine ⟨⟨⟨_,_,rotation_inv nz pp qq pt qt tq,rotation_inv nz qq pp qt pt tp⟩,?_⟩,rfl⟩
  change (rotation q P Q)ᴴ * H * rotation q P Q = H
  have eq : (rotation q P Q)ᴴ * H = H * rotation q Q P := by
    rw [rotation,conjTranspose_add,a,Matrix.add_mul,last_form,Matrix.smul_mul,
      Matrix.mul_assoc,hp,← Matrix.mul_assoc,hq,Matrix.mul_assoc,rotation,
      Matrix.mul_add,Matrix.mul_smul]
  rw [eq,Matrix.mul_assoc,rotation_inv nz qq pp qt pt tp,Matrix.mul_one]

omit [StarRing D] in
theorem rotation_commutes (p : P*Y = -(Z*P)) (r : Q*X = -(Y*Q))
    (t : T*X = 0) (z : Z*T = 0) :
    rotation q P Q * X = Z * rotation q P Q := by
  rw [rotation,Matrix.add_mul,Matrix.mul_add,t,z,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_assoc,r,Matrix.mul_neg,← Matrix.mul_assoc,p,Matrix.neg_mul,neg_neg,Matrix.mul_assoc]

end
end ACSP.Cayley.Double.Corner
