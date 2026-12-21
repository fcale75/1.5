import ACSP.ScalarInvolution

/-!
# The alternating matrix of a quaternionic column

For a scalar matrix of determinant one the volume form gives
gᵗ K(gu) g = K(u). The coefficients of the three conjugate entries
of u are determinants with the indicated columns.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section

variable {F D : Type} [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {d : F}

def volume (g : Mat F) (i j k : Fin 3) := (g.submatrix id ![i,j,k]).det

theorem volume_one {g : Mat F} (det : g.det = 1) (i j k : Fin 3) :
    volume g i j k = volume (1 : Mat F) i j k := by
  unfold volume
  have h : g.submatrix id ![i,j,k] = g * (1 : Mat F).submatrix id ![i,j,k] := by
    simpa using Matrix.submatrix_mul g (1 : Mat F) id id ![i,j,k] Function.bijective_id
  rw [h,Matrix.det_mul,det,one_mul]

def over (D : Type) [Ring D] [Algebra F D] : Mat F →+* Mat D := (algebraMap F D).mapMatrix

local notation "ι" => over (F := F) D

omit [StarRing D] in
theorem left_entry (a : Mat F) (x : D) (i j : Fin 3) :
    (ι a) i j * x = a i j • x := (Algebra.smul_def _ _).symm

omit [StarRing D] in
theorem right_entry (a : Mat F) (x : D) (i j : Fin 3) :
    x * (ι a) i j = a i j • x := by
  rw [← left_entry]
  exact (Algebra.commutes _ _).symm

set_option maxHeartbeats 3200000 in
include B in
theorem volume_entry (g : Mat F) (u : Col D) (i j : Fin 3) :
    ((ι gᵀ) * skew (1:F) ((ι g) *ᵥ u) * (ι g)) i j =
      volume g i j 0 • star (u 0) + volume g i j 1 • star (u 1) +
      volume g i j 2 • star (u 2) := by
  simp only [Matrix.mul_apply,Fin.sum_univ_three,right_entry,left_entry]
  simp [volume,Matrix.det_fin_three,skew,mulVec,dotProduct,Fin.sum_univ_three,
    left_entry,star_scale B]
  module

include B in
theorem volume_form {g : Mat F} (det : g.det = 1) (u : Col D) :
    ι gᵀ * skew (1:F) ((ι g) *ᵥ u) * ι g = skew (1:F) u := by
  ext i j
  rw [volume_entry B,volume_one det,volume_one det,volume_one det,← volume_entry B]
  simp

include B in
theorem transpose_over (g : Mat F) : (ι g)ᴴ = ι gᵀ := by
  ext i j
  exact B.star_scalar (g j i)

theorem gram_skew (d : F) (u : Col D) :
    gram (D := D) d * skew d u = d • skew (1:F) u := by
  ext i j
  rw [gram_mul,Matrix.smul_apply]
  fin_cases i <;> fin_cases j <;> simp [skew]

omit [StarRing D] in
theorem cancel_gram {A W : Mat D} (nd : d ≠ 0)
    (e : gram (D := D) d * A = gram (D := D) d * W) : A = W := by
  ext i j
  have h := congrFun (congrFun e i) j
  rw [gram_mul,gram_mul] at h
  have nz : ![(1:F),1,d] i ≠ 0 := by fin_cases i <;> simp [nd]
  simpa only [inv_smul_smul₀ nz] using congrArg (fun z : D => (![(1:F),1,d] i)⁻¹ • z) h

local notation "H" => gram (D := D) d

include B in
theorem skew_conjugate (nd : d ≠ 0) {g : Mat F} (det : g.det = 1)
    {a : (Mat D)ˣ} (rep : a.val = ι g) (hg : a.valᴴ * H * a.val = H) (u : Col D) :
    conjugate a (skew d u) = skew d (a.val *ᵥ u) := by
  have vol : a.valᴴ * skew (1:F) (a.val *ᵥ u) * a.val = skew (1:F) u := by
    rw [rep,transpose_over B,volume_form B det]
  have h : a.valᴴ * (H * conjugate a (skew d u)) * a.val =
      a.valᴴ * (H * skew d (a.val *ᵥ u)) * a.val := by
    rw [conjugate,← Matrix.mul_assoc a.valᴴ H,← Matrix.mul_assoc _ _ a.inv,
      ← Matrix.mul_assoc _ a.val (skew d u),hg,Matrix.mul_assoc _ a.inv,
      a.inv_val,Matrix.mul_one,gram_skew,gram_skew,
      Matrix.mul_smul,Matrix.smul_mul,vol]
  apply cancel_gram nd
  have eq := congrArg (fun z : Mat D => a.invᴴ * z * a.inv) h
  simp only [← Matrix.mul_assoc,← conjTranspose_mul,a.val_inv,conjTranspose_one,
    Matrix.one_mul] at eq
  simpa only [Matrix.mul_assoc,a.val_inv,Matrix.mul_one] using eq

end
end ACSP.Cayley.Double
