import ACSP.HurwitzOrderCongruence

/-! # The projective level at an arbitrary integer

Intersect the cubic determinant kernel with the image of the
matrices congruent to one. For modulus greater than two there
is a unique such lift of each projective element in this image.
-/
namespace ACSP.Hurwitz.Arithmetic
open Matrix
noncomputable section
open Quaternion Words FiniteModel

def matrixLevel (m : ℕ) : Subgroup Linear where
  carrier := {g | Congruent m g}
  one_mem' := ⟨0,fun _ _ => order.zero_mem,by rw [mat_one,sub_self,smul_zero]⟩
  mul_mem' := by
    rintro g h ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    have t : Integral (x * mat h) := Integral.mul hx h.property.1
    refine ⟨x * mat h + y,fun i j => order.add_mem (t i j) (hy i j),?_⟩
    rw [mat_mul,smul_add,← smul_mul_assoc,← ex,← ey,sub_mul,one_mul]
    abel
  inv_mem' := by
    rintro g ⟨x,hx,ex⟩
    have t : Integral (x * mat g⁻¹) := Integral.mul hx (g⁻¹).property.1
    refine ⟨-(x * mat g⁻¹),fun i j => order.neg_mem (t i j),?_⟩
    rw [smul_neg,← smul_mul_assoc,← ex,sub_mul,one_mul,← mat_mul,mul_inv_cancel,
      mat_one,neg_sub]

def determinantKernel := (deltaTwo _ (third_root omegaThree)).ker

def gamma (m : ℕ) : Subgroup Projective :=
  determinantKernel ⊓ (matrixLevel m).map project

def liftedGamma (m : ℕ) : Subgroup Linear :=
  determinantKernel.comap project ⊓ matrixLevel m

theorem unique_sign {m : ℕ} (large : 2 < m) {g : Linear} (mem : g ∈ matrixLevel m) :
    mat g ≠ -1 := by
  intro e
  obtain ⟨a,ha,ea⟩ := mem
  have h : -(1 : Q) - 1 = m • a 0 0 := by
    rw [e] at ea
    have u := congrArg (fun b : M => b 0 0) ea
    simpa using u
  obtain ⟨x,y,z,w,hx⟩ := ha 0 0
  rw [← hx,← Nat.cast_smul_eq_nsmul ℚ] at h
  have t := congrArg (fun q : Q => q.re - q.imK) h
  have eq : (-2 : ℚ) = m * (x : ℚ) := by
    simp [coord] at t
    linarith
  have f : (-2 : ℤ) = m * x := by exact_mod_cast eq
  have d : (m : ℤ) ∣ (2 : ℤ) := by
    rw [← dvd_neg]
    exact ⟨x,f⟩
  exact (not_le_of_gt large) (Nat.le_of_dvd (by decide) (by exact_mod_cast d))

end
end ACSP.Hurwitz.Arithmetic
