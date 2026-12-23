import ACSP.HurwitzIntegralOrder
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The arithmetic group and its projective quotient

Use the anti-diagonal form J. The inverse of an isometry is its
adjoint for J. The only scalar matrices identified with the identity
in the quotient are the two signs.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

abbrev M := Matrix (Fin 3) (Fin 3) Q

def J : M := !![0,0,1;0,1,0;1,0,0]
def adj (A : M) := J * A.conjTranspose * J

theorem J_sq : J*J = 1 := by decide +kernel
theorem J_star : J.conjTranspose = J := by decide +kernel

theorem adj_adj (A : M) : adj (adj A) = A := by
  simp only [adj,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,J_star]
  rw [← mul_assoc J J,J_sq,one_mul,mul_assoc A,J_sq,mul_one]

theorem adj_mul (A B : M) : adj (A*B) = adj B * adj A := by
  simp only [adj,Matrix.conjTranspose_mul,mul_assoc]
  rw [← mul_assoc J J,J_sq,one_mul]

def Integral (A : M) := ∀ m n, A m n ∈ order

theorem integral_one : Integral 1 := by
  intro m n
  rw [Matrix.one_apply]
  split
  · exact order.one_mem
  exact order.zero_mem

theorem Integral.mul {A B : M} (a : Integral A) (b : Integral B) : Integral (A*B) := by
  intro m n
  rw [Matrix.mul_apply]
  exact order.sum_mem (fun t _ => order.mul_mem (a m t) (b t n))

def integralTest (A : M) : Bool := decide (∀ m n, test (A m n) = true)

theorem integral_of_check (A : M) (h : integralTest A = true) : Integral A :=
  fun m n => integral_of_test ((of_decide_eq_true h : ∀ m n, test (A m n) = true) m n)

theorem Integral.adjoint {A : M} (a : Integral A) : Integral (adj A) := by
  have j' := integral_of_check J (by decide +kernel)
  have b : Integral A.conjTranspose := fun m n => conjugate_integral (a n m)
  exact (j'.mul b).mul j'

def lattice : Subgroup Mˣ where
  carrier := {u | Integral u.val ∧ adj u.val = (u⁻¹).val}
  one_mem' := ⟨integral_one,by change adj 1 = 1; rw [adj,Matrix.conjTranspose_one,mul_one,J_sq]⟩
  mul_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    refine ⟨ha.mul hb,?_⟩
    rw [Units.val_mul,adj_mul,ea,eb,mul_inv_rev,Units.val_mul]
  inv_mem' := by
    rintro a ⟨ha,ea⟩
    change Integral (a⁻¹).val ∧ adj (a⁻¹).val = (a⁻¹⁻¹).val
    rw [inv_inv,← ea,adj_adj]
    exact ⟨ha.adjoint,rfl⟩

abbrev Linear := ↥lattice
def mat (g : Linear) : M := g.val.val

theorem mat_one : mat 1 = 1 := rfl
theorem mat_mul (g h : Linear) : mat (g*h) = mat g * mat h := rfl
theorem mat_inv (g : Linear) : mat g⁻¹ = adj (mat g) := g.property.2.symm

theorem mat_inj : Function.Injective mat := fun _ _ h => Subtype.ext (Units.ext h)

theorem isometry (g : Linear) : (mat g).conjTranspose * J * mat g = J := by
  have e : adj (mat g) * mat g = 1 := by rw [← mat_inv,← mat_mul,inv_mul_cancel,mat_one]
  rw [adj] at e
  have h := congrArg (fun z => J*z) e
  simpa only [← mul_assoc,J_sq,one_mul,mul_one] using h

def signs : Subgroup Linear where
  carrier := {g | mat g = 1 ∨ mat g = -1}
  one_mem' := .inl rfl
  mul_mem' := by
    intro a b ha hb
    change mat (a*b) = 1 ∨ mat (a*b) = -1
    rcases ha with e | e <;> rcases hb with f | f <;> simp [mat_mul,e,f]
  inv_mem' := by
    intro a ha
    change mat a⁻¹ = 1 ∨ mat a⁻¹ = -1
    rcases ha with e | e <;> rw [mat_inv,e] <;> decide +kernel

scoped instance signs_normal : signs.Normal where
  conj_mem g hg a := by
    have e : Commute a g := by
      apply mat_inj
      rcases hg with b | b <;> simp [mat_mul,b]
    rwa [e.mul_inv_cancel]

abbrev Projective := Linear ⧸ signs
def project : Linear →* Projective := QuotientGroup.mk' signs

theorem project_eq_one (g : Linear) : project g = 1 ↔ mat g = 1 ∨ mat g = -1 :=
  QuotientGroup.eq_one_iff g

theorem project_eq (a b : Linear) : project a = project b ↔ mat b = mat a ∨ mat b = -mat a := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul,project_eq_one,mat_mul]
  have e : mat a * mat a⁻¹ = 1 := by rw [← mat_mul,mul_inv_cancel,mat_one]
  have f : mat a⁻¹ * mat a = 1 := by rw [← mat_mul,inv_mul_cancel,mat_one]
  constructor
  · rintro (h | h)
    · left
      simpa only [← mul_assoc,e,one_mul,mul_one] using congrArg (fun m => mat a * m) h
    · right
      simpa only [← mul_assoc,e,one_mul,mul_neg,mul_one] using congrArg (fun m => mat a * m) h
  · rintro (h | h)
    · exact .inl (by rw [h,f])
    exact .inr (by rw [h,mul_neg,f])

end
end ACSP.Hurwitz.Arithmetic
