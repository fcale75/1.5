import ACSP.HurwitzArithmeticGenerators

/-!
# The cusp matrix laws

The second superdiagonal gives the central coordinate, and the
entry above the last diagonal entry gives the horizontal coordinate.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem D_mul (l m u v : Q) : D l m * D u v = D (l*u) (m*v) := by
  ext a b : 1
  fin_cases a <;> fin_cases b <;> simp [D,Matrix.mul_apply,Fin.sum_univ_succ]

theorem D_adj (l m : Q) : adj (D l m) = D (star l) (star m) := by
  ext a b : 1
  fin_cases a <;> fin_cases b <;>
    simp only [adj,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply] <;>
    simp [D,J]

theorem T_mul (b a c d : Q) : T b a * T c d = T (b+c) (a+d-star b*c) := by
  ext m n : 1
  fin_cases m <;> fin_cases n <;>
    simp [T,Matrix.mul_apply,Fin.sum_univ_succ,sub_eq_add_neg] <;> abel

theorem T_adj (b a : Q) : adj (T b a) = T (-b) (star a) := by
  ext m n : 1
  fin_cases m <;> fin_cases n <;>
    simp only [adj,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply] <;>
    simp [T,J]

theorem T_conj (b a l m : Q) (hl : l * star l = 1) (hm : m * star m = 1) :
    D l m * T b a * adj (D l m) = T (m*b*star l) (l*a*star l) := by
  rw [D_adj]
  ext u v : 1
  fin_cases u <;> fin_cases v <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_succ] <;> simp [D,T,hl,hm,mul_assoc]

theorem T_one : T 0 0 = 1 := by decide +kernel
theorem D_one : D 1 1 = 1 := by decide +kernel

theorem T_eq_D {a b l m : Q} (e : T b a = D l m) : b = 0 ∧ a = 0 :=
  ⟨congrArg (fun A : M => A 1 2) e,congrArg (fun A : M => A 0 2) e⟩

end
end ACSP.Hurwitz.Arithmetic
