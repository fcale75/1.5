import ACSP.AxisMatrices

/-!
# The shear and diagonal formulas on the even one-variable model
-/
namespace ACSP.Sp.ThreeVariables
open Matrix Hermitian.QuaternionModel Shear Slices Weil Axis
open scoped Matrix
noncomputable section
variable {P k : Type*} [Field P] [Field k] [TopologicalSpace P] [IsTopologicalRing P]
    [NeZero (2:P)] [LocallyCompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    {ψ : P → kˣ} {c : P} (M : ThreeVariables ψ c)
    (D : CharacterData ψ) (nc : c ≠ 0)
    {a : Line.SL P →* GroupSp (Fin 3) P} (ha : ActsOnPair 2 a)

theorem unary_at_zero (h : Schwartz k (P × P)) (one : h.val 0 = 1)
    (g : Line.SL P) (y : EvenSpace k P) (x : P) :
    (M.unary D nc ha g y).val x = (M.ω (a g) (sectionAt h y)).val (x,0) := by
  have eq (s) : (sectionAt h y).val (s,0) = y.val s := by rw [section_apply,one,mul_one]
  exact (M.same_slices D nc ha g _ 0 y eq (by rw [neg_zero]; exact eq) x).symm

theorem unary_upper (r : P) (y : EvenSpace k P) (x : P) :
    (M.unary D nc ha (Line.n r) y).val x = (ψ (r * (c * x^2)) : k) * y.val x := by
  obtain ⟨h,one⟩ := exists_test_one k (P × P)
  rw [M.unary_at_zero D nc ha h one,Line.n_eq ha,M.shear,section_apply,one,mul_one]
  have eq : trace (point c (column P (x,0)) * single 2 2 r) = r * (c * x^2) := by
    rw [trace_mul_comm,trace_single_mul]
    change r * (c*x*x) = _
    rw [mul_assoc c,pow_two]
  rw [eq]

theorem unary_diag (r : Pˣ) (y : EvenSpace k P) (x : P) :
    (M.unary D nc ha (Line.diag r) y).val x = y.val (r.val*x) := by
  obtain ⟨h,one⟩ := exists_test_one k (P × P)
  rw [M.unary_at_zero D nc ha h one,Line.diag_eq ha,M.change]
  have eq : (column P).symm ((gramMatrix ![1,1,r]).valᵀ *ᵥ column P (x,0)) = (r.val*x,0) := by
    apply (column P).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    fin_cases i <;> simp [gramMatrix,mulVec_diagonal] <;> rfl
  rw [eq,section_apply,one,mul_one]

end
end ACSP.Sp.ThreeVariables
