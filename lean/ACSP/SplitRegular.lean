import ACSP.SimultaneousSwitch

/-!
# The resulting trace character

If s² = −Qα and a is the nonzero Fourier parameter, the columns
(s,1) and (−s,1) diagonalize the matrix of the character. The
two eigenvalues are as and −as.
-/
namespace ACSP.Balls
open Matrix ClassSet Sp.Line Module
noncomputable section
variable {F T k : Type} [Field F] [Field k] [Group T]

def characterMatrix (a d : F) : Matrix (Fin 2) (Fin 2) F := !![0,d*a;a,0]

def SplitRegular (C : Matrix (Fin 2) (Fin 2) F) : Prop :=
  C.trace = 0 ∧ ∃ l : F, l ≠ 0 ∧ l ≠ -l ∧ ∃ V : Matrix (Fin 2) (Fin 2) F,
    V.det ≠ 0 ∧ C * V = V * !![l,0;0,-l]

theorem regular_matrix (two : (2:F) ≠ 0) {a s : F} (na : a ≠ 0) (ns : s ≠ 0) :
    SplitRegular (characterMatrix a (s^2)) := by
  have ne := mul_ne_zero na ns
  refine ⟨by simp [characterMatrix,trace_fin_two],a*s,ne,?_,!![s,-s;1,1],?_,?_⟩
  · intro h
    exact mul_ne_zero two ne (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h)
  · simpa [det_fin_two,two_mul] using mul_ne_zero two ns
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [characterMatrix] <;> ring

theorem trace_formula (a d : F) (X : Matrix (Fin 2) (Fin 2) F) :
    (characterMatrix a d * X).trace = a * X 0 1 + d*a * X 1 0 := by
  simp [characterMatrix,trace_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_two,add_comm]

variable [TopologicalSpace T] {Δ : Subgroup T} (v : OddPlace T k Δ)
    {W Z : Submodule k (T → k)} {A : W →ₗ[k] T → k} {B : Z →ₗ[k] T → k}

def OddPlace.TraceCharacter (m : ℕ) (C : Matrix (Fin 2) (Fin 2) v.F) (z : T → k) :=
  ∀ X g, v.Level m X g → ∀ t, z (t*v.i g) = (v.ψ ((C * X.map v.red).trace) : k) * z t

theorem trace_character (e : Dual k W ≃ₗ[k] Z) {m : ℕ} {a d : v.F}
    (up : v.Upper m a A) (low : v.Lower m (d*a) B) :
    v.TraceCharacter m (characterMatrix a d) (product e A B) := by
  intro X g lev t
  rw [trace_formula,v.add,Units.val_mul]
  exact product_character e A B t (t*v.i g) _ _
    (fun y => congrFun (DFunLike.congr_fun (up X g lev) y) t)
    (fun y => congrFun (DFunLike.congr_fun (low X g lev) y) t)

end
end ACSP.Balls
