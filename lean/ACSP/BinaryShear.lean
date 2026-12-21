import ACSP.AxisMatrices
import ACSP.ShearBasis

/-!
# From rank at least two to a nonsingular character on a line

Put the two nonzero diagonal coefficients on the last two pairs.
Conjugate the last pair by the shear interchanging coordinates
one and two in the upper right block. Its first projections then
span precisely the two directions seen by the frequency.

With X = (α β; γ δ), the limiting shear has last block
(-γ -α; -α β). The resulting trace is aβ − bγ. In particular
the diagonal entries of X play no role in the character.
-/
namespace ACSP.Sp.Line
open Matrix Shear Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
variable {P : Type*} [Field P]

abbrev Binary (P : Type*) := Matrix (Fin 2) (Fin 2) P

def flipAxes (P : Type*) [Field P] : Mat P := !![0,0,1;0,1,0;1,0,0]

theorem flip_unit : IsUnit (flipAxes P) := by
  have h : flipAxes P * flipAxes P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [flipAxes,Matrix.mul_apply,Fin.sum_univ_three]
  exact ⟨⟨_,_,h,h⟩,rfl⟩

theorem diagonalize_last [NeZero (2:P)] (M : Mat P) (sym : M.IsSymm) (high : 1 < M.rank) :
    ∃ (A : GL (Fin 3) P) (a b c : P), a ≠ 0 ∧ b ≠ 0 ∧ A.valᵀ * M * A.val = D c b a := by
  obtain ⟨U,a,b,c,unit,ha,hb,h⟩ := diagonalize M sym high
  refine ⟨(unit.mul flip_unit).unit,a,b,c,ha,hb,?_⟩
  change (U * flipAxes P)ᵀ * M * (U * flipAxes P) = _
  rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (flipAxes P)ᵀ,
    Matrix.mul_assoc (flipAxes P)ᵀ,h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,flipAxes,Matrix.mul_apply,Fin.sum_univ_three]

def crossing (P : Type*) [Field P] : Mat P := !![0,0,0;0,0,1;0,1,0]

theorem crossing_sym : (crossing P).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def binaryBlock (s : P) (X : Binary P) : Mat P :=
  !![0,0,0; 0,-s * X 1 0,-s * X 0 0; 0,-s * X 0 0,s * X 0 1]

theorem binary_sym (s : P) (X : Binary P) : (binaryBlock s X).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def dual (a b : P) : Binary P := !![0,-b;a,0]

theorem dual_regular {a b : P} (ha : a ≠ 0) (hb : b ≠ 0) :
    trace (dual a b) = 0 ∧ (dual a b).det ≠ 0 := by
  simp [dual,trace,Fin.sum_univ_two,Matrix.det_fin_two,ha,hb]

theorem binary_trace (a b c s : P) (X : Binary P) :
    trace (D c b a * binaryBlock s X) = s * trace (dual a b * X) := by
  simp [D,trace,Fin.sum_univ_three,dual,binaryBlock,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_two]
  ring

theorem trace_correction {q : P} (nq : q ≠ 0) {g : SL P} {X : Binary P}
    (h : g.val = 1 + q • X) : X 1 1 = -X 0 0 - q * X.det := by
  have e := g.property
  rw [h,Matrix.det_fin_two] at e
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at e
  norm_num at e
  rw [Matrix.det_fin_two]
  apply mul_left_cancel₀ nq
  linear_combination e

end
end ACSP.Sp.Line
