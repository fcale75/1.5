import ACSP.MatrixMotion

/-! # Polarized complex structures on the space of signature (2,1)

The Hermitian pairing is linear in the first argument. The alternating
form at a positive imaginary embedding is a positive multiple of the
negative imaginary part of the pairing.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I

theorem pair_add (x y z : V) : pair (x + y) z = pair x z + pair y z := by
  simp only [pair,Pi.add_apply,add_mul]
  abel

theorem pair_hermitian (x y : V) : conj (pair x y) = pair y x := by
  simp only [pair,map_add,map_mul,starRingEnd_self_apply]
  ring

theorem self_real (x : V) : pair x x = (form x : ℂ) := by
  obtain ⟨r,h⟩ := Complex.conj_eq_iff_real.mp (pair_hermitian x x)
  unfold form
  rw [h,Complex.ofReal_re]

theorem self_height (v : Line) : pair v.val v.val = -(height v : ℂ) := by
  rw [self_real,height,Complex.ofReal_neg,neg_neg]

/-- The complex structure has negative imaginary eigenvalue on the line. -/
def operator (v : Line) (x : V) :=
  ι • (x + (2 * pair x v.val / (height v : ℂ)) • v.val)

theorem operator_linear (v : Line) : IsLinearMap ℂ (operator v) := by
  constructor
  · intro x y
    rw [operator,operator,operator,pair_add,mul_add,add_div,add_smul,
      add_add_add_comm x y,smul_add]
  intro c x
  rw [operator,operator,pair_smul,mul_left_comm,mul_div_assoc,
    mul_smul,← smul_add,smul_comm]

theorem operator_square (v : Line) (x : V) : operator v (operator v x) = -x := by
  have ne : (height v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (height_pos v).ne'
  let c := 2 * pair x v.val / (height v : ℂ)
  have e : pair (operator v x) v.val = -(ι * pair x v.val) := by
    rw [operator,pair_smul,pair_add,pair_smul,self_height]
    field_simp
    ring
  rw [operator,e,operator]
  have eq : 2 * -(ι * pair x v.val) / (height v : ℂ) = -(ι*c) := by unfold c; ring
  rw [eq,neg_smul,mul_smul,← sub_eq_add_neg,← smul_sub,add_sub_cancel_right,smul_smul,
    Complex.I_mul_I,neg_one_smul]

theorem operator_pair (v : Line) (x y : V) :
    pair (operator v x) y = ι * (pair x y + 2 * pair x v.val * pair v.val y / (height v : ℂ)) := by
  rw [operator,pair_smul,pair_add,pair_smul]
  ring

theorem operator_skew (v : Line) (x y : V) :
    pair (operator v x) y = -pair x (operator v y) := by
  rw [← pair_hermitian (operator v y),operator_pair,operator_pair,map_mul,Complex.conj_I,
    map_add,map_div₀,map_mul,map_mul,map_ofNat,pair_hermitian,pair_hermitian,pair_hermitian,
    Complex.conj_ofReal]
  ring

theorem operator_positive (v : Line) {x : V} (ne : x ≠ 0) :
    0 < (pair (operator v x) x).im := by
  rw [operator_pair,← pair_hermitian x v.val,mul_assoc (2:ℂ),Complex.mul_conj,
    Complex.I_mul_im,Complex.add_re]
  have h : 2 * (Complex.normSq (pair x v.val) : ℂ) / (height v : ℂ) =
      ((2 * Complex.normSq (pair x v.val) / height v : ℝ) : ℂ) := by push_cast; rfl
  rw [h,Complex.ofReal_re]
  exact positive v ne

structure Polarizing (J : V → V) : Prop where
  linear : IsLinearMap ℂ J
  square : ∀ x, J (J x) = -x
  skew : ∀ x y, pair (J x) y = -pair x (J y)
  positive : ∀ x, x ≠ 0 → 0 < (pair (J x) x).im

abbrev Structures := {J : V → V // Polarizing J}

def structureAt (v : Line) : Structures :=
  ⟨operator v, operator_linear v, operator_square v, operator_skew v, fun _ => operator_positive v⟩

end
end ACSP.Picard.NegativeLines
