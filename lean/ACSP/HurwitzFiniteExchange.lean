import ACSP.HurwitzLocalFourierValues

/-! # The full Fourier matrix from the finite covariance identity -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]

variable (D : Formulas F k) (odd : Odd (Fintype.card F)) (two : (2:F) ≠ 0)
local notation "J" => Sp.swap (Fin 3) (1:F)

omit [Fintype F] in
theorem swap_pair (u v : Space F) :
    Sp.act J (Sum.elim u v) = Sum.elim (-v) u := by
  simp [Sp.act,swap_matrix one_ne_zero,fromBlocks_mulVec,neg_mulVec]

include odd two

theorem swap_delta (x : Space F) :
    D.Ω J (delta F k) x = 1 := by
  classical
  have fix : translateBy D (Sum.elim x 0) (delta F k) = delta F k := by
    funext y
    rw [translate_pair]
    by_cases h : y = 0 <;> simp [h,delta,phaseAt,D.at_zero]
  have e := finite_covariance D two J (Sum.elim x 0) (delta F k)
  rw [fix,swap_pair,neg_zero] at e
  have t := congrFun e x
  rw [translate_pair,sub_self,D.origin odd two _ _ delta_even,delta_zero] at t
  simpa [phaseAt,D.at_zero] using t

theorem swap_mass [DecidableEq F] (y x : Space F) :
    D.Ω J (massAt y) x = (D.ψ (-(x ⬝ᵥ y)) : k) := by
  classical
  have shift : translateBy D (Sum.elim 0 y) (delta F k) = massAt y := by
    funext z
    rw [translate_pair]
    simp [phaseAt,D.at_zero,delta,sub_eq_zero,massAt]
  rw [← shift,finite_covariance D two J _ _,swap_pair,translate_pair,sub_zero,
    swap_delta D odd two,phaseAt,dotProduct_zero,zero_div,sub_zero,neg_dotProduct,
    dotProduct_comm,mul_one]

theorem swap_formula (f : Functions F k) (x : Space F) :
    D.Ω J f x = ∑ y, (D.ψ (-(x ⬝ᵥ y)) : k) * f y := by
  classical
  have e : f = ∑ y : Space F, f y • massAt y := by
    funext t
    simp [Finset.sum_apply,massAt,mul_ite]
  conv_lhs => rw [e,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,swap_mass D odd two,mul_comm]

end
end ACSP.Hurwitz.FiniteModel
