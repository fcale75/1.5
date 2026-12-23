import ACSP.HurwitzRetwist
import ACSP.HurwitzGeometricRanks
import ACSP.HurwitzTestPlainThree
import ACSP.HurwitzTestSquareThree
import ACSP.HurwitzTestPlainFive
import ACSP.HurwitzTestSquareFive

/-! # Vanishing for the two other twists of the even functions

Each case uses six words and a left inverse for the fixed-vector
equations. There are no row, rank or fixed-vector hypotheses.
-/
namespace ACSP.Hurwitz.Machine
open Words Presentation BinaryMinor

open Module groupCohomology
noncomputable section
variable {V : Rep.{0} F H} {n : ℕ} (b : Basis (Fin n) F V)

theorem other_ranks (p : ℕ) (hp : p = 3 ∨ p = 5) (square : Bool)
    (size : count p = n) (h : OtherFormula b p square) :
    (matrix V b).rank = n ∧ finrank F (H1 V) = 0 ∧
    ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0 := by
  have a := other_action b p hp square size h
  subst n
  rcases hp with rfl|rfl <;> cases square
  · have f := no_fixed b fixedPlainThree a
    have m := matching b _ a rowsPlainThree testedPlainThree
    have e := vanishing_of_rows V b rowsPlainThree pivotsPlainThree (by decide +kernel)
      independentPlainThree m f
    exact ⟨e.1,e.2,f⟩
  · have f := no_fixed b fixedSquareThree a
    have m := matching b _ a rowsSquareThree testedSquareThree
    have e := vanishing_of_rows V b rowsSquareThree pivotsSquareThree (by decide +kernel)
      independentSquareThree m f
    exact ⟨e.1,e.2,f⟩
  · have f := no_fixed b fixedPlainFive a
    have m := matching b _ a rowsPlainFive testedPlainFive
    have e := vanishing_of_rows V b rowsPlainFive pivotsPlainFive (by decide +kernel)
      independentPlainFive m f
    exact ⟨e.1,e.2,f⟩
  · have f := no_fixed b fixedSquareFive a
    have m := matching b _ a rowsSquareFive testedSquareFive
    have e := vanishing_of_rows V b rowsSquareFive pivotsSquareFive (by decide +kernel)
      independentSquareFive m f
    exact ⟨e.1,e.2,f⟩

end
end ACSP.Hurwitz.Machine

namespace ACSP.Hurwitz.BaseField
open Words Machine Presentation BinaryMinor Module groupCohomology
noncomputable section

variable {k : Type} [Field k] [Algebra F k] {V : Rep.{0} k H}
    [Module F V] [IsScalarTower F k V] {d r : ℕ}
    (c : Basis (Fin r) F k) (b : Basis (Fin d) k V)

theorem other (p : ℕ) (hp : p = 3 ∨ p = 5) (square : Bool)
    (size : count p = d*r) (deg : Formula.degree p = r)
    (h : OtherFormula (expanded c b) p square) :
    (matrix V b).rank = d ∧ finrank k (H1 V) = 0 ∧
    ∀ x : V, V.ρ A x = x → V.ρ B x = x → x = 0 := by
  obtain ⟨eq,_,free⟩ := other_ranks (expanded c b) p hp square size h
  rw [coefficient_rank,Nat.mul_comm d r] at eq
  have pos : 0 < r := by rw [← deg]; rcases hp with rfl|rfl <;> decide
  have m := Nat.eq_of_mul_eq_mul_left pos eq
  have e := rank_formula V b free
  rw [Fintype.card_fin,m] at e
  exact ⟨m,by omega,free⟩

end
end ACSP.Hurwitz.BaseField

namespace ACSP.Hurwitz.Extension
open Words Presentation Module groupCohomology
noncomputable section

variable {k K : Type} [Field k] [Field K] [Algebra k K]
    {V : Rep.{0} k H} {W : Rep.{0} K H} {n : ℕ}
    (b : Basis (Fin n) k V) (c : Basis (Fin n) K W)

open Machine BinaryMinor BaseField
variable [Algebra F k] [Module F V] [IsScalarTower F k V]
    {r : ℕ} (u : Basis (Fin r) F k)

theorem other_extension (p : ℕ) (hp : p = 3 ∨ p = 5) (square : Bool)
    (size : count p = n*r) (deg : Formula.degree p = r)
    (formula : OtherFormula (expanded u b) p square) (h : Compatible b c) :
    (matrix W c).rank = n ∧ finrank K (H1 W) = 0 ∧
    ∀ x : W, W.ρ A x = x → W.ρ B x = x → x = 0 := by
  obtain ⟨m,d,f⟩ := BaseField.other u b p hp square size deg formula
  rw [rank b c h,h1 b c h f]
  exact ⟨m,d,extended_free b c h f⟩

end
end ACSP.Hurwitz.Extension
