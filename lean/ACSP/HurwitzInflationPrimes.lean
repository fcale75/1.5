import ACSP.HurwitzOuterInflation

/-! # Inflation at levels three and five without strong approximation -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

variable {K : Type} [Field K] [CharP K 2]

theorem inflation_three (cover : HoroballCover) (count : OrderFormula (ZMod 3))
    (C : CentralQuotient (ZMod 3) G) (W : Formulas (ZMod 3) K) :
    InjectiveTwo (simpleAction C W) (words3 C) := by
  apply outer_inflation C W count _ outer_three
    (outer_commutes _ pureThree (Or.inr rfl)) (outer_commutes _ pureThree (Or.inl rfl))
    (liftWords cover)
  intro g
  rw [words3,Splitting.onWords,MonoidHom.comp_apply,recover_linear]
  rfl

theorem inflation_five (cover : HoroballCover) (count : OrderFormula (ZMod 5))
    (C : CentralQuotient (ZMod 5) G) (W : Formulas (ZMod 5) K) :
    InjectiveTwo (simpleAction C W) (words5 C) := by
  apply outer_inflation C W count _ outer_five
    (outer_commutes _ pureFive (Or.inr rfl)) (outer_commutes _ pureFive (Or.inl rfl))
    (liftWords cover)
  intro g
  rw [words5,Splitting.onWords,MonoidHom.comp_apply,recover_linear]
  rfl

end
end ACSP.Hurwitz.Arithmetic
