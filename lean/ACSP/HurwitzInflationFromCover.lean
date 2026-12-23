import ACSP.HurwitzOrderFormula

/-! # Inflation at the two primes from the horoball cover alone -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

variable {K : Type} [Field K] [CharP K 2]

theorem injective_three (cover : HoroballCover)
    (C : CentralQuotient (ZMod 3) G) (W : Formulas (ZMod 3) K) :
    InjectiveTwo (simpleAction C W) (words3 C) :=
  inflation_three cover SymplecticCount.relative_order C W

theorem injective_five (cover : HoroballCover)
    (C : CentralQuotient (ZMod 5) G) (W : Formulas (ZMod 5) K) :
    InjectiveTwo (simpleAction C W) (words5 C) :=
  inflation_five cover SymplecticCount.relative_order C W

end
end ACSP.Hurwitz.Arithmetic
