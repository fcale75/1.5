import ACSP.HurwitzInflationFromCover

/-! # The arithmetic ranks given the cover, multiplier and level comparison

The comparison says that a nonfixed vector of the level cohomology
is detected by an equivariant map to the trivial module or to one
of the two finite Weil representations.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open groupCohomology

abbrev canonicalThree := reduction3 _ (third_root omegaThree) quotientThree
abbrev canonicalFive := reduction5 _ (third_root omegaThree) quotientFive

def comparisonThree : Prop :=
  Coordinates quotientThree omegaThree (other omegaThree) (onLevel canonicalThree BinaryClosure)

def comparisonFive : Prop :=
  Coordinates quotientFive omegaFive (other omegaFive) (onLevel canonicalFive BinaryClosure)

theorem rank_three (cover : HoroballCover)
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 3)) BinaryClosure))) (coords : comparisonThree) :
    binaryRank gammaThree = 28 :=
  arithmetic_three _ (third_root omegaThree) cover quotientThree omegaThree multiplier
    (injective_three cover quotientThree omegaThree) coords

theorem rank_five (cover : HoroballCover)
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 5)) BinaryClosure))) (coords : comparisonFive) :
    binaryRank gammaFive = 128 :=
  arithmetic_five _ (third_root omegaThree) cover quotientFive omegaFive multiplier
    (injective_five cover quotientFive omegaFive) coords

end
end ACSP.Hurwitz.Arithmetic
