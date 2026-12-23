import ACSP.HurwitzRankComparison

/-! # The arithmetic upper bounds from restriction to the local representation -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open LocalModel groupCohomology Picard Picard.Sim
variable {U : Type} [AddCommGroup U] [Module BinaryClosure U]

theorem rank_three_of_restriction (cover : HoroballCover)
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 3)) BinaryClosure)))
    (D : OddDivision.Parameters BinaryClosure 3)
    (σ : GroupSp (Fin 3) ℚ_[3] →* U ≃ₗ[BinaryClosure] U) (rank : RankBound D σ)
    (r : LevelSpace.Space BinaryClosure (level3 quotientThree) →ₗ[BinaryClosure] U)
    (h : Restriction quotientThree (onLevel canonicalThree BinaryClosure) σ r) :
    binaryRank gammaThree = 28 :=
  rank_three cover multiplier (rank_comparison D quotientThree _ σ
    classes_three omegaThree rank h)

theorem rank_five_of_restriction (cover : HoroballCover)
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 5)) BinaryClosure)))
    (D : OddDivision.Parameters BinaryClosure 5)
    (σ : GroupSp (Fin 3) ℚ_[5] →* U ≃ₗ[BinaryClosure] U) (rank : RankBound D σ)
    (r : LevelSpace.Space BinaryClosure (level5 quotientFive) →ₗ[BinaryClosure] U)
    (h : Restriction quotientFive (onLevel canonicalFive BinaryClosure) σ r) :
    binaryRank gammaFive = 128 :=
  rank_five cover multiplier (rank_comparison D quotientFive _ σ
    classes_five omegaFive rank h)

end
end ACSP.Hurwitz.Arithmetic
