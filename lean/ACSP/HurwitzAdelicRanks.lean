import ACSP.HurwitzAdelicComparison

/-! # The two ranks from the arithmetic model, inverted CSP and the local rank estimate -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
open Sp FiniteModel FiniteModel.Blocks Inflation
variable {G : Type} [Group G]

open Sp.Parameter LevelSpace Levels Kernel CentralRestriction ACSP.Hurwitz.Integral Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
variable {p : ℕ} [Fact p.Prime] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    {B : Type}
    [Group B] [TopologicalSpace B] [T2Space B] {L : LinearLift R C}


open ACSP.Arithmetic Detection
variable {S Y : Type} [Group S] [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [T2Space Y] [TotallyDisconnectedSpace Y] {ρ : S →* Y} {U : OpenSubgroup Y}
local notation "Λ" => ACSP.Arithmetic.lattice ρ U
local notation "Π" => ACSP.Arithmetic.p ρ U

open groupCohomology

theorem adelic_three (cover : HoroballCover)
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 3)) BinaryClosure)))
    (M : AdelicLevel (integralThree cover) ρ U B)
    (inv : InvertedCSP ρ M.place.incl.range U)
    (D : OddDivision.Parameters BinaryClosure 3) (rank : M.smallRank D) :
    binaryRank gammaThree = 28 :=
  rank_three cover multiplier
    (M.comparison inv (by decide) classes_three omegaThree D rank)

theorem adelic_five (cover : HoroballCover)
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 5)) BinaryClosure)))
    (M : AdelicLevel (integralFive cover) ρ U B)
    (inv : InvertedCSP ρ M.place.incl.range U)
    (D : OddDivision.Parameters BinaryClosure 5) (rank : M.smallRank D) :
    binaryRank gammaFive = 128 :=
  rank_five cover multiplier
    (M.comparison inv (by decide) classes_five omegaFive D rank)


end
end ACSP.Hurwitz.Arithmetic
