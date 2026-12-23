import ACSP.HurwitzQuotientSigns

/-! # The two arithmetic levels without choices of quotient or Weil action -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)

open FiniteModel Sp groupCohomology

theorem delta_kernel_independent {L : Type} [Field L] [CharP L 2]
    (w : L) (hw : w^2+w+1 = 0) :
    (deltaTwo z root).ker = (deltaTwo w hw).ker := by
  ext g
  obtain ⟨x,rfl⟩ := word_surjective g
  exact (determinant_kernel z root x).trans (determinant_kernel w hw x).symm

abbrev BinaryClosure := AlgebraicClosure (ZMod 2)

def omegaThree : Formulas (ZMod 3) BinaryClosure := Construction.atPrimeThree _
def omegaFive : Formulas (ZMod 5) BinaryClosure := Construction.atPrimeFive _

def gammaThree : Subgroup Projective :=
  actualLevel (omegaThree.ψ 1 : BinaryClosure) (third_root omegaThree) (projective3 quotientThree)

def gammaFive : Subgroup Projective :=
  actualLevel (omegaThree.ψ 1 : BinaryClosure) (third_root omegaThree) (projective5 quotientFive)

theorem rank_bounds (cover : HoroballCover) :
    28 ≤ binaryRank gammaThree ∧ 126 ≤ binaryRank gammaFive :=
  ⟨arithmetic_lower_three _ (third_root omegaThree) cover quotientThree omegaThree,
   arithmetic_lower_five _ (third_root omegaThree) cover quotientFive omegaFive⟩

theorem rank_bound_five (cover : HoroballCover)
    (multiplier : Subsingleton (H2 (Rep.trivial BinaryClosure
      (GroupSp (Fin 3) (ZMod 5)) BinaryClosure))) :
    128 ≤ binaryRank gammaFive :=
  arithmetic_stronger_five _ (third_root omegaThree) cover quotientFive omegaFive multiplier

end
end ACSP.Hurwitz.Arithmetic
