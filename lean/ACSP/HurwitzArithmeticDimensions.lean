import ACSP.HurwitzJointSurjections

/-! # Cohomology of the arithmetic intersection of the two kernels

The first two bounds use only the horoball cover and the indicated
Weil formulas, for a projective quotient with kernel the two signs.
The sharper bound at five also uses the linear multiplier theorem.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)
open Module groupCohomology FiniteModel LevelSpace
variable {G : Type} [Group G]
open Sp
open groupCohomology Inflation
variable (cover : HoroballCover)
    (C₃ : CentralQuotient (ZMod 3) G) (C₅ : CentralQuotient (ZMod 5) G)
    (D₃ : Formulas (ZMod 3) K) (D₅ : Formulas (ZMod 5) K)

include cover

include D₃ in
theorem arithmetic_lower_three :
    28 ≤ binaryRank (actualLevel z root (projective3 C₃)) := by
  rw [rank_actual z root cover]
  exact lower_three (reduction3 z root C₃) C₃ D₃ (reduction3_on z root C₃)

include D₅ in
theorem arithmetic_lower_five :
    126 ≤ binaryRank (actualLevel z root (projective5 C₅)) := by
  rw [rank_actual z root cover]
  exact lower_five (reduction5 z root C₅) C₅ D₅ (reduction5_on z root C₅)

variable [PerfectRing K 2]

include D₅ in
theorem arithmetic_stronger_five
    (multiplier : Subsingleton (H2 (Rep.trivial K (GroupSp (Fin 3) (ZMod 5)) K))) :
    128 ≤ binaryRank (actualLevel z root (projective5 C₅)) := by
  rw [rank_actual z root cover]
  exact stronger_five (reduction5 z root C₅) C₅ D₅ (reduction5_on z root C₅) multiplier

theorem arithmetic_three
    (multiplier : Subsingleton (H2 (Rep.trivial K (GroupSp (Fin 3) (ZMod 3)) K)))
    (inj : InjectiveTwo (simpleAction C₃ D₃) (words3 C₃))
    (coords : Coordinates C₃ D₃ (other D₃) (onLevel (reduction3 z root C₃) K)) :
    binaryRank (actualLevel z root (projective3 C₃)) = 28 := by
  rw [rank_actual z root cover]
  exact (dimensions_three (reduction3 z root C₃) C₃ D₃ (reduction3_on z root C₃)
    multiplier inj coords).1

theorem arithmetic_five
    (multiplier : Subsingleton (H2 (Rep.trivial K (GroupSp (Fin 3) (ZMod 5)) K)))
    (inj : InjectiveTwo (simpleAction C₅ D₅) (words5 C₅))
    (coords : Coordinates C₅ D₅ (other D₅) (onLevel (reduction5 z root C₅) K)) :
    binaryRank (actualLevel z root (projective5 C₅)) = 128 := by
  rw [rank_actual z root cover]
  exact (dimensions_five (reduction5 z root C₅) C₅ D₅ (reduction5_on z root C₅)
    multiplier inj coords).1

end
end ACSP.Hurwitz.Arithmetic
