import ACSP.DivisionAbsoluteValue

/-! # The complete norm extending the absolute value on the center -/
namespace ACSP.Hermitian.QuaternionModel
noncomputable section

variable {K D : Type} [NormedField K] [DivisionRing D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D)
local notation "ι" => algebraMap K D
variable [CompleteSpace K] [CharZero K] [IsUltrametricDist K]

@[instance_reducible] def divisionNorm : NormedDivisionRing D :=
  { B.additiveNorm.toNormedAddCommGroup, (inferInstance : DivisionRing D) with
    dist_eq := B.additiveNorm.toNormedAddCommGroup.dist_eq
    norm_mul := B.absolute_mul }

theorem divisionUltra :
    let := B.divisionNorm
    IsUltrametricDist D := by
  let := B.divisionNorm
  exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm B.absolute_ultra

theorem divisionStar :
    let := B.divisionNorm
    NormedStarGroup D := by
  let := B.divisionNorm
  exact ⟨fun x => (B.absolute_star x).le⟩

@[instance_reducible] def divisionAlgebra :
    let := B.divisionNorm
    NormedAlgebra K D := by
  let := B.divisionNorm
  constructor
  intro x y
  rw [Algebra.smul_def,norm_mul]
  exact (congrArg (· * ‖y‖) (B.absolute_scalar x)).le

end
end ACSP.Hermitian.QuaternionModel
