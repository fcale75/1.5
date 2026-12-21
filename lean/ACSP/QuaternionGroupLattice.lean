import ACSP.RegularMatrixGroup
import ACSP.RightQuaternionCoordinates

/-! # Transport from the isometry group to a given linear realization -/
namespace ACSP.Arithmetic.Principal
open Module Kernel Hermitian IntegralRows
open scoped Classical
noncomputable section
variable {F D W V T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [AddCommGroup W] [Module Dᵐᵒᵖ W] [Module F W] [IsScalarTower F Dᵐᵒᵖ W]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype T] [DecidableEq T] (H : RightForm D W)
    (dim : finrank F D = 4) (size : 3 ≤ finrank Dᵐᵒᵖ W)
    (G : Subgroup (V ≃ₗ[F] V))
    (reg : regularIdentification F (LinearGroup.action G) (definingAction H.left))

include dim size reg in
theorem quaternion_lattice (h : ∀ {I : Type} [Fintype I] [DecidableEq I]
    (c : W ≃+ (I → ℚ)), Nonempty (Ab (projection (latticeRepresentation H.left c)).ker ≃ₜ+ ZMod 2))
    (b : V ≃+ (T → ℚ)) :
    let C := (projection (LinearGroup.latticeRepresentation G b)).ker
    Nonempty (Ab C ≃ₜ+ ZMod 2) ∧ Finite (Ab C) := by
  intro C
  have : FiniteDimensional F D := FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional Dᵐᵒᵖ W := FiniteDimensional.of_finrank_pos (by omega)
  have : FiniteDimensional F W := Module.Finite.trans (R := F) (A := Dᵐᵒᵖ) W
  let c := rationalTower (finBasis F W)
  exact reg.order_two _ _ (LinearGroup.basisModel_defining G b)
    (basisModel_defining H.left c) (h c)

end
end ACSP.Arithmetic.Principal
