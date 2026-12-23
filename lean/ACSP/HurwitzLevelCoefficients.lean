import ACSP.HurwitzSummandDimensions

/-!
# Coefficients on the presentation from the finite action

Use the same vector space, composing with the projective reduction
and multiplying by the cubic character when required.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

namespace Reduction
variable (R : Reduction N G) (t : k)

variable {Y : Type} [AddCommGroup Y] [Module k Y] (α : G →* Y ≃ₗ[k] Y)

def coefficients (χ : H →* k) : Rep.{0} k H :=
  Rep.of (show Representation k H Y from
    { toFun := fun g => χ g • (α (R.p g)).toLinearMap
      map_one' := by
        rw [map_one,map_one,map_one,one_smul]
        rfl
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro y
        simp only [map_mul,Module.End.mul_apply,LinearMap.smul_apply,LinearEquiv.coe_coe,
          LinearEquiv.mul_apply,map_smul,mul_smul]
        exact smul_comm _ _ _ })

def plain : Model R (1 : k) α (R.coefficients α 1) where
  j := LinearEquiv.refl k Y
  act g y := by
    change (1 : k) • α (R.p g) y = (1 : k)^(cubic g).toAdd.val • α (R.p g) y
    rw [one_pow]

def twisted (root : t^2+t+1 = 0) :
    Model R t α (R.coefficients α (character t root)) where
  j := LinearEquiv.refl k Y
  act _ _ := rfl

omit [N.Normal] in
theorem coefficients_finite [FiniteDimensional k Y] (χ : H →* k) :
    FiniteDimensional k (R.coefficients α χ) :=
  (inferInstance : FiniteDimensional k Y)

theorem piece_finite [Finite G] :
    FiniteDimensional k (R.piece t) := by
  have := R.index
  have : FiniteDimensional k (Space k N) := level_finite N
  infer_instance

end Reduction

end
end ACSP.Hurwitz.LevelSpace
