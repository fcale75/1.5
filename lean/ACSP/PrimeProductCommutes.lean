import ACSP.PrimeReducedProduct
import ACSP.ProperGroupRigidity

/-! # Commutativity of proper integral group varieties by rigidity of inversion -/
namespace ACSP.Inversion.PrimeProduct
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory
open ACSP.TwoLines.FiniteKernel ProjectivePair.Cech LocalFrameMap
noncomputable section
variable {k : Type} [Field k] (X : Over (Spec (CommRingCat.of k))) [GrpObj X]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 2600000

theorem commutes (r : ℕ) [Fact r.Prime] [CharP k r] [IsAlgClosed k]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] : IsCommMonObj X := by
  let f := (𝟙 X)⁻¹
  have : IsMonHom f := by
    apply hom_of_points r
    intro a b
    have h := Rigidity.difference f a b
    have e : (1 : pt ⟶ X) ≫ f = 1 := by
      unfold f
      rw [GrpObj.comp_inv,Category.comp_id,inv_one]
    rw [e,div_one] at h
    exact div_eq_iff_eq_mul.mp h
  apply (isCommMonObj_iff_isMulCommutative _).mpr
  intro Z
  refine ⟨⟨fun a b => ?_⟩⟩
  have h := mul_comp a b f
  unfold f at h
  simp only [GrpObj.comp_inv,Category.comp_id] at h
  exact inv_injective (h.trans (mul_inv_rev b a).symm)

end
end ACSP.Inversion.PrimeProduct
