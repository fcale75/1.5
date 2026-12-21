import ACSP.OddSplitRestriction
import ACSP.OddPointDetection

/-! # Partial inversion exchanges the two opposite translates of a projection -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k G : Type} [Field k] [AddCommGroup G]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsCommMonObj X]
    [IsProper X.hom] [IsReduced X.left] [IsAlgClosed k]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (e : AddMonoid.End G) (d s : X ⟶ X)
    (idem : ∀ z, e (e z) = e z)
    (proj : ∀ z, u (.ofAdd z) ≫ d = u (.ofAdd (z - e z)))
    (act : ∀ z, u (.ofAdd z) ≫ s = u (.ofAdd (z - (e z + e z))))
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
set_option maxHeartbeats 1000000

include idem proj act in
theorem reflect_projection (x : G) (fix : e x = x) :
    (d * (toBase X ≫ u (.ofAdd x))) ≫ s = d * (toBase X ≫ u (.ofAdd x))⁻¹ := by
  have neg : toBase X ≫ u (.ofAdd (-x)) = (toBase X ≫ u (.ofAdd x))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← comp_mul,← map_mul,← ofAdd_add,neg_add_cancel,ofAdd_zero,map_one,comp_one]
  rw [← neg]
  ext1
  apply detect u
  intro z
  have h : u (.ofAdd z) ≫ toBase X = 𝟙 pt := (comp_toBase _).trans (by ext1; rfl)
  rw [← Category.assoc,comp_mul,proj,← Category.assoc,h,Category.id_comp,← map_mul,
    ← ofAdd_add,act,comp_mul,proj,← Category.assoc,h,Category.id_comp,← map_mul,
    ← ofAdd_add,map_add e,map_sub e,idem,fix,sub_self,zero_add]
  apply congrArg u
  apply congrArg Multiplicative.ofAdd
  abel

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
