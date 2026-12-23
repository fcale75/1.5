import ACSP.DihedralFunctions

/-! # Functoriality of H¹ of functions and vanishing for a constant map -/
namespace ACSP.Inversion.ProjectivePair.Cech.FirstPull
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain MonObj
noncomputable section
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

abbrev functionsSpace (X : Over (Spec (CommRingCat.of k))) :=
  space X.hom (functions X.left)

def pre (f : Y ⟶ X) : functionsSpace X →ₗ[k] functionsSpace Y :=
  induced (Over.w f) (functionsMap f.left)

theorem pre_id (w : functionsSpace X) : pre (𝟙 X) w = w := by
  change induced (Category.id_comp X.hom) (functionsMap (𝟙 X.left)) w = w
  rw [functions_id]
  exact induced_id w

theorem pre_comp (g : Z ⟶ Y) (f : Y ⟶ X) (w : functionsSpace X) :
    pre (g ≫ f) w = pre g (pre f w) := by
  unfold pre
  rw [← induced_comp (Over.w f) (Over.w g) (Over.w (g ≫ f)) rfl,functions_chain]

attribute [local instance] extFirst in
theorem point_zero (w : functionsSpace (pt)) : w = 0 := by
  let T := Spec (CommRingCat.of k)
  let M := functions T
  have : TopCat.Sheaf.IsFlasque ((additiveSheaf T).obj M) :=
    PointImage.flasque (𝟙 T) M
  apply (identify _ _).injective
  exact ((wholeObject T).acyclic ((additiveSheaf T).obj M) 0).elim _ _

theorem pre_one [GrpObj X] (w : functionsSpace X) : pre (1 : Y ⟶ X) w = 0 := by
  have e : toBase Y ≫ (1 : pt ⟶ X) = 1 := comp_one _
  rw [← e,pre_comp,point_zero (pre (1 : pt ⟶ X) w),map_zero]

end
end ACSP.Inversion.ProjectivePair.Cech.FirstPull
