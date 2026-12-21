import ACSP.PullGenerator

/-! # Theta lifts over the second projection

A lift of an automorphism over X induces an endomorphism of the
direct image on X. Its action on nonvanishing loci is the inverse
image by that automorphism. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {L : Y.Modules} {t : Y ⟶ Y}
    (α : L ⟶ (Scheme.Modules.pushforward t).obj L)
    {U V : Y.Opens}

variable {π : Y ⟶ X} (over : t ≫ π = π)

def liftOnImage (α : L ⟶ (Scheme.Modules.pushforward t).obj L) (over : t ≫ π = π) :
    (Scheme.Modules.pushforward π).obj L ⟶ (Scheme.Modules.pushforward π).obj L :=
  (Scheme.Modules.pushforward π).map α ≫
    (Scheme.Modules.pushforwardComp t π).hom.app L ≫
      (Scheme.Modules.pushforwardCongr over).hom.app L

theorem preimage_over (over : t ≫ π = π) (W : X.Opens) :
    π ⁻¹ᵁ W = t ⁻¹ᵁ (π ⁻¹ᵁ W) := by
  ext z
  change π z ∈ W ↔ π (t z) ∈ W
  rw [← Scheme.Hom.comp_apply,over]

theorem liftOnImage_section (W : X.Opens) (u : Γ(L,π ⁻¹ᵁ W)) :
    (liftOnImage α over).app W u = pullSection α (preimage_over over W).le u := rfl

theorem liftOnImage_generates [IsIso t] [IsIso α] (W : X.Opens)
    (u : Γ(L,π ⁻¹ᵁ W)) (y : Y) :
    GeneratesNear L y (U := π ⁻¹ᵁ W) ((liftOnImage α over).app W u) ↔
      GeneratesNear L (t y) u :=
  pull_generates_near α (preimage_over over W) u y

end
end ACSP.Inversion.ProjectivePair.Cech
