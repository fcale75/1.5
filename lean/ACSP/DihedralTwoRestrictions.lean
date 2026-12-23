import ACSP.DihedralFaceLine

/-! # Two bundles identified along a divisor restrict compatibly to a subscheme -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
set_option maxHeartbeats 1800000
namespace SectionDivisor
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {j : Z ⟶ X} {g : X ⟶ Y}
    {h : Y ⟶ Z} {L P : X.Modules} {N : Z.Modules} {M : Y.Modules}

theorem factor_restrictions (e : h ≫ j = f)
    (i : (pullback j).obj L ≅ (pullback j).obj P)
    (a : (pullback f).obj L ≅ M) :
    ∃ (b : (pushforward j).obj ((pullback j).obj P) ⟶ (pushforward f).obj M)
      (u : (pullback f).obj P ≅ M),
      alongSection i ≫ b = alongSection a ∧
      LocalFrameMap.pull j P ≫ b = alongSection u := by
  let v := ((pullback h).mapIso i).symm ≪≫ compositePull L e ≪≫ a
  let b := (pushforward j).map (alongSection v) ≫ (combineImages j e).hom.app M
  refine ⟨b,compositeIso e (Iso.refl _) v,?_,?_⟩
  · have eq : compositeIso e i v = a := by
      apply Iso.ext
      simp [compositeIso,v]
    exact (composite_along e i v).trans (congrArg alongSection eq)
  rw [← composite_along,along_refl]

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech
