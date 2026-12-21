import ACSP.DeckGroupScheme

/-! # Translations for an étale homomorphism over an algebraically closed field -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory MonObj
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (f : Y ⟶ X) [IsMonHom f] [Etale f.left] [LocallyOfFiniteType X.hom]
    {G : Type} [Group G]

local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

def Translations.of_kernel (φ : G →* (pt ⟶ Y)) (ker : φ.range = (onPoints f).ker) :
    Translations f.left G := by
  let d (g : G) := (rightTranslate (φ g)).left
  have over (g : G) : d g ≫ f.left = f.left := by
    have hg : φ g ∈ (onPoints f).ker := ker ▸ (show φ g ∈ φ.range from ⟨g,rfl⟩)
    exact congrArg (fun u : Y ⟶ X => u.left) (translate_over f (φ g) hg)
  refine ⟨d,over,?_,?_,?_⟩
  · unfold d
    rw [map_one,translate_one]
    rfl
  · intro g h
    unfold d
    rw [map_mul,translate_mul]
    rfl
  · have tr (x y : S ⟶ Y.left) (hx : x ≫ f.left ≫ X.hom = 𝟙 S) (e : x ≫ f.left = y ≫ f.left) :
        ∃ g, x ≫ d g = y := by
      have hy := hx
      rw [← Category.assoc,e,Category.assoc,Over.w] at hy
      rw [Over.w] at hx
      let a : pt ⟶ Y := Over.homMk x hx
      let b : pt ⟶ Y := Over.homMk y hy
      obtain ⟨g,hg⟩ := translate_fiber f φ ker a b (by ext1; exact e)
      exact ⟨g,congrArg (fun u : pt ⟶ Y => u.left) hg⟩
    intro K _ _ x y h
    exact geometric_transitivity X.hom d over tr x y h

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
