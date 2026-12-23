import ACSP.InvariantAffineCharts
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-! # Products of affine schemes over an affine base -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj

noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X P T U : Over (Spec (CommRingCat.of k))}

open CategoryTheory.Over.ConstructProducts

theorem affine_over {J : Type} {S : Scheme.{0}} [IsAffine S]
    (F : J → Over S) (h : ∀ j, IsAffine (F j).left)
    (c : Fan F) (lim : IsLimit c) : IsAffine c.pt.left := by
  let D := Discrete.functor F
  have : ∀ i, IsAffine ((widePullbackDiagramOfDiagramOver S D).obj i) := by
    rintro (_|i)
    · exact inferInstanceAs (IsAffine S)
    exact h i
  exact Scheme.isAffine_of_isLimit _
    (IsLimit.ofRightAdjoint (conesEquiv S D).toAdjunction lim)

abbrev chart (X : Over (Spec (CommRingCat.of k))) (V : X.left.Opens) :=
  Over.mk (V.ι ≫ X.hom)

def inc (X : Over (Spec (CommRingCat.of k))) (V : X.left.Opens) :
    chart X V ⟶ X := Over.homMk V.ι rfl

theorem inc_cancel (V : X.left.Opens) (f g : T ⟶ chart X V)
    (e : f ≫ inc X V = g ≫ inc X V) : f = g := by
  ext1
  exact (cancel_mono V.ι).mp (congrArg Over.Hom.left e)

theorem into_chart (V : X.left.Opens) (f : T ⟶ X) (m : ∀ x, f.left x ∈ V) :
    ∃ g : T ⟶ chart X V, g ≫ inc X V = f := by
  have sub : Set.range f.left ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact m x
  let l := IsOpenImmersion.lift V.ι f.left sub
  refine ⟨Over.homMk l ?_,?_⟩
  · change _ ≫ V.ι ≫ X.hom = T.hom
    unfold l
    rw [← Category.assoc,IsOpenImmersion.lift_fac,Over.w]
  ext1
  exact IsOpenImmersion.lift_fac ..

end
end ACSP.Polarization
