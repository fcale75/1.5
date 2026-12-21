import ACSP.HamiltonKernelCharacters
import ACSP.PicardScalarShift
import ACSP.RepresentedPicardIndex

/-! # Polarization on the full kernel from the dual variety on geometric points -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech LocalFrameMap
noncomputable section
variable {k A U V : Type} [Field k] [AddCommGroup A] [AddCommGroup U] [AddCommGroup V]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {u : Multiplicative U ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    (v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    {E : A → X.left.Modules} (embed : V →+ A)
    (products : PicardProducts X)
attribute [local instance] PicardProducts.c
set_option maxHeartbeats 4500000

/-- On geometric points the inclusion of the dual in the Picard scheme
assigns the class embed y to the point labelled y. -/
def dualInPicard (E : A → X.left.Modules) : Prop :=
  ∃ j : Y ⟶ products.universal.parameter, ∀ y : V, Nonempty
    ((Scheme.Modules.pullback (prod.lift (𝟙 X) (toBase X ≫ v (.ofAdd y) ≫ j)).left).obj
      products.universal.bundle ≅ E (embed y))

variable {v embed products} {invC : A →+ A} {δ : A → (U →+ V)}
    (reps : PicardRepresentatives u E invC (fun a => embed.comp (δ a)))
    (onto : ∀ L : X.left.Modules, locallyFreeOne L → ∃ x, Nonempty (L ≅ E x))
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]
    (a : A) (φ : X ⟶ Y) [IsMonHom φ]
    (action : ∀ z : U, u (.ofAdd z) ≫ φ = v (.ofAdd (δ a z)))
    (dual : dualInPicard v embed products E)

namespace CechData
variable (G : CechData X (E a))

include action dual reps onto in
theorem relative_of_dual : G.relativePolarization φ := by
  obtain ⟨j,hj⟩ := dual
  let P := reps.system onto
  have fam := products.universal.translation P products.double a φ j
  have h : PicardSystem.Classifies products.universal.bundle P products.double
      (PicardSystem.translationFamily P products.double a) (φ ≫ j) := by
    apply fam
    intro x
    obtain ⟨z,rfl⟩ := u.surjective x
    have eq : P.pullClass P (rightTranslate (u z)).left a = a + embed (δ a z.toAdd) :=
      (P.pull_iff P _ _ _).mpr (reps.translate a z.toAdd)
    rw [eq,add_sub_cancel_left,show u z ≫ φ = _ from action z.toAdd]
    exact hj (δ a z.toAdd)
  exact @UniversalShift.of_translation k A products.C _ _ _ G.initialSpace
    (inferInstanceAs (GrpObj X)) Y _ φ (inferInstanceAs (IsMonHom φ)) G.line
      products.universal P products.double j a (Iso.refl _) h

end CechData
end
end ACSP.Arithmetic.HamiltonSplit
