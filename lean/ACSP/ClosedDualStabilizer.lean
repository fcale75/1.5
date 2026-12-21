import ACSP.TranslationStabilizer

/-! # The closed embedding of the dual detects the entire stabilizer -/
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

variable {v embed products}

variable {invC : A →+ A} {δ : A → (U →+ V)}
    (reps : PicardRepresentatives u E invC (fun a => embed.comp (δ a)))
    (onto : ∀ L : X.left.Modules, locallyFreeOne L → ∃ x, Nonempty (L ≅ E x))
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]
open PicardSystem

include reps onto in
theorem closedDual.stabilizer (dual : closedDual v embed products E)
    (a : A) (φ : X ⟶ Y) [IsMonHom φ]
    (action : ∀ z : U, u (.ofAdd z) ≫ φ = v (.ofAdd (δ a z))) :
    translationKernel (E a) φ := by
  obtain ⟨j,closed,hj⟩ := dual
  let P := reps.system onto
  apply translationKernel.of_classifies products.universal P products.double φ j a
  apply products.universal.translation
  intro x
  obtain ⟨z,rfl⟩ := u.surjective x
  have eq : P.pullClass P (rightTranslate (u z)).left a = a + embed (δ a z.toAdd) :=
    (P.pull_iff P _ _ _).mpr (reps.translate a z.toAdd)
  rw [eq,add_sub_cancel_left,show u z ≫ φ = _ from action z.toAdd]
  exact hj (δ a z.toAdd)

end
end ACSP.Arithmetic.HamiltonSplit
