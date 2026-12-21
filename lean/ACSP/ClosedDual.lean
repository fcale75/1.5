import ACSP.PicardPointValue
import ACSP.FactorClosedPoints
import ACSP.HamiltonRelativePicard

/-! # Constructing the polarization morphism into the dual variety

Classify the family of translates minus the original bundle in the
Picard scheme. Its geometric points lie in the given closed dual, so
the entire morphism factors through the dual since X is reduced. -/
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

/-- The closed dual in the Picard scheme, with its prescribed classes on points. -/
def closedDual (E : A → X.left.Modules) : Prop :=
  ∃ j : Y ⟶ products.universal.parameter, IsClosedImmersion j.left ∧ ∀ y : V, Nonempty
    ((Scheme.Modules.pullback (prod.lift (𝟙 X) (toBase X ≫ v (.ofAdd y) ≫ j)).left).obj
      products.universal.bundle ≅ E (embed y))

variable {v embed products}

omit [GrpObj X] in
theorem closedDual.inclusion (j : closedDual v embed products E) :
    dualInPicard v embed products E := by
  obtain ⟨i,_,h⟩ := j
  exact ⟨i,h⟩

variable {invC : A →+ A} {δ : A → (U →+ V)}
    (reps : PicardRepresentatives u E invC (fun a => embed.comp (δ a)))
    (onto : ∀ L : X.left.Modules, locallyFreeOne L → ∃ x, Nonempty (L ≅ E x))
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]
open PicardSystem

include reps onto in
theorem closedDual.associated (dual : closedDual v embed products E) (a : A) :
    ∃ φ : X ⟶ Y, ∀ z : U, u (.ofAdd z) ≫ φ = v (.ofAdd (δ a z)) := by
  obtain ⟨j,closed,hj⟩ := dual
  let P := reps.system onto
  let Q := products.double
  obtain ⟨f,hf,_⟩ := products.universal.universal P Q (translationFamily P Q a)
  have eq (z : U) : u (.ofAdd z) ≫ f = v (.ofAdd (δ a z)) ≫ j := by
    apply hf.value
    have e : P.pullClass P (rightTranslate (u (.ofAdd z))).left a =
        a + embed (δ a z) := (P.pull_iff P _ _ _).mpr (reps.translate a z)
    rw [translation_fibre,e,add_sub_cancel_left]
    exact hj (δ a z)
  obtain ⟨φ,hφ⟩ := factor_on_points f j (by
    intro x
    obtain ⟨z,rfl⟩ := u.surjective x
    exact ⟨_,eq z.toAdd⟩)
  refine ⟨φ,fun z => ?_⟩
  ext1
  apply (cancel_mono j.left).mp
  exact congrArg Over.Hom.left (show (u (.ofAdd z) ≫ φ) ≫ j = v (.ofAdd (δ a z)) ≫ j by
    rw [Category.assoc,hφ,eq])

end
end ACSP.Arithmetic.HamiltonSplit
