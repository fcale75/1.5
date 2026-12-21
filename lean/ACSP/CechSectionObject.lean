import ACSP.FlasqueInjectives
import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# The objects representing sections on an open and on the whole space

This gives a single dimension-shifting argument for both of the Ext
groups used in Mathlib's definitions of sheaf cohomology.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
open CategoryTheory.Abelian Limits
variable {X : TopCat.{0}}

structure SectionObject (U : Opens X) where
  A : TopCat.Sheaf AddCommGrpCat.{0} X
  eval : ∀ F : TopCat.Sheaf AddCommGrpCat.{0} X, (A ⟶ F) ≃ F.obj.obj (.op U)
  natural : ∀ {F H : TopCat.Sheaf AddCommGrpCat.{0} X} (f : A ⟶ F) (g : F ⟶ H),
    eval H (f ≫ g) = g.hom.app (.op U) (eval F f)

def openObject (U : Opens X) : SectionObject U := by
  let J := Opens.grothendieckTopology X
  let adj := (Adjunction.whiskerRight (Opens X)ᵒᵖ AddCommGrpCat.adj).comp
    (sheafificationAdjunction J AddCommGrpCat.{0})
  exact {
    A := (presheafToSheaf J AddCommGrpCat.{0}).obj (yoneda.obj U ⋙ AddCommGrpCat.free)
    eval := fun F => (adj.homEquiv (yoneda.obj U) F).trans yonedaEquiv
    natural := by
      intro F H f g
      rfl }

def wholeObject (X : TopCat.{0}) : SectionObject (⊤ : Opens X) := by
  let J := Opens.grothendieckTopology X
  let adj := constantSheafAdj J AddCommGrpCat.{0} isTerminalTop
  let Z := AddCommGrpCat.of (ULift.{0} ℤ)
  exact {
    A := (constantSheaf J AddCommGrpCat.{0}).obj Z
    eval := fun F => (adj.homEquiv Z F).trans (AddCommGrpCat.uliftZMultiplesAddEquiv _).toEquiv
    natural := by
      intro F H f g
      rfl }

variable {U : Opens X} (P : SectionObject U) {S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{0} X)}

theorem SectionObject.lift (onto : Function.Surjective (S.g.hom.app (.op U))) (a : P.A ⟶ S.X₃) :
    ∃ b, b ≫ S.g = a := by
  obtain ⟨b,h⟩ := onto (P.eval S.X₃ a)
  refine ⟨(P.eval S.X₂).symm b,(P.eval S.X₃).injective ?_⟩
  rw [P.natural,Equiv.apply_symm_apply,h]

end
end ACSP.Inversion.ProjectivePair.Cech
