import ACSP.DihedralReadEntries

/-! # Every endomorphism of the power has entries in the endomorphism order of E -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
open scoped Matrix.Module
namespace CurvePower
variable {O I : Type} [Ring O] [Fintype I] [DecidableEq I]
    [IsAlgClosed k] (V : CurvePower k O I)
attribute [local instance] commutative

theorem hom_ext_axes (f g : V.X ⟶ V.X) [IsMonHom f] [IsMonHom g]
    (h : ∀ i j, CurveMap.axis V.p V.prod j ≫ f ≫ V.p i =
      CurveMap.axis V.p V.prod j ≫ g ≫ V.p i) : f = g := by
  apply proper_ext
  intro z
  apply Fan.IsLimit.hom_ext V.prod
  intro i
  change (z ≫ f) ≫ V.p i = (z ≫ g) ≫ V.p i
  rw [Category.assoc,Category.assoc,← V.product_axes z]
  change onPoints (f ≫ V.p i) (∏ j, (z ≫ V.p j) ≫ CurveMap.axis V.p V.prod j) =
    onPoints (g ≫ V.p i) (∏ j, (z ≫ V.p j) ≫ CurveMap.axis V.p V.prod j)
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  change ((z ≫ V.p j) ≫ _) ≫ (f ≫ V.p i) = ((z ≫ V.p j) ≫ _) ≫ (g ≫ V.p i)
  rw [Category.assoc,Category.assoc (z ≫ V.p j) _ (g ≫ V.p i),h]

theorem matrix_exists (full : ∀ f : V.E ⟶ V.E, IsMonHom f → ∃ b, V.endo b = f)
    (f : V.X ⟶ V.X) [IsMonHom f] : ∃ g, V.matrix g = f := by
  have := V.axis_hom
  choose g hg using fun i j => full (CurveMap.axis V.p V.prod j ≫ f ≫ V.p i) inferInstance
  have := V.matrix_hom
  refine ⟨Matrix.of g,V.hom_ext_axes _ _ ?_⟩
  intro i j
  rw [V.matrix_entry]
  exact hg i j

end CurvePower
end
end ACSP.Arithmetic.Dihedral
