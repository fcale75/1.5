import ACSP.DihedralMatrixOrigin

/-! # Matrices on a power of a curve from its endomorphisms -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000

variable {k O I : Type} [Field k] [Ring O] [Fintype I] [DecidableEq I]
open scoped Matrix.Module
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

structure CurvePower (k O I : Type) [Field k] [Ring O] where
  E : Over (Spec (CommRingCat.of k))
  [grp : GrpObj E]
  [comm : IsCommMonObj E]
  [proper : IsProper E.hom]
  [integral : AlgebraicGeometry.IsIntegral E.left]
  [geom : GeometricallyIntegral E.hom]
  X : Over (Spec (CommRingCat.of k))
  [groupX : GrpObj X]
  [properX : IsProper X.hom]
  [integralX : AlgebraicGeometry.IsIntegral X.left]
  p : I → (X ⟶ E)
  [mon : ∀ i, IsMonHom (p i)]
  prod : IsLimit (Fan.mk (f := fun _ : I => E) X p)
  [action : Module O (Additive (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))]
  endo : O → (E ⟶ E)
  [hom : ∀ b, IsMonHom (endo b)]
  points : ∀ b (z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E),
    Additive.ofMul (z ≫ endo b) = b • Additive.ofMul z

namespace CurvePower
attribute [instance] grp comm proper integral geom groupX properX integralX mon action hom
variable (V : CurvePower k O I)

def coord (z : pt ⟶ V.X) (i : I) := Additive.ofMul (z ≫ V.p i)

omit [Fintype I] [DecidableEq I] in
theorem coord_injective : Function.Injective V.coord := by
  intro x y h
  apply Fan.IsLimit.hom_ext V.prod
  intro i
  exact Additive.ofMul.injective (congrFun h i)

def rowMap (v : I → O) : V.X ⟶ V.E :=
  ∏ i, V.p i ≫ V.endo (v i)

omit [DecidableEq I] in
theorem row_eval (v : I → O) (x : pt ⟶ V.X) :
    Additive.ofMul (x ≫ V.rowMap v) = ∑ i, v i • V.coord x i := by
  let t : (V.X ⟶ V.E) →* (pt ⟶ V.E) := {
    toFun := fun f => x ≫ f
    map_one' := comp_one x
    map_mul' := fun _ _ => comp_mul _ _ _ }
  change Additive.ofMul (t (∏ i, V.p i ≫ V.endo (v i))) = _
  rw [map_prod,ofMul_prod]
  apply Finset.sum_congr rfl
  intro i _
  change Additive.ofMul (x ≫ V.p i ≫ V.endo (v i)) = _
  rw [← Category.assoc,V.points]
  rfl

end CurvePower
end
end ACSP.Arithmetic.Dihedral
