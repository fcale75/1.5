import ACSP.DihedralDeterminePolar

/-! # Pullback of translation differences and their sum along a row -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Hermitian Hermitian.Form.UnitPair.Frame
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
variable {k : Type} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable {E X : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj X]
    {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (P : PicardSystem E.left A) (Q : PicardSystem X.left C)

theorem pull_change (f : X ⟶ E) [IsMonHom f] (z : pt ⟶ X) (a : A) :
    changeAt Q z (P.pullClass Q f.left a) =
      P.pullClass Q f.left (changeAt P (z ≫ f) a) := by
  rw [change_value,← P.pull_comp Q Q,← Over.comp_left,translate_natural,
    Over.comp_left,P.pull_comp P Q,change_value,map_sub]

end
end ACSP.Arithmetic.Dihedral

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
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (P : PicardSystem V.E.left A) (Q : PicardSystem V.X.left C) (a : A)
variable (S : PicardProducts V.E)

omit [DecidableEq I] in
include S in
theorem row_change (z : pt ⟶ V.X) (v : I → O) :
    changeAt P (z ≫ (V.row v).toMul) a =
      ∑ j, changeAt P ((z ≫ V.p j) ≫ V.endo (v j)) a := by
  let t : (V.X ⟶ V.E) →* (pt ⟶ V.E) := {
    toFun := fun f => z ≫ f
    map_one' := comp_one z
    map_mul' := fun _ _ => comp_mul _ _ _ }
  let d : Additive (pt ⟶ V.E) →+ A := AddMonoidHom.mk'
    (fun x => changeAt P x.toMul a) (fun x y => change_mul P S a x.toMul y.toMul)
  change d (Additive.ofMul (t (∏ j, V.p j ≫ V.endo (v j)))) = _
  rw [map_prod,ofMul_prod,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Category.assoc]
  rfl

end CurvePower
end
end ACSP.Arithmetic.Dihedral
