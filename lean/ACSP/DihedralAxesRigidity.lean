import ACSP.ConstantOnAxes
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Rigidity over any algebraically closed field for a geometrically integral source -/
namespace ACSP.Inversion.ProjectivePair.Cech.Rigidity
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "s" => IsLocalRing.closedPoint k
set_option maxHeartbeats 1900000

open CategoryTheory.Limits
variable [GeometricallyIntegral X.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

set_option backward.isDefEq.respectTransparency false in
theorem geometric_axes [GrpObj X] (F : X ⨯ X ⟶ Z) (z : pt ⟶ Z)
    (left : prod.lift (1 : X ⟶ X) (𝟙 X) ≫ F = toBase X ≫ z)
    (right : prod.lift (𝟙 X) (1 : X ⟶ X) ≫ F = toBase X ≫ z) :
    F = toBase _ ≫ z := by
  have : IsProper (X ⊗ X).hom := by
    change IsProper (pullback.fst X.hom X.hom ≫ X.hom)
    infer_instance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : AlgebraicGeometry.IsReduced (X ⊗ X).left := by
    rw [Over.tensorObj_left]
    have : AlgebraicGeometry.IsIntegral (pullback X.hom X.hom) := inferInstance
    infer_instance
  let j : X ⊗ X ⟶ X ⨯ X := prod.lift (fst X X) (snd X X)
  let l : X ⨯ X ⟶ X ⊗ X := lift prod.fst prod.snd
  have e : l ≫ j = 𝟙 _ := by unfold j l; rw [prod.comp_lift,lift_fst,lift_snd,prod.lift_fst_snd]
  have functor (a b : pt ⟶ X) : lift a b ≫ j = prod.lift a b := by
    unfold j
    rw [prod.comp_lift,lift_fst,lift_snd]
  have base {Y : Over (Spec (CommRingCat.of k))} (x : pt ⟶ Y) :
      x ≫ toBase Y = 𝟙 pt := (comp_toBase x).trans (by ext1; rfl)
  have axis (b : pt ⟶ X) : lift 1 b ≫ j ≫ F = z := by
    rw [← Category.assoc,functor]
    have p := congrArg (fun g => b ≫ g) left
    simpa only [← Category.assoc,prod.comp_lift,comp_one,Category.comp_id,base,
      Category.id_comp] using p
  have eq : j ≫ F = toBase _ ≫ z := by
    apply ext_on_points isOpen_univ dense_univ
    intro x _
    let a := x ≫ fst X X
    let b := x ≫ snd X X
    have h : x = lift a b := by unfold a b; rw [← comp_lift,lift_fst_snd,Category.comp_id]
    rw [← Category.assoc x (toBase _),base,Category.id_comp,h]
    have p := congrArg (fun g => a ≫ g) (slice_constant (j ≫ F) 1 z axis b)
    change a ≫ lift (𝟙 X) (toBase X ≫ b) ≫ j ≫ F =
      a ≫ lift (𝟙 X) (toBase X ≫ 1) ≫ j ≫ F at p
    rw [← Category.assoc a,← Category.assoc a,comp_lift,comp_lift,Category.comp_id,
      ← Category.assoc a (toBase X) b,base,Category.id_comp,comp_one,comp_one] at p
    rw [p,← Category.assoc,functor]
    simpa only [← Category.assoc,prod.comp_lift,comp_one,Category.comp_id,base,
      Category.id_comp] using congrArg (fun g => a ≫ g) right
  have m := congrArg (fun g => l ≫ g) eq
  simpa only [← Category.assoc,e,Category.id_comp,comp_toBase] using m

end
end ACSP.Inversion.ProjectivePair.Cech.Rigidity
