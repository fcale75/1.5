import ACSP.SnapperPullFamily

/-! # Two opposite translates simultaneously avoiding a finite set -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order MonObj
open Inversion.ProjectivePair Cech Cech.LocalFrameMap PicardSystem
noncomputable section
set_option maxHeartbeats 2400000
open scoped ENat
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k

theorem both_translates {I : Type} [Finite I] (x : I → X.left)
    (U : X.left.Opens) (mem : (1 : pt ⟶ X).left o ∈ U) :
    ∃ t : pt ⟶ X, ∀ i, x i ∈ (rightTranslate t).left ⁻¹ᵁ U ⊓
      (rightTranslate t⁻¹).left ⁻¹ᵁ U := by
  choose a hx using fun i => point_specializing (X := X) (x i)
  let V := fun b : pt ⟶ X => (leftShift b).left ⁻¹ᵁ U
  let W := fun b : pt ⟶ X => (inverseMap X) ⁻¹ᵁ V b
  have ne (b : pt ⟶ X) : (V b : Set X.left).Nonempty := by
    refine ⟨(b⁻¹).left o,?_⟩
    change (b⁻¹ ≫ leftShift b).left o ∈ U
    rw [leftShift_point,mul_inv_cancel]
    exact mem
  have nw (b : pt ⟶ X) : (W b : Set X.left).Nonempty := by
    refine ⟨b.left o,?_⟩
    change (b ≫ (𝟙 X)⁻¹ ≫ leftShift b).left o ∈ U
    rw [← Category.assoc,GrpObj.comp_inv,Category.comp_id,leftShift_point,mul_inv_cancel]
    exact mem
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let B : Set X.left := ⋂ i, ((V (a i) ⊓ W (a i) : X.left.Opens) : Set X.left)
  have op : IsOpen B := isOpen_iInter_of_finite fun i => (V (a i) ⊓ W (a i)).isOpen
  have gen (T : X.left.Opens) (h : (T : Set X.left).Nonempty) : genericPoint X.left ∈ T := by
    apply ((genericPoint_spec X.left).mem_open_set_iff T.isOpen).mpr
    rw [Set.univ_inter]; exact h
  have nz : B.Nonempty := ⟨genericPoint X.left,Set.mem_iInter.mpr fun i =>
    ⟨gen _ (ne (a i)),gen _ (nw (a i))⟩⟩
  obtain ⟨z,hz,cl⟩ := nonempty_inter_closedPoints nz op.isLocallyClosed
  let t : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z cl) (pointOfClosedPoint_comp X.hom z cl)
  have ht : t.left o = z := pointOfClosedPoint_apply X.hom z cl _
  have inside (i : I) (b : pt ⟶ X) (m : b.left o ∈ V (a i)) :
      x i ∈ (rightTranslate b).left ⁻¹ᵁ U := by
    apply (hx i).mem_open ((rightTranslate b).left ⁻¹ᵁ U).isOpen
    change (a i ≫ rightTranslate b).left o ∈ U
    rw [translate_point,← leftShift_point]
    exact m
  refine ⟨t,fun i => ⟨inside i t ?_,inside i t⁻¹ ?_⟩⟩
  · rw [ht]; exact (Set.mem_iInter.mp hz i).1
  · rw [show t⁻¹ = t ≫ (𝟙 X)⁻¹ by rw [GrpObj.comp_inv,Category.comp_id]]
    change (inverseMap X) (t.left o) ∈ V (a i)
    rw [ht]
    exact (Set.mem_iInter.mp hz i).2

end
end ACSP.Polarization.Snapper
