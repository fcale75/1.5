import ACSP.IsogenyDegreeTower
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open Inversion.ProjectivePair Cech Cech.LocalFrameMap
noncomputable section
set_option maxHeartbeats 2200000

open MonObj
variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [LocallyOfFiniteType X.hom] [AlgebraicGeometry.IsIntegral X.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k

theorem common_affine_family {I : Type} [Finite I] (x : I → X.left) :
    ∃ W : X.left.Opens, IsAffineOpen W ∧ ∀ i, x i ∈ W := by
  choose a hx using fun i => point_specializing (X := X) (x i)
  let idpt := (1 : pt ⟶ X).left o
  obtain ⟨_,⟨U,aff,rfl⟩,mem,_⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ idpt) isOpen_univ
  let V := fun a : pt ⟶ X => (rightTranslate a).left ⁻¹ᵁ U
  have nonempty (a : pt ⟶ X) : (V a : Set X.left).Nonempty := by
    refine ⟨(a⁻¹).left o,?_⟩
    change (a⁻¹ ≫ rightTranslate a).left o ∈ U
    rw [translate_point,inv_mul_cancel]
    exact mem
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let B : Set X.left := ⋂ i, (V (a i) : Set X.left)
  have op : IsOpen B := isOpen_iInter_of_finite fun i => (V (a i)).isOpen
  have ne : B.Nonempty := by
    refine ⟨genericPoint X.left,Set.mem_iInter.mpr fun i => ?_⟩
    apply ((genericPoint_spec X.left).mem_open_set_iff (V (a i)).isOpen).mpr
    rw [Set.univ_inter]; exact nonempty (a i)
  obtain ⟨z,hz,cl⟩ := nonempty_inter_closedPoints ne op.isLocallyClosed
  let t : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z cl) (pointOfClosedPoint_comp X.hom z cl)
  have ht : t.left o = z := pointOfClosedPoint_apply X.hom z cl _
  have := leftShift_iso t
  let W := (leftShift t).left ⁻¹ᵁ U
  have inside (a : pt ⟶ X) (ha : z ∈ V a) : a.left o ∈ W := by
    change (a ≫ leftShift t).left o ∈ U
    rw [leftShift_point,← translate_point]
    change (rightTranslate a).left (t.left o) ∈ U
    rw [ht]
    exact ha
  exact ⟨W,aff.preimage _,fun i => (hx i).mem_open W.isOpen
    (inside (a i) (Set.mem_iInter.mp hz i))⟩

end
end ACSP.Polarization.Snapper
