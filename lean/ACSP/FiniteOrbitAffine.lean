import ACSP.GroupAffinePair

/-! # A finite set of points in a group variety lies in an affine open

Translate the finite set into one affine chart. The allowable translations
for each point form a nonempty open in the irreducible group.
-/
namespace ACSP.Inversion.ProjectivePair
open AlgebraicGeometry CategoryTheory MonObj Cech.LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Over (Spec (CommRingCat.of k))}
    [GrpObj Y] [AlgebraicGeometry.IsIntegral Y.left] [LocallyOfFiniteType Y.hom]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k

theorem common_translation {T I : Type} [TopologicalSpace T] [IrreducibleSpace T]
    [Finite I] (V : I → Set T) (op : ∀ i, IsOpen (V i)) (ne : ∀ i, (V i).Nonempty) :
    (⋂ i, V i).Nonempty := by
  classical
  have aux (s : Finset I) : (⋂ i ∈ s, V i).Nonempty := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      rw [Finset.set_biInter_insert]
      exact nonempty_preirreducible_inter (op i)
        (isOpen_biInter_finset fun j _ => op j) (ne i) ih
  let _ := Fintype.ofFinite I
  simpa using aux Finset.univ

set_option maxHeartbeats 1300000
theorem finite_affine {I : Type} [Finite I] (y : I → Y.left) :
    ∃ U : Y.left.Opens, IsAffineOpen U ∧ ∀ i, y i ∈ U := by
  choose a ha using fun i => point_specializing (X := Y) (y i)
  let e := (1 : pt ⟶ Y).left o
  obtain ⟨_,⟨U,aff,rfl⟩,mem,_⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ e) isOpen_univ
  let V := fun i => (rightTranslate (a i)).left ⁻¹' (U : Set Y.left)
  have op (i : I) : IsOpen (V i) := U.isOpen.preimage (rightTranslate (a i)).left.continuous
  have ne (i : I) : (V i).Nonempty := by
    refine ⟨((a i)⁻¹).left o,?_⟩
    change ((a i)⁻¹ ≫ rightTranslate (a i)).left o ∈ U
    rw [translate_point,inv_mul_cancel]
    exact mem
  have : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  obtain ⟨z,hz,cl⟩ := nonempty_inter_closedPoints (common_translation V op ne)
    (isOpen_iInter_of_finite op).isLocallyClosed
  let t : pt ⟶ Y := Over.homMk (pointOfClosedPoint Y.hom z cl) (pointOfClosedPoint_comp Y.hom z cl)
  have ht : t.left o = z := pointOfClosedPoint_apply Y.hom z cl _
  have := leftShift_iso t
  let W := (leftShift t).left ⁻¹ᵁ U
  refine ⟨W,aff.preimage _,fun i => (ha i).mem_open W.isOpen ?_⟩
  change (a i ≫ leftShift t).left o ∈ U
  rw [leftShift_point,← translate_point]
  change (rightTranslate (a i)).left (t.left o) ∈ U
  rw [ht]
  exact Set.mem_iInter.mp hz i

end
end ACSP.Inversion.ProjectivePair
