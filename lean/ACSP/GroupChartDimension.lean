import ACSP.GroupAffinePair
import ACSP.FiniteCoverDimension

/-! # All nonempty opens of a group scheme have its dimension

Over an algebraically closed field, translates of a nonempty open reach
every closed point. They therefore cover the whole scheme.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Order
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k]
open MonObj
variable {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [LocallyOfFiniteType X.hom]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "o" => IsLocalRing.closedPoint k

theorem group_open_dimension {U : Scheme} [Nonempty U] (j : U ⟶ X.left)
    [IsOpenImmersion j] : krullDim X.left = krullDim U := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have op := j.isOpenEmbedding.isOpen_range
  obtain ⟨z,hz,cl⟩ := nonempty_inter_closedPoints (Set.range_nonempty j) op.isLocallyClosed
  let b : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z cl) (pointOfClosedPoint_comp X.hom z cl)
  have hb : b.left o = z := pointOfClosedPoint_apply X.hom z cl _
  apply le_antisymm
  · rw [krullDim_eq_iSup_coheight]
    apply iSup_le
    intro x
    obtain ⟨a,hx⟩ := point_specializing (X := X) x
    let t := leftShift (b * a⁻¹)
    have : IsIso t.left := leftShift_iso _
    have mem : t.left (a.left o) ∈ Set.range j := by
      change (a ≫ leftShift (b * a⁻¹)).left o ∈ Set.range j
      rw [leftShift_point,inv_mul_cancel_right,hb]
      exact hz
    obtain ⟨u,hu⟩ := hx.mem_open (op.preimage t.left.continuous) mem
    change j u = t.left x at hu
    have eq : coheight x = coheight u := by
      rw [← t.left.isOpenEmbedding.coheight_eq,← hu,j.isOpenEmbedding.coheight_eq]
    rw [eq]
    exact coheight_le_krullDim _
  · rw [krullDim_eq_iSup_coheight]
    apply iSup_le
    intro u
    rw [← j.isOpenEmbedding.coheight_eq]
    exact coheight_le_krullDim _


omit [IsAlgClosed k] in
theorem affine_at_origin (X : Over (Spec (CommRingCat.of k))) [GrpObj X] :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ Nonempty U := by
  let e := (1 : pt ⟶ X).left o
  obtain ⟨_,⟨U,aff,rfl⟩,mem,_⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ e) isOpen_univ
  exact ⟨U,aff,⟨⟨e,mem⟩⟩⟩

end
end ACSP.Inversion.ProjectivePair.Cech
