import ACSP.FiniteFlatChart
import ACSP.GroupChartDimension

/-! # A finite surjective homomorphism of algebraic groups is flat

A translate of a single nonempty open reaches any given closed point.
Translation on the source induces translation on the target.
-/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
open MonoidalCategory CartesianMonoidalCategory MonObj
open Inversion.ProjectivePair Inversion.ProjectivePair.Cech
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
local notation "o" => IsLocalRing.closedPoint k
variable [GrpObj X] [GrpObj Y]

theorem translate_map (f : X ⟶ Y) [IsMonHom f] (a : pt ⟶ X) :
    (leftShift a).left ≫ f.left = f.left ≫ (leftShift (a ≫ f)).left := by
  have h : leftShift a ≫ f = f ≫ leftShift (a ≫ f) := by
    unfold leftShift
    rw [mul_comp,Category.assoc,Category.id_comp,comp_mul,← Category.assoc f,
      LocalFrameMap.comp_toBase,Category.comp_id]
  exact congrArg Over.Hom.left h

variable [IsAlgClosed k] [LocallyOfFiniteType X.hom]

theorem translates_cover {U : Scheme} [Nonempty U] (i : U ⟶ X.left) [IsOpenImmersion i]
    (x : X.left) : ∃ (a : pt ⟶ X) (u : U), (i ≫ (leftShift a).left) u = x := by
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z,hz,cl⟩ := nonempty_inter_closedPoints (Set.range_nonempty i)
    i.isOpenEmbedding.isOpen_range.isLocallyClosed
  let b : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z cl) (pointOfClosedPoint_comp X.hom z cl)
  have hb : b.left o ∈ Set.range i := (pointOfClosedPoint_apply X.hom z cl o).symm ▸ hz
  obtain ⟨t,ht⟩ := hb
  obtain ⟨a,hx⟩ := point_specializing (X := X) x
  let c := a * b⁻¹
  have : IsIso (leftShift c).left := leftShift_iso _
  have mem : a.left o ∈ Set.range (i ≫ (leftShift c).left) := by
    refine ⟨t,?_⟩
    rw [Scheme.Hom.comp_apply,ht]
    change (b ≫ leftShift (a * b⁻¹)).left o = _
    rw [leftShift_point,inv_mul_cancel_right]
  obtain ⟨u,hu⟩ := hx.mem_open (i ≫ (leftShift c).left).isOpenEmbedding.isOpen_range mem
  exact ⟨c,u,hu⟩

set_option backward.isDefEq.respectTransparency false in
theorem group_flat [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [LocallyOfFiniteType Y.hom] (f : X ⟶ Y) [IsMonHom f] [IsFinite f.left] [Surjective f.left] :
    Flat f.left := by
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  obtain ⟨U,ne,i,op,flat⟩ := flat_chart f.left
  have iso (a : pt ⟶ X) : IsIso (leftShift a).left := leftShift_iso _
  let C : X.left.OpenCover := Scheme.Cover.mkOfCovers (pt ⟶ X) (fun _ => U)
    (fun a => i ≫ (leftShift a).left) (translates_cover (X := X) i) (fun a => by
      have := iso a
      infer_instance)
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat) (f := f.left) C).mpr
  intro a
  change (pt ⟶ X) at a
  change Flat ((i ≫ (leftShift a).left) ≫ f.left)
  rw [Category.assoc,translate_map,← Category.assoc]
  have : IsIso (leftShift (a ≫ f)).left := leftShift_iso _
  infer_instance

end
end ACSP.FiniteDegree
