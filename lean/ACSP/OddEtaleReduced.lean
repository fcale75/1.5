import ACSP.OddEtaleSmooth
import Mathlib.AlgebraicGeometry.Group.Smooth

/-! # Odd multiplication over an algebraically closed field

Smoothness follows by translating a smooth closed point to any other.
The argument is adapted from Andrew Yang's proof over an algebraically
closed field in Mathlib.AlgebraicGeometry.Group.Smooth (Apache 2.0). -/
namespace ACSP.Inversion.SquareZero
open AlgebraicGeometry CategoryTheory MonObj MonoidalCategory CartesianMonoidalCategory
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G]
    [LocallyOfFiniteType G.hom] [IsReduced G.left]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
theorem smooth_reduced : Smooth G.hom := by
  have := LocallyOfFiniteType.jacobsonSpace G.hom
  have : Nonempty G.left := ⟨η[G].left (IsLocalRing.closedPoint k)⟩
  let U := G.hom.smoothLocus
  obtain ⟨y,hy,cy⟩ := nonempty_inter_closedPoints
    G.hom.dense_smoothLocus_of_perfectField.nonempty U.isOpen.isLocallyClosed
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff,← Set.nonempty_compl]
  intro bad
  obtain ⟨x,hx,cx⟩ := nonempty_inter_closedPoints bad U.isOpen.isClosed_compl.isLocallyClosed
  let a : 𝟙_ _ ⟶ G := Over.homMk (pointOfClosedPoint G.hom y cy) (pointOfClosedPoint_comp G.hom y cy)
  let b : 𝟙_ _ ⟶ G := Over.homMk (pointOfClosedPoint G.hom x cx) (pointOfClosedPoint_comp G.hom x cx)
  let e := (GrpObj.mulRight (A := G) b).symm ≪≫ GrpObj.mulRight (A := G) a
  have h : b ≫ e.hom = a := by
    dsimp only [e,Iso.trans_hom,Iso.symm_hom]
    rw [← Category.assoc,← Iso.eq_comp_inv]
    simp [comp_lift_assoc]
  have t : e.hom.left x = y := by
    have q := congrArg (fun z : 𝟙_ _ ⟶ G => z.left (IsLocalRing.closedPoint k)) h
    change e.hom.left (pointOfClosedPoint G.hom x cx _) = pointOfClosedPoint G.hom y cy _ at q
    rwa [pointOfClosedPoint_apply,pointOfClosedPoint_apply] at q
  change y ∈ G.hom.smoothLocus at hy
  rw! [← t,← e.hom.left.mem_preimage,Scheme.Hom.preimage_smoothLocus_eq,
    show e.hom.left ≫ G.hom = G.hom from Over.w _] at hy
  exact hx hy

theorem odd_etale_reduced [CharP k 2] [IsCommMonObj G] :
    ProjectivePair.Cech.LocalFrameMap.oddEtale G := by
  have := smooth_reduced G
  exact odd_etale G

end
end ACSP.Inversion.SquareZero
