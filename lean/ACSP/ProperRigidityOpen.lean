import ACSP.ProperProductFunctions
import ACSP.ProperPointMaps

/-! # The neighbourhood argument for rigidity over an algebraically closed field -/
namespace ACSP.Inversion.ProjectivePair.Cech.Rigidity
open AlgebraicGeometry CategoryTheory LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
    {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "s" => IsLocalRing.closedPoint k
set_option maxHeartbeats 1200000

/-- If one fibre of a proper map has image in an open set, so do all
nearby fibres. It suffices to test the given fibre on rational points. -/
theorem neighbourhood [IsProper X.hom] [IsProper Y.hom]
    (p : X ⟶ Y) (f : X ⟶ Z) (y : pt ⟶ Y)
    (U : Set Z.left) (op : IsOpen U)
    (test : ∀ a : pt ⟶ X, a ≫ p = y → (a ≫ f).left s ∈ U) :
    ∃ V : Set Y.left, IsOpen V ∧ y.left s ∈ V ∧ ∀ x : X.left, p.left x ∈ V → f.left x ∈ U := by
  have := over_proper p
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  let B := (f.left ⁻¹' U)ᶜ
  have cl : IsClosed B := (op.preimage f.left.continuous).isClosed_compl
  refine ⟨(p.left '' B)ᶜ,(p.left.isClosedMap B cl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,eq⟩
    have cy : IsClosed {y.left s} := (pointEquivClosedPoint Y.hom ⟨y.left,Over.w y⟩).property
    have q : IsClosed (B ∩ p.left ⁻¹' {y.left s}) := cl.inter (cy.preimage p.left.continuous)
    obtain ⟨z,⟨hz,ez⟩,cz⟩ := nonempty_inter_closedPoints
      (show (B ∩ p.left ⁻¹' {y.left s}).Nonempty from ⟨x,hx,eq⟩) q.isLocallyClosed
    let a : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z cz) (pointOfClosedPoint_comp _ _ _)
    have ha : a.left s = z := pointOfClosedPoint_apply _ _ _ _
    have ay : a ≫ p = y := by
      ext1
      apply ext_of_apply_closedPoint_eq Y.hom (Over.w _) (Over.w _)
      change p.left (a.left s) = _
      rw [ha]
      exact ez
    have mem : f.left (a.left s) ∈ U := test a ay
    rw [ha] at mem
    exact hz mem
  · intro x hx
    by_contra bad
    exact hx ⟨x,bad,rfl⟩

omit [IsAlgClosed k] in
theorem constant_in_affine [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (f : X ⟶ Z) (x y : pt ⟶ X) {A : Scheme.{0}} [IsAffine A] (i : A ⟶ Z.left)
    [IsOpenImmersion i] (sub : Set.range f.left ⊆ Set.range i) :
    x ≫ f = y ≫ f := by
  let a := IsOpenImmersion.lift i f.left sub
  have : IsIso X.hom.appTop := proper_functions (show x.left ≫ X.hom = 𝟙 _ from Over.w x)
  have eq : x.left.appTop = y.left.appTop := by
    apply (cancel_epi X.hom.appTop).mp
    rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop,Over.w,Over.w]
  have same : x.left ≫ a = y.left ≫ a := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,eq]
  ext1
  change x.left ≫ f.left = y.left ≫ f.left
  rw [← show a ≫ i = f.left from IsOpenImmersion.lift_fac i f.left sub,
    ← Category.assoc,← Category.assoc,same]

theorem dense_points [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsProper Z.hom]
    {f g : X ⟶ Z} {V : Set X.left} (op : IsOpen V) (ne : V.Nonempty)
    (h : ∀ x : pt ⟶ X, x.left s ∈ V → x ≫ f = x ≫ g) : f = g := by
  have : LocallyOfFiniteType (f.left ≫ Z.hom) := by rw [Over.w]; infer_instance
  ext1
  refine ext_of_apply_eq Z.hom V op.isLocallyClosed (op.dense ne) ?_ ((Over.w f).trans (Over.w g).symm)
  intro z hz cz
  let a : pt ⟶ X := Over.homMk (pointOfClosedPoint X.hom z cz) (pointOfClosedPoint_comp _ _ _)
  have ha : a.left s = z := pointOfClosedPoint_apply _ _ _ _
  rw [← ha]
  exact congrArg (fun u : pt ⟶ Z => u.left s) (h a (ha.symm ▸ hz))

end
end ACSP.Inversion.ProjectivePair.Cech.Rigidity
