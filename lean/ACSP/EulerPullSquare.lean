import ACSP.EulerSectionBounds
import ACSP.ReverseAmple

namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index

open Euler

theorem DualVariety.polar_translate (a : A) (x : pt ⟶ X) :
    D.polar (P.pullClass P (rightTranslate x).left a) = D.polar a := by
  apply proper_ext
  intro y
  apply D.cl_injective
  rw [D.polar_eval,D.polar_eval]
  have e := P.difference_fixed S a x y
  rw [map_sub] at e
  rw [sub_eq_iff_eq_add.mp e]
  abel

omit [AlgebraicGeometry.IsIntegral Y.left] in
theorem translate_hom (f : X ⟶ Y) :
    ∃ (g : X ⟶ Y) (_ : IsMonHom g) (x : pt ⟶ Y), f = g ≫ rightTranslate x := by
  let x := (1 : pt ⟶ X) ≫ f
  refine ⟨f ≫ rightTranslate x⁻¹,hom_of_origin _ ?_,x,?_⟩
  · rw [← Category.assoc,translate_point]
    exact mul_inv_cancel x
  rw [Category.assoc,← translate_mul,inv_mul_cancel,translate_one,Category.comp_id]

include D E in
theorem DualVariety.square_multiplier (cx : ClassicalCohomology X) (cy : ClassicalCohomology Y)
    (dim : numericalDimension X = numericalDimension Y) (f : X ⟶ Y) :
    ∃ c : ℤ, ∀ b : B, chi P (Q.pullClass P f.left b)^2 = c * chi Q b ^ 2 := by
  obtain ⟨g,hg,x,rfl⟩ := translate_hom f
  refine ⟨(degree g.left : ℤ) * degree (D.dual E g).left,fun b => ?_⟩
  unfold chi
  rw [Over.comp_left,Q.pull_comp Q P,D.pull_square E cx cy dim g,cy.rr Q T E,
      E.polar_translate,← cy.rr Q T E]
  ring

end
end ACSP.Polarization
