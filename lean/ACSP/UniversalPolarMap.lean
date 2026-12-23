import ACSP.DualVarietyPoints

/-! # The homomorphism to the dual attached to any line bundle -/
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

theorem hom_of_origin [IsProper Y.hom] (f : X ⟶ Y) (h : (1 : pt ⟶ X) ≫ f = 1) :
    IsMonHom f := by
  apply PrimeProduct.hom_of_points 2
  intro x y
  have e := Rigidity.difference f x y
  rw [h,div_one] at e
  exact div_eq_iff_eq_mul.mp e

def DualVariety.represents (a : A) (p : X ⟶ D.B) : Prop :=
  ∀ x : pt ⟶ X, D.cl (x ≫ p) = P.pullClass P (rightTranslate x).left a - a

theorem DualVariety.polar_exists (a : A) :
    ∃ (p : X ⟶ D.B), IsMonHom p ∧ D.represents a p := by
  obtain ⟨j,close,hj⟩ := D.closed
  obtain ⟨f,hf,_⟩ := S.universal.universal P S.double (translationFamily P S.double a)
  have lift (x : pt ⟶ X) : ∃ y : pt ⟶ D.B, y ≫ j = x ≫ f ∧
      D.cl y = P.pullClass P (rightTranslate x).left a - a := by
    obtain ⟨w,hw⟩ := (D.image _).mpr (P.difference_fixed S a x)
    refine ⟨D.points (.ofAdd w),?_,(D.cl_point w).trans hw⟩
    symm
    apply hf.value
    rw [translation_fibre,← hw]
    exact hj w
  obtain ⟨p,hp⟩ := factor_on_points f j (fun x => by
    obtain ⟨y,e,_⟩ := lift x
    exact ⟨y,e.symm⟩)
  have acts : D.represents a p := by
    intro x
    obtain ⟨y,e,h⟩ := lift x
    have eq : x ≫ p = y := by
      ext1
      apply (cancel_mono j.left).mp
      exact congrArg Over.Hom.left (show (x ≫ p) ≫ j = y ≫ j by rw [Category.assoc,hp,e])
    exact (congrArg D.cl eq).trans h
  refine ⟨p,hom_of_origin p (D.cl_injective ?_),acts⟩
  rw [acts 1,translate_one,Over.id_left,P.pull_id,sub_self,D.cl_one]

def DualVariety.polar (a : A) : X ⟶ D.B := (D.polar_exists a).choose

instance DualVariety.polar_hom (a : A) : IsMonHom (D.polar a) :=
  (D.polar_exists a).choose_spec.1

theorem DualVariety.polar_eval (a : A) (x : pt ⟶ X) :
    D.cl (x ≫ D.polar a) = P.pullClass P (rightTranslate x).left a - a :=
  (D.polar_exists a).choose_spec.2 x

end
end ACSP.Polarization
