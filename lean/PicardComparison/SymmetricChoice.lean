import EulerInvariant
import ACSP.PicardPrimitive
import ACSP.DegreeOfPowerProduct

/-! # Symmetric representatives modulo the dual

If a is a class, b = [-1]*a - a is translation invariant. Dividing b
by two on the dual gives a symmetric representative a + b/2. -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [GrpObj X] {A : Type} [AddCommGroup A]
    {P : PicardSystem X.left A} {S : PicardProducts X}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]

theorem polar_inverse (a : A) : D.polar (P.pullClass P (inverseMap X) a) = D.polar a := by
  have := PrimeProduct.commutes X 2
  have : IsMonHom ((𝟙 X)⁻¹) := by simpa using integer_multiplication_hom (E := X) (-1)
  apply proper_ext
  intro x
  apply D.cl_injective
  rw [D.polar_eval, inverseMap, pull_translate, GrpObj.comp_inv, Category.comp_id,
      ← map_sub, ← D.polar_eval, GrpObj.inv_comp]
  have z (y : pt ⟶ D.B) : D.cl y⁻¹ = - D.cl y := by
    apply eq_neg_of_add_eq_zero_left
    rw [← cl_product,inv_mul_cancel,D.cl_one]
  rw [show P.pullClass P ((𝟙 X)⁻¹).left (D.cl (x ≫ D.polar a)⁻¹) =
      -D.cl (x ≫ D.polar a)⁻¹ from
    S.universal.negate P S.double _ (D.fixed _),z,neg_neg]

omit [GrpObj X] [CharP k 2] [IsAlgClosed k] in
theorem ample_sum (a b : A) (ha : ample (P.rep a)) (hb : ample (P.rep b)) :
    ample (P.rep (a+b)) := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨m,hm,g,_⟩ := generate_twist P b 0 hb
  have h := ample_generated P _ _ (ample_power P a ha m hm) g
  rw [← nsmul_add, ample_iff] at h
  apply (ample_iff P _).mpr
  intro x
  obtain ⟨n,hn,U,hx,aff,c⟩ := h x
  rw [← mul_smul] at c
  exact ⟨_,Nat.mul_pos hn hm,U,hx,aff,c⟩

include D in
theorem symmetric_choice (a : A) :
    ∃ b : A, (∀ t : pt ⟶ X, P.pullClass P (rightTranslate t).left b = b) ∧
      P.pullClass P (inverseMap X) (a+b) = a+b ∧
      (ample (P.rep a) → ample (P.rep (a+b))) := by
  let j := P.pullClass P (inverseMap X)
  have f (x : pt ⟶ X) : P.pullClass P (rightTranslate x).left (j a - a) = j a - a := by
    have h := congrArg (fun u => D.cl (x ≫ u)) (polar_inverse D a)
    change D.cl (x ≫ D.polar (j a)) = D.cl (x ≫ D.polar a) at h
    rw [D.polar_eval,D.polar_eval] at h
    rw [map_sub]
    rw [sub_eq_iff_eq_add.mp h]
    abel
  obtain ⟨w,hw⟩ := D.of_fixed _ f
  obtain ⟨v,rfl⟩ := divisible_points 2 (by decide) w
  rw [pow_two,cl_product] at hw
  have i := S.universal.negate P S.double _ (D.fixed v)
  have t : j a = D.cl v + D.cl v + a := (sub_eq_iff_eq_add.mp hw.symm)
  refine ⟨D.cl v,D.fixed v,?_,?_⟩
  · change j _ = _
    rw [map_add,t,show j (D.cl v) = _ from i]
    abel
  intro amp
  have : IsIso (inverseMap X) := ⟨inverseMap X,inverseMap_twice X,inverseMap_twice X⟩
  have ha := ample_sum (P := P) a (j a) amp (ample_finite_pull P P _ a amp)
  have eq : a + j a = (2:ℕ) • (a + D.cl v) := by rw [t,two_nsmul]; abel
  rw [eq,ample_iff] at ha
  apply (ample_iff P _).mpr
  intro x
  obtain ⟨n,hn,U,hx,aff,c⟩ := ha x
  rw [← mul_smul] at c
  exact ⟨_,Nat.mul_pos hn (by decide),U,hx,aff,c⟩

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.symmetric_choice
