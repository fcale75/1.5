import FlatLower
import IndexHomogeneous

/-! # A lower bound on the Euler characteristic of an ample pullback -/
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Euler
open Filter Polynomial FiniteDegree OddCohomology
noncomputable section
set_option maxHeartbeats 2800000
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    {A : Type} [AddCommGroup A] {P : PicardSystem X.left A} {S : PicardProducts X}
    (D : DualVariety P S) (idx : SymmetricIndex X)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW


include idx in
theorem index_pos (hom : homogeneous P) (a : A) (am : ample (P.rep a)) (nz : chi P a ≠ 0) :
    0 < chi P a := by
  have ev := high_sections P (Finiteness.line_finite X am) a (index_vanishing P idx a am nz)
  obtain ⟨n,hn,big⟩ := (ev.and (eventually_ge_atTop 1)).exists
  rw [hom] at hn
  have pos : 0 ≤ chi P a * (n:ℤ)^numericalDimension X := hn.symm ▸ Int.natCast_nonneg _
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left pos (by positivity)) nz.symm

include idx in
theorem flat_lower_euler (hom : homogeneous P) (f : X ⟶ X)
    [IsFinite f.left] [Flat f.left] [Surjective f.left]
    (a : A) (am : ample (P.rep a)) (nz : chi P a ≠ 0)
    (nz' : chi P (P.pullClass P f.left a) ≠ 0) :
    (degree f.left : ℤ) * chi P a ≤ chi P (P.pullClass P f.left a) := by
  have fin := Finiteness.line_finite X am
  have up := ample_finite_pull P P f.left a am
  obtain ⟨j,hj,r,bd⟩ := flat_lower_sections P P f fin fin a am
  rw [map_nsmul] at bd
  let b := P.pullClass P f.left a
  have nzj (c : A) (h : chi P c ≠ 0) : chi P (j • c) ≠ 0 := by
    rw [hom]; exact mul_ne_zero h (by positivity)
  have vlo := high_sections P fin _ (index_vanishing P idx _ (ample_power P a am j hj) (nzj _ nz))
  have vhi := high_sections P fin _ (index_vanishing P idx _ (ample_power P b up j hj) (nzj _ nz'))
  have ha := index_pos idx hom _ am nz
  have hb : 0 < chi P b := index_pos idx hom _ up nz'
  have h (n : ℕ) (c : A) : chi P (n • j • c) =
      (chi P c * (n:ℤ)^numericalDimension X) * (j:ℤ)^numericalDimension X := by
    rw [hom,hom];ring
  have est : ∀ᶠ n : ℕ in atTop, ((degree f.left : ℤ) * chi P a) * (n:ℤ)^numericalDimension X ≤
      chi P b * ((n+r:ℕ):ℤ)^numericalDimension X := by
    filter_upwards [vlo,(tendsto_add_atTop_nat r).eventually vhi] with n lo hi
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℤ)^numericalDimension X by positivity)
    rw [_root_.mul_assoc (degree f.left : ℤ),_root_.mul_assoc (degree f.left : ℤ),← h,← h,lo,hi]
    exact_mod_cast bd n
  have hs : (((degree f.left : ℤ) * chi P a:ℤ):ℝ)^2 ≤ (chi P b : ℝ)^2 := by
    apply shift_bound (p := Polynomial.X ^ numericalDimension X) (by simp) r
    filter_upwards [est] with n hn
    rw [eval_pow,eval_X,eval_pow,eval_X,← mul_pow,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast hn
  exact_mod_cast (sq_le_sq₀ (show (0:ℝ) ≤ (((degree f.left : ℤ) * chi P a:ℤ):ℝ) by positivity)
    (show (0:ℝ) ≤ (chi P b : ℝ) by positivity)).mp hs

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.flat_lower_euler
