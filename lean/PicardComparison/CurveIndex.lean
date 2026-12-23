import EulerSections
import CurveAdditive

/-! # The index theorem on a curve

If χ(L)>0 then χ(nL-H)>0 for large n. On a curve this gives a section,
so twice nL-H is generated. Adding 2H proves ampleness of L.
For the remaining classes the linear Euler polynomial has one positive root.
-/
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
    (D : DualVariety P S)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW



open Inversion.Index

include S in
theorem curve_ample (dim : numericalDimension X = 1) (hom : homogeneous P)
    (h a : A) (am : ample (P.rep h)) (pos : 0 < chi P a) : ample (P.rep a) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|chi P (-h)|)
  have big : 0 < (n:ℤ) := lt_of_le_of_lt (abs_nonneg _) hn
  have pos' : 0 < chi P (n • a + -h) := by
    rw [curve_additive dim ⟨_,am⟩ hom,hom,dim,pow_one]
    have b := (neg_le_abs (chi P (-h))).trans_lt hn
    nlinarith
  obtain ⟨s,ns⟩ := curve_effective dim (Finiteness.line_finite X am) _ pos'
  have gen := effective_generated (S := S) _ s ns
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have amp := ample_generated P _ _ (ample_power P h am 2 (by decide)) gen
  rw [← nsmul_add,show h + (n • a + -h) = n • a by abel,smul_smul,ample_iff] at amp
  apply (ample_iff P _).mpr
  intro x
  obtain ⟨m,hm,U,hx,aff,c⟩ := amp x
  rw [← mul_smul] at c
  have pn : 0 < n := by exact_mod_cast big
  exact ⟨_,by positivity,U,hx,aff,c⟩

include S in
theorem curve_index (dim : numericalDimension X = 1) (hom : homogeneous P)
    (h a : A) (am : ample (P.rep h)) (gen : generated P h)
    (na : ¬ ample (P.rep a)) (p : Polynomial ℝ)
    (hp : ∀ n : ℕ, p.eval (n:ℝ) = (chi P (n • h + a) : ℝ))
    (nz : p.eval 0 ≠ 0) : positiveRoots p = 1 := by
  have pos : 0 < (chi P h : ℝ) := by exact_mod_cast generated_positive hom h am gen
  have e := hp 0
  rw [Nat.cast_zero,zero_smul,zero_add] at e
  have neg : (chi P a : ℝ) < 0 := by
    have le : chi P a ≤ 0 := le_of_not_gt fun hpos =>
      na (curve_ample (S := S) dim hom h a am hpos)
    exact lt_of_le_of_ne (by exact_mod_cast le) (fun t => nz (e.trans t))
  let r := -(chi P a : ℝ) / (chi P h : ℝ)
  have hr : 0 < r := div_pos (neg_pos.mpr neg) pos
  have eq : p = C (chi P h : ℝ) * (Polynomial.X - C r) := by
    apply agree_large 0
    intro n _
    rw [hp,curve_additive dim ⟨_,am⟩ hom,hom,dim,pow_one,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,eval_mul,eval_C,eval_sub,eval_X,eval_C,mul_sub]
    unfold r
    rw [mul_div_cancel₀ _ pos.ne',sub_neg_eq_add]
  rw [eq,positiveRoots,roots_C_mul _ pos.ne',roots_X_sub_C]
  simp [Multiset.filter_singleton,hr]

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.curve_index
