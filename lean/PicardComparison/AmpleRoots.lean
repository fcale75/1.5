import AmpleIncreasing
import Mathlib.Analysis.SpecificLimits.Basic

/-! # An ample class has index zero

At t = m/n the Euler polynomial is at least its constant term, by
clearing denominators and twisting by m copies of the generated class.
Passing to limits is essential since a real root might be irrational.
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

theorem ample_roots (hom : homogeneous P) (a h : A) (am : ample (P.rep a))
    (gen : generated P h) (p : Polynomial ℝ)
    (hp : ∀ n : ℕ, p.eval (n:ℝ) = (chi P (n • h + a) : ℝ))
    (nz : p.eval 0 ≠ 0) : positiveRoots p = 0 := by
  have e := hp 0
  rw [Nat.cast_zero,zero_smul,zero_add] at e
  have pos : 0 < (chi P a : ℝ) := by
    exact_mod_cast index_pos hom a am (fun z => nz (by rw [e,z,Int.cast_zero]))
  have rat (m n : ℕ) (hn : 0 < n) :
      (chi P a : ℝ) ≤ p.eval ((m:ℝ) / n) := by
    obtain ⟨q,hq⟩ := euler_line (P := P) ⟨_,am⟩ h (n • a)
    have eq : q.comp (C (n:ℝ) * Polynomial.X) = p * C ((n:ℝ)^numericalDimension X) := by
      apply agree_large 0
      intro t _
      rw [eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,hq,eval_mul,eval_C,hp,
        ← smul_smul,← nsmul_add,hom,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    have ev := congrArg (fun f : Polynomial ℝ => f.eval ((m:ℝ) / n)) eq
    have nn : (n:ℝ) ≠ 0 := by positivity
    simp only [eval_comp,eval_mul,eval_C,eval_X,mul_div_cancel₀ _ nn,hq] at ev
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^numericalDimension X by positivity)
    rw [← ev]
    have le := ample_increasing hom _ h (ample_power P a am n hn) gen m
    rw [hom] at le
    exact_mod_cast le
  have real_bound (x : ℝ) (hx : 0 < x) : 0 < p.eval x := by
    have lim := (tendsto_nat_floor_mul_div_atTop hx.le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine pos.trans_le (ge_of_tendsto (p.continuous.continuousAt.tendsto.comp lim) ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact rat _ _ hn
  unfold positiveRoots
  rw [Multiset.card_eq_zero,Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  obtain ⟨root,hx⟩ := Multiset.mem_filter.mp hx
  exact (real_bound x hx).ne' ((mem_roots (fun z => nz (by rw [z,eval_zero]))).mp root)

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.ample_roots
