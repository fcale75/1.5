import EulerSections
import AmpleRoots

/-! # The index theorem in degree zero, in all dimensions

If a section exists, twice the class is generated. For every positive
rational t the Euler polynomial is then bounded below by t^g χ(H).
By continuity it cannot vanish anywhere on the positive real axis.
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
theorem index_zero (hom : homogeneous P) (a h : A)
    (am : ample (P.rep h)) (gen : generated P h) (p : Polynomial ℝ)
    (hp : ∀ n : ℕ, p.eval (n:ℝ) = (chi P (n • h + a) : ℝ))
    (ne : 0 ≠ positiveRoots p) : Subsingleton (sheafCohomology (P.rep a) 0) := by
  apply (no_sections a).mpr
  intro s
  by_contra nz
  have ga := effective_generated (S := S) a s nz
  let d := numericalDimension X
  have pos : 0 < (chi P h : ℝ) := by exact_mod_cast generated_positive hom h am gen
  have rat (m n : ℕ) (hn : 0 < n) (hm : 0 < m) :
      (chi P h : ℝ) * ((m:ℝ) / n)^d ≤ p.eval ((m:ℝ) / n) := by
    obtain ⟨q,hq⟩ := euler_line (P := P) ⟨_,am⟩ h (n • a)
    have eq : q.comp (C (n:ℝ) * Polynomial.X) = p * C ((n:ℝ)^d) := by
      apply agree_large 0
      intro t _
      rw [eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,hq,eval_mul,eval_C,hp,
        ← smul_smul,← nsmul_add,hom,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
    have ev := congrArg (fun f : Polynomial ℝ => f.eval ((m:ℝ) / n)) eq
    have nn : (n:ℝ) ≠ 0 := by positivity
    simp only [eval_comp,eval_mul,eval_C,eval_X,mul_div_cancel₀ _ nn,hq] at ev
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^d by positivity)
    rw [← ev,div_pow,_root_.mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ nn)]
    have le := ample_increasing hom _ _ (ample_power P h am (2*m) (by positivity)) ga n
    rw [smul_comm n 2,← smul_smul,← nsmul_add,hom,hom,hom] at le
    have v := le_of_mul_le_mul_right le (by positivity)
    rw [add_comm] at v
    exact_mod_cast v
  have real_bound (x : ℝ) (hx : 0 < x) : 0 < p.eval x := by
    have lim := (tendsto_nat_floor_mul_div_atTop hx.le).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine (show 0 < (chi P h : ℝ) * x^d by positivity).trans_le
      (le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (lim.pow d))
        (p.continuous.continuousAt.tendsto.comp lim) ?_)
    filter_upwards [eventually_ge_atTop 1,lim.eventually (Ioi_mem_nhds hx)] with n hn hpos
    have hm : 0 < ⌊x * (n:ℝ)⌋₊ := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hpos
    exact rat _ _ hn hm
  apply ne
  symm
  unfold positiveRoots
  rw [Multiset.card_eq_zero,Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  obtain ⟨root,hx⟩ := Multiset.mem_filter.mp hx
  have np : p ≠ 0 := fun z => (real_bound x hx).ne' (by rw [z,eval_zero])
  exact (real_bound x hx).ne' ((mem_roots np).mp root)

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.index_zero
