import AmpleRoots
import Mathlib.Analysis.Polynomial.Basic

/-! # The Euler characteristic is additive on a curve

For p(t) = χ(ta + b) and q(t) = χ(tb + a), homogeneity gives
p(n) = n q(1/n). Thus p(n) - n χ(a) has a finite limit, so is constant.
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



theorem curve_additive (dim : numericalDimension X = 1) (proj : HasAmple X)
    (hom : homogeneous P) (a b : A) : chi P (a + b) = chi P a + chi P b := by
  obtain ⟨p,hp⟩ := euler_line (P := P) proj a b
  obtain ⟨q,hq⟩ := euler_line (P := P) proj b a
  have eq (n : ℕ) (hn : 0 < n) : p.eval (n:ℝ) = q.eval (n:ℝ)⁻¹ * n := by
    obtain ⟨r,hr⟩ := euler_line (P := P) proj b (n • a)
    have poly : r.comp (C (n:ℝ) * Polynomial.X) = q * C (n:ℝ) := by
      apply agree_large 0
      intro t _
      rw [eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,hr,eval_mul,eval_C,hq,
        ← smul_smul,← nsmul_add,hom,dim,pow_one,Int.cast_mul,Int.cast_natCast]
    have e := congrArg (fun f : Polynomial ℝ => f.eval (n:ℝ)⁻¹) poly
    have nn : (n:ℝ) ≠ 0 := by positivity
    simp only [eval_comp,eval_mul,eval_C,eval_X,mul_inv_cancel₀ nn] at e
    rw [hp,add_comm,← e,← Nat.cast_one (R := ℝ),hr,one_smul]
  obtain ⟨d,hd⟩ := dvd_iff_isRoot.mpr (show IsRoot (q - C (chi P a:ℝ)) 0 by
    rw [IsRoot.def,eval_sub,eval_C]
    simpa using sub_eq_zero.mpr (hq 0))
  rw [map_zero,sub_zero] at hd
  let f := p - Polynomial.X * C (chi P a:ℝ)
  have lim : Tendsto (fun n : ℕ => f.eval (n:ℝ)) atTop (nhds (d.eval 0)) := by
    have t := d.continuous.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    apply t.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have nn : (n:ℝ) ≠ 0 := by positivity
    change d.eval (n:ℝ)⁻¹ = _
    simp only [f,eval_sub,eval_mul,eval_X,eval_C,eq n hn,sub_eq_iff_eq_add.mp hd,eval_add]
    field_simp
    ring
  have low : f.degree ≤ 0 := by
    by_contra! big
    have t := (f.abs_tendsto_atTop big).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact not_tendsto_atTop_of_tendsto_nhds lim.abs t
  have h : f.eval (1:ℝ) = f.eval 0 := by
    rw [eq_C_of_degree_le_zero low,eval_C,eval_C]
  simp only [f,eval_sub,eval_mul,eval_X,eval_C,_root_.one_mul,zero_mul,sub_zero] at h
  have i := hp 1
  have j := hp 0
  rw [Nat.cast_one,one_smul] at i
  rw [Nat.cast_zero,zero_smul,zero_add] at j
  rw [i,j,sub_eq_iff_eq_add'] at h
  exact_mod_cast h

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.curve_additive
