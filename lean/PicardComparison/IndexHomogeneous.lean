import IndexMonomial

/-! # Euler homogeneity from the index theorem and the degree of [3] -/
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


include S idx in
theorem symmetric_ray (dg : threeDegree X) (a : A)
    (amp : ample (P.rep a)) (sym : P.pullClass P (inverseMap X) a = a)
    (n : ℕ) (hn : 0 < n) :
    chi P (n • a) = chi P a * (n:ℤ)^numericalDimension X := by
  by_cases nz : chi P a ≠ 0
  · exact symmetric_exponent (P := P) (S := S) idx dg a amp sym nz n
  rw [not_ne_iff.mp nz,zero_mul]
  by_contra bad
  obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,amp⟩ a 0
  simp only [add_zero] at hp
  let d := numericalDimension X
  have eq : p.comp (C (n:ℝ) * Polynomial.X) = C (chi P (n • a) : ℝ) * Polynomial.X ^ d := by
    apply agree_large 0
    intro t _
    rw [eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,hp,Nat.mul_comm,← smul_smul,
      symmetric_exponent (S := S) idx dg _ (ample_power P _ amp n hn)
        (by rw [map_nsmul,sym]) bad,eval_mul,eval_C,eval_pow,eval_X,Int.cast_mul,Int.cast_pow,
      Int.cast_natCast]
  have e := congrArg (fun q : Polynomial ℝ => q.eval (n:ℝ)⁻¹) eq
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have z : p.eval 1 = 0 := by simpa [not_ne_iff.mp nz] using hp 1
  simp only [eval_comp,eval_mul,eval_C,eval_X,mul_inv_cancel₀ hn',z,eval_pow] at e
  exact mul_ne_zero (Int.cast_ne_zero.mpr bad) (pow_ne_zero _ (inv_ne_zero hn')) e.symm

include D idx in
theorem ample_index_homogeneous (dg : threeDegree X) (a : A) (amp : ample (P.rep a))
    (n : ℕ) (hn : 0 < n) :
    chi P (n • a) = chi P a * (n:ℤ)^numericalDimension X := by
  obtain ⟨b,f,sym,am⟩ := symmetric_choice D a
  have eq := symmetric_ray (S := S) idx dg _ (am amp) sym n hn
  rw [nsmul_add,add_comm (n • a),chi_fixed D ⟨_,amp⟩ _ (n • b) (fun x => by rw [map_nsmul,f]),
    add_comm a b,chi_fixed D ⟨_,amp⟩ _ b f] at eq
  exact eq

include D idx in
theorem index_homogeneous (dg : threeDegree X) (h : A) (amp : ample (P.rep h)) :
    homogeneous P := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  intro a
  obtain ⟨m,large⟩ := large_ample P h a amp
  have pos (n : ℕ) (hn : 0 < n) : chi P (n • a) = chi P a * (n:ℤ)^numericalDimension X := by
    obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,amp⟩ (n • h) (n • a)
    obtain ⟨q,hq⟩ := euler_line (P := P) ⟨_,amp⟩ h a
    have e : p = q * C ((n:ℝ)^numericalDimension X) := by
      apply agree_large m
      intro t ht
      rw [hp,eval_mul,eval_C,hq,smul_comm t n h,← nsmul_add]
      exact_mod_cast ample_index_homogeneous D idx dg _ (large t ht) n hn
    have t := hp 0
    rw [e,eval_mul,eval_C,hq,zero_smul,zero_add,zero_smul,zero_add] at t
    exact_mod_cast t.symm
  obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,amp⟩ a 0
  simp only [add_zero] at hp
  have eq : p = C (chi P a:ℝ) * Polynomial.X ^ numericalDimension X := by
    apply agree_large 1
    intro n hn
    rw [hp,eval_mul,eval_C,eval_pow,eval_X]
    exact_mod_cast pos n hn
  intro n
  have t := hp n
  rw [eq,eval_mul,eval_C,eval_pow,eval_X] at t
  exact_mod_cast t.symm

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.index_homogeneous
