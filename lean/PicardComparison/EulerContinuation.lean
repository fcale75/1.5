import EulerComplement

/-! # Interpolation across the two possible zero loci

Prove the identity after multiplication by χ(L)χ(f*L). This removes
the two nonvanishing conditions without any positivity input. Then
cancel each factor as a polynomial, using a single nonzero value.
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
    (D : DualVariety P S) (idx : SymmetricIndex X)
attribute [local instance] PicardProducts.c PicardProducts.a DualVariety.grp
  DualVariety.proper DualVariety.integral DualVariety.groupW


private theorem cancel_along_lines (t f : A → ℤ)
    (pol : ∀ b a, ∃ p : Polynomial ℝ, ∀ n : ℕ, p.eval (n:ℝ) = (f (n • b + a) : ℝ))
    (pol' : ∀ b a, ∃ p : Polynomial ℝ, ∀ n : ℕ, p.eval (n:ℝ) = (t (n • b + a) : ℝ))
    (b : A) (nz : t b ≠ 0) (van : ∀ a, t a ≠ 0 → f a = 0) (a : A) : f a = 0 := by
  obtain ⟨p,hp⟩ := pol (b-a) a
  obtain ⟨q,hq⟩ := pol' (b-a) a
  have ne : q ≠ 0 := by
    intro z
    have e := hq 1
    rw [z,eval_zero,one_smul,sub_add_cancel] at e
    exact nz (Int.cast_eq_zero.mp e.symm)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (large_twist ne)
  have zero : p = 0 := by
    apply agree_large m
    intro n hn
    have h := (hm n hn).1
    rw [hq,Ne,Int.cast_eq_zero] at h
    rw [hp,van _ h,Int.cast_zero,eval_zero]
  have e := hp 0
  rw [zero,eval_zero,zero_smul,zero_add] at e
  exact Int.cast_eq_zero.mp e.symm

theorem continue_ample_scale (amp : HasAmple X) (u : A →+ A) (d : ℤ)
    (bound : ∀ a, ample (P.rep a) → chi P a ≠ 0 → chi P (u a) ≠ 0 →
      chi P (u a) = d * chi P a)
    (b : A) (nz : chi P b ≠ 0) (c : A) (nz' : chi P (u c) ≠ 0)
    (a : A) : chi P (u a) = d * chi P a := by
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have ax := amp
  obtain ⟨_,G,_,R,w,_,aw⟩ := amp
  obtain ⟨h,⟨i⟩⟩ := P.onto (R.rep w) (R.line w)
  have ah : ample (P.rep h) := ⟨G,_,R,w,⟨i.symm⟩,aw⟩
  let F (x : A) := chi P (u x) - d * chi P x
  have pol (v x : A) : ∃ p : Polynomial ℝ, ∀ n : ℕ, p.eval (n:ℝ) = (chi P (u (n • v + x)) : ℝ) := by
    obtain ⟨p,hp⟩ := euler_line (P := P) ax (u v) (u x)
    exact ⟨p,fun n => by rw [hp,map_add,map_nsmul]⟩
  have pf (v x : A) : ∃ p : Polynomial ℝ, ∀ n : ℕ, p.eval (n:ℝ) = (F (n • v + x) : ℝ) := by
    obtain ⟨p,hp⟩ := pol v x
    obtain ⟨q,hq⟩ := euler_line (P := P) ax v x
    exact ⟨p - C (d:ℝ)*q,fun n => by unfold F; rw [eval_sub,eval_mul,eval_C,hp,hq,Int.cast_sub,Int.cast_mul]⟩
  apply sub_eq_zero.mp
  refine cancel_along_lines (fun x => chi P (u x)) F pf pol c nz' ?_ a
  intro x nux
  let H (x : A) := F x * chi P (u x)
  have ph (v x : A) : ∃ p : Polynomial ℝ, ∀ n : ℕ, p.eval (n:ℝ) = (H (n • v + x) : ℝ) := by
    obtain ⟨p,hp⟩ := pol v x
    obtain ⟨q,hq⟩ := pf v x
    exact ⟨q*p,fun n => by unfold H; rw [eval_mul,hp,hq,Int.cast_mul]⟩
  suffices H x = 0 from (mul_eq_zero.mp this).resolve_right nux
  refine cancel_along_lines (chi P) H ph (fun v x => euler_line ax v x) b nz ?_ x
  intro z nz0
  obtain ⟨p,hp⟩ := ph h z
  obtain ⟨q,hq⟩ := euler_line (P := P) ax h z
  obtain ⟨m,hm⟩ := large_ample P h z ah
  have eq : p*q = 0 := by
    apply agree_large m
    intro n hn
    rw [eval_mul,hp,hq,eval_zero]
    unfold H F
    by_cases e : chi P (n • h + z) = 0
    · simp [e]
    by_cases e' : chi P (u (n • h + z)) = 0
    · rw [e',mul_zero,Int.cast_zero,zero_mul]
    rw [bound _ (hm n hn) e e',sub_self,zero_mul,Int.cast_zero,zero_mul]
  have e := congrArg (fun r : Polynomial ℝ => r.eval ((0:ℕ):ℝ)) eq
  simp only [eval_mul,hp,hq,zero_smul,zero_add,eval_zero,mul_eq_zero,Int.cast_eq_zero] at e
  exact e.resolve_right nz0

end
end ACSP.Polarization.Snapper
