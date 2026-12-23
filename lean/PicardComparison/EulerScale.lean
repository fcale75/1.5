import SymmetricScale
import QuotientIndex
import SymmetricLaws

/-! # Euler characteristic on every line bundle on an odd cover

First move an ample class into its symmetric representative. Polynomiality
extends the squared identity to all classes, even when both sides vanish.
-/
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

open Snapper

open Euler

open Filter Polynomial

variable (cx : ClassicalCohomology X) (f : X ⟶ Y) [IsFinite f.left] [Etale f.left]
    [Surjective f.left] (odd : Odd (degree f.left))

include D E cx odd in
theorem scale_square_ample (b : B) (amp : ample (Q.rep b))
    (nz : chi P (Q.pullClass P f.left b) ≠ 0) :
    chi P (Q.pullClass P f.left b)^2 = (degree f.left : ℤ)^2 * chi Q b ^ 2 := by
  have dim : numericalDimension X = numericalDimension Y := congrArg
    (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
  obtain ⟨c,ratio⟩ := polar_degree_ratio D E cx dim f
  obtain ⟨a,fix,sym,am⟩ := symmetric_choice E b
  have e : chi P (Q.pullClass P f.left (b+a))^2 = chi P (Q.pullClass P f.left b)^2 := by
    rw [ratio,ratio,polar_fixed_add E b a fix]
  have ne : chi P (Q.pullClass P f.left (b+a)) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0)] at e
    exact nz (sq_eq_zero_iff.mp e.symm)
  have eq := symmetric_scale D T cx f odd _ (am amp) sym ne
  rw [← e,eq,mul_pow,add_comm b,chi_fixed E ⟨_,amp⟩ _ _ fix]

omit [GrpObj X] [GrpObj Y] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left] [IsAlgClosed k] [CharP k 2] in
private theorem square_line {p q : Polynomial ℝ} (c : ℤ) (nz : p ≠ 0)
    (h : ∀ᶠ n : ℕ in atTop, p.eval (n:ℝ) ≠ 0 →
      p.eval (n:ℝ)^2 = (c:ℝ)^2 * q.eval (n:ℝ)^2) :
    p.eval 0 ^ 2 = (c:ℝ)^2 * q.eval 0 ^ 2 := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (h.and (large_twist nz))
  have e : p ^ 2 = C ((c:ℝ)^2) * q ^ 2 := by
    apply agree_large m
    intro n hn
    rw [eval_pow,eval_mul,eval_C,eval_pow]
    exact (hm n hn).1 (hm n hn).2.1
  rw [← eval_pow, e,eval_mul,eval_C,eval_pow]

include D E cx odd in
theorem scale_square (hy : HasAmple Y)
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a) (b : B) :
    chi P (Q.pullClass P f.left b)^2 = (degree f.left : ℤ)^2 * chi Q b ^ 2 := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  let u := Q.pullClass P f.left
  have line (h w : B) (ne : ∃ m : ℕ, chi P (u (m • h + w)) ≠ 0)
      (large : ∀ᶠ n : ℕ in atTop, chi P (u (n • h + w)) ≠ 0 →
        chi P (u (n • h + w))^2 = (degree f.left : ℤ)^2 * chi Q (n • h + w)^2) :
      chi P (u w)^2 = (degree f.left : ℤ)^2 * chi Q w^2 := by
    obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,pr.1⟩ (u h) (u w)
    obtain ⟨q,hq⟩ := euler_line (P := Q) hy h w
    simp only [← map_nsmul,← map_add] at hp
    obtain ⟨m,hm⟩ := ne
    have pn : p ≠ 0 := by
      intro z
      have eq := hp m
      rw [z,eval_zero] at eq
      exact hm (Int.cast_eq_zero.mp eq.symm)
    have e : p.eval 0 ^ 2 = ((degree f.left : ℤ):ℝ)^2 * q.eval 0 ^ 2 := by
      apply square_line _ pn
      filter_upwards [large] with n hn
      rw [hp,hq,Ne,Int.cast_eq_zero]
      intro t
      exact_mod_cast hn t
    rw [← Nat.cast_zero (R := ℝ),hp,hq,zero_smul,zero_add] at e
    exact_mod_cast e
  have nzcase (w : B) (nz : chi P (u w) ≠ 0) :
      chi P (u w)^2 = (degree f.left : ℤ)^2 * chi Q w^2 := by
    obtain ⟨_,G,_,R,c,_,g⟩ := hy
    obtain ⟨h,⟨i⟩⟩ := Q.onto (R.rep c) (R.line c)
    have ah : ample (Q.rep h) := ⟨G,_,R,c,⟨i.symm⟩,g⟩
    obtain ⟨m,hm⟩ := large_ample Q h w ah
    apply line h w ⟨0,by simpa using nz⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    exact scale_square_ample D E cx f odd _ (hm n hn)
  obtain ⟨t,nt⟩ := D.nonzero_pull Q cx a pr sym f
  apply line (t-b) b ⟨1,by rw [one_smul,sub_add_cancel]; exact nt⟩
  exact Eventually.of_forall fun _ => nzcase _

end
end ACSP.Polarization
#print axioms ACSP.Polarization.scale_square
