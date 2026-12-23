import EulerScale

/-! # A single value fixes the normalization on a quotient

The scaling of squares is already proved. One nonzero example of the
Riemann–Roch identity on the target determines the degree multiplier,
and hence proves the identity on every class there.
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

def oneValue (E : DualVariety Q T) : Prop :=
  (∃ b : B, chi Q b ≠ 0) → ∃ b : B, chi Q b ≠ 0 ∧ chi Q b ^ 2 = (degree (E.polar b).left : ℤ)

include E in
theorem oneValue_of_ample (hy : HasAmple Y) (rr : ampleRR E) : oneValue E := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  rintro ⟨b,nz⟩
  obtain ⟨_,G,_,R,c,_,g⟩ := hy
  obtain ⟨h,⟨i⟩⟩ := Q.onto (R.rep c) (R.line c)
  have ah : ample (Q.rep h) := ⟨G,_,R,c,⟨i.symm⟩,g⟩
  obtain ⟨m,hm⟩ := large_ample Q h b ah
  obtain ⟨p,hp⟩ := euler_line (P := Q) ⟨_,ah⟩ h b
  have pn : p ≠ 0 := by
    intro z
    have t := hp 0
    rw [z,eval_zero,zero_smul,zero_add] at t
    exact nz (Int.cast_eq_zero.mp t.symm)
  obtain ⟨n,⟨ne,_⟩,big⟩ := ((large_twist pn).and (eventually_ge_atTop m)).exists
  rw [hp,Ne,Int.cast_eq_zero] at ne
  exact ⟨_,ne,rr _ (hm n big)⟩

include D E cx odd in
theorem rr_of_oneValue (hy : HasAmple Y)
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (sample : oneValue E) (b : B) : chi Q b ^ 2 = (degree (E.polar b).left : ℤ) := by
  have dim : numericalDimension X = numericalDimension Y := congrArg
    (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
  obtain ⟨c,ratio⟩ := polar_degree_ratio D E cx dim f
  have scale := scale_square D E cx f odd hy a pr sym
  have prop (w : B) : (degree f.left : ℤ)^2 * chi Q w ^ 2 =
      c * (degree (E.polar w).left : ℤ) := (scale w).symm.trans (ratio w)
  obtain ⟨t,nt⟩ := D.nonzero_pull Q cx a pr sym f
  have non : chi Q t ≠ 0 := by
    intro z
    have h := scale t
    rw [z,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h
    exact nt (sq_eq_zero_iff.mp h)
  obtain ⟨w,nw,hw⟩ := sample ⟨t,non⟩
  have const : (degree f.left : ℤ)^2 = c := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nw)
    rw [prop,hw]
  have eq := prop b
  rw [← const] at eq
  exact mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast (degree_pos f.left).ne')) eq

end
end ACSP.Polarization
#print axioms ACSP.Polarization.rr_of_oneValue
