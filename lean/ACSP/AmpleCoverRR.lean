import ACSP.AmpleInputs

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

include D in
theorem polar_degree_ratio (cx : ClassicalCohomology X)
    (dim : numericalDimension X = numericalDimension Y) (f : X ⟶ Y) :
    ∃ c : ℤ, ∀ b : B,
      chi P (Q.pullClass P f.left b)^2 = c * (degree (E.polar b).left : ℤ) := by
  obtain ⟨g,hg,x,rfl⟩ := translate_hom f
  refine ⟨(degree g.left : ℤ) * degree (D.dual E g).left,fun b => ?_⟩
  unfold chi
  rw [cx.rr P S D,Over.comp_left,Q.pull_comp Q P,D.polar_pull E,← Category.assoc,
    FiniteDegree.multiply (dim.trans E.dimension.symm) (E.dimension.trans (dim.symm.trans D.dimension.symm)),
    FiniteDegree.multiply dim E.dimension.symm,E.polar_translate,Nat.cast_mul,Nat.cast_mul]
  ring

include D in
theorem transfer_rr (cx : ClassicalCohomology X) (cy : AmpleLaws Y)
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (finite : ∀ n : ℕ, 0 < n → IsFinite ((𝟙 X)^n : X ⟶ X).left) (b : B) :
    chi Q b ^ 2 = (degree (E.polar b).left : ℤ) := by
  have := PrimeProduct.commutes X 2
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have dim : numericalDimension X = numericalDimension Y := congrArg
    (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
  obtain ⟨c,ratio⟩ := polar_degree_ratio D E cx dim f
  obtain ⟨t,ne⟩ := D.nonzero_pull Q cx a pr sym f
  have nc : c ≠ 0 := by
    intro z
    have e := ratio t
    rw [z,zero_mul] at e
    exact ne (sq_eq_zero_iff.mp e)
  obtain ⟨h,_,_,amp,_⟩ := reverse_ample P Q S a pr.1 sym finite f
  obtain ⟨m,large⟩ := large_ample Q h b amp
  obtain ⟨p,hp⟩ := euler_line (P := P) ⟨_,pr.1⟩
    (Q.pullClass P f.left h) (Q.pullClass P f.left b)
  obtain ⟨q,hq⟩ := euler_line (P := Q) ⟨_,amp⟩ h b
  have e : p ^ 2 = Polynomial.C (c:ℝ) * q ^ 2 := by
    apply agree_large m
    intro n hn
    rw [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,hp,hq,
      ← map_nsmul,← map_add]
    have l := ratio (n • h + b)
    rw [← cy.rr Q T E _ (large n hn)] at l
    exact_mod_cast l
  have t := congrArg (fun r : Polynomial ℝ => r.eval (0:ℝ)) e
  change (p^2).eval (0:ℝ) = (Polynomial.C (c:ℝ)*q^2).eval (0:ℝ) at t
  rw [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    ← Nat.cast_zero (R := ℝ),hp,hq,zero_smul,zero_add,zero_smul,zero_add] at t
  apply mul_left_cancel₀ nc
  rw [← ratio b]
  exact_mod_cast t.symm

end
end ACSP.Polarization
