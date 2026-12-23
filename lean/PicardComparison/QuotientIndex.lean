import ACSP.AmpleCoverRR
import ACSP.EulerDeckDegree
import ACSP.CurvePowerPoints

/-! # The index on an étale quotient

The two Euler polynomials have proportional squares. This already identifies
the roots with multiplicities, before we know the factor of proportionality.
Vanishing in the other degrees therefore descends by any splitting of pullback.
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

omit [GrpObj X] [GrpObj Y] [IsProper X.hom] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [CharP k 2] [IsAlgClosed k] in
theorem proportional_squares {p q : Polynomial ℝ} {c : ℝ} (ne : c ≠ 0)
    (eq : q^2 = Polynomial.C c * p^2) (nz : p.eval 0 ≠ 0) :
    q.eval 0 ≠ 0 ∧ positiveRoots q = positiveRoots p := by
  constructor
  · have t := congrArg (fun a : Polynomial ℝ => a.eval 0) eq
    simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_C] at t
    intro z
    rw [z,zero_pow (by decide : (2 : ℕ) ≠ 0)] at t
    exact (mul_ne_zero ne (pow_ne_zero 2 nz)) t.symm
  · have t := congrArg Polynomial.roots eq
    rw [Polynomial.roots_C_mul _ ne,Polynomial.roots_pow,Polynomial.roots_pow,two_smul,two_smul] at t
    have e := congrArg (fun a : Multiset ℝ => (a.filter (0 < ·)).card) t
    simp only [Multiset.filter_add,Multiset.card_add] at e
    unfold positiveRoots
    omega

open ACSP.TwoLines.FiniteKernel Inversion.HamiltonCurve

theorem odd_power_cover {J : Type} (v : Multiplicative (J → Points k) ≃* (pt ⟶ X))
    (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left] :
    Odd (degree f.left) := by
  have ne := (degree_pos f.left).ne'
  rw [← deck_degree f] at ne ⊢
  have := Nat.finite_of_card_ne_zero ne
  let := Fintype.ofFinite (deckSubgroup f)
  rw [Nat.card_eq_fintype_card]
  apply Nat.not_even_iff_odd.mp
  intro even
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card 2 (even_iff_two_dvd.mp even)
  have h : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
  have e : v.symm x.val * v.symm x.val = 1 := by
    rw [← map_mul,← Subgroup.coe_mul,← pow_two,h,Subgroup.coe_one,map_one]
  have z : x = 1 := by
    apply Subtype.ext
    apply v.symm.injective
    rw [Subgroup.coe_one,map_one]
    apply Multiplicative.toAdd.injective
    funext j
    exact HamiltonCurve.two _ (congrArg (fun t : Multiplicative (J → Points k) => t.toAdd j) e)
  rw [z,orderOf_one] at hx
  contradiction

include D E in
theorem quotient_index_vanishing (cx : ClassicalCohomology X)
    (ry : ampleRR E) (f : X ⟶ Y) [IsFinite f.left] [Etale f.left] [Surjective f.left]
    (descend : ∀ b : B, ∀ i : ℕ, Subsingleton (sheafCohomology
      (P.rep (Q.pullClass P f.left b)) i) → Subsingleton (sheafCohomology (Q.rep b) i))
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (h : B) (amp : ample (Q.rep h)) (b : B) (p : Polynomial ℝ)
    (hp : ∀ n : ℕ, p.eval (n:ℝ) = (chi Q (n • h + b) : ℝ))
    (nz : p.eval 0 ≠ 0) (i : ℕ) (ne : i ≠ positiveRoots p) :
    Subsingleton (sheafCohomology (Q.rep b) i) := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have dim : numericalDimension X = numericalDimension Y := congrArg
    (fun a : WithBot ℕ∞ => (a.unbotD 0).toNat) (finite_dimension f.left)
  obtain ⟨c,ratio⟩ := polar_degree_ratio D E cx dim f
  obtain ⟨t,ht⟩ := D.nonzero_pull Q cx a pr sym f
  have nc : c ≠ 0 := by
    intro z
    have e := ratio t
    rw [z,zero_mul] at e
    exact ht (sq_eq_zero_iff.mp e)
  have up := ample_finite_pull Q P f.left h amp
  obtain ⟨q,hq⟩ := cx.polynomial P _ up (Q.pullClass P f.left b)
  obtain ⟨m,large⟩ := large_ample Q h b amp
  have eq : q ^ 2 = Polynomial.C (c:ℝ) * p ^ 2 := by
    apply agree_large m
    intro n hn
    rw [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,hq,hp,
      ← map_nsmul,← map_add]
    have l := ratio (n • h + b)
    rw [← ry _ (large n hn)] at l
    unfold chi at l ⊢
    exact_mod_cast l
  obtain ⟨nq,same⟩ := proportional_squares (by exact_mod_cast nc) eq nz
  exact descend b i (cx.index P _ up _ q hq nq i (same ▸ ne))

end
end ACSP.Polarization
#print axioms ACSP.Polarization.quotient_index_vanishing
#print axioms ACSP.Polarization.odd_power_cover
