import ACSP.EtaleInputs

/-! # Comparing two downstairs Euler polynomials after pulling back -/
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

theorem equal_dilations {p q : Polynomial ℝ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (same : ∀ t : ℕ, p.eval ((n*t : ℕ) : ℝ) = q.eval ((m*t : ℕ) : ℝ)) :
    positiveRoots p = positiveRoots q := by
  have eq : quotientPolynomial p n 1 = quotientPolynomial q m 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨t,rfl⟩
    simp only [Set.mem_ofPred_eq,quotientPolynomial,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_comp,Polynomial.eval_X,← Nat.cast_mul,same]
  rw [← quotient_index p hn (Nat.zero_lt_one),eq,quotient_index q hm Nat.zero_lt_one]

theorem EtaleInputs.compare_index (laws : EtaleInputs k) (P : PicardSystem X.left A)
    (Q : PicardSystem Y.left B) (f : X ⟶ Y) (fin : IsFinite f.left) (et : Etale f.left)
    (sur : Surjective f.left) (h : A) (a : B) (n : ℕ) (hn : 0 < n) (amp : ample (Q.rep a))
    (ha : Q.pullClass P f.left a = n • h) (c : B) (m : ℕ) (hm : 0 < m)
    (hc : Q.pullClass P f.left c = m • h) (b : B) (p : Polynomial ℝ)
    (hp : ∀ t : ℕ, p.eval (t:ℝ) =
      (coherentEuler Y.hom (numericalDimension Y) (Q.rep (t • c + b)) : ℝ))
    (nz : p.eval 0 ≠ 0) (i : ℕ) (ne : i ≠ positiveRoots p) :
    Subsingleton (sheafCohomology (Q.rep b) i) := by
  obtain ⟨q,hq⟩ := (laws.index Y).polynomial Q a amp b
  have same (t : ℕ) : p.eval ((n*t : ℕ) : ℝ) = q.eval ((m*t : ℕ) : ℝ) := by
    rw [hp,hq]
    apply congrArg (Int.cast : ℤ → ℝ)
    have pos : (degree f.left : ℤ) ≠ 0 := by exact_mod_cast (degree_pos f.left).ne'
    apply mul_left_cancel₀ pos
    rw [← laws.scale_class P Q f fin et sur,← laws.scale_class P Q f fin et sur,
      map_add,map_add,map_nsmul,map_nsmul,hc,ha,smul_smul,smul_smul]
    rw [show n*t*m = m*t*n by ring]
  have e := same 0
  simp only [Nat.mul_zero,Nat.cast_zero] at e
  rw [equal_dilations hn hm same] at ne
  exact (laws.index Y).index Q a amp b q hq (e ▸ nz) i ne

end
end ACSP.Polarization
