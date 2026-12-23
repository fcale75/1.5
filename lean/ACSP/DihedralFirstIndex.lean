import ACSP.DegreeOfPowerProduct

/-! # A nonzero first cohomology class determines the index

Use the index theorem already specified for Theorem A, in arbitrary
characteristic. It is unnecessary to compute roots of the polynomial.
-/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {C : Type} [AddCommGroup C] (Q : PicardSystem X.left C)
variable {D : AbelianInvariants k} (U : AbelianIndexLaw D X) {h : C}
    (principal : D.principal (X := X) (Q.rep h)) (a : C)

include U principal in
theorem first_concentration
    (ne : coherentEuler X.hom (D.dim X) (Q.rep a) ≠ 0)
    (nz : Nontrivial (sheafGroup X.hom (Q.rep a) 1)) :
    ∀ i : ℕ, i ≠ 1 → Subsingleton (sheafCohomology (Q.rep a) i) := by
  have amp := U.principal_ample _ principal
  obtain ⟨p,e⟩ := U.polynomial Q h amp a
  have e₀ := e 0
  rw [Nat.cast_zero,zero_smul,zero_add] at e₀
  have hp : p.eval 0 ≠ 0 := by rw [e₀]; exact_mod_cast ne
  have van := U.index Q h amp a p e hp
  have one : 1 = positiveRoots p := by
    by_contra bad
    have tr := (forgetGroup X.hom (Q.rep a) 1).subsingleton_congr.mpr (van 1 bad)
    exact not_nontrivial_iff_subsingleton.mpr tr nz
  exact fun i hi => van i (hi.trans_eq one)

include U principal in
theorem euler_from_first (pos : 0 < D.dim X)
    (ne : coherentEuler X.hom (D.dim X) (Q.rep a) ≠ 0)
    (nz : Nontrivial (sheafGroup X.hom (Q.rep a) 1)) :
    coherentEuler X.hom (D.dim X) (Q.rep a) = -(dimension X.hom (Q.rep a) 1 : ℤ) := by
  have van := first_concentration Q U principal a ne nz
  rw [coherentEuler,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · rw [pow_one,neg_one_mul]
  intro i _ hi
  have := U.finite _ (Q.line a) i
  rw [(dimension_zero X.hom (Q.rep a) i).mpr (van i hi),Nat.cast_zero,mul_zero]

end
end ACSP.Arithmetic.Dihedral
