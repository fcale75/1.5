import ACSP.PrincipalDegreeOne
import ACSP.EulerDilationDegree

/-! # The Euler polynomial for a curve has at most one positive root
when its constant term is nonzero. This follows directly from the index theorem. -/
namespace ACSP.CurveDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical TensorProduct
variable {k : Type} [Field k] [IsAlgClosed k]
set_option maxHeartbeats 2400000
open MonObj Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Index
open Arithmetic.Dihedral Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsCommMonObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {A : Type} [AddCommGroup A] (P : PicardSystem E.left A) (S : PicardProducts E)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

omit [IsAlgClosed k] [IsProper E.hom] [IsCommMonObj E] [AlgebraicGeometry.IsIntegral E.left] in
theorem index_bound {D : AbelianInvariants k} (one : D.dim E = 1)
    (U : AbelianIndexLaw D E) (a : A) (pr : D.principal (X := E) (P.rep a))
    (q : Polynomial ℝ) (eq : ∀ n : ℕ, q.eval (n:ℝ) =
      (coherentEuler E.hom (D.dim E) (P.rep (n • a + -a)) : ℝ))
    (h0 : q.eval 0 ≠ 0) : positiveRoots q ≤ 1 := by
  by_contra! h
  have van := U.index P a (U.principal_ample _ pr) (-a) q eq h0
  apply h0
  have e := eq 0
  rw [Nat.cast_zero,zero_smul,zero_add] at e
  rw [e,Int.cast_eq_zero,coherentEuler]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range,one] at hi
  have := U.finite _ (P.line (-a)) i
  rw [(dimension_zero E.hom (P.rep (-a)) i).mpr (van i (by omega)),Nat.cast_zero,mul_zero]

end
end ACSP.CurveDegree
