import ACSP.RelativePolarizationMatrix

/-! # Riemann–Roch for the principal product gives the degree identity on matrices -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair.Cech LocalFrameMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
open scoped Classical
variable {k J A B : Type} [Field k]
    [AddCommGroup A] [AddCommGroup B] [Fintype J] [DecidableEq J]
    {E P : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
set_option maxHeartbeats 2600000
open PicardSystem
variable {R : PicardSystem E.left B} (O : OriginClass c R)
    (Q : PicardSystem P.left A) (p : J → (P ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : J => E) P p))
open Inversion.Index
variable {I : Type} [Fintype I] [DecidableEq I] (e : J ≃ I)
    [CharP k 2] [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [IsProper P.hom] [IsReduced P.left] (T : PicardProducts E)

/-- Riemann–Roch relative to a principal polarization H.
The degree here belongs to a morphism of varieties, with value
zero if the morphism is not an isogeny. -/
structure PrincipalRR (Q : PicardSystem P.left A) (H : A)
    (degree : (P ⟶ P) → ℕ) (dim : ℕ) where
  polar : A → (P ⟶ P)
  [hom : ∀ a, IsMonHom (polar a)]
  translation : ∀ a, relativePolarization Q H a (polar a)
  rr : ∀ a, coherentEuler P.hom dim (Q.rep a) ^ 2 = (degree (polar a) : ℤ)

attribute [local instance] PrincipalRR.hom

variable (D : PowerDegree p)
    (V : PrincipalRR Q (powerOrigin O Q p) D.deg (Fintype.card J))

include T in
def PrincipalRR.matrixData : PowerRR (integerEnd c I) A where
  δ := degreeOnMatrices c p prod e D
  diag := degreeOnMatrices_diagonal c p prod e D
  polar := AddMonoidHom.mk' (fun a => axisMatrix c p prod e (V.polar a))
    (axisMatrix_add O Q p prod e V.polar V.translation T)
  principal := powerOrigin O Q p
  product_eq := axisMatrix_principal O Q p prod e V.polar V.translation
  χ a := coherentEuler P.hom (Fintype.card J) (Q.rep a)
  rr a := by
    have eq := realizeMatrix_unique c p prod e _ (V.polar a)
      (axisMatrix_action c p prod e (V.polar a))
    change _ = (D.deg (realizeMatrix c p prod e (axisMatrix c p prod e (V.polar a))) : ℤ)
    rw [← eq]
    exact V.rr a

theorem PrincipalRR.entries (a : A) (i j : I) (x : Points k) :
    axisDifference (u := c) (R := R) Q a (axis p prod (e.symm i)) (axis p prod (e.symm j)) x =
      O.delta (((V.matrixData O Q p prod e T D).polar a i j).val x) :=
  relative_axis O Q p prod (V.translation a) _ _ _

theorem PrincipalRR.agrees (r : Matrix I I (curveEnd c)) (f : P ⟶ P) [IsMonHom f]
    (h : endAction c p prod f = matrixOnPoints (r.submatrix e e)) :
    D.deg f = (V.matrixData O Q p prod e T D).δ r :=
  congrArg D.deg (realizeMatrix_unique c p prod e r f h)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
