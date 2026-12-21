import ACSP.PolarProjection
import ACSP.PowerRiemannRoch

/-! # Identifying the individual principal classes in the endomorphism ring -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve Hermitian.QuaternionModel.Hamilton Matrix
open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech PicardSystem LocalFrameMap
open scoped Classical Quaternion
noncomputable section
variable {k A C D L : Type} [Field k] [CharP k 2]
    [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
    {E Y Z : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y] [GrpObj Z]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R)
    (P : PicardSystem Z.left A) (Q : PicardSystem Y.left D)
    (w : Omega k)
set_option maxHeartbeats 2200000


open Index
variable [Fintype L] [DecidableEq L] {H : Type} [Ring H] {incl : Matrix L L ℤ →+* H}
    (data : PowerRR incl D) (ρ : H →+* Matrix L L Rational)
    (inj : Function.Injective ρ)
    (compat : ∀ T, ρ (incl T) =
      (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix T))

include inj compat in
theorem polarMatrix.principal [IsAlgClosed k] (β : L → (E ⟶ Y))
    (norm : ∀ b, polarMatrix O Q w β b (ρ (data.polar b)))
    (j : L) (p : Y ⟶ E) [IsMonHom p]
    (rel : ∀ i, β i ≫ p = if i = j then 𝟙 E else 1) :
    data.polar (R.pullClass Q p.left O.base) = incl (Matrix.single j j 1) := by
  apply inj
  rw [(norm _).unique (polarMatrix.projection O Q w β j p rel),compat]
  apply Matrix.ext
  intro a b
  simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.single_apply,apply_ite]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
