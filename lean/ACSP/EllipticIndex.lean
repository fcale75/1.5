import ACSP.PolarPrincipal
import ACSP.QuotientPicardFunctors

/-! # Index data intrinsic to a power of the elliptic curve

The polarization is read on the coordinate axes of the power.
There is no comparison with a polarization on the quotient here. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module MonObj
open Hermitian Hermitian.QuaternionModel
noncomputable section
open LocalFrameMap Index Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
open ACSP.Inversion.Integrality
open ACSP.Arithmetic.HamiltonSplit
open TateQuotient HamiltonCurve PicardSystem

variable {k L C : Type} [Field k] [CharP k 2] [Fintype L] [DecidableEq L] [AddCommGroup C]
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {P : PicardSystem E.left C}

structure EllipticIndex (O : OriginClass u P) (w : Omega k)
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y] (β : L → (E ⟶ Y))
    (Z : Over (Spec (CommRingCat.of k))) where
  R : Type
  Pic : Type
  [ringR : Ring R]
  [groupPic : AddCommGroup Pic]
  incl : Matrix L L ℤ →+* R
  data : PowerRR incl Pic
  ρ : R →+* Matrix L L Rational
  inj : Function.Injective ρ
  compat : ∀ A, ρ (incl A) =
    (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix A)
  index : RepresentedIndex Y Z data
  entries : ∀ a, polarMatrix O index.power w β a (ρ (data.polar a))

attribute [local instance] EllipticIndex.ringR EllipticIndex.groupPic
variable {O : OriginClass u P} {w : Omega k}
    {Y Z : Over (Spec (CommRingCat.of k))} [GrpObj Y] {β : L → (E ⟶ Y)}
    (V : EllipticIndex O w β Z)

theorem EllipticIndex.principal [IsAlgClosed k] (j : L)
    (p : Y ⟶ E) [IsMonHom p] (rel : ∀ i, β i ≫ p = if i = j then 𝟙 E else 1) :
    V.data.polar (P.pullClass V.index.power p.left O.base) = V.incl (Matrix.single j j 1) :=
  polarMatrix.principal O V.index.power w V.data V.ρ V.inj V.compat β V.entries j p rel

end
end ACSP.Inversion.ProjectivePair.Cech
