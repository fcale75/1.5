import ACSP.DualPowerEntry
import ACSP.ProductPolarMatrix
import ACSP.QuotientCurveAxes

/-! # The polarization formula on every coordinate subpower

The only normalization on the subpower is the entrywise definition of
its own polarization using the product principal polarization. -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
variable [Fintype J] [IsAlgClosed k]

variable [DecidableEq J] (w : Omega k)
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]


open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech
open ProjectivePair.Cech.PicardSystem ProjectivePair.Cech.LocalFrameMap Index
variable {A C D L : Type} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
    {E Z Y : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Z] [GrpObj Y]
    {v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)}
    {P : PicardSystem Z.left A} {embed : q.Dual →+ A}
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} {O : OriginClass u R}
    {q w} (axes : CurveAxes q w v P embed O)
    (S : AddSubgroup (q.HomDual w)) (half : X →+ X)
    (twice : ∀ h, h + h ∈ S) (law : ∀ x, half x + half x = x)
local notation "dual" => DualMaps.halves (TateQuotient.dualMaps q w) S half twice law
set_option maxHeartbeats 3900000

theorem CurveAxes.polar_matrix (a : A) (h : S)
    (tr : ∀ x, P.pullClass P (rightTranslate (v (.ofAdd x))).left a - a =
      embed ((dual).ev h x)) :
    polarMatrix O P w axes.axis a (q.isogeny.degree • (dual).matrix h) := by
  intro i j
  refine ⟨_,?_,q.pull_half_entry w S half twice law h i j⟩
  intro x
  rw [axisDifference,axes.points,tr,axes.dual]
  rfl

theorem CurveAxes.columns (a : A) (h : S)
    (tr : ∀ x, P.pullClass P (rightTranslate (v (.ofAdd x))).left a - a =
      embed ((dual).ev h x))
    (Q : PicardSystem Y.left D) (β : L → (E ⟶ Y)) (p : Y ⟶ Z) [IsMonHom p]
    (idx : L → J) (comm : ∀ i, β i ≫ p = axes.axis (idx i)) (M : Matrix L L Rational)
    (norm : polarMatrix O Q w β (P.pullClass Q p.left a) M) :
    let g := factorColumns idx B.index
    M = gᴴ * (dual).matrix h * g := by
  intro g
  have eq := norm.unique ((axes.polar_matrix S half twice law a h tr).pull Q β p idx comm)
  rw [eq]
  apply Matrix.ext
  intro i j
  rw [column_restriction,Matrix.submatrix_apply,Matrix.smul_apply]
  change (B.index * B.index) • (dual).matrix h (idx i) (idx j) = _
  rw [nsmul_eq_mul,Nat.cast_mul,_root_.mul_assoc,_root_.mul_assoc,(Nat.cast_commute B.index
    ((dual).matrix h (idx i) (idx j))).eq]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
