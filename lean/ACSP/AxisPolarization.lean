import ACSP.QuotientCurveAxes

/-! # Polarizations from restrictions to the curve axes -/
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

variable [DecidableEq J] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
open AlgebraicGeometry CategoryTheory MonObj ProjectivePair.Cech
open ProjectivePair.Cech.PicardSystem ProjectivePair.Cech.LocalFrameMap
variable {A C : Type} [AddCommGroup A] [AddCommGroup C]
    {Z E : Over (Spec (CommRingCat.of k))} [GrpObj Z] [GrpObj E]
    [IsProper Z.hom] [AlgebraicGeometry.IsIntegral Z.left]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    (w : Omega k)
    (v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (P : PicardSystem Z.left A) (embed : q.Dual →+ A)
    {u : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} (O : OriginClass u R)
set_option maxHeartbeats 4500000

attribute [local instance] PicardProducts.c PicardProducts.a
variable {q w v P embed O} (D : CurveAxes q w v P embed O)
    (S : PicardProducts Z) (T : PicardProducts E)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
variable (inj : Function.Injective embed)
    (onto : ∀ c : A, (∀ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z, P.pullClass P (rightTranslate y).left c = c) →
      c ∈ embed.range)

include D S T inj onto in
theorem CurveAxes.polar (a : A) :
    ∃ h : q.HomDual w, q.adjoint w h = h ∧ ∀ x : X,
      P.pullClass P (rightTranslate (v (.ofAdd (x+x)))).left a - a =
        embed ((q.dualMaps w).ev h x) := by
  obtain ⟨f,tr⟩ := difference_to_dual v P S embed inj onto a
  obtain ⟨m,s,e⟩ := w.double_matrix _ (D.traces S T a f tr)
  obtain ⟨h,sym,eq⟩ := q.symmetric_lift w f m s e
  refine ⟨h,sym,fun x => ?_⟩
  rw [tr,eq,AddMonoidHom.add_apply,map_add f]

include D T in
theorem CurveAxes.families (inj : Function.Injective embed)
    (onto : ∀ c : A, (∀ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z, P.pullClass P (rightTranslate y).left c = c) →
      c ∈ embed.range)
    (family : ∀ h : q.HomDual w, ∃ b : S.C,
      (∀ x : X, S.double.pairValue P b (𝟙 Z) (toBase Z ≫ v (.ofAdd x)) =
        embed ((q.dualMaps w).ev h x)) ∧
      (∀ x : X, S.double.pairValue P b (toBase Z ≫ v (.ofAdd x)) (𝟙 Z) =
        embed ((q.dualMaps w).ev (q.adjoint w h) x))) :
    DoubledFamilies v (q.dualMaps w).ev (q.adjoint w) embed P S where
  inj := inj
  polar := D.polar S T inj onto
  family := family

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
