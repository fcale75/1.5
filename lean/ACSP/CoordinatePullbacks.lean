import ACSP.PolarFactorColumns

/-! # Coordinate restrictions common to all elliptic powers -/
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


variable [IsProper E.hom] [IsReduced E.left] [IsProper Z.hom]

def coordinatePullbacks
    (q : TateQuotient B X) (w : Omega k)
    (v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (P : PicardSystem Z.left A) (O : OriginClass u R) (H : A → Matrix J J Rational) : Prop :=
  ∀ {L D : Type} [AddCommGroup D] {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    (Q : PicardSystem Y.left D) (β : L → (E ⟶ Y)) (p : Y ⟶ Z) [IsMonHom p]
    (idx : L → J)
    (_ : ∀ i x, u (.ofAdd x) ≫ β i ≫ p = v (.ofAdd (q.φ (Pi.single (idx i) x))))
    (M : D → Matrix L L Rational) (_ : ∀ b, polarMatrix O Q w β b (M b)) (a : A),
    let g := factorColumns idx B.index
    M (P.pullClass Q p.left a) = gᴴ * H a * g

include axes in
theorem CurveAxes.pullbacks (hom : A →+ S) {invC : A →+ A}
    (reps : PicardRepresentatives v P.rep invC (fun a => embed.comp ((dual).ev (hom a)))) :
    coordinatePullbacks q w v P O (fun a => (dual).matrix (hom a)) := by
  intro L D _ Y _ Q β p _ idx act M norm a
  exact axes.columns_of_points S half twice law hom reps Q β p idx act M norm a

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
