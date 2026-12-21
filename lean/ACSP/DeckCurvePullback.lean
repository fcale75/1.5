import ACSP.DeckCoordinateValue

/-! # Reducing a coordinate character to one elliptic curve -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
open AlgebraicGeometry CategoryTheory MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)
set_option maxHeartbeats 1800000

variable {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
    (u : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A))
    (v : OddPlace F) (z : standardGroup (I := I) v)

variable [Fintype J] [DecidableEq J] [IsAlgClosed k]

def curveValues {C : Over (Spec (CommRingCat.of k))} [GrpObj C]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    (P : Points k → C.left.Modules) : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (odd : Odd p) (x y : Points k), p^n • x = 0 → p^n • y = 0 →
    ∀ a : Additive kˣ, Pole.divisorValue (p^n) x y a →
      DeckValue.atPoint c ⟨p^n,odd.pow⟩ (P x) y a.toMul

def CurveComparison (U : q.Dual → A.left.Modules) : Prop :=
  ∃ (C : Over (Spec (CommRingCat.of k))) (_ : GrpObj C)
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C))
    (P : Points k → C.left.Modules),
    curveValues c P ∧ ∀ s : J, ∃ r : A ⟶ C, IsMonHom r ∧
      (∀ x, u (.ofAdd x) ≫ r = c (.ofAdd (q.isogeny.toPower x s))) ∧
      ∀ x, Nonempty ((Scheme.Modules.pullback r.left).obj (P x) ≅ U (q.dualCoordinate s x))

variable [IsCommMonObj A]

theorem stable_coordinate {U : q.Dual → A.left.Modules}
    (comp : q.CurveComparison u U) (s : J) {p n : ℕ} [Fact p.Prime]
    (odd : Odd p) {x : Points k} (hp : p^n • x = 0) :
    q.stable u v z (U (q.dualCoordinate s x)) (q.test v z (q.dualCoordinate s x)) := by
  obtain ⟨C,hC,c,P,formula,maps⟩ := comp
  obtain ⟨r,hr,pt,pull⟩ := maps s
  let j : OddIndex := ⟨p^n,odd.pow⟩
  have d := q.coordinate_divisor v z s odd hp
  have t := formula p n odd x _ hp (q.coordinate_killed v z s j) _ d
  exact q.stable_of_level u v z (j := j)
    (t.map r (pull x).some (pt _) (q.divided_killed v z j))

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
