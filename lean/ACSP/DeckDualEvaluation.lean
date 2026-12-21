import ACSP.DeckCurvePullback

/-! # Evaluating the translation character on the whole dual -/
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

variable [Fintype J] [DecidableEq J] [Nonempty J] [IsAlgClosed k]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    [IsCommMonObj A] [IsProper A.hom] [AlgebraicGeometry.IsIntegral A.left]
    {P : Type} [AddCommGroup P] {E : P → A.left.Modules}
    {invC : P →+ P} {δ : P → (X →+ P)}

theorem weil_of_curve (w : Omega k) (embed : q.Dual →+ P)
    (reps : PicardRepresentatives u E invC δ)
    (comp : q.CurveComparison u (fun β => E (embed β))) :
    (q.dualMaps w).weilValue (X := A) q (fun β => E (embed β)) u := by
  intro j v n hn y hy e β _ a ha
  let z : standardGroup v := ⟨j.n • n,hn⟩
  have stableAll : q.stable u v z (E (embed β)) (q.test v z β) := by
    refine q.dual_induction (fun t => q.stable u v z (E (embed t)) (q.test v z t)) ?_ ?_ β
    · intro x y hx hy
      rw [map_add,map_add]
      exact stable.add q u v z reps hx hy
    · intro s p r prime odd x hp
      let _ : Fact p.Prime := ⟨prime⟩
      exact q.stable_coordinate u v z comp s odd hp
  have eq : q.divided v z j = y := by
    rw [hy,divided]
    change q.component v ((j.n:FieldAt v)⁻¹ • (j.n • n)) = _
    rw [← Nat.cast_smul_eq_nsmul (FieldAt v),inv_smul_smul₀ j.cast_ne]
  apply stable.compare q u v z stableAll (j := j)
  rw [eq]
  exact ⟨e,ha⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
