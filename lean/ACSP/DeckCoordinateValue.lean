import ACSP.DeckTateLevels
import ACSP.DualPrimaryCoordinates
import ACSP.DualDifferentPrimes
import ACSP.CurveWeilValue

/-! # The test on one coordinate is the divisor pairing at its own level -/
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

variable (v : OddPlace F) (z : standardGroup (I := I) v)
    [Fintype J] [DecidableEq J] [IsAlgClosed k]

omit [Fintype J] [DecidableEq J] [IsAlgClosed k] in
theorem coordinate_killed (s : J) (j : OddIndex) :
    j.n • q.isogeny.toPower (q.divided v z j) s = 0 := by
  exact congrFun (show j.n • q.isogeny.toPower (q.divided v z j) = 0 by
    rw [← map_nsmul,q.divided_killed,map_zero]) s

theorem coordinate_divisor (s : J) {p n : ℕ} [Fact p.Prime] (odd : Odd p)
    {P : Points k} (hp : p^n • P = 0) :
    Pole.divisorValue (p^n) P (q.isogeny.toPower (q.divided v z ⟨p^n,odd.pow⟩) s)
      (q.test v z (q.dualCoordinate s P)) := by
  let j : OddIndex := ⟨p^n,odd.pow⟩
  apply (Pole.value_level odd hp (q.coordinate_killed v z s j) _).mpr
  by_cases eq : v.p = p
  · subst p
    rw [q.test_coordinate,q.coordinate_pair v s hp z]
    have a : q.divided v z ⟨v.p^n,v.odd.pow⟩ = q.part v n z := by
      change q.component v (((v.p^n : ℕ) : FieldAt v)⁻¹ • z.val) =
        q.component v (((v.p:FieldAt v)^n)⁻¹ • z.val)
      rw [Nat.cast_pow]
    rw [a]
  obtain ⟨m,b⟩ := v.clear_vector (j.rep z.val)
  have h2 : v.p^m • q.divided v z j = 0 := by
    rw [divided,← map_nsmul,q.component_zero]
    exact b
  have co := ((Nat.coprime_primes v.prime (Fact.out : p.Prime)).mpr eq).pow m n
  have dv : addOrderOf (q.divided v z j) ∣ 1 := by
    rw [← co.gcd_eq_one]
    exact Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h2)
      (addOrderOf_dvd_of_nsmul_eq_zero (q.divided_killed v z j))
  have t : q.divided v z j = 0 := by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp dv)
  have h : p^n • (Pi.single s P : J → Points k) = 0 := by
    funext i
    by_cases e : i = s <;> simp [e,hp]
  change q.dualReturn (Pi.single s P) v z =
    ((polynomialSections k p odd).level n).pair P (q.isogeny.toPower (q.divided v z j) s)
  rw [q.dual_away v eq h,t,map_zero,Pi.zero_apply]
  have e := ((polynomialSections k p odd).level n).add_right (x := P) hp (smul_zero _) (smul_zero _)
  rw [add_zero] at e
  exact (add_left_cancel (e.symm.trans (add_zero _).symm)).symm

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
