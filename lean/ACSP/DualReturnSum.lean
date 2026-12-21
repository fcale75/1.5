import ACSP.DualReturnTest

/-! # The characters obtained by summing the coordinate pairings -/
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

variable [IsAlgClosed k] [Fintype J]

abbrev Characters (F I k : Type) [Field F] [NumberField F] [Field k] :=
  ∀ v : OddPlace F, standardGroup (I := I) v →+ Additive kˣ

def dualReturn : (J → Points k) →+ Characters F I k where
  toFun z v := ∑ s, q.coordinateTest v s (z s)
  map_zero' := by funext v; simp
  map_add' x y := by funext v; simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]

theorem dual_apply (P : J → Points k) (v : OddPlace F) :
    q.dualReturn P v = ∑ s, q.coordinateTest v s (P s) := rfl

theorem dual_single [DecidableEq J] (s : J) (P : Points k) (v : OddPlace F) :
    q.dualReturn (Pi.single s P) v = q.coordinateTest v s P := by
  rw [dual_apply,Finset.sum_eq_single s,Pi.single_eq_same]
  · intro i _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  · simp

variable {p n : ℕ} [Fact p.Prime]

theorem dual_away (v : OddPlace F) (ne : v.p ≠ p) {P : J → Points k} (hp : p^n • P = 0) :
    q.dualReturn P v = 0 := by
  apply Finset.sum_eq_zero
  intro s _
  let T := DivisionBasis.all_primes (has_omega k).some v.p v.odd
  have h := T.primary_other (Fact.out : p.Prime) ne
    (show p^n • P s = 0 from congrFun hp s)
  apply AddMonoidHom.ext
  intro y
  change DivisionTest.value T (q.returns v s) v.odd (P s) y = 0
  have zero : DivisionTest.value T (q.returns v s) v.odd 0 y = 0 := by
    change q.coordinateTest v s 0 y = 0
    rw [map_zero]; rfl
  unfold DivisionTest.value at zero ⊢
  rw [h,← map_zero T.primary]
  exact zero

def sumPair (odd : Odd p) (n : ℕ) (P Q : J → Points k) : Additive kˣ :=
  ∑ s, ((polynomialSections k p odd).level n).pair (P s) (Q s)

theorem dual_at (v : OddPlace F) {P : J → Points k} (hp : v.p^n • P = 0)
    (y : standardGroup (I := I) v) :
    q.dualReturn P v y = sumPair v.odd n P (q.isogeny.toPower (q.part v n y)) := by
  change (∑ s, q.coordinateTest v s (P s)) y = _
  rw [AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr rfl fun s _ => q.coordinate_pair v s (congrFun hp s) y

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
