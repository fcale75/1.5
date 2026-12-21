import ACSP.MetaplecticOrder
import ACSP.DegreeOneDivisor
import ACSP.SymplecticTransport
import ACSP.HamiltonChart
import ACSP.SecondSplitting

/-! # A global metaplectic bound from the split symplectic groups over ℚ_p -/
namespace ACSP.Arithmetic.FiniteIsometries
open Topology Filter Hermitian Hermitian.QuaternionModel Kernel NumberField IsDedekindDomain
open AtOdd Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

/-- Only a divisibility for purely local cohomology is needed, and one
may discard any finite set of rational primes. -/
def SymplecticBound (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  ∃ b : ℕ, ∀ (p : ℕ) [Fact p.Prime], b < p → Nat.card (LocalH2 (GroupSp I ℚ_[p])) ∣ p-1

variable {F D I : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Fintype I] [DecidableEq I] (B : QuaternionModel F D) (d : I → Fˣ)
local notation "Pl" => HeightOneSpectrum (𝓞 F)

set_option maxHeartbeats 900000 in
theorem metaplectic_divides [IsTotallyReal F]
    (higher : ∀ v, HigherRankAt (diagonal B d) v) (bound : SymplecticBound I) :
    Nat.card (MeasurableMeta (diagonal B d)) ∣ 2 := by
  obtain ⟨b,localBound⟩ := bound
  apply FiniteIdeles.degree_one_divisor (F := F)
  filter_upwards [splittings B,Counting.avoids_almost (F := F) (Set.finite_Iic b)] with v chart gt
  intro hv
  obtain ⟨hp,f,ct,ci⟩ := hv.2.2.1
  let e : GroupSp I ℚ_[below v] ≃ₜ* (groups B d).G v :=
    (Sp.fieldTransport I f.symm ci ct).trans (chart.some.chart d 1)
  have : Group.IsPerfect (GroupSp I ℚ_[below v]) := Sp.perfect
  rw [norm_prime,hv.2.1,pow_one]
  exact (higher_dvd_local e (higher v)).trans (localBound _ (lt_of_not_ge gt))

theorem metaplectic_order [IsTotallyReal F]
    (higher : ∀ v, HigherRankAt (diagonal B d) v) (bound : SymplecticBound I)
    (existsClass : Nontrivial (MeasurableMeta (diagonal B d))) :
    Nat.card (MeasurableMeta (diagonal B d)) = 2 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (metaplectic_divides B d higher bound) with one|two
  · have h := (Nat.card_eq_one_iff_unique.mp one).1
    obtain ⟨x,y,ne⟩ := existsClass.exists_pair_ne
    exact (ne (h.elim x y)).elim
  exact two

end
end ACSP.Arithmetic.FiniteIsometries
