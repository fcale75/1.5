import ACSP.DihedralOddBound
import ACSP.DihedralAuxiliaryLattice
import ACSP.DihedralOrderedPair

/-! # The input from Deuring and the ramified prime for Theorem B -/
namespace ACSP.Arithmetic.Dihedral
open Hermitian Hermitian.QuaternionModel Hermitian.Orders Module Kernel Topology
open NumberField IsDedekindDomain Inversion Inversion.ProjectivePair.Cech
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
noncomputable section
variable {r : ℕ} [Fact r.Prime] [Fact (2 < r)] {k : Type} [Field k] [CharP k r]
    [IsAlgClosed k] {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    (B : QuaternionModel ℚ D) (hd : B.definite)
    (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), B.divisionAt v ↔ (r : 𝓞 ℚ) ∈ v.asIdeal)

/-- The geometric input concerns one elliptic curve for each maximal order,
with its origin polarization and the identification of duality with conjugation. -/
def Deuring (r : ℕ) [Fact r.Prime] [CharP k r] (inv : AbelianInvariants k) : Prop :=
  ∀ {A : Type} [DivisionRing A] [StarRing A] [Algebra ℚ A] (R : QuaternionModel ℚ A),
    R.definite → (∀ v : HeightOneSpectrum (𝓞 ℚ), R.divisionAt v ↔ (r : 𝓞 ℚ) ∈ v.asIdeal) →
    ∀ S : StarSubalgebra ℤ A, MaximalOrder S.toSubalgebra → Nonempty (OrderedCurve S inv)

open Auxiliary.EmbeddingPrime

def opposite_prime (ram : ∀ v : HeightOneSpectrum (𝓞 ℚ), B.divisionAt v ↔ (r : 𝓞 ℚ) ∈ v.asIdeal) : RamifiedPrime B.opposite where
  v := place (algebraMap ℚ ℚ_[r])
  odd := by
    intro h
    have dv := (nat_mem (algebraMap ℚ ℚ_[r]) 2).mp (by rw [Nat.cast_ofNat]; exact h)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (Fact.out : 2 < r)) dv
  division := (ram _).mpr (over (algebraMap ℚ ℚ_[r]))

end
end ACSP.Arithmetic.Dihedral
