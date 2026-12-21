import ACSP.SurfaceParity
import ACSP.DegreeOneExistence
import ACSP.SampleCounting

/-!
# Theorem B without a prime distribution hypothesis

The odd ramified case uses existence alone. If all odd places split,
the parity argument uses finite sets of primes chosen to give exact
proportions in successive Galois quotients. Their sizes grow, so
deleting a finite set of primes does not affect the argument.
The degree-one primes for the local comparisons are chosen separately.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D} [IsTotallyReal F]

open Module

variable {W : Type} [AddCommGroup W] [Module D W] [FiniteDimensional D W]
    {H : Form D W} {σ : F →+* ℝ} {e : W} {a : F} {m : ℕ}
    [CharZero D]
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W)

local notation "N" => FiniteIsometries.groups B (sig.diagonal m)
local notation "T" => FiniteIsometries.factors B (sig.diagonal m)
local notation "S" => FiniteIsometries.factors B (sig.diagonal m ∘ Sum.inl)
local notation "u" => FiniteIsometries.standard B (sig.diagonal m)
local notation "s" => FiniteIsometries.standard B (sig.diagonal m ∘ Sum.inl)


local instance : Fact (∀ r : F, r ^ 2 ≠ B.a + 0*r) := B.field_condition

section
variable (norms : PositiveNorms F) (hd : B.definite)
local notation "Z₁" => FiniteQuaternions.algebras B (PositiveNorms.model norms hd σ)
  (FiniteQuaternions.ordinary B)

/- With the reduced norm theorem available also for auxiliary quaternion
algebras, no perfectness or finite generation assumption is needed. -/
set_option maxHeartbeats 2100000 in
theorem surface_frobenius
    (nonHamilton : ¬ Hamilton F D)
    (cft : FiniteIdeles.ClassFieldTheory (FiniteIdeles.arithmeticPrimes F))
    (higher : ∀ v, InvertedAt ((T).diagonal u) v)
    (higherPlane : ∀ v, InvertedAt ((S).diagonal s) v)
    (surfaces : Picard.SurfaceVanishing B.a σ)
    (odd : Nonempty (RamifiedPrime B) →
      ∃ r : RamifiedPrime B,
        PlaneCoordinates.OddAttachments r.model Z₁ ((S).actions s) ((S).plane_standard s) (FiniteIdeles.arithmeticPrimes F) cft)
    (split : B.splitAway → B.Invariants ∧
      (∀ v, InvertedAt (((S).diagonal s).comp
        (B.stabilizer (sig.diagonal m ∘ Sum.inl)).subtype) v) ∧
      FiniteIsometries.ParityParameters (sig.diagonal m ∘ Sum.inl) Z₁ (FiniteIdeles.arithmeticPrimes F) cft)
    (size : Nat.card (MeasurableMeta ((T).diagonal u)) = 2)
    (U : OpenSubgroup (N).H) (cp : IsCompact (U : Set (N).H)) :
    let ρ := isometryDiagonal sig (norms.model hd σ) dim
    Nonempty (Ab (congruence ρ U cp).ker ≃ₜ+ ZMod 2) ∧ Finite (Ab (congruence ρ U cp).ker) := by
  refine surface_b_from_norms sig dim norms hd nonHamilton higher higherPlane surfaces ?_ ?_ size U cp
  · intro ram
    obtain ⟨r,h⟩ := odd ram
    exact ⟨r,_,h.parameters (FiniteIdeles.Progression.primes_arithmetic FiniteIdeles.prime_progressions) hd (norms.model hd σ)⟩
  intro away
  obtain ⟨inv,csp,parameters⟩ := split away
  obtain ⟨count,pos,ch⟩ := FiniteIdeles.sample_counting (FiniteIdeles.arithmeticPrimes F)
  exact ⟨inv,csp,parameters.forms σ (FiniteIdeles.Progression.primes_arithmetic FiniteIdeles.prime_progressions)
    pos ch (FiniteIdeles.degree_one_dense F) hd (norms.model hd σ)⟩
end

end
end ACSP.Arithmetic

