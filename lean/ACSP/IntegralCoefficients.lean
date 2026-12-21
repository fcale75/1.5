import ACSP.LocalStabilizer
import ACSP.IsometryFactors
import ACSP.IntegralAdeles

/-! # Integral quaternion coordinates in a finite completion -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing Quaternion
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v

namespace IntegralCoefficients

private def chart {P : Type} [NontriviallyNormedField P] [CompleteSpace P] (a b : P) :
    ℍ[P,a,b] ≃ₜ (Fin 4 → P) :=
  (QuaternionAlgebra.linearEquivTuple a 0 b).toContinuousLinearEquiv.toHomeomorph

def homeo : Dᵥ ≃ₜ (Fin 4 → K) := chart _ _

theorem disconnected : TotallyDisconnectedSpace Dᵥ :=
  (homeo B v).symm.totallyDisconnectedSpace

theorem countable_compact : SigmaCompactSpace Dᵥ :=
  (homeo B v).isClosedEmbedding.sigmaCompactSpace

def lattice : Set Dᵥ := {x | integralCoefficients B v x}

theorem preimage : lattice B v =
    (homeo B v) ⁻¹' (LocalIsometry.vectors (Fin 4) (O : Set K)) := by
  ext x
  change integralCoefficients B v x ↔ ∀ i, homeo B v x i ∈ O
  constructor
  · rintro ⟨a,b,c,d⟩ i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  exact fun h => ⟨h 0,h 1,h 2,h 3⟩

theorem compact : IsCompact (lattice B v) := by
  have c : IsCompact (O : Set K) := isCompact_iff_compactSpace.mpr (FiniteIdeles.local_compact v)
  rw [preimage,Homeomorph.isCompact_preimage]
  exact LocalIsometry.vectors_compact _ c

theorem opened : IsOpen (lattice B v) := by
  have o : IsOpen (O : Set K) := Valued.isOpen_integer _
  rw [preimage]
  exact (LocalIsometry.vectors_open _ o).preimage (homeo B v).continuous

theorem add (x : Dᵥ) (hx : x ∈ lattice B v) (y : Dᵥ) (hy : y ∈ lattice B v) :
    x+y ∈ lattice B v := by
  obtain ⟨x₀,x₁,x₂,x₃⟩ := hx
  obtain ⟨y₀,y₁,y₂,y₃⟩ := hy
  exact ⟨add_mem x₀ y₀,add_mem x₁ y₁,add_mem x₂ y₂,add_mem x₃ y₃⟩

theorem mul (a : algebraMap F K B.a ∈ O) (b : algebraMap F K B.b ∈ O)
    (x : Dᵥ) (hx : x ∈ lattice B v) (y : Dᵥ) (hy : y ∈ lattice B v) :
    x*y ∈ lattice B v := by
  obtain ⟨x₀,x₁,x₂,x₃⟩ := hx
  obtain ⟨y₀,y₁,y₂,y₃⟩ := hy
  change integralCoefficients _ _ _
  simp only [integralCoefficients,QuaternionAlgebra.re_mul,QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul,QuaternionAlgebra.imK_mul,zero_mul,add_zero]
  repeat' first | assumption | constructor | apply sub_mem | apply add_mem | apply mul_mem

theorem ring_almost_everywhere :
    ∀ᶠ w : Pl in cofinite, ∀ x ∈ lattice B w, ∀ y ∈ lattice B w, x*y ∈ lattice B w := by
  filter_upwards [(algebraMap F 𝔸ᶠ[F] B.a).eventually,(algebraMap F 𝔸ᶠ[F] B.b).eventually]
    with w a b
  exact mul B w a b

end IntegralCoefficients
end
end ACSP.Arithmetic
