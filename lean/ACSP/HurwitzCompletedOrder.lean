import ACSP.HurwitzOrderSubring

/-! # Compactness and openness of the completed order, including at 2 -/
namespace ACSP.Hurwitz.Arithmetic.LocalOrder
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open ACSP.Arithmetic Topology Filter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => hamilton.completed v
def scalarMap {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    F →+* w.adicCompletion F := algebraMap F _
local notation "ι" => scalarMap v

theorem minus_one : ι (-1) = -1 := by rw [map_neg,map_one]

def completedOrder : Subring Dᵥ :=
  ringOf (Oᵥ).toSubring (minus_one v) (minus_one v)

open scoped Quaternion

def changeHomeo {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    (a b : K) : ℍ[K,a,b] ≃ₜ ℍ[K,a,b] :=
  (transform a b).toContinuousLinearEquiv.toHomeomorph

def changeBasis : Dᵥ ≃ₜ Dᵥ := changeHomeo _ _

theorem as_preimage :
    (completedOrder v : Set Dᵥ) =
      (changeBasis v) ⁻¹' IntegralCoefficients.lattice hamilton v := rfl

theorem compact : IsCompact (completedOrder v : Set Dᵥ) := by
  rw [as_preimage,Homeomorph.isCompact_preimage]
  exact IntegralCoefficients.compact hamilton v

theorem opened : IsOpen (completedOrder v : Set Dᵥ) := by
  rw [as_preimage]
  exact (IntegralCoefficients.opened hamilton v).preimage (changeBasis v).continuous

theorem odd_lattice (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal) :
    (completedOrder v : Set Dᵥ) = IntegralCoefficients.lattice hamilton v := by
  apply Set.ext
  intro x
  exact away (Oᵥ).toSubring (HamiltonSplit.half v odd) x

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
