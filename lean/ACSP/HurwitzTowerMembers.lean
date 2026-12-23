import ACSP.DepthRationalMembers

/-! # Membership in every level of the Hurwitz tower -/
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
local notation "ι" => scalarMap v
open FiniteIsometries
local notation "F₀" => factors hamilton signature
local notation "L₀" => groups hamilton signature
local notation "δ₀" => diagonal hamilton signature
local notation "G₀" => Form.group (hamilton.hermitian signature)
open Words Levels Sp Sp.Parameter.Depth
local notation "v₂" => primeAt 2
open Sp.Parameter
variable (c : HamiltonSplit.Integral hamilton v)
    (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal)
local notation "P₀" => LocalGroups.Place.factor (secondPlace c signature)
local notation "M₀" => matrices (ValuationSubring.toSubring (Oᵥ)) (Fin 3)

namespace CubicLevel
variable {cover : HoroballCover} (A : CubicLevel cover)
variable (dense : DenseRange (diagonal hamilton signature))
local notation "T₀" => oddTower (B := hamilton) (d := signature) A.compact dense c

include odd in
theorem away_linear (a : Linear) :
    (δ₀) (toPlane a) ∈ (T₀).B ↔ cubic (liftWords cover a) = 1 :=
  (rational_away_test A.compact dense c _).trans
    ((A.away_iff v c odd (odd_integral v c odd (integralMap a).property)).trans (A.rational a))

variable {π : (v.adicCompletion ℚ)ˣ} (mem : π.val ∈ (v.adicCompletionIntegers ℚ).toSubring)
    (n : ℕ)

include odd in
theorem level_members (x : G₀) :
    x ∈ (T₀).gamma mem n ↔ (δ₀) x ∈ A.level ∧
      Principal (Oᵥ).toSubring (π.val^n) ((P₀).proj ((δ₀) x)) := by
  refine (rational_level_test A.compact dense c mem n x).trans ?_
  constructor
  · rintro ⟨a,h⟩
    exact ⟨(A.away_iff v c odd (integral_of_principal
      ((Oᵥ).toSubring.pow_mem mem n) h)).mp a,h⟩
  rintro ⟨a,h⟩
  exact ⟨(A.away_iff v c odd (integral_of_principal
    ((Oᵥ).toSubring.pow_mem mem n) h)).mpr a,h⟩

include odd in
theorem integral : (T₀).gamma mem n ≤ toPlane.range := by
  intro x hx
  rw [← integral_lattice]
  exact A.le_box ((A.level_members v c odd dense mem n x).mp hx).1

include odd in
theorem linear_members (a : Linear) :
    toPlane a ∈ (T₀).gamma mem n ↔ cubic (liftWords cover a) = 1 ∧
      Principal (Oᵥ).toSubring (π.val^n) ((P₀).proj ((δ₀) (toPlane a))) := by
  rw [A.level_members v c odd dense mem n,A.rational]

end CubicLevel

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
