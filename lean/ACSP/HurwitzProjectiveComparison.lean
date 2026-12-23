import ACSP.HurwitzUniqueLift

/-! # Identifying all the arithmetic levels with the projective congruence groups -/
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
open Words Sp FiniteModel LevelSpace
open groupCohomology OddDivision
local notation "Q₀" => IsometryFactors.actions (factors hamilton signature)
  (standard hamilton signature)
variable {L : LocalGroups (HeightOneSpectrum (𝓞 ℚ))}
    {P : LocalGroups.LocalNorms (F := ℚ) L}
    {J : LocalAlgebras hamilton P}

variable (inputs : ArithmeticInputs J) (cover : HoroballCover)
open Sp.Parameter.Depth
variable (A : CubicLevel cover)
variable {p : ℕ} [Fact p.Prime] (large : 2 < p)
local notation "w₀" => primeAt p
local notation "o₀" => primeAt_odd p large
local notation "c₀" => Nonempty.some (hamilton_integral (primeAt p) (primeAt_odd p large))
local notation "m₀" => generator_mem (primeAt p) (primeUnit_value p)
local notation "Γ₀" j:max => principalGroup inputs cover A large j

theorem principal_iff (j : ℕ) (g : Linear) :
    toPlane g ∈ (Γ₀ j) ↔ g ∈ liftedGamma (p^j) := by
  rw [lifted_mem cover]
  exact (A.linear_members (w₀) (c₀) (o₀) inputs.dense (m₀) j g).trans
    (and_congr_right fun _ => order_congruence p (c₀) large j g)

def integralComparison (j : ℕ) : liftedGamma (p^j) ≃* (Γ₀ j) := by
  let b := (toPlane.comp (liftedGamma (p^j)).subtype).codRestrict (Γ₀ j)
    (fun g => (principal_iff inputs cover A large j g.val).mpr g.property)
  apply MulEquiv.ofBijective b
  constructor
  · intro x y h
    exact Subtype.ext (toPlane_injective (congrArg Subtype.val h))
  intro y
  obtain ⟨x,h⟩ := A.integral (w₀) (c₀) (o₀) inputs.dense (m₀) j y.property
  have hx := (principal_iff inputs cover A large j x).mp (h.symm ▸ y.property)
  exact ⟨⟨x,hx⟩,Subtype.ext h⟩

def projectiveComparison (j : ℕ) (pos : 0 < j) : (Γ₀ j) ≃* gamma (p^j) :=
  (integralComparison inputs cover A large j).symm.trans
    (uniqueLift (large.trans_le (Nat.le_self_pow (by omega) p)))

theorem projective_rank (j : ℕ) (pos : 0 < j) :
    binaryRank (gamma (p^j)) = binaryRank (Γ₀ j) :=
  (binaryRank_equiv (projectiveComparison inputs cover A large j pos)).symm

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
