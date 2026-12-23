import ACSP.HurwitzConcreteReduction

/-! # The arithmetic first-level criterion for the Hurwitz lattice -/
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

theorem hurwitz_generated : Generated (δ₀) := by
  have := linear_fg
  exact ⟨box.level,box.level_compact,Group.fg_of_surjective
    (f := integralEquiv.toMonoidHom) integralEquiv.surjective⟩

variable {p : ℕ} [Fact p.Prime] (large : 2 < p)
local notation "c₀" => Classical.choice (hamilton_integral (primeAt p) (primeAt_odd p large))

def principalTower :=
  oddTower (B := hamilton) (d := signature) A.compact inputs.dense
    (hamilton_integral (primeAt p) (primeAt_odd p large)).some

set_option maxHeartbeats 4700000 in
theorem tower_first :
    FromFirst (primeAt p) (primeUnit_value p) (principalTower inputs cover A large) BinaryClosure := by
  have : CharZero Q := (RingHom.charZero_iff (algebraMap ℚ Q).injective).mp inferInstance
  have odd := primeAt_odd p large
  exact inputs.data.first_level inputs.strong inputs.surf inputs.plane inputs.smaller
    inputs.pair A.compact inputs.dense rfl rfl hamilton_definite hamilton_norms
    hurwitz_generated (primeAt_over p) odd (hamilton_integral (primeAt p) odd)
    (good_signature _) (primeUnit_value p)

variable {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}
    (lift : LinearLift R C) (S : Splitting (ZMod p))

theorem tower_reduction (words : lift.q = liftWords cover)
    (red : ∀ x, (lift.r x).val = S.six x) :
    Nonempty (FirstReduction lift (principalTower inputs cover A large)
      (generator_mem _ (primeUnit_value p))) :=
  A.concrete lift S inputs.dense _ words red large

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
