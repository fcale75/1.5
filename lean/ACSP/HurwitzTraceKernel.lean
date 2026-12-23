import ACSP.HurwitzMatchedTowers

/-! # Traces suffice to identify the kernels in the original local coordinates -/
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
open Sp ACSP.Hurwitz.Integral
variable {p : ℕ} [Fact p.Prime] (e : ℚ_[p] ≃+* v.adicCompletion ℚ)
    (ct : Continuous e) (ct' : Continuous e.symm)
    (c : HamiltonSplit.Integral hamilton v)
variable (odd : (2 : 𝓞 ℚ) ∉ v.asIdeal)
local notation "i₀" => oddPlace v e ct ct' c
local notation "h₀" => odd_standard v e ct ct' c odd
open Words FiniteModel LevelSpace
variable {G : Type} [Group G] {N : Subgroup H}
    {R : Reduction N G} {C : CentralQuotient (ZMod p) G}

theorem odd_kernel (lift : LinearLift R C) (S : Splitting (ZMod p))
    (red : ∀ x, (lift.r x).val = S.six x) (g : Linear) :
    oddReduction (i₀) (h₀) g = 1 ↔ lift.r g = 1 := by
  have trace (x : Linear) : (lift.r x).val.trace =
      (oddReduction (i₀) (h₀) x).val.trace :=
    (congrArg Matrix.trace (red x)).trans (agree_trace v e ct ct' c odd S x)
  have onto : Function.Surjective lift.r := by
    intro y
    obtain ⟨x,h⟩ := lift.joint_onto (1,y)
    exact ⟨x,congrArg Prod.snd h⟩
  obtain ⟨a,u,h⟩ := SymplecticTrace.conjugacy onto trace (.inl 0)
  rw [h]
  constructor
  · intro eq
    apply (Sp.Parameter.change u).injective
    rw [map_one]
    exact mul_left_cancel ((mul_inv_eq_one.mp eq).trans (mul_one a).symm)
  intro eq
  rw [eq,map_one,mul_one,mul_inv_cancel]

end
end ACSP.Hurwitz.Arithmetic.LocalOrder
