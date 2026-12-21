import ACSP.OddBetweenCompose
import ACSP.DualAdjoint

/-! # Pullback of maps into the dual by elements of the descended order -/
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

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
variable [Fintype J] [IsAlgClosed k]

variable [DecidableEq J] (w : Omega k)
local notation "Mat" => Matrix J J Rational
local notation "ι" => integerMatrix J
local notation "ρ" => Omega.powerAction w J

local notation "R" => q.isogeny.toPower

variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

local notation "μ" => DualMaps.matrix (q.dualMaps w)
local notation "ε₀" => DualMaps.ev (q.dualMaps w)

local notation "H₁" => q.HomDual w
local notation "O₁" => q.integralRing w
local notation "dag" => q.adjoint w

def precompose (u : O₁) : H₁ →+ H₁ :=
  Between.pre («ι» := ι) (E := ρ) (φ := q.φ) (ψ := q.dualMap) u

theorem precompose_matrix (u : O₁) (f : H₁) :
    μ (q.precompose w u f) = μ f * u.val := rfl

theorem precompose_point (u : O₁) (f : H₁) (x : X) :
    ε₀ (q.precompose w u f) x = ε₀ f (q.action w u x) := rfl

def pullHom (u : O₁) : H₁ →+ H₁ :=
  let pre := q.precompose w u
  pre.comp ((dag).comp (pre.comp dag))

theorem pullHom_matrix (u : O₁) (f : H₁) :
    μ (q.pullHom w u f) = u.valᴴ * μ f * u.val := by
  change μ (q.precompose w u (dag (q.precompose w u (dag f)))) = _
  rw [precompose_matrix,adjoint_matrix,precompose_matrix,adjoint_matrix,
    conjTranspose_mul,conjTranspose_conjTranspose]

set_option maxHeartbeats 550000 in
theorem pullHom_adjoint (u : O₁) (f : H₁) :
    q.pullHom w u (dag f) = dag (q.pullHom w u f) := by
  apply q.dual_faithful w
  rw [pullHom_matrix q w u (dag f),adjoint_matrix q w f,adjoint_matrix q w (q.pullHom w u f),pullHom_matrix q w u f,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,mul_assoc]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
