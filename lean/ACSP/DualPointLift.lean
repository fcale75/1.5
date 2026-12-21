import ACSP.DualPrecompose
import ACSP.OddBetweenLift

/-! # Integral lifts of maps to the dual and their surjectivity -/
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

omit [Fintype J] [DecidableEq J] [Algebra (ZMod 2) k]
  [Algebra.IsAlgebraic (ZMod 2) k] in
theorem divide_power (m : ℕ) (o : Odd m) (P : J → Points k) : ∃ Q, m • Q = P := by
  choose Q h using fun i => divide_odd o (P i)
  exact ⟨Q,funext h⟩

theorem upstairs (f : H₁) {a : Matrix J J ℍ[ℤ]} {n : ℕ}
    (h : ι a = n • μ f) (P : J → Points k) :
    q.dualMap (ρ a P) = n • ε₀ f (q.φ P) :=
  Between.upstairs matrix_injective divide_power f h P

theorem lift_onto (f : H₁) (onto : Function.Surjective (ε₀ f))
    {a : Matrix J J ℍ[ℤ]} {n : ℕ} (o : Odd n) (h : ι a = n • μ f) :
    Function.Surjective (ρ a) := by
  intro P
  obtain ⟨Q,rfl⟩ := divide_power _ q.isogeny.odd P
  obtain ⟨x,hx⟩ := onto (q.dualMap Q)
  obtain ⟨Z,hz⟩ := q.onto_odd n o x
  change n • q.φ Z = x at hz
  have e : q.dualMap (ρ a Z - Q) = 0 := by
    rw [map_sub,q.upstairs w f h,← map_nsmul,hz,hx,sub_self]
  have d := q.dual_killed ((QuotientAddGroup.eq_zero_iff (N := q.dualReturn.ker) _).mp e)
  rw [smul_sub,sub_eq_zero] at d
  exact ⟨q.isogeny.degree • Z,(map_nsmul _ _ _).trans d⟩

def postcompose (u : O₁) (f : H₁) : H₁ := dag (q.precompose w u (dag f))

theorem postcompose_matrix (u : O₁) (f : H₁) :
    μ (q.postcompose w u f) = u.valᴴ * μ f := by
  rw [postcompose,adjoint_matrix,precompose_matrix,adjoint_matrix,
    conjTranspose_mul,conjTranspose_conjTranspose]

theorem postcompose_lift (u : O₁) (f : H₁) {a c : Matrix J J ℍ[ℤ]} {n m : ℕ}
    (ha : ι a = n • u.val) (hc : ι c = m • μ f) (P : J → Points k) :
    q.dualMap (ρ (star a) (ρ c P)) = (n*m) • ε₀ (q.postcompose w u f) (q.φ P) := by
  have eq : ι (star a * c) = (n*m) • μ (q.postcompose w u f) := by
    rw [map_mul,integer_adjoint,ha,hc,conjTranspose_nsmul,postcompose_matrix,
      smul_mul_assoc,mul_smul_comm,mul_smul]
  have e := q.upstairs w _ eq P
  rw [map_mul] at e
  exact e

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
