import ACSP.DualPointLift

/-! # The action on twists is determined independently of the trace isomorphism -/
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

theorem twist_lift (u : O₁) (v : q.Dual →+ q.Dual)
    (f : H₁) (onto : Function.Surjective (ε₀ f))
    (rel : ∀ x, v (ε₀ f x) = ε₀ (q.postcompose w u f) x)
    {a : Matrix J J ℍ[ℤ]} {n : ℕ} (ha : ι a = n • u.val) (P : J → Points k) :
    q.dualMap (ρ (star a) P) = n • v (q.dualMap P) := by
  obtain ⟨m,om,c,hc,_⟩ := Between.spec f
  obtain ⟨Q,rfl⟩ := q.lift_onto w f onto om hc P
  rw [q.postcompose_lift w u f ha hc,q.upstairs w f hc,map_nsmul,rel,mul_smul]

omit [IsAlgClosed k] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] in
theorem order_lift (u : O₁) : ∃ n : ℕ, Odd n ∧ ∃ a, ι a = n • u.val := by
  obtain ⟨_,n,on,a,ha,_⟩ := (show ∃ g, Descends ι ρ q.φ u.val g from u.property)
  exact ⟨n,on,a,ha⟩

set_option maxHeartbeats 450000 in
theorem twist_all (u : O₁) (v : q.Dual →+ q.Dual)
    (f : H₁) (onto : Function.Surjective (ε₀ f))
    (rel : ∀ x, v (ε₀ f x) = ε₀ (q.postcompose w u f) x)
    (g : H₁) (x : X) : v (ε₀ g x) = ε₀ (q.postcompose w u g) x := by
  obtain ⟨n,on,a,ha⟩ := q.order_lift w u
  obtain ⟨m,om,c,hc,_⟩ := Between.spec g
  change ι c = m • μ g at hc
  obtain ⟨P,hP⟩ := q.onto_odd (n*m) (on.mul om) x
  change (n*m) • q.φ P = x at hP
  have e := q.twist_lift w u v f onto rel ha (ρ c P)
  rw [q.postcompose_lift w u g ha hc,q.upstairs w g hc,map_nsmul,
    ← mul_smul,← map_nsmul v,← map_nsmul (ε₀ g),← map_nsmul (ε₀ (q.postcompose w u g)),hP] at e
  exact e.symm

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
