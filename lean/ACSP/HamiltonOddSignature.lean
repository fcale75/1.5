import ACSP.HamiltonOddQuotient

/-! # The level supplied by the canonical quotient of the Tate lattice -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

open Inversion Kernel TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous

variable {F D W₀ : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] [AddCommGroup W₀] [Module D W₀] [FiniteDimensional D W₀]
    {B : QuaternionModel F D} {H : Form D W₀} {σ : F →+* ℝ} {e : W₀} {a : F} {m : ℕ}
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W₀)


variable {k : Type} [Field k] {i : Fin 3 ⊕ Fin m}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable (ha : B.a = -1) (hb : B.b = -1)
local notation "hnorm" => hamilton_positive_norm ha hb σ
local notation "ρ" => isometryDiagonal sig hnorm dim

section
open scoped Classical
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

open ProjectivePair ProjectivePair.Cech IntegralRows HamiltonCurve
variable [IsTotallyReal F]
set_option maxHeartbeats 5500000

theorem hamilton_odd_signature (geometry : CubicData k) :
    ∃ S : Choices B (sig.diagonal m),
    IdealConclusion S (.inl 1) ρ k ∧ InEveryLattice S (.inl 1) ρ k ∧
      Principal.ActionInfinite (definingAction H) := by
  obtain ⟨w⟩ := has_omega k
  let b := integralBasis F
  have basis : OddPlace.IntegerBasis b := OddPlace.number_basis F
  let T := PrimeTate.transport ha hb (DivisionBasis.all_primes w) basis (torsion_bound k)
  let q := (T.power (sig.diagonal m)).quotient
  obtain ⟨n,h⟩ := hamilton_odd_quotient (i := .inl 1) sig dim ha hb b w basis q (by simp) geometry
  exact ⟨orderLevel ha hb b (sig.diagonal m) (q.integralRing w) (q.full w) n,h⟩

end
end HamiltonSplit
end
end ACSP.Arithmetic

