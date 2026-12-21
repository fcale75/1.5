import ACSP.DualPointLift
import ACSP.CurveRational

/-! # Homomorphisms to the dual are determined by their values on points

An integral lift landing in the kernel of the dual quotient is killed
by the isogeny degree. Odd divisibility makes this lift zero. -/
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
theorem faithful_integral {x : ℍ[ℤ]} (h : w.integral x = 0) : x = 0 := by
  have : CharZero (AddMonoid.End (Points k)) := end_char_zero k
  let n := x.re^2 + x.imI^2 + x.imJ^2 + x.imK^2
  have eq : x * star x = (n : ℍ[ℤ]) := by
    ext <;> simp [n,pow_two] <;> ring
  have zero : n = 0 := by
    apply Int.cast_injective (α := AddMonoid.End (Points k))
    rw [Int.cast_zero,← map_intCast w.integral,← eq,map_mul,h,zero_mul]
  unfold n at zero
  ext <;> simp only [QuaternionAlgebra.re_zero,QuaternionAlgebra.imI_zero,
      QuaternionAlgebra.imJ_zero,QuaternionAlgebra.imK_zero] <;> nlinarith

omit [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] in
theorem faithful_power (a : Matrix J J ℍ[ℤ]) (h : ∀ P, ρ a P = 0) : a = 0 := by
  apply Matrix.ext
  intro i j
  apply faithful_integral w
  apply AddMonoidHom.ext
  intro P
  have eq := congrFun (h (Pi.single j P)) i
  change (∑ l, w.integral (a i l) ((Pi.single j P : J → Points k) l)) = 0 at eq
  rw [Finset.sum_eq_single j] at eq
  · rwa [Pi.single_eq_same] at eq
  · intro l _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  · simp

theorem dual_evaluation : Function.Injective (q.dualMaps w).ev := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨n,o,a,ha,_⟩ := Between.spec f
  change ι a = n • μ f at ha
  have zero : a = 0 := by
    apply faithful_power w
    intro P
    obtain ⟨Q,rfl⟩ := divide_power _ q.isogeny.odd P
    rw [map_nsmul]
    apply q.dual_killed
    apply (QuotientAddGroup.eq_zero_iff (N := q.dualReturn.ker) _).mp
    change q.dualMap (ρ a Q) = 0
    rw [q.upstairs w f ha,hf,AddMonoidHom.zero_apply,smul_zero]
  apply q.dual_faithful w
  rw [map_zero]
  rw [zero,map_zero,← Nat.cast_smul_eq_nsmul ℚ] at ha
  exact (smul_eq_zero.mp ha.symm).resolve_left (Nat.cast_ne_zero.mpr o.pos.ne')

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
