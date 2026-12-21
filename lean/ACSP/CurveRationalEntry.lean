import ACSP.DualFromCurveTests
import ACSP.DualIntegralHalves

/-! # Reading a rational quaternion from its action after clearing denominators

It is enough to compare two actions after applying multiplication by a
positive integer to the input. This also allows denominators divisible by 2. -/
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
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]


set_option maxHeartbeats 2500000

def curveEntry (f : Points k → Points k) (a : Rational) : Prop :=
  ∃ (n : ℕ), n ≠ 0 ∧ ∃ r : ℍ[ℤ], integerQuaternion r = n • a ∧
    ∀ x, w.integral r x = f (n • x)

omit [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] in
theorem curveEntry.unique {w : Omega k} {f : Points k → Points k} {a b : Rational}
    (ha : curveEntry w f a) (hb : curveEntry w f b) : a = b := by
  obtain ⟨n,hn,r,hr,u⟩ := ha
  obtain ⟨m,hm,s,hs,v⟩ := hb
  have cross : m • r = n • s := by
    apply sub_eq_zero.mp
    apply faithful_integral w
    rw [map_sub,map_nsmul,map_nsmul]
    apply sub_eq_zero.mpr
    apply AddMonoidHom.ext
    intro x
    change m • w.integral r x = n • w.integral s x
    rw [← map_nsmul,← map_nsmul,u,v,smul_comm n m]
  have eq := congrArg integerQuaternion cross
  rw [map_nsmul,map_nsmul,hr,hs,smul_comm n m,← mul_smul,← mul_smul,
    ← Nat.cast_smul_eq_nsmul ℚ,← Nat.cast_smul_eq_nsmul ℚ] at eq
  exact smul_right_injective Rational (Nat.cast_ne_zero.mpr (mul_ne_zero hm hn) : ((m*n:ℕ):ℚ) ≠ 0) eq

omit [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] [IsAlgClosed k] in
theorem matrix_at (a : Matrix J J ℍ[ℤ]) (s t : J) (x : Points k) :
    w.powerAction J a (Pi.single t x) s = w.integral (a s t) x := by
  change (∑ j, w.integral (a s j) ((Pi.single t x : J → Points k) j)) = _
  rw [Finset.sum_eq_single t,Pi.single_eq_same]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne,map_zero]
  simp

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient
