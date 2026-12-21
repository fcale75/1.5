import ACSP.CurveFirstFactor
import ACSP.HamiltonSquareClass

/-! # Partial inversion is an integral isometry -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open Inversion HamiltonCurve Sp Sp.Parameter Matrix
open scoped Classical
variable {k X : Type} [Field k] [CharP k 2] [AddCommGroup X]
    {S : Choices B d} {T : TatePower F I k (I × J)} {w : Omega k}
    (q : TateQuotient T X)

namespace TateQuotient
variable [CharZero D] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
    (h : PowerTate T w S (Hamilton.action b ha hb d)) (i : I) (v : OddPlace F)
local notation "P" => q.projector ha hb b h i
local notation "e" => q.action w P


def reflectFirst : q.integralRing w := 1 - (P + P)

theorem reflect_matrix :
    (q.reflectFirst ha hb b h i).val =
      Hamilton.action b ha hb d (inversion B d * B.pointAt d i) := by
  rw [map_mul,minus_one,neg_one_mul,point_matrix,neg_sub]
  rfl

theorem reflect_action (z : X) :
    q.action w (q.reflectFirst ha hb b h i) z = z - (e z + e z) := by
  rw [reflectFirst,map_sub,map_one,map_add]
  rfl

theorem reflect_scales {A : Type} [AddCommGroup A] (C : SquareClass (q.integralRing w) A)
    (j : ℕ) (pol : C.polar C.L = (2^j : ℕ) • polarization b d) :
    C.scales (q.reflectFirst ha hb b h i) 1 := by
  apply C.at_isometry ha hb b (inversion B d * B.pointAt d i) _ _ _ j pol
  exact (q.reflect_matrix ha hb b h i).trans (one_smul ℕ _).symm

end TateQuotient
end
end ACSP.Arithmetic.HamiltonSplit
