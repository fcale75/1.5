import ACSP.HamiltonOrderPull
import ACSP.HamiltonPointPull

/-! # The pullback identity for any integral multiple of a rational isometry -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion Inversion.Integrality Matrix
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
    {O : Subring (Matrix (I × J) (I × J) Rational)} {P : Type} [AddCommGroup P]
local notation "Mat" => Matrix (I × J) (I × J) Rational
variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
local notation "α" => Hamilton.action b ha hb d
local notation "Δ" => domain O α


/-- A symmetric square root L of M. Inversion is negation on the
kernel of the map from line bundle classes to homomorphisms. -/
structure SquareClass (O : Subring (Mat)) (P : Type) [AddCommGroup P] where
  L : P
  inv : P →+ P
  symmetric : inv L = L
  polar : P →+ Mat
  negate : ∀ x, polar x = 0 → inv x = -x
  pull : O → P →+ P
  comm : ∀ u x, inv (pull u x) = pull u (inv x)
  adjoint : ∀ u x, polar (pull u x) = u.valᴴ * polar x * u.val

namespace SquareClass
variable (C : SquareClass O P)

def scales (u : O) (a : OddIndex) : Prop :=
  C.pull u (C.L+C.L) = a.n^2 • (C.L+C.L)

theorem of_polar {u : O} {a : OddIndex}
    (e : u.valᴴ * C.polar C.L * u.val = a.n^2 • C.polar C.L) :
    C.scales u a := by
  let x := C.pull u C.L - a.n^2 • C.L
  have zero : C.polar x = 0 := by
    unfold x
    rw [map_sub,map_nsmul,C.adjoint,e,sub_self]
  have fixed : C.inv x = x := by
    unfold x
    rw [map_sub,C.comm,map_nsmul,C.symmetric]
  have h : x+x = 0 := neg_eq_iff_add_eq_zero.mp ((C.negate x zero).symm.trans fixed)
  unfold scales
  rw [map_add,smul_add]
  unfold x at h
  exact sub_eq_zero.mp (by rw [add_sub_add_comm]; exact h)

theorem at_isometry (g : (B.hermitian d).group) (a : OddIndex)
    (u : O) (eq : u.val = a.n • (α) g) (j : ℕ)
    (pol : C.polar C.L = (2^j : ℕ) • polarization b d) :
    C.scales u a := by
  apply C.of_polar
  rw [eq,pol,Matrix.conjTranspose_nsmul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,invariant ha hb b g]
  rw [pow_two,mul_smul]
  exact congrArg (fun t : Mat => a.n • t) (smul_comm _ _ _)

end SquareClass

end
end ACSP.Arithmetic.HamiltonSplit
