import ACSP.CurveWeilSections

/-! # Only finite pullback identities on the elliptic curve are needed

To test a point of E[p^n], first divide the integral vector on the
quotient by p^n, map back by the return isogeny, then take the
commutator of translations on sections of O(p^n[0]).
-/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]

open Matrix HamiltonCurve CurvePlane SplitUnitary
open scoped Quaternion
variable {k : Type} [Field k] [CharP k 2] {w : Omega k}
    {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {ha : B.a = -1} {hb : B.b = -1}

open Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
variable {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ)
namespace PrimeTate
variable (b : Basis J ℚ F) (ha : B.a = -1) (hb : B.b = -1)
    (T : CurveTates w) (basis : OddPlace.IntegerBasis b) (bound : TorsionBound k)
local notation "B₀" => PlaneTate.power (transport ha hb T basis bound) d
variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] [Module k Z] [IsAlgClosed k]

local notation "Mat" => Matrix (I × J) (I × J) Rational
variable {H Y : Type} [AddCommGroup H] [AddCommGroup Y]
    (A : DualMaps F I k X Y H (Matrix (I × J) (I × J) Rational))
variable (q : TateQuotient (PlaneTate.power (transport ha hb T basis bound) d) X)

local notation "m" => TatePower.index (B₀)

omit [DecidableEq I] [IsAlgClosed k] in
include q in
theorem division_return (v : OddPlace F) (y : standardGroup (I := I) v)
    (s : I × J) (n : ℕ) :
    q.isogeny.toPower (q.component v (((v.p : FieldAt v)^n)⁻¹ • y.val)) s =
      (T v.p v.odd).division (m • columns d v b ha hb T y.val s) n := by
  rw [component_eq d v b ha hb T basis bound,return_column,division]
  apply congrArg (T v.p v.odd).point
  symm
  apply (inv_smul_eq_iff₀ (pow_ne_zero n (Picard.padic_nz v.p))).mpr
  symm
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul,smul_comm]
  have nz : (v.p : FieldAt v)^n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr v.prime.ne_zero)
  have e : v.p^n • (((v.p : FieldAt v)^n)⁻¹ • y.val) = y.val := by
    rw [← Nat.cast_smul_eq_nsmul (FieldAt v),Nat.cast_pow,smul_inv_smul₀ nz]
  have f := congrArg (columns d v b ha hb T) e
  rw [map_nsmul] at f
  exact congrArg (fun z : I × J → Fin 2 → ℚ_[v.p] => m • z s) f

structure FinitePullback where
  sections : ∀ p : ℕ, ∀ [Fact p.Prime], Odd p → CurveSections k p
  pull : I × J → Points k →+ Y
  hom : I × J → I × J → H
  matrix : ∀ r s, A.matrix (hom r s) = (m*m) • (Matrix.single s r 1 : Mat)
  evaluate : ∀ r s x, A.ev (hom r s) x = pull s (q.isogeny.toPower x r)
  finite : ∀ (v : OddPlace F) s (n : ℕ) (P : Points k), v.p^n • P = 0 →
    ∀ y : standardGroup (I := I) v, A.test v y (pull s P) =
      ((sections v.p v.odd).level n).pair P
        (q.isogeny.toPower (q.component v (((v.p : FieldAt v)^n)⁻¹ • y.val)) s)

variable {d b ha hb T basis bound A q}

def FinitePullback.curve (S : FinitePullback d b ha hb T basis bound A q) :
    CurvePullback d b ha hb T basis bound A q where
  pairing p _ odd := (T p odd).sectionWeil (S.sections p odd) odd
  pull := S.pull
  hom := S.hom
  matrix := S.matrix
  evaluate := S.evaluate
  weil := by
    intro v s x y
    obtain ⟨n,hx⟩ := (T v.p v.odd).point_killed x
    rw [S.finite v s n _ hx y,division_return d b ha hb T basis bound q]
    exact ((T v.p v.odd).sectionWeil_test (S.sections v.p v.odd) v.odd x _
      (return_integral d b ha hb T basis bound q v y s) n hx).symm

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit
