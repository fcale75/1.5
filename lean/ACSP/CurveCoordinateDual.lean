import ACSP.TraceMatrixSum

/-! # Constructing the trace homomorphism from the individual elliptic curve factors

Write q for the rational isogeny from the power to the quotient, and
m for the odd index. The coordinate maps back to the curve are the
coordinates of m q⁻¹. We pair each with the dual of another such map.
The two factors m account for the square in the matrix and in the pairing.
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

/-- Functoriality for the individual coordinate maps to the elliptic
curve. The only pairing specified is that of a single copy of the curve. -/
structure CoordinateDuality where
  plane : ∀ p : ℕ, ∀ [Fact p.Prime], Odd p → PlaneForm (PadicInt.subring p)
  pull : I × J → Points k →+ Y
  hom : I × J → I × J → H
  matrix : ∀ r s, A.matrix (hom r s) = (m*m) • (Matrix.single s r 1 : Mat)
  evaluate : ∀ r s x, A.ev (hom r s) x = pull s (q.isogeny.toPower x r)
  weil : ∀ (v : OddPlace F) s (x : Fin 2 → ℚ_[v.p]) (y : standardGroup (I := I) v),
    A.test v y (pull s ((T v.p v.odd).point x)) =
      Additive.ofMul (rationalCharacter v.p (v.nonzero k)
        ((plane v.p v.odd).form x (m • columns d v b ha hb T y.val s)))

def rationalAdditive (p : ℕ) [Fact p.Prime] (nz : (p : k) ≠ 0) : ℚ_[p] →+ Additive kˣ where
  toFun x := .ofMul (rationalCharacter p nz x)
  map_zero' := congrArg Additive.ofMul ((rationalCharacter_kernel p nz 0).mpr
    (PadicInt.subring p).zero_mem)
  map_add' x y := congrArg Additive.ofMul
    ((Picard.padic_conductor (t := p) nz).choose_spec.choose_spec.add x y)

namespace CoordinateDuality
variable {d b ha hb T basis bound A q}
    (D₀ : CoordinateDuality d b ha hb T basis bound A q)

theorem entry (v : OddPlace F) (x : I × J → Fin 2 → ℚ_[v.p]) (y : standardGroup (I := I) v)
    (r s : I × J) :
    A.test v y (A.ev (D₀.hom r s) (quotientPoint (T v.p v.odd) q x)) =
      rationalAdditive v.p (v.nonzero k) ((↑(m*m) : ℚ_[v.p]) *
        (D₀.plane v.p v.odd).form (x r) (columns d v b ha hb T y.val s)) := by
  rw [D₀.evaluate,return_column,D₀.weil]
  apply congrArg (fun a => Additive.ofMul (rationalCharacter v.p (v.nonzero k) a))
  rw [map_nsmul,map_nsmul,LinearMap.smul_apply,← mul_smul,nsmul_eq_mul]

variable {n : ℕ} {z : I → J → J → ℤ}

theorem on_power (hz : TraceEntries b d n z) :
    OnPower d b ha hb T basis bound A q (m*m*n)
      (∑ i, ∑ j, ∑ l, z i j l • D₀.hom (i,j) (i,l)) := by
  refine ⟨D₀.plane,fun v x y => ?_⟩
  let w := quotientPoint (T v.p v.odd) q x
  let a := (A.test v y).comp ((AddMonoidHom.eval w).comp A.ev)
  change a _ = rationalAdditive v.p (v.nonzero k) _
  rw [traceMatrix]
  simp only [Finset.mul_sum,map_sum,map_zsmul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [show a (D₀.hom (i,j) (i,l)) = _ from D₀.entry v x y _ _,← map_zsmul]
  apply congrArg (rationalAdditive v.p (v.nonzero k))
  have h := congrArg (algebraMap ℚ ℚ_[v.p]) (hz i j l)
  rw [map_intCast,map_nsmul,nsmul_eq_mul] at h
  change (z i j l : ℚ_[v.p]) = (n : ℚ_[v.p]) *
    ((Algebra.trace ℚ F ((d i).val * b j * b l) : ℚ) : ℚ_[v.p]) at h
  rw [zsmul_eq_mul,h]
  simp only [Nat.cast_mul]
  ring

def representative : Representative d b ha hb T basis bound A q (polarization b d) := by
  let n := (trace_entries b d).choose
  have hn := (trace_entries b d).choose_spec
  let z := hn.2.choose
  have hz : TraceEntries b d n z := hn.2.choose_spec
  have nz : m ≠ 0 := OddIndex.nz ⟨m,(B₀).bounds.choose_spec.odd⟩
  exact ⟨m*m*n,mul_ne_zero (mul_ne_zero nz nz) hn.1,_,
    hz.hom _ A.matrix D₀.hom D₀.matrix,D₀.on_power hz⟩

end CoordinateDuality
end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit
