import ACSP.CurvePowerLift

/-! # The commutator formula on the rational Tate module of the original power -/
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

open Hermitian.QuaternionModel
variable {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "Oᵥ" => ringAt v
local notation "dᵥ" => localDiagonal d (algebraMap F (FieldAt v))
local notation "βᵥ" => Units.val (OddPlace.idele F (Subtype.val v))
local notation "Pᵥ" => ℚ_[OddPlace.p v]
namespace PrimeTate
variable (b : Basis J ℚ F) (ha : B.a = -1) (hb : B.b = -1)
    (T : CurveTates w) (basis : OddPlace.IntegerBasis b) (bound : TorsionBound k)
local notation "Cᵥ" => Nonempty.some (fits ha hb v (T (OddPlace.p v) (OddPlace.odd v)))
local notation "B₀" => PlaneTate.power (transport ha hb T basis bound) d
variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] [Module k Z] [IsAlgClosed k]


def traceMatrix {p : ℕ} [Fact p.Prime] (A : PlaneForm (PadicInt.subring p))
    (x y : I × J → Fin 2 → ℚ_[p]) : ℚ_[p] :=
  ∑ i, ∑ j, ∑ l, ((Algebra.trace ℚ F ((d i).val * b j * b l) : ℚ) : ℚ_[p]) *
    A.form (x (i,j)) (y (i,l))

/-- The geometric input uses the trace matrix of the rational polarization
on the original power, before the local symplectic bases are chosen. -/
structure PowerPairing {P : TatePower F I k (I × J)} (q : TateQuotient P X)
    (U : TateLevels F I k Z X) where
  exponent : ℕ
  form : ∀ p : ℕ, ∀ [Fact p.Prime], Odd p → PlaneForm (PadicInt.subring p)
  commutator : ∀ p : ℕ, ∀ [Fact p.Prime], ∀ h : Odd p, ∀ h' : (p : k) ≠ 0,
    ∀ (j : OddIndex) r s (x y : I × J → Fin 2 → ℚ_[p]),
      (U.torsion j).label r = quotientPoint (T p h) q x →
      (U.torsion j).label s = quotientPoint (T p h) q y →
      (U.level j).Pairing r.toMul s.toMul (rationalCharacter p h'
        ((j.n : ℚ_[p])^2 * 2^exponent * traceMatrix d b (form p h) x y))

variable {U : TateLevels F I k Z X}
    (q : TateQuotient ((transport ha hb T basis bound).power d) X) (M : PowerPairing d b T q U)

omit [DecidableEq I] [IsAlgClosed k] in
theorem trace_columns (A : PlaneForm (PadicInt.subring v.p)) (x y : Vec I Kᵥ) :
    traceMatrix d b A (columns d v b ha hb T x) (columns d v b ha hb T y) =
      original d v b (Cᵥ) A x y := rfl

include M in
theorem at_place (same : U.q = q.component) :
    ∃ u : (ringAt v)ˣ, ∀ (j : OddIndex) x y m n,
      (U.torsion j).label x = U.q v m → (U.torsion j).label y = U.q v n →
      (U.level j).Pairing x.toMul y.toMul
        (v.adjusted k M.exponent u (.ofAdd ((j.n : Kᵥ)^2 * Sp.form n m))) := by
  obtain ⟨u,eq⟩ := original_character d v b (Cᵥ) (M.form v.p v.odd)
  refine ⟨u,fun j x y m n h g => ?_⟩
  rw [same,component_eq] at h g
  have p := M.commutator v.p v.odd (v.nonzero k) j x y _ _ h g
  rw [trace_columns,eq] at p
  exact p

def pairing (same : U.q = q.component) : WeilPairings U where
  exponent := M.exponent
  unit v := (at_place d v b ha hb T basis bound q M same).choose
  weil j v := (at_place d v b ha hb T basis bound q M same).choose_spec j

end PrimeTate

end
end ACSP.Arithmetic.HamiltonSplit

