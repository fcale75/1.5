import ACSP.DualLocalColumns
import ACSP.DualOddDivision
import ACSP.DualKernelPoints

/-! # From the trace matrix on the power of the curve to the pairings on the quotient -/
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

variable {H Y V : Type} [AddCommGroup H] [AddCommGroup Y] [AddCommGroup V]
    (A : DualMaps F I k X Y H V)
variable (q : TateQuotient (PlaneTate.power (transport ha hb T basis bound) d) X)


/-- Evaluate the pullback of f on the original power with the trace matrix.
Only the second argument needs to come from an integral vector of the quotient. -/
def OnPower (n : ℕ) (f : H) : Prop :=
  ∃ plane : ∀ p : ℕ, ∀ [Fact p.Prime], Odd p → PlaneForm (PadicInt.subring p),
    ∀ (v : OddPlace F) (x : I × J → Fin 2 → ℚ_[v.p]) (y : standardGroup (I := I) v),
      A.test v y (A.ev f (quotientPoint (T v.p v.odd) q x)) =
        Additive.ofMul (rationalCharacter v.p (v.nonzero k)
          ((n : ℚ_[v.p]) * traceMatrix d b (plane v.p v.odd) x (columns d v b ha hb T y.val)))

theorem on_lattices {n : ℕ} {f : H} (h : OnPower d b ha hb T basis bound A q n f) :
    ∃ u, A.OnLattices q u n f := by
  obtain ⟨plane,h⟩ := h
  choose u hu using fun v : OddPlace F => multiple_character d v b ha hb T (plane v.p v.odd)
  refine ⟨u,⟨?_,?_⟩⟩
  · intro v x y
    rw [component_eq d v b ha hb T basis bound,h,hu]
  intro v t ne x y
  by_cases e : v.p = t.p
  · obtain ⟨z,hz,zero⟩ := other_columns d v b ha hb T basis bound q t.odd e x
    rw [hz,h,columns_zero d t b ha hb T _ z (zero t ne) y.val,mul_zero,
      (rationalCharacter_kernel _ _ _).mpr (PadicInt.subring t.p).zero_mem]
    rfl
  exact A.at_different_prime q f v t e x y

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit
