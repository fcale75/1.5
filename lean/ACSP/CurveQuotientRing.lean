import ACSP.OddDescentIntegral
import ACSP.CurveIntegerMatrices
import ACSP.CurveOddOrder
import ACSP.HamiltonTateQuotient

/-! # An explicit full matrix order acting on the quotient of the power -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I : Type} [Field F] [NumberField F]
    (v : OddPlace F)
open HamiltonCurve
open scoped Classical
variable {k J X : Type} [Field k] [CharP k 2] [AddCommGroup X]

variable [Fintype I] {B : TatePower F I k J}

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
namespace TateQuotient

variable (D₀ : TateQuotient B X)
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    [Fintype J] [DecidableEq J] (w : Omega k)


omit [DecidableEq J] in
theorem onto_odd (n : ℕ) (odd : Odd n) : Function.Surjective (n • D₀.φ) := by
  intro x
  obtain ⟨y,rfl⟩ := D₀.onto x
  obtain ⟨m,om,hm⟩ := power_odd y
  obtain ⟨z,rfl⟩ := B.onto m om y hm
  have ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (OddIndex.nz ⟨n,odd⟩)
  refine ⟨B.q ((n : ℚ)⁻¹ • z),?_⟩
  change n • D₀.φ (B.q _) = _
  rw [← map_nsmul,← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ ne]

def integralRing : Subring (Matrix J J Rational) :=
  descentRing (integerMatrix J) (w.powerAction J) D₀.φ

def action : D₀.integralRing w →+* AddMonoid.End X :=
  evaluate (w.powerAction J) matrix_injective D₀.onto_odd

theorem full :
    Submodule.span ℚ (D₀.integralRing w : Set (Matrix J J Rational)) = ⊤ := by
  apply descend_full D₀.onto_odd _ matrix_multiple (B.index * B.index)
    (mul_ne_zero (OddIndex.nz ⟨_,B.bounds.choose_spec.odd⟩) (OddIndex.nz ⟨_,B.bounds.choose_spec.odd⟩))
  intro y hy
  have h : y ∈ B.subgroup := D₀.ker ▸ (show y ∈ D₀.φ.ker from hy)
  exact B.bounds.choose_spec.killed h

theorem factor (p : ℕ) (hp : p.Prime) (odd : Odd p)
    (u : D₀.integralRing w) (zero : ∀ x, p • x = 0 → D₀.action w u x = 0) :
    ∃ z : D₀.integralRing w, u.val = p • z.val :=
  descend_divide matrix_injective D₀.onto_odd p hp odd u zero


end TateQuotient

end
end ACSP.Arithmetic.HamiltonSplit

