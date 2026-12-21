import ACSP.WeilDeligneMatrices
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The dual after restriction of scalars

Over the base field pair columns by the trace of their dot product.
There is no assertion that the trace pairing of integral columns is
perfect. We take the dual over fields before choosing a lattice. -/
namespace ACSP.TwoLines.LatticeAtTwo
open Module Matrix LocalInertia
open scoped Matrix
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
local notation "V" => Fin 2 → L

def traceColumn (k L : Type) [Field k] [Field L] [Algebra k L] :
    (Fin 2 → L) →ₗ[k] Module.Dual k (Fin 2 → L) where
  toFun v := {
    toFun w := Algebra.trace k L (v ⬝ᵥ w)
    map_add' x y := by rw [dotProduct_add,map_add]
    map_smul' a w := by rw [dotProduct_smul,map_smul]; rfl }
  map_add' v w := by
    apply LinearMap.ext
    intro x
    exact (congrArg (Algebra.trace k L) (add_dotProduct v w x)).trans (map_add _ _ _)
  map_smul' a v := by
    apply LinearMap.ext
    intro x
    exact (congrArg (Algebra.trace k L) (smul_dotProduct a v x)).trans (map_smul _ _ _)

variable [FiniteDimensional k L] [CharZero k]

theorem traceColumn_injective : Function.Injective (traceColumn k L) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  funext i
  change v i = 0
  by_contra n
  have a : Algebra.trace k L (v ⬝ᵥ Pi.single i (v i)⁻¹) = 0 :=
    LinearMap.congr_fun h _
  rw [dotProduct_single,mul_inv_cancel₀ n,← (algebraMap k L).map_one,
    Algebra.trace_algebraMap,nsmul_eq_mul,mul_one] at a
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos.ne' : finrank k L ≠ 0)) a

def columnDual (k L : Type) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [CharZero k] :
    (Fin 2 → L) ≃ₗ[k] Module.Dual k (Fin 2 → L) :=
  LinearEquiv.ofInjectiveOfFinrankEq (traceColumn k L) traceColumn_injective
    Subspace.dual_finrank_eq.symm

theorem columnDual_action (A : GL (Fin 2) L) (x y : V) :
    columnDual k L ((dualTwo A).val *ᵥ x) y = columnDual k L x ((A⁻¹).val *ᵥ y) := by
  change Algebra.trace k L (((A⁻¹).valᵀ *ᵥ x) ⬝ᵥ y) = Algebra.trace k L (x ⬝ᵥ _)
  rw [Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]

end
end ACSP.TwoLines.LatticeAtTwo
