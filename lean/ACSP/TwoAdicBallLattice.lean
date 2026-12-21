import ACSP.CoefficientOrder
import ACSP.InverseCyclotomic
import Mathlib.Algebra.Module.Lattice

/-! # A bounded unit ball is a lattice over the 2-adic integers

First put the ball inside the span of a scaled basis. In the other
direction every vector has a nonzero scalar multiple in the ball. -/
namespace ACSP.TwoLines.LatticeAtTwo
open Module Matrix OddDivision Hecke
open scoped Matrix
noncomputable section
local notation "Z₂" => ℤ_[2]
local notation "Q₂" => ℚ_[2]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[2] V]
    [FiniteDimensional ℚ_[2] V] [Module ℤ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] V]

theorem ball_lattice (M : Submodule Z₂ V) (h : ∀ x, x ∈ M ↔ ‖x‖ ≤ 1) :
    Submodule.IsLattice Q₂ M := by
  let b := Module.finBasis Q₂ V
  let f := b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨c,hc⟩ := NormedField.exists_lt_norm Q₂ ‖f‖
  have pos := (norm_nonneg f).trans_lt hc
  have nz := norm_pos_iff.mp pos
  constructor
  · let Y := Set.range (fun i => c • b i)
    have fg : (Submodule.span Z₂ Y).FG := Submodule.fg_span (Set.finite_range _)
    apply fg.of_le
    intro x hx
    have bd : ‖f x‖ ≤ ‖c‖ := (f.le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ((h x).mp hx)).trans hc.le)
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _
    have le : ‖b.repr x i‖ ≤ ‖c‖ := (norm_le_pi_norm (f x) i).trans bd
    let a : Z₂ := ⟨b.repr x i / c, by rw [norm_div]; exact (div_le_one pos).mpr le⟩
    have ha : a • (c • b i) = b.repr x i • b i := by
      rw [← IsScalarTower.algebraMap_smul Q₂ a,PadicInt.algebraMap_apply,smul_smul]
      change (b.repr x i / c * c) • b i = _
      rw [div_mul_cancel₀ _ nz]
    rw [← ha]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨i,rfl⟩)
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨d,hd⟩ := NormedField.exists_lt_norm Q₂ ‖x‖
  have pd := (norm_nonneg x).trans_lt hd
  have mem : d⁻¹ • x ∈ M := by
    rw [h,norm_smul,norm_inv,inv_mul_le_iff₀ pd,mul_one]
    exact hd.le
  simpa only [smul_inv_smul₀ (norm_pos_iff.mp pd)] using
    (Submodule.span Q₂ (M : Set V)).smul_mem d (Submodule.subset_span mem)

end
end ACSP.TwoLines.LatticeAtTwo
