import ACSP.DihedralAuxiliaryComparison
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Finite index for a subgroup containing an integral matrix level -/
namespace ACSP.Hermitian.Orders
open Matrix
noncomputable section
variable {G R I : Type} [Group G] [Ring R] [Fintype I] [DecidableEq I]

theorem finite_index_level [Module.Finite ℤ R] (f : G →* Matrix I I R)
    (H : Subgroup G) {n : ℕ} (pos : n ≠ 0)
    (deep : ∀ g X, f g = 1 + n • X → g ∈ H) : H.FiniteIndex := by
  have : AddGroup.FG R := Module.Finite.iff_addGroup_fg.mp inferInstance
  let N := (nsmulAddMonoidHom (α := R) n).range
  have : N.FiniteIndex := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg R pos
  let q (g : G) (i j : I) : R ⧸ N := (f g i j : R)
  obtain ⟨s,hs⟩ := Function.surjective_iff_hasRightInverse.mp
    (QuotientGroup.mk_surjective (s := H))
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_injective (q ∘ s)
  intro x y e
  have congr (i j : I) : ∃ a : R, n • a = f (s y) i j - f (s x) i j :=
    AddMonoidHom.mem_range.mp (QuotientAddGroup.eq_iff_sub_mem.mp (show
      q (s y) i j = q (s x) i j from congrFun (congrFun e.symm i) j))
  choose a ha using congr
  have diff : n • Matrix.of a = f (s y) - f (s x) := Matrix.ext ha
  have h : (s x)⁻¹ * s y ∈ H := by
    apply deep _ (f (s x)⁻¹ * Matrix.of a)
    rw [← Matrix.mul_smul,diff,mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one,
      add_sub_cancel]
  exact (hs x).symm.trans ((QuotientGroup.eq.mpr h).trans (hs y))

end
end ACSP.Hermitian.Orders
