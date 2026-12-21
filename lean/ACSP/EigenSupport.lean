import ACSP.DivisionHeckePull

/-! # Support of an eigenvector in a simultaneous eigenbasis -/
namespace ACSP.LocalGroups
noncomputable section

namespace EigenSupport
variable {J K X : Type} [Field K] [AddCommGroup X] [Module K X]
    (b : Module.Basis J K X) {x : X}

theorem coefficient (T : X →ₗ[K] X) (d : J → K) (diag : ∀ j, T (b j) = d j • b j)
    {a : K} (eig : T x = a • x) {i : J} (hi : b.repr x i ≠ 0) : a = d i := by
  classical
  have e : (b.coord i).comp T = d i • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply,diag,map_smul,LinearMap.smul_apply]
    by_cases h : j = i
    · rw [h]
    · simp [Module.Basis.coord_apply,Module.Basis.repr_self,Ne.symm h]
  have h := DFunLike.congr_fun e x
  rw [LinearMap.comp_apply,eig,map_smul,LinearMap.smul_apply] at h
  exact mul_right_cancel₀ hi h

theorem nonempty (hx : x ≠ 0) : ∃ i, b.repr x i ≠ 0 := by
  by_contra! h
  exact hx (b.repr.injective (by rw [map_zero]; exact Finsupp.ext h))

theorem mem (M : Submodule K X) (h : ∀ i, b.repr x i ≠ 0 → b i ∈ M) : x ∈ M := by
  rw [← b.linearCombination_repr x,Finsupp.linearCombination_apply,Finsupp.sum]
  exact M.sum_mem fun i hi => M.smul_mem _ (h i (Finsupp.mem_support_iff.mp hi))

end EigenSupport
end
end ACSP.LocalGroups
