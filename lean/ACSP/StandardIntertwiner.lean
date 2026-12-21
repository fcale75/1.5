import ACSP.QuaternionLevi
import ACSP.SpecialPerfect

/-!
# A nonzero intertwiner with the standard representation

An invariant kernel containing a vector with nonzero j-th coordinate
contains each basis vector away from j by transvections. One more
transvection gives the missing basis vector.
-/
namespace ACSP.SplitUnitary
open Matrix Hermitian Hermitian.Form Module
open scoped Matrix
noncomputable section
variable {P D V : Type} [Field P] [Ring D] [AddCommGroup V] [Module D V] [Algebra P D]
local notation "M" => Matrix (Fin 3) (Fin 3) P
local notation "S" => SpecialLinearGroup (Fin 3) P
local notation "S₂" => SpecialLinearGroup (Fin 3) (P × P)

theorem invertible_intertwiner {B : M} (nz : B ≠ 0)
    (stable : ∀ X : S, ∃ Y : M, B * X.val = Y * B) : B.det ≠ 0 := by
  intro sing
  obtain ⟨x,hx,k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr sing
  have step {i j : Fin 3} (ne : i ≠ j) (v : Fin 3 → P)
      (hv : B *ᵥ v = 0) (nonzero : v j ≠ 0) : B *ᵥ Pi.single i 1 = 0 := by
    obtain ⟨Y,hY⟩ := stable (SpecialLinearGroup.transvection ne (v j)⁻¹)
    have hit := congrArg (fun Z : M => Z *ᵥ v) hY
    rw [← mulVec_mulVec,← mulVec_mulVec,hv,mulVec_zero,SpecialLinearGroup.transvection_coe,
      add_mulVec,one_mulVec,single_mulVec_eq,inv_mul_cancel₀ nonzero,one_smul,
      mulVec_add,hv,zero_add] at hit
    exact hit
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  apply nz
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  by_cases ne : i = j
  · subst i
    obtain ⟨l,hl⟩ := exists_ne j
    exact step hl.symm _ (step hl x k hj) (by simp)
  exact step ne x k hj

end
end ACSP.SplitUnitary
