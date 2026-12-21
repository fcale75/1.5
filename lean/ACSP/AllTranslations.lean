import ACSP.UnitaryTranslations

/-! # Upper and lower unitriangular matrices generate the split group -/
namespace ACSP.QuasiSplit
open Matrix
open scoped Matrix
noncomputable section
local notation "Mat" => Matrix (Fin 3) (Fin 3)
local notation "SL" => Matrix.SpecialLinearGroup (Fin 3)
variable {E : Type} [Field E]

variable {S : Subgroup (SL E)} (h : ∀ b x y z, flag b x y z ∈ S)

set_option maxHeartbeats 800000 in
include h in
theorem all_flags (g : SL E) : g ∈ S := by
  have tr {i j : Fin 3} (ne : i ≠ j) (a : E) : SpecialLinearGroup.transvection ne a ∈ S := by
    have e : ∃ (b : Bool) (x y z : E), SpecialLinearGroup.transvection ne a = flag b x y z := by
      refine ⟨decide (i < j),if j = 1 then a else 0, if i = 1 then a else 0,
        if i ≠ 1 ∧ j ≠ 1 then a else 0,?_⟩
      apply Subtype.ext
      ext k l
      fin_cases i <;> fin_cases j <;> try exact (ne rfl).elim
      all_goals fin_cases k <;> fin_cases l <;> simp [SpecialLinearGroup.transvection_coe,flag]
    obtain ⟨b,x,y,z,eq⟩ := e
    rw [eq]
    exact h b x y z
  have w {i j : Fin 3} (ne : i ≠ j) (a : E) : SplitSL.w ne a ∈ S :=
    mul_mem (mul_mem (tr _ _) (tr _ _)) (tr _ _)
  apply SpecialLinearGroup.diagonal_transvection_induction' _ g
  · intro i j ne a ha
    rw [SplitSL.diag_eq ne ha]
    exact mul_mem (w _ _) (inv_mem (w _ _))
  · exact fun _ _ => tr
  · exact fun _ _ => mul_mem

end
end ACSP.QuasiSplit
