import ACSP.ClosedResidue
import ACSP.IntegralHeisenbergCyclic

/-! # The maximum of the absolute values of a test function -/
namespace ACSP.Weil.Schwartz
noncomputable section
variable {E X : Type} [NormedField E] [TopologicalSpace X] [Nonempty X]
set_option maxHeartbeats 1800000

theorem has_peak (f : Schwartz E X) : ∃ x, ∀ y, ‖f.val y‖ ≤ ‖f.val x‖ := by
  by_cases nz : ∃ x, f.val x ≠ 0
  · obtain ⟨x,hx⟩ := nz
    obtain ⟨z,_,hz⟩ := f.property.2.exists_isMaxOn ⟨x,hx⟩ f.property.1.continuous.norm.continuousOn
    refine ⟨z,fun y => ?_⟩
    by_cases hy : f.val y = 0
    · rw [hy,norm_zero]; exact norm_nonneg _
    exact hz hy
  push Not at nz
  exact ⟨Classical.arbitrary X,by simp [nz]⟩

def peak (f : Schwartz E X) := (has_peak f).choose

def maximum (f : Schwartz E X) : ℝ := ‖f.val (peak f)‖

theorem le_maximum (f : Schwartz E X) (x : X) : ‖f.val x‖ ≤ maximum f :=
  (has_peak f).choose_spec x

theorem maximum_le (f : Schwartz E X) (r : ℝ) : maximum f ≤ r ↔ ∀ x, ‖f.val x‖ ≤ r :=
  ⟨fun h x => (le_maximum f x).trans h,fun h => h _⟩

theorem maximum_pos {f : Schwartz E X} (ne : f ≠ 0) : 0 < maximum f := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (show f.val ≠ 0 from fun h => ne (Subtype.ext h))
  exact (norm_pos_iff.mpr hx).trans_le (le_maximum f x)

theorem maximum_smul (a : E) (f : Schwartz E X) :
    maximum (a • f) = ‖a‖ * maximum f := by
  apply le_antisymm
  · apply (maximum_le _ _).mpr
    intro x
    change ‖a * f.val x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (le_maximum _ _) (norm_nonneg _)
  · unfold maximum
    rw [← norm_mul]
    exact le_maximum (a • f) (peak f)

theorem maximum_neg (f : Schwartz E X) : maximum (-f) = maximum f := by
  rw [← neg_one_smul E f,maximum_smul,norm_neg,norm_one,one_mul]

end
end ACSP.Weil.Schwartz
