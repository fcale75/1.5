import ACSP.NeatUnits

/-! # Bounding eigenvalues by choosing a maximal coordinate -/
namespace ACSP.Picard.Sim
open Matrix Shear ClassSet LocalInertia IsUltrametricDist
open scoped Matrix
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {t : ℕ} [Fact t.Prime] {I : Type}
local notation "Ω" => AlgebraicClosure ℚ_[t]
local notation "ι" => algebraMap ℚ_[t] (AlgebraicClosure ℚ_[t])
local notation "O" => PadicInt.subring t
local notation "r" => ‖(t:ℚ_[t])‖

/-- Eigenvalues of a matrix over the splitting field, computed in the algebraic closure. -/
def blockEigenvalue (M : Mat ℚ_[t]) (z : (Ω)ˣ) : Prop :=
  ∃ v : Fin 3 → Ω, v ≠ 0 ∧ ((ι).mapMatrix M) *ᵥ v = z.val • v

theorem eigenvalue_bound {M : Mat ℚ_[t]} {z : (AlgebraicClosure ℚ_[t])ˣ}
    (small : ∀ i j, ‖(M - 1) i j‖ ≤ (r)^2) (ev : blockEigenvalue M z) :
    z ∈ neatUnits t := by
  obtain ⟨v,nz,h⟩ := ev
  obtain ⟨i,_,mx⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) Finset.univ_nonempty
  have pos : 0 < ‖v i‖ := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    exact (norm_pos_iff.mpr hj).trans_le (mx j (Finset.mem_univ j))
  have sub : ((ι).mapMatrix (M - 1)) *ᵥ v = (z.val - 1) • v := by
    rw [map_sub,map_one,sub_mulVec,one_mulVec,h,sub_smul,one_smul]
  change ‖z.val-1‖ ≤ (r)^2
  apply le_of_mul_le_mul_right _ pos
  rw [← norm_mul,← smul_eq_mul,← Pi.smul_apply,← sub,mulVec,dotProduct]
  apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (sq_nonneg _) pos.le)
  intro j hj
  rw [norm_mul]
  change ‖ι ((M-1) i j)‖ * ‖v j‖ ≤ _
  rw [norm_base]
  exact mul_le_mul (small i j) (mx j hj) (norm_nonneg _) (sq_nonneg _)

theorem principal_eigenvalue {M : Mat ℚ_[t]} {z : (AlgebraicClosure ℚ_[t])ˣ}
    (h : ∃ X : Mat O, M = entry ((t:O)^2) X) (ev : blockEigenvalue M z) :
    z ∈ neatUnits t := by
  apply eigenvalue_bound _ ev
  obtain ⟨X,rfl⟩ := h
  intro i j
  rw [entry_val,add_sub_cancel_left,Matrix.smul_apply,smul_eq_mul,norm_mul,
    Subring.coe_pow,Subring.coe_natCast,norm_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (X i j).property

end
end ACSP.Picard.Sim

