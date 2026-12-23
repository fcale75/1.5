import ACSP.WhittakerShears

/-! # Double cosets with a maximal diagonal entry -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist Topology Filter Gelfand
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {P : Type} [NontriviallyNormedField P] [IsUltrametricDist P]
local notation "G" => GL (Fin 2) P
local notation "M" => Matrix (Fin 2) (Fin 2) P
variable {r : Pˣ}
variable {ψ : P →+ Additive ℂˣ}
    (integral : ∀ a, ‖a‖ ≤ 1 → ψ a = 0) (small : ‖r.val‖ < 1)

include small in
theorem equal_diagonal_norm {a d s : P} (nz : s ≠ 0)
    (big : ‖s‖ ≤ max ‖a‖ ‖d‖) (le : ‖(a-d)/s‖ ≤ ‖r.val‖) : ‖a‖ = ‖d‖ := by
  by_contra ne
  have e : ‖a‖ ≠ ‖-d‖ := by rwa [norm_neg]
  have lt := le.trans_lt small
  rw [norm_div,div_lt_one (norm_pos_iff.mpr nz),sub_eq_add_neg,
    norm_add_eq_max_of_norm_ne_norm e,norm_neg] at lt
  exact (not_lt.mpr big) lt

theorem diagonal_reflect (g : G) (nz : g.val 0 0 ≠ 0)
    (eq : ‖g.val 0 0‖ = ‖g.val 1 1‖)
    (le : ‖(g.val 0 0 - g.val 1 1) / g.val 0 0‖ ≤ ‖r.val‖) :
    reflected integral small g := by
  have nd : g.val 1 1 ≠ 0 := norm_pos_iff.mp (eq ▸ norm_pos_iff.mpr nz)
  let t := Units.mk0 (g.val 1 1 / g.val 0 0) (div_ne_zero nd nz)
  let s := Units.mk0 (g.val 0 0 / g.val 1 1) (div_ne_zero nz nd)
  have ht : ‖t.val - 1‖ ≤ ‖r.val‖ := by
    change ‖g.val 1 1 / g.val 0 0 - 1‖ ≤ _
    rw [div_sub_one nz,norm_div,norm_sub_rev,← norm_div]
    exact le
  have hs : ‖s.val - 1‖ ≤ ‖r.val‖ := by
    change ‖g.val 0 0 / g.val 1 1 - 1‖ ≤ _
    rw [div_sub_one nd,norm_div,← eq,← norm_div]
    exact le
  have h : torus t 1 ∈ depth r small := by
    apply depth_entries.mpr
    rw [torus_val]
    exact ⟨ht,by simp,by simp,by simp⟩
  have k : torus 1 s ∈ depth r small := by
    apply depth_entries.mpr
    rw [torus_val]
    exact ⟨by simp,by simp,by simp,hs⟩
  refine shear_reflection integral small g h k (by simp [torus_val]) ?_
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reverseGL,reflect,torus_val,t,s,Matrix.mul_apply,Matrix.vecMul,dotProduct,
      Fin.sum_univ_two] <;> field_simp

end
end ACSP.ClassSet.Kirillov
