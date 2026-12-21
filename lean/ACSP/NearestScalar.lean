import ACSP.DivisionNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A unit separated from the scalar line -/
namespace ACSP.LocalQuaternion
open ACSP.Hermitian Module
noncomputable section

open Metric
open scoped Classical
variable {K D : Type} [NontriviallyNormedField K] [NormedDivisionRing D]
    [NormedAlgebra K D] [FiniteDimensional K D] [ProperSpace K]

/-- Take a shortest representative modulo the span of 1 and x. -/
theorem shortest (dim : 2 < finrank K D) (x : D) :
    ∃ y : D, y ≠ 0 ∧ ∀ a b : K, ‖y‖ ≤ ‖y - (a • (1:D) + b • x)‖ := by
  let S : Finset D := {1,x}
  let W := Submodule.span K (S : Set D)
  have h : finrank K W < finrank K D := by
    refine lt_of_le_of_lt ?_ dim
    exact (finrank_span_finset_le_card (R := K) S).trans
      ((Finset.card_insert_le _ _).trans (by simp))
  obtain ⟨z,hz⟩ := W.exists_of_finrank_lt h
  have nz : z ∉ W := by simpa using hz 1 one_ne_zero
  have := FiniteDimensional.proper K D
  obtain ⟨w,hw,e⟩ := exists_mem_closure_infDist_eq_dist
    (show (W : Set D).Nonempty from ⟨0,W.zero_mem⟩) z
  rw [W.closed_of_finiteDimensional.closure_eq] at hw
  refine ⟨z-w,sub_ne_zero.mpr (fun eq => nz (eq.symm ▸ hw)),fun a b => ?_⟩
  have m : w + (a • (1:D) + b • x) ∈ W :=
    W.add_mem hw (W.add_mem (W.smul_mem a (Submodule.subset_span (by simp [S])))
      (W.smul_mem b (Submodule.subset_span (by simp [S]))))
  rw [sub_sub,← dist_eq_norm_sub,← dist_eq_norm_sub,← e]
  exact infDist_le_dist_of_mem m

def Separated (K : Type) [NontriviallyNormedField K] [NormedAlgebra K D] (u : D) : Prop :=
  ‖u‖ = 1 ∧ ∀ c : K, 1 ≤ ‖u - algebraMap K D c‖

omit [FiniteDimensional K D] [ProperSpace K] in
theorem scale_shortest {x : D} (n : x ≠ 0)
    (best : ∀ a : K, ‖x‖ ≤ ‖x - a • (1:D)‖)
    (matchNorm : ∃ r : K, ‖x‖ = ‖r‖) : ∃ u : D, Separated K u := by
  obtain ⟨r,e⟩ := matchNorm
  have p := norm_pos_iff.mpr n
  rw [e] at p
  refine ⟨r⁻¹ • x,by rw [norm_smul,norm_inv,e,inv_mul_cancel₀ p.ne'],fun c => ?_⟩
  have eq : r • (r⁻¹ • x - algebraMap K D c) = x - (r*c) • (1:D) := by
    rw [smul_sub,smul_inv_smul₀ (norm_pos_iff.mp p),mul_smul,Algebra.smul_def c,mul_one]
  have h := best (r*c)
  rw [e,← eq,norm_smul] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) p

theorem separated (dim : 2 < finrank K D)
    (parity : ∀ x y : D, x ≠ 0 → y ≠ 0 →
      (∃ r : K, ‖x‖ = ‖r‖) ∨ (∃ r : K, ‖y‖ = ‖r‖) ∨ ∃ r : K, ‖y/x‖ = ‖r‖) :
    ∃ u : D, Separated K u := by
  obtain ⟨x,nx,hx⟩ := shortest dim 1
  obtain ⟨y,ny,hy⟩ := shortest dim x
  rcases parity x y nx ny with h|h|h
  · exact scale_shortest nx (fun a => by simpa using hx a 0) h
  · exact scale_shortest ny (fun a => by simpa using hy a 0) h
  apply scale_shortest (div_ne_zero ny nx) _ h
  intro a
  have e : y/x - a • (1:D) = (y - a • x)/x := by
    rw [sub_div,div_eq_mul_inv (a • x),smul_mul_assoc,mul_inv_cancel₀ nx]
  rw [e,norm_div,norm_div]
  exact div_le_div_of_nonneg_right (by simpa using hy 0 a) (norm_nonneg _)

end
end ACSP.LocalQuaternion

