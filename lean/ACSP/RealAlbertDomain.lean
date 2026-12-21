import ACSP.RealAlbertSection

/-! # Every normalized real chart is star convex -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
open scoped Matrix Matrix.Norms.Elementwise LocalAlbert
noncomputable section
attribute [local instance] LocalAlbert.group
variable {O : Type} [NormedEntries O] [NormedSpace ℝ O] [StarRing O]
    [IsScalarTower ℝ O O] [SMulCommClass ℝ O O] [FiniteDimensional ℝ O] [Nontrivial O]
    {d : ℝˣ} {S : ScalarStar ℝ O} (M : Composition ℝ O)
    (dim : finrank ℝ O = 8) (pos : ∀ x : O, x ≠ 0 → 0 < M.norm x)
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
open Coordinates
local notation "H" => weights d
local notation "L" => columnLength M (weights d)
local notation "P" => projector M (weights d)
local notation "V" => (Fin 3 → O)

variable (d S) (i : Fin 3)
local notation "w₀" => ((weights d) i : ℝ)

local notation "X" => lineDomain d M i
local notation "c₀" => (Pi.single i (1:O) : Fin 3 → O)

omit [FiniteDimensional ℝ O] in
theorem line_center : c₀ ∈ X := by
  have one : M.norm 1 = 1 := by simpa using norm_scalar_one M 1
  have zero : M.norm 0 = 0 := by simpa using norm_scalar_one M 0
  have l : L c₀ = w₀ := by
    rw [columnLength,Finset.sum_eq_single i]
    · simp [one]
    · intro j _ h
      simp [Pi.single_eq_of_ne h,zero]
    · simp
  exact ⟨Pi.single_eq_same _ _,by rw [l,div_self (H i).ne_zero]; exact zero_lt_one⟩

omit [FiniteDimensional ℝ O] in
theorem line_star : StarConvex ℝ c₀ X := by
  intro x hx a b ha hb ab
  let y := a • c₀ + b • x
  have yi : y i = 1 := by
    simp only [y,Pi.add_apply,Pi.smul_apply,hx.1,Pi.single_eq_same,← add_smul,ab,one_smul]
  refine ⟨yi,?_⟩
  have one : M.norm 1 = 1 := by simpa using norm_scalar_one M 1
  have delta (j : Fin 3) : (H j).val * M.norm (y j) - b^2 * ((H j).val * M.norm (x j)) =
      if i = j then (1-b^2) * w₀ else 0 := by
    by_cases h : i = j
    · subst j
      simp [yi,hx.1,one,sub_mul]
    simp [y,h,M.norm_smul,mul_left_comm]
  have eq : L y - b^2 * L x = (1-b^2) * w₀ := by
    simp only [columnLength,Finset.mul_sum,← Finset.sum_sub_distrib,delta,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  change 0 < L y / w₀
  rw [eq_add_of_sub_eq eq,add_div,mul_div_cancel_right₀ _ (H i).ne_zero,mul_div_assoc]
  have hp := hx.2
  by_cases h : b = 0
  · simp [h]
  have small : b^2 ≤ 1 := by nlinarith
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr small) (mul_pos (sq_pos_of_ne_zero h) hp)

omit [FiniteDimensional ℝ O] in
theorem line_simply : SimplyConnectedSpace X := by
  have := (line_star d M i).contractibleSpace ⟨_,line_center d M i⟩
  infer_instance

end
end ACSP.Cayley.Double.Corner
