import ACSP.RealAlbertAxis
import ACSP.AlbertChartTopology

/-! # The line halfway from a coordinate axis to a normalized column -/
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

def bisector (i : Fin 3) (x : Fin 3 → O) (s : ℝ) : Fin 3 → O :=
  fun j => if i = j then (1+s) • (1:O) else x j

omit [FiniteDimensional ℝ O] in
theorem norm_scalar_one (s : ℝ) : M.norm (s • (1:O)) = s^2 := by
  have h : M.norm 1 = 1 := by
    apply smul_left_injective ℝ (one_ne_zero : (1:O) ≠ 0)
    dsimp only
    rw [← M.norm_eq,star_one,mul_one,one_smul]
  rw [M.norm_smul,h,mul_one]

variable {i : Fin 3} {x : Fin 3 → O} {s : ℝ}
    (xi : x i = 1) (hs : 0 < s) (len : columnLength M (weights d) x = ((weights d) i).val * s^2)
local notation "y₀" => bisector i x s
local notation "w₀" => ((weights d) i : ℝ)

omit [FiniteDimensional ℝ O] in
include xi len in
theorem bisector_length : L y₀ = w₀ * (2*s*(1+s)) := by
  have u : M.norm 1 = 1 := by simpa using norm_scalar_one M 1
  have delta (j : Fin 3) : (H j).val * M.norm (y₀ j) - (H j).val * M.norm (x j) =
      if i = j then w₀ * ((1+s)^2 - 1) else 0 := by
    by_cases h : i = j
    · subst j
      simp [bisector,xi,u,norm_scalar_one,mul_sub]
    simp [bisector,h]
  have a : L y₀ - L x = w₀ * ((1+s)^2 - 1) := by
    simp only [columnLength,← Finset.sum_sub_distrib,delta,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  rw [len] at a
  linear_combination a

omit [FiniteDimensional ℝ O] in
include xi hs len in
theorem bisector_col (j : Fin 3) :
    P y₀ j i + P y₀ j i - (1 : Mat O) j i = s⁻¹ • x j := by
  have hi := (H i).ne_zero
  have hp : 0 < 1 + s := by positivity
  have yi : y₀ i = (1+s) • (1:O) := by simp [bisector]
  rw [← two_smul ℝ,projector,Matrix.of_apply,yi,M.scalar,star_one,mul_smul_comm,
    mul_one,smul_smul,smul_smul,bisector_length M xi len]
  have eq : (2:ℝ) * (w₀ / (w₀ * (2*s*(1+s)))) * (1+s) = s⁻¹ := by field_simp
  rw [eq]
  by_cases h : i = j
  · subst j
    rw [yi,xi,Matrix.one_apply_eq,smul_smul,mul_add,inv_mul_cancel₀ hs.ne',
      mul_one,add_smul,one_smul,add_sub_cancel_right]
  simp [bisector,h,Ne.symm h]

omit [FiniteDimensional ℝ O] in
include xi hs len in
theorem bisector_row (k : Fin 3) :
    P y₀ i k + P y₀ i k - (1 : Mat O) i k = ((H k).val / w₀ * s⁻¹) • star (x k) := by
  by_cases h : i = k
  · subst k
    rw [bisector_col M xi hs len i,div_self (H i).ne_zero,one_mul,xi,star_one]
  have hi := (H i).ne_zero
  have hp : 0 < 1 + s := by positivity
  have yi : y₀ i = (1+s) • (1:O) := by simp [bisector]
  rw [← two_smul ℝ,projector,Matrix.of_apply,yi,smul_mul_assoc,one_mul,smul_smul,smul_smul,
    bisector_length M xi len,Matrix.one_apply,ite_eq_right h,sub_zero,
    show y₀ k = x k from ite_eq_right h]
  congr 1
  field_simp

end
end ACSP.Cayley.Double.Corner
