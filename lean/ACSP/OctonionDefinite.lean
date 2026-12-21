import ACSP.OctonionAlternative
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # An octonion algebra positive at every real place -/
namespace ACSP.Cayley.Octonion
open scoped Quaternion
noncomputable section
variable {F : Type} [Field F]
local notation "P" => ℍ[F] × ℍ[F]

open Quaternion Module

scoped instance nonzero : Nontrivial (Octonion F) :=
  inferInstanceAs (Nontrivial (P))

scoped instance finite : FiniteDimensional F (Octonion F) :=
  inferInstanceAs (FiniteDimensional F (P))

theorem dimension (F : Type) [Field F] : finrank F (Octonion F) = 8 := by
  change finrank F (ℍ[F] × ℍ[F]) = 8
  rw [finrank_prod,Quaternion.finrank_eq_four]

theorem quaternion_norm (ν : F →+* ℝ) (a : ℍ[F]) :
    0 ≤ ν (normSq a) ∧ (ν (normSq a) = 0 → a = 0) := by
  rw [normSq_def']
  simp only [map_add,map_pow]
  have hr := sq_nonneg (ν a.re)
  have hi := sq_nonneg (ν a.imI)
  have hj := sq_nonneg (ν a.imJ)
  have hk := sq_nonneg (ν a.imK)
  refine ⟨add_nonneg (add_nonneg (add_nonneg hr hi) hj) hk,?_⟩
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg hr hi) hj) hk,
    add_eq_zero_iff_of_nonneg (add_nonneg hr hi) hj,add_eq_zero_iff_of_nonneg hr hi]
  simp only [sq_eq_zero_iff,map_eq_zero]
  rintro ⟨⟨⟨r,i⟩,j⟩,k⟩
  exact Quaternion.ext _ _ r i j k

theorem positive (ν : F →+* ℝ) (x : Octonion F) (nz : x ≠ 0) :
    0 < ν ((composition F).norm x) := by
  obtain ⟨ha,ea⟩ := quaternion_norm ν x.pair.1
  obtain ⟨hb,eb⟩ := quaternion_norm ν x.pair.2
  change 0 < ν (normSq x.pair.1 + normSq x.pair.2)
  rw [map_add]
  apply lt_of_le_of_ne (add_nonneg ha hb)
  intro e
  obtain ⟨a,b⟩ := (add_eq_zero_iff_of_nonneg ha hb).mp e.symm
  exact nz (show x.pair = (0 : P) from Prod.ext (ea a) (eb b))

end
end ACSP.Cayley.Octonion
