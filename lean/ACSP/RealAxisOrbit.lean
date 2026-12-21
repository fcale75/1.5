import ACSP.RealUnitVectors
import ACSP.VaryingLevel

/-! # Vectors having the length of the distinguished axis -/
namespace ACSP.Arithmetic.RealIsometries
noncomputable section
open Hermitian Hermitian.QuaternionModel TwoCharts Module Topology
variable {D : Type} [NormedRing D] [StarRing D] [NormedAlgebra ℝ D]
    [FiniteDimensional ℝ D] (B : QuaternionModel ℝ D)
    (ha : B.a < 0) (hb : B.b < 0)
variable [ContinuousStar D] {I : Type} [Fintype I] [DecidableEq I]
    (d : I → ℝˣ) (i : I)
local notation "J" => {j // j ≠ i}
local notation "H" => B.hermitian d

abbrev shell := {x : I → D // (H).h x x = algebraMap ℝ D (d i).val}

omit [ContinuousStar D] [FiniteDimensional ℝ D] [DecidableEq I] in
theorem shell_eq (x : I → D) :
    (H).h x x = algebraMap ℝ D (d i).val ↔ lengthSq B (fun j => (d j).val) x = (d i).val := by
  have : Nontrivial D := B.equiv.symm.injective.nontrivial
  rw [← diagonal_scalar,(algebraMap ℝ D).injective.eq_iff]

variable (pos : ∀ j, j ≠ i → 0 < (d j).val)

def radiusSq (y : J → D) :=
  1 - lengthSq B (fun j : J => (d j.val).val) y / (d i).val

include ha hb pos in
omit [ContinuousStar D] [FiniteDimensional ℝ D] in
theorem radius_pos (neg : (d i).val < 0) (y : J → D) :
    0 < radiusSq B d i y := by
  have nonneg : 0 ≤ lengthSq B (fun j : J => (d j.val).val) y :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (pos j.val j.property).le (norm_nonnegative B ha hb _)
  exact sub_pos.mpr ((div_nonpos_of_nonneg_of_nonpos nonneg neg.le).trans_lt zero_lt_one)

omit [ContinuousStar D] [FiniteDimensional ℝ D] in
theorem separate_axis (x : I → D) :
    lengthSq B (fun j => (d j).val) x = (d i).val * norm B (x i) +
      lengthSq B (fun j : J => (d j.val).val) (fun j => x j.val) := by
  let f := fun j => (d j).val * norm B (x j)
  have a := Fintype.sum_subtype_add_sum_subtype (fun j => j = i) f
  have h : ∑ j : {j // j = i}, f j.val = f i := by
    let : Unique {j // j = i} := ⟨⟨⟨i,rfl⟩⟩,fun j => Subtype.ext j.property⟩
    rw [Fintype.sum_unique]
    rfl
  rw [Subsingleton.elim (Subtype.fintype (fun j => j = i)) (Fintype.subtypeEq i),h] at a
  exact a.symm

def split_axis : shell B d i ≃ₜ (normForm B ha hb).family (radiusSq B d i) :=
  (Homeomorph.piSplitAt i (fun _ => D)).subtype (by
    intro x
    change (H).h x x = algebraMap ℝ D (d i).val ↔
      norm B (x i) = radiusSq B d i (fun j => x j.val)
    rw [shell_eq,separate_axis B d i,radiusSq,eq_sub_iff_add_eq]
    conv_rhs => rw [← mul_right_inj' (d i).ne_zero,mul_add,mul_div_cancel₀ _ (d i).ne_zero,mul_one])

include pos in
theorem negative_shell (neg : (d i).val < 0) (ha : B.a < 0) (hb : B.b < 0) :
    SimplyConnectedSpace (shell B d i) := by
  have c : Continuous (radiusSq B d i) :=
    continuous_const.sub ((length_ct B _).div_const _)
  let e := (split_axis B ha hb d i).trans
    ((normForm B ha hb).rescale _ c (radius_pos B ha hb d i pos neg))
  have := units_simply B ha hb
  have : SimplyConnectedSpace ((normForm B ha hb).level × (J → D)) := simply_prod
  exact e.toHomotopyEquiv.simplyConnectedSpace

omit [DecidableEq I] in
theorem positive_shell (all : ∀ j, 0 < (d j).val) (ha : B.a < 0) (hb : B.b < 0) :
    SimplyConnectedSpace (shell B d i) := by
  have : Nonempty I := ⟨i⟩
  let a := fun j => (d j).val / (d i).val
  have pos' (j) : 0 < a j := div_pos (all j) (all i)
  let e : shell B d i ≃ₜ (diagonalForm B ha hb a pos').level :=
    (Homeomorph.refl (I → D)).subtype (by
      intro x
      change (H).h x x = algebraMap ℝ D (d i).val ↔ lengthSq B a x = 1
      rw [shell_eq,← div_eq_one_iff_eq (d i).ne_zero]
      simp only [lengthSq,a,Finset.sum_div,div_mul_eq_mul_div])
  have := vectors_simply B ha hb a pos'
  exact e.toHomotopyEquiv.simplyConnectedSpace

end
end ACSP.Arithmetic.RealIsometries
