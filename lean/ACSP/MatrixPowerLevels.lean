import ACSP.PowerLevels
import ACSP.Symplectic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Principal levels in a bounded matrix group

For a uniformizer a, congruence modulo aⁿ means that all entries
of g-1 have norm at most ‖a‖ⁿ. The same construction works with
any nonzero element of norm less than one.
-/
namespace ACSP.Sp.Principal
open Matrix Filter Topology
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NormedField P] [IsUltrametricDist P]
    {K : Subgroup (GroupSp I P)}

def integral (K : Subgroup (GroupSp I P)) : Prop := ∀ g : K, ∀ i j, ‖g.val.val i j‖ ≤ 1

def bound (r : ℝ) (A : Matrix (I ⊕ I) (I ⊕ I) P) : Prop := ∀ i j, ‖A i j‖ ≤ r

variable {r : ℝ} {X Y : Matrix (I ⊕ I) (I ⊕ I) P}

theorem mul (hr : 0 ≤ r) (a : bound 1 X) (b : bound r Y) : bound r (X*Y) := by
  intro i j
  rw [Matrix.mul_apply]
  suffices aux : ∀ s : Finset (I ⊕ I), ‖∑ k ∈ s, X i k * Y k j‖ ≤ r from aux _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le _ ih
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a i k)).trans (b k j)

def level (a : integral K) (hr : 0 < r) : OpenSubgroup K where
  carrier := {g | bound r (g.val.val - 1)}
  one_mem' := by
    change bound r (1-1 : Matrix (I ⊕ I) (I ⊕ I) P)
    rw [sub_self]
    exact fun _ _ => by simpa using hr.le
  mul_mem' := by
    intro g h bg bh
    change bound r (g.val.val * h.val.val - 1)
    rw [show g.val.val * h.val.val - 1 =
      g.val.val * (h.val.val - 1) + (g.val.val - 1) by rw [Matrix.mul_sub,Matrix.mul_one]; abel]
    intro i j
    rw [Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (mul hr.le (a g) bh i j) (bg i j))
  inv_mem' := by
    intro g bg
    have eq : (g⁻¹).val.val * g.val.val = 1 := congrArg
      (fun h : K => h.val.val) (inv_mul_cancel g)
    change bound r ((g⁻¹).val.val - 1)
    rw [show (g⁻¹).val.val - 1 = -((g⁻¹).val.val * (g.val.val - 1)) by
      rw [Matrix.mul_sub,eq,Matrix.mul_one,neg_sub]]
    intro i j
    rw [Matrix.neg_apply,norm_neg]
    exact mul hr.le (a g⁻¹) bg i j
  isOpen' := by
    have eq : {g : K | bound r (g.val.val - 1)} =
        ⋂ i, ⋂ j, {g : K | g.val.val i j ∈ Metric.closedBall
          ((1 : Matrix (I ⊕ I) (I ⊕ I) P) i j) r} := by
      ext g
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,bound,Matrix.sub_apply,Metric.mem_closedBall,
        dist_eq_norm]
    rw [eq]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    exact (IsUltrametricDist.isOpen_closedBall _ hr.ne').preimage
      ((continuous_subtype_val.comp continuous_subtype_val).matrix_elem i j)

def powers (a : integral K) (u : P) (nz : u ≠ 0) (small : ‖u‖ < 1) : Levels.Chain K where
  U n := level a (pow_pos (norm_pos_iff.mpr nz) n)
  anti _ _ le g hg i j := (hg i j).trans (pow_le_pow_of_le_one (norm_nonneg _) small.le le)
  sep := by
    intro g ne
    by_contra! all
    apply ne
    apply Subtype.ext
    apply Subtype.ext
    apply sub_eq_zero.mp
    ext i j
    apply norm_le_zero_iff.mp
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small) (fun n => all n i j)

end
end ACSP.Sp.Principal
