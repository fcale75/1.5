import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# The negative lines of the standard ternary Hermitian form

The first coordinate of a negative vector is nonzero. Normalizing
it to one identifies the space of lines with a Siegel domain
2 Re(z₂) + |z₁|² < 0.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section

abbrev V := Fin 3 → ℂ

def pair (x y : V) : ℂ :=
  x 0 * conj (y 2) + x 1 * conj (y 1) + x 2 * conj (y 0)

def form (x : V) := (pair x x).re

theorem continuous_pair : Continuous (fun p : V × V => pair p.1 p.2) := by
  unfold pair
  fun_prop

theorem continuous_form : Continuous form :=
  Complex.continuous_re.comp (continuous_pair.comp (continuous_id.prodMk continuous_id))

theorem chart (x : V) (h : x 0 = 1) :
    form x = 2 * (x 2).re + Complex.normSq (x 1) := by
  simp [form,pair,h,Complex.mul_conj]
  ring

theorem first_ne {x : V} (neg : form x < 0) : x 0 ≠ 0 := by
  intro e
  simp [form,pair,e,Complex.mul_conj] at neg
  exact (Complex.normSq_nonneg _).not_gt neg

def domain : Set V := {x | x 0 = 1 ∧ form x < 0}
abbrev Line := ↥domain

def center : V := ![1,0,-1]

theorem center_mem : center ∈ domain := by
  refine ⟨rfl,?_⟩
  rw [chart center rfl]
  norm_num [center]

theorem star_convex : StarConvex ℝ center domain := by
  intro x hx a b ha hb e
  have hx' := hx.2
  rw [chart _ hx.1] at hx'
  have first : (a • center + b • x) 0 = 1 := by
    simp only [Pi.add_apply,Pi.smul_apply,hx.1,show center 0 = 1 from rfl,
      ← add_smul,e,one_smul]
  refine ⟨first,?_⟩
  rw [chart _ first]
  simp only [Pi.add_apply,Pi.smul_apply,show center 1 = 0 from rfl,show center 2 = -1 from rfl,
    smul_zero,zero_add,Complex.real_smul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.neg_re,Complex.one_re,zero_mul,sub_zero,map_mul,Complex.normSq_ofReal]
  have less : b * b * Complex.normSq (x 1) ≤ b * Complex.normSq (x 1) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hb (by linarith)) (Complex.normSq_nonneg _)
  by_cases z : b = 0
  · subst b
    norm_num at e ⊢
    linarith
  nlinarith [mul_neg_of_pos_of_neg (lt_of_le_of_ne hb (Ne.symm z)) hx']

instance : PathConnectedSpace Line :=
  isPathConnected_iff_pathConnectedSpace.mp (star_convex.isPathConnected center_mem)

instance : LocallyCompactSpace Line := by
  have c : IsClosed {x : V | x 0 = 1} := isClosed_eq (continuous_apply _) continuous_const
  have o : IsOpen {x : V | form x < 0} := isOpen_lt continuous_form continuous_const
  exact (c.isLocallyClosed.inter o.isLocallyClosed).locallyCompactSpace

end
end ACSP.Picard.NegativeLines
