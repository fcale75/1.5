import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Completeness
import ACSP.LocalPower
import ACSP.PathTube
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Order.Archimedean

namespace ACSP.RealProduct
open NormedSpace ContinuousLinearMap Topology Filter Set
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A" => (E →L[ℝ] E)
local notation "B" => (E →L[ℝ] E →L[ℝ] E)

/-- The action on the output of a bilinear map. -/
def output (a : A) : B →L[ℝ] B :=
  compL ℝ E A A (compL ℝ E E E a)

/-- Simultaneous substitution in both arguments. -/
def inputs (a : A) : B →L[ℝ] B :=
  (compL ℝ E A A ((compL ℝ E E E).flip a)).comp ((compL ℝ E E A).flip a)

def Preserves (m : B) (a : A) : Prop := ∀ x y, a (m x y) = m (a x) (a y)

theorem output_cont : Continuous (output (E := E)) :=
  (compL ℝ E A A).continuous.comp (compL ℝ E E E).continuous

theorem inputs_cont : Continuous (inputs (E := E)) :=
  ((compL ℝ E A A).continuous.comp (compL ℝ E E E).flip.continuous).clm_comp
    (compL ℝ E E A).flip.continuous

variable [CompleteSpace E]

private theorem open_operators (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    [CompleteSpace T] {X : Type} [TopologicalSpace X]
    {a b : X → T →L[ℝ] T} (ha : Continuous a) (hb : Continuous b) :
    IsOpen {x | IsUnit (a x + b x)} :=
  Units.isOpen.preimage (ha.add hb)

theorem root_near_one :
    ∀ᶠ a : A in 𝓝 1, ∀ m : B, Preserves m (a*a) → Preserves m a := by
  have unit : IsUnit (output (1:A) + inputs (1:A)) := by
    let c : ℝˣ := Units.mk0 2 two_ne_zero
    let f : B ≃L[ℝ] B := c • ContinuousLinearEquiv.refl ℝ B
    have e : output (1:A) + inputs (1:A) = f.toContinuousLinearMap := by
      ext m x y
      change m x y + m x y = (2:ℝ) • m x y
      rw [two_smul]
    rw [e]
    exact ⟨⟨_,f.symm.toContinuousLinearMap,by ext m : 1; exact f.apply_symm_apply m,
      by ext m : 1; exact f.symm_apply_apply m⟩,rfl⟩
  have near := open_operators B (output_cont (E := E)) inputs_cont
  filter_upwards [near.mem_nhds (x := (1:A)) unit] with a ha
  intro m h
  obtain ⟨u,hu⟩ := (show IsUnit (output a + inputs a) from ha)
  let b := output a m - inputs a m
  have z : (output a + inputs a) b = 0 := by
    ext x y
    change a (a (m x y) - m (a x) (a y)) + (a (m (a x) (a y)) - m (a (a x)) (a (a y))) = 0
    rw [map_sub,sub_add_sub_cancel]
    exact sub_eq_zero.mpr (h x y)
  rw [← hu] at z
  have zero : b = 0 := by
    calc
      b = (u.inv * u.val) b := by rw [u.inv_val]; rfl
      _ = u.inv (u.val b) := rfl
      _ = 0 := by rw [z,map_zero]
  intro x y
  exact sub_eq_zero.mp (show b x y = 0 by rw [zero]; rfl)

end
end ACSP.RealProduct
