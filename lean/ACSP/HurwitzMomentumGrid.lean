import ACSP.HurwitzPackedPhase

/-! # The grid visits every momentum exactly once -/
namespace ACSP.Hurwitz.FiniteModel
open Formula Matrix
noncomputable section
variable {p : ℕ} (hp : p = 3 ∨ p = 5)

def InBox (p : ℕ) (x : Point) : Prop := x.x < p ∧ x.y < p ∧ x.z < p

theorem recover_point {x : Point} (hx : InBox p x) :
    pointOfVector (vectorOfPoint p x) = x := by
  simp [pointOfVector,vectorOfPoint,ZMod.val_natCast_of_lt hx.1,
    ZMod.val_natCast_of_lt hx.2.1,ZMod.val_natCast_of_lt hx.2.2]

include hp in
theorem grid_in_box (i : ℕ) (hi : i < p^3) : InBox p (grid p i) := by
  rcases hp with rfl|rfl <;> simp only [InBox,grid] <;> omega

include hp in
theorem grid_order (i : ℕ) :
    let x := grid p i
    x.x * (p*p) + x.y * p + x.z = i := by
  rcases hp with rfl|rfl <;> simp only [grid] <;> omega

include hp in
theorem grid_bijective [NeZero p] :
    Function.Bijective (fun i : Fin (p^3) => vectorOfPoint p (grid p i.val)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [Space,ZMod.card]⟩
  intro i j eq
  have h := congrArg pointOfVector eq
  change pointOfVector (vectorOfPoint p (grid p i.val)) =
    pointOfVector (vectorOfPoint p (grid p j.val)) at h
  rw [recover_point (grid_in_box hp _ i.isLt),recover_point (grid_in_box hp _ j.isLt)] at h
  apply Fin.ext
  exact (grid_order hp i.val).symm.trans ((congrArg
    (fun x : Point => x.x * (p*p) + x.y * p + x.z) h).trans (grid_order hp j.val))

include hp in
theorem grid_sum [NeZero p] {k : Type} [Field k]
    (f : ℕ → k) (g : Space (ZMod p) → k)
    (h : ∀ i < p^3, f i = g (vectorOfPoint p (grid p i))) :
    (∑ i ∈ Finset.range (p^3), f i) = ∑ x, g x := by
  rw [Finset.sum_range]
  exact Fintype.sum_bijective _ (grid_bijective hp) _ _ (fun i => h i.val i.isLt)

end
end ACSP.Hurwitz.FiniteModel
