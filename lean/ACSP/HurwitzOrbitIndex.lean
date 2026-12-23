import ACSP.HurwitzMomentumGrid

/-! # The index of a sign representative -/
namespace ACSP.Hurwitz.FiniteModel
open Formula Matrix
noncomputable section
variable {p : ℕ} (hp : p = 3 ∨ p = 5)

def orbitCount (p : ℕ) := p^3 / 2 + 1

include hp in
theorem representative_data (i : ℕ) (hi : i < orbitCount p) :
    InBox p (Formula.point p i) ∧ rep p (Formula.point p i) = true ∧ index p (Formula.point p i) = i := by
  have chk : ∀ l : Fin (orbitCount p),
      let x := Formula.point p l.val
      x.x < p ∧ x.y < p ∧ x.z < p ∧ rep p x = true ∧ index p x = l.val := by
    rcases hp with rfl|rfl <;> decide +kernel
  obtain ⟨a,b,c,h⟩ := chk ⟨i,hi⟩
  exact ⟨⟨a,b,c⟩,h⟩

include hp in
theorem representative_inverse {c : Point} (hc : InBox p c) (sign : rep p c = true) :
    Formula.point p (index p c) = c := by
  have chk : ∀ i : Fin (p^3),
      let x := grid p i.val
      let y := Formula.point p (index p x)
      rep p x = true → y.x = x.x ∧ y.y = x.y ∧ y.z = x.z := by
    rcases hp with rfl|rfl <;> decide +kernel
  have : NeZero p := ⟨by omega⟩
  obtain ⟨i,eq⟩ := (grid_bijective hp).2 (vectorOfPoint p c)
  have he : grid p i.val = c :=
    (recover_point (grid_in_box hp _ i.isLt)).symm.trans
      ((congrArg pointOfVector eq).trans (recover_point hc))
  subst c
  obtain ⟨x,y,z⟩ := chk i sign
  have ext (u v : Point) (e : u.x = v.x) (f : u.y = v.y) (g : u.z = v.z) : u = v := by
    cases u; cases v; congr
  exact ext _ _ x y z

include hp in
theorem representative_iff {c : Point} (hc : InBox p c) (j : ℕ) (hj : j < orbitCount p) :
    (rep p c = true ∧ index p c = j) ↔
      vectorOfPoint p c = vectorOfPoint p (Formula.point p j) := by
  obtain ⟨box,sign,idx⟩ := representative_data hp j hj
  constructor
  · rintro ⟨ok,rfl⟩
    rw [representative_inverse hp hc ok]
  intro eq
  have e := (recover_point hc).symm.trans ((congrArg pointOfVector eq).trans (recover_point box))
  rw [e]
  exact ⟨sign,idx⟩

end
end ACSP.Hurwitz.FiniteModel
