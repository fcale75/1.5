import ACSP.CurveWeilValue

/-! # Coordinates and the filtration by order of pole at the origin -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
set_option maxHeartbeats 1200000

/-- Affine evaluations are taken in the trivialization by the canonical section.
At infinity only the kernel of the evaluation matters. -/
structure CoordinateSections (k : Type) [Field k] [CharP k 2]
    (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)] where
  val : ∀ n, Points k → V n →ₗ[k] k
  unit : V 1
  unit_value : ∀ P, P ≠ 0 → val 1 P unit = 1
  unit_zero : val 1 0 unit = 0
  span : ∀ z : V 1, ∃ c : k, z = c • unit
  pad : ∀ n, V n →ₗ[k] V (n+1)
  regular : ∀ n, 0 < n → ∀ P, P ≠ 0 → ∀ z, val (n+1) P (pad n z) = val n P z
  kernel : ∀ n, 0 < n → ∀ z, val (n+1) 0 z = 0 ↔ ∃ w, pad n w = z
  abscissa : ∃ s : V 2, ∀ x y h, val 2 (.some x y h) s = x
  ordinate : ∃ s : V 3, ∀ x y h, val 3 (.some x y h) s = y
  multiplyX : ∀ n, 2 ≤ n → ∀ s : V n, ∃ t : V (n+2), ∀ x y h,
    val (n+2) (.some x y h) t = val n (.some x y h) s * x

namespace CoordinateSections
variable (D : CoordinateSections k V)

def reads (s : V n) (z : Space k n) : Prop :=
  ∀ x y h, D.val n (.some x y h) s = read z x y

def exactPole (n : ℕ) : Prop :=
  ∃ (s : V n) (z : Space k n), D.reads s z ∧ (poly z).natDegree = n

theorem pole_two : D.exactPole 2 := by
  obtain ⟨s,h⟩ := D.abscissa
  have e : (normPoly (X : k[X]) 0).natDegree = 2 := by simp [normPoly]
  refine ⟨s,make _ _ e.le,?_,e⟩
  intro x y g
  simp [h,read,make]

theorem pole_three : D.exactPole 3 := by
  obtain ⟨s,h⟩ := D.ordinate
  have e : (normPoly (0 : k[X]) 1).natDegree = 3 := by simp [normPoly]
  refine ⟨s,make _ _ e.le,?_,e⟩
  intro x y g
  simp [h,read,make]

theorem pole_step (large : 2 ≤ n) (a : D.exactPole n) : D.exactPole (n+2) := by
  obtain ⟨s,z,r,e⟩ := a
  obtain ⟨t,h⟩ := D.multiplyX n large s
  have u : (normPoly (X : k[X]) 0).natDegree = 2 := by simp [normPoly]
  let x₀ : Space k 2 := make _ _ u.le
  refine ⟨t,times z x₀,?_,?_⟩
  · intro x y g
    rw [h,r x y g,read_times _ _ g]
    simp [x₀,read,make]
  · have w : (poly x₀).natDegree = 2 := u
    have f : poly z ≠ 0 := fun eq => by rw [eq,natDegree_zero] at e; omega
    have g : poly x₀ ≠ 0 := fun eq => by rw [eq,natDegree_zero] at w; omega
    rw [poly_times,natDegree_mul f g,e,w]

theorem exact_pole (large : 2 ≤ n) : D.exactPole n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => omega
    | 2 => exact D.pole_two
    | 3 => exact D.pole_three
    | r+4 => exact D.pole_step (by omega) (ih (r+2) (by omega) (by omega))

end CoordinateSections
end
end ACSP.Inversion.HamiltonCurve.Pole
