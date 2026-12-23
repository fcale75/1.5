import ACSP.HurwitzInnerProduct

/-!
# Only 49 possible middle entries for a common unit neighbour

Normalize the bottom entry to one. Depending on the edge, the pair
of norms N(c), N(b) is (2,0), (3,0), (3,1), (4,0) or (4,2).
In all cases the middle entry of the neighbour has norm below three.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

abbrev EdgeNorms (n b : ℚ) :=
  (n = 2 ∧ b = 0) ∨ (n = 3 ∧ b = 0) ∨ (n = 3 ∧ b = 1) ∨
  (n = 4 ∧ b = 0) ∨ (n = 4 ∧ b = 2)

theorem sample_norms : ∀ t, EdgeNorms (normSq (sample t 2 0)) (normSq (sample t 1 0)) :=
  by decide +kernel

theorem below_three {n b y r s : ℚ} (h : EdgeNorms n b)
    (hr : r^2 ≤ n) (hs : s^2 ≤ n * (b*y)) (f : 2*r + n*y + b = 2*s) : y < 3 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · linarith [sq_nonneg (r+2),sq_nonneg (s-1)]
  · linarith [sq_nonneg (r+2),sq_nonneg (s-1)]
  · linarith [sq_nonneg (r+2),sq_nonneg (s-3)]
  · linarith [sq_nonneg (r+2),sq_nonneg (s-1)]
  linarith [sq_nonneg (r+2),sq_nonneg (s-5)]

theorem small_middle (l : Fin 8) (g : Linear) (h : mat g 2 0 = 1)
    (e : U (point (exampleLift l)) (point g)) : normSq (mat g 1 0) < 3 := by
  rw [U,inner_level] at e
  obtain ⟨r,s,hr,hs,f⟩ := inner_bound (top_real (exampleLift l)) (top_real g)
  rw [e,h,map_one,mul_one,mul_one] at hr
  rw [h,map_one,mul_one] at hs f
  exact below_three (sample_norms l) hr hs f

abbrev MiddleIndex := Option (Bool × Bool × Fin 12)

def middle : MiddleIndex → Q
  | none => 0
  | some (false,t) => signed t
  | some (true,t) => signed t * (1+i)

theorem middle_complete {y : Q} (e : y ∈ order) (h : normSq y < 3) :
    ∃ t, middle t = y := by
  obtain ⟨n,k⟩ := nat_norm e
  have m : n < 3 := by exact_mod_cast (show (n:ℚ) < 3 by linarith)
  rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl | rfl | rfl
  · exact ⟨none,(normSq_eq_zero.mp (by simpa using k : normSq y = 0)).symm⟩
  · obtain ⟨t,rfl⟩ := signed_of_norm e (by simpa using k)
    exact ⟨some (false,t),rfl⟩
  obtain ⟨t,rfl⟩ := double_of_norm e (by simpa using k)
  exact ⟨some (true,t),rfl⟩


end
end ACSP.Hurwitz.Arithmetic
