import ACSP.HurwitzThirdVertex

/-!
# The triangle relation for the arithmetic lattice

Only the common-neighbour checks and the covering argument at
level four remain as hypotheses in the presentation.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

open ACSP.Hurwitz.Complex
open ACSP.Hurwitz.Words (H A B)
open ACSP.Hurwitz.Words.Thirteen

theorem move_pair (p q : V) (h : U p q) :
    ∃ x : Linear, point x = p ∧ point (x*lifts.w) = q := by
  obtain ⟨u,rfl,rfl⟩ := (unit_orbit p q).mp h
  obtain ⟨x,rfl⟩ := project_onto u
  exact ⟨x,rfl,by rw [point,map_mul]; rfl⟩

theorem all_faces : arithmeticCusps.Faces := by
  intro p q r pq qr pr
  obtain ⟨x,rfl,rfl⟩ := move_pair p q pq
  obtain ⟨y,rfl⟩ := point_onto r
  have h : U (point 1) (point (x⁻¹*y)) := by
    rw [U,← level_translate x,mul_one,mul_inv_cancel_left]
    exact pr
  have k : U (point lifts.w) (point (x⁻¹*y)) := by
    rw [U,← level_translate x,mul_inv_cancel_left]
    exact qr
  have f := (at_standard_edge _ h k).translate x
  rw [action_point,action_point,action_point,mul_one,mul_inv_cancel_left] at f
  exact f

theorem from_level_four (neighbours : Neighbours E U)
    (connected : Connected E) (cover : Trivializes E Long) :
    ∃ e : H ≃* Projective, e A = generators.a ∧ e B = generators.b :=
  arithmeticCusps.arithmetic all_faces E_symm neighbours connected cover


end
end ACSP.Hurwitz.Arithmetic
