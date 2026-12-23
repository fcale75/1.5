import ACSP.HurwitzSmallColumn

/-!
# Connectivity by strict descent of the level

For any distinct cusps move the first to infinity and reduce the
second by a translation. The zero cusp is a unit neighbour of
infinity whose level with the second cusp is strictly smaller.
No covering theorem or enumeration is used for connectivity.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

open ACSP.Hurwitz.Complex
open ACSP.Hurwitz.Words.Thirteen
open ACSP.Hurwitz.Words (H A B)

theorem nat_level (p q : V) : ∃ n : ℕ, level p q = n :=
  nat_norm (entry ((representative p)⁻¹ * representative q) 2 0)

theorem descend (p q : V) (h : 0 < level p q) :
    ∃ v, U p v ∧ level v q ≤ 13 * level p q / 16 := by
  obtain ⟨x,rfl⟩ := point_onto p
  obtain ⟨y,rfl⟩ := point_onto q
  rw [level_point] at h ⊢
  obtain ⟨z,hz,_,_,a⟩ := small_column (x⁻¹*y) h
  refine ⟨point (x*z⁻¹*lifts.w),?_,?_⟩
  · apply (unit_orbit _ _).mpr
    refine ⟨project (x*z⁻¹),?_,?_⟩
    · rw [point,same_o,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
      exact hz
    rw [point,map_mul]; rfl
  rw [level_point,depth,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,inversion]
  exact a

theorem connected_unit : Connected U := by
  intro S step p q hp
  obtain ⟨n,e⟩ := nat_level p q
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases z : n = 0
    · rw [z,Nat.cast_zero,level_zero] at e
      exact e ▸ hp
    have pos : 0 < level p q := by rw [e]; exact_mod_cast Nat.pos_of_ne_zero z
    obtain ⟨u,pu,f⟩ := descend p q pos
    obtain ⟨m,d⟩ := nat_level u q
    have lt : (m:ℚ) < n := by rw [← d,← e]; linarith
    exact ih m (by exact_mod_cast lt) u (step _ _ pu hp) d

theorem connected_four : Connected E := by
  intro S step
  exact connected_unit S (fun p q pq => step p q (U_incl pq))

theorem generate_arithmetic : Function.Surjective (generators.realize relations_hold) :=
  arithmeticCusps.frame.onto_group arithmeticCusps.comparison connected_unit

theorem presentation_of_cover {R : Set V} (s : Spans R)
    (checks : ∀ v ∈ R, EdgeCheck (point 1) v) (cover : Trivializes E Long) :
    ∃ e : H ≃* Projective, e A = generators.a ∧ e B = generators.b :=
  presentation_of_checks s checks connected_four cover


end
end ACSP.Hurwitz.Arithmetic
