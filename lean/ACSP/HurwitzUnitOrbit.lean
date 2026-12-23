import ACSP.HurwitzCuspLevel
import ACSP.HurwitzArithmeticPresentation

/-!
# Every oriented edge of level one is a translate of (∞,0)

This discharges all stabilizer and unit-edge hypotheses of the
presentation argument for the actual arithmetic group.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

open ACSP.Hurwitz.Words.Thirteen
open ACSP.Hurwitz.Complex

theorem inversion (g : Linear) : mat (lifts.w⁻¹*g) 2 0 = mat g 0 0 := by
  rw [mat_mul,mat_inv,show mat lifts.w = I₀ by rfl,show adj I₀ = I₀ by decide +kernel]
  simp only [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [I₀]

theorem unit_orbit (p q : V) :
    U p q ↔ ∃ g, o g = p ∧ o (g*generators.w) = q := by
  constructor
  · obtain ⟨x,rfl⟩ := point_onto p
    obtain ⟨y,rfl⟩ := point_onto q
    rw [U,level_point,depth]
    intro h
    obtain ⟨u,hu,eu,_⟩ := reduce_column (x⁻¹*y) 0 rfl h
    refine ⟨project (x*u⁻¹),?_,?_⟩
    · rw [point,same_o,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
      exact hu
    rw [show generators.w = project lifts.w by rfl,← map_mul]
    change point (x*u⁻¹*lifts.w) = point y
    rw [same_point,mul_inv_rev,mul_inv_rev,inv_inv,mul_assoc,mul_assoc,inversion,eu]
  rintro ⟨g,rfl,rfl⟩
  obtain ⟨x,rfl⟩ := project_onto g
  rw [show generators.w = project lifts.w by rfl,← map_mul]
  change level (point x) (point (x*lifts.w)) = 1
  rw [level_point,inv_mul_cancel_left,depth,show mat lifts.w 2 0 = 1 by rfl,map_one]

def arithmeticCusps : Cusps generators relations_hold U where
  o := o
  onto := o_onto
  same g k := by rw [same_o,stabilizes]
  unit := unit_orbit
  faithful := cusp_injective
  fixes g := stabilizes g
  rotations g e f := edge_stabilizer g ((stabilizes _).mp e) ((stabilizes _).mp f)

theorem arithmetic_bijective (faces : arithmeticCusps.Faces)
    (neighbours : Neighbours E U) (connected : Connected E) (cover : Trivializes E Long) :
    Function.Bijective (generators.realize relations_hold) :=
  arithmeticCusps.presentation_bijective faces E_symm neighbours connected cover


end
end ACSP.Hurwitz.Arithmetic
