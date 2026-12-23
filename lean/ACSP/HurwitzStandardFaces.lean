import ACSP.HurwitzUnitOrbit

/-!
# A matrix test for a translate of the defining triangle

A face is an ordered triple in the orbit of the three successive
points of B, allowing the last two points to be interchanged.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

open ACSP.Hurwitz.Words.Thirteen

def Face := arithmeticCusps.frame.Face (cusp Cusps.factor)

def Resolved (p q r : V) : Prop :=
  Face p q r ∨ ∃ v, Face p q v ∧ Face q r v ∧ Face p r v

theorem face_of_frame (g : Linear) :
    Face (point g) (point (g*lifts.w)) (point (g*lifts.b*lifts.b)) := by
  have e : arithmeticCusps.frame.B (cusp Cusps.factor) = generators.b :=
    arithmeticCusps.triangle_word
  have f : project lifts.b = generators.b := by
    rw [ACSP.Hurwitz.Words.Thirteen.b,map_mul,map_mul,map_pow]
    rfl
  left
  refine ⟨project g,rfl,?_,?_⟩
  · rw [e]
    change o (project g * (generators.w * generators.t * generators.r ^ 2)) =
      o (project (g*lifts.w))
    rw [map_mul,mul_assoc generators.w,← mul_assoc,← Cusps.factor_image _ relations_hold]
    rw [show project lifts.w = generators.w by rfl,same_o, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact cusp.range.inv_mem ⟨_,rfl⟩
  · rw [e,point,map_mul,map_mul,f]
    rfl

theorem Face.swap {p q r : V} (h : Face p q r) : Face p r q := Or.symm h

theorem action_point (g x : Linear) : project g • point x = point (g*x) := by
  rw [point,point,map_mul]
  rfl

theorem Face.translate {p q r : V} (h : Face p q r) (g : Linear) :
    Face (project g • p) (project g • q) (project g • r) := by
  have act (y : Projective) : project g • arithmeticCusps.frame.o y =
      arithmeticCusps.frame.o (project g*y) := rfl
  rcases h with ⟨y,rfl,rfl,rfl⟩ | ⟨y,rfl,rfl,rfl⟩
  · left
    refine ⟨project g*y,rfl,?_,?_⟩ <;> simp only [act,mul_assoc]
  right
  refine ⟨project g*y,rfl,?_,?_⟩ <;> simp only [act,mul_assoc]

theorem Resolved.translate {p q r : V} (h : Resolved p q r) (g : Linear) :
    Resolved (project g • p) (project g • q) (project g • r) := by
  rcases h with f | ⟨v,a,b,c⟩
  · exact .inl (f.translate g)
  exact .inr ⟨_,a.translate g,b.translate g,c.translate g⟩

def frameTest (g x y z : M) : Bool :=
  good g && decide ((adj g*x) 2 0 = 0) &&
  decide ((adj (g*I₀)*y) 2 0 = 0) &&
  decide ((adj (g*mat lifts.b*mat lifts.b)*z) 2 0 = 0)

theorem frame_test (g : M) (x y z : Linear)
    (h : frameTest g (mat x) (mat y) (mat z) = true) :
    Face (point x) (point y) (point z) := by
  simp only [frameTest,Bool.and_eq_true,decide_eq_true_eq] at h
  let u := checked g h.1.1.1
  have a : point u = point x := by rw [same_point,mat_mul,mat_inv]; exact h.1.1.2
  have b : point (u*lifts.w) = point y := by
    rw [same_point,mat_mul,mat_inv,mat_mul]; exact h.1.2
  have c : point (u*lifts.b*lifts.b) = point z := by
    rw [same_point,mat_mul,mat_inv,mat_mul,mat_mul]; exact h.2
  rw [← a,← b,← c]
  exact face_of_frame u


end
end ACSP.Hurwitz.Arithmetic
