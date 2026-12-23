import ACSP.HurwitzNeighbourPaths

/-!
# The two possible orientations of a defining face

With the edge fixed, all third vertices of a defining face are
translates of Z or W by the oriented edge stabilizer.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

open ACSP.Hurwitz.Words.Thirteen

def Ordered := arithmeticCusps.frame.Orbit (generators.cuspHom relations_hold Cusps.factor)

theorem Ordered.sides {p q r : V} (f : Ordered p q r) : U p q ∧ U q r ∧ U r p := by
  obtain ⟨g,rfl,rfl,rfl⟩ := f
  have h := arithmeticCusps.triangles all_faces
  let F := arithmeticCusps.frame
  let t := generators.cuspHom relations_hold Cusps.factor
  have edges (k : Projective) : U (F.o k) (F.o (k * F.B t)) := by
    rw [F.next h]; exact F.unit_edge k
  have last := edges (g * F.B t * F.B t)
  rw [F.closes_at h] at last
  exact ⟨edges _,edges _,last⟩

theorem Face.common {p q r : V} (f : Face p q r) : Common p q r := by
  change Ordered p q r ∨ Ordered p r q at f
  rcases f with e | e
  · exact ⟨U_symm e.sides.2.2,e.sides.2.1⟩
  exact ⟨e.sides.1,U_symm e.sides.2.1⟩

theorem Ordered.transport {p q r x y z : V} (e : Ordered p q r) (f : Ordered x y z) :
    ∃ g : Projective, g • p = x ∧ g • q = y ∧ g • r = z := by
  obtain ⟨u,rfl,rfl,rfl⟩ := e
  obtain ⟨v,rfl,rfl,rfl⟩ := f
  have act (g k : Projective) : g • arithmeticCusps.frame.o k =
      arithmeticCusps.frame.o (g*k) := rfl
  refine ⟨v*u⁻¹,?_,?_,?_⟩ <;> simp only [act,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

theorem ordered_frame (g x y z : Linear)
    (a : mat (g⁻¹*x) 2 0 = 0) (b : mat ((g*lifts.w)⁻¹*y) 2 0 = 0)
    (c : mat ((g*lifts.b*lifts.b)⁻¹*z) 2 0 = 0) : Ordered (point x) (point y) (point z) := by
  rw [← (same_point _ _).mpr a,← (same_point _ _).mpr b,← (same_point _ _).mpr c]
  refine ⟨project g,rfl,?_,?_⟩
  · rw [arithmeticCusps.frame.next (arithmeticCusps.triangles all_faces),point,map_mul]
    rfl
  have f : project lifts.b = generators.b := by
    rw [ACSP.Hurwitz.Words.Thirteen.b,map_mul,map_mul,map_pow]; rfl
  rw [arithmeticCusps.triangle_word,point,map_mul,map_mul,f]
  rfl

set_option maxHeartbeats 2000000

theorem ordered_Z : Ordered (point 1) (point lifts.w) (point Z) :=
  ordered_frame 1 1 lifts.w Z (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ordered_W : Ordered (point 1) (point W) (point lifts.w) :=
  ordered_frame (checked (T 1 (σ^2) * D 1 (-star σ)) (by decide +kernel)) 1 W lifts.w
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end
end ACSP.Hurwitz.Arithmetic
