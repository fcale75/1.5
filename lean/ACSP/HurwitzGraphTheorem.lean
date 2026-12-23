import ACSP.HurwitzJoined

/-!
# The first common-neighbour assertion and the remaining cone test
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

open ACSP.Hurwitz.Complex
open ACSP.Hurwitz.Words.Thirteen
open ACSP.Hurwitz.Words (H A B)

theorem joined_four (p q : V) (h : E p q) : Joined p q := by
  by_cases k : U p q
  · exact unit_joined k
  obtain ⟨x,rfl⟩ := point_onto p
  have z := lt_of_le_of_ne (positive_level h) (Ne.symm k)
  have a := h.2
  obtain ⟨y,rfl⟩ := point_onto q
  rw [level_point] at z a
  obtain ⟨t,d,hd,eq⟩ := edge_reduction _ z a
  have e := (Tuple.joined_samples t).act d
  rw [hd,eq] at e
  have f := e.act (project x)
  rwa [action_point,action_point,mul_one,mul_inv_cancel_left] at f

def ConeTest (t : Fin 8) : Prop :=
  ∀ g : Linear, 1 < depth g → depth g ≤ depth (exampleLift t) →
    0 < level (point (exampleLift t)) (point g) →
    level (point (exampleLift t)) (point g) ≤ depth g →
    ∃ u ∈ Tuple.nodes t, U (point g) (Tuple.vertex u)

theorem checks_from_cones (t : Fin 8) (check : ConeTest t) :
    EdgeCheck (point 1) (point (exampleLift t)) := by
  refine ⟨Tuple.joined_samples t,?_⟩
  intro r a b h e f
  obtain ⟨g,rfl⟩ := point_onto r
  have k := lt_of_le_of_ne (positive_level a) (Ne.symm h)
  have p := positive_level b
  have z (y : Linear) : level (point 1) (point y) = depth y := by
    rw [level_point,inv_one,one_mul]
  rw [z] at k e
  rw [z,z] at f
  obtain ⟨u,hu,d⟩ := check g k f (by linarith) e
  have m := Tuple.vertex_common (Tuple.node_valid hu)
  exact ⟨_,m.1,m.2,d⟩

theorem presentation_of_cones (checks : ∀ t, ConeTest t) (cover : Trivializes E Long) :
    ∃ e : H ≃* Projective, e A = generators.a ∧ e B = generators.b :=
  presentation_of_eight (fun t => checks_from_cones t (checks t)) cover


end
end ACSP.Hurwitz.Arithmetic
