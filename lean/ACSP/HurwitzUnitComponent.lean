import ACSP.HurwitzOrientedFaces

/-!
# The component of W is invariant under the edge stabilizer

The first three generators fix X, the fourth fixes Z. Both X and
Z are adjacent to W among the common neighbours.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

def baseComponent := component (point 1) (point lifts.w) (point W)

theorem common_X : Common (point 1) (point lifts.w) (point X) := by
  constructor <;> rw [U,level_point,depth] <;> decide +kernel

theorem path_X : Path (point 1) (point lifts.w) (point W) (point X) :=
  Relation.ReflTransGen.single ⟨face_W.common,common_X,by rw [U,level_point,depth]; decide +kernel⟩

theorem path_Z : Path (point 1) (point lifts.w) (point W) (point Z) :=
  Relation.ReflTransGen.single ⟨face_W.common,face_Z.common,by rw [U,level_point,depth]; decide +kernel⟩

theorem rotation_component (g v : Linear)
    (h : mat g 2 0 = 0) (k : mat g 0 2 = 0)
    (e : Path (point 1) (point lifts.w) (point W) (point v))
    (f : mat (v⁻¹*(g*v)) 2 0 = 0) : project g ∈ baseComponent := by
  apply component_of_fixed _ _ e
  · rw [action_point,eq_comm,same_point]; exact f
  · rw [action_point,mul_one,eq_comm,same_point,inv_one,one_mul,h]
  rw [action_point,eq_comm,same_point,← mul_assoc,swap_corners,k]

theorem preserve_base (g : Projective) (a : g • point 1 = point 1)
    (b : g • point lifts.w = point lifts.w) : g ∈ baseComponent := by
  rw [point,map_one,show g • o 1 = o g by change o (g*1) = o g; rw [mul_one],stabilizes] at a
  change o (g*generators.w) = o generators.w at b
  rw [eq_comm,same_o,← mul_assoc] at b
  apply edge_stabilizer g a b
  · exact rotation_component lifts.i X rfl rfl path_X (by decide +kernel)
  · exact rotation_component lifts.r X rfl rfl path_X (by decide +kernel)
  · exact rotation_component lifts.u X rfl rfl path_X (by decide +kernel)
  exact rotation_component lifts.c Z rfl rfl path_Z (by decide +kernel)

theorem face_path {r : V} (f : Face (point 1) (point lifts.w) r) :
    Path (point 1) (point lifts.w) (point W) r := by
  rcases f with a | a
  · obtain ⟨g,h,k,e⟩ := ordered_Z.transport a
    have t := path_Z.act g
    rw [h,k,e] at t
    exact (preserve_base g h k).2.2.join t
  obtain ⟨g,h,e,k⟩ := ordered_W.transport a
  rw [← e]
  exact (preserve_base g h k).2.2

theorem common_path {r : V} (h : Common (point 1) (point lifts.w) r) :
    Path (point 1) (point lifts.w) (point W) r := by
  rcases at_standard_edge r h.1 h.2 with a | ⟨v,a,b,_⟩
  · exact face_path a
  exact Relation.ReflTransGen.tail (face_path a) ⟨a.common,h,U_symm b.common.2⟩


end
end ACSP.Hurwitz.Arithmetic
