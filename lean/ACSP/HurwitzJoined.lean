import ACSP.HurwitzCommonLists
import ACSP.HurwitzLiftNode

/-!
# Common unit neighbours exist and are connected at every level up to four
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

theorem normalized_mem (t : Fin 8) (g : Linear) (h : mat g 2 0 = 1)
    (k : U (point (exampleLift t)) (point g)) :
    ∃ u ∈ nodes t, vertex u = point g := by
  obtain ⟨i,ei⟩ := middle_complete (entry g 1 0) (small_middle t g h k)
  obtain ⟨x,hx⟩ := of_order (entry g 0 0)
  have y := (mid_val i).trans ei
  rw [U,inner_level] at k
  obtain ⟨a,b,c⟩ := row_val t
  rw [← a,← b,← c,← hx,← y,h] at k
  have integralInner : inner (val (row t).1) (val (row t).2.1) (val (row t).2.2)
      (val x) (val (mid i)) 1 ∈ order := by
    rw [← edge_val (row t) (x,mid i)]
    exact integral _
  obtain ⟨j,ej⟩ := signed_of_norm integralInner k
  have iso := top_real g
  rw [← hx,← y,h,star_one,mul_one] at iso
  exact ⟨(x,mid i),lookup (lists t) (row_nonzero t) x i j iso ((unit_val j).trans ej),
    vertex_eq g hx.symm y.symm h⟩

theorem neighbour_mem {t : Fin 8} {v : V}
    (h : Common (point 1) (point (exampleLift t)) v) :
    ∃ u ∈ nodes t, vertex u = v := by
  obtain ⟨g,rfl⟩ := point_onto v
  obtain ⟨a,b⟩ := h
  rw [U,level_point,inv_one,one_mul,depth] at a
  obtain ⟨x,hx,hc⟩ := normalize_last g a
  rw [← hx] at b ⊢
  exact normalized_mem t x hc b

def Reached (t : Fin 8) (z : V) (u : Node) : Prop :=
  validNode (row t) u = true ∧ Path (point 1) (point (exampleLift t)) z (vertex u)

theorem reaches (t : Fin 8) (z : V) (seen todo : List Node)
    (h : grows (row t) seen todo = true)
    (k : ∀ u ∈ seen, Reached t z u) : ∀ u ∈ todo, Reached t z u := by
  induction todo generalizing seen with
  | nil => simp
  | cons u us ih =>
    simp only [grows,Bool.and_eq_true,List.any_eq_true] at h
    obtain ⟨⟨a,v,hv,e⟩,b⟩ := h
    obtain ⟨c,d⟩ := k v hv
    have edge := vertex_adjacent (u := v) (v := u)
      ((valid_iff _ _).mp c).1 ((valid_iff _ _).mp a).1 e
    have ru : Reached t z u := ⟨a,Relation.ReflTransGen.tail d
      ⟨vertex_common c,vertex_common a,edge⟩⟩
    have rest := ih (u::seen) b (by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ru
      exact k w hw)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ru
    exact rest w hw

theorem root_paths (t : Fin 8) :
    ∃ z, Common (point 1) (point (exampleLift t)) z ∧ ∀ u ∈ nodes t, Reached t z u := by
  have h := trees t
  cases e : nodes t with
  | nil => rw [e,tree] at h; contradiction
  | cons u us =>
    rw [e,tree,Bool.and_eq_true] at h
    have a : Reached t (vertex u) u := ⟨h.1,Path.refl _⟩
    have b := reaches t (vertex u) [u] us h.2 (by simpa using a)
    exact ⟨_,vertex_common h.1,by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact a
      exact b v hv⟩

theorem node_valid {t : Fin 8} {u : Node} (h : u ∈ nodes t) : validNode (row t) u = true := by
  obtain ⟨_,_,f⟩ := root_paths t
  exact (f u h).1

theorem joined_samples (t : Fin 8) : Joined (point 1) (point (exampleLift t)) := by
  obtain ⟨z,hz,f⟩ := root_paths t
  refine ⟨⟨z,hz⟩,?_⟩
  intro x y hx hy
  obtain ⟨u,hu,rfl⟩ := neighbour_mem hx
  obtain ⟨v,hv,rfl⟩ := neighbour_mem hy
  exact (f _ hu).2.rev.join (f _ hv).2

end Tuple


end
end ACSP.Hurwitz.Arithmetic
