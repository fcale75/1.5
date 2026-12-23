import ACSP.HurwitzConeSearch

/-!
# A successful integer test produces an arithmetic common neighbour

The first two sides are certified by membership in the previously
checked graph. The last side is an exact norm-one inner product.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

namespace Tuple

theorem scan_entry {i : Fin 8} {l : Fin 6} {y η : Tuple}
    (h : search i l = true) (e : norm (bottom l) ≤ norm (row i).2.2)
    (a : 0 < norm η) (b : norm η ≤ norm (bottom l)) (c : norm (bottom l) ≤ 4)
    (d : norm y < 12) (f : etaKey (row i) (bottom l) η = midKey (row i) (bottom l) y) :
    inspect i l y η = true := by
  simp only [search,ite_eq_left e,Bool.and_eq_true] at h
  have u := List.all_eq_true.mp h.1 η (small_mem (b.trans c))
  have k : eligible (bottom l) η = true := decide_eq_true ⟨a,b⟩
  rw [ite_eq_left k,decide_eq_true_eq,f] at u
  exact List.all_eq_true.mp (List.all_eq_true.mp h.2 y (large_mem d)) η u

theorem inspect_entry {i : Fin 8} {l : Fin 6} {x y η : Tuple}
    (h : inspect i l y η = true)
    (q : numerator (row i) (bottom l) y η = scale x (norm (row i).2.2))
    (g : Linear) (a : mat g 0 0 = val x) (b : mat g 1 0 = val y)
    (c : mat g 2 0 = val (bottom l)) :
    ∃ u ∈ nodes i, U (point g) (vertex u) := by
  simp only [inspect,q,divide_scale _ (row_nonzero i),ite_true,primitive g x y l a b c,
    Bool.false_or,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨u,hu,e⟩ := h
  have m : (norm (edge (x,y,bottom l) u):ℚ) = 1 := by exact_mod_cast e
  rw [value_norm,edge_val] at m
  obtain ⟨d,f,k⟩ := lift_eq (u := u) ((valid_iff _ _).mp (node_valid hu)).1
  refine ⟨u,hu,?_⟩
  rw [U,vertex,inner_level,a,b,c,d,f,k]
  exact m

theorem row_level (i : Fin 8) : (norm (row i).2.2 : ℚ) = depth (exampleLift i) := by
  rw [value_norm,(row_val i).2.2,depth]

theorem row_at_most_four (i : Fin 8) : depth (exampleLift i) ≤ 4 := by
  rw [← row_level]
  exact_mod_cast (show ∀ j, norm (row j).2.2 ≤ 4 by decide +kernel) i

theorem normalized_cone {i : Fin 8} {l : Fin 6} (h : search i l = true)
    (g : Linear) (a : 1 < depth g) (b : depth g ≤ depth (exampleLift i))
    (c : 0 < level (point (exampleLift i)) (point g))
    (d : level (point (exampleLift i)) (point g) ≤ depth g)
    (e : mat g 2 0 = val (bottom l)) :
    ∃ u ∈ nodes i, U (point g) (vertex u) := by
  obtain ⟨x,hx⟩ := of_order (entry g 0 0)
  obtain ⟨y,hy⟩ := of_order (entry g 1 0)
  obtain ⟨η,hη⟩ := of_order (entry ((exampleLift i)⁻¹*g) 2 0)
  have r : (norm (bottom l):ℚ) = depth g := by rw [value_norm,← e,depth]
  have z : (norm η:ℚ) = level (point (exampleLift i)) (point g) := by
    rw [value_norm,hη,level_point,depth]
  have y0 : norm y < 12 := by
    have m := middle_below_twelve i g (by linarith) b d
    rw [← hy,← value_norm] at m
    exact_mod_cast m
  have z0 : 0 < norm η := by exact_mod_cast (show (0:ℚ) < norm η by rw [z]; exact c)
  have z1 : norm η ≤ norm (bottom l) := by
    exact_mod_cast (show (norm η:ℚ) ≤ norm (bottom l) by rw [z,r]; exact d)
  have r0 : norm (bottom l) ≤ norm (row i).2.2 := by
    exact_mod_cast (show (norm (bottom l):ℚ) ≤ norm (row i).2.2 by rw [r,row_level]; exact b)
  have r1 : norm (bottom l) ≤ 4 := by
    exact_mod_cast (show (norm (bottom l):ℚ) ≤ 4 by rw [r]; exact b.trans (row_at_most_four i))
  obtain ⟨u,v,w⟩ := row_val i
  rw [lower_pair,← u,← v,← w,← hx,← hy,e] at hη
  have first := top_real (exampleLift i)
  have second := top_real g
  rw [← u,← v,← w] at first
  rw [← hx,← hy,e] at second
  have check := scan_entry h r0 z0 z1 r1 y0 (keys_equal (p := row i) hη first second)
  exact inspect_entry check (numerator_value hη) g hx.symm hy.symm e

theorem cones_of_search (i : Fin 8) (h : ∀ l, search i l = true) : ConeTest i := by
  intro g a b c d
  obtain ⟨l,x,hx,k⟩ := normalize_bottom g a (b.trans (row_at_most_four i))
  have e : depth x = depth g := by
    have z (y : Linear) : level (point 1) (point y) = depth y := by
      rw [level_point,inv_one,one_mul]
    rw [← z,← z g,hx]
  rw [← e] at a b d
  rw [← hx] at c d ⊢
  exact normalized_cone (h l) x a b c d k

end Tuple


end
end ACSP.Hurwitz.Arithmetic
