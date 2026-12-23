import ACSP.HurwitzNeighbourTrees

/-!
# From an integral pair to a vertex of the arithmetic complex

Start with a translation having the desired horizontal coordinate.
Isotropy says precisely that its top entry differs from the desired
one by a purely imaginary element, so a central translation suffices.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem translate_pair {a b : Q} (ha : a ∈ order) (hb : b ∈ order)
    (e : a.re = -normSq b / 2) : ∃ g : Linear, mat g = T b a := by
  obtain ⟨u,_,x,hu⟩ := horizontal hb
  have hx : x ∈ order := by
    have z := entry u 0 2
    rw [hu] at z
    exact z
  have k := real_top (a := x) (b := b) (c := 1) (by
    have z := pairing u 2 2
    rw [hu] at z
    exact z)
  rw [star_one,mul_one] at k
  have p : a-x + star (a-x) = 0 := by
    apply Quaternion.ext <;> simp [e,k]
  obtain ⟨v,_,hv⟩ := vertical (order.sub_mem ha hx) p
  exact ⟨v*u,by rw [mat_mul,hu,hv,T_mul,zero_add,star_zero,zero_mul,sub_zero,sub_add_cancel]⟩

namespace Tuple

def Isotropic (u : Node) := (val u.1).re = -normSq (val u.2) / 2

theorem lift_exists (u : Node) (h : Isotropic u) :
    ∃ g : Linear, mat g 0 0 = val u.1 ∧ mat g 1 0 = val u.2 ∧ mat g 2 0 = 1 := by
  obtain ⟨x,hx⟩ := translate_pair (integral u.1) (integral u.2) h
  refine ⟨x*lifts.w,?_⟩
  rw [mat_mul,hx,show mat lifts.w = I₀ by rfl]
  simp only [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [T,I₀]

def lift (u : Node) : Linear := by
  classical
  exact if h : Isotropic u then (lift_exists u h).choose else 1

def vertex (u : Node) := point (lift u)

theorem lift_eq {u : Node} (h : Isotropic u) :
    mat (lift u) 0 0 = val u.1 ∧ mat (lift u) 1 0 = val u.2 ∧ mat (lift u) 2 0 = 1 := by
  rw [lift,dite_eq_left h]
  exact (lift_exists u h).choose_spec

theorem vertex_common {t : Fin 8} {u : Node} (h : validNode (row t) u = true) :
    Common (point 1) (point (exampleLift t)) (vertex u) := by
  obtain ⟨iso,f⟩ := (valid_iff _ _).mp h
  obtain ⟨a,b,c⟩ := lift_eq (u := u) iso
  obtain ⟨ha,hb,hc⟩ := row_val t
  constructor
  · rw [U,vertex,level_point,inv_one,one_mul,depth,c,map_one]
  rw [U,vertex,inner_level,a,b,c,← ha,← hb,← hc]
  exact f

theorem vertex_adjacent {u v : Node} (h : Isotropic u) (k : Isotropic v)
    (e : adjacent u v = true) : U (vertex u) (vertex v) := by
  obtain ⟨a,b,c⟩ := lift_eq h
  obtain ⟨d,f,g⟩ := lift_eq k
  rw [U,vertex,vertex,inner_level,a,b,c,d,f,g]
  exact (adjacent_iff u v).mp e

theorem vertex_eq {u : Node} (x : Linear) (a : mat x 0 0 = val u.1)
    (b : mat x 1 0 = val u.2) (c : mat x 2 0 = 1) : vertex u = point x := by
  have z := top_real x
  rw [a,b,c,star_one,mul_one] at z
  obtain ⟨p,q,r⟩ := lift_eq (u := u) z
  apply same_scaled 1
  intro s
  fin_cases s <;> simp [a,b,c,p,q,r]

end Tuple


end
end ACSP.Hurwitz.Arithmetic
