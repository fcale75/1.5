import ACSP.HurwitzNormTwo
import ACSP.HurwitzRotateFace

/-!
# The common unit neighbours of infinity and zero

After normalizing the last entry to one, the first entry is a
Hurwitz unit with nonpositive real part. Conjugacy of this unit
leaves four cases. The middle entry has norm 0, 1 or 2.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

set_option maxHeartbeats 1500000 in
theorem unit_types : ∀ t, let a := signed t
    0 ≤ -2 * a.re →
    (-2 * a.re = 0 ∧ ∃ l, rep l*i*star (rep l) = a) ∨
    (-2 * a.re = 1 ∧ ∃ l, rep l*σ^2*star (rep l) = a ∨ rep l*(-σ)*star (rep l) = a) ∨
    (-2 * a.re = 2 ∧ a = -1) := by
  decide +kernel

theorem third_of_norm {a b : Q} (ha : a ∈ order) (hb : b ∈ order)
    (n : normSq a = 1) (h : normSq b = -2*a.re) : Third a b := by
  obtain ⟨t,rfl⟩ := signed_of_norm ha n
  have pos : 0 ≤ -2*(signed t).re := h ▸ normSq_nonneg (a := b)
  rcases unit_types t pos with ⟨e,l,hl⟩ | ⟨e,l,hl | hl⟩ | ⟨e,ht⟩
  · rw [← hl,normSq_eq_zero.mp (h.trans e)]
    exact third_X l
  · rw [← hl]; exact third_W l hb (h.trans e)
  · rw [← hl]; exact third_Z l hb (h.trans e)
  obtain ⟨s,hs⟩ := double_of_norm hb (h.trans e)
  rw [ht,← hs]
  exact third_Y s

theorem standard_third (g : Linear) (h : mat g 2 0 = 1) (n : normSq (mat g 0 0) = 1) :
    Resolved (point 1) (point lifts.w) (point g) := by
  have e := pairing g 0 0
  rw [h,star_one,one_mul,mul_one,star_mul_self,show J 0 0 = 0 by rfl] at e
  have r := congrArg QuaternionAlgebra.re e
  simp only [Quaternion.re_add,Quaternion.re_coe,Quaternion.re_star,Quaternion.re_zero] at r
  exact third_of_norm (entry g 0 0) (entry g 1 0) n (by linarith) g rfl rfl h

theorem normalize_last (g : Linear) (h : normSq (mat g 2 0) = 1) :
    ∃ x : Linear, point x = point g ∧ mat x 2 0 = 1 := by
  obtain ⟨d,hd,_⟩ := all_rotations (conjugate_integral (entry g 2 0)) order.one_mem
    (by rw [normSq_star,h]) (map_one _)
  refine ⟨g*d,?_,?_⟩
  · rw [eq_comm,same_point,inv_mul_cancel_left,hd]
    rfl
  rw [mat_mul,hd]
  simp [Matrix.mul_apply,Fin.sum_univ_succ,D,self_mul_star,h]

theorem at_standard_edge (p : V) (h : U (point 1) p) (k : U (point lifts.w) p) :
    Resolved (point 1) (point lifts.w) p := by
  obtain ⟨g,rfl⟩ := point_onto p
  rw [U,level_point,inv_one,one_mul,depth] at h
  obtain ⟨x,hx,hc⟩ := normalize_last g h
  rw [← hx,U,level_point,depth,inversion] at k
  rw [← hx]
  exact standard_third x hc k


end
end ACSP.Hurwitz.Arithmetic
