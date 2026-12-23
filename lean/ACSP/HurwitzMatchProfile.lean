import ACSP.HurwitzEightEdges
import ACSP.HurwitzIntegralProfiles

/-!
# A profile determines the orbit

Right multiplication of the column by the conjugate of its first
entry gives (A,b ā,q). Conjugation by a unit moves q into position.
The middle entry can then be matched independently since each of
the norm shells zero, one and two is transitive by left units.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem left_match {x y : Q} (hx : x ∈ order) (hy : y ∈ order) (e : normSq x = normSq y)
    (h : normSq y = 0 ∨ normSq y = 1 ∨ normSq y = 2) :
    ∃ m, Realizes 1 m ∧ m*x = y := by
  have f {u v : Bool × Fin 12} {b : Q} (a : signed u * b = x) (c : signed v * b = y) :
      ∃ m, Realizes 1 m ∧ m*x = y := by
    have r := (signed_both v).1.mul (signed_both u).1.conj
    rw [star_one,mul_one] at r
    have n : ∀ t, star (signed t)*signed t = 1 := by decide +kernel
    exact ⟨_,r,by rw [← a,mul_assoc,← mul_assoc (star _),n,one_mul,c]⟩
  rcases h with z | z | z
  · exact ⟨1,both_one.1,by rw [one_mul,normSq_eq_zero.mp (e.trans z),normSq_eq_zero.mp z]⟩
  · obtain ⟨u,a⟩ := signed_of_norm hx (e.trans z)
    obtain ⟨v,c⟩ := signed_of_norm hy z
    exact f (b := 1) (u := u) (v := v) (by rw [mul_one,a]) (by rw [mul_one,c])
  obtain ⟨u,a⟩ := double_of_norm hx (e.trans z)
  obtain ⟨v,c⟩ := double_of_norm hy z
  exact f a c

theorem rotate_middle (l : Fin 12) {x y : Q} (hx : x ∈ order) (hy : y ∈ order)
    (e : normSq x = normSq y) (h : normSq y = 0 ∨ normSq y = 1 ∨ normSq y = 2) :
    ∃ m, Realizes (rep l) m ∧ m*x*star (rep l) = y := by
  have a : ∀ t, test (rep t) = true ∧ normSq (rep t) = 1 := by decide +kernel
  have u := integral_of_test (a l).1
  obtain ⟨k,hk,ek⟩ := left_match
    (order.mul_mem (order.mul_mem u hx) (conjugate_integral u)) hy
    (by rw [map_mul,map_mul,normSq_star,(a l).2,one_mul,mul_one,e]) h
  have r := hk.mul (rep_both l).2
  rw [one_mul] at r
  exact ⟨_,r,by rwa [← mul_assoc,← mul_assoc] at ek⟩

theorem scaled_point {x y : Linear} {s t : Q} (h : t ≠ 0)
    (e : ∀ r, mat x r 0 * s = mat y r 0 * t) : point x = point y := by
  apply same_scaled (s * t⁻¹)
  intro r
  rw [← mul_assoc,e,mul_inv_cancel_right₀ h]

theorem model_rotation (y : Linear) (t : Fin 11) (l : Fin 12)
    (a : normSq (mat y 0 0) = ((profile t).1:ℚ)) (ha : mat y 0 0 ≠ 0)
    (b : normSq (mat y 1 0) = ((profile t).2.1:ℚ))
    (q : rep l * (profile t).2.2 * star (rep l) = mat y 2 0 * star (mat y 0 0)) :
    ∃ d : Linear, project d • point 1 = point 1 ∧ project d • point (model t) = point y := by
  obtain ⟨e,f,u,n,k,h⟩ := model_data t
  have r : normSq (mat y 1 0 * star (mat y 0 0)) = ((profile t).2.1:ℚ) := by
    rw [map_mul,normSq_star,a,b,mul_comm,k]
  have v : normSq (mat y 1 0 * star (mat y 0 0)) = 0 ∨
      normSq (mat y 1 0 * star (mat y 0 0)) = 1 ∨
      normSq (mat y 1 0 * star (mat y 0 0)) = 2 := by
    rw [r]
    rcases h with z | z | z <;> simp [z]
  obtain ⟨m,hm,em⟩ := rotate_middle l (integral_of_test u)
    (order.mul_mem (entry y 1 0) (conjugate_integral (entry y 0 0))) (n.trans r.symm) v
  obtain ⟨d,hd,_⟩ := hm
  refine ⟨d,?_,?_⟩
  · rw [action_point,mul_one,eq_comm,same_point,inv_one,one_mul,hd]; rfl
  rw [action_point]
  apply scaled_point (s := scaleModel t * star (rep l)) (star_ne_zero.mpr ha)
  intro i
  fin_cases i <;> simp only [mat_mul,hd,Matrix.mul_apply,Fin.sum_univ_succ] <;> simp [D]
  · rw [← mul_assoc, mul_assoc (rep l),e,self_mul_star,a]
    have central (m : ℚ) : rep l * (m:Q) * star (rep l) = (m:Q) := by
      have z : rep l * (m:Q) = (m:Q) * rep l := (Quaternion.coe_commutes m (rep l)).symm
      rw [z,mul_assoc,rep_units,mul_one]
    exact central _
  · rw [← mul_assoc,mul_assoc m,em]
  rw [← mul_assoc,mul_assoc (rep l),f,q]


end
end ACSP.Hurwitz.Arithmetic
