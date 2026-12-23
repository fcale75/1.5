import ACSP.HurwitzTetrahedra

/-!
# Transport of the four standard third vertices by the two rotations
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

theorem same_scaled {x y : Linear} (c : Q) (h : ∀ t, mat y t 0 = mat x t 0 * c) :
    point x = point y := by
  have e : mat (x⁻¹*y) 2 0 = mat (x⁻¹*x) 2 0 * c := by
    simp only [mat_mul,Matrix.mul_apply,h,Finset.sum_mul,mul_assoc]
  rw [same_point,e,inv_mul_cancel,mat_one,Matrix.one_apply,ite_eq_right (by decide),zero_mul]

def Third (a b : Q) : Prop :=
  ∀ y : Linear, mat y 0 0 = a → mat y 1 0 = b → mat y 2 0 = 1 →
    Resolved (point 1) (point lifts.w) (point y)

theorem rotate_model {a b l m : Q} (x : Linear) (hx : mat x = T b a * I₀)
    (e : Resolved (point 1) (point lifts.w) (point x))
    (u : Realizes l m) (n : l * star l = 1) :
    Third (l*a*star l) (m*b*star l) := by
  obtain ⟨d,hd,_⟩ := u
  intro y h k c
  have p : point (d*1) = point 1 := by
    rw [mul_one,eq_comm,same_point,inv_one,one_mul,hd]
    rfl
  have q : point (d*lifts.w) = point lifts.w := by
    rw [eq_comm,same_point,← mul_assoc,swap_corners,hd]
    rfl
  have r : point (d*x) = point y := by
    apply same_scaled (star l)
    intro t
    fin_cases t <;> simp only [mat_mul,hd,hx,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      simp [D,T,I₀,h,k,c,n]
  have z := e.translate d
  rwa [action_point,action_point,action_point,p,q,r] at z

theorem third_X (l : Fin 12) : Third (rep l*i*star (rep l)) 0 := by
  simpa only [mul_zero,zero_mul] using
    rotate_model X (a := i) (b := 0) rfl resolve_X (rep_both l).2 (rep_units l)

theorem third_Y (t : Bool × Fin 12) : Third (-1) (signed t*(1+i)) := by
  simpa only [one_mul,star_one,mul_one] using
    rotate_model Y (a := -1) (b := 1+i) rfl resolve_Y (signed_both t).1 (rep_units 0)

theorem third_W (l : Fin 12) {b : Q} (hb : b ∈ order) (n : normSq b = 1) :
    Third (rep l * σ^2 * star (rep l)) b := by
  obtain ⟨t,rfl⟩ := signed_of_norm hb n
  have u := ((signed_both t).1.mul (rep_both l).2)
  rw [one_mul] at u
  simpa only [mul_one,mul_assoc,rep_units] using
    rotate_model W (a := σ^2) (b := 1) rfl (.inl face_W) u (rep_units l)

theorem third_Z (l : Fin 12) {b : Q} (hb : b ∈ order) (n : normSq b = 1) :
    Third (rep l * (-σ) * star (rep l)) b := by
  obtain ⟨t,rfl⟩ := signed_of_norm hb n
  have u := (((signed_both t).1.mul (rep_both l).2).mul both_sigma.1.conj)
  rw [one_mul,star_one,mul_one] at u
  have hz : star σ * σ = 1 := by decide +kernel
  have a : signed t * rep l * star σ * σ * star (rep l) = signed t := by
    rw [mul_assoc _ (star σ) σ,hz,mul_one,mul_assoc,rep_units,mul_one]
  have z := rotate_model Z (a := -σ) (b := σ) rfl (.inl face_Z) u (rep_units l)
  rwa [a] at z


end
end ACSP.Hurwitz.Arithmetic
