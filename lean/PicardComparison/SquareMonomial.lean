import ACSP.AmpleEulerHomogeneity

/-! # A polynomial test for homogeneity

For a symmetric class L, the automorphism (x,y) ↦ (x+y,2x+3y)
carries the diagonal form (-6,1) to (-2,3). If Euler characteristics
multiply on the square, the resulting identity forces the Euler polynomial
of nL to have just one term. This calculation does not use Riemann–Roch.
-/
namespace ACSP.Polarization.Snapper
open Polynomial
noncomputable section

private def dilate (p : ℝ[X]) (a : ℝ) := p.comp (C a * X)

private theorem dilate_lc (p : ℝ[X]) {a : ℝ} (ha : a ≠ 0) :
    (dilate p a).leadingCoeff = p.leadingCoeff * a ^ p.natDegree := by
  rw [dilate,leadingCoeff_comp (by rw [natDegree_C_mul_X _ ha]; decide),leadingCoeff_C_mul_X]

private theorem same_degree (p r : ℝ[X]) (hp : p ≠ 0) (hr : r ≠ 0)
    (eq : dilate r 3 * p = r * dilate p 3) : r.natDegree = p.natDegree := by
  have h := congrArg leadingCoeff eq
  simp only [leadingCoeff_mul,dilate_lc _ (by norm_num : (3 : ℝ) ≠ 0)] at h
  have a : (3 : ℝ) ^ r.natDegree = (3 : ℝ) ^ p.natDegree := by
    apply mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hr)
    apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp)
    rw [h]
    ring
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 3)).injective a

theorem monomial_of_square (p : ℝ[X])
    (eq : ∀ t : ℕ, p.eval (-6 * (t:ℝ)) * p.eval (t:ℝ) =
      p.eval (-2 * (t:ℝ)) * p.eval (3 * (t:ℝ))) :
    p = C p.leadingCoeff * X ^ p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  have e : dilate (dilate p (-2)) 3 * p = dilate p (-2) * dilate p 3 := by
    apply agree_large 0
    intro t _
    simp only [dilate,eval_mul,eval_comp,eval_C,eval_X]
    rw [show (-2:ℝ) * (3 * t) = -6 * t by ring]
    exact eq t
  let c := (-2:ℝ) ^ p.natDegree
  have prop : dilate p (-2) = C c * p := by
    by_contra ne
    let r := dilate p (-2) - C c * p
    have hr : r ≠ 0 := sub_ne_zero.mpr ne
    have er : dilate r 3 * p = r * dilate p 3 := by
      have d : dilate r 3 = dilate (dilate p (-2)) 3 - C c * dilate p 3 := by
        simp only [dilate,r,sub_comp,mul_comp,C_comp]
      rw [d,sub_mul,e]
      unfold r
      ring
    have deg := same_degree p r hp hr er
    have b := leadingCoeff_ne_zero.mpr hr
    apply b
    rw [leadingCoeff,deg]
    simp only [r,dilate,coeff_sub,comp_C_mul_X_coeff,coeff_C_mul,c]
    ring
  ext n
  by_cases en : n = p.natDegree
  · subst n
    simp [coeff_C_mul]
  have z := congrArg (fun f : ℝ[X] => f.coeff n) prop
  simp only [dilate,comp_C_mul_X_coeff,coeff_C_mul,c] at z
  rw [coeff_C_mul,coeff_X_pow,ite_eq_right en,mul_zero]
  by_contra h
  have a : (-2:ℝ)^n = (-2:ℝ)^p.natDegree := by
    apply mul_left_cancel₀ h
    rw [z,mul_comm]
  have t := congrArg abs a
  simp only [abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)] at t
  exact en ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective t)

end
end ACSP.Polarization.Snapper
#print axioms ACSP.Polarization.Snapper.monomial_of_square
