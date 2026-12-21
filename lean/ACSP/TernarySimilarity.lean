import ACSP.BinaryHermitian
import ACSP.QuaternaryEverywhere
import ACSP.NormForms

/-! # Rational similarity for the ternary forms of a fixed signature
The norm theorem for (a,-v/u) supplies a vector of length t
in (u,v) whenever t/u is totally positive.
-/
namespace ACSP.Picard.Sim
open Matrix Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)

omit [Fact (∀ r : F, r^2 ≠ a + 0*r)] in
theorem binary_value (na : a ≠ 0) {u v t : F} (nu : u ≠ 0) (nv : v ≠ 0)
    (nt : t ≠ 0) (p : ∀ τ : F →+* ℝ, 0 < τ (t/u)) :
    ∃ x y : E, ι u*x*star x + ι v*y*star y = ι t := by
  obtain ⟨r,s,w,z,h⟩ := QuadraticForms.reduced_norm F a (-v/u) na
    (div_ne_zero (neg_ne_zero.mpr nv) nu) (t/u) (div_ne_zero nt nu) p
  have eq : u * (r^2 - a*s^2) + v * (w^2 - a*z^2) = t := by
    field_simp at h
    linear_combination h
  refine ⟨⟨r,s⟩,⟨w,z⟩,?_⟩
  rw [mul_assoc,mul_assoc (ι v),← quad_norm_pair,← quad_norm_pair,
    ← map_mul,← map_mul,← map_add,eq]

omit [NumberField F] [Fact (∀ r : F, r^2 ≠ a + 0*r)] in
theorem ground_star (x : F) : star (ι x) = ι x := by ext <;> simp

theorem ternary_diagonal (na : a ≠ 0) {u v w c : F}
    (nu : u ≠ 0) (nv : v ≠ 0) (nw : w ≠ 0) (nc : c ≠ 0)
    (pc : ∀ τ : F →+* ℝ, 0 < τ (c/u))
    (pv : ∀ τ : F →+* ℝ, 0 < τ v) (pw : ∀ τ : F →+* ℝ, 0 < τ w) :
    ∃ (A : GL (Fin 3) E) (s : F), s ≠ 0 ∧
      pullForm A (diagonal ![ι u,ι v,ι w]) = ι s • diagonal ![ι c,1,1] := by
  let b := u*v/c
  have nb : b ≠ 0 := div_ne_zero (mul_ne_zero nu nv) nc
  have pb (τ : F →+* ℝ) : 0 < τ b := by
    rw [show b = v/(c/u) by unfold b; field_simp,map_div₀]
    exact div_pos (pv τ) (pc τ)
  let m := b*w
  have nm : m ≠ 0 := mul_ne_zero nb nw
  have n : ι c ≠ 0 := (map_ne_zero _).mpr nc
  have sn : ι m ≠ 0 := (map_ne_zero _).mpr nm
  have real (x : F) : star (ι x) = ι x := ground_star x
  have ri : star (ι c)⁻¹ = (ι c)⁻¹ := by rw [star_inv₀,real]
  obtain ⟨x,y,h⟩ := binary_value na nu nv nc pc
  obtain ⟨A,ha⟩ := first_pair (real u) (real v) ri n (inv_ne_zero n) h (ι w)
  have eq : (ι c)⁻¹ ^ 2 * ι u * ι v * ι c = ι b := by
    unfold b
    rw [map_div₀,map_mul]
    field_simp
  rw [eq] at ha
  obtain ⟨x',y',h'⟩ := binary_value na nb nw one_ne_zero (fun τ => by
    rw [map_div₀,map_one]; exact div_pos zero_lt_one (pb τ))
  rw [map_one] at h'
  obtain ⟨B,hb⟩ := last_pair (real b) (real w) (star_one E) one_ne_zero one_ne_zero h' (ι c)
  rw [one_pow,one_mul,mul_one,← map_mul] at hb
  obtain ⟨x'',y'',h''⟩ := binary_value na nc one_ne_zero (mul_ne_zero nm nc) (fun τ => by
    rw [mul_div_cancel_right₀ _ nc,show m = b*w from rfl,map_mul]
    exact mul_pos (pb τ) (pw τ))
  rw [map_mul,map_one] at h''
  obtain ⟨C,hC⟩ := first_pair (real c) (star_one E) ri (mul_ne_zero sn n) (inv_ne_zero n) h'' (ι m)
  rw [show (ι c)⁻¹ ^ 2 * ι c * 1 * (ι m * ι c) = ι m by field_simp] at hC
  refine ⟨A*B*C,m,nm,?_⟩
  rw [← pull_mul,← pull_mul,ha,hb,hC]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply]

end
end ACSP.Picard.Sim
