import ACSP.KubotaIdentity

/-! # Values of the Kubota cocycle on the root groups and torus -/
namespace ACSP.Kubota
noncomputable section
open Hecke QuadraticForms
variable {K : Type} [Field K]

open Matrix Sp
local notation "G" => GroupSp (Fin 1) K
local notation "i₀" => (Sum.inl 0 : Fin 1 ⊕ Fin 1)
local notation "i₁" => (Sum.inr 0 : Fin 1 ⊕ Fin 1)
open Sp.RankOne
local notation "o₀" => (0 : Fin 1)

theorem x_upper (t : K) : C (x o₀ t) = 0 := rfl

theorem x_entry (t : K) : Kubota.X (x o₀ t) = 1 := by
  apply Units.ext
  rw [X_upper (x_upper _)]
  exact (show (1 : Matrix (Fin 1) (Fin 1) K) 0 0 = 1 by simp)

theorem y_entry (t : K) : C (y o₀ t) = t := by
  change (t • ReflectionRoot.first (P := K) o₀) 0 0 = _
  simp [ReflectionRoot.first]

theorem w_entry (a : Kˣ) : Kubota.X (w o₀ a) = -a⁻¹ := by
  have e : C (w o₀ a) = -a.inv := by simp [C,w_matrix,ReflectionRoot.first]
  apply Units.ext
  rw [X_lower (e.trans_ne (neg_ne_zero.mpr a⁻¹.ne_zero)),e]
  rfl

theorem h_entry (a : Kˣ) : Kubota.X (h o₀ a) = a⁻¹ := by
  apply Units.ext
  rw [X_upper (by simp [C,h_matrix])]
  simp [D,h_matrix,ReflectionRoot.first]

variable [CharZero K]

omit [CharZero K] in
theorem x_left (t : K) (g : G) : cocycle (x o₀ t) g = 1 := by
  apply factor_right
  rw [left_upper (x_upper _),x_entry,one_mul]

theorem x_right (t : K) (g : G) : cocycle g (x o₀ t) = 1 := by
  apply factor_left
  by_cases z : C g = 0
  · rw [left_upper z,x_entry,mul_one]
  simpa only [x_entry,mul_one] using (right_upper (x_upper t) z).symm

theorem y_double (t : K) : cocycle (y o₀ t) (y o₀ t) = 1 := by
  by_cases z : t = 0
  · subst t
    apply factor_left
    rw [left_upper (y_entry 0)]
    have e : Kubota.X (y o₀ (0:K)) = 1 := by
      apply Units.ext
      rw [X_upper (y_entry _)]
      exact (show (1 : Matrix (Fin 1) (Fin 1) K) 0 0 = 1 by simp)
    rw [e,one_mul]
  have h : C (y o₀ t * y o₀ t) = t+t := by
    rw [C_mul,y_entry,show A (y o₀ t) = 1 from (show (1 : Matrix (Fin 1) (Fin 1) K) 0 0 = 1 by simp),
      show D (y o₀ t) = 1 from (show (1 : Matrix (Fin 1) (Fin 1) K) 0 0 = 1 by simp),mul_one,one_mul]
  apply factor_sum
  rw [X_lower ((y_entry t).trans_ne z),X_lower (h.trans_ne
    (by rw [← two_mul]; exact mul_ne_zero two_ne_zero z)),h,y_entry]

omit [CharZero K] in
theorem weyl_pair (a : Kˣ) : cocycle (w o₀ a) (w o₀ (-1)) = pair (-1) a := by
  change factor _ _ (Kubota.X (h o₀ a)) = _
  rw [factor,w_entry,w_entry,h_entry,inv_neg,inv_one,neg_neg,neg_div,div_self',one_div,inv_inv]

theorem torus_pair (a b : Kˣ) : cocycle (h o₀ a) (h o₀ b) = pair a b := by
  rw [cocycle,h_mul,factor,h_entry,h_entry,h_entry,div_eq_mul_inv,div_eq_mul_inv,
    inv_inv,inv_mul_cancel_left,mul_comm a b,inv_mul_cancel_left,pair_symm]

end
end ACSP.Kubota
