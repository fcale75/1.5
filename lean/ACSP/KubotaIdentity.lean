import ACSP.KubotaEntries
import ACSP.KubotaPairIdentity

/-! # Kubota's cocycle on a symplectic plane, including triangular matrices -/
namespace ACSP.Kubota
noncomputable section
open Hecke QuadraticForms
variable {K : Type} [Field K] [CharZero K]

open Matrix Sp
local notation "G" => GroupSp (Fin 1) K
local notation "i₀" => (Sum.inl 0 : Fin 1 ⊕ Fin 1)
local notation "i₁" => (Sum.inr 0 : Fin 1 ⊕ Fin 1)

def cocycle (g h : G) := factor (X g) (X h) (X (g*h))

theorem plucker_sign (g h k : G) :
    factor (X g * X k) (X h * X (g*h*k)) (X (g*h) * X (h*k)) = 1 := by
  by_cases zg : C g = 0
  · apply factor_right
    rw [mul_assoc g,left_upper zg,left_upper zg]
    ac_rfl
  by_cases zh : C h = 0
  · apply factor_left
    rw [left_upper zh,← mul_assoc,right_upper zh zg]
  by_cases zd : C (g*h) = 0
  · apply factor_opp
    rw [left_upper zd,product_upper zg zh zd,neg_mul]
    congr 1
    ac_rfl
  by_cases zk : C k = 0
  · apply factor_right
    apply mul_right_cancel (b := X k)
    rw [mul_assoc (X h),mul_assoc (X (g*h)),right_upper zk zd,right_upper zk zh,mul_comm]
  by_cases ze : C (h*k) = 0
  · apply factor_opp
    rw [mul_assoc g,product_upper zh zk ze,neg_mul,neg_neg,← right_upper ze zg]
    ac_rfl
  have eq := plucker g h k
  by_cases zf : C (g*h*k) = 0
  · apply factor_left
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,X_lower zg,X_lower zk,X_lower zd,X_lower ze]
    rw [zf,mul_zero,add_zero] at eq
    exact eq.symm
  apply factor_sum
  rw [Units.val_mul,Units.val_mul,Units.val_mul,X_lower zg,X_lower zk,X_lower zh,
    X_lower zf,X_lower zd,X_lower ze]
  exact eq.symm

theorem cocycle_law [Bilinear K] (g h k : G) :
    cocycle g h * cocycle (g*h) k = cocycle h k * cocycle g (h*k) := by
  unfold cocycle
  rw [six,plucker_sign,mul_one,mul_assoc g]

omit [CharZero K] in
theorem cocycle_one (g : G) : cocycle 1 g = 1 := by
  apply factor_right
  rw [one_mul]

theorem cocycle_one_right (g : G) : cocycle g 1 = 1 := by
  apply factor_left
  rw [mul_one]

end
end ACSP.Kubota
