import ACSP.MilnorSix
import ACSP.KubotaGenerators

/-! # The plane cocycle with values in Milnor K₂ -/
namespace ACSP.Milnor
noncomputable section
variable {K L : Type} [Field K] [Field L]

structure Law (K R : Type) [Field K] [Group R] where
  c : R → R → KTwo K
  left : ∀ x, c 1 x = 0
  right : ∀ x, c x 1 = 0
  assoc : ∀ x y z, c x y + c (x*y) z = c y z + c x (y*z)

open Matrix Sp Kubota
local notation "G" => GroupSp (Fin 1) K
local notation "o₀" => (0 : Fin 1)

theorem plucker_symbol (g h k : G) :
    ratio (X g * X k) (X h * X (g*h*k)) (X (g*h) * X (h*k)) = 0 := by
  by_cases zg : C g = 0
  · apply ratio_right
    rw [mul_assoc g,left_upper zg,left_upper zg]
    ac_rfl
  by_cases zh : C h = 0
  · apply ratio_left
    rw [left_upper zh,← mul_assoc,right_upper zh zg]
  by_cases zd : C (g*h) = 0
  · apply ratio_opp
    rw [left_upper zd,product_upper zg zh zd,neg_mul]
    congr 1
    ac_rfl
  by_cases zk : C k = 0
  · apply ratio_right
    apply mul_right_cancel (b := X k)
    rw [mul_assoc (X h),mul_assoc (X (g*h)),right_upper zk zd,right_upper zk zh,mul_comm]
  by_cases ze : C (h*k) = 0
  · apply ratio_opp
    rw [mul_assoc g,product_upper zh zk ze,neg_mul,neg_neg,← right_upper ze zg]
    ac_rfl
  have eq := plucker g h k
  by_cases zf : C (g*h*k) = 0
  · apply ratio_left
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,X_lower zg,X_lower zk,X_lower zd,X_lower ze]
    rw [zf,mul_zero,add_zero] at eq
    exact eq.symm
  apply ratio_sum
  rw [Units.val_mul,Units.val_mul,Units.val_mul,X_lower zg,X_lower zk,X_lower zh,
    X_lower zf,X_lower zd,X_lower ze]
  exact eq.symm


def planeLaw (K : Type) [Field K] : Law K (GroupSp (Fin 1) K) where
  c g h := ratio (X g) (X h) (X (g*h))
  left g := ratio_right (by rw [one_mul])
  right g := ratio_left (by rw [mul_one])
  assoc g h k := by rw [six,plucker_symbol,add_zero,mul_assoc g]

theorem plane_eval [CharZero K] [Bilinear K] (g h : G) :
    hilbert K ((planeLaw K).c g h) = angle (cocycle g h) :=
  hilbert_symbol _ _

theorem plane_left_x (t : K) (g : G) : (planeLaw K).c (RankOne.x o₀ t) g = 0 := by
  apply ratio_right
  rw [left_upper (x_upper _),x_entry,one_mul]

theorem plane_right_x (t : K) (g : G) : (planeLaw K).c g (RankOne.x o₀ t) = 0 := by
  apply ratio_left
  by_cases z : C g = 0
  · rw [left_upper z,x_entry,mul_one]
  simpa only [x_entry,mul_one] using (right_upper (x_upper t) z).symm

theorem plane_weyl (a : Kˣ) :
    (planeLaw K).c (RankOne.w o₀ a) (RankOne.w o₀ (-1)) = symbol (-1) a := by
  change ratio _ _ (X (RankOne.h o₀ a)) = _
  rw [ratio,w_entry,w_entry,h_entry,inv_neg,inv_one,neg_neg,neg_div,div_self',one_div,inv_inv]

theorem plane_torus (a b : Kˣ) :
    (planeLaw K).c (RankOne.h o₀ a) (RankOne.h o₀ b) = -symbol a b := by
  change ratio _ _ _ = _
  rw [RankOne.h_mul,ratio,h_entry,h_entry,h_entry,div_eq_mul_inv,div_eq_mul_inv,
    inv_inv,inv_mul_cancel_left,mul_comm a b,inv_mul_cancel_left,skew]

end
end ACSP.Milnor
