import ACSP.MixedTransvection

/-! # The Heisenberg multiplication law in the circle extension -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (c : localCocycles (GroupSp I K))
local notation "M" => CircleExtension c

local notation "V" => Vec I K
local notation "E" => axis i K
local notation "F" => dualAxis i K

local notation "L" => liftV i c
local notation "B" => Submodule K (Vec I K)

local notation "N" => mixed i c

theorem mixed_comm {r b d : V} (h : form r b = 0) (k : form r d = 0) :
    N r b * N r d * (N r b)⁻¹ = L r (form b d)^2 * N r d := by
  rw [mixed_conj,mixed_fix i c h,mixed_act i c h,k,zero_smul,add_zero,
    mixed_shift i c k,liftV_pow,Nat.cast_ofNat]

theorem mixed_projection {r b d : V} (h : form r b = 0) (k : form r d = 0) :
    proj (N r b * N r d) = proj (L r (form b d) * N r (b+d)) := by
  have l : form r (b+d) = 0 := by rw [form_add_r,h,k,zero_add]
  have e : form b r = 0 := by rw [skew,h,neg_zero]
  apply act_ext
  intro x
  rw [map_mul,map_mul,act_mul,act_mul,mixed_act i c h,mixed_act i c k,
    liftV_proj,transv_act,mixed_act i c l]
  simp only [form_add_r,form_add,form_smul_r,h,k,e,alt,mul_zero,add_zero]
  rw [smul_add,add_smul,add_smul,mul_comm (form b d) (form r x)]
  abel

omit [CharZero K] in
/-- Comparing commutators with a dilation removes the potential central error. -/
theorem compare_dilation (q x y z u : M)
    (px : proj (x*y) = proj (u*z))
    (dx : q*x*q⁻¹ = x^2) (dy : q*y*q⁻¹ = y^2)
    (dz : q*z*q⁻¹ = z^2) (du : q*u*q⁻¹ = u^4)
    (xu : Commute x u) (zu : Commute z u) (xy : x*y*x⁻¹ = u^2*y) : x*y = u*z := by
  have a : ⁅q,x*y⁆ = u^2 * (x*y) := by
    rw [commutatorElement_def,← conj_mul,dx,dy,_root_.mul_inv_rev]
    calc
      _ = x * (x*y*x⁻¹) := by rw [pow_two,pow_two]; group
      _ = _ := by rw [xy,← mul_assoc,(xu.pow_right 2).eq,mul_assoc]
  have b : ⁅q,u*z⁆ = u^2 * (u*z) := by
    rw [commutatorElement_def,← conj_mul,du,dz,_root_.mul_inv_rev]
    calc
      _ = u^4 * z * u⁻¹ := by group
      _ = _ := by rw [mul_assoc,zu.inv_right.eq]; group
  exact mul_left_cancel (a.symm.trans ((commutator_lifts (central c) rfl px).trans b))

theorem mixed_product {r b d : V} (h : form r b = 0) (k : form r d = 0)
    {w : V} (nw : form w r ≠ 0) (wb : form w b = 0) (wd : form w d = 0) :
    N r b * N r d = L r (form b d) * N r (b+d) := by
  obtain ⟨q,qr,f⟩ := scale_along nw (two_ne_zero : (2:K) ≠ 0)
  have scale (x : V) (rx : form r x = 0) (wx : form w x = 0) :
      section₀ c q * N r x * (section₀ c q)⁻¹ = (N r x)^2 := by
    rw [mixed_conj,projects,qr,f x rx wx,mixed_double i c rx]
  have l : form r (b+d) = 0 := by rw [form_add_r,h,k,zero_add]
  apply compare_dilation c (section₀ c q) _ _ _ _ (mixed_projection i c h k)
    (scale b h wb) (scale d k wd) (scale _ l (by rw [form_add_r,wb,wd,zero_add]))
  · rw [liftV_conj,projects,qr,liftV_smul,liftV_pow]
    norm_num
  · exact liftV_fixed i c (mixed_fix i c h) _
  · exact liftV_fixed i c (mixed_fix i c l) _
  exact mixed_comm i c h k

end RankOne

end
end ACSP.Sp

