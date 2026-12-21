import ACSP.PlaneFaithful

/-! # Transvections and symplectic pairs -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
local notation "V" => Vec I K
local notation "H" => GroupSp I K

theorem act_ext {g h : H} (e : ∀ z, act g z = act h z) : g = h :=
  Subtype.ext (Matrix.mulVec_injective (funext e))

theorem act_back (g : H) (v : V) : act g (act g⁻¹ v) = v := by
  rw [← act_mul,mul_inv_cancel,act_one]

theorem act_return (g : H) (v : V) : act g⁻¹ (act g v) = v := by
  rw [← act_mul,inv_mul_cancel,act_one]

theorem act_add (g : H) (v w : V) : act g (v+w) = act g v + act g w :=
  mulVec_add _ _ _

theorem act_sub (g : H) (v w : V) : act g (v-w) = act g v - act g w :=
  mulVec_sub _ _ _

theorem act_smul (g : H) (a : K) (v : V) : act g (a • v) = a • act g v :=
  mulVec_smul _ _ _

theorem form_add (u v w : V) : form (u+v) w = form u w + form v w := add_dotProduct _ _ _
theorem form_sub (u v w : V) : form (u-v) w = form u w - form v w := sub_dotProduct _ _ _
theorem form_smul (a : K) (u v : V) : form (a • u) v = a * form u v :=
  smul_dotProduct _ _ _
theorem form_add_r (u v w : V) : form u (v+w) = form u v + form u w := by
  rw [skew,form_add,neg_add,← skew,← skew]
theorem form_sub_r (u v w : V) : form u (v-w) = form u v - form u w := by
  rw [skew,form_sub,neg_sub,skew u v,skew u w,neg_sub_neg]
theorem form_smul_r (a : K) (u v : V) : form u (a • v) = a * form u v := by
  rw [skew,form_smul,skew u v,mul_neg]
theorem form_zero (v : V) : form (0 : V) v = 0 := zero_dotProduct _
theorem form_zero_r (v : V) : form v (0 : V) = 0 := by rw [skew,form_zero,neg_zero]

def transv (v : V) (a : K) : H :=
  (all_transvections («H» := ⊤) (fun _ _ => Subgroup.mem_top _)
    (fun _ _ => Subgroup.mem_top _) v a).choose

theorem transv_act (v : V) (a : K) (z : V) :
    act (transv v a) z = z + (a * form v z) • v :=
  (all_transvections («H» := ⊤) (fun _ _ => Subgroup.mem_top _)
    (fun _ _ => Subgroup.mem_top _) v a).choose_spec.2 z

theorem transv_fix {v z : V} (a : K) (h : form v z = 0) : act (transv v a) z = z := by
  rw [transv_act,h,mul_zero,zero_smul,add_zero]

theorem transv_conj (g : H) (v : V) (a : K) :
    g * transv v a * g⁻¹ = transv (act g v) a := by
  apply act_ext
  intro z
  rw [act_mul,act_mul,transv_act,transv_act,act_add,act_smul,act_back,
    ← preserved g v (act g⁻¹ z),act_back]

theorem transv_smul (v : V) (r a : K) : transv (r • v) a = transv v (r^2*a) := by
  apply act_ext
  intro z
  rw [transv_act,transv_act,form_smul,smul_smul]
  congr 2
  ring

theorem transv_add (v : V) (a b : K) : transv v (a+b) = transv v a * transv v b := by
  apply act_ext
  intro z
  rw [act_mul,transv_act,transv_act,transv_act,form_add_r,form_smul_r,alt,mul_zero,add_zero,
    add_mul,add_smul]
  abel

theorem transv_step (v w : V) (h : form w v ≠ 0) :
    act (transv (w-v) (form w v)⁻¹) v = w := by
  rw [transv_act,form_sub,alt,sub_zero,inv_mul_cancel₀ h,one_smul,add_sub_cancel]

end RankOne

end
end ACSP.Sp

