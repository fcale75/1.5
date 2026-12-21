import ACSP.MovePair

/-! # Coordinates of the two standard transvections -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
local notation "V" => Vec I K
local notation "H" => GroupSp I K

def axis (i : I) (K : Type) [Field K] : Vec I K := basis K (.inl i)
def dualAxis (i : I) (K : Type) [Field K] : Vec I K := basis K (.inr i)

variable (i : I)
local notation "E" => axis i K
local notation "F" => dualAxis i K
local notation "u" => (Pi.single i (1:K) : I → K)

omit [Fintype I] in
theorem axis_eq : E = Sum.elim u 0 := by
  ext (j|j) <;> simp [axis,basis,Pi.single_apply]

omit [Fintype I] in
theorem dual_eq : F = Sum.elim (0 : I → K) u := by
  ext (j|j) <;> simp [dualAxis,basis,Pi.single_apply]

theorem axis_pair : form F E = 1 := by
  rw [axis_eq,dual_eq,form_pair]
  simp

theorem axis_ne : E ≠ 0 := fun e =>
  one_ne_zero (α := K) (by rw [← axis_pair i,e,form_zero_r])

omit [Fintype I] in
theorem axis_outer : ReflectionRoot.first (P := K) i = vecMulVec u u := by
  ext j k
  by_cases h : j = k
  · subst k
    by_cases e : j = i <;> simp [ReflectionRoot.first,vecMulVec,e]
  by_cases e : j = i
  · subst j; simp [ReflectionRoot.first,vecMulVec,h,Ne.symm h]
  simp [ReflectionRoot.first,vecMulVec,h,e]

theorem axis_x (t : K) : x i t = transv E (-t) := by
  apply act_ext
  intro z
  obtain ⟨a,b,rfl⟩ := split z
  have h : (t • ReflectionRoot.first i).IsSymm :=
    (show (ReflectionRoot.first (P := K) i).IsSymm from diagonal_transpose _).smul t
  change act (upper _ h) (Sum.elim a b) = _
  rw [upper_act,transv_act,axis_eq,form_pair,zero_dotProduct,add_zero,neg_mul_neg]
  rw [axis_outer,smul_mulVec,outer,← mul_smul]
  ext (j|j) <;> simp [Pi.single_apply]

theorem axis_y (t : K) : y i t = transv F t := by
  apply act_ext
  intro z
  obtain ⟨a,b,rfl⟩ := split z
  have h : (t • ReflectionRoot.first i).IsSymm :=
    (show (ReflectionRoot.first (P := K) i).IsSymm from diagonal_transpose _).smul t
  change act (lower _ h) (Sum.elim a b) = _
  rw [lower_act,transv_act,dual_eq,form_pair,zero_dotProduct,neg_zero,zero_add]
  rw [axis_outer,smul_mulVec,outer,← mul_smul]
  ext (j|j) <;> simp [add_comm,Pi.single_apply]

theorem w_axis (a : Kˣ) : act (w i a) E = (-a.inv) • F := by
  rw [w,act_mul,act_mul,axis_x,axis_y,transv_fix _ (alt _),transv_act F _ E,axis_pair,mul_one,
    transv_act,form_add_r,alt,form_smul_r,skew E F,axis_pair,zero_add,
    neg_mul_neg,mul_one,neg_mul,a.val_inv,neg_one_smul]
  abel

theorem w_dual (a : Kˣ) : act (w i a) F = a.val • E := by
  rw [w,act_mul,act_mul,axis_x,axis_y,transv_act E _ F,skew E F,axis_pair,neg_mul_neg,mul_one,
    transv_act F,form_add_r,alt,form_smul_r,axis_pair,mul_one,zero_add,neg_mul,
    a.inv_val,neg_one_smul,add_right_comm,add_neg_cancel,zero_add,act_smul,transv_fix _ (alt _)]

theorem h_axis (a : Kˣ) : act (h i a) E = a.val • E := by
  rw [h,act_mul,w_axis]
  simp only [show (-1:Kˣ).inv = (-1:K) from rfl,neg_neg,one_smul,w_dual]

end RankOne

end
end ACSP.Sp

