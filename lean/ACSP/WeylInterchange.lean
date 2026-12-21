import ACSP.WeylAction

/-! # Interchanging the upper and lower unipotents -/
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

theorem weyl_alt (a : Kˣ) :
    W i c a = Y i c (-a.inv) * X i c a.val * Y i c (-a.inv) := by
  have f := mul_inv_eq_iff_eq_mul.mp (weyl_x i c a (-a.val))
  rw [mul_neg,neg_neg,pow_two,mul_assoc a.inv a.inv,a.inv_val,mul_one,x_inv] at f
  have g : W i c a * (X i c a.val)⁻¹ = X i c a.val * Y i c (-a.inv) := by
    rw [w_eq,mul_inv_cancel_right]
  rw [g] at f
  rw [mul_assoc, f, y_inv, inv_mul_cancel_left]

theorem through_weyl (a : Kˣ) :
    X i c a.val = Y i c a.inv * W i c a * Y i c a.inv := by
  rw [weyl_alt,y_inv]
  group

theorem weyl_w (a b : Kˣ) :
    W i c a * W i c b * (W i c a)⁻¹ = W i c (a^2/b) := by
  have e : (a^2/b).inv = a.inv^2 * b.val := by simp [div_eq_mul_inv,mul_comm]
  have d : (a^2/b).val = a.val^2 * b.inv := by simp [div_eq_mul_inv]
  rw [w_eq i c b,← conj_mul,← conj_mul,weyl_x,weyl_y,mul_neg,neg_neg,
    weyl_alt i c (a^2/b),e,d]

theorem weyl_one_w (a : Kˣ) :
    W i c 1 * W i c a * (W i c 1)⁻¹ = W i c a⁻¹ := by
  rw [weyl_w,one_pow,one_div]

theorem weyl_one_t (a : Kˣ) :
    W i c 1 * T i c a * (W i c 1)⁻¹ = T i c a⁻¹ := by
  rw [t_eq,← conj_mul,weyl_one_w,weyl_one_w,t_eq]
  simp

theorem symbol_central (a b : Kˣ) :
    T i c a * T i c b * (T i c (a*b))⁻¹ ∈ Subgroup.center (M) := by
  apply central c
  rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,proj_t,proj_t,proj_t,h_mul,mul_inv_cancel]

theorem symbol_inversion (z : BorelKernel (1 : Unit →* H)) (a b : Kˣ) :
    symbol i z a⁻¹ b⁻¹ = symbol i z a b := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* H)) z
  have e := Subgroup.mem_center_iff.mp (symbol_central i u a b) (W i u 1)
  have f := mul_inv_eq_iff_eq_mul.mpr e
  rw [← conj_mul,← conj_mul,← conj_inv,weyl_one_t,weyl_one_t,weyl_one_t,mul_inv] at f
  rw [symbol_word,symbol_word,f]

end RankOne

end
end ACSP.Sp

