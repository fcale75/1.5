import ACSP.SymbolDefect

/-! # Bimultiplicativity from a parity on square classes -/
namespace ACSP.Sp
open Matrix Kernel Kernel.CircleExtension
open scoped Matrix commutatorElement
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

namespace RankOne
open Kernel.Relations
variable [CharZero K] (i : I)
local notation "H" => GroupSp I K

variable [MeasurableSpace (GroupSp I K)] (z : BorelKernel (1 : Unit →* GroupSp I K))
local notation "S" => symbol i z
local notation "D" => defect i z

theorem symbol_neg (a b : Kˣ) : S a b = S a (-a*b) := by
  by_cases h : a = 1
  · rw [h,(symbol_normalized i z _).1,(symbol_normalized i z _).1]
  have ne : (1:K) - a.val ≠ 0 := sub_ne_zero.mpr (fun e => h (Units.ext e.symm))
  let d := Units.mk0 (1-a.val) ne
  have hd : d.val = 1-a.val := rfl
  have he : (d/(-a)).val = 1 - (a⁻¹).val := by
    simp only [div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val,Units.val_neg,hd]
    field_simp
    ring
  rw [symbol_steinberg i z a b d hd,← symbol_inversion i z a (d*b),
    symbol_steinberg i z a⁻¹ (d*b)⁻¹ (d/(-a)) he,
    show d/(-a)*(d*b)⁻¹ = (-a*b)⁻¹ by rw [div_eq_mul_inv,mul_inv,mul_inv,mul_mul_mul_comm,mul_inv_cancel,one_mul],
    symbol_inversion]

theorem defect_neg (a b : Kˣ) : D a (-a) b = 0 := by
  have h := symbol_neg i z a 1
  rw [mul_one,(symbol_normalized i z a).2] at h
  rw [defect,← h,← symbol_neg,zero_add,sub_self]

theorem defect_neg_shift (a b c : Kˣ) : D a (-a*b) c = D a b c :=
  defect_shift i z a (-a) (defect_neg i z a) b c

/-- Reduce a pair of odd valuations to one even valuation. -/
theorem defect_even_pair (E : Kˣ → Prop)
    (ratio : ∀ a b, ¬ E a → ¬ E b → E ((-a)⁻¹*b)) (c : Kˣ)
    (vanish : ∀ a b, E a → D a b c = 0) (a b : Kˣ) : D a b c = 0 := by
  by_cases ha : E a
  · exact vanish a b ha
  by_cases hb : E b
  · rw [defect_swap]; exact vanish b a hb
  have h := vanish _ a (ratio a b ha hb)
  rw [defect_swap] at h
  rw [← defect_neg_shift i z a ((-a)⁻¹*b) c,mul_inv_cancel_left] at h
  exact h

theorem defect_vanish (E : Kˣ → Prop)
    (ratio : ∀ a b, ¬ E a → ¬ E b → E ((-a)⁻¹*b))
    (units : ∀ a b, E a → E b → ∀ c, D a b c = 0) (a b c : Kˣ) : D a b c = 0 := by
  apply defect_even_pair i z E ratio c _ a b
  intro x y hx
  rw [defect_cycle,defect_cycle]
  apply defect_even_pair i z E ratio x _ y c
  intro u v hu
  rw [defect_cycle]
  exact units x u hx hu v

end RankOne

end
end ACSP.Sp

