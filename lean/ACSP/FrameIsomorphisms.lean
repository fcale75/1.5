import ACSP.FrameFourthPower

/-! # Invertible changes of fiber coordinates on sections -/
namespace ACSP.Arithmetic.HamiltonSplit.LocalFunctions
noncomputable section
variable {k X : Type} [Field k] [AddCommGroup X] {R : LocalFunctions k X}
    {F G H : Frame k X}

/-- The scalar c converts F-coordinates to G-coordinates. -/
def RegularChange (R : LocalFunctions k X) (F G : Frame k X) (c : X → kˣ) : Prop :=
  ∀ x, (fun y => ((G x y * c y / F x y) : kˣ).val) ∈ R.ring x

variable {c d : X → kˣ}

theorem RegularChange.inverse (h : R.RegularChange F G c) :
    R.RegularChange G F c⁻¹ := by
  intro x
  apply R.cancel x _ _ (h x) (G x x * c x / F x x).ne_zero
  convert (R.ring x).one_mem using 1
  ext y
  simp only [Pi.mul_apply,Pi.inv_apply,Pi.one_apply,← Units.val_mul]
  rw [show G x y * c y / F x y * (F x y * (c y)⁻¹ / G x y) = 1 by
    rw [← mul_div_mul_comm,mul_mul_mul_comm,mul_inv_cancel,mul_one,mul_comm,div_self'],Units.val_one]

theorem RegularChange.compose (h : R.RegularChange F G c) (g : R.RegularChange G H d) :
    R.RegularChange F H (d*c) := by
  intro x
  convert (R.ring x).mul_mem (g x) (h x) using 1
  ext y
  simp only [Pi.mul_apply,← Units.val_mul]
  congr 1
  rw [← mul_div_mul_comm, ← mul_assoc, mul_comm (G x y), ← mul_assoc, mul_comm (G x y),
    mul_div_mul_right_eq_div]

theorem Same.chain (h : R.Same F G) (g : R.Same G H) : R.Same F H := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  exact ⟨d*c,RegularChange.compose hc hd⟩

theorem same_self (R : LocalFunctions k X) (F : Frame k X) : R.Same F F := by
  refine ⟨1,fun x => ?_⟩
  simp only [Pi.one_apply,mul_one,div_self',Units.val_one]
  exact (R.ring x).one_mem

def RegularChange.linear (h : R.RegularChange F G c) :
    R.sections F →ₗ[k] R.sections G where
  toFun s := ⟨fun y => (c y).val * s.val y,by
    intro x
    convert (R.ring x).mul_mem (h x) (s.property x) using 1
    ext y
    change (G x y).val * ((c y).val * s.val y) =
      (G x y * c y / F x y).val * ((F x y).val * s.val y)
    simp only [← mul_assoc,← Units.val_mul,div_mul_cancel]⟩
  map_add' s t := by ext y; exact mul_add _ _ _
  map_smul' a s := by ext y; exact mul_left_comm _ _ _

def RegularChange.equiv (h : R.RegularChange F G c) :
    R.sections F ≃ₗ[k] R.sections G :=
  LinearEquiv.ofLinearMap h.linear h.inverse.linear
    (by
      ext s y
      change (c y).val * (((c y)⁻¹).val * s.val y) = s.val y
      rw [← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul])
    (by
      ext s y
      change ((c y)⁻¹).val * ((c y).val * s.val y) = s.val y
      rw [← mul_assoc,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mul])

end
end ACSP.Arithmetic.HamiltonSplit.LocalFunctions
