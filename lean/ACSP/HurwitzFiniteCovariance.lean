import ACSP.HurwitzFourierPhase

/-! # Covariance of the finite Weil operators -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F


local notation "W₃" => Vec (Fin 3) F
variable (D : Formulas F k)

theorem fourier_pair (two : (2 : F) ≠ 0) (i : Fin 3) (u v : Space F) (f : Functions F k) :
    D.Ω (exchange F i) (translateBy D (Sum.elim u v) f) =
      translateBy D (act (exchange F i) (Sum.elim u v)) (D.Ω (exchange F i) f) := by
  rw [D.fourier,D.fourier,exchange_pair]
  funext x
  rw [translate_pair,partialFourier,partialFourier,Residue.fourier,Residue.fourier,
    Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight (v i))
  intro t
  simp only [Equiv.subRight_apply,smul_eq_mul,translate_pair,← mul_assoc,
    ← Units.val_mul,← D.add]
  rw [phase_exchange two,update_subtract]

def covarianceGroup : Subgroup J₃ where
  carrier := {g | intertwinesAt D g}
  one_mem' := by
    intro w f
    rw [map_one,act_one]
    rfl
  mul_mem' := by
    intro g h hg hh w f
    rw [map_mul,LinearEquiv.mul_apply,hh w f,hg,act_mul,LinearEquiv.mul_apply]
  inv_mem' := by
    intro g hg w f
    apply (D.Ω g).injective
    rw [hg (act g⁻¹ w),← act_mul,mul_inv_cancel,act_one]
    have cancel (v : Functions F k) : D.Ω g (D.Ω g⁻¹ v) = v := by
      rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [cancel,cancel]

theorem finite_covariance (two : (2 : F) ≠ 0) (g : J₃) : intertwinesAt D g := by
  have full : covarianceGroup D = ⊤ := by
    apply generate _ (shear_intertwines D two)
    intro i w f
    have pair : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext (j|j) <;> rfl
    rw [pair]
    exact fourier_pair D two i _ _ f
  exact (show g ∈ covarianceGroup D by rw [full]; trivial)

end
end ACSP.Hurwitz.FiniteModel
