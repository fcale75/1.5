import ACSP.DihedralOrderIsogeny

/-! # Scalar similitudes of the auxiliary right Hermitian space -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
variable {b : D} (nb : b ≠ 0) {p : ℕ} (mult : star b * b = (p : D))

def scaleColumns (b : D) (nb : b ≠ 0) (m : ℕ) :
    ((Fin 3 ⊕ Fin m) → Dᵐᵒᵖ) ≃ₗ[Dᵐᵒᵖ] ((Fin 3 ⊕ Fin m) → Dᵐᵒᵖ) where
  toFun x i := x i * op b
  invFun x i := x i * (op b)⁻¹
  left_inv x := funext fun i => mul_inv_cancel_right₀ (by simpa using nb) (x i)
  right_inv x := funext fun i => inv_mul_cancel_right₀ (by simpa using nb) (x i)
  map_add' x y := funext fun i => add_mul (x i) (y i) _
  map_smul' a x := funext fun i => mul_assoc a (x i) _

def similitude : V ≃ₗ[Dᵐᵒᵖ] V := A.f.symm.trans ((scaleColumns b nb m).trans A.f)

theorem scale_frame (x : (J) → Dᵐᵒᵖ) :
    A.similitude nb (A.f x) = A.f (fun i => x i * op b) := by
  change A.f (scaleColumns b nb m (A.f.symm (A.f x))) = _
  rw [A.f.symm_apply_apply]
  rfl

include mult in
theorem scale_form (x y : V) :
    H.h (A.similitude nb x) (A.similitude nb y) = (p : Dᵐᵒᵖ) * H.h x y := by
  obtain ⟨z,rfl⟩ := A.f.surjective x
  obtain ⟨w,rfl⟩ := A.f.surjective y
  rw [A.scale_frame,A.scale_frame,A.gram,A.gram,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have c : op b * star (op b) = (p : Dᵐᵒᵖ) := by rw [← op_star,← op_mul,mult,op_natCast]
  rw [star_mul,← mul_assoc,mul_assoc _ (op b),c,← (Nat.cast_commute p _).eq,mul_assoc]

end
end ACSP.Hermitian.Form.UnitPair.Frame
