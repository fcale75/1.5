import ACSP.DihedralIntegralReflections
import Mathlib.LinearAlgebra.Matrix.Module

/-! # Action on a power of a group with an action of the order -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
variable {O : Type} [Ring O] [StarRing O] (ι : OrderEmbedding O D)
local notation "mapO" => (ι.inc.mapMatrix (m := Fin 3 ⊕ Fin m))
open scoped Matrix.Module
variable {T : Type} [AddCommGroup T] [Module O T]

def productAction (T : Type) [AddCommGroup T] [Module O T] :
    A.levelTwo ι →* (((J) → T) ≃ₗ[ℤ] ((J) → T)) where
  toFun g :=
    ({ toFun := fun t => A.integralRep ι g • t
       invFun := fun t => A.integralRep ι g⁻¹ • t
       left_inv := fun t => by simp only [← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul]
       right_inv := fun t => by simp only [← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul]
       map_add' := fun x y => smul_add _ x y } : ((J) → T) ≃+ ((J) → T)).toIntLinearEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro t
    change A.integralRep ι 1 • t = t
    rw [map_one,one_smul]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro t
    change A.integralRep ι (g*h) • t = A.integralRep ι g • (A.integralRep ι h • t)
    rw [map_mul,mul_smul]

theorem product_action (g : A.levelTwo ι) (t : (J) → T) :
    A.productAction ι T g t = A.integralRep ι g • t := rfl

theorem fixes_two (g : A.levelTwo ι) (t : (J) → T) (two : t + t = 0) :
    A.productAction ι T g t = t := by
  obtain ⟨X,h⟩ := A.integral_level ι g
  change A.integralMatrix ι g • t = t
  rw [h,add_smul,add_smul,one_smul,add_assoc,← smul_add,two,smul_zero,add_zero]

end
end ACSP.Hermitian.Form.UnitPair.Frame
