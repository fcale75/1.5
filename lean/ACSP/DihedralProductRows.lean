import ACSP.DihedralProductAction

/-! # The two transformations on the product and on its surface z = 0 -/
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

variable [CharZero Dᵐᵒᵖ] (x y z : T) (t : Fin m → T)

theorem product_reflection :
    A.productAction ι T (A.reflection ι) (Sum.elim ![x,y,z] t) =
      Sum.elim ![x,-y,z] t := by
  rw [product_action,integral_reflection,changeY,add_smul,add_smul,one_smul,
    neg_smul,Matrix.Module.single_smul,one_smul]
  funext i
  rcases i with i|i
  · fin_cases i <;> simp
  simp

theorem product_shear :
    A.productAction ι T (A.shear ι) (Sum.elim ![x,y,z] t) =
      Sum.elim ![x-(y+y)-(z+z),y+(z+z),z] t := by
  rw [product_action,integral_shear,shearXZ,add_smul,add_smul,one_smul,
    sub_smul,sub_smul]
  simp only [Matrix.Module.single_smul,one_smul]
  funext i
  rcases i with i|i
  · fin_cases i <;> simp <;> abel
  simp

theorem surface_inverse :
    A.productAction ι T (A.shear ι)⁻¹ (Sum.elim ![x,y,0] t) =
      Sum.elim ![x+(y+y),y,0] t := by
  apply (A.productAction ι T (A.shear ι)).injective
  rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one,
    product_shear]
  simp

end
end ACSP.Hermitian.Form.UnitPair.Frame
