import ACSP.DihedralElementaryMatrices

/-! # Both reflections belong to the level subgroup -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
variable {O : Type} [Ring O] [StarRing O] (ι : OrderEmbedding O D)
local notation "mapO" => (ι.inc.mapMatrix (m := Fin 3 ⊕ Fin m))

theorem changeY_map : mapO (changeY O m) = changeY D m := by
  ext i j
  simp [RingHom.mapMatrix_apply,changeY,Matrix.single_apply,apply_ite ι.inc]

theorem shearXZ_map : mapO (shearXZ O m) = shearXZ D m := by
  ext i j
  simp [RingHom.mapMatrix_apply,shearXZ,Matrix.single_apply,apply_ite ι.inc]

variable [CharZero Dᵐᵒᵖ]

def reflection : A.levelTwo ι :=
  ⟨P.s₀,changeY O m,by rw [changeY_map,A.first_matrix]⟩

def shear : A.levelTwo ι :=
  ⟨P.U,shearXZ O m,by rw [shearXZ_map,A.shear_matrix]⟩

theorem second_reflection : (A.shear ι * A.reflection ι).val = P.s₁ := P.product_cancel

theorem integral_reflection :
    A.integralRep ι (A.reflection ι) = 1 + changeY O m + changeY O m := by
  apply map_injective ι
  rw [rep_map,map_add,map_add,map_one,changeY_map]
  exact A.first_matrix

theorem integral_shear :
    A.integralRep ι (A.shear ι) = 1 + shearXZ O m + shearXZ O m := by
  apply map_injective ι
  rw [rep_map,map_add,map_add,map_one,shearXZ_map]
  exact A.shear_matrix

end
end ACSP.Hermitian.Form.UnitPair.Frame
