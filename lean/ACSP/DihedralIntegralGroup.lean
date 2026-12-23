import ACSP.DihedralGramMatrix

/-! # Isometries congruent to the identity modulo twice the order -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
structure OrderEmbedding (O D : Type) [Ring O] [StarRing O] [DivisionRing D] [StarRing D] where
  inc : O →+* D
  inj : Function.Injective inc
  conj : ∀ x, inc (star x) = star (inc x)

variable {O : Type} [Ring O] [StarRing O] (ι : OrderEmbedding O D)
local notation "mapO" => (ι.inc.mapMatrix (m := Fin 3 ⊕ Fin m))

theorem theta_map : mapO (theta O m) = theta D m := by
  ext i j
  simp [RingHom.mapMatrix_apply,theta,apply_ite ι.inc]

theorem star_map (X : Matrix (J) (J) O) :
    mapO Xᴴ = (mapO X)ᴴ := by
  ext i j
  exact ι.conj _

def levelTwo : Subgroup H.group where
  carrier := {g | ∃ X : Matrix (J) (J) O, A.matrixRep g = 1 + mapO X + mapO X}
  one_mem' := ⟨0,by simp⟩
  mul_mem' := by
    rintro g h ⟨X,hx⟩ ⟨Y,hy⟩
    refine ⟨X + Y + X*Y + X*Y,?_⟩
    rw [map_mul,hx,hy]
    simp only [map_add,map_mul,add_mul,mul_add,one_mul,mul_one]
    abel
  inv_mem' := by
    rintro g ⟨X,hx⟩
    refine ⟨theta O m * Xᴴ * theta O m,?_⟩
    rw [A.inverse_matrix,hx,conjTranspose_add,conjTranspose_add,conjTranspose_one,
      map_mul,map_mul,theta_map,star_map]
    simp only [mul_add,add_mul,mul_one,theta_square]

variable (g : A.levelTwo ι)

theorem integral : ∃ M : Matrix (J) (J) O, mapO M = A.matrixRep g.val ∧
    ∃ X, M = 1 + X + X := by
  obtain ⟨X,h⟩ := g.property
  exact ⟨1 + X + X,by rw [map_add,map_add,map_one,h],X,rfl⟩

def integralMatrix := (A.integral ι g).choose

theorem integral_map : mapO (A.integralMatrix ι g) = A.matrixRep g.val :=
  (A.integral ι g).choose_spec.1

theorem integral_level : ∃ X, A.integralMatrix ι g = 1 + X + X :=
  (A.integral ι g).choose_spec.2

end
end ACSP.Hermitian.Form.UnitPair.Frame
