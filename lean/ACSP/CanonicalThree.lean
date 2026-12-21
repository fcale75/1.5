import ACSP.ScaledWeil
import ACSP.ThreeVariables

/-!
# The three-variable representation used in Theorem B

Put the last coordinate first to exhibit the axis. The character
of the upper shear becomes the trace pairing with the rank-one
matrix c x xᵀ.
-/
namespace ACSP.Sp.Parameter.Base
open Matrix Weil Shear
open scoped Matrix
noncomputable section
variable {k P : Type} [Field k] [NontriviallyNormedField P] {ψ : P → kˣ}
    {O : Subring P} (D : Base O ψ) (c : Pˣ)

def reorder : Test k (Fin 3) P ≃ₗ[k] Three k P where
  toFun f := ⟨f.val ∘ columnHomeo P,f.property.1.comp_continuous (columnHomeo P).continuous,
    (columnHomeo P).isCompact_preimage.mpr f.property.2⟩
  invFun f := ⟨f.val ∘ (columnHomeo P).symm,
    f.property.1.comp_continuous (columnHomeo P).symm.continuous,
    (columnHomeo P).symm.isCompact_preimage.mpr f.property.2⟩
  left_inv f := Subtype.ext (funext fun x => congrArg f.val ((columnHomeo P).apply_symm_apply x))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val ((columnHomeo P).symm_apply_apply x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem trace_formula (B : Mat P) (x : Fin 3 → P) :
    trace (point c.val x * B) = c.val * (x ⬝ᵥ B *ᵥ x) := by
  have e : point c.val x = c.val • vecMulVec x x := by
    ext i j
    simp [point,vecMulVec_apply,mul_assoc]
  rw [trace_mul_comm,e,Matrix.mul_smul,mul_vecMulVec,trace_smul,trace_vecMulVec,
    smul_eq_mul,dotProduct_comm]

variable [ProperSpace P] [CharZero P] [CharP k 2]

def threeAction : GroupSp (Fin 3) P →* Three k P ≃ₗ[k] Three k P where
  toFun g := (reorder.symm.trans (D.action (0 : Fin 3) c g)).trans reorder
  map_one' := by
    apply LinearEquiv.ext
    intro f
    simp
  map_mul' g h := by
    apply LinearEquiv.ext
    intro f
    simp

def three : ThreeVariables ψ c.val where
  ω := D.threeAction c
  shear B h f x := by
    change (D.action (0 : Fin 3) c (upper B h) (reorder.symm f)).val (column P x) = _
    rw [D.shear,trace_formula]
    rfl
  change A f x := by
    change (D.action (0 : Fin 3) c (Sp.levi A) (reorder.symm f)).val (column P x) = _
    rw [D.levi]
    rfl

end
end ACSP.Sp.Parameter.Base
