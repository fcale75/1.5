import ACSP.DihedralRightFrame

/-! # Isometries in right quaternionic coordinates

The module in the frame is a left module over the opposite algebra.
Undoing the opposite on each entry gives the usual action on columns.
-/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)

def columnMatrix (g : H.group) : Matrix (J) (J) D :=
  Matrix.of fun i j => unop (A.f.symm (g.val (A.f ((v) j))) i)

theorem column_action (g : H.group) (x : (J) → Dᵐᵒᵖ) (i : J) :
    unop (A.f.symm (g.val (A.f x)) i) =
      ∑ j, A.columnMatrix g i j * unop (x j) := by
  have e : (∑ j, x j • (v) j) = x := by
    simpa only [Pi.basisFun_repr] using (v).sum_repr x
  conv_lhs => rw [← e]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.unop_sum,unop_mul,columnMatrix,of_apply]

def matrixRep : H.group →* Matrix (J) (J) D where
  toFun := A.columnMatrix
  map_one' := by
    ext i j
    change unop (A.f.symm (A.f ((v) j)) i) = _
    rw [A.f.symm_apply_apply]
    simp [Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,apply_ite unop]
  map_mul' g h := by
    ext i j
    rw [Matrix.mul_apply]
    have e := A.column_action g (A.f.symm (h.val (A.f ((v) j)))) i
    rw [A.f.apply_symm_apply] at e
    exact e

theorem matrixRep_injective : Function.Injective A.matrixRep := by
  intro g h eq
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := A.f.surjective x
  apply A.f.symm.injective
  funext i
  apply unop_injective
  change A.columnMatrix g = A.columnMatrix h at eq
  rw [A.column_action,A.column_action,eq]

end
end ACSP.Hermitian.Form.UnitPair.Frame
