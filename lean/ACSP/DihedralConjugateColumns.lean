import ACSP.DihedralSimilitudeConjugation

/-! # Entrywise conjugation of integral matrices -/
namespace ACSP.Hermitian.Form.UnitPair.Frame
open Matrix MulOpposite
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
variable {b : D} (nb : b ≠ 0) {p : ℕ} (mult : star b * b = (p : D))

theorem scale_basis (j : J) :
    A.similitude nb (A.f ((v) j)) = op b • A.f ((v) j) := by
  rw [A.scale_frame,← map_smul]
  congr 1
  funext i
  simp [Pi.basisFun_apply,Pi.single_apply,ite_mul,mul_ite]

theorem conjugate_entry (mult : star b * b = (p : D)) (g : H.group) (i j : J) :
    A.matrixRep (A.conjugationBy nb mult g) i j * b = b * A.matrixRep g i j := by
  let x := A.f.symm (g.val (A.f ((v) j)))
  have e := A.conjugation_apply nb mult g (A.f ((v) j))
  rw [A.scale_basis,map_smul] at e
  have step : A.similitude nb (g.val (A.f ((v) j))) = A.f (fun a => x a * op b) := by
    rw [← A.scale_frame]
    unfold x
    rw [A.f.apply_symm_apply]
  rw [step] at e
  have h := congrArg A.f.symm e
  rw [map_smul,A.f.symm_apply_apply] at h
  have t := congrArg unop (congrFun h i)
  rw [Pi.smul_apply,smul_eq_mul,unop_mul,unop_op,unop_mul,unop_op] at t
  exact t

theorem conjugate_matrix (mult : star b * b = (p : D)) (g : H.group) :
    A.matrixRep (A.conjugationBy nb mult g) * Matrix.scalar _ b =
      Matrix.scalar _ b * A.matrixRep g := by
  ext i j
  rw [Matrix.scalar_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  exact A.conjugate_entry nb mult g i j

end
end ACSP.Hermitian.Form.UnitPair.Frame
