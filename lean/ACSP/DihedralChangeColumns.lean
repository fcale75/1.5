import ACSP.DihedralGramMatrix
import ACSP.DihedralMoveMatrix

/-! # Rational matrices converting an orthogonal basis into the reflection frame -/
namespace ACSP.Hermitian.Orders
open MulOpposite Matrix Module Arithmetic LocalIsometry QuaternionModel
open scoped Matrix
noncomputable section
variable {D V : Type} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    {H : Form Dᵐᵒᵖ V} {P : H.UnitPair} {m : ℕ} (A : P.Frame m)
local notation "J" => Fin 3 ⊕ Fin m
local notation "v₀" => Pi.basisFun Dᵐᵒᵖ (Fin 3 ⊕ Fin m)
variable (q : ((Fin 3 ⊕ Fin m) → Dᵐᵒᵖ) ≃ₗ[Dᵐᵒᵖ] V)

section
variable {I : Type} [DecidableEq I] [Fintype I]
local notation "L" => (I → Dᵐᵒᵖ) →ₗ[Dᵐᵒᵖ] (I → Dᵐᵒᵖ)
local notation "b" => Pi.basisFun Dᵐᵒᵖ I

def coeff (f : L) : Matrix I I D :=
  Matrix.of fun i j => unop (f ((b) j) i)

omit [StarRing D] [DecidableEq I] in
theorem coeff_mul (f g : L) : coeff (f.comp g) = coeff f * coeff g := by
  ext i j
  let x := g ((b) j)
  have eq : (∑ k, x k • (b) k) = x := by
    simpa only [Pi.basisFun_repr] using (b).sum_repr x
  change unop (f x i) = _
  conv_lhs => rw [← eq]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.unop_sum,
    unop_mul,Matrix.mul_apply,coeff,of_apply,x]

omit [StarRing D] in
theorem coeff_one : coeff (LinearMap.id : L) = 1 := by
  ext i j
  simp [coeff,Pi.basisFun_apply,Pi.single_apply,apply_ite unop,Matrix.one_apply]

omit [StarRing D] in
theorem coeff_cancel (f : (I → Dᵐᵒᵖ) ≃ₗ[Dᵐᵒᵖ] (I → Dᵐᵒᵖ)) :
    coeff f.toLinearMap * coeff f.symm.toLinearMap = 1 := by
  rw [← coeff_mul,show f.toLinearMap.comp f.symm.toLinearMap = LinearMap.id by
    exact LinearMap.ext fun x => f.apply_symm_apply x,coeff_one]

end

def transition : (Matrix (J) (J) D)ˣ where
  val := coeff (q.trans A.f.symm).toLinearMap
  inv := coeff (q.trans A.f.symm).symm.toLinearMap
  val_inv := coeff_cancel _
  inv_val := coeff_cancel (q.trans A.f.symm).symm

theorem transition_entry (i j : J) :
    (transition A q).val i j = unop (A.f.symm (q ((v₀) j)) i) := rfl

theorem transition_action (g : H.group) (h : ((J) → Dᵐᵒᵖ) ≃ₗ[Dᵐᵒᵖ] ((J) → Dᵐᵒᵖ))
    (act : ∀ x, g.val (q x) = q (h x)) :
    (transition A q).val * coeff h.toLinearMap * (transition A q).inv = A.matrixRep g := by
  let f := q.trans A.f.symm
  have eq : (f.toLinearMap.comp h.toLinearMap).comp f.symm.toLinearMap =
      ((A.f.trans g.val).trans A.f.symm).toLinearMap := by
    apply LinearMap.ext
    intro x
    change A.f.symm (q (h (q.symm (A.f x)))) = A.f.symm (g.val (A.f x))
    rw [← act,q.apply_symm_apply]
  change coeff f.toLinearMap * coeff h.toLinearMap * coeff f.symm.toLinearMap = _
  rw [← coeff_mul,← coeff_mul,eq]
  rfl

end
end ACSP.Hermitian.Orders
