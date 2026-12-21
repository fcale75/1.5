import ACSP.StandardRows

/-!
# The split norm-one group on one symplectic pair

If a is the coefficient of the quaternionic line, its row coordinates
are (x,ay). Right multiplication by U⁻¹ therefore acts on the column
by C U⁻ᵀ C⁻¹, with C = diag(1,a). This fixes the identification
of the norm-one group with SL₂ for the one-variable Weil action.
-/
namespace ACSP.SplitUnitary
open Matrix Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
variable {I D P : Type*} [Fintype I] [DecidableEq I] [Field P]
    [Ring D] [StarRing D] (δ : D ≃+* Two P) (adj : ∀ x, δ (star x) = adjugate (δ x))

theorem dual_twice (G : GL I P) (sym : G.valᵀ = G.val) (X : SpecialLinearGroup I P) :
    dual G (dual G X) = X := by
  symm
  apply (dual_iff G _ _).mp
  have h := congrArg Matrix.transpose ((dual_iff G X _).mpr rfl)
  rwa [transpose_mul,transpose_mul,transpose_transpose,sym,← Matrix.mul_assoc] at h

def pairChange (a : Pˣ) : SpecialLinearGroup (Fin 2) P ≃* SpecialLinearGroup (Fin 2) P :=
  let G := gramMatrix ![1,a⁻¹]
  let h : G.valᵀ = G.val := by simp [G,gramMatrix]
  { toFun := dual G
    invFun := dual G
    left_inv := dual_twice G h
    right_inv := dual_twice G h
    map_mul' X Y := map_mul (right.comp (graph G)) X Y }

def pairEquiv (adj : ∀ x, δ (star x) = adjugate (δ x)) (a : Pˣ) :
    unitary D ≃* SpecialLinearGroup (Fin 2) P :=
  (normOneEquiv δ adj).trans (pairChange a)

theorem pair_matrix (a : Pˣ) (u : unitary D) :
    (pairEquiv δ adj a u).val = diagonal ![1,a.val] * (δ (star u.val))ᵀ * diagonal ![1,a.inv] := by
  have eq : ((normOneEquiv δ adj u)⁻¹).val = δ (star u.val) := by
    rw [← map_inv,normOneEquiv_apply]
    rfl
  rw [← eq]
  change (gramMatrix ![1,a⁻¹]).inv * _ * (gramMatrix ![1,a⁻¹]).val = _
  congr 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [gramMatrix]

def scaledRow (a : Pˣ) (X : Two P) (r : Fin 2) : Fin 2 → P :=
  ![X r 0,a.val * X r 1]

theorem pair_action (a : Pˣ) (u : unitary D) (X : Two P) (r : Fin 2) :
    (pairEquiv δ adj a u).val *ᵥ scaledRow a X r =
      scaledRow a (X * δ (star u.val)) r := by
  rw [pair_matrix,← mulVec_mulVec,← mulVec_mulVec]
  have cancel : diagonal ![(1:P),a.inv] *ᵥ scaledRow a X r = X r := by
    funext j
    fin_cases j <;> simp [scaledRow,mulVec_diagonal]
  rw [cancel]
  funext i
  fin_cases i <;> simp [mulVec,scaledRow,Matrix.mul_apply,dotProduct,
    Fin.sum_univ_two,mul_comm]

end
end ACSP.SplitUnitary
