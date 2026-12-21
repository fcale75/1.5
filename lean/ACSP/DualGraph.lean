import ACSP.PairGram

/-!
# The second factor is the contragredient

With Gram matrix G the second projection of an isometry is
G⁻¹ X⁻ᵀ G. Changing coordinates by G on the second factor puts
the two actions in the usual coordinates of the Siegel Levi.
-/
namespace ACSP.SplitUnitary
open Matrix
open scoped Matrix
noncomputable section
variable {I P : Type*} [DecidableEq I] [Fintype I] [Field P] (G : GL I P)

def dual (X : SpecialLinearGroup I P) : SpecialLinearGroup I P :=
  ⟨G.inv * (X⁻¹).valᵀ * G.val,by
    rw [det_mul,det_mul,det_transpose,(X⁻¹).property,mul_one,← det_mul,G.inv_val,det_one]⟩

theorem dual_eq (X : SpecialLinearGroup I P) :
    G.val * (dual G X).val = (X⁻¹).valᵀ * G.val := by
  change G.val * (G.inv * (X⁻¹).valᵀ * G.val) = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,G.val_inv,one_mul]

theorem dual_iff (X Y : SpecialLinearGroup I P) :
    X.valᵀ * G.val * Y.val = G.val ↔ Y = dual G X := by
  constructor
  · intro h
    apply Subtype.ext
    have e : (X⁻¹).valᵀ * X.valᵀ = 1 := by
      rw [← transpose_mul,← SpecialLinearGroup.coe_mul,mul_inv_cancel,
        SpecialLinearGroup.coe_one,transpose_one]
    change Y.val = G.inv * (X⁻¹).valᵀ * G.val
    conv_rhs => rhs; rw [← h]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (X⁻¹).valᵀ,← Matrix.mul_assoc (X⁻¹).valᵀ,
      e,one_mul,← Matrix.mul_assoc,G.inv_val,one_mul]
  rintro rfl
  rw [Matrix.mul_assoc,dual_eq,← Matrix.mul_assoc,← transpose_mul,← SpecialLinearGroup.coe_mul,
    inv_mul_cancel,SpecialLinearGroup.coe_one,transpose_one,one_mul]

def graph : SpecialLinearGroup I P →* SpecialLinearGroup I (P × P) where
  toFun X := join X (dual G X)
  map_one' := by
    apply projections
    · rw [left_join,map_one]
    rw [right_join,map_one]
    exact ((dual_iff G 1 1).mp (by simp)).symm
  map_mul' X Y := by
    apply projections
    · rw [left_join,map_mul,left_join,left_join]
    rw [right_join,map_mul,right_join,right_join]
    symm
    apply (dual_iff G _ _).mp
    rw [SpecialLinearGroup.coe_mul,transpose_mul,SpecialLinearGroup.coe_mul,
      Matrix.mul_assoc _ X.valᵀ,Matrix.mul_assoc,← Matrix.mul_assoc (X.valᵀ * G.val),
      (dual_iff G X _).mpr rfl,← Matrix.mul_assoc,(dual_iff G Y _).mpr rfl]

theorem left_graph (X : SpecialLinearGroup I P) : left (graph G X) = X := rfl
theorem right_graph (X : SpecialLinearGroup I P) : right (graph G X) = dual G X := rfl

theorem graph_iff (M : SpecialLinearGroup I (P × P)) :
    M.valᵀ * pair G.val G.valᵀ * (bar P).mapMatrix M.val = pair G.val G.valᵀ ↔
      M = graph G (left M) := by
  rw [pair_gram,dual_iff]
  exact ⟨fun h => projections rfl h,fun h => congrArg right h⟩

end
end ACSP.SplitUnitary
