import ACSP.CompletedQuaternion

/-! # Splitting the completed quaternion algebra by the chosen square root -/
namespace ACSP.Hermitian.QuaternionModel.Place
open NumberField IsDedekindDomain Auxiliary Topology Matrix Module SplitUnitary Sp
open scoped Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p])
local notation "Kv" => x.prime.adicCompletion F
local notation "ι" => algebraMap F (x.prime.adicCompletion F)

def changeField : B.completed x.prime ≃+* B.Local x.σ where
  toFun z := ⟨x.field z.re,x.field z.imI,x.field z.imJ,x.field z.imK⟩
  invFun z := ⟨x.field.symm z.re,x.field.symm z.imI,x.field.symm z.imJ,x.field.symm z.imK⟩
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [x.field_apply]

theorem change_star (z : B.completed x.prime) :
    x.changeField (star z) = star (x.changeField z) := by
  ext <;> simp [changeField]

def completedSplit : B.completed x.prime ≃+* Two ℚ_[p] :=
  x.changeField.trans x.δ.toRingEquiv

theorem completedSplit_apply (z : B.completed x.prime) :
    x.completedSplit z = x.matrixAt z := rfl

theorem completedSplit_rat (z : D) :
    x.completedSplit (B.toLocal ι z) = x.δ (B.toLocal x.σ z) := x.matrixAt_rational z

theorem completedSplit_adj (z : B.completed x.prime) :
    x.completedSplit (star z) = adjugate (x.completedSplit z) := by
  change x.δ (x.changeField (star z)) = adjugate (x.δ (x.changeField z))
  rw [x.change_star,x.adj]

theorem continuous_split : Continuous x.completedSplit := x.matrixAt_continuous

private theorem vector_forward {K : Type} [NontriviallyNormedField K] [CompleteSpace K] (a b : K) :
    Continuous (QuaternionAlgebra.linearEquivTuple a 0 b).symm :=
  (QuaternionAlgebra.linearEquivTuple a 0 b).symm.toContinuousLinearEquiv.continuous

theorem continuous_split_symm : Continuous x.completedSplit.symm := by
  let f := (B.localModel x.σ).vector.trans x.δ.toLinearEquiv
  have cf := f.symm.toContinuousLinearEquiv.continuous
  have h : Continuous (B.localModel ι).vector := vector_forward _ _
  have c : Continuous (fun y : Two ℚ_[p] => fun i => x.field.symm (f.symm y i)) :=
    continuous_pi fun i => x.field_symm_ct.comp ((continuous_apply i).comp cf)
  exact h.comp c

end
end ACSP.Hermitian.QuaternionModel.Place
