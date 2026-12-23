import ACSP.HurwitzSimilarityAction

/-! # Right multiplication by a quaternion of scalar norm -/
namespace ACSP.Hermitian.QuaternionModel
noncomputable section
variable {I F D : Type*} [Fintype I] [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (d : I → Fˣ) (b : Dˣ)
    {s : Fˣ} (norm : b.val * star b.val = algebraMap F D s.val)

def rightScale (b : Dˣ) : (I → D) ≃ₗ[D] (I → D) where
  toFun x i := x i * b.val
  invFun x i := x i * b.inv
  left_inv x := by funext i; exact b.mul_inv_cancel_right _
  right_inv x := by funext i; exact b.inv_mul_cancel_right _
  map_add' x y := by funext i; exact add_mul _ _ _
  map_smul' c x := by funext i; exact mul_assoc _ _ _

include norm in
theorem right_similarity (x y : I → D) :
    (B.hermitian d).h (rightScale b x) (rightScale b y) =
      s.val • (B.hermitian d).h x y := by
  simp only [hermitian,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change x i * b.val * algebraMap F D (d i).val * star (y i * b.val) = _
  rw [star_mul,mul_assoc (x i) b.val,← (Algebra.commutes (d i).val b.val),
    ← mul_assoc,← mul_assoc (x i),mul_assoc _ b.val,norm,
    ← (Algebra.commutes s.val _),Algebra.smul_def,mul_assoc (algebraMap F D s.val)]

def scalarAction : (B.hermitian d).group ≃* (B.hermitian d).group :=
  (B.hermitian d).similarityAction (rightScale b) (B.right_similarity d b norm)

theorem scalar_act (g : (B.hermitian d).group) (x : I → D) :
    (B.scalarAction d b norm g).val (fun i => x i * b.val) =
      fun i => g.val x i * b.val :=
  (B.hermitian d).similarity_action (rightScale b) (B.right_similarity d b norm) g x

end
end ACSP.Hermitian.QuaternionModel
