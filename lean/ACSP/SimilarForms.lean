import ACSP.RationalSimilitudes

/-!
# The rational group attached to a similar Hermitian form

If the change of basis has columns A and pulls H' back to c H,
conjugation by A identifies the two groups with their multipliers.
-/
namespace ACSP.Picard.Sim
open Matrix Shear
open scoped Matrix
noncomputable section

variable {E : Type} [Field E] [StarRing E]
    {H H' : Mat E} (A : GL (Fin 3) E)

def pullForm (A : GL (Fin 3) E) (H : Mat E) : Mat E :=
  A.valᵀ * H * (starRingEnd E).mapMatrix A.val

theorem pull_mul (B : GL (Fin 3) E) (H : Mat E) :
    pullForm B (pullForm A H) = pullForm (A*B) H := by
  simp only [pullForm,Units.val_mul,transpose_mul,map_mul,Matrix.mul_assoc]

theorem pull_smul (c : E) (H : Mat E) :
    pullForm A (c • H) = c • pullForm A H := by
  rw [pullForm,pullForm,Matrix.mul_smul,Matrix.smul_mul]

theorem pull_injective : Function.Injective (pullForm A) := by
  intro H J eq
  have h := congrArg (pullForm A⁻¹) eq
  rw [pull_mul,pull_mul,mul_inv_cancel] at h
  simpa [pullForm] using h

variable [Algebra ℚ E] {c : E}
    (nc : c ≠ 0) (eq : pullForm A H' = c • H)

include nc eq in
theorem gu_conjugate (x : Pairs E) :
    MulAut.conj ((1,A) : Pairs E) x ∈ GU H' ↔ x ∈ GU H := by
  let m := algebraMap ℚ E x.1.val
  have comp : (MulAut.conj ((1,A) : Pairs E) x).2 * A = A * x.2 := by
    change A * x.2 * A⁻¹ * A = A * x.2
    rw [inv_mul_cancel_right]
  have scalar : (MulAut.conj ((1,A) : Pairs E) x).1 = x.1 := by simp
  change pullForm _ H' = (algebraMap ℚ E _ ) • H' ↔ pullForm x.2 H = m • H
  rw [scalar,← (pull_injective A).eq_iff,pull_mul,comp,← pull_mul,eq,
    pull_smul,pull_smul,eq,smul_comm (algebraMap ℚ E x.1.val) c]
  exact (smul_right_injective _ nc).eq_iff

def guEquiv (nc : c ≠ 0) (eq : pullForm A H' = c • H) : GU H ≃* GU H' :=
  ((MulAut.conj ((1,A) : Pairs E)).subgroupMap (GU H)).trans
    (MulEquiv.subgroupCongr (by
      ext x
      obtain ⟨x,rfl⟩ := (MulAut.conj ((1,A) : Pairs E)).surjective x
      rw [gu_conjugate A nc eq]
      refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
      rintro ⟨y,hy,h⟩
      rwa [← (MulAut.conj ((1,A) : Pairs E)).injective h]))

theorem guEquiv_val (x : GU H) :
    (guEquiv A nc eq x).val = MulAut.conj ((1,A) : Pairs E) x.val := rfl

end
end ACSP.Picard.Sim
