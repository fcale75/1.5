import ACSP.TurnClifford

/-! # Choosing a perpendicular block with the required multiplier -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {k : F}
local notation "ι" => algebraMap F D

theorem add_block (k : F) (v w : F × D) : H k (v+w) = H k v + H k w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H,block,mul_add,add_comm]

theorem neg_block (k : F) (v : F × D) : H k (-v) = -H k v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H,block]

theorem sub_block (k : F) (v w : F × D) : H k (v-w) = H k v - H k w := by
  rw [sub_eq_add_neg,add_block,neg_block,sub_eq_add_neg]

theorem parallelogram (v w : F × D) : Q B k (v+w) + Q B k (v-w) =
    2 * Q B k v + 2 * Q B k w := by
  have sq (a : F × D) : H k a * H k a = Q B k a • (1 : Mat D) := square B k _ _
  apply smul_left_injective F (one_ne_zero : (1 : Mat D) ≠ 0)
  dsimp only
  rw [add_smul,← sq,← sq,add_block,sub_block,two_mul,two_mul,add_smul,
    add_smul,add_smul,← sq,← sq]
  noncomm_ring

theorem off_length (k : F) (x : D) : Q B k (0,x) = k * B.nrd x := by simp [Q,length]

variable [NumberField F]

theorem perpendicular_block (hd : B.definite) (x : Dˣ) (nk : k ≠ 0)
    {t : F} (nt : t ≠ 0) (pt : Positive (t/k)) :
    ∃ z : F × D, Q B k z = t ∧ H k z * block k 0 x.val = -(block k 0 x.val * H k z) := by
  have n := B.nrd_ne_zero x
  have nk' := mul_ne_zero nk n
  have positive : Positive (t/(k*B.nrd x.val)) := by
    rw [← div_div]
    intro τ
    rw [map_div₀]
    exact div_pos (pt τ) (B.positive_norm hd x τ)
  obtain ⟨s,p,hp,h⟩ := perpendicular_length B hd nk' (div_ne_zero nt nk') positive
  rw [mul_div_cancel₀ _ nk'] at h
  refine ⟨(s,x.val*p),?_,?_⟩
  · simp only [Q,length,B.nrd_mul,← mul_assoc]
    exact h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H,block,Matrix.mul_apply,Fin.sum_univ_two,star_mul,hp,mul_assoc]
  · rw [Algebra.commutes s,mul_assoc]
  · exact Algebra.commutes _ _
  · have a : star x.val * (ι k * x.val) = ι (k * B.nrd x.val) := by
      rw [← mul_assoc,← Algebra.commutes k (star x.val),mul_assoc,
        ← (B.comm x.val).eq,← B.nrd_scalar,map_mul]
    rw [← mul_assoc (ι k),← mul_assoc (star x.val) (ι k * x.val),a,Algebra.commutes]


theorem positive_ratio (hd : B.definite) (σ : F →+* ℝ)
    (pos : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ k) (v : F × D)
    (p : 0 < σ (Q B k v / k)) : Positive (Q B k v / k) := by
  intro τ
  by_cases e : τ = σ
  · exact e.symm ▸ p
  have nz := (map_ne_zero σ).mp p.ne'
  refine lt_of_le_of_ne ?_ ((map_ne_zero τ).mpr nz).symm
  rw [map_div₀]
  apply div_nonneg _ (pos τ e).le
  simp only [Q,length,map_add,map_pow,map_mul]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (pos τ e).le (B.nrd_nonneg hd _ _))


end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
