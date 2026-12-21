import ACSP.PlaneLengths
import ACSP.PlaneMultipliers

/-! # Conjugating equal-length blocks by an isometry

Use the difference when its length has the desired sign. Otherwise
use the sum, and compose with an isometry changing the sign. -/
namespace ACSP.Hermitian.QuaternionModel.PlaneClifford
open Matrix NumberField QuadraticForms
open scoped Matrix
noncomputable section
variable {F D : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) {k : F}
local notation "ι" => algebraMap F D

def Conjugate (k : F) (U V : Mat D) : Prop :=
  ∃ g : (Mat D)ˣ, Mult k 1 g.val ∧ g.val * U = V * g.val

theorem compose_negative {U V : Mat D} (a : Conjugate k U (-U)) (b : Conjugate k U (-V)) :
    Conjugate k U V := by
  obtain ⟨g,hg,eg⟩ := a
  obtain ⟨h,hh,eh⟩ := b
  refine ⟨h*g,by simpa using hh.mul hg,?_⟩
  rw [Units.val_mul,mul_assoc,eg,← mul_assoc,mul_neg,eh]
  simp only [neg_mul,neg_neg,mul_assoc]

variable [NumberField F] (hd : B.definite) (nk : k ≠ 0) (σ : F →+* ℝ)
    (pos : ∀ τ : F →+* ℝ, τ ≠ σ → 0 < τ k)

include hd nk σ pos in
theorem correct_multiplier (x : Dˣ) (c : F × D) (V : Mat D)
    (p : 0 < σ (Q B k c / k))
    (h : H k c * block k 0 x.val = -(V * H k c)) :
    Conjugate k (block k 0 x.val) V := by
  have n : Q B k c ≠ 0 := fun eq => p.ne' (by rw [eq,zero_div,map_zero])
  obtain ⟨z,q,anti⟩ := perpendicular_block B hd x nk n (positive_ratio B hd σ pos c p)
  obtain ⟨m,g,e⟩ := ratio B q.symm (q.symm ▸ n : Q B k z ≠ 0)
  refine ⟨g,e.symm ▸ m,?_⟩
  rw [e,smul_mul_assoc,mul_smul_comm,mul_assoc,anti,mul_neg,← mul_assoc,h,
    neg_mul,neg_neg,mul_assoc]

include hd nk σ pos in
theorem equal_length (x : Dˣ) (v : F × D) (eq : Q B k v = Q B k (0,x.val)) :
    Conjugate k (block k 0 x.val) (H k v) := by
  let w : F × D := (0,x.val)
  have sq : H k v * H k v = H k w * H k w := by
    rw [show H k v * H k v = Q B k v • (1 : Mat D) from square B k _ _,eq]
    exact (square B k 0 x.val).symm
  change Q B k v = Q B k w at eq
  change Conjugate k (H k w) (H k v)
  have pw : 0 < σ (Q B k w / k) := by
    rw [show Q B k w = _ from off_length B k x.val,mul_div_cancel_left₀ _ nk]
    exact B.positive_norm hd x σ
  by_cases p : 0 < σ (Q B k (v-w) / k)
  · apply correct_multiplier B hd nk σ pos x (v-w) _ p
    change H k (v-w) * H k w = -(H k v * H k (v-w))
    rw [sub_block,sub_mul,mul_sub,sq,neg_sub]
  have pp : 0 < σ (Q B k (v+w) / k) := by
    have e : Q B k (v+w) / k + Q B k (v-w) / k = 4 * (Q B k w / k) := by
      rw [← add_div,parallelogram,eq]
      ring
    have h := congrArg σ e
    rw [map_add,map_mul,map_ofNat] at h
    linarith
  apply compose_negative
  · apply correct_multiplier B hd nk σ pos x w _ pw
    rw [neg_mul,neg_neg]
  apply correct_multiplier B hd nk σ pos x (v+w) _ pp
  change H k (v+w) * H k w = -(-H k v * H k (v+w))
  rw [add_block,neg_mul,neg_neg,add_mul,mul_add,sq,add_comm]


end
end ACSP.Hermitian.QuaternionModel.PlaneClifford
