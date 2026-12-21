import ACSP.GaussConductor

/-! # Fourier transformation between two multiplicative shells -/
namespace ACSP.OddDivision
open ClassSet Picard IsUltrametricDist Metric
noncomputable section
variable {D : Type} [NormedDivisionRing D] {δ : ℝ}

open Weil
variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]
    {τ : Dˣ →* E ≃ₗ[k] E}

variable {χ : D →+ Additive kˣ} {y z : Dˣ}

/-- The finite Fourier sum with the additive volume of one ball omitted. -/
def shellTransform (χ : D →+ Additive kˣ) (S : UnitReps D δ)
    (b : Dˣ) (f : S.I → k) (y : Dˣ) : k :=
  ∑ i, f i * (χ (y * (S.rep i * b)).val).toMul.val

def directSum (τ : Dˣ →* E ≃ₗ[k] E) (S : UnitReps D δ)
    (b : Dˣ) (f : S.I → k) (x : E) : E :=
  ∑ i, f i • τ (S.rep i * b)⁻¹ x

def dualSum {ε : ℝ} (χ : D →+ Additive kˣ) (τ : Dˣ →* E ≃ₗ[k] E)
    (S : UnitReps D δ) (T : UnitReps D ε)
    (b y : Dˣ) (f : S.I → k) (x : E) : E :=
  ∑ j, shellTransform χ S b f (T.rep j * y) • τ (T.rep j * y) x

theorem dualSum_expand {ε : ℝ} (S : UnitReps D δ) (T : UnitReps D ε)
    (b y : Dˣ) (f : S.I → k) (x : E) :
    dualSum χ τ S T b y f x =
      ∑ i, f i • shellSum χ τ T (y * (S.rep i * b)) (τ (S.rep i * b)⁻¹ x) := by
  simp only [dualSum,shellTransform,Finset.sum_smul,shellSum_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← mul_assoc (T.rep j),← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_right,mul_smul]

theorem dualSum_of_scalar {ε : ℝ} (S : UnitReps D δ) (T : UnitReps D ε)
    (b y : Dˣ) (f : S.I → k) (x : E) {c : k}
    (sc : ∀ i t, shellSum χ τ T (y * (S.rep i * b)) t = c • t) :
    dualSum χ τ S T b y f x = c • directSum τ S b f x := by
  rw [dualSum_expand,directSum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [sc,smul_comm]

end
end ACSP.OddDivision
