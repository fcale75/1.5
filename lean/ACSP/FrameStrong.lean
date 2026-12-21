import ACSP.UnitarySupport
import ACSP.RationalQuaternionNorm
import ACSP.RationalFrames
import ACSP.PlaneSurfaces

/-!
# Approximation for every unitary frame of signature (2,1)

Over the rationals the form has a rational isotropic line. Otherwise
a second real embedding supplies the nonsquare for the rotations.
-/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [IsTotallyReal F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {σ : F →+* ℝ} {a : F}

theorem frame_approximation (hd : B.definite) (sig : Signature (B.hermitian d) σ (basis D 0) a) :
    ((factors B d).actions (standard B d)).FrameApproximation := by
  intro z p hp x
  by_cases second : ∃ τ : F →+* ℝ, τ ≠ σ
  · obtain ⟨τ,diff⟩ := second
    exact Pair.second_place B z x diff sig
  push Not at second
  have : Subsingleton (F →+* ℝ) := ⟨fun τ ν => (second τ).trans (second ν).symm⟩
  exact WittFrame.from_norms z (normForms_of_one_place σ (hd σ).1) sig
    (factors B d) (standard B d) x

end
end ACSP.Arithmetic.FiniteIsometries
