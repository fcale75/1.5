import ACSP.PicardSpectralH1
import ACSP.NormalizedSurfaceInput

/-! # Surface assumption using the spectral ideal on ordinary degree one -/
namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines
open scoped Matrix
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local notation "ι" => algebraMap F (QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E

open Sim.PEL


def SpectralH1Surface (c : Fˣ) : Prop :=
  let d : Fin 3 → Fˣ := ![c,1,1]
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    σ (d 0).val < 0 → (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.PELFunctor a d →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    ∀ L : RealStructures a d, HodgeConditions d L →
    Module.finrank ℂ (positiveTangent d L) = 2 →
    ∀ Y : Sim.Domain (Sim.GU (diagonalForm a d)), RealizesClass d L Y →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → 3 < t → ℓ ≠ t → ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    ∃ spec : Sim.ParabolicCenter t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)),
      Sim.Away.Quadratic.spectralAtLevels t (diagonalForm a d) spec τ Y ℓ


variable {a σ} {c : Fˣ}

omit [IsTotallyReal F] in
theorem SpectralH1Surface.ordinary (van : SpectralH1Surface a σ c) :
    OrdinarySurface a σ c := by
  intro ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ hl
  obtain ⟨b,hb⟩ := van ha cm neg pos other pol pel reduced simple L hd dim Y hY ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split self integral
  obtain ⟨P,h⟩ := hb t gt large ne st τ ex cov split self integral
  exact ⟨P,Sim.Away.Quadratic.ordinaryAtLevels.of_spectralH1 t _ P τ Y
    (distinct_coefficients ne) h⟩

end
end ACSP.Picard
