import ACSP.ArtinTowerVanishing
import ACSP.PELInfiniteSurface

/-! # Three distinct geometric inputs for the Picard surface

Use uniformization on complex points, Artin comparison for prime coefficients,
and generic vanishing on the geometric tower after extending scalars.
Compatibility between the spectral actions is a conclusion. -/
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
open scoped Sim.Geometric

open Sim.Away.Quadratic Topology

open scoped NumberField.AdeleRing
open Sim.Ball.DoubleCosets
variable (c : Fˣ)
local notation "G" => Sim.Geometric.groupOver 𝔸ᶠ[ℚ] a ![c,1,1]


def PELGeometricVanishing (centres : PELSpectrum F)
    (A : ∀ (ℓ : ℕ) [Fact ℓ.Prime], PrimeCohomology (G) ℓ) : Prop :=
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
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ b : ℕ,
    ∀ (t : ℕ) [Fact t.Prime], b < t → ∀ large : 3 < t, ∀ ne : ℓ ≠ t, ∀ st : SplitAt E t,
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    ∀ (φ : Sim.Geometric.groupOver ℚ_[t] a d ≃ₜ* Sim.GroupAt ℚ_[t] (F →ₐ[ℚ] ℚ_[t])),
    Sim.Geometric.IntegralSplitting d st τ φ →
    (A ℓ).vanishing (pelAdelicSplit naturalAdelicBase d t st φ) (centres ℓ t large ne)

def PELGeometricSurface (centres : PELSpectrum F) : Prop :=
  ∃ T : BettiTower (G), T.functorial ∧ PELUniformization a σ c T ∧
    ∃ A : ∀ (ℓ : ℕ) [Fact ℓ.Prime], PrimeCohomology (G) ℓ,
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (ArtinComparison T (A ℓ))) ∧
      PELGeometricVanishing a σ c centres A

variable {a σ c} {centres : PELSpectrum F}

set_option maxHeartbeats 3800000 in
omit [IsTotallyReal F] in
theorem PELGeometricSurface.infinite (s : PELGeometricSurface a σ c centres) :
    PELInfiniteSurface a σ c centres := by
  obtain ⟨T,law,u,A,cmp,h⟩ := s
  refine ⟨T,law,u,?_⟩
  intro ha cm neg pos other pol pel red simple L hod dim ℓ hl
  obtain ⟨b,van⟩ := h ha cm neg pos other pol pel red simple L hod dim ℓ
  obtain ⟨iso⟩ := cmp ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov split dual model φ hφ
  exact iso.betti_zero (pelAdelicSplit naturalAdelicBase _ t st φ)
    law (centres ℓ t large ne) (van t gt large ne st τ ex cov split dual model φ hφ)

end
end ACSP.Picard
