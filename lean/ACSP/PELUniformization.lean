import ACSP.PELBettiTower

/-! # Separating uniformization from the vanishing theorem -/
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

def PELUniformization (T : BettiTower (G)) : Prop :=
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
    ∀ [ContractibleSpace Y.D], Nonempty (Uniformizes T (pelRational d a) Y.D)

def PELBettiVanishing (centres : PELSpectrum F) (T : BettiTower (G)) : Prop :=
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
    Sim.Covers τ →
    ∀ (φ : Sim.Geometric.groupOver ℚ_[t] a d ≃ₜ* Sim.GroupAt ℚ_[t] (F →ₐ[ℚ] ℚ_[t])),
    Sim.Geometric.IntegralSplitting d st τ φ →
    pelTowerVanishing naturalAdelicBase d t naturalAdelicBase_inducing
      (centres ℓ t large ne) st φ T

variable {a σ c} {centres : PELSpectrum F}

set_option maxHeartbeats 3600000 in
omit [IsTotallyReal F] in
theorem PELUniformization.surface {T : BettiTower (Sim.Geometric.groupOver 𝔸ᶠ[ℚ] a ![c,1,1])}
    (u : PELUniformization a σ c T)
    (h : PELBettiVanishing a σ c centres T) :
    PELFiniteSurface a σ c centres := by
  intro ha cm neg pos other pol pel red simple L hod dim Y hY ctr ℓ hl
  obtain ⟨chart⟩ := u ha cm neg pos other pol pel red simple L hod dim Y hY
  obtain ⟨b,van⟩ := h ha cm neg pos other pol pel red simple L hod dim ℓ
  refine ⟨b,?_⟩
  intro t ht gt large ne st τ ex cov φ hφ
  exact pelTowerVanishing.spectral naturalAdelicBase _ t naturalAdelicBase_inducing
    (centres ℓ t large ne) st τ Y φ hφ chart (van t gt large ne st τ ex cov φ hφ)

end
end ACSP.Picard
