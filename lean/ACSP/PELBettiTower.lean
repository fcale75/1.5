import ACSP.UniformizedVanishing
import ACSP.OddFiniteAdelic

/-! # One complex PEL tower for all auxiliary primes -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Geometric
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
open Local NegativeLines
local notation "S" => 𝔸ᶠ[ℚ]
local notation "A" => 𝔸ᶠ[F]
local notation "T" => 𝔸ᶠ[ℚ] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
local notation "U" => GL (Fin 3) (T)
variable (c : AdelicBase F) (d : Fin 3 → Fˣ)
variable (v : HeightOneSpectrum (𝓞 F))
local notation "i" => algebraMap F (v.adicCompletion F)
variable (t : ℕ)
local notation "H" => diagonalForm a d

open Ball DoubleCosets Topology Auxiliary
attribute [local instance] hausdorff disconnected_space
variable (hc : IsInducing c.equiv)

variable [Fact t.Prime] {I k : Type} [Fintype I] [Field k]

local notation "J" => F →ₐ[ℚ] ℚ_[t]
local notation "G" => groupOver ℚ_[t] a d
local notation "R" => pelAway c d t a
local notation "L" => GroupAt ℚ_[t] (J)
set_option maxHeartbeats 3600000


def pelTowerVanishing (hc : IsInducing c.equiv) (C : ParabolicCenter t (J) k)
    (st : SplitAt E t) (φ : (G) ≃ₜ* (L)) (T₀ : BettiTower (groupOver (S) a d)) : Prop :=
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  let _ : IsTopologicalGroup (groupOver (S) a d) :=
    (pelAdelicSplit c d t st φ).toHomeomorph.isInducing.isTopologicalGroup
      (pelAdelicSplit c d t st φ)
  T₀.vanishing (pelAdelicSplit c d t st φ) C

theorem pelTowerVanishing.spectral (C : ParabolicCenter t (J) k)
    (st : SplitAt E t) (τ : (J) → E →+* ℚ_[t]) (Y : Domain (GU (H)))
    (φ : (G) ≃ₜ* (L)) (hφ : IntegralSplitting d st τ φ)
    {T₀ : BettiTower (groupOver (S) a d)} (u : Uniformizes T₀ (pelRational d a) Y.D)
    (van : pelTowerVanishing c d t hc C st φ T₀) :
    pelAdelicSpectral c d t hc C st τ Y φ hφ := by
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  let _ : IsTopologicalGroup (groupOver (S) a d) :=
    (pelAdelicSplit c d t st φ).toHomeomorph.isInducing.isTopologicalGroup
      (pelAdelicSplit c d t st φ)
  exact Uniformizes.to_spectral (pelAdelicSplit c d t st φ)
    (pelAdelic_rational c d t st τ φ hφ) C u van

end
end ACSP.Picard.Sim.Away.Quadratic
