import ACSP.DecomposePELTopology

/-! # Spectral vanishing on the full finite adelic group -/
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

def pelAdelicSplit (st : SplitAt E t) (φ : (G) ≃ₜ* (L)) :
    groupOver (S) a d ≃ₜ* ((R) × (L)) :=
  (decomposePELTop t c d st).trans (pelProduct c d t φ)

theorem pelAdelic_rational (st : SplitAt E t) (τ : (J) → E →+* ℚ_[t])
    (φ : groupOver ℚ_[t] a d ≃ₜ* GroupAt ℚ_[t] (J)) (hφ : IntegralSplitting d st τ φ)
    (x : GU (H)) :
    pelAdelicSplit c d t st φ (pelRational d a x) =
      ((pelDiagonal c d t a).prod ((atSplit τ (fun _ => 1)).comp (GU (H)).subtype)) x := by
  change pelProduct c d t φ (decomposePELTop t c d st (pelRational d a x)) = _
  rw [decomposePEL_rational]
  exact pelProduct_rational c d t st τ φ hφ x

def pelAdelicSpectral (hc : IsInducing c.equiv) (C : ParabolicCenter t (J) k)
    (st : SplitAt E t) (τ : (J) → E →+* ℚ_[t]) (Y : Domain (GU (H)))
    (φ : groupOver ℚ_[t] a d ≃ₜ* GroupAt ℚ_[t] (J)) (hφ : IntegralSplitting d st τ φ) : Prop :=
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  spectralAdelic (pelAdelicSplit c d t st φ) C (pelAdelic_rational c d t st τ φ hφ) Y.D

theorem pelAdelicSpectral.split (C : ParabolicCenter t (J) k)
    (st : SplitAt E t) (τ : (J) → E →+* ℚ_[t]) (Y : Domain (GU (H)))
    (φ : groupOver ℚ_[t] a d ≃ₜ* GroupAt ℚ_[t] (J)) (hφ : IntegralSplitting d st τ φ)
    (van : pelAdelicSpectral c d t hc C st τ Y φ hφ) :
    pelSpectral c d t hc C τ Y := by
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  exact spectralAdelic.split (pelAdelicSplit c d t st φ) (pelAdelic_rational c d t st τ φ hφ) C van

end
end ACSP.Picard.Sim.Away.Quadratic

