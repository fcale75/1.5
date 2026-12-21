import ACSP.AnalyticVanishing

/-! # Direct-limit vanishing for the rational PEL group implies finite-level vanishing -/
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


def pelAnalyticVanishing (hc : IsInducing c.equiv) (C : ParabolicCenter t (J) k)
    (st : SplitAt E t) (φ : (G) ≃ₜ* (L)) (Y : Domain (GU (H))) : Prop :=
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  let _ : IsTopologicalGroup (groupOver (S) a d) :=
    (pelAdelicSplit c d t st φ).toHomeomorph.isInducing.isTopologicalGroup
      (pelAdelicSplit c d t st φ)
  analyticVanishing (pelRational d a) Y.D (pelAdelicSplit c d t st φ) C

theorem pelAnalyticVanishing.correspondence (C : ParabolicCenter t (J) k)
    (st : SplitAt E t) (τ : (J) → E →+* ℚ_[t]) (Y : Domain (GU (H))) [ContractibleSpace Y.D]
    (φ : (G) ≃ₜ* (L)) (hφ : IntegralSplitting d st τ φ) (tk : (t:k) ≠ 0)
    (van : pelAnalyticVanishing c d t hc C st φ Y) :
    correspondenceAtLevels t (H) tk (fun j => PrincipalLevelSpectrum.of_parabolic j C) τ Y := by
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  let _ : IsTopologicalGroup (groupOver (S) a d) :=
    (pelAdelicSplit c d t st φ).toHomeomorph.isInducing.isTopologicalGroup
      (pelAdelicSplit c d t st φ)
  let _ : IsTopologicalGroup (awayGroup t (H)) :=
    (awayEquiv t (H)).toHomeomorph.isInducing.isTopologicalGroup (awayEquiv t (H))
  exact analyticVanishing.levels (pelAdelicSplit c d t st φ)
    (pelAdelic_rational c d t st τ φ hφ) (pelAwayHomeo c d t hc)
    (pelAwayHomeo_diag c d t hc (a := a)) C tk van

end
end ACSP.Picard.Sim.Away.Quadratic
