import ACSP.QuadraticAdeleTopology
import ACSP.AwayLabelChange
import ACSP.RegularVanishing

/-! # Compact open levels and their rational cosets away from t -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section

open Local
variable {F : Type} [Field F] [NumberField F] {a : F}
local notation "E" => QuadraticAlgebra F a 0
local notation "A" => 𝔸ᶠ[F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "P" => HeightOneSpectrum (𝓞 ℚ)
local notation "α" => algebraMap F 𝔸ᶠ[F] a
local notation "D" => QuadraticAlgebra 𝔸ᶠ[F] (algebraMap F 𝔸ᶠ[F] a) 0
variable (v : HeightOneSpectrum (𝓞 F))
local notation "L" => v.adicCompletion F
local notation "i" => algebraMap F (v.adicCompletion F)
local notation "Q" => QuadraticAlgebra (v.adicCompletion F) (algebraMap F (v.adicCompletion F) a) 0
variable [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local instance : NumberField E := NumberField.of_module_finite F E
variable (t : ℕ) (H : Mat (QuadraticAlgebra F a 0))
open Ball
attribute [local instance] hausdorff disconnected_space
local notation "G" => awayGroup t H
local notation "M" => full t H
local notation "e" => awayEquiv t H

def pullLevel (U : OpenSubgroup (M).T) : OpenSubgroup (G) :=
  U.comap (e).toMulEquiv.toMonoidHom (e).continuous

def pushLevel (U : OpenSubgroup (G)) : OpenSubgroup (M).T :=
  U.comap (e).symm.toMulEquiv.toMonoidHom (e).symm.continuous

theorem pullLevel_le {U : OpenSubgroup (M).T} {W : OpenSubgroup (G)}
    (h : U ≤ pushLevel t H W) : pullLevel t H U ≤ W := by
  intro x hx
  have u : (e).symm (e x) ∈ W := h (show e x ∈ U from hx)
  rwa [ContinuousMulEquiv.symm_apply_apply] at u

theorem pullLevel_compact {U : OpenSubgroup (M).T} (h : U ≤ (M).base) :
    IsCompact (pullLevel t H U : Set (G)) := by
  apply (e).toHomeomorph.isCompact_preimage.mpr
  exact (M).compact_base.of_isClosed_subset U.isClosed h

def cosets (U : OpenSubgroup (M).T) :
    ((G) ⧸ (pullLevel t H U).toSubgroup) ≃ ((M).T ⧸ U.toSubgroup) :=
  Quotient.congr (e).toMulEquiv.toEquiv (by
    intro x y
    rw [QuotientGroup.leftRel_apply,QuotientGroup.leftRel_apply]
    change e (x⁻¹ * y) ∈ U ↔ (e x)⁻¹ * e y ∈ U
    rw [map_mul,map_inv])

theorem cosets_action (U : OpenSubgroup (M).T) :
    let _ : MulAction (GU H) ((G) ⧸ (pullLevel t H U).toSubgroup) :=
      Cosets.left (diagonalAway t H) (pullLevel t H U).toSubgroup
    let _ : MulAction (GU H) ((M).T ⧸ U.toSubgroup) := Cosets.left (M).diag U.toSubgroup
    ∀ (g : GU H) x, cosets t H U (g • x) = g • cosets t H U x := by
  intro _ _ g x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk (e (diagonalAway t H g * y)) : (M).T ⧸ U.toSubgroup) =
    QuotientGroup.mk ((M).diag g * e y)
  rw [map_mul,away_diagonal]

end
end ACSP.Picard.Sim.Away.Quadratic
