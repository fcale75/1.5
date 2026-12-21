import ACSP.QuadraticAdeleCosets
import ACSP.QuadraticRestrictedGroup

/-! # Transporting localized vanishing from the quadratic adelic tower -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section

open Local
variable {F : Type} [Field F] [NumberField F] {a : F}
local notation "E" => QuadraticAlgebra F a 0
local notation "A" => 𝔸ᶠ[F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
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
variable {I k : Type} [Fintype I] [Field k] [Fact t.Prime]

def localized (P : SpectralData t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ δ : GU H →* (G), IsDiagonal t H δ ∧
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    P.vanishes (Copies.cohomology
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) ((G) ⧸ U.toSubgroup) Y.D k)

theorem vanishing_of_localized [Nonempty I] {P : SpectralData t I k}
    {τ : I → E →+* ℚ_[t]} {Y : Domain (GU H)} (h : localized t H P τ Y) :
    (M).vanishing k τ Y := by
  obtain ⟨δ,hd,W,hW⟩ := h
  rw [(diagonal_iff t H δ).mp hd] at hW
  refine ⟨pushLevel t H W,?_⟩
  intro U hu
  let _ : MulAction (GU H) ((M).T ⧸ U.toSubgroup) := Cosets.left (M).diag U.toSubgroup
  let _ : MulAction (GU H) ((G) ⧸ (pullLevel t H U).toSubgroup) :=
    Cosets.left (diagonalAway t H) (pullLevel t H U).toSubgroup
  have h := hW (pullLevel t H U) (pullLevel_le t H (hu.trans inf_le_right))
    (pullLevel_compact t H (hu.trans inf_le_left))
  obtain ⟨f,inj,comm⟩ := changeAway_limit ((atSplit τ (fun _ => 1)).comp (GU H).subtype)
    Y (cosets t H U) (cosets_action t H U) k
  exact ⟨(P.split h).restrict f inj comm⟩

end
end ACSP.Picard.Sim.Away.Quadratic
