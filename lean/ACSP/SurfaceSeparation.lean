import ACSP.SeparationComparison
import ACSP.SeparationFromHecke
import ACSP.FiniteSurfaceLocalization

/-! # The finite relation test on the polarized quotient

Change the labels away from the split prime and inject the cocycles
into ordinary singular cohomology. Both maps respect translations.
-/
namespace ACSP.Picard.Sim.Cosets
open Ball
noncomputable section
variable {I T B k : Type} [Group T] [Group B] [Field k] {t : ℕ} [Fact t.Prime]
    [Fintype I] {Γ : Subgroup B} (δ : Γ →* T) (r : B →* GroupAt ℚ_[t] I)
    (U : Subgroup T) (Y : Domain Γ)

theorem of_principal (tk : (t:k) ≠ 0)
    (h :
      let _ : MulAction Γ (T ⧸ U) := left δ U
      ProperlyDiscontinuousSMul Γ (Copies (r.comp Γ.subtype) (T ⧸ U) Y.D 0) ∧
      PrincipalExclusion (Copies.cohomology (r.comp Γ.subtype) (T ⧸ U) Y.D k).rep) :
    Nonempty (SpectralInput δ r U k) := by
  let _ : MulAction Γ (T ⧸ U) := left δ U
  obtain ⟨proper,excl⟩ := h
  refine ⟨{ spectral := ?_ }⟩
  intro free action model
  let _ : ∀ q, ProperlyDiscontinuousSMul Γ (Copies (r.comp Γ.subtype) (T ⧸ U) Y.D q) :=
    fun q => Copies.proper q
  let _ : ∀ q, IsCancelSMul Γ (Copies (r.comp Γ.subtype) (T ⧸ U) Y.D q) :=
    fun q => free.cancel q (by infer_instance)
  let M := tower (r.comp Γ.subtype) (T ⧸ U) k
  obtain ⟨f,inj,comm⟩ := (Copies.levels (D := Y.D)).comparison M tk
  intro Z _ _ σ sm
  exact PrincipalExclusion.restrict excl f inj comm σ sm

end
end ACSP.Picard.Sim.Cosets

namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear Ball
open scoped Matrix NumberField.AdeleRing
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space
variable (t : ℕ) [Fact t.Prime] (H : Mat (QuadraticAlgebra F a 0))
local notation "G" => awayGroup t H
local notation "M" => full t H
local notation "δ" => diagonalAway t H


variable [Fintype I] [Field k]

def separated (k : Type) [Field k] (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ W : OpenSubgroup (G), ∀ U : OpenSubgroup (G), U ≤ W → IsCompact (U : Set (G)) →
    let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
    (Copies.cohomology ((atSplit τ (fun _ => 1)).comp (GU H).subtype)
      ((G) ⧸ U.toSubgroup) Y.D k).separatesDistinct

theorem separated_of_localized [Nonempty I] {τ : I → E →+* ℚ_[t]} {Y : Domain (GU H)}
    (tk : (t:k) ≠ 0) (P : SpectralData t I k) (h : finiteLocalized t H P τ Y) :
    separated t H k τ Y := by
  obtain ⟨W,hW⟩ := h
  refine ⟨W,?_⟩
  intro U le cp
  let _ : MulAction (GU H) ((G) ⧸ U.toSubgroup) := Cosets.left δ U.toSubgroup
  exact PullSystem.distinct_of_hecke _ P tk (hW U le cp)

set_option maxHeartbeats 1800000 in
theorem spectral_of_separated {A : GL (Fin 3) E} {τ : I → E →+* ℚ_[t]}
    (Y : Domain (GU A.val)) (bounds : MatrixBounds A.val Y.D) (cov : Covers τ)
    (tk : (t:k) ≠ 0) (h : separated t A.val k τ Y) : (full t A.val).spectral k τ := by
  obtain ⟨W,hW⟩ := h
  let D := full t A.val
  let V := pushLevel t A.val W
  refine ⟨V,?_⟩
  intro U hu
  let _ : MulAction (GU A.val) (D.T ⧸ U.toSubgroup) := Cosets.left D.diag U.toSubgroup
  let _ : MulAction (GU A.val) ((awayGroup t A.val) ⧸ (pullLevel t A.val U).toSubgroup) :=
    Cosets.left (diagonalAway t A.val) (pullLevel t A.val U).toSubgroup
  apply Cosets.of_principal D.diag (atSplit τ (fun _ => 1)) U.toSubgroup Y tk
  constructor
  · have cp : IsCompact (U : Set D.T) :=
      (D.small_compact V).of_isClosed_subset U.isClosed hu
    exact (D.small_integral V).proper_of_bounds (H := A) cov bounds cp (D.base ⊓ V).isOpen
  have sep := hW (pullLevel t A.val U) (pullLevel_le t A.val (hu.trans inf_le_right))
    (pullLevel_compact t A.val (hu.trans inf_le_left))
  obtain ⟨f,inj,comm⟩ := changeAway_limit ((atSplit τ (fun _ => 1)).comp (GU A.val).subtype)
    Y (cosets t A.val U) (cosets_action t A.val U) k
  intro Z _ _ σ sm
  exact PrincipalExclusion.restrict (PullSystem.principal_exclusion _ sep) f inj comm σ sm

end
end ACSP.Picard.Sim.Away.Quadratic
