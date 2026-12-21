import ACSP.OrbitAwayChange
import ACSP.AdelicAwayTopology

/-! # Vanishing on the PEL levels implies vanishing on the matrix levels -/
namespace ACSP.Picard.Sim.Ball.DoubleCosets
open Singular LocalLevel CosetInduction Topology Filter LocalInertia Weil Generation ClassSet
noncomputable section
variable {I Γ R S D k : Type} [Group Γ] [Group R] [Group S] [TopologicalSpace D]
    [MulAction Γ D] [Field k] {t : ℕ} [Fact t.Prime] {q : ℕ} {a : GroupAt ℚ_[t] I}
    {δ : Γ →* R} {ε : Γ →* S} {τ : Γ →* GroupAt ℚ_[t] I} {U : Subgroup R}
local notation "G" => GroupAt ℚ_[t] I
local notation "P" q => LocalLevel.principal t I q
local notation "J" q:max a:max => LocalLevel.intersection q a
variable [TopologicalSpace R] [TopologicalSpace S] (e : S ≃ₜ* R)
    (diag : ∀ γ, e (ε γ) = δ γ)
local notation "B" => U.comap e.toMulEquiv.toMonoidHom
variable {V W : LocalLevel t I}
attribute [local instance] OrbitSpace.top

variable [IsTopologicalGroup R] [IsTopologicalGroup S] [ContinuousConstSMul Γ D]
    [Fintype I]

include diag in
theorem vanishingAtComplex.changeAway (P' : ∀ j, PrincipalLevelSpectrum t I k j)
    (van : vanishingAtComplex ε τ P' D) : vanishingAtComplex δ τ P' D := by
  obtain ⟨N,H⟩ := van
  let φ : R × (G) →* S × (G) :=
    e.symm.toMulEquiv.toMonoidHom.prodMap (MonoidHom.id _)
  have hφ : Continuous φ := e.symm.continuous.prodMap continuous_id
  refine ⟨OpenSubgroup.comap φ hφ N,?_⟩
  intro U cp j le
  let B' := OpenSubgroup.comap e.toMulEquiv.toMonoidHom e.continuous U
  have small : B'.toSubgroup.prod (fullLevel t I j) ≤ N.toSubgroup := by
    rintro ⟨s,g⟩ hs
    have H' : φ (e s,g) ∈ N := le (show (e s,g) ∈ U.toSubgroup.prod (fullLevel t I j) from hs)
    change (e.symm (e s),g) ∈ N at H'
    rwa [e.symm_apply_apply] at H'
  obtain ⟨X,L,h⟩ := H B' (e.toHomeomorph.isCompact_preimage.mpr cp) j small
  refine ⟨OrbitSpace.changeAway e diag X,fun a => OrbitSpace.changeAway e diag (L a),?_⟩
  intro η gen reg fin n hn spec
  exact (change_localized e diag X L U.isOpen n).mpr (h η gen reg fin n spec)

end
end ACSP.Picard.Sim.Ball.DoubleCosets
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

open Ball DoubleCosets Topology
attribute [local instance] hausdorff disconnected_space
variable (hc : IsInducing c.equiv)

def pelAwayHomeo (hc : IsInducing c.equiv) :
    pelAway c d t a ≃ₜ* awayGroup t (H) :=
  (pelTower (a := a) c d t hc).trans (awayEquiv t (H)).symm

theorem pelAwayHomeo_diag (g : GU (H)) :
    pelAwayHomeo (a := a) c d t hc (pelDiagonal c d t a g) = diagonalAway t (H) g := by
  change (awayEquiv t (H)).symm
    (pelTower c d t hc (pelDiagonal c d t a g)) = _
  rw [pelTower_diagonal]
  rfl

variable [Fact t.Prime] {I k : Type} [Fintype I] [Field k]

def pelAtLevels (hc : IsInducing c.equiv)
    (P' : ∀ j, PrincipalLevelSpectrum t I k j) (τ : I → E →+* ℚ_[t])
    (Y : Domain (GU (H))) : Prop :=
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  vanishingAtComplex (pelDiagonal c d t a) ((atSplit τ (fun _ => 1)).comp (GU (H)).subtype)
    P' Y.D

set_option maxHeartbeats 2200000 in
theorem pelAtLevels.complex (P' : ∀ j, PrincipalLevelSpectrum t I k j)
    (τ : I → E →+* ℚ_[t]) (Y : Domain (GU (H))) (van : pelAtLevels c d t hc P' τ Y) :
    complexAtLevels t (H) P' τ Y := by
  let _ : IsTopologicalGroup (pelAway c d t a) :=
    (pelTower (a := a) c d t hc).toHomeomorph.isInducing.isTopologicalGroup
      (pelTower c d t hc (a := a))
  let _ : IsTopologicalGroup (awayGroup t (H)) :=
    (awayEquiv t (H)).toHomeomorph.isInducing.isTopologicalGroup (awayEquiv t (H))
  exact vanishingAtComplex.changeAway (pelAwayHomeo c d t hc)
    (pelAwayHomeo_diag c d t hc (a := a)) P' van

end
end ACSP.Picard.Sim.Away.Quadratic
