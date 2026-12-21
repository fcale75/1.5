import ACSP.RegularVanishing
import ACSP.PolarizedVanishing
import ACSP.GlobalPELLattice
import ACSP.PELGlobalDomain
import ACSP.QuadraticAdeleVanishing

/-! # The localized cohomology still needed for the unitary surface

The spectral action and principal series compatibility are local. Fix
them at the split prime, independently of the choice of diagonal form.
The vanishing assertion is pointwise in the form and the auxiliary
prime. Smallness of level away from the prime may depend on both.
One may use any realization of the full space of polarized complex
structures with the rational action by conjugation. The finite
cosets use adelic matrices with coefficients in the quadratic
algebra, with the rational embedding given place by place.
-/
namespace ACSP.Picard.Sim.Away
open NumberField Matrix Shear Topology Arithmetic Ball
noncomputable section
variable {F I k : Type} [Field F] [NumberField F] [Field k] {a : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + 0*r)] {t : ℕ} [Fact t.Prime] [Fintype I]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
attribute [local instance] hausdorff disconnected_space
variable {H : Mat (QuadraticAlgebra F a 0)} (M : Ambient t H)

def Ambient.localized (P : SpectralData t I k) (τ : I → E →+* ℚ_[t]) (Y : Domain (GU H)) : Prop :=
  ∃ V : OpenSubgroup M.T, ∀ U : OpenSubgroup M.T, U ≤ M.base ⊓ V →
    let _ : MulAction (GU H) (M.T ⧸ U.toSubgroup) := Cosets.left M.diag U.toSubgroup
    P.vanishes (Copies.cohomology
      ((atSplit τ (fun _ => 1)).comp (GU H).subtype) (M.T ⧸ U.toSubgroup) Y.D k)

theorem Ambient.vanishing_of_localized [Nonempty I] {P : SpectralData t I k}
    {τ : I → E →+* ℚ_[t]} {Y : Domain (GU H)} (v : M.localized P τ Y) : M.vanishing k τ Y := by
  obtain ⟨V,h⟩ := v
  refine ⟨V,?_⟩
  intro U hu
  let _ : MulAction (GU H) (M.T ⧸ U.toSubgroup) := Cosets.left M.diag U.toSubgroup
  exact regular_vanishing P (h U hu)

end
end ACSP.Picard.Sim.Away

namespace ACSP.Picard
open NumberField Auxiliary Matrix Hermitian.QuaternionModel QuasiSplit NegativeLines Sim.PEL
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (σ : F →+* ℝ)
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E

def SurfaceLocalization : Prop :=
  (∀ ν : F →+* ℝ, ν a < 0) → IsCMField E →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (t : ℕ) [Fact t.Prime], 3 < t → ℓ ≠ t → ∀ st : SplitAt E t,
    ∃ P : Sim.SpectralData t (F →ₐ[ℚ] ℚ_[t]) (AlgebraicClosure (ZMod ℓ)),
    ∀ (d : Fin 3 → Fˣ), σ (d 0).val < 0 →
    (∀ i, i ≠ 0 → 0 < σ (d i).val) →
    (∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val) →
    Polarized (diagonalForm a d) →
    Sim.Geometric.PELFunctor a d →
    Sim.Geometric.ReducedSimple a d →
    Sim.Geometric.SimpleOver a d (AlgebraicClosure ℚ) →
    1 < Module.finrank ℂ (Variations d (Module.finBasis ℚ F)) →
    ∀ (τ : (F →ₐ[ℚ] ℚ_[t]) → E →+* ℚ_[t]),
    (∀ i (x : F), τ i (algebraMap F E x) = i x) →
    Sim.Covers τ → Sim.Geometric.SplitFunctor d τ →
    Sim.Geometric.HasSelfDualBasis a d t →
    Sim.Geometric.GlobalIntegralModel d st →
    ∃ Y : Sim.Domain (Sim.GU (diagonalForm a d)), Realizes d Y ∧
      Sim.Away.Quadratic.localized t (diagonalForm a d) P τ Y

variable {a σ}

theorem SurfaceLocalization.surface (van : SurfaceLocalization a σ) : SurfaceVanishing a σ := by
  apply PolarizedVanishing.surface
  intro ha cm ℓ hl
  refine ⟨0,?_⟩
  intro t ht _ large ne st d neg pos other pol red simple dim τ ex cov split lattice φ ext hp R eq
  have hf := st.subfield (IsScalarTower.toAlgHom ℚ F E)
  have : Nonempty (F →ₐ[ℚ] ℚ_[t]) := Fintype.card_pos_iff.mp
    (by rw [hf.count]; exact Module.finrank_pos)
  obtain ⟨P,h⟩ := van ha cm ℓ t large ne st
  obtain ⟨Y,hY,v⟩ := h d neg pos other pol (Sim.Geometric.pel_functor d) red simple dim
    τ ex cov split lattice (Sim.Geometric.integral_model d st τ ex)
  obtain ⟨f,hf⟩ := Realizes.equivariant d hY
    (realizes_polarized ha d σ other φ ext hp eq)
  exact Sim.Away.Ambient.change_domain f hf (Sim.Away.Quadratic.vanishing_of_localized _ _ v)

end
end ACSP.Picard
