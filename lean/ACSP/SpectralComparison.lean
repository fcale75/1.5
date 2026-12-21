import ACSP.SmoothCenter
import ACSP.TorusReciprocity
import ACSP.LevelLocalization

/-!
# The inputs from the spectral action at a split prime

The center acts naturally on smooth representations. The first
external comparison identifies its scalar on irreducible submodules
of principal series. The second is generic vanishing for the ordinary
first cohomology at finite level, identified with full principal
invariants. The parameter uses the local reciprocity map.
-/
namespace ACSP.Picard.Sim
open Filter
noncomputable section
variable {I W V k Z : Type} [Group W] [TopologicalSpace W] [Field k] [CommRing Z]
    [AddCommGroup V] [Module k V] {t : ℕ} [Fact t.Prime]
    {N : Subgroup W} {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}

structure SpectralComparison (Z : Type) [CommRing Z]
    (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V) (N : Subgroup W) (sm : Smooth ρ) where
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  parameter : ToralParameter k I t N
  θ : (Torus ℚ_[t] I →* kˣ) → Z →+* k
  principal : center.PrincipalSeries (upper ℚ_[t] I) diag (K t I) θ
  vanishing :
    letI : Module Z V := Module.compHom V (center.act ρ sm)
    ∀ χ : Torus ℚ_[t] I →* kˣ, IsLocallyConstant χ → RamifiedGeneric (fun _ => N) (parameter.characters χ) →
      ∃ᶠ n in atTop, Subsingleton (LocalizationAt (θ χ)
        (levelModule ρ (center.central sm (fun _ _ => rfl)) n))

theorem SpectralComparison.at_depth {sm : Smooth ρ}
    (c : SpectralComparison Z ρ N sm) (q : ℕ) :
    letI : Module Z V := Module.compHom V (c.center.act ρ sm)
    LevelSpectral ρ q N c.parameter.characters c.θ := by
  let _ : Module Z V := Module.compHom V (c.center.act ρ sm)
  exact {
    smooth := sm
    central := c.center.central sm (fun _ _ => rfl)
    induction := c.center.compatibility sm (fun _ _ => rfl) c.principal
    reciprocity := c.parameter.reciprocity q
    vanishing := c.vanishing }

end
end ACSP.Picard.Sim
