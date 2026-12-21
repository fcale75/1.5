import ACSP.SpectralConjugation

/-!
# Generic vanishing on the tower

Vanishing after localization passes to the invariants at any level.
This version uses the statement for ordinary cohomology of the tower
in degree one, below the middle degree of a surface.
-/
namespace ACSP.Picard.Sim
open Filter
noncomputable section
variable {I W V k Z : Type} [Group W] [TopologicalSpace W] [Field k] [CommRing Z]
    [AddCommGroup V] [Module k V] {t : ℕ} [Fact t.Prime]
    {N : Subgroup W} {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V}

structure TowerVanishing (Z : Type) [CommRing Z]
    (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V) (N : Subgroup W) (sm : Smooth ρ) where
  center : SmoothCenter (GroupAt ℚ_[t] I) k Z
  parameter : ToralParameter k I t N
  θ : (Torus ℚ_[t] I →* kˣ) → Z →+* k
  principal : center.PrincipalSeries (upper ℚ_[t] I) diag (K t I) θ
  vanishing :
    letI : Module Z V := Module.compHom V (center.act ρ sm)
    ∀ χ : Torus ℚ_[t] I →* kˣ, IsLocallyConstant χ → RamifiedGeneric (fun _ => N) (parameter.characters χ) →
      Subsingleton (LocalizationAt (θ χ) V)

def TowerVanishing.at_levels {sm : Smooth ρ}
    (c : TowerVanishing Z ρ N sm) : SpectralComparison Z ρ N sm where
  center := c.center
  parameter := c.parameter
  θ := c.θ
  principal := c.principal
  vanishing := by
    let _ : Module Z V := Module.compHom V (c.center.act ρ sm)
    intro χ lc gen
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    let L := levelModule ρ (c.center.central sm (fun _ _ => rfl)) n
    exact localized_injection (c.θ χ) L.subtype L.subtype_injective (c.vanishing χ lc gen)

end
end ACSP.Picard.Sim
