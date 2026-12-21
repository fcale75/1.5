import ACSP.DistinctQuotient
import ACSP.SpectralComparison

/-! # Exclusion on subrepresentations

The comparison with a component and a change of basis both give
equivariant injections. Only cyclic quotients of subrepresentations
need be tested. The same test works at every principal depth.
-/
namespace ACSP.Picard.Sim
variable {k I V V' : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] {t : ℕ} [Fact t.Prime]
    {ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V} {ρ' : GroupAt ℚ_[t] I →* V' ≃ₗ[k] V'}
local notation "G" => GroupAt ℚ_[t] I

def PrincipalExclusion (ρ : GroupAt ℚ_[t] I →* V ≃ₗ[k] V) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module k X] (σ : G →* X ≃ₗ[k] X), Smooth σ →
    ∀ f : X →ₗ[k] V, Function.Injective f → (∀ g x, f (σ g x) = ρ g (f x)) →
    ∀ q, NoDistinct σ (upper ℚ_[t] I) diag (K t I) (direction (t := t) ℚ_[t] q)

theorem PrincipalExclusion.restrict (h : PrincipalExclusion ρ) (f : V' →ₗ[k] V)
    (inj : Function.Injective f) (eq : ∀ g v, f (ρ' g v) = ρ g (f v)) :
    PrincipalExclusion ρ' := by
  intro X _ _ σ sm u hu e
  exact h σ sm (f.comp u) (inj.comp hu) (by
    intro g x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,e,eq])

theorem PrincipalExclusion.at_depth (h : PrincipalExclusion ρ) (sm : Smooth ρ) (q : ℕ) :
    NoDistinct ρ (upper ℚ_[t] I) diag (K t I) (direction (t := t) ℚ_[t] q) :=
  h ρ sm LinearMap.id Function.injective_id (fun _ _ => rfl) q

end ACSP.Picard.Sim
