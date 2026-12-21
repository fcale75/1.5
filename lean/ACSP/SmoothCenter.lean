import ACSP.ToralSupport

/-!
# Passing the action of the center to an irreducible subquotient

Naturality for the inclusion of the cyclic submodule and for the map
onto its simple quotient suffices. Compatibility with principal series
is needed only on irreducible smooth representations.
-/
namespace ACSP.Picard
open Weil Generation
noncomputable section

variable {G k Z V T : Type} [Group G] [TopologicalSpace G] [Field k] [CommRing Z]
    [AddCommGroup V] [Module k V] [CommGroup T] [TopologicalSpace T]

def Smooth (ρ : G →* V ≃ₗ[k] V) : Prop := ∀ x, IsLocallyConstant (fun g => ρ g x)

/-- The endomorphisms of the identity functor used in the comparison. -/
structure SmoothCenter (G k Z : Type) [Group G] [TopologicalSpace G] [Field k] [CommRing Z] where
  act : ∀ {X : Type} [AddCommGroup X] [Module k X] (ρ : G →* X ≃ₗ[k] X),
    Smooth ρ → Z →+* Module.End k X
  commutes : ∀ {X : Type} [AddCommGroup X] [Module k X] (ρ : G →* X ≃ₗ[k] X)
    (sm : Smooth ρ) (z : Z) g x, ρ g (act ρ sm z x) = act ρ sm z (ρ g x)
  natural : ∀ {X Y : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (ρ : G →* X ≃ₗ[k] X) (σ : G →* Y ≃ₗ[k] Y) (sm : Smooth ρ) (sn : Smooth σ)
    (f : X →ₗ[k] Y), (∀ g x, f (ρ g x) = σ g (f x)) →
      ∀ z x, f (act ρ sm z x) = act σ sn z (f x)

namespace SmoothCenter
variable (C : SmoothCenter G k Z) {ρ : G →* V ≃ₗ[k] V} {U : Subgroup G}
    {τ : T →* G} {K : Set G} {θ : (T →* kˣ) → Z →+* k}

def PrincipalSeries (U : Subgroup G) (τ : T →* G) (K : Set G)
    (θ : (T →* kˣ) → Z →+* k) : Prop :=
  ∀ {X : Type} [AddCommGroup X] [Module k X] (σ : G →* X ≃ₗ[k] X) (sm : Smooth σ),
    (∀ W, Stable σ W → W ≠ ⊥ → W = ⊤) →
    ∀ x (A : Induced σ U τ K x) z y, C.act σ sm z y = θ A.χ z • y

variable [Module Z V] (sm : Smooth ρ) (action : ∀ z x, C.act ρ sm z x = z • x)

include action in
theorem central (g : G) (z : Z) (x : V) : ρ g (z • x) = z • ρ g x := by
  rw [← action,← action,C.commutes]

include action in
theorem compatibility (fs : C.PrincipalSeries U τ K θ) :
    InductionCompatibility ρ U τ K θ := by
  intro x Q A z y
  let M := cyclic ρ x
  let μ := Shear.restrict ρ M (orbit_stable ρ x)
  have smooth : Smooth μ := by
    intro v
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    filter_upwards [(sm v.val).eventually_eq g] with h eq
    exact Subtype.ext eq
  let u := C.act μ smooth z y
  have e : u.val = z • y.val :=
    (C.natural μ ρ smooth sm M.subtype (fun _ _ => rfl) z y).trans (action z y.val)
  have h : z • y.val ∈ M := e ▸ u.property
  refine ⟨h,?_⟩
  have back : (⟨z • y.val,h⟩ : M) = u := Subtype.ext e.symm
  rw [back]
  exact (C.natural μ Q.σ smooth (Q.smooth sm) Q.N.mkQ (fun g a => (Q.act g a).symm) z y).trans
    (fs Q.σ (Q.smooth sm) Q.irreducible _ A z _)

end SmoothCenter
end
end ACSP.Picard
