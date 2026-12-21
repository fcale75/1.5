import ACSP.ResidualEmbedding

/-! # Obtaining residual coordinates from a model of the full two-torsion -/
namespace ACSP.TwoLines
open Matrix
open scoped Matrix
noncomputable section
namespace LatticeAtTwo
variable {O k : Type} [CommRing O] [Field k] (σ : O →+* k)
open TensorProduct OddDivision
open Algebra.TensorProduct (productMap)
variable {G W R Ω : Type} [Group G] [Group W] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field Ω] [Algebra R Ω]
    {τ : W →* (Ω ≃ₐ[R] Ω)} {j : W →* G}
    {T : W →* GL (Fin 2) O}

/-- Integral coordinates on the two-torsion of the local group, with its
geometric points identified with the reduction of the lattice modulo 2. -/
structure TorsionPoints (τ : W →* (Ω ≃ₐ[R] Ω)) (T : W →* GL (Fin 2) O) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra R A]
  [finite : Module.Finite R A]
  Δ : A →ₐ[R] A ⊗[R] A
  P : (Fin 2 → ModTwo O) → A →ₐ[R] Ω
  sep : Function.Injective P
  law : ∀ x y a, productMap (P x) (P y) (Δ a) = P (x+y) a
  equiv : ∀ g x a, τ g (P x a) = P ((T g).val.map (modTwo O) *ᵥ x) a

attribute [local instance] TorsionPoints.ring TorsionPoints.algebra TorsionPoints.finite

variable [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [CharP k 2]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem TorsionPoints.residual (C : TorsionPoints τ T) {ρ : G →* GL (Fin 2) k}
    (eq : ∀ g, (ρ (j g)).val = (T g).val.map σ) : HasModel τ j ρ := by
  obtain ⟨f,inj,comm⟩ := embedding σ
  let coord : Coordinates C.A τ ρ j := {
    H := image σ
    span := spans σ
    stable := by
      intro g v hv
      rw [eq]
      exact stable σ _ v hv
    Δ := C.Δ
    P := C.P ∘ f
    sep := C.sep.comp inj
    law := by
      intro x y a
      simp only [Function.comp_apply,map_add,C.law]
    equiv := by
      intro g x y h a
      rw [eq] at h
      simp only [Function.comp_apply,C.equiv,comm _ x y h] }
  exact ⟨{ A := C.A, coordinates := coord }⟩

variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {ρ : G →* GL (Fin 2) (order K)} (s : order K →+* k)

/-- It suffices that the local lattice has a basis over a coefficient DVR
whose reduction agrees with the specified global residual matrices. -/
theorem TorsionPoints.comparison (C : TorsionPoints τ T)
    (eq : ∀ g, (ρ (j g)).val.map s = (T g).val.map σ) :
    ComparisonAtTwo s ρ (HasModel τ j) :=
  ComparisonAtTwo.split τ j (C.residual σ eq)

end LatticeAtTwo
end
end ACSP.TwoLines
