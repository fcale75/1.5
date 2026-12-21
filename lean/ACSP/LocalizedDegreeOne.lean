import ACSP.LocalizedFixedVectors

/-! # Exactness after localization kills degree-one classes -/
namespace ACSP.Picard
open IsLocalizedModule
noncomputable section
variable {R X Y Z : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (S : Submonoid R) (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)

theorem clear_cycle (ex : Function.Exact (fractionMap S f) (fractionMap S g))
    (y : Y) (hy : g y = 0) : ∃ a : S, ∃ x, f x = a.val • y := by
  let i := LocalizedModule.mkLinearMap S X
  let j := LocalizedModule.mkLinearMap S Y
  have kill : fractionMap S g (mk' j y (1 : S)) = 0 := by
    rw [fractionMap,map_mk',hy,mk'_one,map_zero]
  obtain ⟨v,hv⟩ := (ex _).mp kill
  obtain ⟨⟨x,s⟩,rfl⟩ := mk'_surjective S i v
  change fractionMap S f (mk' i x s) = mk' j y (1 : S) at hv
  rw [fractionMap,map_mk'] at hv
  obtain ⟨b,hb⟩ := (mk'_eq_mk'_iff j _ _ s (1 : S)).mp hv
  refine ⟨b*s,b.val • x,?_⟩
  rw [map_smul,Submonoid.coe_mul,mul_smul]
  simpa only [one_smul,Submonoid.smul_def] using hb.symm

/-- Degree one of a complex with the prescribed action on cohomology. -/
structure MiddleCohomology (R V : Type) [CommRing R] [AddCommGroup V] (act : R → V → V) where
  C₀ : Type
  C₁ : Type
  C₂ : Type
  [add₀ : AddCommGroup C₀]
  [add₁ : AddCommGroup C₁]
  [add₂ : AddCommGroup C₂]
  [mod₀ : Module R C₀]
  [mod₁ : Module R C₁]
  [mod₂ : Module R C₂]
  first : C₀ →ₗ[R] C₁
  second : C₁ →ₗ[R] C₂
  complex : ∀ x, second (first x) = 0
  classes : second.ker →+ V
  onto : Function.Surjective classes
  boundaries : ∀ y : second.ker, classes y = 0 ↔ ∃ x, first x = y.val
  compatible : ∀ r y, classes (r • y) = act r (classes y)

namespace MiddleCohomology
attribute [local instance] add₀ add₁ add₂ mod₀ mod₁ mod₂
variable {V : Type} [AddCommGroup V] {act : R → V → V} (C : MiddleCohomology R V act)

def vanishes (D : Submonoid R) : Prop :=
  Function.Exact (fractionMap D C.first) (fractionMap D C.second)

theorem kill (D : Submonoid R) (ex : C.vanishes D) (v : V) :
    ∃ a : D, act a.val v = 0 := by
  obtain ⟨y,rfl⟩ := C.onto v
  obtain ⟨a,x,h⟩ := clear_cycle D C.first C.second ex y.val y.property
  refine ⟨a,?_⟩
  rw [← C.compatible,C.boundaries]
  exact ⟨x,h⟩
end MiddleCohomology
end
end ACSP.Picard
