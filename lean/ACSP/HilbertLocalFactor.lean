import ACSP.LocalGlobalTypes

/-! # The local GL₂ representations and the parts of their parameters we use

The unramified induction here is on GL₂ itself. No quaternion algebra
or model of the integral subgroup enters its definition. -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke
open Hermitian Hermitian.QuaternionModel Weil Picard OddDivision LocalInertia
open Arithmetic Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.SplitReduction
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K₂" => PadicAlgCl 2

structure GLFactor (v : Pl) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [nt : Nontrivial V]
  act : GL (Fin 2) (v.adicCompletion F) →* V ≃ₗ[ℂ] V
  smooth : Smooth act
  admissible : Admissible act
  simple : ∀ U, Stable act U → U ≠ ⊥ → U = ⊤

attribute [instance] GLFactor.add GLFactor.mod GLFactor.nt

variable {v : HeightOneSpectrum (𝓞 F)}

def GLFactor.principal (π : GLFactor v) (s : ℂˣ)
    (χ ξ : (v.adicCompletion F)ˣ →* ℂˣ) : Prop :=
  (∀ u : (v.adicCompletion F)ˣ, Valued.v u.val = 1 → χ u = 1 ∧ ξ u = 1) ∧
  ∃ f : π.V →ₗ[ℂ] (GL (Fin 2) (v.adicCompletion F) → ℂ),
    Function.Injective f ∧
    (∀ h y g, f (π.act h y) g = f y (g*h)) ∧
    ∀ (b : GL (Fin 2) (v.adicCompletion F)) (a d : (v.adicCompletion F)ˣ),
      b.val 1 0 = 0 → b.val 0 0 = a.val → b.val 1 1 = d.val →
      ∀ y g, f y (b*g) =
        ((complexHalf v s a * χ a).val * ((complexHalf v s d)⁻¹ * ξ d).val) * f y g

/-- The three operators of the parameter at a chosen geometric lift.
We retain only the relations used in restriction to inertia. -/
structure LocalOperators (v : Pl) where
  inertial : inertia (v.adicCompletion F) →* GL (Fin 2) ℂ
  finite : Finite inertial.range
  monodromy : Matrix (Fin 2) (Fin 2) ℂ
  square : monodromy ^ 2 = 0
  comm : ∀ i, Commute (inertial i).val monodromy
  lift : Galois (v.adicCompletion F)
  geometric : FrobeniusPlaces.geometricLift v lift
  frobenius : GL (Fin 2) ℂ

abbrev FiniteFactors (F : Type) [Field F] [NumberField F] :=
  ∀ v : HeightOneSpectrum (𝓞 F), GLFactor v

abbrev Correspondence (F : Type) [Field F] [NumberField F] :=
  ∀ v : HeightOneSpectrum (𝓞 F), GLFactor v → LocalOperators v

end
end ACSP.LocalGroups
