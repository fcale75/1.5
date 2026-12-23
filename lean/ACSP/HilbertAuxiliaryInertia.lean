import ACSP.HilbertInducingFunctional
import ACSP.HilbertCompatibility
import ACSP.InertiaBasis

/-! # Inertial types of principal series at auxiliary primes

The formula on inertia is used only at degree-one places away from 2.
The rational prime is the one below the place.
The half-modulus is trivial on units. Monodromy need not vanish. -/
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

open scoped Matrix
open QuadraticForms
variable {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "G" => GL (Fin 2) ℂ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ


open Arithmetic.FiniteIsometries.AtOdd

def PrincipalInertia (ll : Correspondence F) : Prop :=
  ∀ (w : Pl), degreeOne w → ∀ (π : GLFactor w) (χ : (Fin 2 → (w.adicCompletion F)ˣ) →* ℂˣ),
    IsLocallyConstant χ →
    Picard.Principal.Embeds (upperOnes (Fin 2) (w.adicCompletion F)) diagGL χ π.act →
    ∀ [Fact (below w).Prime] (e : w.adicCompletion F ≃+* ℚ_[below w]),
      Continuous e → Continuous e.symm →
      ∃ u : G, ∀ g : inertia (w.adicCompletion F),
        (u * (ll w π).inertial g * u⁻¹).val = Matrix.diagonal
          (fun i => (χ (GLTwo.coordinate i ((unitComponent e g.val)⁻¹))).val)

variable {π : GLFactor v} {ll : Correspondence F} {ι : PadicAlgCl 2 ≃+* ℂ}
    {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
set_option maxHeartbeats 2800000

theorem PrincipalInertia.auxiliary {η : GL (Fin 2) (v.adicCompletion F) →* Y ≃ₗ[ℂ] Y}
    (h : PrincipalInertia ll)
    (compat : (ll v π).matchesGalois ι ρ) (degree : degreeOne v)
    (u : Y ≃ₗ[ℂ] π.V) (act : ∀ g y, u (η g y) = π.act g (u y))
    (χ : (Fin 2 → (v.adicCompletion F)ˣ) →* ℂˣ) (lc : IsLocallyConstant χ)
    (b : Y →ₗ[ℂ] ℂ) (nz : b ≠ 0)
    (unip : ∀ g ∈ upperOnes (Fin 2) (v.adicCompletion F), ∀ y, b (η g y) = b y)
    (tor : ∀ t y, b (η (diagGL t) y) = (χ t).val * b y) :
    complexInertia ι v χ ρ :=
  Exists.elim degree.2.2.1 fun hp hex => Exists.elim hex fun e ce =>
    Exists.elim (@h v degree π χ lc
      (Picard.Principal.embeds_of_functional (π := π.act) (η := η)
        (U := upperOnes (Fin 2) (v.adicCompletion F)) (χ := χ) (τ := diagGL)
        π.smooth π.simple b nz u act unip tor)
      hp e ce.1 ce.2) fun d eq =>
      ⟨hp,e,ce.1,ce.2,_,_,compat.inertia_eq.conjugate d,eq⟩

end
end ACSP.LocalGroups
