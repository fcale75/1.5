import ACSP.TameCompatibility
import ACSP.HilbertIwahoriCompatibility

/-! # Hilbert modular forms of weight two with compatibility at every finite place used

The conductor assertion concerns the local correspondence alone.
Use the same global representation at the auxiliary primes and above two. -/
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



open TwoLines TwoLines.LatticeAtTwo

def LocalConductors (forms : Set (FiniteFactors F)) (ll : Correspondence F)
    (a : Conductors F) : Prop :=
  ∀ π ∈ forms, ∀ w : Pl, AwayFromTwo w → (ll w (π w)).artin (a w (π w))

def WeightTwoCompatibility (forms : Set (FiniteFactors F)) (ll : Correspondence F)
    (ι : K₂ ≃+* ℂ) (v : Pl) (C : CrystallineInterval (Galois (v.adicCompletion F)))
    (D : SemistableModule (v.adicCompletion F)) : Prop :=
  ∀ π ∈ forms, ∃ ρ : Galois F →* GL (Fin 2) K₂,
    (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
    (∀ w : Pl, AwayFromTwo w → (ll w (π w)).tameCompatible ι ρ) ∧
    ((π v).iwahori →
    let r := ρ.comp ((quadraticReciprocity F).decomposition v)
    ((π v).spherical → crystalline01 C r) ∧
    D.matchN ι r (ll v (π v)).monodromy)

variable {forms : Set (FiniteFactors F)} {ll : Correspondence F} {ι : K₂ ≃+* ℂ}
    {C : CrystallineInterval (Galois (v.adicCompletion F))}
    {D : SemistableModule (v.adicCompletion F)}

theorem WeightTwoCompatibility.auxiliary (h : WeightTwoCompatibility forms ll ι v C D)
    {a : Conductors F} (cond : LocalConductors forms ll a) :
    HilbertWithConductors forms ll a ι := by
  intro π m
  obtain ⟨ρ,ct,comp,_⟩ := h π m
  refine ⟨ρ,ct,fun w odd => ?_⟩
  exact ⟨(comp w odd).compatible.matches,(comp w odd).conductor (cond π m w odd)⟩

theorem WeightTwoCompatibility.iwahori (h : WeightTwoCompatibility forms ll ι v C D) :
    IwahoriCompatibility forms ll ι v C D := by
  intro π m iw
  obtain ⟨ρ,ct,comp,loc⟩ := h π m
  exact ⟨ρ,ct,fun w odd => (comp w odd).compatible,loc iw⟩

end
end ACSP.LocalGroups
