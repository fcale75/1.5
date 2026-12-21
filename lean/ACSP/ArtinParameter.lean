import ACSP.InertiaConductor

/-! # Compatibility preserves Artin exponents, including nonzero monodromy -/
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



attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra

def LocalOperators.artin (P : LocalOperators v) (a : ℕ) : Prop :=
  ∃ (s : ℕ) (E : IntermediateField (K) (AlgebraicClosure (K)))
    (u : AlgebraicClosure (K)) (m : ℕ),
    FiniteDimensional (K) E ∧ IsGalois (K) E ∧
    u ∈ E ∧ 0 < ‖u‖ ∧ ‖u‖ < 1 ∧ (∀ x ∈ E, ‖x‖ < 1 → ‖x‖ ≤ ‖u‖) ∧
    (∀ (g : Galois (K)) (h : g ∈ wild (K)), (∀ x ∈ E, g x = x) →
      P.inertial ⟨g,wild_inertia h⟩ = 1) ∧
    (∀ g ∈ lowerWild E u m, ∀ x ∈ E, g x = x) ∧
    0 < restrictions E (inertia (K)) ∧
    restrictions E (inertia (K)) * s =
      (∑ i ∈ Finset.range m, restrictions E (lowerWild E u i) *
        (2 - Module.finrank ℂ (P.columns (lowerWild E u i) False))) ∧
    a = 2 - Module.finrank ℂ (P.columns (inertia (K)) True) + s

variable {P : LocalOperators v} {e : K₂ ≃+* ℂ} {ρ : Galois F →* GL (Fin 2) K₂}

set_option maxHeartbeats 1550000
theorem LogMatch.artin {a : ℕ} (h : LogMatch P e (ρ.comp ((quadraticReciprocity F).decomposition v)))
    (ha : P.artin a) : ArtinAt v ρ a := by
  obtain ⟨s,E,u,m,fin,gal,mem,pos,small,mx,kill,stop,ord,sum,eq⟩ := ha
  refine ⟨s,⟨E,u,m,fin,gal,mem,pos,small,mx,fun g w fix => h.wildKernel g w (kill g w fix),
    stop,ord,?_⟩,by rw [h.tame]; exact eq⟩
  rw [sum,swanSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h.higher (lowerWild E u i) (fun _ hg => hg.1)]

end
end ACSP.LocalGroups
