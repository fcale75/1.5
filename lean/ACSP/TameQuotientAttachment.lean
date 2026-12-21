import ACSP.TameQuotientPrimes

/-! # Three trace conditions on a single quaternionic constituent -/
namespace ACSP.LocalGroups
open Topology Filter NumberField IsDedekindDomain Matrix ClassSet FiniteIdeles Hecke DoubleCoset
open Hermitian Hermitian.QuaternionModel
open scoped NumberField.AdeleRing
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))} {N : Norms (F := F) L}
    {Γ : Subgroup L.H} {U V : OpenSubgroup L.H}
    {p : HeightOneSpectrum (𝓞 F)}
    {D : Type} [NormedDivisionRing D] {r : L.Place Dˣ}
    {A : Type} [DivisionRing A] [StarRing A] [Algebra F A] {B : QuaternionModel F A}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
open QuadraticForms Weil HeightOneSpectrum
local notation "K₂" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
open OddDivision Picard
attribute [local instance] PrimeTopology.field PrimeTopology.charZero


open Arithmetic
variable {Z : LocalNorms (F := F) L} (J : LocalAlgebras B Z)


open ClassSet.Neighbor

open LocalInertia


open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd

variable {X : Type} [AddCommGroup X] [Module ℂ X] {σ : L.H →* X ≃ₗ[ℂ] X}
    {e : K₂ ≃+* ℂ} {ρ π : Galois F →* GL (Fin 2) K₂}



namespace TracePrecision

def PrimeTests (N : Norms (F := F) L) (p : Pl)
    (σ : L.H →* X ≃ₗ[ℂ] X) (e : K₂ ≃+* ℂ) : Prop :=
  Tests N p σ e ∧ PseudoTests N σ e ∧ TameQuotientTest N p σ e

variable {W : Submodule ℂ (L.H → ℂ)} (c : ComplexConstituent J.points.diagonal.range W)
local notation "σ₀" => Shear.restrict (regular L.H ℂ) W c.stable

theorem PrimeTests.attachment (hd : B.definite) (law : B.NormTheorem)
    (ad : Admissible (σ₀)) (h : PrimeTests Z.norms p (σ₀) e) :
    ∃ ρ, SatakeAttachment Z.norms p (σ₀) e ρ ∧ ¬ (R).wild p ≤ ρ.ker := by
  have := nontrivial_constituent c
  obtain ⟨ρ,sat,_⟩ := attach_pseudo J c p hd law ad h.1 h.2.1
  obtain ⟨π,good⟩ := attach J (smooth_constituent c) ad (restrict_simple c.stable c.simple) sat h.1
  exact ⟨π,good,h.2.2.wild good.traces⟩

include J in
theorem of_attachment [Nontrivial X] (sm : Smooth σ) (ad : Admissible σ)
    (ir : ∀ U, Stable σ U → U ≠ ⊥ → U = ⊤)
    (odd : (2 : 𝓞 F) ∉ p.asIdeal)
    (sat : SatakeAttachment Z.norms p σ e ρ) (wild : ¬ (R).wild p ≤ ρ.ker) :
    PrimeTests Z.norms p σ e :=
  ⟨tests sat,pseudo_tests sat.traces,test_of_wild J sm ad ir odd sat.traces wild⟩

theorem primeTests_iff (hd : B.definite) (law : B.NormTheorem)
    (odd : (2 : 𝓞 F) ∉ p.asIdeal) (ad : Admissible (σ₀)) :
    PrimeTests Z.norms p (σ₀) e ↔
      ∃ ρ, SatakeAttachment Z.norms p (σ₀) e ρ ∧ ¬ (R).wild p ≤ ρ.ker := by
  refine ⟨PrimeTests.attachment J c hd law ad,?_⟩
  rintro ⟨ρ,sat,wild⟩
  have := nontrivial_constituent c
  exact of_attachment J (smooth_constituent c) ad (restrict_simple c.stable c.simple) odd sat wild

end TracePrecision
end
end ACSP.LocalGroups
