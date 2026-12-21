import ACSP.GeometricWildInertia
import ACSP.DivisionLevelComparison

/-! # Local-global compatibility in the geometric Frobenius convention

At a split spherical place match the Frobenius-semisimple polynomial
with zero monodromy and trivial inertial parameter. At the odd division
place retain the inertia formula with possibly nonzero monodromy. -/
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



def WildParameter.dual {v : Pl} (ψ : WildParameter v D) : WildParameter v D :=
  fun τ => dualTwo.comp (ψ τ)

variable (φ : WildParameter r.v D) (e : K₂ ≃+* ℂ)

def GeometricConstituent : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent J.points.diagonal.range W),
    let σ := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible σ →
    ∀ χ : 𝔸ᶠ[F]ˣ →* ℂˣ, IsLocallyConstant χ → (Set.range χ).Finite →
    (∀ u : Fˣ, χ ((data F).δ u) = 1) →
    (∀ u x, σ (J.points.scalar u) x = (χ u).val • x) →
    ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
      (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
      IsTensorFactor r.factor σ τ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ v : Pl, v ≠ r.v → AwayFromTwo v →
          ∀ P, NormalizedSatake Z.norms σ v P → (arithmeticPrimes F).SphericalFormula v e ρ P) ∧
        (arithmeticPrimes F).DivisionFormula r.v e ρ (φ τ)

set_option maxHeartbeats 1800000 in
theorem GeometricConstituent.arithmetic
    (h : GeometricConstituent (r := r) J φ e) :
    WildConstituent (r := r) J (WildParameter.dual (v := r.v) φ) e := by
  intro W c σ ad χ lc fin rat cent E _ _ _ τ sm ir fac
  obtain ⟨ρ,ct,good,div⟩ := h W c ad χ lc fin rat cent τ sm ir fac
  refine ⟨dualTwo.comp ρ,dualTwo_continuous ρ ct,?_,fun w => div.dual_trace w⟩
  intro v ne odd P sat
  exact (good v ne odd P sat).arithmetic (Progression.primes_arithmetic prime_progressions)

theorem PreservesNormalizedLevel.dual {v : Pl} [IsUltrametricDist D]
    {ψ : WildParameter v D} (h : PreservesNormalizedLevel v ψ) :
    PreservesNormalizedLevel v (WildParameter.dual (v := v) ψ) := by
  intro E _ _ _ τ sm ir j pos least
  exact (h τ sm ir j pos least).dual

end
end ACSP.LocalGroups

namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
noncomputable section

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    {B : QuaternionModel F D}

open Module


open LocalGroups

def GeometricTransfer (r : RamifiedPrime B) (law : B.NormTheorem) : Prop :=
  ∃ (φ : WildParameter r.v r.completion.Carrier) (ι : PadicAlgCl 2 ≃+* ℂ),
    GeometricConstituent (r := r.divisionPlace)
      (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) φ ι ∧
    PreservesNormalizedLevel r.v φ

theorem GeometricTransfer.arithmetic {r : RamifiedPrime B} {law : B.NormTheorem}
    (h : GeometricTransfer r law) : WildTransfer r law := by
  obtain ⟨φ,ι,good,depth⟩ := h
  exact (WildTransfer.iff_normalized r law).mpr
    ⟨WildParameter.dual (v := r.v) φ,ι,good.arithmetic _ _ _,depth.dual⟩

end
end ACSP.Arithmetic
