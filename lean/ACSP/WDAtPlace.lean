import ACSP.ComplexParity
import ACSP.LocalGlobalTypes

/-! # The good places in the two comparisons above 2 -/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel Matrix Detection Sp OddDivision
open NumberField IsDedekindDomain Auxiliary Kernel Picard Depth ClassSet
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
open Module SplitUnitary Sp.Line HamiltonSplit
open scoped Quaternion NumberField.AdeleRing
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L} {J : LocalAlgebras B P}
    {r v : HeightOneSpectrum (𝓞 F)}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P)
open Hecke
local notation "K₂" => PadicAlgCl 2
local notation "Γ₀" => J.points.diagonal.range
local notation "Rec" => QuadraticForms.quadraticReciprocity F

open GLTwo

variable (ι : PadicAlgCl 2 ≃+* ℂ)

open LocalGroups Weil
open LocalInertia
attribute [local instance] LocalInertia.closureNorm LocalInertia.ultra

variable {T : Type} [Group T] [TopologicalSpace T] (chart : T ≃ₜ* L.G r)
    (localType : ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y], (T →* Y ≃ₗ[ℂ] Y) → Prop)
    (condition : (Galois (r.adicCompletion F) →* GL (Fin 2) K₂) → Prop)
open ClassSet.Neighbor

def WDAtPlace : Prop :=
  ∀ (W : Submodule ℂ (L.H → ℂ)) (c : ComplexConstituent Γ₀ W),
    let π := Shear.restrict (regular L.H ℂ) W c.stable
    Admissible π → (∀ u y, π (J.points.scalar u) y = y) →
    ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial Y]
      (δ : T →* Y ≃ₗ[ℂ] Y), Smooth δ → Admissible δ → (∀ S, Stable δ S → S ≠ ⊥ → S = ⊤) →
      IsTensorFactor (Place.factor (L := L) ⟨r,chart⟩) π δ → localType δ →
      ∃ ρ : Galois F →* GL (Fin 2) K₂,
        (∀ i j, Continuous (fun g => (ρ g).val i j)) ∧
        (∀ w : Pl, w ≠ r → AwayFromTwo w → sphericalWD J π ι ρ w) ∧
        condition (ρ.comp ((Rec).decomposition r))

set_option maxHeartbeats 3200000
theorem WDAtPlace.complex (h : WDAtPlace J ι chart localType condition) :
    ComplexAtPlace J ι chart localType condition := by
  intro W c π ad cen Y _ _ _ δ sm adm ir fac typ
  obtain ⟨ρ,ct,sph,loc⟩ := h W c ad cen δ sm adm ir fac typ
  exact ⟨ρ,ct,fun w ne odd _ sat => (sph w ne odd).formula (smooth_constituent c) ad
    (restrict_simple c.stable c.simple) odd sat,loc⟩

end AtOdd
end FiniteIsometries
end
end ACSP.Arithmetic
