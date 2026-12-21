import ACSP.DivisionRadicalLevels
import ACSP.QuaternionicWildDepth

/-! # Interpreting the local input to Theorem B by the radical of the maximal order

At positive normalized level j/2, the parameter has upper break j/2.
The comparison with the valuation used in the proof is internal. -/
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



open LocalInertia

def PreservesNormalizedLevel (p : Pl) [IsUltrametricDist D] (φ : WildParameter p D) : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (τ : Dˣ →* E ≃ₗ[ℂ] E), Smooth τ → (∀ V, Stable τ V → V ≠ ⊥ → V = ⊤) →
    ∀ j : ℕ, 0 < j → IsLeast (radicalLevels τ) j → WildUpperBreak (φ τ) ((j:ℚ)/2)

variable [StarRing D] [alg : Algebra (r.v.adicCompletion F) D] [IsUltrametricDist D]
    (C : QuaternionModel (r.v.adicCompletion F) D)

theorem normalizedLevel_iff_depth (norm : ∀ x, ‖x‖ = C.absolute x)
    (φ : WildParameter r.v D) :
    PreservesNormalizedLevel r.v φ ↔ PositiveDepthComparison (r := r) φ C := by
  constructor
  · intro h E _ _ _ τ sm ir d pos least
    obtain ⟨j,min,rfl⟩ := (normalized_level_iff C norm τ d).mp least
    have hj : 0 < j := Nat.pos_of_ne_zero (fun e => by rw [e] at pos; norm_num at pos)
    exact h τ sm ir j hj min
  intro h E _ _ _ τ sm ir j pos least
  exact h τ sm ir _ (by positivity : 0 < (j:ℚ)/2)
    ((normalized_level_iff C norm τ _).mpr ⟨j,least,rfl⟩)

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

theorem WildTransfer.iff_normalized (r : RamifiedPrime B) (law : B.NormTheorem) :
    WildTransfer r law ↔
      ∃ (φ : WildParameter r.v r.completion.Carrier) (ι : PadicAlgCl 2 ≃+* ℂ),
        WildConstituent (r := r.divisionPlace)
          (FiniteQuaternions.algebras B law (FiniteQuaternions.ordinary B)) φ ι ∧
        PreservesNormalizedLevel r.v φ := by
  apply exists_congr
  intro φ
  apply exists_congr
  intro ι
  exact and_congr_right fun _ =>
    (normalizedLevel_iff_depth (r := r.divisionPlace) (alg := r.completion.algebra)
      r.completion.model r.completion.norm_eq φ).symm

end
end ACSP.Arithmetic
