import ACSP.ParityLevels
import ACSP.ParityAtCompletion
import ACSP.ParitySplitUnits
import ACSP.ParityDivisionUnits

/-! # The classical input at the actual maximal order above two -/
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
local notation "Kᵥ" => v.adicCompletion F
local notation "Oᵥ" => v.adicCompletionIntegers F
local notation "Dᵥ" => B.completed v
local notation "Kᵣ" => r.adicCompletion F
local notation "Dᵣ" => B.completed r
namespace FiniteIsometries
open AmbientPlane.LocalActions

open TwoLines FiniteIdeles

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F) {R : ReductionAtTwo B r}
    (M : (Galois F →* GL (Fin 2) (Coeff 2)) → Prop)

variable (U : AtReduction J R) {W Z : Submodule (Coeff 2) (P.norms.ν.ker → Coeff 2)}
    {A E G : Set (HeightOneSpectrum (𝓞 F))} {ε : TwoLines.Quadratic (Galois F)}


def localComparison (r : Pl) (two : (2 : 𝓞 F) ∈ r.asIdeal) : Prop :=
  (∃ ns : ¬ B.divisionAt r,
    ClassicalInput J d S good C (HasModel (integralGalois r) (C.decomposition r))
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two)) ∨
  (∃ dv : B.divisionAt r, artinAt B C r ∧
    ClassicalInput J d S good C (TwoLines.TraceZero (C.decomposition r))
      (DivisionReduction.atReduction J dv two))

theorem comparisons_of_classical (H : GaloisInput C) (r : Pl) (two : (2 : 𝓞 F) ∈ r.asIdeal)
    (h : localComparison J d S good C r two) : comparisons J d S good C r two := by
  rcases h with ⟨ns,cl⟩ | ⟨dv,artin,cl⟩
  · exact Or.inl ⟨ns,comparison J d S good C _ _ H cl⟩
  exact Or.inr ⟨dv,artin,comparison J d S good C _ _ H cl⟩

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic


