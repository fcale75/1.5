import ACSP.CyclicNormComparison
import ACSP.ParityBasis
import ACSP.ParityLocalComparison

/-! # Classical input above two for individual cuspidal eigenforms -/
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


def reduction : order (PadicAlgCl 2) →+* Coeff 2 :=
  (Hecke.padic_reduction 2).choose

def localAttachment (r : Pl) (two : (2 : 𝓞 F) ∈ r.asIdeal) : Prop :=
  (∃ ns : ¬ B.divisionAt r,
    CuspidalInput J d S C (HasModel (integralGalois r) (C.decomposition r))
      (SplitReduction.atReduction J (SplitReduction.splitting ns).choose
        (SplitReduction.splitting ns).choose_spec two) reduction) ∨
  (∃ dv : B.divisionAt r,
    CuspidalInput J d S C (TwoLines.TraceZero (C.decomposition r))
      (DivisionReduction.atReduction J dv two) reduction)

theorem local_of_cuspidal (τ : F →+* ℝ) (hd : B.definite) (norm : B.NormTheorem)
    (big : S ∈ cofinite) (abelian : QuadraticInput C) (usual : usualInertia C)
    (r : Pl) (two : (2 : 𝓞 F) ∈ r.asIdeal)
    (h : localAttachment J d S C r two) : localComparison J d S good C r two := by
  rcases h with ⟨ns,cl⟩ | ⟨dv,cl⟩
  · exact Or.inl ⟨ns,classical_of_cuspidal J d S good C _ _ hd norm reduction big abelian
      (Hecke.padic_reduction 2).choose_spec cl⟩
  have bd : artinAt B C r :=
    (CyclicFirstInequality.of_norms (local_norm_at_two usual two)).bound hd τ
  exact Or.inr ⟨dv,bd,classical_of_cuspidal J d S good C _ _ hd norm reduction big abelian
    (Hecke.padic_reduction 2).choose_spec cl⟩

theorem eligible_cofinite (A : AuxiliaryPrimes B 2) : eligible d A ∈ cofinite := by
  let T := insert A.w.prime (insert A.x.prime (Set.range fun i => (A.v i).prime))
  have fin : T.Finite := ((Set.finite_range _).insert _).insert _
  change ∀ᶠ v in cofinite, v ∈ eligible d A
  filter_upwards [almost_odd,splittings B,good_diagonal d,fin.compl_mem_cofinite]
    with v odd sp diag out
  exact ⟨odd,sp,diag,fun e => out (Or.inl e),fun e => out (Or.inr (Or.inl e)),
    fun m => out (Or.inr (Or.inr m))⟩

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic
