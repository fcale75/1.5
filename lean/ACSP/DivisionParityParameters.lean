import ACSP.DivisionSpecialForms

/-! # The parity comparison at a division place of even local degree -/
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

open FiniteIdeles TwoLines

local notation "Oᵣ" => r.adicCompletionIntegers F

namespace AtOdd
variable (J : LocalAlgebras B P) (d : Fin 3 → Fˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (good : ∀ q : S, regularAt B q.val)
    (C : FiniteIdeles.Reciprocity F)

theorem division_local (τ : F →+* ℝ) (hd : B.definite) (norm : B.NormTheorem)
    (big : S ∈ cofinite) (abelian : QuadraticInput C) (usual : usualInertia C)
    (dv : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal)
    (h : DivisionInput J d S C reduction dv two) : localComparison J d S good C r two := by
  have bd : artinAt B C r :=
    (CyclicFirstInequality.of_norms (local_norm_at_two usual two)).bound hd τ
  exact Or.inr ⟨dv,bd,division_classical J d S good C hd norm reduction dv two big abelian
    (Hecke.padic_reduction 2).choose_spec h⟩

end AtOdd

theorem SplitParameters.of_division_special
    (τ : F →+* ℝ) (hd : B.definite) (norm : B.NormTheorem)
    (two : (2 : 𝓞 F) ∈ v.asIdeal) (dv : B.divisionAt v) (degree : Even (localDegree v))
    (h : let C := QuadraticForms.quadraticReciprocity F
         ∃ b : ℕ, ∀ A : AuxiliaryPrimes B 2, b < A.t →
           twoSplitPlaces d J A ∧
           AtOdd.DivisionInput J d (eligible d A) C AtOdd.reduction dv two) :
    SplitParameters d J := by
  let C := QuadraticForms.quadraticReciprocity F
  have wrong : ¬ (B.divisionAt v ↔ Odd (localDegree v)) :=
    fun e => Nat.not_odd_iff_even.mpr degree (e.mp dv)
  obtain ⟨b,hb⟩ := h
  obtain ⟨count,pos,ch⟩ := sample_counting (arithmeticPrimes F)
  refine ⟨C,b,?_⟩
  intro A gt
  obtain ⟨attach,sp⟩ := hb A gt
  refine ⟨attach,parity_of_one J d _ _ C norm pos ch v two wrong ?_⟩
  exact AtOdd.comparisons_of_classical J d _ _ C (QuadraticForms.quadratic_galois F) v two
    (AtOdd.division_local J d _ _ C τ hd norm (AtOdd.eligible_cofinite d A)
      (quadraticInput F) (fun _ => rfl) dv two sp)

end FiniteIsometries
end
end ACSP.Arithmetic
