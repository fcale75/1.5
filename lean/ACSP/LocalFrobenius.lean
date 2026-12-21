import ACSP.OrbitFrobenius
import ACSP.CompletedResidue

/-! # Arithmetic Frobenius for a finite place of a number field -/
namespace ACSP.FiniteIdeles
open LocalInertia OddDivision NumberField IsDedekindDomain HeightOneSpectrum IsLocalRing
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  LocalInertia.closureNorm LocalInertia.ultra
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F
local notation "Ω" => AlgebraicClosure (v.adicCompletion F)
local notation "G" => Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F)


theorem arithmetic_lift :
    ∃ g : G, ∀ x : Ω, ‖x‖ ≤ 1 → ‖g x - x ^ v.asIdeal.absNorm‖ < 1 := by
  let f := (algebraMap K Ω).comp (v.adicCompletionIntegers F).subtype
  have bd (a : O) : f a ∈ order Ω := by
    change ‖algebraMap K Ω a.val‖ ≤ 1
    rw [LocalInertia.norm_base, Valued.toNormedField.norm_le_one_iff]
    exact a.property
  let j := (Ideal.Quotient.mk (smallIdeal Ω)).comp (f.codRestrict (order Ω) bd)
  have zero (a : O) (ha : a ∈ maximalIdeal O) : j a = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change ‖algebraMap K Ω a.val‖ < 1
    rw [LocalInertia.norm_base, Valued.toNormedField.norm_lt_one_iff]
    exact (LocalHamilton.small v a).mp ((residue_eq_zero_iff a).mpr ha)
  let e : ResidueField O →+* (order Ω ⧸ smallIdeal Ω) := Ideal.Quotient.lift (maximalIdeal O) j zero
  rw [← LocalHamilton.residue_card]
  have : Finite (ResidueField O) :=
    Finite.of_surjective _ (LocalHamilton.residueEquiv v).surjective
  refine exists_power e ?_
  intro x b hb
  have h : Valued.v b ≤ 1 := by
    rw [← Valued.toNormedField.norm_le_one_iff,← LocalInertia.norm_base,hb]
    exact x.property
  refine ⟨residue O ⟨b,h⟩,?_⟩
  change Ideal.Quotient.mk (smallIdeal Ω) ((f.codRestrict (order Ω) bd) ⟨b,h⟩) = _
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext hb)

end
end ACSP.FiniteIdeles
