import ACSP.SplitZetaPole

/-! # A prime outside the kernel of the norm character -/
namespace ACSP.PrimeSeries
open NumberField IsDedekindDomain Filter Topology Ideal Asymptotics
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [NumberField K]
local notation "Pl" => HeightOneSpectrum (𝓞 K)
local notation "Idl" => Ideal (𝓞 K)

variable {p : ℕ} [hp : Fact p.Prime]
local notation "X" => DirichletCharacter ℂ p

open Arithmetic.FiniteIsometries Arithmetic.FiniteIsometries.AtOdd IntermediateField

/-- This does not use any statement on primes in residue classes.
If the character is trivial on nearly all prime norms, the associated
proper extension splits at almost every prime. Its zeta function would
then grow at least as fast as the square of the original zeta function. -/
theorem norm_character_prime (irr : Irreducible (Polynomial.cyclotomic p K))
    (χ : X) (ne : χ ≠ 1) (b : ℕ) :
    ∃ v : Pl, b < below v ∧ χ (v.asIdeal.absNorm : ZMod p) ≠ 1 := by
  let L := CyclotomicField p K
  have : IsGalois K L := IsCyclotomicExtension.isGalois {p} K L
  let E := fixedField (normKernel irr χ L)
  have : NumberField E := NumberField.of_module_finite K E
  apply by_contradiction
  intro h
  apply cannot_split (L := E) (normField_degree (L := L) irr χ ne)
  filter_upwards [Counting.avoids_almost (F := K) (Set.finite_Iic (max b p))] with v hv
  have large : max b p < below v := lt_of_not_ge hv
  have cp : v.asIdeal.absNorm.Coprime p := by
    rw [norm_prime]
    exact ((Nat.coprime_primes (below_prime v) hp.out).mpr
      (lt_of_le_of_lt (le_max_right _ _) large).ne').pow_left _
  have one : χ (v.asIdeal.absNorm : ZMod p) = 1 := by
    exact of_not_not (fun bad => h ⟨v,(le_max_left _ _).trans_lt large,bad⟩)
  intro w e
  have : w.asIdeal.LiesOver v.asIdeal := (Ideal.liesOver_iff _ _).mpr
    (congrArg HeightOneSpectrum.asIdeal e.symm)
  exact normField_split irr χ v cp one E rfl w

end
end ACSP.PrimeSeries
