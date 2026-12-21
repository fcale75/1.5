import ACSP.ParityMinus
import ACSP.ParityRationalPrime
import ACSP.GoodDegree
import ACSP.LocalAdditiveCharacter

/-! # The character of the residue field and the contracting uniformizer -/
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

open IsLocalRing
local notation "κᵥ" => ResidueField (v.adicCompletionIntegers F)
namespace AtOdd
variable (v)


@[instance_reducible] def residueFinite : Fintype κᵥ :=
  let _ := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  Fintype.ofFinite _

theorem two (odd : (2 : 𝓞 F) ∉ v.asIdeal) : (2:κᵥ) ≠ 0 := by
  rw [← map_ofNat (LocalHamilton.reduce v) 2]
  exact mt (LocalHamilton.reduce_zero v _).mp odd

theorem character (odd : (2 : 𝓞 F) ∉ v.asIdeal) :
    ∃ χ : κᵥ →+ Additive (Coeff 2)ˣ, χ 1 ≠ 0 ∧ (Nat.card κᵥ : Coeff 2) ≠ 0 := by
  let _ := residueFinite v
  obtain ⟨p,cp,n,prime,card⟩ := FiniteField.card' κᵥ
  have : Fact p.Prime := ⟨prime⟩
  have ne : 2 ≠ p := by
    rintro rfl
    exact two v odd CharTwo.two_eq_zero
  have np := CharP.cast_ne_zero_of_ne_of_prime (Coeff 2) prime ne
  obtain ⟨χ,h⟩ := Sp.Gauss.prime_extension (Coeff 2) κᵥ np
  refine ⟨χ,h,?_⟩
  rw [Nat.card_eq_fintype_card,card,Nat.cast_pow]
  exact pow_ne_zero _ np

def uniformizer : Kᵥˣ := (prime_generator v).choose

theorem value : Valued.v (uniformizer v).val = WithZero.exp (-1 : ℤ) :=
  (prime_generator v).choose_spec.1

theorem small : Valued.v (uniformizer v).val < 1 := by
  rw [value,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
  decide

theorem large (x : Kᵥ) : ∃ m : ℕ, ((uniformizer v).val^2)^m * x ∈ Oᵥ := by
  have h : ‖(uniformizer v).val‖ < 1 := Valued.toNormedField.norm_lt_one_iff.mpr (small v)
  have q : ‖(uniformizer v).val^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one q).mul_const x
  rw [zero_mul] at t
  obtain ⟨m,hm⟩ := (t.norm.eventually (gt_mem_nhds (by simp : ‖(0:Kᵥ)‖ < 1))).exists
  exact ⟨m,(Valued.toNormedField.norm_lt_one_iff.mp hm).le⟩

end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

