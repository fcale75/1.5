import ACSP.DegreeOneDigits
import ACSP.DegreeOneRange
import ACSP.TracePairPlace

/-! # The degree-one condition on completions follows from e = f = 1 -/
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
namespace AtOdd
variable (v)
local notation "κᵥ" => ResidueField (v.adicCompletionIntegers F)


theorem below_ne_two (h : below v ≠ 2) : (2 : 𝓞 F) ∉ v.asIdeal := by
  intro hv
  have hd : below v ∣ 2 := by
    apply (CharP.cast_eq_zero_iff ((𝓞 F) ⧸ v.asIdeal) (below v) 2).mp
    rw [← map_natCast (Ideal.Quotient.mk v.asIdeal),Nat.cast_ofNat]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hv
  exact h ((Nat.prime_dvd_prime_iff_eq (below_prime v) Nat.prime_two).mp hd)

theorem digits_bound (e : v.asIdeal.ramificationIdx ℤ = 1) (f : v.asIdeal.inertiaDeg ℤ = 1)
    (n : ℕ) (x : Kᵥ) (hx : ‖x‖ ≤ 1) : ∃ a : ℕ, ‖x - a‖ ≤ ‖(below v : Kᵥ)‖^n := by
  let u : Oᵥ := ⟨x,Valued.toNormedField.norm_le_one_iff.mp hx⟩
  obtain ⟨a,y,h⟩ := many_digits v e f n u
  have eq := congrArg (algebraMap Oᵥ Kᵥ) h
  rw [map_sub,map_natCast,map_mul,map_pow,map_natCast] at eq
  refine ⟨a,?_⟩
  change ‖algebraMap Oᵥ Kᵥ u - (a : Kᵥ)‖ ≤ _
  rw [eq,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (Valued.toNormedField.norm_le_one_iff.mpr y.property)

theorem degree_one_iff :
    degreeOne v ↔ v.asIdeal.ramificationIdx ℤ = 1 ∧ v.asIdeal.inertiaDeg ℤ = 1 ∧ below v ≠ 2 := by
  refine ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,?_⟩
  rintro ⟨e,f,h⟩
  let w : HamiltonSplit.OddPlace F := ⟨v,below_ne_two v h⟩
  let hp : Fact (below v).Prime := ⟨below_prime v⟩
  obtain ⟨alg,ct,_⟩ := w.base_algebra (p := below v) rfl
  refine ⟨e,f,⟨hp,?_⟩,h⟩
  exact padic_equiv (K := Kᵥ) (p := below v)
    (onto_of_digits (p := below v) w.decay (digits_bound v e f))


end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

