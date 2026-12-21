import ACSP.ParityFrobenius

/-! # Expansion in rational integers when the ramification index and residue degree are one -/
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


theorem residue_digit (f : v.asIdeal.inertiaDeg ℤ = 1) (x : Oᵥ) :
    ∃ a : ℕ, residue Oᵥ x = (a : κᵥ) := by
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  let _ := Fintype.ofFinite κᵥ
  let _ : Fact (below v).Prime := ⟨below_prime v⟩
  have c : Fintype.card κᵥ = below v := by
    rw [← Nat.card_eq_fintype_card,LocalHamilton.residue_card,norm_prime,f,pow_one]
  let e := ZMod.ringEquivOfPrime κᵥ (below_prime v) c
  obtain ⟨a,ha⟩ := e.surjective (residue Oᵥ x)
  exact ⟨a.val,by rw [← ha,← map_natCast e,ZMod.natCast_zmod_val]⟩

set_option maxHeartbeats 650000 in
theorem one_digit (e : v.asIdeal.ramificationIdx ℤ = 1) (f : v.asIdeal.inertiaDeg ℤ = 1)
    (x : Oᵥ) : ∃ (a : ℕ) (y : Oᵥ), x - a = (below v : Oᵥ) * y := by
  obtain ⟨a,h⟩ := residue_digit v f x
  refine ⟨a,(HeightOneSpectrum.adicCompletionIntegers.integers F v).dvd_iff_le.mpr ?_⟩
  rw [map_natCast,rational_value,e]
  have eq : x - (a : Oᵥ) ∈ maximalIdeal Oᵥ ^ 1 := by
    rw [pow_one,← residue_eq_zero_iff,map_sub,map_natCast,h,sub_self]
  have b := (LocalHamilton.power v _ 1).mp eq
  rw [Nat.cast_one] at b
  exact b

theorem many_digits (e : v.asIdeal.ramificationIdx ℤ = 1) (f : v.asIdeal.inertiaDeg ℤ = 1)
    (n : ℕ) (x : Oᵥ) : ∃ (a : ℕ) (y : Oᵥ), x - a = (below v : Oᵥ)^n * y := by
  induction n generalizing x with
  | zero => exact ⟨0,x,by simp⟩
  | succ n ih =>
    obtain ⟨a,y,h⟩ := one_digit v e f x
    obtain ⟨b,z,g⟩ := ih y
    refine ⟨a + below v * b,z,?_⟩
    rw [Nat.cast_add,Nat.cast_mul,← sub_sub,h,← mul_sub,g,pow_succ',mul_assoc]


end AtOdd

end FiniteIsometries
end
end ACSP.Arithmetic

