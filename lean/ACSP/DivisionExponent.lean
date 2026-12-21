import ACSP.ReductionDivisionMap

/-!
# Reduction of the compact group when the local algebra is division

Use all norm-one elements. An element of reduced norm a local
unit has absolute value one, and its conjugation disappears after
passage to the finite residue field.
-/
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

open IsLocalRing
local notation "Oᵣ" => r.adicCompletionIntegers F
namespace DivisionReduction
variable (h : B.divisionAt r) (two : (2 : 𝓞 F) ∈ r.asIdeal)
local notation "A" => CompletedDivision.Carrier (completion h)
local notation "C" => CompletedDivision.model (completion h)
local notation "κ" => ResidueField (r.adicCompletionIntegers F)

variable {k : Type} [Field k] (π : order (completion h).Carrier →+* k)
    (ker : ∀ x, π x = 0 ↔ ‖x.val‖ < 1)

include two ker in
theorem exponent (g : (redUnits π).range) :
    g ^ (2^r.asIdeal.inertiaDeg ℤ + 1) = 1 := by
  have := Ring.HasFiniteQuotients.finiteQuotient r.ne_bot
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv r).toEquiv
  let _ := Fintype.ofFinite κ
  have : CharP κ 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [map_ofNat,Nat.cast_ofNat] using (LocalHamilton.reduce_zero r 2).mpr two)
  have card := (LocalHamilton.local_data r two).1
  rw [Nat.card_eq_fintype_card] at card
  let _ : IsLocalRing (Oᵣ).toSubring := inferInstanceAs (IsLocalRing (Oᵣ))
  let _ : Fintype (ResidueField (Oᵣ).toSubring) := inferInstanceAs (Fintype κ)
  have : CharP (ResidueField (Oᵣ).toSubring) 2 := inferInstanceAs (CharP κ 2)
  have mem (x : Kᵣ) : x ∈ (Oᵣ).toSubring ↔ ‖x‖ ≤ 1 := by
    rw [Valued.toNormedField.norm_le_one_iff]
    rfl
  have red (x : Oᵣ) : residue (Oᵣ) x = 0 ↔ ‖x.val‖ < 1 :=
    (LocalHamilton.small r x).trans Valued.toNormedField.norm_lt_one_iff.symm
  exact red_exponent (O := (Oᵣ).toSubring) C mem red π ker card g

def reduction : ReductionAtTwo B r where
  K := unitary A
  compact := by
    have := proper h
    exact compact_unitary
  E := (redUnits π).range
  q := lift h
  cont := lift_ct h
  norm := lift_norm h
  p := (redUnits π).rangeRestrict
  onto := (redUnits π).rangeRestrict_surjective
  lim := red_limit π ker (small h two)
  dual := SimpleTrace.norm_one _ (exponent h two π ker)


end DivisionReduction

end FiniteIsometries
end
end ACSP.Arithmetic

