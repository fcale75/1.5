import ACSP.ReductionSplitMap

/-!
# Reduction of the split compact group above two

For each splitting use the copy of SL₂ over the completed integers.
Conjugation is trivial after reduction for all quaternions sufficiently
close to 1. Squaring takes the principal congruence group at depth n
into the one at depth n+1.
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

open FiniteIdeles

local notation "Oᵣ" => r.adicCompletionIntegers F
local notation "Ωᵣ" => AlgebraicClosure (r.adicCompletion F)


open IsLocalRing
namespace SplitReduction
variable (δ : B.completed r ≃ₐ[r.adicCompletion F] Two (r.adicCompletion F))
    (adj : ∀ x, δ (star x) = adjugate (δ x))
local notation "G" => SpecialLinearGroup (Fin 2) (r.adicCompletionIntegers F)
local notation "π" => residue (r.adicCompletionIntegers F)
local notation "κ" => ResidueField (r.adicCompletionIntegers F)

variable (two : (2 : 𝓞 F) ∈ r.asIdeal)

include two in
theorem two_mem : (2 : Oᵣ) ∈ maximalIdeal (Oᵣ) := by
  rw [← residue_eq_zero_iff]
  simpa only [map_ofNat] using (LocalHamilton.reduce_zero r 2).mpr two

include two in
theorem dual (g : SL κ) :
    IsConj ((g ^ (2^r.asIdeal.inertiaDeg ℤ : ℕ))^2) ((g⁻¹)^2) := by
  have := Ring.HasFiniteQuotients.finiteQuotient r.ne_bot
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv r).toEquiv
  let _ := Fintype.ofFinite κ
  have : CharP κ 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [map_ofNat,Nat.cast_ofNat] using (LocalHamilton.reduce_zero r 2).mpr two)
  have h := (LocalHamilton.local_data r two).1
  rw [Nat.card_eq_fintype_card] at h
  rw [← h]
  exact SimpleTrace.conjugate_power g

def reduction : ReductionAtTwo B r where
  K := G
  compact := by
    have := FiniteIdeles.local_compact r
    exact SLReduction.compact
  E := SL κ
  q := lift δ
  cont := lift_ct δ
  norm := lift_norm δ adj
  p := SpecialLinearGroup.map π
  onto := SLReduction.lift
  lim := SLReduction.contract (LocalHamilton.adic r) (two_mem two)
  dual := dual two

theorem near : (reduction δ adj two).neighborhood 1 := by
  have h : Tendsto δ (𝓝 1) (𝓝 1) := by
    simpa only [map_one] using (ct δ).1.tendsto 1
  refine (h.eventually (SLReduction.close r)).mono ?_
  rintro x ⟨b,hb,red⟩ z rfl
  exact ⟨SLReduction.action b,lift_action δ b z hb,SLReduction.action_red b red⟩

theorem splitting (ns : ¬ B.divisionAt r) :
    ∃ δ : Dᵣ ≃ₐ[Kᵣ] Two Kᵣ, ∀ x, δ (star x) = adjugate (δ x) := by
  let C := B.localModel (algebraMap F Kᵣ)
  have na := (map_ne_zero (algebraMap F Kᵣ)).mpr B.first_ne
  have nb := (map_ne_zero (algebraMap F Kᵣ)).mpr B.second_ne
  obtain ⟨u,v,eq⟩ := (BinarySplit.norm_or_division C na).resolve_right ns
  exact ⟨BinarySplit.equiv u v eq na nb,BinarySplit.adjoint u v⟩

def atSplit (ns : ¬ B.divisionAt r) : ReductionAtTwo B r :=
  reduction (splitting ns).choose (splitting ns).choose_spec two

theorem atSplit_near (ns : ¬ B.divisionAt r) : (atSplit two ns).neighborhood 1 :=
  near _ _ two

end SplitReduction

end FiniteIsometries
end
end ACSP.Arithmetic

