import ACSP.CurveResidues

/-! # An integer selecting one local summand of a finite sum -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter Inversion Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
open HamiltonCurve
open scoped Classical
variable {k : Type} [Field k] [CharP k 2]

namespace Residues
open HeightOneSpectrum
variable (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "Oᵥ" => ringAt v
def embed (v : OddPlace F) : 𝓞 F →+* FieldAt v :=
  (algebraMap F (FieldAt v)).comp (algebraMap (𝓞 F) F)


theorem value_embed (a : 𝓞 F) :
    Valued.v (embed v a) = v.val.intValuation a := by
  rw [← valuation_of_algebraMap (K := F)]
  exact adicCompletion.valued_coe F v.val _

theorem kills_locally (x : Vec I Kᵥ) :
    ∃ n : ℕ, ∀ a ∈ v.val.asIdeal ^ n, embed v a • x ∈ standardGroup v := by
  obtain ⟨j,h⟩ := (eventually_inside v _ (standard_open v) {x} isCompact_singleton).exists
  have hx : j.n • x ∈ standardGroup v := h x rfl
  refine ⟨multiplicity v.val.asIdeal (Ideal.span {(j.n : 𝓞 F)}),fun a ha => ?_⟩
  have small : embed v a / (j.n : Kᵥ) ∈ Oᵥ := by
    change Valued.v (embed v a / (j.n : Kᵥ)) ≤ 1
    rw [Valuation.map_div,div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr j.cast_ne)),value_embed,
      ← map_natCast (embed v),value_embed,v.val.intValuation_eq_exp_neg_multiplicity
        (Nat.cast_ne_zero.mpr j.nz),intValuation_le_pow_iff_mem]
    exact ha
  intro i
  have mem := (Oᵥ).mul_mem small (hx i)
  rw [Pi.smul_apply,nsmul_eq_mul,← mul_assoc,div_mul_cancel₀ _ j.cast_ne] at mem
  exact mem

theorem separate_place (s : Finset (OddPlace F)) (x : ∀ t : OddPlace F, Vec I (FieldAt t)) :
    ∃ a : 𝓞 F, ∀ t ∈ s,
      embed t (a - if t = v then 1 else 0) • x t ∈ standardGroup t := by
  choose n h using fun t => kills_locally t (x t)
  obtain ⟨a,ha⟩ := exists_forall_sub_mem_ideal (s := s) (fun t => t.val.asIdeal)
    n (fun t _ => t.val.prime)
    (fun _ _ _ _ ne eq => ne (Subtype.ext (asIdeal_injective eq)))
    (fun t => if t.val = v then 1 else 0)
  exact ⟨a,fun t ht => h t _ (ha t ht)⟩


end Residues

end
end ACSP.Arithmetic.HamiltonSplit

