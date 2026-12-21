import ACSP.NarrowRepresentatives
import ACSP.CompletedResidue

/-! # The order of a quotient of the completed local ring -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
open IsLocalRing IsDiscreteValuationRing LocalGroups
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
variable (v : HeightOneSpectrum (𝓞 F))
local notation "O" => (v.adicCompletionIntegers F)
local notation "L" => (v.adicCompletion F)

theorem principal_order {a : O} (h : a ≠ 0) :
    Nat.card (O ⧸ Ideal.span {a}) = Nat.card (ResidueField O) ^ (addVal O a).toNat := by
  have eq : Ideal.span {a} = maximalIdeal O ^ (addVal O a).toNat := by
    obtain ⟨π,hπ⟩ := exists_irreducible O
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow]
    ext x
    rw [Ideal.mem_span_singleton,Ideal.mem_span_singleton,← addVal_le_iff_dvd,
      ← addVal_le_iff_dvd,hπ.addVal_pow,ENat.natCast_toNat (mt addVal_eq_top_iff.mp h)]
  rw [eq,← Submodule.cardQuot_apply,cardQuot_pow_of_prime (not_a_field O)]
  rfl

theorem principal_finite {a : O} (h : a ≠ 0) : Finite (O ⧸ Ideal.span {a}) := by
  apply Nat.finite_of_card_ne_zero
  rw [principal_order v h]
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Finite.of_equiv _ (LocalHamilton.residueEquiv v).toEquiv
  exact pow_ne_zero _ Nat.card_pos.ne'

def twoWeight : ℕ :=
  if (2 : 𝓞 F) ∈ v.asIdeal then v.asIdeal.inertiaDeg ℤ * v.asIdeal.ramificationIdx ℤ else 0

theorem two_order :
    Nat.card (O ⧸ Ideal.span {(2:O)}) = 2 ^ twoWeight v := by
  have : CharZero O := (algebraMap O L).charZero
  unfold twoWeight
  split
  · rename_i hv
    obtain ⟨q,e⟩ := LocalHamilton.local_data v hv
    rw [principal_order v two_ne_zero,q,e,pow_mul]
  rename_i hv
  have ne : residue O 2 ≠ 0 := by
    simpa only [LocalHamilton.reduce,RingHom.comp_apply,map_ofNat] using
      mt (LocalHamilton.reduce_zero v 2).mp hv
  have u := (residue_ne_zero_iff_isUnit _).mp ne
  rw [Ideal.span_singleton_eq_top.mpr u,← Submodule.cardQuot_apply]
  simp

end
end ACSP.QuadraticForms
