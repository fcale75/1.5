import ACSP.ExceptionalIndex
import ACSP.ConjugateGenerator
import ACSP.IntegralAdeles

/-! # The exceptional factors are the actual local unit groups -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic
noncomputable section
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "ι" => algebraMap (𝓞 E) E


open IsLocalRing
namespace Exceptional
variable (q : HeightOneSpectrum (𝓞 E))
local notation "O" => q.adicCompletionIntegers E

theorem compact_principal : CompactSpace (modPrime (O)).ker := by
  have := FiniteIdeles.local_compact q
  have : CompactSpace (O)ˣ := (Units.isClosedEmbedding_embedProduct (α := ↥(O))).compactSpace
  have op : IsOpen (maximalIdeal (O) : Set (O)) := by
    simpa only [pow_one] using (isAdic_iff.mp (LocalHamilton.adic q)).1 1
  have eq : ((modPrime (O)).ker : Set (O)ˣ) =
      (fun u : (O)ˣ => u.val - 1) ⁻¹' (maximalIdeal (O) : Set (O)) := by
    ext u
    change u ∈ (modPrime (O)).ker ↔ u.val-1 ∈ maximalIdeal (O)
    rw [principal,← residue_eq_zero_iff,map_sub,map_one,sub_eq_zero]
  have h : IsOpen ((modPrime (O)).ker : Set (O)ˣ) := by
    rw [eq]
    exact op.preimage (Units.continuous_val.sub continuous_const)
  exact isCompact_iff_compactSpace.mp ((modPrime (O)).ker.isClosed_of_isOpen h).isCompact

theorem orders_at (good : (p : 𝓞 E) ∉ q.asIdeal) (N : Subgroup (modPrime (O)).ker)
    (normal : N.Normal) (op : IsOpen (N : Set (modPrime (O)).ker)) : ¬p ∣ N.index := by
  have := LocalHamilton.henselian q
  have := compact_principal q
  have : Finite ((modPrime (O)).ker ⧸ N) := Subgroup.quotient_finite_of_isOpen N op
  have nz : (p : ResidueField (O)) ≠ 0 := by
    have h := mt (LocalHamilton.reduce_zero q (p : 𝓞 E)).mp good
    rwa [map_natCast] at h
  exact index (principal_power nz) N

def atPrime (good : (p : 𝓞 E) ∉ q.asIdeal) (u : (O)ˣ) : Exceptional p :=
  have : Finite (ResidueField (O)) := Finite.of_surjective _ (LocalHamilton.residueEquiv q).surjective
  { U := (O)ˣ
    F := (ResidueField (O))ˣ
    red := modPrime (O)
    orders := orders_at q good
    value := u }

end Exceptional
end
end ACSP.TwoLines
