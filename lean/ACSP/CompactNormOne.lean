import ACSP.NormOneBox

/-!
# Compactness of the quotient of the finite norm-one adeles

For each of the finitely many possible norms of a small quaternion b,
choose a representative t with the same norm. Multiplication by b/t
on the right preserves the coset and puts the adele in a compact set.
-/
namespace ACSP.Arithmetic
open Topology Filter Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D} {L : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {P : LocalGroups.LocalNorms (F := F) L}
local notation "Pl" => HeightOneSpectrum (𝓞 F)

namespace LocalAlgebras
variable (J : LocalAlgebras B P)

omit [NumberField F] in
theorem equal_norm {b t : Dˣ} (eq : B.nrd b.val = B.nrd t.val) :
    ∃ u : unitary D, Unitary.toUnits u * t = b := by
  have hn : B.normUnits (b * t⁻¹) = 1 := by
    rw [map_mul,map_inv,mul_inv_eq_one]
    exact Units.ext eq
  have h : (b * t⁻¹).val * star (b * t⁻¹).val = 1 := by
    rw [← B.nrd_scalar,show B.nrd (b * t⁻¹).val = 1 from congrArg Units.val hn,map_one]
  let u : unitary D := ⟨_,Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h,h⟩⟩
  exact ⟨u,by rw [show Unitary.toUnits u = b * t⁻¹ from Units.ext rfl,inv_mul_cancel_right]⟩

theorem compact_normOne : CompactSpace (P.norms.ν.ker ⧸ J.points.normOne.range) := by
  classical
  let S := NormValues.candidates B ∩ Set.range (fun t : Dˣ => B.nrd t.val)
  have fin : S.Finite := (NormValues.finite B).inter_of_left _
  have : Finite S := fin.to_subtype
  choose t ht using fun r : S => r.property.2
  let W := ⋃ r : S, J.regionOne (t r)
  have compact : IsCompact W := isCompact_iUnion fun r => J.compact_regionOne (t r)
  let π := (QuotientGroup.mk : P.norms.ν.ker → P.norms.ν.ker ⧸ J.points.normOne.range)
  have all : Set.univ ⊆ π '' W := by
    intro q _
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b,hb,int⟩ := J.small_quaternion x
    let r : S := ⟨B.nrd b.val,hb,b,rfl⟩
    obtain ⟨u,hu⟩ := equal_norm (B := B) (b := b) (t := t r) (ht r).symm
    refine ⟨x * J.points.normOne u,Set.mem_iUnion.mpr ⟨r,J.mem_regionOne _ _ ?_⟩,?_⟩
    · intro v
      change integralCoefficients B v (J.model v (x.val v * J.rational v (Unitary.toUnits u) *
        J.rational v (t r))).val
      rw [mul_assoc,← map_mul,hu]
      exact int v
    · symm
      apply QuotientGroup.eq.mpr
      rw [inv_mul_cancel_left]
      exact ⟨u,rfl⟩
  exact ⟨(Set.eq_univ_of_univ_subset all) ▸ compact.image
    (show Continuous π from QuotientGroup.continuous_mk)⟩

end LocalAlgebras
end
end ACSP.Arithmetic
