import ACSP.FiniteNormValues

/-! # Integral translates with only finitely many possible norms -/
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

theorem translated_norm (x : P.norms.ν.ker) (b : Dˣ) (v : Pl) :
    algebraMap F (v.adicCompletion F) (B.nrd b.val) =
      ((J.model v (x.val v * J.rational v b)).val *
        star (J.model v (x.val v * J.rational v b)).val).re := by
  have one : P.norms.n v (x.val v) = 1 := by
    rw [← P.norms.at_place,MonoidHom.mem_ker.mp x.property,map_one]
  rw [← J.norm,map_mul,one,one_mul,J.norm_rational]
  rfl

theorem small_quaternion (x : P.norms.ν.ker) :
    ∃ b : Dˣ, B.nrd b.val ∈ NormValues.candidates B ∧ ∀ v : Pl,
      integralCoefficients B v (J.model v (x.val v * J.rational v b)).val := by
  obtain ⟨s,hs⟩ := J.basis x
  obtain ⟨u,nz,h⟩ := SmallVector.small s
  let y := s.val *ᵥ (algebraMap (𝓞 F) F ∘ u)
  let b := Units.mk0 (B.vector y) ((map_ne_zero_iff _ B.vector.injective).mpr nz)
  have hint (v : Pl) : integralCoefficients B v
      (J.model v (x.val v * J.rational v b)).val := by
    rw [map_mul,J.rational_apply,Units.val_mul]
    exact hs u v
  exact ⟨b,⟨fun v => ⟨_,hint v,J.translated_norm x b v⟩,
    NormValues.bounded B y h⟩,hint⟩

end LocalAlgebras
end
end ACSP.Arithmetic
