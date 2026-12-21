import ACSP.GlobalFrobenius
import ACSP.DegreeOneChebotarev

/-! # Choosing Frobenius at all finite places given the Chebotarev bound -/
namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Arithmetic.FiniteIsometries
noncomputable section
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)


theorem finite_class {frob : Pl → Galois F} (ch : (Counting.byNorm F).Chebotarev frob)
    (S : Set Pl) (fin : S.Finite) (N : OpenNormalSubgroup (Galois F)) (g : Galois F) :
    ∃ v ∉ S, ∃ h, IsConj h (frob v) ∧ g⁻¹*h ∈ N := by
  let K := N.toOpenSubgroup.toSubgroup
  have : K.Normal := N.isNormal'
  have : Finite (Galois F ⧸ K) := K.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  let _ : DiscreteTopology (Galois F ⧸ K) := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen
  let p := QuotientGroup.mk' K
  have lc : IsLocallyConstant p :=
    (IsLocallyConstant.of_discrete id).comp_continuous (show Continuous p from QuotientGroup.continuous_mk)
  have onto := QuotientGroup.mk'_surjective K
  obtain ⟨v,_,out,conj⟩ := ch.degree_one_class p onto lc (p g) (fin.image below)
  obtain ⟨a,ha⟩ := isConj_iff.mp conj
  obtain ⟨b,hb⟩ := onto a
  let x := b * frob v * b⁻¹
  have eq : p x = p g := by unfold x; rw [map_mul,map_mul,map_inv,hb]; exact ha
  exact ⟨v,fun h => out ⟨v,h,rfl⟩,x,(isConj_iff.mpr ⟨b,rfl⟩).symm,
    (QuotientGroup.eq.mp eq.symm : g⁻¹*x ∈ K)⟩

variable (ch : (Counting.byNorm F).Chebotarev frobeniusAt)

def primes : FrobeniusPlaces F where
  frob := frobeniusAt
  chebotarev := finite_class ch
  embed v := (embeddingAt v).toRingHom
  base v x := (embeddingAt v).commutes x
  lift := localAt
  action := embedding_action

theorem primes_arithmetic : (primes ch).arithmetic :=
  fun v => (arithmetic_lift v).choose_spec

end
end ACSP.FiniteIdeles
