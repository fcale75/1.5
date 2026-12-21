import ACSP.ContractSplitPrime

/-! # Distinct embeddings over the base field give distinct primes -/
namespace ACSP.TwoLines
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
noncomputable section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {v : HeightOneSpectrum (𝓞 F)}
local notation "K" => v.adicCompletion F
local notation "O" => v.adicCompletionIntegers F
local notation "ι" => algebraMap (𝓞 L) L
attribute [local instance] Hermitian.PrimeTopology.charZero

namespace SplitEmbedding
variable (f : L →+* v.adicCompletion F) (two : (2 : 𝓞 F) ∈ v.asIdeal)


include two in
theorem distinct [Algebra F L] (g : L →+* (K))
    (hf : ∀ a, f (algebraMap F L a) = algebraMap F (K) a)
    (hg : ∀ a, g (algebraMap F L a) = algebraMap F (K) a) (ne : f ≠ g) :
    place f two ≠ place g two := by
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ g x := Function.ne_iff.mp fun h => ne (DFunLike.ext' h)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (dist_pos.mpr hx) (small two)
  have pos : 0 < ‖(2 : K)‖^n := pow_pos (norm_pos_iff.mpr two_ne_zero) _
  obtain ⟨b,hb⟩ := (denseRange_algebraMap F v).exists_dist_lt (g x) pos
  have big : ‖(2 : K)‖^n < dist (f x) (algebraMap F (K) b) := by
    have le := IsUltrametricDist.dist_triangle_max (f x) (algebraMap F (K) b) (g x)
    rw [dist_comm (g x)] at hb
    exact (lt_max_iff.mp (hn.trans_le le)).resolve_right hb.not_gt
  apply separate f two (x := (x - algebraMap F L b) / (2:L)^n)
  · rw [map_div₀,map_sub,map_pow,map_ofNat,hf,norm_div,norm_pow,one_lt_div pos,← dist_eq_norm]
    exact big
  rw [map_div₀,map_sub,map_pow,map_ofNat,hg,norm_div,norm_pow,div_lt_one pos,← dist_eq_norm]
  exact hb

include two in
theorem moved [Algebra F L] (σ : L ≃+* L)
    (hf : ∀ a, f (algebraMap F L a) = algebraMap F (K) a)
    (fix : ∀ a, σ (algebraMap F L a) = algebraMap F L a)
    (ne : ∃ x, σ x ≠ x) :
    PrimeGenerator.conjugatePrime σ (place f two) ≠ place f two := by
  have eq : PrimeGenerator.conjugatePrime σ (place f two) =
      place (f.comp σ.toRingHom) two := by
    apply HeightOneSpectrum.ext
    ext x
    change RingOfIntegers.mapRingEquiv σ x ∈ ideal f ↔ x ∈ ideal (f.comp σ.toRingHom)
    rw [mem,mem]
    rfl
  rw [eq]
  apply distinct (f.comp σ.toRingHom) two f (fun a => ?_) hf
  · obtain ⟨x,h⟩ := ne
    exact fun e => h (f.injective (DFunLike.congr_fun e x))
  change f (σ _) = _
  rw [fix,hf]

end SplitEmbedding
end
end ACSP.TwoLines
