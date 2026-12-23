import ACSP.HurwitzPrimeEmbedding

/-! # The higher ranks given the two reduction kernels and an odd normalizer -/
namespace ACSP.Hurwitz.Arithmetic
open NumberField IsDedekindDomain HeightOneSpectrum Module
open LevelSpace Words Sp Sp.Parameter.Depth FiniteModel
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] {δ : S →* G} {U : OpenSubgroup G}
    (gen : ACSP.Arithmetic.Generated δ) (data : FirstActions) (cover : HoroballCover)

include gen data

set_option maxHeartbeats 2600000 in
theorem matched_three
    (D : Tower δ U (Fin 3) ((primeAt 3).adicCompletionIntegers ℚ).toSubring)
    (M : FirstReduction (integralThree cover) D (generator_mem _ (primeUnit_value 3)))
    (first : FromFirst (primeAt 3) (primeUnit_value 3) D BinaryClosure)
    (normal : OddNormalizer (primeAt 3) D) (j : ℕ) (pos : 0 < j) :
    binaryRank (D.gamma (generator_mem _ (primeUnit_value 3)) j) =
      28 * 27^(j-1) := by
  obtain ⟨e⟩ := prime_embedding 3 D gen (by decide) M
  let l := firstProjective M cover gammaThree
    (level_preimage _ (third_root omegaThree) (projective3 quotientThree))
  exact tower_three (primeAt 3) (primeUnit_value 3) D gen data first normal
    (primeAt_norm 3) l e j pos

set_option maxHeartbeats 2600000 in
theorem matched_five
    (D : Tower δ U (Fin 3) ((primeAt 5).adicCompletionIntegers ℚ).toSubring)
    (M : FirstReduction (integralFive cover) D (generator_mem _ (primeUnit_value 5)))
    (first : FromFirst (primeAt 5) (primeUnit_value 5) D BinaryClosure)
    (normal : OddNormalizer (primeAt 5) D) (j : ℕ) (pos : 0 < j) :
    binaryRank (D.gamma (generator_mem _ (primeUnit_value 5)) j) =
      126 * 125^(j-1) + 2 := by
  obtain ⟨e⟩ := prime_embedding 5 D gen (by decide) M
  let l := firstProjective M cover gammaFive
    (level_preimage _ (third_root omegaThree) (projective5 quotientFive))
  exact tower_five (primeAt 5) (primeUnit_value 5) D gen data first normal
    (primeAt_norm 5) l e j pos

end
end ACSP.Hurwitz.Arithmetic
