import ACSP.HurwitzBinaryTower
import ACSP.HurwitzFirstActions

/-! # Higher binary ranks from the comparison of the first-level actions

The remaining comparisons are an identification at the first level,
the compatible actions on characters, and the odd normalizing similitude.
-/
namespace ACSP.Hurwitz.Arithmetic
open NumberField IsDedekindDomain HeightOneSpectrum Module
open LevelSpace Words Sp Sp.Parameter.Depth
noncomputable section
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper Kernel.conjugation Kernel.conjugation_continuous Sp.symplectic_topology
variable (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => ValuationSubring.toSubring (v.adicCompletionIntegers ℚ)
variable {π : (v.adicCompletion ℚ)ˣ}
    (p : Valued.v π.val = WithZero.exp (-1 : ℤ))
    {S G : Type} [Group S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {δ : S →* G} {U : OpenSubgroup G}
    (D : Tower δ U (Fin 3) (v.adicCompletionIntegers ℚ).toSubring)
    (gen : ACSP.Arithmetic.Generated δ)
local notation "N₀" j:max => D.gamma (generator_mem v p) j
variable [T2Space G] [TotallyDisconnectedSpace G]
    (data : FirstActions) (first : FromFirst v p D BinaryClosure)
    (normal : OddNormalizer v D)
local notation "ρ₀" => D.representation BinaryClosure
local notation "B₀" => fixedSpace (Oᵥ) (π.val^1) (ρ₀)

include gen data first normal

set_option maxHeartbeats 2200000 in
theorem tower_three (norm : Ideal.absNorm v.asIdeal = 3)
    (level : (N₀ 1) ≃* gammaThree)
    (action : FirstEmbedding canonicalThree (ρ₀) (B₀)) (j : ℕ) (pos : 0 < j) :
    binaryRank (N₀ j) = 28 * 27^(j-1) := by
  have init := (binary_tower v p D gen BinaryClosure 1).trans
    ((binaryRank_equiv level).trans data.rank₃)
  have unit : ((3 : ℕ) : BinaryClosure) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff BinaryClosure 2]
    decide
  have two := action.two unit data.move₃
  rw [← binary_tower v p D gen BinaryClosure j]
  exact FromFirst.three v p D first normal two norm init j pos

set_option maxHeartbeats 2200000 in
theorem tower_five (norm : Ideal.absNorm v.asIdeal = 5)
    (level : (N₀ 1) ≃* gammaFive)
    (action : FirstEmbedding canonicalFive (ρ₀) (B₀)) (j : ℕ) (pos : 0 < j) :
    binaryRank (N₀ j) = 126 * 125^(j-1) + 2 := by
  have init := (binary_tower v p D gen BinaryClosure 1).trans
    ((binaryRank_equiv level).trans data.rank₅)
  have unit : ((5 : ℕ) : BinaryClosure) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff BinaryClosure 2]
    decide
  have two := action.two unit data.move₅
  rw [← binary_tower v p D gen BinaryClosure j]
  exact FromFirst.five v p D first normal two norm init j pos

end
end ACSP.Hurwitz.Arithmetic
