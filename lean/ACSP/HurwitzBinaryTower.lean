import ACSP.HurwitzFirstEmbedding
import ACSP.DepthRationalFirst

/-! # Binary cohomology and the character dimensions at each arithmetic level -/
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

include gen in
theorem binary_tower [TotallyDisconnectedSpace G] (k : Type) [Field k] [CharP k 2] (j : ℕ) :
    hOne v p D k j = binaryRank (N₀ j) := by
  have := ACSP.Arithmetic.Generated.fg δ U D.compact gen
  have := D.finite (k := ZMod 2) (generator_mem v p) j
  let e := cohomHom (N₀ j) (ZMod 2)
  have : FiniteDimensional (ZMod 2) (LevelSpace.Space (ZMod 2) (N₀ j)) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  exact (cohomHom (N₀ j) k).finrank_eq.trans (character_dimension k (N₀ j))

end
end ACSP.Hurwitz.Arithmetic
