import ACSP.OddTowerSplitChart
import ACSP.SecondSplitting
import ACSP.BlockIntegral
import ACSP.HamiltonBox

/-! # The local block inclusion agrees with the adelic inclusion -/
namespace ACSP.Arithmetic.FiniteIsometries
open Hermitian Hermitian.QuaternionModel NumberField IsDedekindDomain HeightOneSpectrum
open Topology Filter HamiltonSplit Sp
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable {F D : Type} [Field F] [NumberField F] [DivisionRing D]
    [StarRing D] [Algebra F D] {B : QuaternionModel F D}
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {v : HeightOneSpectrum (𝓞 F)} (c : Integral B v)
local notation "Kᵥ" => v.adicCompletion F

open SplitUnitary
open scoped Quaternion
theorem rows_cont {K : Type} [NontriviallyNormedField K] [CompleteSpace K] {b e : K}
    (δ : ℍ[K,b,e] ≃ₐ[K] Two K) : Continuous δ ∧ Continuous δ.symm :=
  ⟨δ.toLinearEquiv.toContinuousLinearEquiv.continuous,
    δ.symm.toLinearEquiv.toContinuousLinearEquiv.continuous⟩


def splitRows : SplitAtPlace B (v.adicCompletion F) :=
  ⟨algebraMap F (v.adicCompletion F),c.δ,c.adj⟩

def splitFactor (d : I → Fˣ) : (groups B d).Place (GroupSp I Kᵥ) :=
  ⟨v,LocalIsometry.splitChart (B.localModel (algebraMap F Kᵥ))
    (localDiagonal d (algebraMap F Kᵥ)) c.δ c.adj
      (rows_cont c.δ).1 (rows_cont c.δ).2⟩

theorem split_rational (d : I → Fˣ) (g : (B.hermitian d).group) :
    (splitFactor c d).factor.proj (diagonal B d g) = (splitRows c).splitMap d g := by
  change ((splitRows c).rowsAt d).equiv.symm
    ((factors B d).model v ((factors B d).loc v g)) = _
  rw [IsometryFactors.loc_apply]
  rfl

variable (B) (d : I ⊕ J → Fˣ)

def blockInclusion : LocalGroups.Inclusion (groups B (d ∘ Sum.inl)) (groups B d) :=
  (factors B (d ∘ Sum.inl)).inclusion (factors B d) (standard B _) (standard B d)

theorem block_diagonal (g : (B.hermitian (d ∘ Sum.inl)).group) :
    diagonal B d (B.block d g) = (blockInclusion B d).hom (diagonal B (d ∘ Sum.inl) g) :=
  ((factors B (d ∘ Sum.inl)).diagonal_block (factors B d) (standard B _) (standard B d) g).symm

variable {B}

theorem split_incl (g : GroupSp I Kᵥ) :
    (blockInclusion B d).hom ((splitFactor c (d ∘ Sum.inl)).factor.incl g) =
      (splitFactor c d).factor.incl ((splitRows c).splitBlock d g) := by
  let S := factors B (d ∘ Sum.inl)
  let T := factors B d
  let b : (groups B (d ∘ Sum.inl)).G v := (splitFactor c (d ∘ Sum.inl)).chart g
  change (blockInclusion B d).hom (((groups B (d ∘ Sum.inl)).factor v).incl b) =
    ((groups B d).factor v).incl ((splitFactor c d).chart _)
  erw [LocalGroups.Inclusion.single]
  apply congrArg ((groups B d).factor v).incl
  apply (T.model v).injective
  change T.model v (S.block T v b) = _
  rw [IsometryFactors.block_apply]
  exact ((splitRows c).splitBlock_apply d g).symm

theorem split_part (b : (groups B (d ∘ Sum.inl)).H) :
    let l := (splitFactor c (d ∘ Sum.inl)).factor
    (blockInclusion B d).hom (l.incl (l.proj b)) =
      (splitFactor c d).factor.part ((blockInclusion B d).hom b) := by
  let e := blockInclusion B d
  let X := splitFactor c (d ∘ Sum.inl)
  let Y := splitFactor c d
  change e.hom (((groups B (d ∘ Sum.inl)).factor v).incl (X.chart (X.chart.symm (b v)))) =
    ((groups B d).factor v).incl (Y.chart (Y.chart.symm (e.hom b v)))
  erw [ContinuousMulEquiv.apply_symm_apply,ContinuousMulEquiv.apply_symm_apply,
    LocalGroups.Inclusion.single]
  rfl

end
end ACSP.Arithmetic.FiniteIsometries
