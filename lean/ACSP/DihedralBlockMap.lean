import ACSP.DihedralSplitClosure
import ACSP.DihedralFrameInverse

/-! # An integral two by two block as an element of the completed quaternion algebra -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {D : Type} [DivisionRing D] [StarRing D] [Algebra ℚ D]
    {p : ℕ} [Fact p.Prime]
open NumberField IsDedekindDomain Topology Arithmetic QuaternionModel
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper
variable (B : QuaternionModel ℚ D) (v : HeightOneSpectrum (𝓞 ℚ))
local notation "Kᵥ" => v.adicCompletion ℚ
local notation "Oᵥ" => v.adicCompletionIntegers ℚ
local notation "Dᵥ" => B.completed v
namespace Coordinates


variable {B v} (Y : SplitChart B v p)
local notation "M" => Matrix (Fin 2) (Fin 2) ℤ_[p]

def blockMap : M →+* Dᵥ := Y.δ.symm.toRingHom.comp (scalarMatrix p)

theorem split_block (x : M) : Y.δ (blockMap Y x) = scalarMatrix p x :=
  Y.δ.apply_symm_apply _

theorem block_injective : Function.Injective (blockMap Y) :=
  Y.δ.symm.injective.comp scalarMatrix_injective

theorem block_continuous : Continuous (blockMap Y) :=
  Y.ci.comp continuous_scalarMatrix

theorem block_adjugate (x : M) : star (blockMap Y x) = blockMap Y x.adjugate := by
  apply Y.δ.injective
  rw [Y.adj,split_block,split_block,scalarMatrix,RingHom.map_adjugate]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem block_embedding :
    IsClosedEmbedding ((blockMap Y).mapMatrix (m := I)) := by
  have : CompactSpace (Matrix I I M) :=
    inferInstanceAs (CompactSpace (I → I → Fin 2 → Fin 2 → ℤ_[p]))
  have ct : Continuous ((blockMap Y).mapMatrix (m := I)) :=
    continuous_id.matrix_map (block_continuous Y)
  apply ct.isClosedEmbedding
  intro x y eq
  exact Matrix.ext fun i j => block_injective Y (congrArg (fun z : Matrix I I (Dᵥ) => z i j) eq)

variable {r : ℕ} {U : AuxiliaryOrder D r} [Fact U.p.Prime]
    (T : AuxiliaryOrder.IntegralSplit U) (Z : SplitChart B v U.p)
    (agree : ∀ x : U.S, scalarMatrix U.p (T.matrix x) = Z.rational x)

include agree in
theorem block_rational (x : U.S) : blockMap Z (T.matrix x) = localMap B v x := by
  apply Z.δ.injective
  rw [split_block]
  exact agree x

include agree in
theorem block_range (x : Dᵥ) :
    x ∈ completedOrder B v U.S ↔ ∃ y, blockMap Z y = x := by
  rw [completed_split B v T Z agree]
  exact exists_congr fun y => by rw [← split_block Z y,Z.δ.injective.eq_iff]
end Coordinates
end
end ACSP.Hermitian.Orders
