import ACSP.CompletedSplitting
import ACSP.RowTopology
import ACSP.LargeReflection

/-! # The local symplectic group acting on the two rows of each quaternion -/
namespace ACSP.Hermitian.QuaternionModel.Place
open NumberField IsDedekindDomain Auxiliary Topology Matrix Module SplitUnitary Sp
open scoped Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation

variable {F D : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] {B : QuaternionModel F D} {p : ℕ} [Fact p.Prime] (x : Place B ℚ_[p])
local notation "Kv" => x.prime.adicCompletion F
local notation "ι" => algebraMap F (x.prime.adicCompletion F)

variable {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ)
local notation "H" => hermitian (localDiagonal d ι) (B.localModel ι)
local notation "G" => gramMatrix (localDiagonal d x.σ)
local notation "b" => Pi.basisFun (B.completed x.prime) (I)

theorem completed_gram (i j : I) :
    x.completedSplit ((H).h (b i) (b j)) = diagonalPair ((G).val i j) ((G).val j i) := by
  rw [← basis_map (B.toLocal ι) i,← basis_map (B.toLocal ι) j,
    B.local_form,x.completedSplit_rat,← B.local_form d x.σ,basis_map,basis_map]
  exact (B.localModel x.σ).split_gram _ x.δ i j

def completedRows : RowModel H ℚ_[p] (I) :=
  SplitUnitary.model x.completedSplit b G H x.completedSplit_adj (x.completed_gram d)

theorem rows_embedding : IsEmbedding (fun g : GroupSp (I) ℚ_[p] =>
    (((x.completedRows d).equiv g).val : (I → B.completed x.prime) → _)) := by
  apply model_embedding x.completedSplit b G H x.completedSplit_adj
    (x.completed_gram d) x.continuous_split x.continuous_split_symm
  · rw [Pi.basisFun_equivFun]
    exact continuous_id
  rw [Pi.basisFun_equivFun]
  exact continuous_id

theorem rows_rational (a : I → D) :
    (x.completedRows d).rows (B.toLocal ι ∘ a) =
      (x.rowsAt d).rows (B.toLocal x.σ ∘ a) := by
  funext r l
  change row x.completedSplit b G _ r l = row x.δ.toRingEquiv (Pi.basisFun (B.Local x.σ) I) G (B.toLocal x.σ ∘ a) r l
  rcases l with i | i
  · rw [row_left,row_left]
    exact congrArg (fun y : Two ℚ_[p] => y r 0) (x.completedSplit_rat (a i))
  rw [row_right,row_right]
  exact congrArg (fun y : Two ℚ_[p] => (localDiagonal d x.σ i).val * y r 1)
    (x.completedSplit_rat (a i))

theorem rows_scalar (g : (B.hermitian d).group) :
    (x.completedRows d).equiv (x.splitMap d g) = B.localGroup d ι g := by
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  apply (b).ext
  intro i
  change ((x.completedRows d).action (x.splitMap d g)).val (b i) =
    (B.localGroup d ι g).val (b i)
  rw [← basis_map (B.toLocal ι) i]
  apply (x.completedRows d).rows.injective
  funext r
  have e : (x.rowsAt d).action (x.splitMap d g) = B.localGroup d x.σ g :=
    (x.rowsAt d).equiv.apply_symm_apply _
  rw [RowModel.action_rows,x.rows_rational,← RowModel.action_rows,e]
  unfold localGroup
  rw [extendGroup_point,extendGroup_point,x.rows_rational]

end
end ACSP.Hermitian.QuaternionModel.Place
