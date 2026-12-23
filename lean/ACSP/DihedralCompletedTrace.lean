import ACSP.CompletedRows
import ACSP.HurwitzLocalTrace

/-! # The trace of a symplectic matrix in completed quaternion coordinates -/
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

local notation "R₀" => x.completedRows d
local notation "a₀" => localDiagonal d x.σ
theorem completed_basis_left (i : I) : (R₀).rows (b i) 0 = Pi.single (.inl i) 1 := by
  funext j
  change row x.completedSplit (Pi.basisFun (B.completed x.prime) I) (G) (b i) 0 j = _
  cases j with
  | inl j =>
    rw [row_left]
    by_cases h : j = i
    · subst j
      simp
    simp [h]
  | inr j =>
    rw [row_right]
    by_cases h : j = i
    · subst j
      simp
    simp [h]

theorem completed_basis_right (i : I) :
    (R₀).rows (b i) 1 = (a₀ i).val • Pi.single (.inr i) 1 := by
  funext j
  change row x.completedSplit (Pi.basisFun (B.completed x.prime) I) (G) (b i) 1 j = _
  cases j with
  | inl j =>
    rw [row_left]
    by_cases h : j = i
    · subst j
      simp
    simp [h]
  | inr j =>
    rw [row_right]
    by_cases h : j = i
    · subst j
      simp
    simp [h]

set_option maxHeartbeats 1200000 in
theorem completed_trace (g : GroupSp I ℚ_[p]) :
    g.val.trace = 2 * ∑ i, x.field (((R₀).equiv g).val (b i) i).re := by
  rw [trace,Fintype.sum_sum_type,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let y := ((R₀).equiv g).val (b i)
  have l : x.completedSplit (y i) 0 0 = g.val (.inl i) (.inl i) := by
    have h := congrFun ((R₀).action_rows g (b i) 0) (.inl i)
    rw [completed_basis_left,act,mulVec_single_one] at h
    exact (row_left x.completedSplit (a₀) y 0 i).symm.trans h
  have r : x.completedSplit (y i) 1 1 = g.val (.inr i) (.inr i) := by
    have h := congrFun ((R₀).action_rows g (b i) 1) (.inr i)
    rw [completed_basis_right,act,mulVec_smul,mulVec_single_one,Pi.smul_apply,smul_eq_mul] at h
    exact mul_left_cancel₀ ((a₀) i).ne_zero ((row_right x.completedSplit (a₀) y 1 i).symm.trans h)
  rw [diag_apply,diag_apply,← l,← r]
  have eq : (x.completedSplit (y i)).trace = 2 * x.field (y i).re :=
    ACSP.Hurwitz.Arithmetic.LocalOrder.quaternion_trace x.δ x.adj (x.changeField (y i))
  rw [trace,Fin.sum_univ_two,diag_apply,diag_apply] at eq
  exact eq

end
end ACSP.Hermitian.QuaternionModel.Place
