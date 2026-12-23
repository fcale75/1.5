import ACSP.DepthScaleRows

/-! # The symplectic multiplier is the Hermitian multiplier -/
namespace ACSP.Hermitian.RowModel
open Matrix Sp
open scoped Matrix
noncomputable section
variable {P D V I : Type*} [Field P] [Ring D] [StarRing D] [AddCommGroup V]
    [Module D V] [Fintype I] [DecidableEq I] {H : Form D V}
    (R : RowModel H P I) (T : V ≃ₗ[D] V)
variable [Algebra P D]

theorem row_multiplier (s : P)
    (compat : R.δ (algebraMap P D s) = algebraMap P (Matrix (Fin 2) (Fin 2) P) s)
    (sim : ∀ x y, H.h (T x) (T y) = s • H.h x y)
    (x y : Vec I P) :
    form (R.rowEquiv T x) (R.rowEquiv T y) = s * form x y := by
  have h := sim (R.twice x) (R.twice y)
  rw [Algebra.smul_def,← H.mul] at h
  have e := (R.pairing _ _ _ _).mp h 0 0
  rw [R.scalar,compat] at e
  have c : ∑ j, algebraMap P (Matrix (Fin 2) (Fin 2) P) s 0 j • R.rows (R.twice x) j =
      s • x := by
    simp [Fin.sum_univ_two,Algebra.algebraMap_eq_smul_one,twice_row]
  rw [c,twice_row] at e
  exact e.trans (smul_dotProduct s x _)

end
end ACSP.Hermitian.RowModel
