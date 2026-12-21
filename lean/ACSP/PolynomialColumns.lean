import ACSP.PolynomialEntries
import ACSP.ColumnAction
import ACSP.SplitLevel

/-! # Polynomial dependence survives conjugation and extension of scalars -/
namespace ACSP.Arithmetic.PolynomialEntry
open Matrix Module Hermitian.Form Depth
open scoped Matrix
noncomputable section

variable {F E D : Type} [Field F] [Field E] [Algebra F E] [Ring D] [Algebra F D]

theorem matrix_mul {M N : F → Matrix (Fin 3) (Fin 3) E}
    (p : ∀ i j, PolynomialEntry (fun t => M t i j))
    (q : ∀ i j, PolynomialEntry (fun t => N t i j)) (i j : Fin 3) :
    PolynomialEntry (fun t => (M t * N t) i j) := by
  simp only [Matrix.mul_apply]
  exact sum _ (fun k t => M t i k * N t k j) (fun k => (p i k).mul (q k j))

theorem conjugate (A : GL (Fin 3) E) (g : F → SpecialLinearGroup (Fin 3) E)
    (p : ∀ i j, PolynomialEntry (fun t => (g t).val i j)) (i j : Fin 3) :
    PolynomialEntry (fun t => (changeSL A (g t)).val i j) := by
  exact matrix_mul (M := fun t => A.val * (g t).val) (N := fun _ => (A⁻¹).val)
    (matrix_mul (M := fun _ => A.val) (N := fun t => (g t).val) (fun _ _ => fixed _) p)
    (fun _ _ => fixed _) i j

theorem column (ι : E →+* D) (sc : ∀ t, ι (algebraMap F E t) = algebraMap F D t)
    (b : Basis (Fin 3) D (Fin 3 → D)) (g : F → SpecialLinearGroup (Fin 3) E)
    (p : ∀ i j, PolynomialEntry (fun t => (g t).val i j)) (y : Fin 3 → D) (j : Fin 3) :
    PolynomialEntry (fun t => columnAction ι b (g t) y j) := by
  have col (l : Fin 3) : PolynomialEntry (fun t => columnAction ι b (g t) (b l) j) := by
    simp only [columnAction_apply,combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact sum _ (fun i t => ι ((g t).val i l) * b i j)
      (fun i => ((p i l).map ι sc).mul (fixed _))
  rw [← b.sum_repr y]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum _ (fun i t => b.repr y i * columnAction ι b (g t) (b i) j)
    (fun i => (fixed _).mul (col i))

end
end ACSP.Arithmetic.PolynomialEntry
