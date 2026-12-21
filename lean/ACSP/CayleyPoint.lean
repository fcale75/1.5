import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Two coordinates of an idempotent in the Cayley plane

The (2,3) equation of p² = p and trace one give
p₂₁ p₁₃ = p₁₁ p₂₃. This uses no associativity of the entries.
-/
namespace ACSP.Cayley
open Matrix
noncomputable section

variable {F O : Type} [Field F] [NonAssocRing O] [Module F O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {p : Matrix (Fin 3) (Fin 3) O} {d : Fin 3 → F}

theorem two_entries (idp : p * p = p) (diag : ∀ i, p i i = d i • (1 : O))
    (tr : d 0 + d 1 + d 2 = 1) :
    p 1 0 * p 0 2 = d 0 • p 1 2 := by
  have eq := congrFun (congrFun idp 1) 2
  rw [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at eq
  change p 1 0 * p 0 2 + (p 1 1 * p 1 2 + p 1 2 * p 2 2) = p 1 2 at eq
  rw [diag 1,diag 2,smul_mul_assoc,one_mul,mul_smul_comm,mul_one] at eq
  apply add_right_cancel (b := d 1 • p 1 2 + d 2 • p 1 2)
  rw [eq,← add_assoc,← add_smul,← add_smul,tr,one_smul]

variable [StarRing O]

/-- Hermitian symmetry for a diagonal matrix with entries hᵢ. -/
def SelfAdjoint (h : Fin 3 → Fˣ) (p : Matrix (Fin 3) (Fin 3) O) : Prop :=
  ∀ i j, (h i : F) • p i j = (h j : F) • star (p j i)

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem SelfAdjoint.reverse {h : Fin 3 → Fˣ} (herm : SelfAdjoint h p)
    {S : Submodule F O} (conj : ∀ z ∈ S, star z ∈ S)
    {i j} (mem : p i j ∈ S) : p j i ∈ S := by
  have eq := herm j i
  have a := S.smul_mem (h i : F) (conj _ mem)
  rw [← eq] at a
  simpa only [inv_smul_smul₀ (h j).ne_zero] using S.smul_mem (h j : F)⁻¹ a

theorem entries {h : Fin 3 → Fˣ} (herm : SelfAdjoint h p) (idp : p * p = p)
    (diag : ∀ i, p i i = d i • (1 : O)) (tr : d 0 + d 1 + d 2 = 1) (ne : d 0 ≠ 0)
    {S : Submodule F O} (one : (1 : O) ∈ S) (conj : ∀ z ∈ S, star z ∈ S)
    (a : p 1 0 ∈ S) (b : p 0 2 ∈ S) (ab : p 1 0 * p 0 2 ∈ S) : ∀ i j, p i j ∈ S := by
  have c : p 1 2 ∈ S := by
    rw [two_entries idp diag tr] at ab
    simpa only [inv_smul_smul₀ ne] using S.smul_mem (d 0)⁻¹ ab
  have dmem (i : Fin 3) : p i i ∈ S := by rw [diag]; exact S.smul_mem _ one
  intro i j
  fin_cases i <;> fin_cases j
  · exact dmem _
  · exact herm.reverse conj a
  · exact b
  · exact a
  · exact dmem _
  · exact c
  · exact herm.reverse conj b
  · exact herm.reverse conj c
  · exact dmem _

end
end ACSP.Cayley
