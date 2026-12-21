import ACSP.AlbertColumn

/-! # Affine charts on the set of idempotents of trace one -/
namespace ACSP.Cayley.Double
open Matrix Module
noncomputable section
variable {F O : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    (M : Composition F O) {h : Fin 3 → Fˣ}

def columnLength (h : Fin 3 → Fˣ) (x : Fin 3 → O) : F :=
  ∑ j, (h j : F) * M.norm (x j)

def projector (h : Fin 3 → Fˣ) (x : Fin 3 → O) : Mat O :=
  Matrix.of fun j k => ((h k : F) / columnLength M h x) • (x j * star (x k))

def realAt (i : Fin 3) (x : Fin 3 → O) : Fin 3 → O :=
  fun j => if j = i then M.re (x i) • (1 : O) else x j

variable [Nontrivial O] [CharZero F]

omit [IsScalarTower F O O] [SMulCommClass F O O] in
theorem realAt_entry (i : Fin 3) (x : Fin 3 → O) :
    realAt M i x i = M.re (realAt M i x i) • (1 : O) := by
  simp [realAt,Entries.scalar_re]

theorem column_chart {p : Mat O} {d : Fin 3 → F} (herm : SelfAdjoint h p)
    (sq : p * p = p) (diag : ∀ i, p i i = d i • (1 : O))
    (tr : d 0 + d 1 + d 2 = 1) (i : Fin 3) (ne : d i ≠ 0) :
    let x := fun j => p j i
    columnLength M h x ≠ 0 ∧ projector M h x = p := by
  intro x
  have eq (j k : Fin 3) :
      (h k : F) • (x j * star (x k)) = ((h i : F) * d i) • p j k := by
    unfold x
    rw [← mul_smul_comm,← herm i k,mul_smul_comm,column_product M herm sq diag tr,smul_smul]
  have norm (j : Fin 3) : (h j : F) * M.norm (x j) = ((h i : F) * d i) * d j := by
    apply smul_left_injective F (one_ne_zero : (1 : O) ≠ 0)
    dsimp only
    rw [← smul_smul,← M.norm_eq,eq,diag,smul_smul]
  have length : columnLength M h x = (h i : F) * d i := by
    simp only [columnLength,norm,← Finset.mul_sum,Fin.sum_univ_three,tr,mul_one]
  have nz := mul_ne_zero (h i).ne_zero ne
  refine ⟨length.trans_ne nz,Matrix.ext fun j k => ?_⟩
  rw [projector,Matrix.of_apply,length,div_eq_inv_mul,← smul_smul,eq,inv_smul_smul₀ nz]

variable [FiniteDimensional F O] {δ : Fˣ} {S : ScalarStar F O}
local notation "G" => automorphisms (weights δ) S

theorem moved_chart (g : G) :
    ∃ (i : Fin 3) (x : Fin 3 → O), realAt M i x = x ∧
      columnLength M (weights δ) x ≠ 0 ∧ projector M (weights δ) x = (moved g).val := by
  let d := fun i => M.re ((moved g).val i i)
  have tr : d 0 + d 1 + d 2 = 1 := moved_trace M g
  obtain ⟨i,ne⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    simp [h] at tr
  refine ⟨i,fun j => (moved g).val j i,?_,column_chart M (moved g).property (moved_sq g)
    (Entries.scalar_entry M (moved g)) tr i ne⟩
  funext j
  by_cases e : j = i
  · subst j
    exact (ite_eq_left rfl).trans (Entries.scalar_entry M (moved g) i).symm
  exact ite_eq_right e

end
end ACSP.Cayley.Double
