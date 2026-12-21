import ACSP.ComplexBasis

/-!
# Bounds at the definite archimedean places

For the jth column, the sum of the squared absolute values of
the entries with weights dᵢ is dⱼ. Each term gives a bound.
-/
namespace ACSP.Picard.NegativeLines
open Matrix
open scoped ComplexConjugate Matrix
noncomputable section
open Sim QuasiSplit Shear
variable {E : Type} [Field E] [StarRing E] [Algebra ℚ E]
    {H : Mat E} (φ : E →+* ℂ) (st : ∀ x, φ (star x) = conj (φ x))
local notation "J" => witt (1 : ℂ)

theorem column_sum (M : GL (Fin 3) ℂ) (d : Fin 3 → ℝ)
    (h : pullForm (A := M) (diagonal (fun i => (d i : ℂ))) = diagonal (fun i => (d i : ℂ)))
    (j : Fin 3) : ∑ i, d i * ‖M.val i j‖^2 = d j := by
  apply Complex.ofReal_injective
  have e := congrArg (fun B : Mat ℂ => B j j) h
  change ((M.valᵀ * diagonal (fun i => (d i : ℂ))) * (starRingEnd ℂ).mapMatrix M.val) j j =
    diagonal (fun i => (d i : ℂ)) j j at e
  rw [Matrix.mul_apply,Matrix.diagonal_apply_eq] at e
  rw [Complex.ofReal_sum]
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal,transpose_apply,Complex.ofReal_mul,Complex.sq_norm,
    ← Complex.mul_conj,mul_left_comm,← mul_assoc]
  rfl

include st in
theorem definite_entry (d : Fin 3 → ℝ) (pos : ∀ i, 0 < d i)
    (e : φ.mapMatrix H = diagonal (fun i => (d i : ℂ))) (i j : Fin 3) :
    ∃ B : ℝ, ∀ g : GU H, g.val.1 = 1 → ‖φ (g.val.2.val i j)‖ ≤ B := by
  refine ⟨Real.sqrt (d j / d i),?_⟩
  intro g hg
  let A := (embed φ st g).val.2
  have h : pullForm A (φ.mapMatrix H) =
      (algebraMap ℚ ℂ g.val.1.val) • φ.mapMatrix H := (embed φ st g).property
  rw [hg,Units.val_one,map_one,one_smul,e] at h
  have sum := column_sum _ d h j
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (pos i),mul_comm]
  exact (Finset.single_le_sum (f := fun l => d l * ‖(embed φ st g).val.2.val l j‖^2)
    (fun l _ => mul_nonneg (pos l).le (sq_nonneg _)) (Finset.mem_univ i)).trans_eq sum

end
end ACSP.Picard.NegativeLines
