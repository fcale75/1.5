import ACSP.AlbertSpace
import ACSP.PairScale

/-! # The six independent entries of a Hermitian matrix -/
namespace ACSP.Cayley.Double
open Matrix
noncomputable section

variable {F O : Type} [Field F] [NonAssocRing O] [Module F O] [StarRing O]
    {h : Fin 3 → Fˣ} {S : ScalarStar F O}
local notation "J" => space h S

namespace Entries

def off (i j : Fin 3) : J →ₗ[F] O where
  toFun p := p.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def axisIn (i : Fin 3) : F →ₗ[F] J where
  toFun a := ⟨Matrix.single i i (a • (1 : O)), by
    intro u v
    by_cases b : i = u
    · subst u
      by_cases c : i = v
      · subst v; simp [S a (1 : O)]
      · simp [c]
    · simp [b]⟩
  map_add' a b := Subtype.ext (by
    change Matrix.single i i ((a+b) • (1 : O)) = _ + Matrix.single i i (b • (1 : O))
    rw [add_smul,Matrix.single_add])
  map_smul' a b := Subtype.ext (by
    change Matrix.single i i ((a*b) • (1 : O)) = a • Matrix.single i i (b • (1 : O))
    rw [Matrix.smul_single,smul_smul])

def lower (h : Fin 3 → Fˣ) (i j : Fin 3) (z : O) : O :=
  (h j : F)⁻¹ • (h i : F) • star z

theorem lower_entry (p : J) (i j : Fin 3) : lower h i j (p.val i j) = p.val j i := by
  rw [lower,← p.property j i,inv_smul_smul₀ (h j).ne_zero]

def offIn (i j : Fin 3) (ne : i ≠ j) : O →ₗ[F] J where
  toFun z := ⟨Matrix.single i j z + Matrix.single j i (lower h i j z), by
    intro u v
    by_cases b : i = u ∧ j = v
    · obtain ⟨rfl,rfl⟩ := b
      simp [ne,ne.symm,lower,S _ _,smul_inv_smul₀ (h j).ne_zero]
    by_cases c : j = u ∧ i = v
    · obtain ⟨rfl,rfl⟩ := c
      simp [ne,ne.symm,lower,smul_inv_smul₀ (h j).ne_zero]
    have b' : ¬(j = v ∧ i = u) := mt And.symm b
    have c' : ¬(i = v ∧ j = u) := mt And.symm c
    simp [b,c,b',c']⟩
  map_add' x y := Subtype.ext (by
    change Matrix.single i j (x+y) + Matrix.single j i (lower h i j (x+y)) =
      (Matrix.single i j x + Matrix.single j i (lower h i j x)) +
      (Matrix.single i j y + Matrix.single j i (lower h i j y))
    simp only [lower,star_add,smul_add,Matrix.single_add]
    abel)
  map_smul' a x := Subtype.ext (by
    change Matrix.single i j (a • x) + Matrix.single j i (lower h i j (a • x)) =
      a • (Matrix.single i j x + Matrix.single j i (lower h i j x))
    rw [smul_add,Matrix.smul_single,Matrix.smul_single,lower,lower,S,
      smul_comm (h i : F) a,smul_comm (h j : F)⁻¹ a])

variable [CharZero F] [Nontrivial O] (M : Composition F O)

omit [Nontrivial O] in
theorem scalar_entry (p : J) (i : Fin 3) : p.val i i = M.re (p.val i i) • (1 : O) := by
  have e := smul_right_injective O (h i).ne_zero (p.property i i)
  apply smul_right_injective O (two_ne_zero : (2 : F) ≠ 0)
  dsimp only
  rw [two_smul F,smul_smul,← M.trace,← e]

theorem scalar_re (c : F) : M.re (c • (1 : O)) = c := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0)
  apply smul_left_injective F (one_ne_zero : (1 : O) ≠ 0)
  dsimp only
  rw [← M.trace,M.scalar,star_one,← two_smul F,smul_smul]

def axisOut (i : Fin 3) : J →ₗ[F] F where
  toFun p := M.re (p.val i i)
  map_add' p q := by
    apply smul_left_injective F (one_ne_zero : (1 : O) ≠ 0)
    dsimp only
    rw [add_smul,← scalar_entry M,← scalar_entry M,← scalar_entry M]
    rfl
  map_smul' a p := M.re_smul a (p.val i i)

omit [CharZero F] [Nontrivial O] in
theorem off_apply (i j : Fin 3) (p : J) : off i j p = p.val i j := rfl

theorem decompose : (LinearMap.id : J →ₗ[F] J) =
    (axisIn 0 ∘ₗ axisOut M 0) + (axisIn 1 ∘ₗ axisOut M 1) + (axisIn 2 ∘ₗ axisOut M 2) +
    (offIn 0 1 (by decide) ∘ₗ off 0 1) + (offIn 0 2 (by decide) ∘ₗ off 0 2) +
    (offIn 1 2 (by decide) ∘ₗ off 1 2) := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisIn,axisOut,offIn,off_apply,← scalar_entry M,lower_entry]

end Entries
end
end ACSP.Cayley.Double
