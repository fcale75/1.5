import ACSP.PELQuadratic

/-! # The complex structure selected by the signatures -/
namespace ACSP.Picard.Sim.PEL
open Matrix
open scoped ComplexConjugate
noncomputable section
variable {J : Type} [Fintype J]
local notation "W" => J → Fin 3 → ℂ
variable (c : J → Fin 3 → ℝ) (u : J → ℂ)

def phase (r : ℝ) : ℂ := if r < 0 then -Complex.I else Complex.I

theorem phase_sq (r : ℝ) : phase r * phase r = -1 := by
  unfold phase
  split <;> simp

theorem phase_norm (r : ℝ) : phase r * conj (phase r) = 1 := by
  unfold phase
  split <;> simp

omit [Fintype J] in
def structureMap : (W) →ₗ[ℂ] (W) where
  toFun x j i := phase (c j i) * x j i
  map_add' x y := by funext j i; simp [mul_add]
  map_smul' a x := by
    funext j i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm]

omit [Fintype J] in
theorem structure_square (x : W) : structureMap c (structureMap c x) = -x := by
  funext j i
  change phase (c j i) * (phase (c j i) * x j i) = -x j i
  rw [← mul_assoc,phase_sq,neg_one_mul]

def realPair (x y : W) : ℝ :=
  ∑ j, ∑ i, 2 * (u j * (x j i * ((c j i : ℂ) * conj (y j i)))).re

theorem structure_preserves (x y : W) :
    realPair c u (structureMap c x) (structureMap c y) = realPair c u x y := by
  unfold realPair
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  have eq (a b t : ℂ) (r : ℝ) :
      phase r * a * (t * conj (phase r * b)) = a * (t * conj b) := by
    rw [map_mul]
    calc
      _ = phase r * conj (phase r) * (a * (t * conj b)) := by ring
      _ = _ := by rw [phase_norm,one_mul]
  dsimp only [structureMap,LinearMap.coe_mk,AddHom.coe_mk]
  rw [eq]

theorem realPair_term (v z : ℂ) (r : ℝ) :
    (v * (z * ((r:ℂ) * conj (phase r * z)))).re =
      v.im * |r| * Complex.normSq z := by
  rw [map_mul,show z * ((r:ℂ) * (conj (phase r) * conj z)) =
    (r:ℂ) * conj (phase r) * (z * conj z) by ring,Complex.mul_conj]
  by_cases h : r < 0
  · simp [phase,h,abs_of_neg h,Complex.mul_re,Complex.mul_im]
    ring
  simp [phase,h,abs_of_nonneg (le_of_not_gt h),Complex.mul_re,Complex.mul_im]
  ring

theorem structure_positive (nz : ∀ j i, c j i ≠ 0) (pos : ∀ j, 0 < (u j).im)
    (x : W) (hx : x ≠ 0) : 0 < realPair c u x (structureMap c x) := by
  have ex : ∃ j i, x j i ≠ 0 := by
    by_contra! h
    exact hx (funext fun j => funext fun i => h j i)
  obtain ⟨j,i,ne⟩ := ex
  simp only [realPair,structureMap,LinearMap.coe_mk,AddHom.coe_mk,realPair_term]
  have nn (l : J) (m : Fin 3) :
      0 ≤ 2 * ((u l).im * |c l m| * Complex.normSq (x l m)) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (pos l).le (abs_nonneg _))
      (Complex.normSq_nonneg _))
  apply Finset.sum_pos' (fun l _ => Finset.sum_nonneg (fun m _ => nn l m))
  refine ⟨j,Finset.mem_univ _,Finset.sum_pos' (fun m _ => nn j m) ⟨i,Finset.mem_univ _,?_⟩⟩
  exact mul_pos (by norm_num) (mul_pos (mul_pos (pos j) (abs_pos.mpr (nz j i)))
    (Complex.normSq_pos.mpr ne))

end
end ACSP.Picard.Sim.PEL
