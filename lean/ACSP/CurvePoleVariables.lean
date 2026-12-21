import ACSP.CurvePoleCoordinates

/-! # Translation of the two affine coordinates -/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

variable {a b : k}

omit [CharP k 2] in
theorem denominators (a b : k) : dx a ∈ idealAt a b ∧ dy b ∈ idealAt a b := by
  rw [ideal_eq]
  exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

omit [CharP k 2] in
theorem numX_mem (a b : k) : numX a (dx a) (dy b) ∈ idealAt a b ^ 2 := by
  obtain ⟨x,y⟩ := denominators a b
  exact Ideal.add_mem _ (Ideal.pow_mem_pow y 2) (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow x 2))

omit [CharP k 2] in
theorem numX_cross {r t : R k} (e : t * dx a = dy b * r) :
    r^2 * numX a (dx a) (dy b) = dx a ^ 2 * numX a r t := by
  simp only [numX,mul_add]
  congr 1
  · rw [← mul_pow,← mul_pow,mul_comm r,← e,mul_comm]
  · ring

theorem Transfer.x (h : (E k).toAffine.Nonsingular a b) :
    Transfer h 2 (fun x _ => x) 1 := by
  refine ⟨numX a,numX_mem _ _,leadX h,?_,fun _ _ => numX_cross,?_⟩
  · simp only [numX,dx,dy,map_add,map_mul,map_pow,map_sub,value_x,value_scalar,value_y,
      Shift.negative]
    ring
  · intro x y p r t l e
    rw [numX,map_add,map_mul,map_pow,map_pow,e,dx,map_sub,value_x,value_scalar]
    grind

theorem Transfer.y (h : (E k).toAffine.Nonsingular a b) :
    Transfer h 3 (fun _ y => y) 1 := by
  refine ⟨numY a b,?_,leadY h,?_,?_,?_⟩
  · obtain ⟨x,y⟩ := denominators a b
    apply Ideal.add_mem
    · rw [show 3 = 1 + 2 from rfl,pow_add,pow_one]
      exact Ideal.mul_mem_mul y (Ideal.add_mem _ (numX_mem _ _)
        (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow x 2)))
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow x 3)
  · simp only [numY,numX,dx,dy,map_add,map_mul,map_pow,map_sub,value_x,value_scalar,value_y,
      Shift.negative,map_one]
    ring
  · intro r t e
    have hx := numX_cross e
    unfold numY
    linear_combination -r^2 * (numX a (dx a) (dy b) + scalar k a * dx a ^ 2) * e +
      dx a * t * hx
  · intro x y p r t l e
    simp only [numY,numX,dx,map_add,map_mul,map_pow,map_sub,value_x,value_scalar,e,map_one]
    grind

end
end ACSP.Inversion.HamiltonCurve.Pole
