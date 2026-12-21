import ACSP.HeckeParameters

/-!
# The second column of an integral invertible matrix

The right coset of g diag(π,1) is determined by the line of the
second column of g modulo π. We use both columns of the inverse
only through the identity g⁻¹g = 1.
-/
namespace ACSP.ClassSet.Neighbor
open Matrix Sp.Line SplitCoordinates
noncomputable section
variable {P k : Type} [Field P] [Field k] {O : Subring P}
    (r : O →+* k) {π : Pˣ} (int : π.val ∈ O)
    (red : ∀ x : O, π.inv * x.val ∈ O ↔ r x = 0)
    {g : GL (Fin 2) P} (hg : integralGL O g)

def column (hg : integralGL O g) (i : Fin 2) : O := ⟨g.val i 1,hg.1 i 1⟩
def row (hg : integralGL O g) (i j : Fin 2) : O := ⟨g.inv i j,hg.2 i j⟩

theorem row_column (i : Fin 2) :
    r (row hg i 0) * r (column hg 0) + r (row hg i 1) * r (column hg 1) =
      if i = 1 then 1 else 0 := by
  rw [← map_mul,← map_mul,← map_add]
  have e : row hg i 0 * column hg 0 + row hg i 1 * column hg 1 =
      if i = 1 then 1 else 0 := by
    apply Subtype.ext
    have a := congrArg (fun X : Matrix (Fin 2) (Fin 2) P => X i 1) g.inv_val
    simpa only [row,column,Matrix.mul_apply,Fin.sum_univ_two,one_apply,
      Subring.coe_add,Subring.coe_mul,apply_ite Subtype.val,Subring.coe_one,Subring.coe_zero] using a
  rw [e,apply_ite r,map_zero,map_one]

theorem nonzero (h : r (column hg 1) = 0) : r (column hg 0) ≠ 0 := by
  intro z
  have e := row_column r hg 1
  simp [z,h] at e

theorem inverse_entry (h : r (column hg 0) = 0) : r (row hg 0 1) = 0 := by
  have e := row_column r hg 0
  simp only [h,mul_zero,zero_add,zero_ne_one,↓reduceIte] at e
  exact (mul_eq_zero.mp e).resolve_right (fun z => nonzero r hg z h)

include int in
theorem scale_entries {M : Matrix (Fin 2) (Fin 2) P} (hm : ∀ i j, M i j ∈ O)
    (up : π.inv * M 0 1 ∈ O) :
    ∀ i j, (scale π⁻¹ * M * scale π) i j ∈ O := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [scale,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  · rw [mul_right_comm,inv_mul_cancel₀ π.ne_zero,one_mul]
    exact hm _ _
  · simpa using up
  · exact O.mul_mem (hm _ _) int
  · exact hm _ _

include int red in
theorem conjugate (hg : integralGL O g) :
    integralGL O ((dilation π)⁻¹ * g * dilation π) ↔ r (column hg 0) = 0 := by
  constructor
  · intro a
    apply (red _).mp
    have h : (scale π⁻¹ * g.val * scale π) 0 1 ∈ O := a.1 0 1
    simpa [scale,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,column] using h
  intro a
  refine ⟨scale_entries int hg.1 ((red (column hg 0)).mpr a),?_⟩
  intro i j
  change (((dilation π)⁻¹ * g * dilation π)⁻¹).val i j ∈ O
  rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc]
  exact scale_entries int hg.2 ((red (row hg 0 1)).mpr (inverse_entry r hg a)) i j

end
end ACSP.ClassSet.Neighbor
