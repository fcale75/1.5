import ACSP.NeighborColumn

/-!
# Lines over the residue field

Use the representatives (t,1) and (1,0). Exactly one of them lies on
the line determined by the reduction of the second column.
-/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates
noncomputable section
variable {P k : Type} [Field P] [Field k] {O : Subring P}
    (r : O →+* k) {π : Pˣ} (int : π.val ∈ O)
    (red : ∀ x : O, π.inv * x.val ∈ O ↔ r x = 0)
    (b : k → O) (hb : ∀ t, r (b t) = t)
    {g : GL (Fin 2) P} (hg : integralGL O g)

def rep : Option k → GL (Fin 2) P
  | none => interchange P
  | some t => ⟨!![1,(b t).val;0,1],!![1,-(b t).val;0,1],by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply],by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply]⟩

omit [Field k] in
theorem integral (t : Option k) : integralGL O (rep b t) := by
  cases t with
  | none => exact integral_interchange O
  | some t =>
    constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
      first | exact O.one_mem | exact O.zero_mem | exact (b t).property | exact O.neg_mem (b t).property

omit [Field k] in
theorem product (hg : integralGL O g) (t : Option k) :
    integralGL O ((rep b t)⁻¹*g) := by
  rw [integralGL.iff_units]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (integralGL.iff_units.mp (integral b t)))
    (integralGL.iff_units.mp hg)

omit [Field k] in
theorem infinity (hg : integralGL O g) :
    column (product b hg none) 0 = column hg 1 := by
  apply Subtype.ext
  change (!![(0:P),1;1,0] * g.val) 0 1 = _
  simp [column,Matrix.mul_apply,Fin.sum_univ_two]

omit [Field k] in
theorem affine (hg : integralGL O g) (t : k) :
    column (product b hg (some t)) 0 = column hg 0 - b t * column hg 1 := by
  apply Subtype.ext
  change (!![1,-(b t).val;0,1] * g.val) 0 1 = _
  simp [column,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg]

include int red hb in
theorem unique (hg : integralGL O g) :
    ∃! t, integralGL O ((dilation π)⁻¹ * ((rep b t)⁻¹*g) * dilation π) := by
  have test (t : Option k) := conjugate r int red (product b hg t)
  have inf := test none
  rw [infinity b hg] at inf
  have aff (t : k) : integralGL O ((dilation π)⁻¹ * ((rep b (some t))⁻¹*g) * dilation π) ↔
      r (column hg 0) = t * r (column hg 1) := by
    rw [test,affine b hg,map_sub,map_mul,hb,sub_eq_zero]
  by_cases h : r (column hg 1) = 0
  · refine ⟨none,inf.mpr h,?_⟩
    rintro (_ | t) ht
    · rfl
    exact (nonzero r hg h (by simpa [h] using (aff t).mp ht)).elim
  refine ⟨some (r (column hg 0) / r (column hg 1)),(aff _).mpr (div_mul_cancel₀ _ h).symm,?_⟩
  rintro (_ | t) ht
  · exact (h (inf.mp ht)).elim
  exact congrArg some ((eq_div_iff h).mpr ((aff t).mp ht).symm)

end
end ACSP.ClassSet.Neighbor
