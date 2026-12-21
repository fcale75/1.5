import ACSP.IntegralColumns

/-!
# The diagonal torus and upper unitriangular group

The last step of Iwasawa decomposition divides each column of an
invertible upper triangular matrix by its diagonal entry.
-/
namespace ACSP.Picard
open Matrix
open scoped Matrix
noncomputable section
variable {F J : Type*} [Field F] [Fintype J]
section
variable [DecidableEq J]

def diagGL : (J → Fˣ) →* GL J F where
  toFun d :=
    { val := diagonal (fun i => (d i).val)
      inv := diagonal (fun i => ((d i)⁻¹).val)
      val_inv := by simp [diagonal_mul_diagonal]
      inv_val := by simp [diagonal_mul_diagonal] }
  map_one' := Units.ext (by simp)
  map_mul' d e := Units.ext (by simp [diagonal_mul_diagonal])

theorem diagGL_val (d : J → Fˣ) : (diagGL d).val = diagonal (fun i => (d i).val) := rfl

theorem diag_conj (d : J → Fˣ) (g : GL J F) (i j : J) :
    (diagGL d * g * (diagGL d)⁻¹).val i j = (d i).val * g.val i j * ((d j)⁻¹).val := by
  rw [← map_inv,Units.val_mul,Units.val_mul,diagGL_val,diagGL_val,mul_diagonal,diagonal_mul]
  rfl

end
variable [LinearOrder J]

theorem mul_upper_diag {A B : Matrix J J F} (a : A.IsUpperTriangular) (b : B.IsUpperTriangular)
    (i : J) : (A*B) i i = A i i * B i i := by
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · intro j _ ne
    rcases lt_or_gt_of_ne ne with h|h
    · rw [a h,zero_mul]
    · rw [b h,mul_zero]
  exact fun h => (h (Finset.mem_univ _)).elim

def upperOnes (J F : Type*) [Fintype J] [LinearOrder J] [Field F] : Subgroup (GL J F) where
  carrier := {g | g.val.IsUpperTriangular ∧ ∀ i, g.val i i = 1}
  one_mem' := ⟨blockTriangular_one,fun i => Matrix.one_apply_eq i⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨hx.1.mul hy.1,fun i => ?_⟩
    rw [Units.val_mul,mul_upper_diag hx.1 hy.1,hx.2,hy.2,one_mul]
  inv_mem' := by
    intro x hx
    let _ := x.invertible
    have tri : (x⁻¹).val.IsUpperTriangular := by
      rw [GeneralLinearGroup.coe_inv]
      exact blockTriangular_inv_of_blockTriangular hx.1
    refine ⟨tri,fun i => ?_⟩
    have e := mul_upper_diag hx.1 tri i
    rw [← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.one_apply_eq,hx.2,one_mul] at e
    exact e.symm

theorem upper_normal (d : J → Fˣ) {g : GL J F} (h : g ∈ upperOnes J F) :
    diagGL d * g * (diagGL d)⁻¹ ∈ upperOnes J F := by
  constructor
  · intro i j lt
    rw [diag_conj,h.1 lt,mul_zero,zero_mul]
  · intro i
    rw [diag_conj,h.2,mul_one,← Units.val_mul,mul_inv_cancel,Units.val_one]

theorem upper_split (g : GL J F) (h : g.val.IsUpperTriangular) :
    ∃ u ∈ upperOnes J F, ∃ d : J → Fˣ, g = u * diagGL d := by
  have ne := ((isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
  rw [det_of_isUpperTriangular h,Finset.prod_ne_zero_iff] at ne
  let d : J → Fˣ := fun i => Units.mk0 _ (ne i (Finset.mem_univ i))
  refine ⟨g * (diagGL d)⁻¹,?_,d,(inv_mul_cancel_right g _).symm⟩
  rw [← map_inv]
  constructor
  · rw [Units.val_mul,diagGL_val]
    exact h.mul (blockTriangular_diagonal _)
  · intro i
    rw [Units.val_mul,diagGL_val,mul_diagonal]
    exact (d i).val_inv

theorem local_iwasawa {O : Subring F} (val : ∀ z : F, z ∈ O ∨ z⁻¹ ∈ O)
    (g : GL (Fin 3) F) :
    ∃ u ∈ upperOnes (Fin 3) F, ∃ d : Fin 3 → Fˣ, ∃ C : GL (Fin 3) O,
      g = u * diagGL d * GeneralLinearGroup.map O.subtype C := by
  obtain ⟨C,h⟩ := triangularize val g
  obtain ⟨u,hu,d,eq⟩ := upper_split _ h
  exact ⟨u,hu,d,C⁻¹,by rw [← eq,map_inv,mul_inv_cancel_right]⟩

end
end ACSP.Picard
