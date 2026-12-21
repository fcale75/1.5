import ACSP.SimPadic

/-! # Comparing two torus coordinates at a nonzero matrix entry

For a pivot M b a, form the two rank-one updates by multiplying
column a by row b, divided by M b a. They give M R = L M. The
zero conditions on the pivot ensure both translations are upper
triangular. Their diagonal entries differ in positions a and b.
-/
namespace ACSP.Picard.Sim.Pivot
open Matrix Shear
open scoped Matrix Classical
noncomputable section
variable {F I : Type} [Field F] (a b : Fin 3) (x : Fˣ) (M : Mat F)

def R : Mat F := 1 + Matrix.of fun i j =>
  if i = a then (x.val - 1) * M b j / M b a else 0

def L : Mat F := 1 + Matrix.of fun i j =>
  if j = b then (x.val - 1) * M i a / M b a else 0

theorem pivot_identity : M * R a b x M = L a b x M * M := by
  unfold R L
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul]
  congr 1
  ext i j
  simp only [Matrix.mul_apply,Matrix.of_apply,mul_ite,ite_mul,mul_zero,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

def atIndex (a : Fin 3) (x : Fˣ) (i : Fin 3) := if i = a then x else 1

theorem right_tri (row : ∀ j, j < a → M b j = 0) : (R a b x M).IsUpperTriangular := by
  intro i j lt
  change j < i at lt
  by_cases e : i = a
  · subst i
    simp [R,Matrix.one_apply_ne lt.ne',row j lt]
  simp [R,e,Matrix.one_apply_ne lt.ne']

theorem left_tri (col : ∀ i, b < i → M i a = 0) : (L a b x M).IsUpperTriangular := by
  intro i j lt
  change j < i at lt
  by_cases e : j = b
  · subst j
    simp [L,Matrix.one_apply_ne lt.ne',col i lt]
  simp [L,e,Matrix.one_apply_ne lt.ne']

theorem right_diag (nz : M b a ≠ 0) (i) : R a b x M i i = (atIndex a x i).val := by
  by_cases e : i = a
  · subst i
    simp [R,atIndex,mul_div_cancel_right₀ _ nz]
  simp [R,atIndex,e]

theorem left_diag (nz : M b a ≠ 0) (i) : L a b x M i i = (atIndex b x i).val := by
  by_cases e : i = b
  · subst i
    simp [L,atIndex,mul_div_cancel_right₀ _ nz]
  simp [L,atIndex,e]

theorem triangular_unit {N : Mat F} {d : Fin 3 → Fˣ}
    (tri : N.IsUpperTriangular) (hd : ∀ i, N i i = (d i).val) :
    ∃ u ∈ upperOnes (Fin 3) F, N = (u * diagGL d).val := by
  have unit : IsUnit N := by
    rw [isUnit_iff_isUnit_det,det_of_isUpperTriangular tri]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => by
      rw [hd]; exact (d i).ne_zero))
  obtain ⟨u,hu,e,eq⟩ := upper_split unit.unit (by rw [unit.unit_spec]; exact tri)
  have h := congrArg Units.val eq
  rw [unit.unit_spec] at h
  have same : e = d := by
    funext i
    apply Units.ext
    rw [← hd,h,Units.val_mul,diagGL_val,mul_diagonal,hu.2,one_mul]
  exact ⟨u,hu,by rwa [← same]⟩

theorem pivot_pair (nz : M b a ≠ 0)
    (row : ∀ j, j < a → M b j = 0) (col : ∀ i, b < i → M i a = 0) :
    (∃ u ∈ upperOnes (Fin 3) F, R a b x M = (diagGL (atIndex a x) * u).val) ∧
    (∃ v ∈ upperOnes (Fin 3) F, L a b x M = (v * diagGL (atIndex b x)).val) := by
  refine ⟨?_,triangular_unit (left_tri a b x M col) (left_diag a b x M nz)⟩
  obtain ⟨u,hu,h⟩ := triangular_unit (right_tri a b x M row) (right_diag a b x M nz)
  refine ⟨_,upper_normal (atIndex a x)⁻¹ hu,?_⟩
  rw [map_inv,inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,h]

def singleAt (v : I) (A : GL (Fin 3) F) : GroupAt F I :=
  (1, fun w => if w = v then A else 1)

theorem single_upper (v : I) {A : GL (Fin 3) F} (hu : A ∈ upperOnes (Fin 3) F) :
    singleAt v A ∈ upper F I := by
  apply mem_upper.mpr
  refine ⟨rfl,fun w => ?_⟩
  by_cases e : w = v
  · simpa [singleAt,e] using hu
  simp [singleAt,e]

variable [CharZero F] {t : ℕ} [Fact t.Prime] (m : ℕ) (v : I)

theorem dir_at :
    (diag (direction F m v a (1:ZMod t))).2 v = diagGL (atIndex a (stepUnit F m (1:ZMod t))) := by
  simp [diag,direction]
  rfl

theorem dir_off {w : I} (ne : w ≠ v) : (diag (direction F m v a (1:ZMod t))).2 w = 1 := by
  simp [diag,direction,ne]
  exact map_one diagGL

theorem translations (g : GroupAt F I) (nz : blockMap v g b a ≠ 0)
    (row : ∀ j, j < a → blockMap v g b j = 0) (col : ∀ i, b < i → blockMap v g i a = 0) :
    ∃ u ∈ upper F I, ∃ z ∈ upper F I,
      g * (diag (direction F m v a (1:ZMod t)) * u) =
        z * diag (direction F m v b (1:ZMod t)) * g ∧
      blockMap v (diag (direction F m v a (1:ZMod t)) * u) =
        R a b (stepUnit F m (1:ZMod t)) (blockMap v g) ∧
      ∀ w, w ≠ v → blockMap w (diag (direction F m v a (1:ZMod t)) * u) = 1 := by
  obtain ⟨⟨u,hu,ur⟩,z,hz,zl⟩ := pivot_pair a b (stepUnit F m (1:ZMod t)) _ nz row col
  refine ⟨_,single_upper v hu,_,single_upper v hz,?_,?_,?_⟩
  · refine Prod.ext (by simp [singleAt,diag,direction]) (funext fun w => ?_)
    simp only [Prod.snd_mul,Pi.mul_apply]
    by_cases e : w = v
    · subst w
      simp only [singleAt,ite_true,dir_at]
      apply Units.ext
      rw [Units.val_mul,← ur,Units.val_mul _ (g.2 v),← zl]
      exact pivot_identity a b _ _
    simp [dir_off _ _ _ e,singleAt,e]
  · change ((diag _ * singleAt v u).2 v).val = _
    simpa only [Prod.snd_mul,Pi.mul_apply,dir_at,singleAt,ite_true] using ur.symm
  intro w ne
  change ((diag _ * singleAt v u).2 w).val = _
  simp [dir_off _ _ _ ne,singleAt,ne]

end
end ACSP.Picard.Sim.Pivot
