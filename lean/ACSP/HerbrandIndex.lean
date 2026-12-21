import Mathlib.GroupTheory.Index

/-! # Invariance of the Herbrand quotient under a finite index inclusion

Write D for the difference and N for the norm. For a subgroup I the
index lost on the image of N is [A : I ker N]. The index lost on
the kernel of D is [ker D : ker D ∩ I]. Interchanging N and D makes
these factors cancel. This works for any two successive maps of a
two-periodic complex.
-/
namespace ACSP.Herbrand
noncomputable section
open Subgroup
variable {A B : Type} [CommGroup A] [CommGroup B]
    (i : B →* A) {N D : A →* A} {n d : B →* B}

def order (N D : A →* A) : ℕ := N.range.relIndex D.ker

theorem image_factor (comm : ∀ x, i (n x) = N (i x)) :
    (n.range.map i).relIndex N.range = (i.range ⊔ N.ker).index := by
  have e : n.range.map i = i.range.map N := by
    rw [MonoidHom.map_range,MonoidHom.map_range]
    exact congrArg MonoidHom.range (MonoidHom.ext comm)
  rw [e,← Subgroup.map_top N,Subgroup.relIndex_map_map,top_sup_eq,Subgroup.relIndex_top_right]

theorem kernel_factor (inj : Function.Injective i) (comm : ∀ x, i (d x) = D (i x)) :
    d.ker.map i = i.range ⊓ D.ker := by
  ext a
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,MonoidHom.mem_ker.mpr
      ((comm x).symm.trans (by rw [MonoidHom.mem_ker.mp hx,map_one]))⟩
  rintro ⟨⟨x,rfl⟩,hx⟩
  exact ⟨x,MonoidHom.mem_ker.mpr (inj (by rw [comm,MonoidHom.mem_ker.mp hx,map_one])),rfl⟩

theorem compare_order (inj : Function.Injective i)
    (cn : ∀ x, i (n x) = N (i x)) (cd : ∀ x, i (d x) = D (i x))
    (ex : N.range ≤ D.ker) :
    order n d * i.range.relIndex D.ker = (i.range ⊔ N.ker).index * order N D := by
  have sub : n.range.map i ≤ N.range := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨i x,(cn x).symm⟩
  have le : n.range.map i ≤ i.range ⊓ D.ker :=
    le_inf (Subgroup.map_le_range _ _) (sub.trans ex)
  unfold order
  rw [← Subgroup.relIndex_map_map_of_injective _ _ inj,kernel_factor i inj cd,
    ← Subgroup.inf_relIndex_right i.range D.ker,
    Subgroup.relIndex_mul_relIndex _ _ _ le inf_le_right,← image_factor i cn,
    Subgroup.relIndex_mul_relIndex _ _ _ sub ex]

theorem factor (I J : Subgroup A) :
    I.relIndex J * (I ⊔ J).index = I.index := by
  rw [← Subgroup.relIndex_sup_left J I,Subgroup.relIndex_mul_index le_sup_left]

theorem invariant (inj : Function.Injective i) [i.range.FiniteIndex]
    (cn : ∀ x, i (n x) = N (i x)) (cd : ∀ x, i (d x) = D (i x))
    (ex : N.range ≤ D.ker) (ey : D.range ≤ N.ker) :
    order N D * order d n = order n d * order D N := by
  apply mul_right_cancel₀ (Subgroup.FiniteIndex.index_ne_zero (H := i.range))
  calc
    _ = ((i.range ⊔ N.ker).index * order N D) *
        (order d n * i.range.relIndex N.ker) := by
      rw [← factor i.range N.ker]
      ac_rfl
    _ = (order n d * i.range.relIndex D.ker) *
        ((i.range ⊔ D.ker).index * order D N) := by
      rw [compare_order i inj cd cn ey,compare_order i inj cn cd ex]
    _ = _ := by rw [← factor i.range D.ker]; ac_rfl

end
end ACSP.Herbrand
