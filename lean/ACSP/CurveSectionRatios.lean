import ACSP.CurveSectionPower

/-! # Comparing two linear maps of sections by their zero sets

If f and g give the same zeros for every section, their pointwise
values are proportional. At a section w of full pole order in the
image of g, coprimality with a second norm polynomial forces the
ratio to be constant.
-/
namespace ACSP.Inversion.HamiltonCurve.Pole
open Polynomial WeierstrassCurve
open scoped Classical
noncomputable section
variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k] {n m : ℕ}
    {f g : Space k n →ₗ[k] Space k m}
    (same : ∀ z P, vanishes (f z) P ↔ vanishes (g z) P)

omit [IsAlgClosed k] [CharP k 2] in
include same in
theorem cross (z w : Space k n) {x y : k} (h : (E k).toAffine.Nonsingular x y) :
    read (f z) x y * read (g w) x y = read (f w) x y * read (g z) x y := by
  let u := read (g w) x y • z - read (g z) x y • w
  have e : read (g u) x y = 0 := by
    unfold u
    rw [map_sub,map_smul,map_smul,read_sub,read_scale,read_scale,mul_comm,sub_self]
  have eq : read (f u) x y = 0 := (same _ (.some x y h)).mpr e
  unfold u at eq
  rw [map_sub,map_smul,map_smul,read_sub,read_scale,read_scale,sub_eq_zero] at eq
  exact (mul_comm ..).trans (eq.trans (mul_comm ..))

def difference (f g : Space k n →ₗ[k] Space k m) (c : k) : Space k n →ₗ[k] Space k m :=
  f - c • g

omit [CharP k 2] [IsAlgClosed k] in
theorem read_difference (c : k) (w : Space k n) (x y : k) :
    read (difference f g c w) x y = read (f w) x y - c * read (g w) x y := by
  exact (read_sub (f w) (c • g w) x y).trans (by rw [read_scale])

include same in
theorem cross_poly (c : k) (z w : Space k n) :
    poly (difference f g c z) * poly (g w) = poly (difference f g c w) * poly (g z) := by
  rw [← poly_times,← poly_times]
  apply congrArg poly
  apply determined ∅
  intro x _ y h
  rw [read_times _ _ h,read_times _ _ h,read_difference,read_difference]
  linear_combination cross same z w h

omit [CharP k 2] [IsAlgClosed k] in
theorem same_degree_root {A B : k[X]} (ha : A ≠ 0)
    (d : A.natDegree ≤ B.natDegree) (div : B ∣ A) {x : k} (root : A.IsRoot x) :
    B.IsRoot x := by
  obtain ⟨C',rfl⟩ := div
  have h := mul_ne_zero_iff.mp ha
  rw [natDegree_mul h.1 h.2] at d
  have e := eq_C_of_natDegree_eq_zero (show C'.natDegree = 0 by omega)
  rw [IsRoot.def,eval_mul] at root
  exact (mul_eq_zero.mp root).resolve_right (by
    intro zero
    apply h.2
    rw [e,eval_C] at zero
    rw [e,zero,map_zero])

include same in
theorem compare_at (w : Space k n) (nw : g w ≠ 0) :
    ∃ (c : kˣ) (x : k), ¬ (poly (g w)).IsRoot x ∧
      (poly (difference f g c.val w)).IsRoot x := by
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (poly (g w)).roots.toFinset
  rw [Multiset.mem_toFinset,mem_roots (nonzero nw)] at hx
  obtain ⟨y,hy⟩ := all_x x
  have ng : read (g w) x y ≠ 0 := fun e => hx ((root_iff _ hy).mpr (Or.inl e))
  have nf : read (f w) x y ≠ 0 := fun e => ng ((same w (.some x y hy)).mp e)
  refine ⟨Units.mk0 _ (div_ne_zero nf ng),x,hx,(root_iff _ hy).mpr (Or.inl ?_)⟩
  change read (difference f g (read (f w) x y / read (g w) x y) w) x y = 0
  rw [read_difference,div_mul_cancel₀ _ ng,sub_self]

include same in
theorem agree_one (w : Space k n) (nw : g w ≠ 0)
    {c : kˣ} (zero : difference f g c.val w = 0) : ∀ u, f u = c.val • g u := by
  let d := difference f g c.val
  intro u
  apply sub_eq_zero.mp
  change d u = 0
  by_contra ne
  apply mul_ne_zero (nonzero ne) (nonzero nw)
  have e : poly (d u) * poly (g w) = poly (d w) * poly (g u) := cross_poly same _ _ _
  rw [e,zero,show poly (0 : Space k m) = 0 from (norm_zero _ _).mpr ⟨rfl,rfl⟩,zero_mul]

include same in
theorem compare_full (w z : Space k n) (nw : g w ≠ 0)
    (full : (poly (g w)).natDegree = m) (cop : IsCoprime (poly (g w)) (poly (g z))) :
    ∃ c : kˣ, ∀ u, f u = c.val • g u := by
  obtain ⟨c,x,hx,root⟩ := compare_at same w nw
  let d := difference f g c.val
  have zero : d w = 0 := by
    by_contra nz
    apply hx
    apply same_degree_root (nonzero nz) ((degree_le _).trans full.ge) _ root
    apply cop.dvd_of_dvd_mul_right
    rw [show d = _ from rfl,cross_poly same]
    exact dvd_mul_left _ _
  exact ⟨c,agree_one same w nw zero⟩

end
end ACSP.Inversion.HamiltonCurve.Pole
