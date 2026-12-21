import ACSP.ClassTransitions

/-! # Lifting invariants through an automorphic quotient

A compact open subgroup U inside H gives a finite-dimensional space
of lifts. Sum differences of translates along the chosen double cosets.
The maximum principle separates the image from the kernel, so subtracting
an element of the image gives an H-invariant lift.
-/
namespace ACSP.ClassSet.Occurrence
open Weil DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [Field K]
    [AddCommGroup X] [Module K X] {Γ U H : Subgroup A}
    {π : A →* X ≃ₗ[K] X} (M : Occurrence Γ π) (D : Transitions Γ U H)
local notation "τ" => Shear.restrict (regular A K) M.M M.stable
local notation "Y" => fixedSpace τ U

def diffMap : Y →ₗ[K] M.M :=
  ∑ i : D.I, (((τ (D.step i).val).toLinearMap - LinearMap.id).comp (Y).subtype)

theorem diff_apply (y : Y) :
    diffMap M D y = ∑ i, (τ (D.step i).val y.val - y.val) := by
  rw [diffMap,LinearMap.sum_apply]
  rfl

def difference : Y →ₗ[K] Y := (diffMap M D).codRestrict (Y) (by
  intro y u hu
  obtain ⟨p,hp⟩ := D.perm u hu
  rw [diff_apply,map_sum]
  refine Fintype.sum_equiv p _ _ ?_
  intro i
  rw [map_sub,y.property _ hu,← LinearEquiv.mul_apply,← map_mul]
  have h := congrArg (τ (D.step (p i)).val) (y.property _ (hp i))
  rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel_left] at h
  exact congrArg (· - y.val) h)

theorem difference_apply (y : Y) (a : A) :
    (difference M D y).val.val a = ∑ i, (y.val.val (a * (D.step i).val) - y.val.val a) := by
  change (diffMap M D y).val a = _
  rw [diff_apply,Submodule.coe_sum,Finset.sum_apply]
  rfl

theorem class_value (y : Y) (a b : A) (e : DoubleCoset.mk Γ U a = DoubleCoset.mk Γ U b) :
    y.val.val a = y.val.val b := by
  obtain ⟨γ,hγ,u,hu,rfl⟩ := DoubleCoset.eq.mp e
  rw [mul_assoc,M.left _ y.val.property _ hγ]
  exact (congrFun (congrArg Subtype.val (y.property _ hu)) a).symm

variable [Finite (Classes Γ U)] [CharZero K]

omit [CharZero K] in
theorem finite_values (y : Y) (a : A) :
    (Set.range (fun h : H => y.val.val (a*h.val))).Finite := by
  apply (Set.finite_range (fun c : Classes Γ U => y.val.val c.out)).subset
  rintro _ ⟨h,rfl⟩
  exact ⟨DoubleCoset.mk Γ U (a*h.val),M.class_value y _ _ (out_eq' _)⟩

theorem kernel_fixed (y : Y) (e : difference M D y = 0) (a : A) (h : H) :
    y.val.val (a*h.val) = y.val.val a := by
  let x (g : H) := y.val.val (a*g.val)
  let s (g : H) (i : D.I) := g * D.step i
  have cover (g k : H) : ∃ i, x (s g i) = x k := by
    obtain ⟨i,hi⟩ := D.cover (a*g.val) (g⁻¹*k)
    rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc a g.val (g.val⁻¹ * _),mul_inv_cancel_left] at hi
    refine ⟨i,M.class_value y _ _ ?_⟩
    change DoubleCoset.mk Γ U (a*(g.val*(D.step i).val)) = _
    rw [← mul_assoc]
    exact hi
  have eq (g : H) : ∑ i, (x (s g i) - x g) = 0 := by
    have t := (M.difference_apply D y (a*g.val)).symm
    rw [e] at t
    simpa only [x,s,Subgroup.coe_mul,mul_assoc,Submodule.coe_zero,Pi.zero_apply] using t
  have c := harmonic_constant x (M.finite_values y a) s cover eq h 1
  simpa only [x,Subgroup.coe_one,mul_one] using c

theorem difference_square (y : Y) (e : difference M D (difference M D y) = 0) :
    difference M D y = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext a
  apply constant_difference (fun g : H => y.val.val (a*g.val)) (M.finite_values y a)
    (fun g i => g * D.step i) ((difference M D y).val.val a) _ 1
  intro g
  have t := (M.difference_apply D y (a*g.val)).symm.trans (M.kernel_fixed D _ e a g)
  simpa only [Subgroup.coe_mul,mul_assoc] using t

theorem lift_kernel [IsTopologicalGroup A] (op : IsOpen (U : Set A))
    (cp : IsCompact (U : Set A)) (le : U ≤ π.ker) (x : X) :
    ∃ y : M.M, M.p y = x ∧ ∀ a, ∀ h ∈ π.ker, y.val (a*h) = y.val a := by
  have fixed : x ∈ fixedSpace π U := fun g hg => by rw [MonoidHom.mem_ker.mp (le hg)]; rfl
  obtain ⟨y,hy,eq⟩ := fixed_preimage M.smooth_source M.p M.onto M.intertwine U cp fixed
  obtain ⟨T⟩ := transitions (Γ := Γ) op cp le
  have := M.fixed_source U
  obtain ⟨z,hz⟩ := adjust_by_range (K := K) (E := Y) (M.difference T) (M.difference_square T) ⟨y,hy⟩
  refine ⟨_,?_,fun a h hh => M.kernel_fixed T _ hz a ⟨h,hh⟩⟩
  change M.p (y - M.diffMap T z) = x
  rw [map_sub,eq,diff_apply,map_sum,Finset.sum_eq_zero,sub_zero]
  intro i _
  rw [map_sub,sub_eq_zero]
  refine (M.intertwine _ z.val).symm.trans ?_
  rw [MonoidHom.mem_ker.mp (T.step i).property]
  rfl

end
end ACSP.ClassSet.Occurrence
