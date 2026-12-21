import ACSP.ClassOrthogonalAverage

/-! # Every automorphic subquotient has an equivariant section -/
namespace ACSP.ClassSet
open Filter Topology Weil Picard DoubleCoset
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Field K] [CharZero K] [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X}
local notation "R" => regular A K

variable (M : Occurrence Γ π)
local notation "τ" => Shear.restrict (regular A K) M.M M.stable

namespace Occurrence
variable (D : ClassData Γ) (e : K ≃+* ℂ)
local notation "pair" => D.innerValue e

theorem orthogonal_surjective :
    Function.Surjective (M.p.comp (M.orthogonal D e).subtype) := by
  intro a
  obtain ⟨y,rfl⟩ := M.onto a
  obtain ⟨W,hW⟩ := open_fixed (σ := τ) (M.smooth_source y)
  let U := D.base ⊓ W
  have cp : IsCompact (U : Set A) := D.compact.inter_right W.isClosed
  have := D.fin U
  have := M.fixed_source U.toSubgroup
  let Z := M.p.ker ⊓ fixedSpace (τ) U.toSubgroup
  have : FiniteDimensional K Z := Submodule.finiteDimensional_of_le
    (show Z ≤ fixedSpace (τ) U.toSubgroup from inf_le_right)
  obtain ⟨z,hz,h⟩ := M.remove_projection D e Z y
  have fy : y ∈ fixedSpace (τ) U.toSubgroup := fun u hu => hW u hu.2
  refine ⟨⟨y-z,M.orthogonal_of_fixed D e U.toSubgroup cp _
    ((fixedSpace (τ) U.toSubgroup).sub_mem fy hz.2) h⟩,?_⟩
  change M.p (y-z) = M.p y
  rw [map_sub,LinearMap.mem_ker.mp hz.1,sub_zero]

theorem orthogonal_injective :
    Function.Injective (M.p.comp (M.orthogonal D e).subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have mem : x.val.val ∈ ClassData.forms Γ K := ⟨M.left _ x.val.property,M.smooth _ x.val.property⟩
  exact Subtype.ext (Subtype.ext (D.innerValue_definite e mem
    ((M.mem_orthogonal D e x.val).mp x.property x.val hx)))

def orthogonalEquiv : M.orthogonal D e ≃ₗ[K] X :=
  LinearEquiv.ofBijective (M.p.comp (M.orthogonal D e).subtype)
    ⟨M.orthogonal_injective D e,M.orthogonal_surjective D e⟩

def liftForm : X →ₗ[K] M.M :=
  (M.orthogonal D e).subtype.comp (M.orthogonalEquiv D e).symm.toLinearMap

theorem liftForm_section (x : X) : M.p (M.liftForm D e x) = x :=
  (M.orthogonalEquiv D e).apply_symm_apply x

theorem liftForm_equivariant (g : A) (x : X) :
    M.liftForm D e (π g x) = τ g (M.liftForm D e x) := by
  have mem : M.liftForm D e x ∈ M.orthogonal D e := ((M.orthogonalEquiv D e).symm x).property
  let y : M.orthogonal D e := ⟨_,M.orthogonal_stable D e g _ mem⟩
  suffices (M.orthogonalEquiv D e).symm (π g x) = y from congrArg Subtype.val this
  apply (M.orthogonalEquiv D e).symm_apply_eq.mpr
  exact (congrArg (π g) (M.liftForm_section D e x).symm).trans (M.intertwine g _)

end Occurrence

end
end ACSP.ClassSet

