import ACSP.ClassOrthogonalLift

/-! # Realization by complex-valued automorphic forms -/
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

end Occurrence

/-- A realization inside complex-valued smooth functions for a specified
abstract identification of the coefficient fields. -/
structure Realization (Γ : Subgroup A) (π : A →* X ≃ₗ[K] X) (e : K ≃+* ℂ) where
  forms : X →ₛₗ[e.toRingHom] (A → ℂ)
  inj : Function.Injective forms
  left : ∀ γ ∈ Γ, ∀ x a, forms x (γ*a) = forms x a
  right : ∀ g x a, forms (π g x) a = forms x (a*g)
  smooth : ∀ x, IsLocallyConstant (fun g => regular A ℂ g (forms x))
  finite : ∀ x, (Set.range (forms x)).Finite

namespace Occurrence
variable (D : ClassData Γ) (e : K ≃+* ℂ)

def realization : Realization Γ π e where
  forms := {
    toFun := fun x a => e ((M.liftForm D e x).val a)
    map_add' := by
      intro x y
      funext a
      rw [map_add,Submodule.coe_add,Pi.add_apply,Pi.add_apply,map_add]
    map_smul' := by
      intro c x
      funext a
      rw [map_smul,Submodule.coe_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]
      rfl }
  inj := by
    intro x y h
    have eq : M.liftForm D e x = M.liftForm D e y :=
      Subtype.ext (funext fun a => e.injective (congrFun h a))
    exact (M.liftForm_section D e x).symm.trans
      ((congrArg M.p eq).trans (M.liftForm_section D e y))
  left := fun γ h x a => congrArg e (M.left _ (M.liftForm D e x).property γ h a)
  right := by
    intro g x a
    exact congrArg (fun v : M.M => e (v.val a)) (M.liftForm_equivariant D e g x)
  smooth := fun x => (M.smooth _ (M.liftForm D e x).property).comp (fun f => e ∘ f)
  finite := by
    intro x
    let y := M.liftForm D e x
    obtain ⟨U,hU⟩ := open_fixed (σ := τ) (M.smooth_source y)
    have := D.fin U
    apply (Set.finite_range (fun c : Classes Γ U.toSubgroup => e (y.val c.out))).subset
    rintro _ ⟨a,rfl⟩
    exact ⟨DoubleCoset.mk Γ U.toSubgroup a,congrArg e
      (M.class_value (U := U.toSubgroup) ⟨y,hU⟩ _ a (out_eq' _))⟩

end Occurrence

end
end ACSP.ClassSet

