import ACSP.EvaluationComparison

/-! # Restriction via the divisor z = 0

Write B for z = 0 and S for z = t = 0. In coordinates x,x-z the
twist by -B has factors of degrees 1,-1, with all other degrees 1.
Use Künneth bases for H⁰(B,L) and H¹(A,L(-B)). The curve
(x,a,-x,0) with a ≠ 0 meets B where its generating section is
nonzero. No nonzero multiple of that section extends to A.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k : Type} [Field k]
variable {M Z N Y : Type} [AddCommGroup M] [Module k M] [AddCommGroup Z] [Module k Z]
    [AddCommGroup N] [Module k N] [AddCommGroup Y] [Module k Y]
    {D : Evaluation k M Z} {S : Evaluation k N Y}

structure DivisorRestriction (k Z Y : Type) [Field k] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] where
  global : Type
  [globalAdd : AddCommGroup global]
  [globalMod : Module k global]
  sections : global →ₗ[k] k
  twist_zero : Function.Injective sections
  curve : Type
  [curveAdd : AddCommGroup curve]
  [curveMod : Module k curve]
  negative : Subsingleton curve
  onCurve : global →ₗ[k] curve
  atPoint : curve →ₗ[k] k
  value : k
  nonzero : value ≠ 0
  meet : ∀ x, value * sections x = atPoint (onCurve x)
  boundary : k →ₗ[k] k
  includeTwist : k →ₗ[k] Z
  toDivisor : Z →ₗ[k] k
  exact₀ : boundary.ker = sections.range
  exact₁ : includeTwist.ker = boundary.range
  exact₂ : toDivisor.ker = includeTwist.range
  twist_two : Function.Surjective toDivisor
  extras : k ≃ₗ[k] Y

namespace DivisorRestriction
attribute [instance] globalAdd globalMod curveAdd curveMod
variable (B : DivisorRestriction k Z Y)

theorem vanishes (x : B.global) : B.sections x = 0 := by
  have e : B.onCurve x = 0 := B.negative.elim _ _
  apply (mul_eq_zero.mp _).resolve_left B.nonzero
  rw [B.meet,e,map_zero]

theorem no_sections : Subsingleton B.global := by
  exact ⟨fun x y => B.twist_zero ((B.vanishes x).trans (B.vanishes y).symm)⟩

theorem connecting : Function.Bijective B.boundary := by
  have h : Function.Injective B.boundary := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have m : a ∈ B.boundary.ker := LinearMap.mem_ker.mpr ha
    rw [B.exact₀] at m
    obtain ⟨x,rfl⟩ := m
    exact B.vanishes x
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h⟩

theorem restrict_bijective : Function.Bijective B.toDivisor := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,B.twist_two⟩
  intro z hz
  have m : z ∈ B.toDivisor.ker := LinearMap.mem_ker.mpr hz
  rw [B.exact₂] at m
  obtain ⟨a,rfl⟩ := m
  apply LinearMap.mem_ker.mp
  rw [B.exact₁]
  exact B.connecting.2 a

def comparison (res : M →ₗ[k] N)
    (base : ∀ a, res (D.ι a) = S.ι a)
    (right : ∀ x, S.π (res x) = B.extras (B.toDivisor (D.π x))) :
    Comparison D S where
  mid := res
  fibre := 1
  ne := one_ne_zero
  base a := by rw [one_mul,base]
  right := B.extras.toLinearMap.comp B.toDivisor
  full := B.extras.bijective.comp B.restrict_bijective
  over := right

end DivisorRestriction
end
end ACSP.Arithmetic.Dihedral
