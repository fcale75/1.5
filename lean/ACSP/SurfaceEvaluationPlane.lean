import ACSP.EvaluationComparison

/-! # Transporting the two actions from the elliptic surface

Multiplication by the extra sections and restriction to z = 0 give
maps of evaluation sequences in opposite directions. Multiplication
by the section vanishing at y = 0 need only be injective on H¹.
-/
namespace ACSP.Arithmetic.Dihedral
open Levels Inversion
noncomputable section
variable {k R M Z : Type} [Field k] [Group R] [AddCommGroup M] [Module k M]
    [AddCommGroup Z] [Module k Z] {D : Evaluation k M Z}

variable {M₃ Z₃ N Y : Type} [AddCommGroup M₃] [Module k M₃] [AddCommGroup Z₃] [Module k Z₃]
    [AddCommGroup N] [Module k N] [AddCommGroup Y] [Module k Y]
    {D₃ : Evaluation k M₃ Z₃} {S : Evaluation k N Y}
    {A : Action D R} {s u : A.Δ}

structure Surface (A : Action D R) (s u : A.Δ) (D₃ : Evaluation k M₃ Z₃)
    (S : Evaluation k N Y) where
  extra : Comparison D₃ D
  restrict : Comparison D₃ S
  line : Y →ₗ[k] k
  line_inj : Function.Injective line
  multiply : (k × k) →ₗ[k] N
  inj : Function.Injective multiply
  s₃ : M₃ →ₗ[k] M₃
  u₃ : M₃ →ₗ[k] M₃
  σ : N →ₗ[k] N
  υ : N →ₗ[k] N
  extra_s : ∀ z, extra.mid (s₃ z) = A.middle s (extra.mid z)
  extra_u : ∀ z, extra.mid (u₃ z) = A.middle u (extra.mid z)
  restrict_s : ∀ z, restrict.mid (s₃ z) = σ (restrict.mid z)
  restrict_u : ∀ z, restrict.mid (u₃ z) = υ (restrict.mid z)
  reflect : ∃ c : k, ∀ x y, σ (multiply (x,y)) = c • multiply (x,-y)
  shear : ∃ c : k, ∀ x y, υ (multiply (x,y)) = c • multiply (x,y-2*x)

namespace Surface
variable (d : Surface A s u D₃ S)

def cohomology : M ≃ₗ[k] k × k :=
  (d.extra.equiv.symm.trans d.restrict.equiv).trans
    (LinearEquiv.ofBijective d.multiply (section_bijective S d.line d.line_inj d.multiply d.inj)).symm

theorem compare (z : M₃) :
    d.multiply (d.cohomology (d.extra.mid z)) = d.restrict.mid z := by
  let e := LinearEquiv.ofBijective d.multiply
    (section_bijective S d.line d.line_inj d.multiply d.inj)
  change e (e.symm (d.restrict.equiv (d.extra.equiv.symm (d.extra.equiv z)))) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
  rfl

def plane [NeZero (2 : k)] : Plane A s u where
  P := d.cohomology
  h := -2
  ne := neg_ne_zero.mpr (NeZero.ne _)
  diagonal := by
    obtain ⟨c,hc⟩ := d.reflect
    refine ⟨c,?_⟩
    intro w
    obtain ⟨z,rfl⟩ := d.extra.bijective.2 w
    apply d.inj
    rw [← d.extra_s,d.compare,d.restrict_s,← d.compare,map_smul]
    exact hc _ _
  shear := by
    obtain ⟨c,hc⟩ := d.shear
    refine ⟨c,?_⟩
    intro w
    obtain ⟨z,rfl⟩ := d.extra.bijective.2 w
    apply d.inj
    rw [← d.extra_u,d.compare,d.restrict_u,← d.compare,map_smul,neg_mul,← sub_eq_add_neg]
    exact hc _ _

end Surface
end
end ACSP.Arithmetic.Dihedral
