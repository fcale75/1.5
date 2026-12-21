import ACSP.UnitVector
import Mathlib.GroupTheory.Commutator.Basic

/-!
# The product of two point reflections

If g carries the negative axis to a line in the standard plane after
the change of basis T, then T⁻¹[g,s]T fixes the perpendicular pointwise.
Only the formula for the action of s on its perpendicular is used.
-/
namespace ACSP.Hermitian.Form
open scoped commutatorElement

variable {D V : Type*} [Ring D] [StarRing D] [AddCommGroup V] [Module D V]
    {H : Form D V} {u v e : V}

def Preserves (H : Form D V) (g : V ≃ₗ[D] V) : Prop :=
  ∀ x y, H.h (g x) (g y) = H.h x y

/-- Pointwise stabilizer of the perpendicular to the two coordinate axes. -/
def supported (H : Form D V) (e u : V) : Subgroup (V ≃ₗ[D] V) where
  carrier := {g | ∀ x, H.h x e = 0 → H.h x u = 0 → g x = x}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := by
    intro a b ha hb x he hu
    rw [LinearEquiv.mul_apply,hb x he hu,ha x he hu]
  inv_mem' := by
    intro a ha x he hu
    change a.symm x = x
    exact a.symm_apply_eq.mpr (ha x he hu).symm

theorem two_axes (s g T : V ≃ₗ[D] V) (reflect : ∀ x, H.h x e = 0 → s x = -x)
    (hg : H.Preserves g) (hT : H.Preserves T) (fix : T e = e)
    (span : ∃ a b : D, g e = a • e + b • T u) :
    T⁻¹ * ⁅g,s⁆ * T ∈ H.supported e u := by
  obtain ⟨a,b,eq⟩ := span
  intro x he hu
  have pe : H.h (T x) e = 0 := by
    have h := hT x e
    rwa [fix,he] at h
  have pu := (hT x u).trans hu
  have perp : H.h (g.symm (T x)) e = 0 := by
    rw [← hg (g.symm (T x)) e,g.apply_symm_apply,eq,H.add_right,H.mul_right,H.mul_right,pe,pu]
    simp
  have sneg : s.symm (T x) = -(T x) := by
    apply s.injective
    rw [s.apply_symm_apply,map_neg,reflect _ pe,neg_neg]
  rw [commutatorElement_def]
  change T.symm (g (s (g.symm (s.symm (T x))))) = x
  rw [sneg,map_neg,map_neg,reflect _ perp,neg_neg,g.apply_symm_apply,T.symm_apply_apply]

/-- The explicit change of basis fixes the negative axis and sends u to
the normalized direction v. Membership of g e in their span suffices. -/
theorem in_coordinate_subgroup (s g : V ≃ₗ[D] V)
    (reflect : ∀ x, H.h x e = 0 → s x = -x) (hg : H.Preserves g)
    (eu : H.h e u = 0) (ev : H.h e v = 0)
    (hu : H.h u u = 1) (hv : H.h v v = 1)
    {d c : D} (ld : d * (1 + H.h u u) = 1) (rd : (1 + H.h u u) * d = 1)
    (lc : c * (1 + H.h u v) = 1) (rc : (1 + H.h u v) * c = 1)
    (span : ∃ a b : D, g e = a • e + b • v) :
    let T := carry hu hv ld rd lc rc
    T⁻¹ * ⁅g,s⁆ * T ∈ H.supported e u := by
  apply two_axes s g _ reflect hg (carry_form hu hv ld rd lc rc)
    (fixes_perp hu hv ld rd lc rc eu ev)
  rwa [carry_apply hu hv ld rd lc rc]

end ACSP.Hermitian.Form
