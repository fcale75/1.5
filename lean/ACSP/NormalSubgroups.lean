import ACSP.OddDivision
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Consequences of the normal subgroup theorem

If all commutators were central, every centralizer would be normal.
For a noncentral element its centralizer is proper and contains that
element. This rules out a central commutator subgroup.
-/
namespace ACSP
open Subgroup
open scoped commutatorElement

def CentralOrFull (G : Type*) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → N ≤ center G ∨ N = ⊤

namespace CentralOrFull
variable {G : Type*} [Group G] (normal : CentralOrFull G)
    {a : G} (nc : a ∉ center G)

include normal nc in
theorem perfect : Group.IsPerfect G := by
  constructor
  rcases normal (commutator G) inferInstance with h|h
  · let C := centralizer ({a} : Set G)
    have n : C.Normal := by
      constructor
      intro x hx g
      have c : ⁅g,x⁆ ∈ center G := h (commutator_mem_commutator (mem_top g) (mem_top x))
      have m : ⁅g,x⁆ ∈ C := mem_centralizer_iff.mpr (fun y _ => mem_center_iff.mp c y)
      simpa only [commutatorElement_def, mul_assoc, inv_mul_cancel, mul_one] using C.mul_mem m hx
    rcases normal C n with z|z
    · exact (nc (z (mem_centralizer_singleton_iff.mpr rfl))).elim
    apply (nc _).elim
    exact mem_center_iff.mpr fun g => mem_centralizer_singleton_iff.mp
      (show g ∈ C by rw [z]; trivial)
  exact h

include normal nc in
theorem simple : IsSimpleGroup (G ⧸ center G) := by
  let Z := center G
  let p := QuotientGroup.mk' Z
  have onto := QuotientGroup.mk'_surjective Z
  have : Nontrivial (G ⧸ Z) :=
    QuotientGroup.nontrivial_iff.mpr (fun e => nc (show a ∈ Z by rw [e]; trivial))
  constructor
  intro N nN
  rcases normal (N.comap p) inferInstance with h|h
  · left
    apply bot_unique
    intro y hy
    obtain ⟨g,rfl⟩ := onto y
    exact (QuotientGroup.eq_one_iff g).mpr (h hy)
  · right
    exact Subgroup.comap_injective onto (h.trans (Subgroup.comap_top p).symm)

include normal in
theorem finite_quotient [Infinite G] [Finite (center G)] {H : Type*} [Group H] [Finite H]
    (f : G →* H) (x : G) : f x = 1 := by
  rcases normal f.ker inferInstance with h|h
  · let p := QuotientGroup.mk' (center G)
    let l := QuotientGroup.lift f.ker p (by rw [QuotientGroup.ker_mk']; exact h)
    have : Finite (G ⧸ f.ker) := Finite.of_injective _ (QuotientGroup.quotientKerEquivRange f).injective
    have : Function.Surjective l := by
      intro y
      obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (center G) y
      exact ⟨QuotientGroup.mk g,rfl⟩
    have : Finite (G ⧸ center G) := Finite.of_surjective l this
    have : Finite G := Finite.of_injective _ (Subgroup.groupEquivQuotientProdSubgroup (s := center G)).injective
    exact (not_finite G).elim
  exact (show x ∈ f.ker by rw [h]; trivial)

end CentralOrFull
end ACSP
