import ACSP.TowerCoordinates

/-! # Restricting characters when the initial level shrinks

On the two arithmetic completions the map is an isomorphism over the
finite adeles. Restriction to the smaller inverse image commutes with
the local action and leaves the restriction to the kernel unchanged. -/
namespace ACSP.Arithmetic.TowerCoordinates
open Kernel OddTower
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {E D G k : Type} [Group E] [Group D] [Group G] [Field k]
    [TopologicalSpace E] [TopologicalSpace D] [IsTopologicalGroup E] [IsTopologicalGroup D]
    {π : E →* G} {δ : D →* G} (e : D ≃ₜ* E) (h : ∀ x, π (e x) = δ x)
    {U W H : Subgroup G} (le : W ≤ U)

def shrink (h : ∀ x, π (e x) = δ x) (le : W ≤ U) :
    V (U.comap π) k →ₗ[k] V (W.comap δ) k :=
  (deeper δ k le).comp (pull k (over e h U)).toLinearMap

include le h in
theorem shrink_action (onto : Function.Surjective π) (surj : Function.Surjective δ)
    (c : ∀ g ∈ H, ∀ u ∈ U, Commute g u) (d : ∀ g ∈ H, ∀ u ∈ W, Commute g u)
    (g : H) (f : V (U.comap π) k) :
    shrink e h le (act k onto c g f) = act k surj d g (shrink e h le f) := by
  rw [shrink,LinearMap.comp_apply,LinearEquiv.coe_coe,action e h onto surj c]
  obtain ⟨x,hx⟩ := surj g.val
  have mem : δ x ∈ H := hx.symm ▸ g.property
  rw [show g = ⟨δ x,mem⟩ from Subtype.ext hx.symm]
  apply Subtype.ext
  funext y
  change (act k surj c ⟨δ x,mem⟩ (pull k (over e h U) f)).val
    (Subgroup.inclusion (Subgroup.comap_mono le) y) = _
  rw [act_eval,act_eval]
  rfl

include le h in
theorem shrink_detects (f : V (U.comap π) k)
    (zero : project (k := k) δ W (shrink e h le f) = 0) :
    project (k := k) π U f = 0 :=
  detects e h f zero

include le h in
theorem shrink_injective {X : Type} [AddCommGroup X] [Module k X]
    (f : X →ₗ[k] V (U.comap π) k)
    (inj : Function.Injective ((project π U).comp f)) :
    Function.Injective ((project δ W).comp ((shrink e h le).comp f)) := by
  intro x y eq
  apply inj
  change project (k := k) π U (f x) = project (k := k) π U (f y)
  rw [← sub_eq_zero,← map_sub]
  apply shrink_detects e h le
  rw [map_sub,map_sub,sub_eq_zero]
  exact eq

end
end ACSP.Arithmetic.TowerCoordinates
