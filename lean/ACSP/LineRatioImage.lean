import ACSP.LineRegularAlong

/-! # Ratios computed on the direct image -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] [AddCommGroup P]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of k)) (r : P → X)
    (R : LocalFunctions k P)
set_option maxHeartbeats 1100000

variable {q r R} {L : X.Modules} {Y : Scheme.{0}} {π : X ⟶ Y}
    {p : Y ⟶ Spec (CommRingCat.of k)} (over : π ≫ p = q)
    (reg : RegularAlong q r R) {U : Y.Opens}
    (ev : P → Sections p ((Scheme.Modules.pushforward π).obj L) U →ₗ[k] k)
    (test : ∀ x t, ev x t = 0 ↔ ¬ GeneratesNear L (r x) (U := π ⁻¹ᵁ U) t)

include over reg test in
theorem image_ratio (s t : Sections p ((Scheme.Modules.pushforward π).obj L) U)
    (x : P) (ht : ev x t ≠ 0) : (fun y => ev y s / ev y t) ∈ R.ring x := by
  let g : Sections q L (π ⁻¹ᵁ U) →ₗ[k] Sections p ((Scheme.Modules.pushforward π).obj L) U :=
    { toFun := fun w => w
      map_add' := fun _ _ => rfl
      map_smul' := fun c w => by
        have h := BundleChain.scalar_over over (𝟙 ((Scheme.Modules.pushforward π).obj L)) c
        rw [Category.comp_id,Category.id_comp] at h
        exact congrArg (fun f => (Scheme.Modules.Hom.app f U) w) h.symm }
  exact regular_ratio reg (fun y => (ev y).comp g) test s t x ht

end
end ACSP.Inversion.ProjectivePair.Cech
