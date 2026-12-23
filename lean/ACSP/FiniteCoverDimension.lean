import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Order.KrullDimension

/-! # A surjective finite morphism preserves Krull dimension

Discrete fibres make each strict specialization stay strict.
Closedness lifts any chain ending at a chosen image.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Order
noncomputable section
set_option maxHeartbeats 1900000
variable {k : Type} [Field k]

variable {X Y : Scheme.{0}} (f : X ⟶ Y)

theorem strict_of_discrete [LocallyQuasiFinite f] : StrictMono f := by
  intro x y h
  refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
    ((Scheme.le_iff_specializes.mp h.le).map f.continuous)) ?_
  intro ge
  have e := (Scheme.le_iff_specializes.mp h.le).map f.continuous
  have eq := (Scheme.le_iff_specializes.mp ge).antisymm e
  exact h.ne' ((f.isDiscrete_preimage_singleton (f y)).eq_of_specializes
    (Scheme.le_iff_specializes.mp h.le) rfl eq.eq)

theorem finite_height [IsFinite f] (x : X) : height x = height (f x) := by
  apply height_eq_of_strictMono f (strict_of_discrete f)
  intro a b lt
  obtain ⟨c,hc,ec⟩ := f.isClosedMap.specializingMap (Scheme.le_iff_specializes.mp lt.le)
  refine ⟨c,lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hc) ?_,ec⟩
  intro ge
  apply lt.not_ge
  rw [← ec]
  exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp ge).map f.continuous)

theorem finite_dimension [IsFinite f] [Surjective f] : krullDim X = krullDim Y := by
  rw [krullDim_eq_iSup_height,krullDim_eq_iSup_height]
  simp_rw [finite_height f]
  exact f.surjective.iSup_comp (fun y => (height y : WithBot ℕ∞))

end
end ACSP.Inversion.ProjectivePair.Cech
