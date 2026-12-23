import DoubleQuotient

/-! # The cokernel of the unit is invertible -/
namespace ACSP.Polarization.DoubleCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Finite.FlatTraceBasis
noncomputable section
set_option maxHeartbeats 2700000
variable {X Y : Scheme.{0}} [X.IsSeparated] [IsLocallyNoetherian X]
    [AlgebraicGeometry.IsReduced X] (f : Y ⟶ X) [Surjective f] [IsFinite f] [Flat f]

theorem line (d : ∀ x, f.finrank x = 2) : locallyFreeOne (quotient f) := by
  intro x
  obtain ⟨_,⟨⟨U,aff,⟨b⟩⟩,rfl⟩,m,_⟩ :=
    Opens.isBasis_iff_nbhd.mp (finiteFlatTraceOpen_isBasis f d) (show x ∈ (⊤ : X.Opens) from trivial)
  let t := generator (f.app U).hom b
  refine ⟨U,m,(seq f).g.app U t,affine_frame ?_⟩
  intro V h av
  change TensorFrame.Generator Γ(X,V) (LocalFrameMap.res (seq f).X₃ h ((seq f).g.app U t))
  erw [← LocalFrameMap.naturality (seq f).g h (show Γ((seq f).X₂,U) from t)]
  refine quotient_frame f av (Y.presheaf.map
    (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => h hx)).op t) ?_
  exact DoubleCover.restrict (f.app U).hom (X.presheaf.map (homOfLE h).op).hom
    (Y.presheaf.map (homOfLE (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => h hx)).op).hom
    (f.app V).hom
    (Affine.RestrictionRingPushout.affineRestriction_isPushout f h aff av (aff.preimage f)).flip b

end
end ACSP.Polarization.DoubleCover
#print axioms ACSP.Polarization.DoubleCover.line
