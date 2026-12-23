import ACSP.FlatFrameComparison

namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
set_option maxHeartbeats 2200000
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {p q : Z ⟶ Y} {g : Z ⟶ X}
  {M N : X.Modules} {U : X.Opens}


theorem flat_frame_local (sq : IsPullback p q f f) [IsAffineHom f] [Flat f] [Surjective f]
    (aff : IsAffineOpen U) {e : Γ(M,U)} (he : FrameOn M U e)
    (x : Γ(directImage M f,U))
    (eq : (viaMap (rfl : p ≫ f = p ≫ f) M).app U x =
          (viaMap sq.w.symm M).app U x) :
    ∃ y, (pull f M).app U y = x := by
  obtain ⟨c,hc⟩ := (pull_generator f he).2 x
  change c • pullSection f M U e = x at hc
  rw [← hc,viaMap_on_frame,viaMap_on_frame] at eq
  have w := (pull_generator (p ≫ f) he).1 eq
  let i := homOfLE (show p ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ q ⁻¹ᵁ (f ⁻¹ᵁ U) ≤ (p ≫ f) ⁻¹ᵁ U from inf_le_left)
  have h := congrArg (Z.presheaf.map i.op) w
  change (p.appLE _ _ (viaMap_open (rfl : p ≫ f = p ≫ f) U) ≫ Z.presheaf.map i.op) c =
    (q.appLE _ _ (viaMap_open sq.w.symm U) ≫ Z.presheaf.map i.op) c at h
  rw [Scheme.Hom.appLE_map,Scheme.Hom.appLE_map] at h
  obtain ⟨b,hb⟩ := flat_coefficient sq aff c h
  refine ⟨b • e,?_⟩
  change pullSection f M U (b • e) = x
  rw [pull_smul,hb,hc]

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
