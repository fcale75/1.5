import ACSP.SectionOfProjection

/-! # Nonvanishing after restriction along a section of the projection -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {L : Y.Modules} {M : X.Modules} {U V : Y.Opens}

variable {π : Y ⟶ X} {i : X ⟶ Y} (sec : i ≫ π = 𝟙 X)
    (e : (Scheme.Modules.pullback i).obj L ≅ M)

theorem alongSection_near (line : LineBundle L) (x : X) (hx : i x ∈ U) (u : Γ(L,U)) :
    GeneratesNear M x (U := i ⁻¹ᵁ U) ((alongSection e).app U u) ↔
      GeneratesNear L (i x) u := by
  obtain ⟨W,hw,a,_,gen⟩ := line (i x)
  let V := U ⊓ W
  have h : V ≤ U := inf_le_left
  have b : V ≤ W := inf_le_right
  have mem : i x ∈ V := ⟨hx,hw⟩
  let z := L.presheaf.map (homOfLE b).op a
  have frame : LocalFrameMap.FrameOn L V z := by
    intro T c
    unfold LocalFrameMap.res z
    rw [SectionProduct.restrict_twice]
    exact gen T _
  obtain ⟨c,hc⟩ := (gen V b).2 (L.presheaf.map (homOfLE h).op u)
  change c • z = L.presheaf.map (homOfLE h).op u at hc
  erw [← generates_restrict h _ mem,← generates_restrict (L := M) (i.preimage_mono h) x mem,
    alongSection_res e h,← hc,(alongSection e).app_smul]
  change GeneratesNear M x (i.app V c •
    (show Γ(M,i ⁻¹ᵁ V) from (alongSection e).app V z)) ↔ _
  erw [generates_basic (alongSection_frame e frame),generates_basic frame,
    ← Scheme.preimage_basicOpen]
  rfl

def evalOnImage (sec : i ≫ π = 𝟙 X) (e : (Scheme.Modules.pullback i).obj L ≅ M) :
    (Scheme.Modules.pushforward π).obj L ⟶ M :=
  (Scheme.Modules.pushforward π).map (alongSection e) ≫
    (Scheme.Modules.pushforwardComp i π).hom.app M ≫
      (Scheme.Modules.pushforwardCongr sec).hom.app M ≫
        (Scheme.Modules.pushforwardId X).hom.app M

theorem section_preimage (sec : i ≫ π = 𝟙 X) (W : X.Opens) : W = i ⁻¹ᵁ (π ⁻¹ᵁ W) := by
  ext x
  change x ∈ W ↔ π (i x) ∈ W
  rw [← Scheme.Hom.comp_apply,sec]
  rfl

theorem evalOnImage_near (line : LineBundle L) (x : X) {W : X.Opens} (hx : x ∈ W)
    (u : Γ(L,π ⁻¹ᵁ W)) :
    GeneratesNear M x ((evalOnImage sec e).app W u) ↔ GeneratesNear L (i x) u := by
  have h := section_preimage sec W
  exact (generates_restrict (L := M) h.le x hx
    ((alongSection e).app _ u)).trans (alongSection_near e line x (h.le hx) u)

end
end ACSP.Inversion.ProjectivePair.Cech
