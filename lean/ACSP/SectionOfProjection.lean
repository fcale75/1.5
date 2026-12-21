import ACSP.FrameInverseImage

/-! # Restriction of a line bundle along a scheme morphism -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {L : Y.Modules} {M : X.Modules} {U V : Y.Opens}

variable {i : X ⟶ Y}
    (e : (Scheme.Modules.pullback i).obj L ≅ M)

def alongSection (e : (Scheme.Modules.pullback i).obj L ≅ M) :
    L ⟶ (Scheme.Modules.pushforward i).obj M :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv L M e.hom

theorem alongSection_res (h : V ≤ U) (u : Γ(L,U)) :
    M.presheaf.map (homOfLE (i.preimage_mono h)).op ((alongSection e).app U u) =
    (alongSection e).app V (L.presheaf.map (homOfLE h).op u) :=
  (congrArg (fun a : Γ(L,U) ⟶ Γ(M,i ⁻¹ᵁ V) => a u)
    ((alongSection e).mapPresheaf.naturality (homOfLE h).op)).symm

theorem alongSection_frame {u : Γ(L,U)} (frame : LocalFrameMap.FrameOn L U u) :
    LocalFrameMap.FrameOn M (i ⁻¹ᵁ U) ((alongSection e).app U u) := by
  exact LocalFrameMap.frame_iso e (LocalFrameMap.inverseImage_frame i frame)

end
end ACSP.Inversion.ProjectivePair.Cech
