import ACSP.DeckLocalFrame

/-! # Gluing the section after cancellation of a tensor factor -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {f y : X ⟶ X} {L P M : X.Modules} {U V : X.Opens}
namespace DeckValue
set_option maxHeartbeats 1400000
variable (T : TensorPairing L P M) (i : (pullback f).obj M ≅ (pullback f).obj L)

open TopologicalSpace
structure Chart (L P : X.Modules) where
  dom : X.Opens
  l : Γ(L,dom)
  d : Γ(P,dom)
  left : LocalFrameMap.FrameOn L dom l
  right : LocalFrameMap.FrameOn P dom d

theorem cover (left : locallyFreeOne L) (right : locallyFreeOne P) :
    (⊤ : X.Opens) ≤ ⨆ C : Chart L P, C.dom := by
  intro x _
  obtain ⟨U,hu,l,hl⟩ := left x
  obtain ⟨V,hv,d,hd⟩ := right x
  exact Opens.mem_iSup.mpr ⟨⟨U ⊓ V,_,_,PointFrames.frame_restrict hl inf_le_left,
    PointFrames.frame_restrict hd inf_le_right⟩,hu,hv⟩

theorem glue (left : locallyFreeOne L) (right : locallyFreeOne P) :
    ∃ s : Γ(directImage P f,⊤), ∀ C : Chart L P, represents T i C.l C.d
      (LocalFrameMap.res (directImage P f) (show C.dom ≤ ⊤ from le_top) s) := by
  choose t ht using fun C : Chart L P => local_section T i C.left C.right
  let Q := directImage P f
  let F : TopCat.Sheaf Ab X := ⟨Q.presheaf,Q.isSheaf⟩
  have compat (C D : Chart L P) :
      Q.presheaf.map (homOfLE (inf_le_left : C.dom ⊓ D.dom ≤ C.dom)).op (t C) =
        Q.presheaf.map (homOfLE (inf_le_right : C.dom ⊓ D.dom ≤ D.dom)).op (t D) :=
    same_section T i (PointFrames.frame_restrict C.left inf_le_left)
      (PointFrames.frame_restrict C.right inf_le_left) (PointFrames.frame_restrict D.left inf_le_right)
      (restrict T i (ht C) inf_le_left) (restrict T i (ht D) inf_le_right)
  obtain ⟨s,hs⟩ := (F.existsUnique_gluing' (fun C : Chart L P => C.dom) ⊤
    (fun _ => homOfLE le_top) (cover left right) t compat).exists
  refine ⟨s,fun C => ?_⟩
  have e : LocalFrameMap.res Q (show C.dom ≤ ⊤ from le_top) s = t C := hs C
  rw [e]
  exact ht C

theorem global_frame (left : locallyFreeOne L) (right : locallyFreeOne P)
    {s : Γ(directImage P f,⊤)} (hs : ∀ C : Chart L P, represents T i C.l C.d
      (LocalFrameMap.res (directImage P f) (show C.dom ≤ ⊤ from le_top) s)) :
    LocalFrameMap.FrameOn ((pullback f).obj P) (f ⁻¹ᵁ ⊤) s := by
  apply frame_of_near
  intro x hx
  obtain ⟨C,hC⟩ := Opens.mem_iSup.mp (cover left right (show f x ∈ (⊤ : X.Opens) from hx))
  refine ⟨f ⁻¹ᵁ C.dom,f.preimage_mono le_top,hC,fun W b => ?_⟩
  have h := generates T i (hs C) C.left C.right W b
  let B := (pullback f).obj P
  change TensorFrame.Generator Γ(X,W) (B.presheaf.map (homOfLE b).op
    (B.presheaf.map (homOfLE (f.preimage_mono (show C.dom ≤ ⊤ from le_top))).op s)) at h
  erw [SectionProduct.restrict_twice B (f.preimage_mono (show C.dom ≤ ⊤ from le_top)) b
    (show Γ(B,f ⁻¹ᵁ ⊤) from s)] at h
  exact h

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
