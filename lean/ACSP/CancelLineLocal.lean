import ACSP.LineFrameExpansion

/-! # Cancelling a common invertible factor on sections -/
namespace ACSP.Inversion.ProjectivePair.Cech.TensorPairing
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N B L : X.Modules} {U V W : X.Opens}
    (T : TensorPairing M B L) (S : TensorPairing N B L)
set_option maxHeartbeats 1200000

def agrees (x : Γ(M,U)) (y : Γ(N,U)) : Prop :=
  ∀ V : X.Opens, ∀ i : V ≤ U, ∀ t : Γ(B,V),
    T.mul V (LocalFrameMap.res M i x) t = S.mul V (LocalFrameMap.res N i y) t

theorem local_agrees {t : Γ(B,U)} (ht : LocalFrameMap.FrameOn B U t)
    {x : Γ(M,U)} {y : Γ(N,U)} (h : T.mul U x t = S.mul U y t) :
    T.agrees S x y := by
  intro V i b
  obtain ⟨a,rfl⟩ := (ht V i).2 b
  rw [map_smul,map_smul,T.natural,S.natural,h]

theorem agrees.restrict {x : Γ(M,U)} {y : Γ(N,U)}
    (h : T.agrees S x y) (i : V ≤ U) : T.agrees S (LocalFrameMap.res M i x) (LocalFrameMap.res N i y) := by
  intro W j b
  unfold LocalFrameMap.res
  rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice]
  exact h W _ b

theorem agrees.value {x : Γ(M,U)} {y : Γ(N,U)}
    (h : T.agrees S x y) (b : Γ(B,U)) : T.mul U x b = S.mul U y b := by
  have e := h U le_rfl b
  change T.mul U (M.presheaf.map (𝟙 _) x) b = S.mul U (N.presheaf.map (𝟙 _) y) b at e
  rw [M.presheaf.map_id,N.presheaf.map_id] at e
  exact e

theorem agrees.frame_unique {x : Γ(M,U)} {y z : Γ(N,U)}
    (h : T.agrees S x y) (g : T.agrees S x z)
    {b : Γ(B,U)} (hb : LocalFrameMap.FrameOn B U b) : y = z :=
  (S.frame b hb).1 ((h.value T S b).symm.trans (g.value T S b))

def FrameCover (B : X.Modules) (U : X.Opens) :=
  {V : X.Opens // V ≤ U ∧ ∃ b : Γ(B,V), LocalFrameMap.FrameOn B V b}

theorem frame_cover (line : locallyFreeOne B) (U : X.Opens) :
    U ≤ ⨆ j : FrameCover B U, j.val := by
  intro x hx
  obtain ⟨V,hv,b,hb⟩ := line x
  exact Opens.mem_iSup.mpr ⟨⟨U ⊓ V,inf_le_left,_,PointFrames.frame_restrict hb inf_le_right⟩,hx,hv⟩

theorem agrees.unique (line : locallyFreeOne B) {x : Γ(M,U)} {y z : Γ(N,U)}
    (h : T.agrees S x y) (g : T.agrees S x z) : y = z := by
  let F : TopCat.Sheaf Ab X := ⟨N.presheaf,N.isSheaf⟩
  apply F.eq_of_locally_eq' (fun j : FrameCover B U => j.val) U
    (fun j => homOfLE j.property.1) (frame_cover line U)
  intro j
  obtain ⟨_,hb⟩ := j.property.2
  exact (h.restrict T S j.property.1).frame_unique T S (g.restrict T S j.property.1) hb

end
end ACSP.Inversion.ProjectivePair.Cech.TensorPairing
