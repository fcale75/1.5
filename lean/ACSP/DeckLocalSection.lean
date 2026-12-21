import ACSP.DeckValueUnique
import ACSP.LineFrameTensorBasis
import ACSP.DeckComposition

/-! # Cancelling a common tensor factor on a trivializing open

For L ⊗ P ≅ M and i : f*M ≅ f*L, the local section c f*d of f*P
is characterized by c i(f*(l ⊗ d)) = f*l. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {f y : X ⟶ X} {L P M : X.Modules} {U V : X.Opens}
namespace DeckValue
set_option maxHeartbeats 1400000
variable (T : TensorPairing L P M) (i : (pullback f).obj M ≅ (pullback f).obj L)

theorem gen {l : Γ(L,U)} (hl : LocalFrameMap.FrameOn L U l) :
    TensorFrame.Generator Γ(X,U) l := by
  have h := hl U le_rfl
  change TensorFrame.Generator Γ(X,U) (L.presheaf.map (𝟙 (.op U)) l) at h
  rwa [L.presheaf.map_id] at h

def image (l : Γ(L,U)) (d : Γ(P,U)) : Γ((pullback f).obj L,f ⁻¹ᵁ U) :=
  (alongSection i).app U (T.mul U l d)

theorem basis {l : Γ(L,U)} {d : Γ(P,U)}
    (hl : LocalFrameMap.FrameOn L U l) (hd : LocalFrameMap.FrameOn P U d) :
    TensorFrame.Generator Γ(X,f ⁻¹ᵁ U) (image T i l d) :=
  gen (alongSection_frame i (PointFrames.product_frame T hl hd))

def represents (l : Γ(L,U)) (d : Γ(P,U)) (s : Γ((pullback f).obj P,f ⁻¹ᵁ U)) : Prop :=
  ∃ c : Γ(X,f ⁻¹ᵁ U), c • image T i l d = LocalFrameMap.pullSection f L U l ∧
    c • LocalFrameMap.pullSection f P U d = s

theorem local_section {l : Γ(L,U)} {d : Γ(P,U)}
    (hl : LocalFrameMap.FrameOn L U l) (hd : LocalFrameMap.FrameOn P U d) :
    ∃ s, represents T i l d s := by
  obtain ⟨c,hc⟩ := (basis T i hl hd).2 (LocalFrameMap.pullSection f L U l)
  exact ⟨_,c,hc,rfl⟩

theorem image_left (a : Γ(X,U)) (l : Γ(L,U)) (d : Γ(P,U)) :
    image T i (a • l) d = f.app U a • image T i l d := by
  rw [image,_root_.map_smul,LinearMap.smul_apply]
  exact (alongSection i).app_smul _ _

theorem image_right (a : Γ(X,U)) (l : Γ(L,U)) (d : Γ(P,U)) :
    image T i l (a • d) = f.app U a • image T i l d := by
  rw [image,_root_.map_smul]
  exact (alongSection i).app_smul _ _

theorem same_section {l l' : Γ(L,U)} {d d' : Γ(P,U)} {s s' : Γ((pullback f).obj P,f ⁻¹ᵁ U)}
    (hl : LocalFrameMap.FrameOn L U l) (hd : LocalFrameMap.FrameOn P U d)
    (hl' : LocalFrameMap.FrameOn L U l')
    (v : represents T i l d s) (w : represents T i l' d' s') : s = s' := by
  obtain ⟨c,hc,rfl⟩ := v
  obtain ⟨b,hb,rfl⟩ := w
  obtain ⟨a,rfl⟩ := (gen hd).2 d'
  have h : c • image T i l' d = LocalFrameMap.pullSection f L U l' := by
    obtain ⟨r,rfl⟩ := (gen hl).2 l'
    rw [image_left,smul_comm,hc,LocalFrameMap.pull_smul]
  rw [image_right,← mul_smul] at hb
  have eq : c = b * f.app U a := (basis T i hl' hd).1 (h.trans hb.symm)
  rw [eq,mul_smul,LocalFrameMap.pull_smul]

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech
