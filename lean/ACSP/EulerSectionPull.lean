import ACSP.EulerProductBounds
import ACSP.ExternalTensorLinear
import ACSP.EulerSectionBounds
import ACSP.LineFrameNear

namespace ACSP.Polarization.Euler
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair.Cech LocalFrameMap
open Module PicardSystem
noncomputable section
set_option maxHeartbeats 3000000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (P : PicardSystem X.left A) (Q : PicardSystem Y.left B) (f : X ⟶ Y)

def pull_equiv (b : B) :
    Sections Y.hom (directImage (Q.rep b) f.left) ⊤ ≃ₗ[k]
      Sections X.hom (P.rep (Q.pullClass P f.left b)) ⊤ :=
  let i := Q.comparison P f.left b
  (TensorPairing.imageSections (Over.w f) ((Scheme.Modules.pullback f.left).obj (Q.rep b)) ⊤).symm.trans
    (LinearEquiv.ofBijective (onSections X.hom i.hom ⊤)
      (ConcreteCategory.bijective_of_isIso (i.hom.app ⊤)))

theorem finite_sections (h : lineFinite X) (a : A) :
    Module.Finite k (Sections X.hom (P.rep a) ⊤) := by
  have := h _ (P.line a) 0
  exact Module.Finite.of_injective (FirstPull.sectionsEquiv X.hom (P.rep a)).toLinearMap
    (FirstPull.sectionsEquiv X.hom (P.rep a)).injective

include P in
theorem finite_direct (h : lineFinite X) (b : B) :
    Module.Finite k (Sections Y.hom (directImage (Q.rep b) f.left) ⊤) := by
  have := finite_sections P h (Q.pullClass P f.left b)
  exact Module.Finite.of_injective (pull_equiv P Q f b).toLinearMap (pull_equiv P Q f b).injective

theorem frame_power (R : PicardSystem Y.left B) (a : B)
    {U : Y.left.Opens} (cut : cuts R a U) (n : ℕ) :
    ∃ t, FrameOn (R.rep (n • a)) U t := by
  by_cases hn : n = 0
  · rw [hn,zero_smul]
    obtain ⟨e,he⟩ := R.unit_section
    exact ⟨_,PointFrames.frame_restrict he le_top⟩
  obtain ⟨s,hs⟩ := cut.power (Nat.pos_of_ne_zero hn)
  refine ⟨LocalFrameMap.res _ le_top s,frame_of_near ?_⟩
  intro x hx
  exact (generates_restrict le_top x hx s).mpr (show x ∈ locus _ s by rw [hs]; exact hx)

end
end ACSP.Polarization.Euler
