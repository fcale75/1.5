import ACSP.LineFrameNear

/-! # A basis of sections on an affine open gives a frame on every smaller open -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {L : X.Modules} {U : X.Opens}
set_option maxHeartbeats 800000

theorem generator_factor {R P : Type} [CommRing R] [AddCommGroup P] [Module R P]
    {a : R} {t : P} (h : TensorFrame.Generator R (a • t)) : TensorFrame.Generator R t := by
  obtain ⟨b,hb⟩ := h.2 t
  change b • a • t = t at hb
  have e : a*b = 1 := by
    apply h.1
    change (a*b) • a • t = (1 : R) • a • t
    rw [mul_smul,hb,one_smul]
  rw [← hb]
  exact TensorFrame.scale_unit h ⟨⟨b,a,(mul_comm _ _).trans e,e⟩,rfl⟩

theorem generates_factor (x : X) (a : Γ(X,U)) (t : Γ(L,U))
    (h : GeneratesNear L x (a • t)) : GeneratesNear L x t := by
  obtain ⟨W,w,mem,g⟩ := h
  refine ⟨W,w,mem,fun V v => ?_⟩
  have e := g V v
  rw [L.map_smul] at e
  exact generator_factor e

variable {o : X} {s : X ⟶ X} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o}

theorem BasisAtZero.frame [AlgebraicGeometry.IsIntegral X] (B : BasisAtZero p L D)
    (free : LocalFrameMap.locallyFreeOne L) :
    LocalFrameMap.FrameOn L (region D {o}) B.τ := by
  apply frame_of_near
  intro x hx
  have aff : IsAffineOpen (region D {o}) := by rw [region_singleton]; exact D.affine o
  obtain ⟨u,hu⟩ := LineExtension.generate free aff x hx
  obtain ⟨a,rfl⟩ := B.basis.surjective u
  exact generates_factor x _ _ hu

end
end ACSP.Inversion.ProjectivePair.Cech
