import ACSP.CancelLineIso
import ACSP.LinePicardRepresentatives
import ACSP.RestrictTranslations

/-! # Pullback of the difference between a translate and the original bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonObj Scheme.Modules LocalFrameMap
noncomputable section
variable {k G X H K : Type} [Field k] [AddCommGroup G] [AddCommGroup X]
    [AddCommGroup H] [AddCommGroup K]
    {A C : Over (Spec (CommRingCat.of k))} [GrpObj A] [GrpObj C]
    {u : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A)}
    {c : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ C)}
    {E : H → A.left.Modules} {neg : H →+ H} {δ : H → (X →+ H)}
    {R : K → C.left.Modules} {invC : K →+ K} {η₀ : K → (G →+ K)}
    (repA : PicardRepresentatives u E neg δ)
    (repC : PicardRepresentatives c R invC η₀)
    (r : A ⟶ C) [IsMonHom r] {a : K} {b : H}
    (i : (pullback r.left).obj (R a) ≅ E b)
set_option maxHeartbeats 1600000

include i repA repC in
theorem translated_class {x : X} {y : G}
    (pt : u (.ofAdd x) ≫ r = c (.ofAdd y)) :
    Nonempty ((pullback r.left).obj (R (η₀ a y + a)) ≅ E (δ b x + b)) := by
  rw [add_comm (η₀ _ _),add_comm (δ _ _)]
  let t := rightTranslate (u (.ofAdd x))
  let s := rightTranslate (c (.ofAdd y))
  have e : r.left ≫ s.left = t.left ≫ r.left := by
    have sq := translate_natural r (u (.ofAdd x))
    rw [pt] at sq
    exact congrArg Over.Hom.left sq.symm
  exact ⟨(pullback r.left).mapIso (repC.translate a y).some.symm ≪≫
    (pullbackComp r.left s.left).app (R a) ≪≫ (pullbackCongr e).app (R a) ≪≫
    (pullbackComp t.left r.left).symm.app (R a) ≪≫ (pullback t.left).mapIso i ≪≫
    (repA.translate b x).some⟩

include i repA repC in
theorem difference_class {x : X} {y : G}
    (pt : u (.ofAdd x) ≫ r = c (.ofAdd y)) :
    Nonempty ((pullback r.left).obj (R (η₀ a y)) ≅ E (δ b x)) := by
  obtain ⟨j⟩ := translated_class repA repC r i pt
  obtain ⟨T⟩ := repC.add r.left (η₀ a y) a
  obtain ⟨S⟩ := repA.add (𝟙 A.left) (δ b x) b
  let I := pullbackId A.left
  exact ⟨(T.transport (Iso.refl _) i.symm j).cancelRight
    (S.transport (I.app _).symm (I.app _).symm (I.app _)) (repA.line b)⟩

end
end ACSP.Inversion.ProjectivePair.Cech
