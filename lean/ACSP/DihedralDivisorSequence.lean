import ACSP.DihedralFirstDivisor
import ACSP.DihedralSectionScalar

/-! # A divisor through a point whose sections are detected there -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules LocalFrameMap FirstPull
noncomputable section
set_option maxHeartbeats 2000000
variable {k C : Type} [Field k] [AddCommGroup C] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    (Q : PicardSystem X C) (rat : z ≫ p = 𝟙 _) (b : C)

structure DivisorSequence where
  N : X.Modules
  sectionMap : functions X ⟶ Q.rep b
  onDivisor : Q.rep b ⟶ N
  zero : sectionMap ≫ onDivisor = 0
  short : (ShortComplex.mk sectionMap onDivisor zero).ShortExact
  value : N ⟶ (pushforward z).obj (Q.fiberZero z)
  atPoint : onDivisor ≫ value = Q.evaluate rat b
  detects : Function.Injective (onSections p value ⊤)

namespace DivisorSequence
variable {Q rat b} (D : DivisorSequence Q rat b)

def sec : functions X ⟶ Q.vanishing rat b :=
  kernel.lift _ D.sectionMap (by rw [← D.atPoint,← Category.assoc,D.zero,zero_comp])

theorem include_sec : D.sec ≫ Q.includeVanishing rat b = D.sectionMap :=
  kernel.lift_ι _ _ _

def diagram : ShortComplex.mk D.sectionMap D.onDivisor D.zero ⟶
    PointImage.sequence (Q.evaluate rat b) where
  τ₁ := D.sec
  τ₂ := 𝟙 _
  τ₃ := D.value
  comm₁₂ := D.include_sec.trans (Category.comp_id _).symm
  comm₂₃ := (Category.id_comp _).trans D.atPoint.symm

theorem injective : Function.Injective (coefficient p D.sec) := by
  refine injective_left p D.short (PointImage.short (Q.evaluate rat b)) D.diagram
    ?_ (fun w => ⟨w,rfl⟩) D.detects
  have e (w : space p (Q.rep b)) : coefficient p (𝟙 (Q.rep b)) w = w := by
    rw [coefficient,Category.id_comp,FirstPull.induced_id]
  exact Function.LeftInverse.injective (g := id) e

end DivisorSequence
end
end ACSP.Inversion.ProjectivePair.Cech
