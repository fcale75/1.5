import ACSP.DihedralDivisorSequence

/-! # Vanishing at the point implies the section generates -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules LocalFrameMap FirstPull
noncomputable section
set_option maxHeartbeats 2000000
variable {k C : Type} [Field k] [AddCommGroup C] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    (Q : PicardSystem X C) (rat : z ≫ p = 𝟙 _) (b : C)
namespace DivisorSequence
variable {Q rat b} (D : DivisorSequence Q rat b)
variable [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]

theorem spans (zero : ∀ w, Q.evalSections rat b w = 0) :
    PointRestriction.spans Q rat D.sec := by
  intro w
  have e : onSections p (Q.evaluate rat b) ⊤ w = 0 := by
    apply (Q.atPoint rat).symm.injective
    rw [map_zero]
    exact zero w
  have v : onSections p D.onDivisor ⊤ w = 0 := by
    apply D.detects
    rw [map_zero]
    change onSections p (D.onDivisor ≫ D.value) ⊤ w = 0
    rw [D.atPoint,e]
  have h : bySection (M := Q.rep b) w ≫ D.onDivisor = 0 := by
    apply unit_ext
    change D.onDivisor.app ⊤ ((bySection (M := Q.rep b) w).app ⊤ (constantOne ⊤)) = 0
    rw [bySection_one]
    exact v
  have : Mono D.sectionMap := D.short.mono_f
  let l : functions X ⟶ functions X := D.short.exact.lift _ h
  have ll : l ≫ D.sectionMap = bySection w := D.short.exact.lift_f _ h
  have ft : locallyFreeOne (functions X) := fun _ => ⟨⊤,trivial,_,functions_frame _⟩
  obtain ⟨c,hc⟩ := constant_endomorphism rat ft l
  refine ⟨c,?_⟩
  rw [D.include_sec]
  rw [hc,scalar_natural] at ll
  exact (bySection_one (M := Q.rep b) w).symm.trans
    (congrArg (fun u : functions X ⟶ Q.rep b => u.app ⊤ (constantOne ⊤)) ll.symm)

end DivisorSequence
end
end ACSP.Inversion.ProjectivePair.Cech
