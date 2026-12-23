import ACSP.DihedralDivisorSequence

/-! # It suffices to identify the kernel of restriction, even without surjectivity -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules LocalFrameMap FirstPull
noncomputable section
set_option maxHeartbeats 2000000
variable {k C : Type} [Field k] [AddCommGroup C] {X : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    (Q : PicardSystem X C) (rat : z ≫ p = 𝟙 _) (b : C)
namespace DivisorSequence

theorem top_injective {L N : X.Modules} (f : L ⟶ N) [Mono f] :
    Function.Injective (f.app ⊤) := by
  intro u v h
  have eq : bySection (M := L) u = bySection (M := L) v := by
    apply (cancel_mono f).mp
    apply unit_ext
    change f.app ⊤ ((bySection u).app ⊤ (constantOne ⊤)) =
      f.app ⊤ ((bySection v).app ⊤ (constantOne ⊤))
    rw [bySection_one,bySection_one]
    exact h
  rw [← bySection_one u,eq,bySection_one]

def ofKernel {N : X.Modules} (r : Q.rep b ⟶ N)
    (i : functions X ≅ kernel r) (v : N ⟶ (pushforward z).obj (Q.fiberZero z))
    (h : r ≫ v = Q.evaluate rat b) (inj : Function.Injective (v.app ⊤)) :
    DivisorSequence Q rat b where
  N := Abelian.coimage r
  sectionMap := i.hom ≫ kernel.ι r
  onDivisor := Abelian.coimage.π r
  zero := by rw [Category.assoc,Abelian.coimage.π,cokernel.condition,comp_zero]
  short := {
    exact := ShortComplex.exact_of_g_is_cokernel _
      (isCokernelEpiComp (cokernelIsCokernel (kernel.ι r)) i.hom rfl) }
  value := Abelian.factorThruCoimage r ≫ v
  atPoint := by rw [← Category.assoc,Abelian.coimage.fac,h]
  detects := inj.comp (top_injective (Abelian.factorThruCoimage r))

end DivisorSequence
end
end ACSP.Inversion.ProjectivePair.Cech
