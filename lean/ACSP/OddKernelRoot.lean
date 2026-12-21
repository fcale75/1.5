import ACSP.OddPicardRestriction

/-! # The first bundle from the restriction of a symmetric class with a nonzero section -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
variable {k : Type} [Field k]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    (p : X ⟶ Y) [IsMonHom p] (i : Y ⟶ X) [IsMonHom i] (split : i ≫ p = 𝟙 Y)
set_option maxHeartbeats 1200000

namespace Projection
local notation "K₀" => equalizer p (1 : X ⟶ Y)

variable {G : Type} [AddCommGroup G] (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X))
    (e : AddMonoid.End G) (kill : ∀ x : e.range, u (.ofAdd x.val) ≫ p = 1)
    (proj : ∀ z : G, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))

open ACSP.Arithmetic.HamiltonSplit LocalFrameMap
variable {L : X.left.Modules} {N : Y.left.Modules} {D₁ : LocalFunctions.FirstBundle k e.range}


variable {H : Type} [AddCommGroup H] {E : H → X.left.Modules}
    {invC : H →+ H} {δ : H → (G →+ H)}
    (D : PicardRepresentatives u E invC δ) (a : H)

def rootRestriction (split : i ≫ p = 𝟙 Y) (kill : ∀ x : e.range, u (.ofAdd x.val) ≫ p = 1)
    (symm : invC a = a) (eff : ∃ s : Γ(onKernel p E a,⊤), s ≠ 0)
    (D : PicardRepresentatives u E invC δ) :
    RootRestriction (onKernel p E) a (fun x : e.range => (shift p i u e split x).left)
      (negation p i split).left where
  free b := by
    intro z
    obtain ⟨W,hz,t,h⟩ := D.line b ((inclusion p).left z)
    exact ⟨_,hz,_,inverseImage_frame (inclusion p).left h⟩
  add := D.add (inclusion p).left
  delta := (δ a).comp e.range.subtype
  translate := restricted_translation p i split u e kill D a
  symmetric := restricted_negative p i split u D a symm
  effective := eff

variable [IsProper X.hom] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X.left]

theorem kernel_first_bundle
    (symm : invC a = a) (eff : ∃ s : Γ(onKernel p E a,⊤), s ≠ 0)
    (prod : LocalFunctions.ProductLaw (kernelFunctions p i u e kill split proj))
    (see : prod.Seesaw ((rootRestriction p i u e a split kill symm eff D).fourth
      (kernelFrames p i u e kill split proj (D.line ((a+a)+(a+a)))))) :
    ∃ Q : LocalFunctions.FirstBundle k e.range,
      Q.functions = kernelFunctions p i u e kill split proj ∧
      Q.functions.Same Q.M (kernelFrames p i u e kill split proj (D.line ((a+a)+(a+a)))).coordinates := by
  have := kernel_proper p i split
  have := kernel_reduced p i split
  have := LocallyOfFiniteType.jacobsonSpace (K₀).hom
  exact (rootRestriction p i u e a split kill symm eff D).first_bundle
    (kernelFrames p i u e kill split proj (D.line ((a+a)+(a+a))))
    (kernel_germs p i split u e kill proj)
    (lift_shift p i split u e kill) (lift_neg p i split u e kill) prod see

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
