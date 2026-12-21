import ACSP.OddKernelFrames

/-! # The first factor from the class of the restricted bundle and the ring of regular germs -/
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


variable [IsProper X.hom] [IsAlgClosed k]

variable [AlgebraicGeometry.IsReduced X.left]

def geometricFactor (split : i ≫ p = 𝟙 Y)
    (proj : ∀ z : G, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))
    (free : locallyFreeOne L)
    (g : PointFrames.Germs (fun x : e.range => (liftPoint p u e kill x).left) D₁.functions)
    (same : D₁.functions.Same D₁.M (kernelFrames p i u e kill split proj free).coordinates)
    (tensor : TensorPairing ((Scheme.Modules.pullback (first p i split).left).obj ((Scheme.Modules.pullback (inclusion p).left).obj L))
      ((Scheme.Modules.pullback p.left).obj N) L) :
    FirstFactor u e.range.subtype p L N D₁ := by
  let B := kernelFrames p i u e kill split proj free
  have := kernel_proper p i split
  have := kernel_reduced p i split
  have := LocallyOfFiniteType.jacobsonSpace (K₀).hom
  have changeFrame : D₁.functions.RegularChange D₁.M B.coordinates same.choose := same.choose_spec
  let T := B.equivalence g B.compatible_coordinates
  refine kernelFactor p i u e kill split free ?_ (T.symm.toLinearMap.comp changeFrame.linear) ?_ tensor
  · have reg := (B.regular g).comp (Over.w (inclusion p))
    have eq (x : e.range) : (inclusion p).left (origin (liftPoint p u e kill x).left) =
        origin (u (.ofAdd x.val)).left :=
      congrArg (fun a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X => origin a.left)
        (liftPoint_inc p u e kill x)
    simp only [eq] at reg
    exact reg
  · intro x y
    refine (B.realize_generates g B.compatible_coordinates x (changeFrame.linear y)).trans ?_
    exact ⟨fun h hy => h (show (same.choose x).val * y.val x = 0 by rw [hy,mul_zero]),
      fun h => mul_ne_zero (same.choose x).ne_zero h⟩

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
