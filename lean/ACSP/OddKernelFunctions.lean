import ACSP.OddKernelTranslations

/-! # The local rings used in the first factor are the rings of regular germs on the kernel -/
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




variable [IsProper X.hom] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X.left]

def kernelFunctions (split : i ≫ p = 𝟙 Y)
    (proj : ∀ z : G, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z))) :
    LocalFunctions k e.range := by
  have := kernel_proper p i split
  have := LocallyOfFiniteType.jacobsonSpace (K₀).hom
  have := kernel_irreducible p i split
  exact PointGerm.functions (p := (K₀).hom) (r := fun x => (liftPoint p u e kill x).left)
    (fun x => Over.w (liftPoint p u e kill x)) (closed_cover p i split u e kill proj)
    (fun a => (shift p i u e split a).left) (lift_shift p i split u e kill)
    (negation p i split).left (lift_neg p i split u e kill)

theorem kernel_germs : PointFrames.Germs (fun x => (liftPoint p u e kill x).left)
    (kernelFunctions p i u e kill split proj) :=
  fun _ _ => Iff.rfl

def fromKernel (split : i ≫ p = 𝟙 Y)
    (proj : ∀ z : G, u (.ofAdd z) ≫ p ≫ i = u (.ofAdd (z - e z)))
    (free : locallyFreeOne L)
    (reg : D₁.functions = kernelFunctions p i u e kill split proj)
    (same : D₁.functions.Same D₁.M (kernelFrames p i u e kill split proj free).coordinates)
    (tensor : TensorPairing ((Scheme.Modules.pullback (first p i split).left).obj
      ((Scheme.Modules.pullback (inclusion p).left).obj L))
      ((Scheme.Modules.pullback p.left).obj N) L) :
    FirstFactor u e.range.subtype p L N D₁ :=
  geometricFactor p i u e kill split proj free (by rw [reg]; exact kernel_germs p i split u e kill proj)
    same tensor

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
