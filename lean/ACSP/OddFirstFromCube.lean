import ACSP.OddKernelRoot
import ACSP.OddKernelRegular
import ACSP.OddKernelBundlePull
import ACSP.LineRootMultiplication

/-! # The first bundle from the cube law on the full abelian variety -/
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

variable [IsProper X.hom] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X.left]

variable [IsCommMonObj X]

theorem first_from_cube
    (symm : invC a = a) (eff : ∃ s : Γ(onKernel p E a,⊤), s ≠ 0)
    (V : PicardValues (X := X) (E ((a+a)+(a+a))) H)
    (values : ∀ f : X ⟶ X, Nonempty ((Scheme.Modules.pullback f.left).obj
      (E ((a+a)+(a+a))) ≅ E (V.value f))) :
    ∃ Q : LocalFunctions.FirstBundle k e.range,
      Q.functions = kernelFunctions p i u e kill split proj ∧
      Q.functions.Same Q.M (kernelFrames p i u e kill split proj (D.line ((a+a)+(a+a)))).coordinates := by
  have := kernel_proper p i split
  have := kernel_reduced p i split
  have := LocallyOfFiniteType.jacobsonSpace (K₀).hom
  have inverse := D.inverse ((a+a)+(a+a))
  rw [map_add,map_add,symm] at inverse
  exact (rootRestriction p i u e a split kill symm eff D).from_multiplication
    (kernelFrames p i u e kill split proj (D.line ((a+a)+(a+a))))
    (kernel_germs p i split u e kill proj)
    (lift_shift p i split u e kill) (lift_neg p i split u e kill)
    (kernel_regular_neg p i split u e kill proj)
    (kernel_regular_nsmul p i split u e kill proj)
    (fun n => (multiplyKernel p n).left) (lift_multiple p u e kill)
    (kernel_symmetric_pull p V D.faithful values inverse)

end Projection
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology
