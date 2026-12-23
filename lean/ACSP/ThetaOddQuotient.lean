import ACSP.CechThetaSeparation
import ACSP.FiniteFromKernelCoordinates

namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index OddCohomology

include D in
theorem DualVariety.detects_on_odd_quotient [IsCommMonObj X] [IsCommMonObj Y]
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (p : X ⟶ Y) [IsMonHom p] (g : Y ⟶ X) [IsMonHom g]
    (n : ℕ) (odd : Odd n) (pg : p ≫ g = (𝟙 X)^n) (gp : g ≫ p = (𝟙 Y)^n)
    (b : B) (K : KernelCoordinates (E.polar b)) [IsLocalRing K.R]
    (G : CechData Y (Q.rep b)) (h : G.picardKernel K) : G.detectsFirstOrder K h := by
  have := K.finite_map
  have := FiniteDegree.onto E.dimension.symm (E.polar b)
  have := FiniteDegree.group_flat (E.polar b)
  exact G.detects_of_family K (D.separating_family E a pr sym p g n odd pg gp b K) h

end
end ACSP.Polarization
