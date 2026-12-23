import ACSP.CechCommonKernel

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

include D E in
theorem DualVariety.detects_stabilizer [IsCommMonObj X] [IsCommMonObj Y]
    (a : A) (pr : (invariants k).principal (X := X) (P.rep a))
    (sym : P.pullClass P (inverseMap X) a = a)
    (p : X ⟶ Y) [IsMonHom p] (g : Y ⟶ X) [IsMonHom g]
    (n : ℕ) (odd : Odd n) (pg : p ≫ g = (𝟙 X)^n) (gp : g ≫ p = (𝟙 Y)^n)

    (b : B) {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    {φ : Y ⟶ Z} [IsMonHom φ] (K : KernelCoordinates φ) [IsLocalRing K.R]
    (ker : translationKernel (Q.rep b) φ)
    (G : CechData Y (Q.rep b)) (h : G.picardKernel K) : G.detectsFirstOrder K h := by
  let other := @DualVariety.translation_kernel k _ Y _ B _ Q T E _ _ _ _ b
  let J := K.retarget ker other
  have : IsLocalRing J.R := ‹IsLocalRing K.R›
  have := J.finite_map
  have := FiniteDegree.onto E.dimension.symm (E.polar b)
  have := FiniteDegree.group_flat (E.polar b)
  exact G.detects_via_common_kernel K ker other (D.separating_family E a pr sym p g n odd pg gp b J) h

end
end ACSP.Polarization
