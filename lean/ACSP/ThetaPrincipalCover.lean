import ACSP.ThetaOddStabilizer
import ACSP.EtaleCubic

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


/-- An odd isogeny from a group with a symmetric principal line bundle. -/
def oddPrincipalCover (Y : Over (Spec (CommRingCat.of k))) [GrpObj Y] : Prop :=
  ∃ (X : Over (Spec (CommRingCat.of k))) (_ : GrpObj X) (_ : IsCommMonObj X)
    (_ : IsProper X.hom) (_ : AlgebraicGeometry.IsIntegral X.left)
    (A : Type) (_ : AddCommGroup A) (P : PicardSystem X.left A) (_ : PicardProducts X)
    (a : A) (p : X ⟶ Y) (_ : IsMonHom p) (g : Y ⟶ X) (_ : IsMonHom g) (n : ℕ),
    (invariants k).principal (X := X) (P.rep a) ∧ P.pullClass P (inverseMap X) a = a ∧
    Odd n ∧ p ≫ g = (𝟙 X)^n ∧ g ≫ p = (𝟙 Y)^n

theorem oddPrincipalCover.detects [IsCommMonObj Y]
    (cov : oddPrincipalCover Y) (dual : HasDual k)
    (Q : PicardSystem Y.left B) (T : PicardProducts Y) (b : B)
    {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    {φ : Y ⟶ Z} [IsMonHom φ] (K : KernelCoordinates φ) [IsLocalRing K.R]
    (ker : translationKernel (Q.rep b) φ)
    (G : CechData Y (Q.rep b)) (h : G.picardKernel K) : G.detectsFirstOrder K h := by
  obtain ⟨X,gx,cx,px,ix,A,ag,P,S,a,p,hp,g,hg,n,pr,sym,odd,pg,gp⟩ := cov
  obtain ⟨D⟩ := dual P S
  obtain ⟨E⟩ := dual Q T
  exact D.detects_stabilizer E a pr sym p g n odd pg gp b K ker G h

end
end ACSP.Polarization
