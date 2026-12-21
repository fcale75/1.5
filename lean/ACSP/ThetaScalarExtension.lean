import ACSP.ThetaOnProducts

/-! # From two families of bundle maps to a theta realization on cohomology -/
namespace ACSP.Inversion.ThetaScheme
open AlgebraicGeometry CategoryTheory MonObj Module TensorProduct
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ACSP.TwoLines.FiniteKernel KernelCoordinates
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] {H : ThetaScheme φ}
    {C : FirstSpace k} {V : Type} [AddCommGroup V] [Module k V] {j : V ≃ₗ[k] C.H1}
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {U : BaseChange j A} {W : BaseChange j B}
    {J : Type} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 2000000


variable (D : KernelCoordinates φ) [IsLocalRing D.R]
local notation "R₂" => D.R ⊗[k] D.R

structure ProductAction (H : ThetaScheme φ) (C : FirstSpace k) where
  acyclic : affineAcyclic (C.scalarLine D.R)
  acyclic₂ : affineAcyclic (C.scalarLine (R₂))
  single : H.Family C D.origin acyclic
  double : H.Family C (Algebra.TensorProduct.productMap D.origin D.origin) acyclic₂
  one : ∀ i : D.R →ₐ[k] D.R, single.natural single i (H.sectionPoint D)
  two : ∀ i : D.R →ₐ[k] R₂, single.natural double i (H.sectionPoint D)

namespace ProductAction
variable {D} (P : ProductAction D H C) (j : V ≃ₗ[k] C.H1)
    (line : LocalFrameMap.locallyFreeOne C.L)

def realize : BundleRealization D H j where
  single := C.scalarExtension D.origin j P.acyclic line
  double := C.scalarExtension (Algebra.TensorProduct.productMap D.origin D.origin)
    j P.acyclic₂ line
  P := P.single.points j line
  Q := P.double.points j line
  atSingle i := P.single.compatible P.single j line i _ (P.one i)
  atDouble i := P.single.compatible P.double j line i _ (P.two i)

def product [AlgebraicGeometry.IsIntegral C.X] [IsProper C.p]
    {e : Spec (CommRingCat.of k) ⟶ C.X} (rat : e ≫ C.p = 𝟙 _) :
    (P.realize j line).single.ProductData :=
  C.scalarProduct D.origin j line P.acyclic rat

end ProductAction
end
end ACSP.Inversion.ThetaScheme
