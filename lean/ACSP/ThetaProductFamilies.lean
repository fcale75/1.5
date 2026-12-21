import ACSP.ThetaScalarExtension
import ACSP.LinePullbackAcyclic

/-! # The two families of lifts determine the product action

The product with the kernel may be nonreduced. Quasi-coherent affine
vanishing applies to both products without a reducedness hypothesis. -/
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

structure ProductFamilies (H : ThetaScheme φ) (C : FirstSpace k)
    (line : LocalFrameMap.locallyFreeOne C.L) where
  single : H.Family C D.origin (C.scalarAcyclic line D.R)
  double : H.Family C (Algebra.TensorProduct.productMap D.origin D.origin)
    (C.scalarAcyclic line (R₂))
  one : ∀ i : D.R →ₐ[k] D.R, single.natural single i (H.sectionPoint D)
  two : ∀ i : D.R →ₐ[k] R₂, single.natural double i (H.sectionPoint D)

def ProductFamilies.action {D : KernelCoordinates φ} [IsLocalRing D.R]
    {line : LocalFrameMap.locallyFreeOne C.L} (P : ProductFamilies D H C line) :
    ProductAction D H C where
  acyclic := C.scalarAcyclic line D.R
  acyclic₂ := C.scalarAcyclic line _
  single := P.single
  double := P.double
  one := P.one
  two := P.two

end
end ACSP.Inversion.ThetaScheme
