import ACSP.FirstSpaceChangeAlgebra
import ACSP.ThetaCechMatrix

/-! # Theta actions on the actual products with finite affine schemes

The data are morphisms of sheaves. Scalar extension on cohomology
and the maps used for specialization are constructed from the product. -/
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


structure Family (H : ThetaScheme φ) (C : FirstSpace k) (a : A →ₐ[k] k)
    (van : affineAcyclic (C.scalarLine A)) where
  lift : (base k A ⟶ H.T) → Map (C.overAlgebra a van) (C.overAlgebra a van)
  over : ∀ x, (lift x).overRing (C.fromScalars a van) (C.fromScalars a van) (AlgHom.id k A)
  mul : ∀ x y, Map.composite (lift y) (lift x) (lift (x*y))
  scalar : ∀ t : Aˣ, lift (H.scalar A t) =
    Map.vertical (C := C.overAlgebra a van) ((C.fromScalars a van).multiply t.val)

namespace Family
variable {a : A →ₐ[k] k} {b : B →ₐ[k] k}
    {van : affineAcyclic (C.scalarLine A)} {van' : affineAcyclic (C.scalarLine B)}
    (P : H.Family C a van) (Q : H.Family C b van')

def natural (i : A →ₐ[k] B) (x : base k A ⟶ H.T) : Prop :=
  let u := C.alongMap a b van van' i
  Map.square (P.lift x) u u (Q.lift (H.pull i x))

variable [FiniteDimensional k A] [FiniteDimensional k B]
    (j : V ≃ₗ[k] C.H1) (line : LocalFrameMap.locallyFreeOne C.L)

def points : H.BundlePoints (C.scalarExtension a j van line) where
  lift x := ⟨P.lift x,P.over x⟩
  mul := P.mul
  central := P.scalar

omit [IsMonHom φ] in
theorem compatible (i : A →ₐ[k] B) (x : base k A ⟶ H.T)
    (h : P.natural Q i x) :
    (P.points j line).compatible (Q.points j line) i x :=
  ⟨C.alongMap a b van van' i,C.along_scalars a b van van' i,
    C.along_triangle a b van van' i,h⟩

end Family
end
end ACSP.Inversion.ThetaScheme
