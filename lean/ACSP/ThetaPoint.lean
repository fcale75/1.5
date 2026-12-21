import ACSP.ThetaCommutator
import ACSP.CartierContraction

/-!
# The commutator on the universal point

Pull the same lift back along each map from the coordinate algebra
of the kernel. Over the triple product the lift above y + z differs
from the product of the lifts above y and z by a central scalar.
Hence the commutator of x with it is e(x,y)e(x,z).
-/
namespace ACSP.Inversion
open TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section

variable {k R T K U L V M : Type} [Field k] [CommRing R] [Algebra k R]
    [Group T] [Group K] [Group U] [Group L] [Group V] [Group M]
variable {E : ThetaExtension R T K} {F : ThetaExtension (R ⊗[k] R) U L} {G : ThetaExtension (R ⊗[k] (R ⊗[k] R)) V M}
    {Δ : R →ₐ[k] (R ⊗[k] R)}

structure ThetaPoint (Δ : R →ₐ[k] (R ⊗[k] R)) (E : ThetaExtension R T K) (F : ThetaExtension (R ⊗[k] R) U L) where
  s : T
  base : (R →ₐ[k] (R ⊗[k] R)) → T →* U
  scalar : ∀ i r, base i (E.scalar r) = F.scalar (Units.map i.toMonoidHom r)
  product : F.q (base Δ s) = F.q (base includeLeft s * base includeRight s)
  commute : Commute (F.q (base includeLeft s)) (F.q (base includeRight s))

namespace ThetaPoint
open Cartier
variable (P : ThetaPoint Δ E F)

def pairing : (R ⊗[k] R)ˣ := (F.commutes_up_to P.commute).choose

theorem law : P.base includeLeft P.s * P.base includeRight P.s =
    F.scalar P.pairing * (P.base includeRight P.s * P.base includeLeft P.s) :=
  (F.commutes_up_to P.commute).choose_spec

structure Triple (P : ThetaPoint Δ E F) (G : ThetaExtension (R ⊗[k] (R ⊗[k] R)) V M) where
  base : ((R ⊗[k] R) →ₐ[k] (R ⊗[k] (R ⊗[k] R))) → U →* V
  scalar : ∀ i r, base i (F.scalar r) = G.scalar (Units.map i.toMonoidHom r)
  point : (R →ₐ[k] (R ⊗[k] (R ⊗[k] R))) → V
  comp : ∀ i j, base i (P.base j P.s) = point (i.comp j)

namespace Triple
variable {P} (A : P.Triple G)

def first : V := A.point includeLeft
def last (i : R →ₐ[k] (R ⊗[k] R)) : V := A.point (includeRight.comp i)

theorem product :
    G.q (A.last Δ) = G.q (A.last includeLeft * A.last includeRight) := by
  have e := F.base_equal (includeRight : (R ⊗[k] R) →ₐ[k] (R ⊗[k] (R ⊗[k] R))).toMonoidHom
    (A.base includeRight) (A.scalar includeRight) P.product
  rw [map_mul,A.comp,A.comp,A.comp] at e
  exact e

theorem commutator (i : R →ₐ[k] (R ⊗[k] R)) :
    A.first * A.last i =
      G.scalar (Units.map (lift i).toMonoidHom P.pairing) * (A.last i * A.first) := by
  have left : (lift i).comp includeLeft = includeLeft := by
    ext x
    simp [Cartier.lift]
  have right : (lift i).comp includeRight = includeRight.comp i := by
    ext x
    simp [Cartier.lift]
  have h := congrArg (A.base (lift i)) P.law
  rw [map_mul,map_mul,map_mul,A.scalar,A.comp,A.comp,left,right] at h
  exact h

include A in
theorem bilinear :
    lift Δ P.pairing.val = lift includeLeft P.pairing.val * lift includeRight P.pairing.val := by
  have h := G.scalar_product (A.commutator includeLeft) (A.commutator includeRight)
  have eq := G.scalar_unique (A.commutator Δ) (G.scalar_change h A.product)
  exact congrArg Units.val eq

def duality [FiniteDimensional k R]
    (perfect : Function.Surjective (fun f : R →ₗ[k] k => contract f P.pairing.val))
    (only : Subsingleton (R →ₐ[k] k)) : PolarizationDuality k R where
  Δ := Δ
  e := P.pairing
  left := perfect
  right := Cartier.right perfect
  mul := convolution_mul A.bilinear
  only := only

def universal [FiniteDimensional k R]
    (perfect : Function.Surjective (fun f : R →ₗ[k] k => contract f P.pairing.val))
    (only : Subsingleton (R →ₐ[k] k)) : UniversalTheta (A.duality perfect only) E F where
  s := P.s
  base := P.base
  scalar := P.scalar
  product := P.product
  commutator := P.law

end Triple
end ThetaPoint
end
end ACSP.Inversion
