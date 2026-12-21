import ACSP.ThetaPairing

/-!
# The character at the universal point

Write R for the coordinate algebra of the kernel of the polarization.
A lift s of its universal point suffices. Its three pullbacks to R ⊗ R
lie over the product and the two projections. This detects characters
even when the kernel has only one geometric point.
-/
namespace ACSP.Inversion
open TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)
noncomputable section

variable {k R T K U L : Type} [Field k] [CommRing R] [Algebra k R]
    [Group T] [Group K] [Group U] [Group L]

structure UniversalTheta (D : PolarizationDuality k R)
    (E : ThetaExtension R T K) (F : ThetaExtension (R ⊗[k] R) U L) where
  s : T
  base : (R →ₐ[k] R ⊗[k] R) → T →* U
  scalar : ∀ i r, base i (E.scalar r) = F.scalar (Units.map i.toMonoidHom r)
  product : F.q (base D.Δ s) = F.q (base includeLeft s * base includeRight s)
  commutator : base includeLeft s * base includeRight s =
    F.scalar D.e * (base includeRight s * base includeLeft s)

namespace UniversalTheta
variable {D : PolarizationDuality k R} {E : ThetaExtension R T K}
    {F : ThetaExtension (R ⊗[k] R) U L} (P : UniversalTheta D E F)

theorem fixed (u : E.OverIdentity) (v : F.OverIdentity)
    (compat : ∀ i x, P.base i (u.act x) = v.act (P.base i x)) : u.act P.s = P.s := by
  have nat (i : R →ₐ[k] R ⊗[k] R) :
      i (u.defect P.s).val = (v.defect (P.base i P.s)).val :=
    u.natural v i.toMonoidHom (P.base i) (P.scalar i) (compat i) P.s
  have h : u.defect P.s = 1 := by
    apply D.trivial
    rw [nat, v.defect_eq P.product, v.defect_mul, Units.val_mul, ← nat, ← nat,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [u.act_eq, h, map_one, one_mul]

end UniversalTheta
end
end ACSP.Inversion
