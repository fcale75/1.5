import ACSP.AlbertFiber
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-! # The scalar extension of the nonassociative algebra -/
namespace ACSP.Cayley.Composition.Tensor
open Module TensorProduct Double
open scoped TensorProduct
noncomputable section
variable {F V : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    (M : Composition F V)
    (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
local notation "W" => K ⊗[F] V


def inclusion : V →ₛₗ[algebraMap F K] W where
  toFun x := (1:K) ⊗ₜ[F] x
  map_add' x y := tmul_add _ _ _
  map_smul' c x := by
    rw [← smul_tmul,smul_tmul',Algebra.smul_def,smul_eq_mul]

omit [CompleteSpace K] [CharZero F] [Nontrivial V] [FiniteDimensional F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] in
theorem incl_one : inclusion (F := F) (V := V) K 1 = 1 := rfl

omit [CompleteSpace K] [CharZero F] [Nontrivial V] [FiniteDimensional F V] [StarRing V] in
theorem incl_mul (x y : V) :
    inclusion (F := F) K (x*y) = inclusion (F := F) K x * inclusion (F := F) K y := by
  change (1:K) ⊗ₜ[F] (x*y) = ((1:K) ⊗ₜ[F] x) * ((1:K) ⊗ₜ[F] y)
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]

def real : W →ₗ[K] K := Module.Dual.baseChange K M.realPart

omit [CompleteSpace K] [FiniteDimensional F V] [IsScalarTower F V V] [SMulCommClass F V V] in
theorem real_incl (x : V) :
    real M K (inclusion K x) = algebraMap F K (M.re x) := by
  change (Module.Dual.baseChange K M.realPart) ((1:K) ⊗ₜ[F] x) = _
  rw [Module.Dual.baseChange_apply_tmul,Algebra.smul_def,mul_one]
  rfl

def involution : W →ₗ[K] W :=
  LinearMap.baseChange K (show V →ₗ[F] V from ⟨⟨star,star_add⟩,M.scalar⟩)

omit [CompleteSpace K] [CharZero F] [Nontrivial V] [FiniteDimensional F V]
    [IsScalarTower F V V] [SMulCommClass F V V] in
theorem involution_tmul (a : K) (x : V) :
    involution M K (a ⊗ₜ[F] x) = a ⊗ₜ[F] star x := by
  rw [involution,LinearMap.baseChange_tmul]
  rfl

@[instance_reducible] def entries (F V : Type) [Field F] [NonAssocRing V] [Module F V]
    [IsScalarTower F V V] [SMulCommClass F V V] [FiniteDimensional F V]
    (K : Type) [NontriviallyNormedField K] [Algebra F K] : NormedEntries (K ⊗[F] V) :=
  let e := ((finBasis F V).baseChange K).equivFun
  { (inferInstance : NonAssocRing (K ⊗[F] V)),
    NormedAddCommGroup.induced _ _ e e.injective with }

attribute [local instance] entries

@[instance_reducible] def normed : NormedSpace K W :=
  NormedSpace.induced K _ _ ((finBasis F V).baseChange K).equivFun

end
end ACSP.Cayley.Composition.Tensor
