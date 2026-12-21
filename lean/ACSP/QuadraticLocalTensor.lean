import ACSP.QuadraticBlockEquation
import Mathlib.LinearAlgebra.TensorProduct.Free

/-! # The quadratic algebra over a completion, including split and ramified places -/
namespace ACSP.Picard.Sim.Away.Quadratic
open Matrix NumberField IsDedekindDomain Shear
open scoped Matrix NumberField.AdeleRing TensorProduct
noncomputable section
variable {F : Type} [Field F] (L : Type) [Field L] [Algebra F L] (a : F)
local notation "E" => QuadraticAlgebra F a 0
local notation "i" => algebraMap F L
local notation "D" => QuadraticAlgebra L (algebraMap F L a) 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)

def extendAlg : (E) →ₐ[F] (D) where
  toRingHom := extend a (i)
  commutes' x := by
    change extend a (i) (algebraMap F (E) x) = _
    rw [IsScalarTower.algebraMap_apply F L (D)]
    ext <;> simp [extend]

def tensorMap : L ⊗[F] (E) →ₐ[L] (D) :=
  AlgHom.liftEquiv F L (E) (D) (extendAlg L a)

theorem tensor_tmul (x : L) (z : E) :
    tensorMap L a (x ⊗ₜ[F] z) = x • extend a (i) z :=
  AlgHom.liftEquiv_tmul (extendAlg L a) _ _

theorem tensor_bijective : Function.Bijective (tensorMap L a) := by
  have surj : Function.Surjective (tensorMap L a) := by
    rintro ⟨x,y⟩
    refine ⟨x ⊗ₜ[F] (1:E) + y ⊗ₜ[F] δ,?_⟩
    have e : extend a (i) δ = QuadraticAlgebra.omega := by ext <;> simp [extend]
    rw [map_add,tensor_tmul,tensor_tmul,e,map_one,Algebra.smul_def,mul_one,
      QuadraticAlgebra.mk_eq_add_smul_omega]
  have dim : Module.finrank L (L ⊗[F] (E)) = Module.finrank L (D) := by
    rw [Module.finrank_baseChange,QuadraticAlgebra.finrank_eq_two,QuadraticAlgebra.finrank_eq_two]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
    (f := (tensorMap L a).toLinearMap)).mpr surj,surj⟩

def tensorEquiv : L ⊗[F] (E) ≃ₐ[L] (D) :=
  AlgEquiv.ofBijective _ (tensor_bijective L a)

theorem extend_star (z : E) :
    extend a (i) (star z) = star (extend a (i) z) := by
  ext <;> simp [extend]

theorem tensor_star (x : L) (z : E) :
    tensorEquiv L a (x ⊗ₜ[F] star z) = star (tensorEquiv L a (x ⊗ₜ[F] z)) := by
  change tensorMap L a (x ⊗ₜ[F] star z) = star (tensorMap L a (x ⊗ₜ[F] z))
  rw [tensor_tmul,tensor_tmul,extend_star]
  ext <;> simp

end
end ACSP.Picard.Sim.Away.Quadratic
