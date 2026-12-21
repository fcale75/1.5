import ACSP.QuaternionPlaces
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The topology on the completed quaternion algebra

Use the operator norm of left multiplication in the standard basis.
The construction also applies to matrix algebras at the split places.
-/
namespace ACSP.Hermitian.QuaternionModel
open QuaternionAlgebra
open scoped Quaternion
noncomputable section

namespace Regular
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] (a b : K)

abbrev V (K : Type) := Fin 4 → K

def continuousEnd : Module.End K (V K) →ₐ[K] (V K →L[K] V K) where
  toFun := LinearMap.toContinuousLinearMap
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def rep : ℍ[K,a,b] →ₐ[K] (V K →L[K] V K) :=
  continuousEnd.comp (((linearEquivTuple a 0 b).conjAlgEquiv K).toAlgHom.comp
    (Algebra.lmul K ℍ[K,a,b]))

theorem inj : Function.Injective (rep a b) :=
  LinearMap.toContinuousLinearMap.injective.comp
    (((linearEquivTuple a 0 b).conjAlgEquiv K).injective.comp Algebra.lmul_injective)

@[instance_reducible] def normed : NormedRing ℍ[K,a,b] :=
  NormedRing.induced _ _ (rep a b) (inj a b)

attribute [local instance] normed

@[instance_reducible] def algebra : NormedAlgebra K ℍ[K,a,b] :=
  NormedAlgebra.induced K _ _ (rep a b)

attribute [local instance] algebra

theorem complete : CompleteSpace ℍ[K,a,b] :=
  FiniteDimensional.complete K _

theorem conjugation : ContinuousStar ℍ[K,a,b] := by
  let f : ℍ[K,a,b] →ₗ[K] ℍ[K,a,b] :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x => star_smul' r x }
  exact ⟨f.continuous_of_finiteDimensional⟩

end Regular
end
end ACSP.Hermitian.QuaternionModel
