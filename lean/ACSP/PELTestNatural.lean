import ACSP.PELTestGroup
import ACSP.SimilitudeBaseChange

/-! # Change of coefficients for the action on the polarized space -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable (S : Type) [CommRing S] [Algebra ℚ S]
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "R" => S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "V" => Fin 3 → S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "U" => GL (Fin 3) (S ⊗[ℚ] (QuadraticAlgebra F a 0))
local notation "MatR" => Matrix (Fin 3) (Fin 3) (S ⊗[ℚ] (QuadraticAlgebra F a 0))
variable (d : Fin 3 → Fˣ)

variable {S} {S' : Type} [CommRing S'] [Algebra ℚ S'] (f : S →ₐ[ℚ] S')

def changeVector (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0) →ₗ[ℚ]
      S' ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0) :=
  TensorProduct.map f.toLinearMap LinearMap.id

theorem changeVector_coordinates (x : M) :
    testCoordinates S' a (changeVector f a x) =
      onTensor f a ∘ testCoordinates S a x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => rfl
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add]
    exact funext fun i => (map_add (onTensor f a) _ _).symm

theorem testAction_natural (X : U) (x : M) :
    changeVector f a (testAction S a X x) =
      testAction S' a (mapTensor f a X) (changeVector f a x) := by
  apply (testCoordinates S' a).injective
  rw [changeVector_coordinates,testAction_coordinates,testAction_coordinates,changeVector_coordinates]
  exact funext fun i => (onTensor f a).map_mulVec X.val (testCoordinates S a x) i

theorem pelAction_natural (g : groupOver S a d) (x : M) :
    changeVector f a ((pelAction S a d g).2 x) =
      (pelAction S' a d (pushGroup d f a g)).2 (changeVector f a x) :=
  testAction_natural f g.val.2 x


end
end ACSP.Picard.Sim.Geometric
