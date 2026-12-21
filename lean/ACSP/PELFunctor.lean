import ACSP.PELRationalGroup

/-! # Identification of the group of the PEL datum and its rational action -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable (d : Fin 3 → Fˣ)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)

theorem rationalGroup_action (g : GU (diagonalForm a d)) (v : Fin 3 → E) :
    (pelAction ℚ a d (rationalGroup a d g)).2 ((1:ℚ) ⊗ₜ[ℚ] v) =
      (1:ℚ) ⊗ₜ[ℚ] (g.val.2.val *ᵥ v) := by
  apply (testCoordinates ℚ a).injective
  change testCoordinates ℚ a
    (testAction ℚ a (rationalPairs a g.val).2 ((1:ℚ) ⊗ₜ[ℚ] v)) = _
  rw [testAction_coordinates,testCoordinates_tmul,testCoordinates_tmul,one_smul,one_smul]
  let j := (Algebra.TensorProduct.includeRight : E →ₐ[ℚ] ℚ ⊗[ℚ] E).toRingHom
  exact funext fun i => (j.map_mulVec g.val.2.val v i).symm

def PELFunctor (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ) : Prop :=
  let B := PEL.pairing (QuadraticAlgebra.omega : QuadraticAlgebra F a 0) (diagonalForm a d)
  (∀ (S : Type) [CommRing S] [Algebra ℚ S],
    Function.Injective (pelAction S a d) ∧
    ∀ (m : Sˣ) (g : (S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)) ≃ₗ[S]
                    (S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))),
      (m,g) ∈ Set.range (pelAction S a d) ↔
      (∀ z x, g (fieldAction S z x) = fieldAction S z (g x)) ∧
        ∀ x y, B.baseChange S (g x) (g y) = m.val * B.baseChange S x y) ∧
  (∀ (S T : Type) [CommRing S] [CommRing T] [Algebra ℚ S] [Algebra ℚ T]
      (f : S →ₐ[ℚ] T) (g : groupOver S a d) x,
    changeVector f a ((pelAction S a d g).2 x) =
      (pelAction T a d (pushGroup d f a g)).2 (changeVector f a x)) ∧
  (∀ (g : GU (diagonalForm a d)) v,
    (pelAction ℚ a d (rationalGroup a d g)).2 ((1:ℚ) ⊗ₜ[ℚ] v) =
      (1:ℚ) ⊗ₜ[ℚ] (g.val.2.val *ᵥ v)) ∧
  ∀ (K : Type) [Field K] [CharZero K] (g : GU (diagonalForm a d)),
    (pushGroup d (Algebra.ofId ℚ K) a (rationalGroup a d g)).val = extendPair K g.val

theorem pel_functor : PELFunctor a d :=
  ⟨fun S _ _ => ⟨pelAction_injective S d,pelAction_range S d⟩,
    fun _ _ _ _ _ _ f => pelAction_natural d f,rationalGroup_action d,
    fun _ _ _ => rationalGroup_push d⟩


end
end ACSP.Picard.Sim.Geometric
