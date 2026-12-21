import ACSP.GeometricBaseChange

/-! # The local product at the auxiliary prime, with its rational points -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra
open scoped Matrix MatrixGroups
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "L" => GL (Fin 3) K
local notation "P" => ProjGenLinGroup (Fin 3) K
variable (d : Fin 3 → Fˣ)
open scoped TensorProduct
open Auxiliary NegativeLines
local notation "R" => K ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => Matrix (Fin 3) (Fin 3) (R)
local notation "B" => GL (Fin 3) (R)
local notation "G" => (points a d K : Type)
local notation "C" => Fintype.card (T) = Module.finrank ℚ E

def extendPair (K : Type) [Field K] [CharZero K] (x : Pairs E) :
    Kˣ × GL (Fin 3) (K ⊗[ℚ] E) :=
  (Units.map (algebraMap ℚ K).toMonoidHom x.1,
   GeneralLinearGroup.map (Algebra.TensorProduct.includeRight : E →ₐ[ℚ] K ⊗[ℚ] E).toRingHom x.2)

theorem rational_component (count : C) (x : Pairs E) (τ : T) :
    allComponents count (extendPair K x).2 τ = GeneralLinearGroup.map τ.toRingHom x.2 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [entry,mapped_entry]
  change component τ ((1:K) ⊗ₜ[ℚ] x.2.val i j) = τ (x.2.val i j)
  rw [component,AlgHom.liftEquiv_tmul,one_smul]

theorem rational_equation (count : C) (x : GU (diagonalForm a d)) :
    extendPair K x.val ∈ extended d count := by
  change eqn d ((extendPair K x.val).1,allComponents count (extendPair K x.val).2)
  intro τ
  let f := τ.toRingHom
  have e := congrArg f.mapMatrix (show preservesUpTo (diagonalForm a d) x.val from x.property)
  have t : f.mapMatrix (x.val.2.valᵀ) = (GeneralLinearGroup.map f x.val.2).valᵀ := rfl
  have b : f.mapMatrix ((starRingEnd E).mapMatrix x.val.2.val) =
      (GeneralLinearGroup.map (bar τ).toRingHom x.val.2).val := rfl
  have g : f.mapMatrix (diagonalForm a d) = (gramAt d (below τ)).val := rfl
  rw [map_mul,map_mul,t,b,g] at e
  dsimp only
  rw [rational_component,rational_component]
  refine e.trans ?_
  apply Matrix.ext
  intro i j
  exact (map_mul f _ _).trans (congrArg (· * f (diagonalForm a d i j)) (τ.commutes x.val.1.val))

end
end ACSP.Picard.Sim.Geometric
