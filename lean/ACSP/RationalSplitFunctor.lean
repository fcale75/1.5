import ACSP.SplitOverAlgebra

/-! # Evaluation of the split group isomorphism on rational matrices -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "C" => Fintype.card (T) = Module.finrank ℚ E
local notation "B" => K ⊗[ℚ] (QuadraticAlgebra F a 0)
variable (S : Type) [CommRing S] [Algebra K S] [Algebra ℚ S] [IsScalarTower ℚ K S]
local notation "R" => S ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "L" => GL (Fin 3) S
local notation "U" => GL (Fin 3) (R)
variable (d : Fin 3 → Fˣ)

theorem groupOver_field (count : C) (x : GU (diagonalForm a d)) :
    extendPair K x.val ∈ groupOver K a d :=
  (mem_extended d count _).mp (rational_equation d count x)

theorem splitOver_rational (count : C) (s : (I) → (T)) (hs : Section s)
    (x : GU (diagonalForm a d)) :
    splitOver K d count s hs ⟨extendPair K x.val,groupOver_field d count x⟩ =
      ((extendPair K x.val).1,fun i => GeneralLinearGroup.map (s i).toRingHom x.val.2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  apply Units.ext
  apply Matrix.ext
  intro j k
  change atEmbedding K count (s i) ((1:K) ⊗ₜ[ℚ] x.val.2.val j k) = s i (x.val.2.val j k)
  rw [at_tensor,smul_eq_mul,mul_one]

end
end ACSP.Picard.Sim.Geometric
