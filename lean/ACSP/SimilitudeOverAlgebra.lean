import ACSP.SplitAlgebraEvaluation

/-! # The equations for the unitary similitude functor over a splitting field -/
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

def matrixOver (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ)
    (S : Type) [CommRing S] [Algebra ℚ S] :
    Matrix (Fin 3) (Fin 3) (S ⊗[ℚ] (QuadraticAlgebra F a 0)) :=
  (Algebra.TensorProduct.includeRight :
    QuadraticAlgebra F a 0 →ₐ[ℚ] S ⊗[ℚ] (QuadraticAlgebra F a 0)).toRingHom.mapMatrix
      (diagonalForm a d)

def gramOver (i : I) : L := GeneralLinearGroup.map (algebraMap K S) (gramAt d i)

omit [Algebra ℚ S] [IsScalarTower ℚ K S] in
theorem gramOver_symmetric (i : I) : (gramOver S d i).valᵀ = (gramOver S d i).val := by
  change (algebraMap K S).mapMatrix (gramAt d i).valᵀ = _
  rw [gram_symmetric]
  rfl

theorem at_matrix (count : C) (τ : T) :
    (atEmbedding S count τ).mapMatrix (matrixOver a d S) = (gramOver S d (below τ)).val := by
  apply Matrix.ext
  intro i j
  change atEmbedding S count τ ((1:S) ⊗ₜ[ℚ] (diagonalForm a d i j)) =
    algebraMap K S (τ (diagonalForm a d i j))
  rw [at_tensor,Algebra.smul_def,mul_one]

def matrixEntries (count : C) :
    Matrix (Fin 3) (Fin 3) (R) ≃+* ((T) → Matrix (Fin 3) (Fin 3) S) :=
  (evaluateOver S count).toRingEquiv.mapMatrix.trans Matrix.piRingEquiv

def blocks (count : C) : (U) ≃* ((T) → (L)) :=
  (Units.mapEquiv (matrixEntries S count).toMulEquiv).trans MulEquiv.piUnits

theorem block_val (count : C) (X : U) (τ : T) :
    (blocks S count X τ).val = (atEmbedding S count τ).mapMatrix X.val := rfl

def algebraEquation (d : Fin 3 → Fˣ)
    (m : Sˣ) (X : U) : Prop :=
  X.valᵀ * matrixOver a d S * (starOver a S).toRingHom.mapMatrix X.val =
    (m.val ⊗ₜ[ℚ] (1:E)) • matrixOver a d S

theorem block_equations (count : C) (m : Sˣ) (X : U) :
    algebraEquation S d m X ↔ ∀ τ : T,
      (blocks S count X τ).valᵀ * (gramOver S d (below τ)).val *
        (blocks S count X (bar τ)).val = m.val • (gramOver S d (below τ)).val := by
  rw [algebraEquation,← (matrixEntries S count).injective.eq_iff,funext_iff]
  apply forall_congr'
  intro τ
  let f := atEmbedding S count τ
  have c : f.mapMatrix ((starOver a S).toRingHom.mapMatrix X.val) =
      (atEmbedding S count (bar τ)).mapMatrix X.val :=
    Matrix.ext fun _ _ => at_star S count τ _
  have t : f.mapMatrix X.valᵀ = (f.mapMatrix X.val)ᵀ := rfl
  have sm : f.mapMatrix ((m.val ⊗ₜ[ℚ] (1:E)) • matrixOver a d S) =
      m.val • f.mapMatrix (matrixOver a d S) := by
    apply Matrix.ext
    intro i j
    change f ((m.val ⊗ₜ[ℚ] (1:E)) * matrixOver a d S i j) = m.val * f (matrixOver a d S i j)
    rw [map_mul,show f (m.val ⊗ₜ[ℚ] (1:E)) = m.val by unfold f; rw [at_tensor,map_one,one_smul]]
  change f.mapMatrix (X.valᵀ * matrixOver a d S * (starOver a S).toRingHom.mapMatrix X.val) =
    f.mapMatrix ((m.val ⊗ₜ[ℚ] (1:E)) • matrixOver a d S) ↔ _
  rw [map_mul,map_mul,c,t,sm,block_val,block_val]
  dsimp only [f]
  rw [at_matrix]

end
end ACSP.Picard.Sim.Geometric
