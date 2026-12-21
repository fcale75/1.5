import ACSP.SplitUnitaryFunctor
import ACSP.PELFunctor
import ACSP.GlobalPELLattice

/-! # The action on the two halves of the self-dual lattice -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable {t : ℕ} [Fact t.Prime]
local notation "I" => F →ₐ[ℚ] ℚ_[t]
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℚ_[t]
local notation "J" => (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3
local notation "V" => ((QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]) × Fin 3) → ℚ_[t]
variable (d : Fin 3 → Fˣ)
open scoped Classical
variable (s : (F →ₐ[ℚ] ℚ_[t]) → (QuadraticAlgebra F a 0 →ₐ[ℚ] ℚ_[t]))
local notation "k" => ℚ_[t]
local notation "D" => ℚ_[t] ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => ℚ_[t] ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "N" => Fintype.card (T) = Module.finrank ℚ E


def latticeCoordinates (count : N) : (M) ≃ₗ[k] (V) :=
  (vectorComponents count).trans (integralCoordinates d s)

theorem component_eval (count : N) (τ : T) (x : M) (j : Fin 3) :
    vectorComponents count x (τ,j) = atEmbedding k count τ (testCoordinates k a x j) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,Pi.add_apply,Pi.add_apply,map_add,hx,hy]
  | tmul c x =>
    rw [vectorComponents_tmul]
    change c * τ (x j) = atEmbedding k count τ (c ⊗ₜ[ℚ] x j)
    rw [at_tensor,smul_eq_mul,mul_comm]

theorem component_action (count : N) (τ : T) (g : groupOver k a d) (x : M) :
    (fun j => vectorComponents count ((pelAction k a d g).2 x) (τ,j)) =
      (blocks k count g.val.2 τ).val *ᵥ (fun j => vectorComponents count x (τ,j)) := by
  funext j
  simp only [component_eval,block_val]
  change atEmbedding k count τ (testCoordinates k a (testAction k a g.val.2 x) j) = _
  rw [testAction_coordinates]
  exact (atEmbedding k count τ).map_mulVec g.val.2.val (testCoordinates k a x) j

theorem chosen_coordinates (count : N) (hs : Section s) (i : I) (x : M) :
    (fun j => latticeCoordinates d s count x (s i,j)) =
      (fun j => vectorComponents count x (s i,j)) := by
  funext j
  change factorAt d s (s i,j) * _ = _
  simp [factorAt,hs i]

theorem conjugate_coordinates (count : N) (hs : Section s) (i : I) (x : M) :
    (fun j => latticeCoordinates d s count x (bar (s i),j)) =
      (s i δ) • ((gramOver k d i).val *ᵥ
        (fun j => vectorComponents count x (bar (s i),j))) := by
  have diag : (gramOver k d i).val = diagonal (fun j => i (d j).val) := by
    ext l j
    change i (diagonal (fun j => (d j).val) l j) = _
    by_cases e : l = j <;> simp [e]
  rw [diag]
  funext j
  have e : factorAt d s (bar (s i),j) = traceWeight d (s i,j) := by
    unfold factorAt
    rw [ite_eq_right (show bar (s i) ≠ s (below (bar (s i))) by rw [below_bar,hs i]; exact bar_ne _)]
    exact (congrArg Neg.neg (traceWeight_bar d (s i,j))).trans (neg_neg _)
  change factorAt d s (bar (s i),j) * _ = _
  rw [e]
  simp [traceWeight,hs i,Matrix.mulVec_diagonal,mul_assoc]

theorem conjugate_block (count : N) (hs : Section s) (i : I) (g : groupOver k a d) :
    (gramOver k d i).val * (blocks k count g.val.2 (bar (s i))).val =
      (g.val.1.val • ((blocks k count g.val.2 (s i))⁻¹).valᵀ) * (gramOver k d i).val := by
  have e := (block_equations k d count g.val.1 g.val.2).mp
    ((groupOver_iff k d _ _).mp g.property) (s i)
  rw [hs i] at e
  have eq := congrArg (fun A => ((blocks k count g.val.2 (s i))⁻¹).valᵀ * A) e
  rwa [← mul_assoc,← mul_assoc,← transpose_mul,Units.mul_inv,transpose_one,one_mul,
    Matrix.mul_smul,← Matrix.smul_mul] at eq

theorem chosen_action (count : N) (hs : Section s) (i : I) (g : groupOver k a d) (x : M) :
    (fun j => latticeCoordinates d s count ((pelAction k a d g).2 x) (s i,j)) =
      ((splitOver k d count s hs g).2 i).val *ᵥ
        (fun j => latticeCoordinates d s count x (s i,j)) := by
  rw [chosen_coordinates d s count hs,chosen_coordinates d s count hs,component_action]
  rfl

theorem conjugate_action (count : N) (hs : Section s) (i : I) (g : groupOver k a d) (x : M) :
    (fun j => latticeCoordinates d s count ((pelAction k a d g).2 x) (bar (s i),j)) =
      ((splitOver k d count s hs g).1.val • (((splitOver k d count s hs g).2 i)⁻¹).valᵀ) *ᵥ
        (fun j => latticeCoordinates d s count x (bar (s i),j)) := by
  rw [conjugate_coordinates d s count hs,conjugate_coordinates d s count hs,
    component_action,Matrix.mulVec_mulVec,conjugate_block d s count hs,
    Matrix.mulVec_smul,Matrix.mulVec_mulVec]
  rfl

end
end ACSP.Picard.Sim.Geometric
