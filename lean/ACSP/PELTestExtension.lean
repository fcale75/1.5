import ACSP.PELTestPairing

/-! # The rational alternating form on scalar extension -/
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

def testCoordinates (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0) ≃ₗ[S] (Fin 3 → S ⊗[ℚ] (QuadraticAlgebra F a 0)) :=
  TensorProduct.piRight ℚ S S (fun _ : Fin 3 => QuadraticAlgebra F a 0)

theorem testCoordinates_tmul (c : S) (x : Fin 3 → E) :
    testCoordinates S a (c ⊗ₜ[ℚ] x) =
      c • ((Algebra.TensorProduct.includeRight : E →ₐ[ℚ] (R)) ∘ x) := by
  funext i
  change c ⊗ₜ[ℚ] (x i) = c • ((1:S) ⊗ₜ[ℚ] x i)
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem testPair_rational (x y : Fin 3 → E) :
    let f : E →ₐ[ℚ] (R) := Algebra.TensorProduct.includeRight
    testPair S (matrixOver a d S) (f ∘ x) (f ∘ y) =
      algebraMap ℚ S (PEL.pairing δ (diagonalForm a d) x y) := by
  intro f
  have e : starOver a S ∘ (f ∘ y) = f ∘ (star y) := by
    funext i
    change starOver a S ((1:S) ⊗ₜ[ℚ] y i) = (1:S) ⊗ₜ[ℚ] star (y i)
    rw [starOver,Algebra.TensorProduct.map_tmul]
    rfl
  have v : matrixOver a d S *ᵥ (f ∘ star y) = f ∘ (diagonalForm a d *ᵥ star y) :=
    funext fun i => (f.toRingHom.map_mulVec (diagonalForm a d) (star y) i).symm
  have dot : f ∘ x ⬝ᵥ f ∘ (diagonalForm a d *ᵥ star y) = f (x ⬝ᵥ diagonalForm a d *ᵥ star y) :=
    (f.toRingHom.map_dotProduct _ _).symm
  rw [testPair,e,v,dot,PEL.pairing_apply]
  change traceOver S E (f δ * f _) = _
  rw [← map_mul]
  change traceOver S E ((1:S) ⊗ₜ[ℚ] _) = _
  rw [traceOver_tmul,Algebra.smul_def,mul_one]

theorem testPair_smul (A : MatR) (c b : S) (x y : V) :
    testPair S A (c • x) (b • y) = c * b * testPair S A x y := by
  have e : starOver a S ∘ (b • y) = b • (starOver a S ∘ y) :=
    funext fun i => map_smul (starOver a S) b (y i)
  rw [testPair,testPair,e,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_smul,
    mul_smul_comm,map_smul,smul_eq_mul]

theorem testPair_extension (x y : M) :
    testPair S (matrixOver a d S) (testCoordinates S a x) (testCoordinates S a y) =
      (PEL.pairing δ (diagonalForm a d)).baseChange S x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' =>
    rw [map_add,map_add,LinearMap.add_apply,← h,← h']
    simp only [testPair,add_dotProduct,mul_add,map_add]
  | tmul c x =>
    induction y using TensorProduct.inductionOn with
    | add y y' h h' =>
      rw [map_add,map_add,← h,← h']
      have e (u v : V) : starOver a S ∘ (u + v) = starOver a S ∘ u + starOver a S ∘ v :=
        funext fun i => map_add _ (u i) (v i)
      simp only [testPair,e,mulVec_add,dotProduct_add,mul_add,map_add]
    | tmul b y =>
      rw [testCoordinates_tmul,testCoordinates_tmul,testPair_smul,testPair_rational,
        LinearMap.BilinForm.baseChange_tmul,Algebra.smul_def,mul_comm]


end
end ACSP.Picard.Sim.Geometric
