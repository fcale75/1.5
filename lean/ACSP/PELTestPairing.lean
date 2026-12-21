import ACSP.PerfectTraceExtension
import ACSP.SimilitudeFunctor
import ACSP.PELQuadratic

/-! # The two similitude equations agree even over rings with nilpotents -/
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

def testPair (A : MatR) (x y : V) : S :=
  traceOver S E (((1:S) ⊗ₜ[ℚ] δ) * (x ⬝ᵥ A *ᵥ (starOver a S ∘ y)))

theorem testPair_entry (A : MatR) (i j : Fin 3) (z : E) :
    testPair S A (Pi.single i ((1:S) ⊗ₜ[ℚ] z)) (Pi.single j 1) =
      traceOver S E ((((1:S) ⊗ₜ[ℚ] δ) * A i j) * ((1:S) ⊗ₜ[ℚ] z)) := by
  have e : starOver a S ∘ Pi.single j 1 = Pi.single j 1 := by
    funext l
    by_cases h : l = j <;> simp [h]
    exact (starOver a S).map_one
  rw [testPair,e,single_dotProduct,mulVec,dotProduct_single,mul_one,mul_comm _ (A i j),mul_assoc]

theorem testPair_recover {A B : MatR}
    (eq : ∀ x y, testPair S A x y = testPair S B x y) : A = B := by
  have unit : IsUnit ((1:S) ⊗ₜ[ℚ] δ) :=
    (isUnit_iff_ne_zero.mpr (PEL.root_nonzero (a := a))).map
      (Algebra.TensorProduct.includeRight : E →ₐ[ℚ] (R))
  apply Matrix.ext
  intro i j
  apply unit.mul_right_inj.mp
  apply sub_eq_zero.mp
  apply traceOver_separates S
  intro z
  rw [sub_mul,map_sub,sub_eq_zero,← testPair_entry,← testPair_entry]
  apply eq

theorem testPair_pull (A X : MatR) (x y : V) :
    testPair S (Xᵀ * A * (starOver a S).toRingHom.mapMatrix X) x y =
      testPair S A (X *ᵥ x) (X *ᵥ y) := by
  have e : starOver a S ∘ (X *ᵥ y) =
      (starOver a S).toRingHom.mapMatrix X *ᵥ (starOver a S ∘ y) :=
    funext fun i => (starOver a S).toRingHom.map_mulVec X y i
  rw [testPair,testPair,e,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]
  have e' : x ᵥ* Xᵀ = X *ᵥ x := funext fun i => dotProduct_comm x (fun j => X i j)
  rw [e']

theorem testPair_scale (A : MatR) (m : S) (x y : V) :
    testPair S ((m ⊗ₜ[ℚ] (1:E)) • A) x y = m * testPair S A x y := by
  have eq : (m ⊗ₜ[ℚ] (1:E)) • A = m • A := by
    ext i j
    exact (Algebra.smul_def m (A i j)).symm
  rw [eq,testPair,testPair,smul_mulVec,dotProduct_smul,mul_smul_comm,map_smul,smul_eq_mul]

theorem testPair_group (m : Sˣ) (X : U) :
    (m,X) ∈ groupOver S a d ↔ ∀ x y : V,
      testPair S (matrixOver a d S) (X.val *ᵥ x) (X.val *ᵥ y) =
        m.val * testPair S (matrixOver a d S) x y := by
  rw [groupOver_iff,algebraEquation]
  constructor
  · intro eq x y
    rw [← testPair_pull,eq,testPair_scale]
  intro eq
  apply testPair_recover
  intro x y
  rw [testPair_pull,testPair_scale,eq]


end
end ACSP.Picard.Sim.Geometric
