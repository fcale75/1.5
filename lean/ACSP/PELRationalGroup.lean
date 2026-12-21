import ACSP.PELTestNatural
import ACSP.SplitRationalPoints

/-! # Rational points of the group acting on the tower -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
variable (d : Fin 3 → Fˣ)
local notation "B" => ℚ ⊗[ℚ] (QuadraticAlgebra F a 0)

def rationalPairs (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] :
    Pairs (QuadraticAlgebra F a 0) ≃* ℚˣ × GL (Fin 3) (ℚ ⊗[ℚ] (QuadraticAlgebra F a 0)) :=
  (MulEquiv.refl _).prodCongr (Units.mapEquiv
    (Algebra.TensorProduct.lid ℚ (QuadraticAlgebra F a 0)).symm.toRingEquiv.mapMatrix.toMulEquiv)

theorem rationalPairs_apply (x : Pairs E) :
    rationalPairs a x = extendPair ℚ x := by
  refine Prod.ext (Units.ext ?_) (Units.ext (Matrix.ext fun i j => ?_))
  · rfl
  · rfl

theorem rationalPairs_mem (x : Pairs E) :
    rationalPairs a x ∈ groupOver ℚ a d ↔ x ∈ GU (diagonalForm a d) := by
  let f := (Algebra.TensorProduct.lid ℚ E).symm
  let j : Matrix (Fin 3) (Fin 3) E ≃+* Matrix (Fin 3) (Fin 3) (B) :=
    f.toRingEquiv.mapMatrix
  have unit : j (algebraMap ℚ E x.1.val • diagonalForm a d) =
      (x.1.val ⊗ₜ[ℚ] (1:E)) • matrixOver a d ℚ := by
    apply Matrix.ext
    intro i k
    change f ((algebraMap ℚ E x.1.val) * diagonalForm a d i k) =
      (x.1.val ⊗ₜ[ℚ] (1:E)) * f (diagonalForm a d i k)
    rw [map_mul,f.commutes,Algebra.TensorProduct.algebraMap_apply]
    rfl
  have c : j ((starRingEnd E).mapMatrix x.2.val) =
      (starOver a ℚ).toRingHom.mapMatrix (j x.2.val) := by
    apply Matrix.ext
    intro i k
    rfl
  change _ ↔ preservesUpTo (diagonalForm a d) x
  rw [preservesUpTo,← j.injective.eq_iff,map_mul,map_mul,c,unit]
  rfl

def rationalGroup (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ) :
    GU (diagonalForm a d) ≃* groupOver ℚ a d where
  toFun x := ⟨rationalPairs a x.val,(rationalPairs_mem d _).mpr x.property⟩
  invFun x := ⟨(rationalPairs a).symm x.val,(rationalPairs_mem d _).mp (by
    rw [MulEquiv.apply_symm_apply]; exact x.property)⟩
  left_inv x := Subtype.ext ((rationalPairs a).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((rationalPairs a).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul (rationalPairs a) x.val y.val)

theorem rationalGroup_push {K : Type} [Field K] [CharZero K] (x : GU (diagonalForm a d)) :
    (pushGroup d (Algebra.ofId ℚ K) a (rationalGroup a d x)).val = extendPair K x.val := by
  refine Prod.ext (Units.ext rfl) (Units.ext (Matrix.ext fun i j => ?_))
  change (Algebra.ofId ℚ K) 1 ⊗ₜ[ℚ] (x.val.2.val i j) =
    (1:K) ⊗ₜ[ℚ] (x.val.2.val i j)
  rw [map_one]


end
end ACSP.Picard.Sim.Geometric
