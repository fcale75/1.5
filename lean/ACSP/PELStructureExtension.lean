import ACSP.DeligneChange

/-! # The complex structure after extending scalars to a real algebra -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
variable (L : RealStructures a d)
variable (S : Type) [CommRing S] [Algebra ℝ S] [Algebra ℚ S] [IsScalarTower ℚ ℝ S]
local notation "Z" => S ⊗[ℝ] ℂ
local notation "M" => S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "BS" => LinearMap.BilinForm.baseChange S (pairing δ (diagonalForm a d))
local notation "base" => (IsScalarTower.toAlgHom ℚ ℝ S)

def structureOver : (M) ≃ₗ[S] (M) :=
  (pelAction S a d (pushGroup d base a (hodgeHom d L imaginaryUnit))).2

theorem structureOver_real (x : T) :
    structureOver d L S (changeVector base a x) = changeVector base a (L.val x) := by
  rw [← hodge_at_i d L,pelAction_natural]
  rfl

omit [Algebra ℝ S] [IsScalarTower ℚ ℝ S] in
theorem extend_vector {R : Type} [CommRing R] [Algebra ℚ R] (f : R →ₐ[ℚ] S)
    (x : S) (y : Fin 3 → E) :
    x ⊗ₜ[ℚ] y = x • changeVector f a ((1:R) ⊗ₜ[ℚ] y) := by
  change x ⊗ₜ[ℚ] y = x • (f 1 ⊗ₜ[ℚ] y)
  rw [map_one,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem structureOver_sq (x : M) :
    structureOver d L S (structureOver d L S x) = -x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,neg_add]
  | tmul x y =>
    rw [extend_vector S base x y,map_smul,map_smul,structureOver_real,structureOver_real,
      L.property.2.2.1,map_neg,smul_neg]

theorem structureOver_commute (c : E) (x : M) :
    structureOver d L S (fieldAction S c x) = fieldAction S c (structureOver d L S x) := by
  let g := pushGroup d base a (hodgeHom d L imaginaryUnit)
  exact ((pelAction_range S d (pelAction S a d g).1 (pelAction S a d g).2).mp
    ⟨g,rfl⟩).1 c x

theorem structureOver_pair (x y : M) :
    BS (structureOver d L S x) (structureOver d L S y) = BS x y := by
  let g := pushGroup d base a (hodgeHom d L imaginaryUnit)
  have h := ((pelAction_range S d (pelAction S a d g).1 (pelAction S a d g).2).mp
    ⟨g,rfl⟩).2 x y
  have eq : (pelAction S a d g).1.val = 1 := by
    change base (pelAction ℝ a d (hodgeHom d L imaginaryUnit)).1.val = 1
    rw [hodge_multiplier,show imaginaryUnit.val = Complex.I from rfl,Complex.normSq_I,map_one]
  rw [eq,one_mul] at h
  exact h

theorem structureOver_skew (x y : M) :
    BS (structureOver d L S x) y = - BS x (structureOver d L S y) := by
  have h := structureOver_pair d L S x (structureOver d L S y)
  rw [structureOver_sq,map_neg,neg_eq_iff_eq_neg] at h
  exact h

end
end ACSP.Picard.Sim.PEL

