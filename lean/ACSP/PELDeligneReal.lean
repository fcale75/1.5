import ACSP.PELDeligneHom

/-! # Recovery of the original homomorphism at real points -/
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

def torusPoint (z : ℂˣ) : (ℝ ⊗[ℝ] ℂ)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : ℂ →ₐ[ℝ] ℝ ⊗[ℝ] ℂ).toRingHom.toMonoidHom z

theorem torusPoint_coordinates (z : ℂˣ) :
    torusCoordinates ℝ (torusPoint z).val = ⟨z.val.re,z.val.im⟩ := by
  change torusCoordinates ℝ ((1:ℝ) ⊗ₜ[ℝ] z.val) = _
  rw [torusCoordinates_tmul,one_mul,one_mul]
  rfl

theorem changeVector_self (x : T) :
    changeVector (IsScalarTower.toAlgHom ℚ ℝ ℝ) a x = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,hx,hy]
  | tmul r x => rfl

theorem structureOver_self (x : T) : structureOver d L ℝ x = L.val x := by
  have h := structureOver_real d L ℝ x
  rw [changeVector_self,changeVector_self] at h
  exact h

theorem deligne_real (z : ℂˣ) : deligneHom d L ℝ (torusPoint z) = hodgeHom d L z := by
  apply pelAction_injective ℝ d
  refine Prod.ext (Units.ext ?_) (LinearEquiv.ext ?_)
  · rw [deligne_multiplier,hodge_multiplier,torusNorm_eq,torusPoint_coordinates,
      Complex.normSq_apply,sq,sq]
  intro x
  rw [deligne_action,hodge_action,torusEnd_apply,structureOver_self,torusPoint_coordinates]

end
end ACSP.Picard.Sim.PEL

