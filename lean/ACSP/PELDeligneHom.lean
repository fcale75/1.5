import ACSP.PELDeligneAction

/-! # The homomorphism on points of an arbitrary real algebra -/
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

theorem torus_in_image (z : (Z)ˣ) :
    ((Units.map (torusNorm S) z),torusAut d L S z) ∈
      Set.range (pelAction S a d) := by
  rw [pelAction_range]
  exact ⟨torusEnd_commute d L S z.val,torusEnd_pair d L S z.val⟩

def deligneHom : (Z)ˣ →* groupOver S a d where
  toFun z := (torus_in_image d L S z).choose
  map_one' := by
    apply pelAction_injective S d
    rw [(torus_in_image d L S 1).choose_spec,map_one,map_one]
    exact Prod.ext rfl (LinearEquiv.ext (torusEnd_one d L S))
  map_mul' z w := by
    apply pelAction_injective S d
    rw [(torus_in_image d L S (z*w)).choose_spec,map_mul (pelAction S a d),(torus_in_image d L S z).choose_spec,
      (torus_in_image d L S w).choose_spec,map_mul]
    exact Prod.ext rfl (LinearEquiv.ext (torusEnd_mul d L S z.val w.val))

theorem deligne_multiplier (z : (Z)ˣ) :
    (pelAction S a d (deligneHom d L S z)).1.val = torusNorm S z.val :=
  congrArg (fun p => p.1.val) (torus_in_image d L S z).choose_spec

theorem deligne_action (z : (Z)ˣ) (x : M) :
    (pelAction S a d (deligneHom d L S z)).2 x = torusEnd d L S z.val x :=
  congrArg (fun p => p.2 x) (torus_in_image d L S z).choose_spec

variable {S} {U : Type} [CommRing U] [Algebra ℝ U] [Algebra ℚ U] [IsScalarTower ℚ ℝ U]
    (f : S →ₐ[ℝ] U)
local notation "f₀" => (f.restrictScalars ℚ)

theorem torusEnd_natural (z : Z) (x : M) :
    changeVector f₀ a (torusEnd d L S z x) =
      torusEnd d L U (torusMap f z) (changeVector f₀ a x) := by
  rw [torusEnd_apply,torusEnd_apply,torusMap_coordinates,map_add,changeVector_scalar,
    changeVector_scalar,structureOver_natural]

theorem deligne_natural (z : (Z)ˣ) :
    pushGroup d f₀ a (deligneHom d L S z) = deligneHom d L U (torusUnits f z) := by
  apply pelAction_injective U d
  refine Prod.ext (Units.ext ?_) (LinearEquiv.ext ?_)
  · change f (pelAction S a d (deligneHom d L S z)).1.val = _
    rw [deligne_multiplier,deligne_multiplier,torusUnits_apply,torusMap_norm]
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x y =>
    rw [extend_vector U f₀ x y,map_smul,map_smul,← pelAction_natural,
      deligne_action,deligne_action,torusEnd_natural,torusUnits_apply]

end
end ACSP.Picard.Sim.PEL

