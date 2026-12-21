import ACSP.PELBracketTrace

/-! # The adjoint action on infinitesimal real similitudes -/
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

variable (L : RealStructures a d) (σ : F →+* ℝ)
local notation "EndT" => Module.End ℝ (ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))
local notation "lie" => pelTangent (a := a) d ℝ

theorem pel_bracket {X Y : EndT} (hx : X ∈ lie) (hy : Y ∈ lie) : X*Y - Y*X ∈ lie := by
  obtain ⟨cm,c,h⟩ := hx
  obtain ⟨dn,b,k⟩ := hy
  refine ⟨?_,0,?_⟩
  · intro z x
    simp only [LinearMap.sub_apply,Module.End.mul_apply,cm,dn,map_sub]
  intro x y
  simp only [LinearMap.sub_apply,Module.End.mul_apply,map_sub,zero_mul]
  linear_combination h (Y x) y - k (X x) y + h x (Y y) - k x (X y) +
    c * k x y - b * h x y

def pelAd (X : lie) : Module.End ℝ (lie) where
  toFun Y := ⟨_,pel_bracket d X.property Y.property⟩
  map_add' Y Z := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change X.val (Y.val v + Z.val v) - (Y.val (X.val v) + Z.val (X.val v)) =
      (X.val (Y.val v) - Y.val (X.val v)) + (X.val (Z.val v) - Z.val (X.val v))
    rw [map_add]
    abel
  map_smul' t Y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change X.val (t • Y.val v) - t • Y.val (X.val v) = t • (X.val (Y.val v) - Y.val (X.val v))
    rw [map_smul,smul_sub]

theorem pelAd_apply (X Y : lie) : (pelAd d X Y).val = X.val * Y.val - Y.val * X.val := rfl

theorem cartan_tangent {X : EndT} (hx : X ∈ lie) : cartan d L X ∈ lie := by
  obtain ⟨cm,c,h⟩ := hx
  obtain ⟨lin,hc,sq,iso,_⟩ := L.property
  refine ⟨?_,c,?_⟩
  · intro z x
    have hc' : ∀ u v, L.val (fieldAction ℝ u v) = fieldAction ℝ u (L.val v) := hc
    rw [cartan_apply,cartan_apply,hc',cm,hc',map_neg]
  intro x y
  rw [cartan_apply,cartan_apply,map_neg,map_neg,LinearMap.neg_apply,
    structure_skew d L (X (L.val x)) y,neg_neg]
  have e := h (L.val x) (L.val y)
  rw [iso,structure_skew d L x (X (L.val y))] at e
  exact e

def cartanLie (X : lie) : lie := ⟨_,cartan_tangent d L X.property⟩

end
end ACSP.Picard.Sim.PEL

