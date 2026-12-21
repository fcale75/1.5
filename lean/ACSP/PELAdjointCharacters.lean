import ACSP.DeligneSplit

/-! # The two nontrivial characters on endomorphisms -/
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
local notation "CC" => ℂ ⊗[ℝ] ℂ
local notation "W" => ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "X₀" => Module.End ℂ (ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))
local notation "J₀" => structureOver d L ℂ
local notation "P₀" => pelTangent (a := a) d ℂ

def torusRatio (z : (CC)ˣ) : ℂ :=
  (splitDeligne z.val).1 / (splitDeligne z.val).2

theorem splitDeligne_nonzero (z : (CC)ˣ) :
    (splitDeligne z.val).1 ≠ 0 ∧ (splitDeligne z.val).2 ≠ 0 := by
  have h := z.isUnit.map splitDeligne
  exact ⟨(h.map (RingHom.fst ℂ ℂ)).ne_zero,(h.map (RingHom.snd ℂ ℂ)).ne_zero⟩

def HasWeight (X : X₀) (χ : (CC)ˣ → ℂ) : Prop :=
  ∀ z x, (pelAction ℂ a d (deligneHom d L ℂ z)).2 (X x) = χ z • X ((pelAction ℂ a d (deligneHom d L ℂ z)).2 x)

theorem fixed_weight (X : X₀) (comm : ∀ x, J₀ (X x) = X (J₀ x)) :
    HasWeight d L X (fun _ => 1) := by
  intro z x
  simp only [deligne_action,torusEnd_apply,one_smul,comm,map_smul,map_add]

theorem eigen_weight (X : X₀) (u : ℂ) (χ : (CC)ˣ → ℂ)
    (ev : ∀ x, J₀ (X x) = u • X x ∧ X (J₀ x) = (-u) • X x)
    (ratio : ∀ z : (CC)ˣ, let p := torusCoordinates ℂ z.val; p.re + p.im * u = χ z * (p.re - p.im * u)) :
    HasWeight d L X χ := by
  intro z x
  have eq : (torusCoordinates ℂ z.val).re + (torusCoordinates ℂ z.val).im * u =
      χ z * ((torusCoordinates ℂ z.val).re - (torusCoordinates ℂ z.val).im * u) := ratio z
  rw [deligne_action,deligne_action,torusEnd_apply,torusEnd_apply,map_add,map_smul,map_smul,
    (ev x).1,(ev x).2,neg_smul,smul_neg,smul_smul,← add_smul,eq,
    ← sub_eq_add_neg,← sub_smul,mul_smul]

theorem positive_ratio (z : (CC)ˣ) :
    let p := torusCoordinates ℂ z.val
    p.re + p.im * ι = torusRatio z * (p.re - p.im * ι) :=
  (div_mul_cancel₀ _ (splitDeligne_nonzero z).2).symm

theorem negative_ratio (z : (CC)ˣ) :
    let p := torusCoordinates ℂ z.val
    p.re + p.im * (-ι) = (torusRatio z)⁻¹ * (p.re - p.im * (-ι)) := by
  dsimp only
  rw [mul_neg,← sub_eq_add_neg,sub_neg_eq_add,torusRatio,inv_div]
  exact (div_mul_cancel₀ _ (splitDeligne_nonzero z).1).symm

end
end ACSP.Picard.Sim.PEL

