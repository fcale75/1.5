import ACSP.PELRealOrbit
import ACSP.PELRealMultiplier

/-! # The full real similitude group preserves the polarized domain -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance realOrbitField : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
open QuasiSplit
variable (σ : F →+* ℝ) (neg : σ (d 0).val < 0) (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)

omit [IsTotallyReal F] in
theorem pel_real_properties (g : groupOver ℝ a d) :
    (∀ (z : E) x, (pelAction ℝ a d g).2 (act z x) = act z ((pelAction ℝ a d g).2 x)) ∧
    ∀ x y, B ((pelAction ℝ a d g).2 x) ((pelAction ℝ a d g).2 y) =
      (pelAction ℝ a d g).1.val * B x y :=
  (pelAction_range ℝ d _ _).mp ⟨g,rfl⟩

include ha σ in
theorem conjugate_structure (L : RealStructures a d) (g : groupOver ℝ a d) :
    ∃! M : RealStructures a d, Conjugates d L M g := by
  obtain ⟨ψ,_,_⟩ := positive_extension ha σ
  have hp := real_multiplier_positive ha d ψ g
  let A := (pelAction ℝ a d g).2
  have comm : ∀ (z : E) x, A (act z x) = act z (A x) := (pel_real_properties d g).1
  have sim : ∀ x y, B (A x) (A y) = (pelAction ℝ a d g).1.val * B x y :=
    (pel_real_properties d g).2
  let f := fun x => A (L.val (A.symm x))
  have h (x : T) : f (A x) = A (L.val x) := by simp [f]
  obtain ⟨lin,cm,sq,iso,p⟩ := L.property
  refine ⟨⟨f,⟨?_,?_⟩,?_,?_,?_,?_⟩,h,?_⟩
  · intro x y
    simp only [f,map_add,lin.map_add]
  · intro c x
    simp only [f,map_smul,lin.map_smul]
  · intro z x
    obtain ⟨x,rfl⟩ := A.surjective x
    rw [← comm,h,h,cm,comm]
  · intro x
    obtain ⟨x,rfl⟩ := A.surjective x
    simp only [f,LinearEquiv.symm_apply_apply,sq,map_neg]
  · intro x y
    obtain ⟨x,rfl⟩ := A.surjective x
    obtain ⟨y,rfl⟩ := A.surjective y
    rw [h,h,sim,sim,iso]
  · intro x hx
    obtain ⟨x,rfl⟩ := A.surjective x
    rw [h,sim]
    exact mul_pos hp (p x (fun e => hx (by rw [e,map_zero])))
  intro M hM
  apply Subtype.ext
  funext x
  obtain ⟨x,rfl⟩ := A.surjective x
  exact (hM x).trans (h x).symm

end
end ACSP.Picard.Sim.PEL

