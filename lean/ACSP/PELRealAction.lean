import ACSP.PELRealComponents
import ACSP.PELFunctor

/-! # Action of rational similitudes on the real vector space -/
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
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local instance : TopologicalSpace (T) := moduleTopology ℝ (T)
local instance : IsModuleTopology ℝ (T) := ⟨rfl⟩
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
variable {J : Type} [Fintype J] (b : Basis J ℚ F) (φ : J → (QuadraticAlgebra F a 0 →+* ℂ))
    (ext : ∀ j, extendsReal (φ j) (real b j))
    (pos : ∀ j, 0 < (φ j (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)).im)
local notation "W" => J → V
local notation "C" => (fun j i => real b j (Units.val (d i)))
local notation "U" => (fun j => φ j δ)
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
local notation "e" => realCoordinates b φ ext pos
open Geometric

def realOperator (g : GU (diagonalForm a d)) : (T) ≃ₗ[ℝ] (T) :=
  (pelAction ℝ a d (pushGroup d (Algebra.ofId ℚ ℝ) a (rationalGroup a d g))).2

omit [IsTotallyReal F] in
theorem realOperator_one (g : GU (diagonalForm a d)) (v : Fin 3 → E) :
    realOperator d g ((1:ℝ) ⊗ₜ[ℚ] v) = (1:ℝ) ⊗ₜ[ℚ] (g.val.2.val *ᵥ v) := by
  have h := pelAction_natural d (Algebra.ofId ℚ ℝ) (rationalGroup a d g) ((1:ℚ) ⊗ₜ[ℚ] v)
  rw [rationalGroup_action] at h
  have h' (w : Fin 3 → E) :
      changeVector (Algebra.ofId ℚ ℝ) a ((1:ℚ) ⊗ₜ[ℚ] w) = (1:ℝ) ⊗ₜ[ℚ] w := by
    change (Algebra.ofId ℚ ℝ) 1 ⊗ₜ[ℚ] w = _
    rw [map_one]
  rw [h',h'] at h
  exact h.symm

theorem realOperator_at (g : GU (diagonalForm a d)) (x : T) (j : J) :
    e (realOperator d g x) j = (φ j).mapMatrix g.val.2.val *ᵥ e x j := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,mulVec_add,hx,hy]
  | tmul r x =>
    have h : (r ⊗ₜ[ℚ] x) = r • ((1:ℝ) ⊗ₜ[ℚ] x) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [h,map_smul,realOperator_one,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,mulVec_smul]
    have v (w : Fin 3 → E) : e ((1:ℝ) ⊗ₜ[ℚ] w) j = (φ j) ∘ w := by
      change (embed φ).liftBaseChange ℝ _ j = _
      rw [LinearMap.liftBaseChange_tmul,one_smul]
      rfl
    rw [v,v]
    exact congrArg (r • ·) (funext fun i => (φ j).map_mulVec g.val.2.val x i)

def Realizes (Y : Domain (GU (diagonalForm a d))) : Prop :=
  ∃ f : Y.D ≃ₜ RealStructures a d,
    ∀ (g : GU (diagonalForm a d)) (L : Y.D) (x : T),
      (f (g • L)).val (realOperator d g x) = realOperator d g ((f L).val x)

omit [IsTotallyReal F] in
theorem Realizes.equivariant {Y Z : Domain (GU (diagonalForm a d))}
    (h : Realizes d Y) (k : Realizes d Z) :
    ∃ f : Y.D ≃ₜ Z.D, ∀ (g : GU (diagonalForm a d)) x, f (g • x) = g • f x := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨p,hp⟩ := k
  refine ⟨f.trans p.symm,fun g x => p.injective ?_⟩
  apply Subtype.ext
  funext y
  obtain ⟨v,rfl⟩ := (realOperator d g).surjective y
  rw [hp,Homeomorph.trans_apply,Homeomorph.trans_apply,p.apply_symm_apply,p.apply_symm_apply,hf]

end
end ACSP.Picard.Sim.PEL
