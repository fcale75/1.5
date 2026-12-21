import ACSP.PELDifferentialAction

/-! # Changing the coefficient algebra and scaling epsilon -/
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

variable {S : Type} [CommRing S] [Algebra ℚ S]
local notation "M" => S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)

open scoped DualNumber
open TrivSqZeroExt
local notation "W" => (DualNumber S) ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "q" => pairing δ (diagonalForm a d)
local notation "q₀" => LinearMap.BilinForm.baseChange S (pairing δ (diagonalForm a d))
local notation "G₁" => groupOver (DualNumber S) a d
local notation "action" => pelAction (DualNumber S) a d
local notation "red" => pushGroup d (fstHom ℚ S S) a
local notation "lie" => pelTangent (a := a) d S
local notation "ker₁" => MonoidHom.ker (pushGroup d (fstHom ℚ S S) a)
variable {U : Type} [CommRing U] [Algebra ℚ U] (f : S →ₐ[ℚ] U) (t : U)

def dualChange : DualNumber S →ₐ[ℚ] DualNumber U :=
  DualNumber.lift ⟨⟨(inlAlgHom ℚ U U).comp f,inr t⟩,
    inr_mul_inr _ _ _,fun _ => Commute.all _ _⟩

theorem dualChange_inl (s : S) : dualChange f t (inl s) = inl (f s) :=
  DualNumber.lift_apply_inl _ _

theorem dualChange_inr (s : S) : dualChange f t (inr s) = inr (t * f s) := by
  rw [dualChange,DualNumber.lift_apply_apply,fst_inr,snd_inr,map_zero,zero_add]
  change (inl (f s) : DualNumber U) * inr t = _
  apply TrivSqZeroExt.ext <;> simp [mul_comm]

theorem change_constantVector (x : M) :
    changeVector (dualChange f t) a (constantVector x) = constantVector (changeVector f a x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul s v =>
    change dualChange f t (inl s) ⊗ₜ[ℚ] v = _
    rw [dualChange_inl]
    rfl

theorem change_epsVector (x : M) :
    changeVector (dualChange f t) a ((ε : DualNumber S) • constantVector x) =
      (ε : DualNumber U) • constantVector (t • changeVector f a x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,dual_smul_add,map_add,hx,hy,map_add,smul_add,map_add,dual_smul_add]
  | tmul s v =>
    have e (R : Type) [CommRing R] [Algebra ℚ R] (r : R) :
        (ε : DualNumber R) • constantVector (r ⊗ₜ[ℚ] v) = (inr r : DualNumber R) ⊗ₜ[ℚ] v := by
      change (ε : DualNumber R) • ((inl r : DualNumber R) ⊗ₜ[ℚ] v) = _
      rw [TensorProduct.smul_tmul',smul_eq_mul,
        show (ε : DualNumber R) * inl r = inr r by apply TrivSqZeroExt.ext <;> simp]
    rw [e]
    change dualChange f t (inr s) ⊗ₜ[ℚ] v =
      (ε : DualNumber U) • constantVector (t • (f s ⊗ₜ[ℚ] v))
    rw [dualChange_inr,TensorProduct.smul_tmul',smul_eq_mul,e]

theorem change_dualVector (x y : M) :
    changeVector (dualChange f t) a (dualVector x y) =
      dualVector (changeVector f a x) (t • changeVector f a y) := by
  rw [dualVector,map_add,change_constantVector,change_epsVector,dualVector]

end
end ACSP.Picard.Sim.PEL

