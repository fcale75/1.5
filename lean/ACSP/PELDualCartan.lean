import ACSP.PELDualWeights

/-! # The Cartan criterion on the kernel over the real dual numbers -/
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
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))

variable (L : RealStructures a d) (σ : F →+* ℝ)
local notation "EndT" => Module.End ℝ (ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))
open TrivSqZeroExt
local notation "KR" => MonoidHom.ker (pushGroup d (fstHom ℚ ℝ ℝ) a)
local notation "lie" => pelTangent (a := a) d ℝ

omit [IsTotallyReal F] in
theorem differential_cartan (k : KR) :
    differential d (tangentConjugate d (hodgeHom d L imaginaryUnit) k) =
      cartanLie d L (differential d k) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  let A := (pelAction ℝ a d (hodgeHom d L imaginaryUnit)).2
  obtain ⟨y,rfl⟩ := A.surjective x
  have e := differential_conjugate d (hodgeHom d L imaginaryUnit) k y
  refine e.trans ?_
  change A ((differential d k).val y) = cartan d L (differential d k).val (A y)
  rw [cartan_conjugation]
  exact congrArg (fun v => A ((differential d k).val v)) (A.symm_apply_apply y).symm

omit [IsTotallyReal F] in
theorem tangent_ad_apply (k l : KR) (x : T) :
    (pelAd d (differential d k) (differential d l)).val x =
      vectorDerivative ((differential d
        (tangentConjugate d k.val (tangentChange d (inlAlgHom ℚ ℝ ℝ) 1 l))).val
          (constantVector x)) :=
  (differential_bracket d k l x).symm

include ha σ in
theorem tangent_cartan_positive (k : KR) (nz : pelAd d (differential d k) ≠ 0) :
    0 < -LinearMap.trace ℝ (lie)
      (pelAd d (differential d (tangentConjugate d (hodgeHom d L imaginaryUnit) k)) *
        pelAd d (differential d k)) := by
  rw [differential_cartan]
  exact cartan_killing_positive ha d L σ _ nz

end
end ACSP.Picard.Sim.PEL

