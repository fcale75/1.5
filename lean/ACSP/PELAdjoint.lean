import ACSP.AdjointSimple
import ACSP.PELSurface

/-! # First-order similitudes of the diagonal form in the surface argument -/
namespace ACSP.Picard.Sim.Infinitesimal
open Matrix Shear
open scoped Matrix
noncomputable section
variable {K : Type} [Field K] [CharZero K]
local notation "M" => Matrix (Fin 3) (Fin 3) K
variable [StarRing K] (H : GL (Fin 3) K) (h : H.valᴴ = H.val)
    (w : K) (hw : star w = -w) (nz : w ≠ 0)

omit [CharZero K] in
theorem conjugation (T : M) :
    (starRingEnd K).mapMatrix ((starRingEnd K).mapMatrix T) = T := by
  apply Matrix.ext
  intro i j
  exact star_star _

omit [CharZero K] in
include h in
theorem tangent_iff (symm : H.valᵀ = H.val) (X : M) :
    similitude H X ↔ ∃ c : ℚ, Xᵀ * H.val + H.val * (starRingEnd K).mapMatrix X =
      (c:K) • H.val := by
  let f : (M) →+* (M) := (starRingEnd K).mapMatrix
  have fix : f H.val = H.val := by
    change (H.valᴴ)ᵀ = H.val
    rw [h,symm]
  have tx : f Xᵀ = Xᴴ := rfl
  have inj : Function.Injective f := Function.LeftInverse.injective (g := f) (conjugation (K := K))
  unfold similitude
  apply exists_congr
  intro c
  have scalar : f ((c:K) • H.val) = (c:K) • H.val := by
    calc
      _ = star (c:K) • f H.val := by
        apply Matrix.ext
        intro i j
        exact star_smul (c:K) (H.val i j)
      _ = _ := by rw [star_ratCast,fix]
  rw [← inj.eq_iff (a := Xᵀ * H.val + H.val * (starRingEnd K).mapMatrix X)
    (b := (c:K) • H.val),map_add,map_mul,map_mul,tx,fix,scalar]
  rw [show f ((starRingEnd K).mapMatrix X) = X from conjugation X]

end
end ACSP.Picard.Sim.Infinitesimal

namespace ACSP.Picard.Sim.PEL
open Matrix NumberField Hermitian.QuaternionModel NegativeLines QuadraticAlgebra
open scoped Matrix ComplexConjugate
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)

open Infinitesimal

include ha in
theorem diagonal_simple (σ : F →+* ℝ) :
    SimpleAdjoint (GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) :=
  adjoint_simple _ (diagonal_hermitian ha d σ) δ root_star root_nonzero

include ha in
theorem diagonal_tangent (σ : F →+* ℝ) (X : Matrix (Fin 3) (Fin 3) E) :
    similitude (GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)) X ↔
    ∃ c : ℚ, Xᵀ * diagonalForm a d + diagonalForm a d * (starRingEnd E).mapMatrix X =
      (c:E) • diagonalForm a d := by
  apply tangent_iff _ (diagonal_hermitian ha d σ)
  change (diagonalForm a d)ᵀ = diagonalForm a d
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    rfl
  simp [diagonalForm,gramMatrix,h,Ne.symm h]

end
end ACSP.Picard.Sim.PEL
