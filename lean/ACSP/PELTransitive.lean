import ACSP.PELRealIsometries
import ACSP.WittOrbit

/-! # Transitivity under the real isometry group of the PEL datum -/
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
open QuasiSplit
variable [DecidableEq J] (s : J)
    (definite : ∀ j, j ≠ s → ∀ i, 0 < real b j (Units.val (d i)))
    {R : GL (Fin 3) ℂ}
    (basis : pullForm R (witt (1:ℂ)) = (φ s).mapMatrix (diagonalForm a d))
local notation "r" => toVariable d b φ ha ext pos s definite basis

def Conjugates (L M : RealStructures a d) (g : groupOver ℝ a d) : Prop :=
  ∀ x, M.val ((pelAction ℝ a d g).2 x) = (pelAction ℝ a d g).2 (L.val x)

include ha ext pos definite basis in
theorem conjugate_with_places (L M : RealStructures a d) :
    ∃ g : groupOver ℝ a d, (pelAction ℝ a d g).1 = 1 ∧ Conjugates d L M g := by
  obtain ⟨A,iso,conjA⟩ := structures_conjugate (r L) (r M)
  let D := onColumns R
  let f := fun j => if j = s then D.trans (A.trans D.symm) else LinearEquiv.refl ℂ V
  have eq (x : V) : D (f s x) = A (D x) := by simp [f]
  have iso' (j : J) (x y : V) : herm (C j) (f j x) (f j y) = herm (C j) x y := by
    by_cases h : j = s
    · subst j
      rw [← witt_at d b φ ext s basis,← witt_at d b φ ext s basis]
      exact (congrArg₂ pair (eq x) (eq y)).trans (iso _ _)
    simp [f,h]
  obtain ⟨g,hg,atg⟩ := lift_isometries ha d b φ ext pos f iso'
  refine ⟨g,hg,?_⟩
  intro x
  apply (e).injective
  funext j
  by_cases h : j = s
  · subst j
    apply D.injective
    have formula (P : RealStructures a d) (y : T) :
        (r P).val (D (e y s)) = D (e (P.val y) s) :=
      variable_formula ha d b φ ext pos s definite basis P y
    rw [← formula,atg,atg,eq,eq,conjA,formula]
  rw [definite_formula ha d b φ ext pos s definite M _ h,atg,atg,
    definite_formula ha d b φ ext pos s definite L _ h,map_smul]

end
end ACSP.Picard.Sim.PEL

