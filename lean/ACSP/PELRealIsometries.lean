import ACSP.PELGlobalDomain

/-! # Lifting isometries of the complex summands to real points -/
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

def liftPlaces
    (f : J → V ≃ₗ[ℂ] V) : (T) ≃ₗ[ℝ] (T) :=
  (e).trans (((LinearEquiv.piCongrRight f).restrictScalars ℝ).trans (e).symm)

theorem liftPlaces_apply (f : J → V ≃ₗ[ℂ] V) (x : T) (j : J) :
    e (liftPlaces b φ ext pos f x) j = f j (e x j) := by
  rw [liftPlaces,LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

include ha ext pos in
theorem lift_isometries (f : J → V ≃ₗ[ℂ] V)
    (h : ∀ j x y, herm (C j) (f j x) (f j y) = herm (C j) x y) :
    ∃ g : groupOver ℝ a d, (pelAction ℝ a d g).1 = 1 ∧
      ∀ x j, e ((pelAction ℝ a d g).2 x) j = f j (e x j) := by
  let A := liftPlaces b φ ext pos f
  have mem : (1,A) ∈ Set.range (pelAction ℝ a d) := by
    rw [pelAction_range]
    constructor
    · intro z x
      change A (act z x) = act z (A x)
      apply (e).injective
      funext j
      simp only [A,liftPlaces_apply,realCoordinates_act,scalePlaces,map_smul]
    intro x y
    rw [Units.val_one,one_mul,realCoordinates_form ha d b φ ext pos,
      realCoordinates_form ha d b φ ext pos,sum_places _ (root_pure ha φ),
      sum_places _ (root_pure ha φ)]
    exact Finset.sum_congr rfl fun j _ => by simp only [A,liftPlaces_apply,h]
  obtain ⟨g,hg⟩ := mem
  refine ⟨g,congrArg Prod.fst hg,?_⟩
  rw [hg]
  exact liftPlaces_apply b φ ext pos f

end
end ACSP.Picard.Sim.PEL

