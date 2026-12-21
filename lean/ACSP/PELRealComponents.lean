import ACSP.PELRealDomain

/-! # Transporting complex structures between the real tensor product and the complex places -/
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

include ha in
theorem split_structure (L : RealStructures a d) :
    PolarizesAll φ C U (fun x => e (L.val ((e).symm x))) := by
  obtain ⟨lin,comm,sq,pres,hp⟩ := L.property
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro x y
    rw [map_add,lin.map_add,map_add]
  · intro r x
    rw [map_smul,lin.map_smul,map_smul]
  · intro z x
    obtain ⟨v,rfl⟩ := (e).surjective x
    rw [← realCoordinates_act,LinearEquiv.symm_apply_apply,comm,realCoordinates_act,
      LinearEquiv.symm_apply_apply]
  · intro x
    rw [LinearEquiv.symm_apply_apply,sq,map_neg,LinearEquiv.apply_symm_apply]
  · intro x y
    rw [← realCoordinates_form ha d b φ ext pos,pres,realCoordinates_form ha d b φ ext pos,LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  intro x hx
  have h := hp ((e).symm x) ((map_ne_zero_iff _ (e).symm.injective).mpr hx)
  rw [realCoordinates_form ha d b φ ext pos,LinearEquiv.apply_symm_apply] at h
  exact h

def joinStructure (ha : ∀ ν : F →+* ℝ, ν a < 0)
    (ext : ∀ j, extendsReal (φ j) (real b j)) (pos : ∀ j, 0 < (φ j δ).im)
    (L : AllStructures φ C U) : RealStructures a d := by
  let p := realCoordinates b φ ext pos
  refine ⟨fun x => p.symm (L.val (p x)),⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro x y
    rw [map_add,L.property.linear.map_add,map_add]
  · intro r x
    rw [map_smul,L.property.linear.map_smul,map_smul]
  · intro z x
    apply p.injective
    simp only [p,LinearEquiv.apply_symm_apply,realCoordinates_act,L.property.commutes]
  · intro x
    dsimp only
    rw [p.apply_symm_apply,L.property.square,map_neg,p.symm_apply_apply]
  · intro x y
    rw [realCoordinates_form ha d b φ ext pos,realCoordinates_form ha d b φ ext pos]
    simp only [p,LinearEquiv.apply_symm_apply,L.property.preserves]
  intro x hx
  rw [realCoordinates_form ha d b φ ext pos]
  simp only [p,LinearEquiv.apply_symm_apply]
  exact L.property.positive _ ((map_ne_zero_iff _ p.injective).mpr hx)

def realComponents (ha : ∀ ν : F →+* ℝ, ν a < 0)
    (ext : ∀ j, extendsReal (φ j) (real b j)) (pos : ∀ j, 0 < (φ j δ).im) :
    RealStructures a d ≃ₜ AllStructures φ C U where
  toFun L := ⟨_,split_structure ha d b φ ext pos L⟩
  invFun := joinStructure d b φ ha ext pos
  left_inv L := Subtype.ext (funext fun x => by simp [joinStructure])
  right_inv L := Subtype.ext (funext fun x => by simp [joinStructure])
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    exact (continuous_realCoordinates b φ ext pos).comp
      ((continuous_apply ((realCoordinates b φ ext pos).symm x)).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    exact (continuous_realCoordinates_symm b φ ext pos).comp
      ((continuous_apply (realCoordinates b φ ext pos x)).comp continuous_subtype_val)

end
end ACSP.Picard.Sim.PEL
