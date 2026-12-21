import ACSP.SimilitudeScalarExtension

/-! # Similitudes over the scalar extension and Galois compatibility -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra
open scoped Matrix MatrixGroups
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "L" => GL (Fin 3) K
local notation "P" => ProjGenLinGroup (Fin 3) K
variable (d : Fin 3 → Fˣ)
open scoped TensorProduct
open Auxiliary NegativeLines
local notation "R" => K ⊗[ℚ] (QuadraticAlgebra F a 0)
local notation "M" => Matrix (Fin 3) (Fin 3) (R)
local notation "B" => GL (Fin 3) (R)
local notation "G" => (points a d K : Type)
local notation "C" => Fintype.card (T) = Module.finrank ℚ E

def extended (count : C) : Subgroup (Kˣ × (B)) :=
  (points a d K).comap ((MulEquiv.refl Kˣ).prodCongr (allComponents count)).toMonoidHom

theorem mem_extended (count : C) (x : Kˣ × (B)) :
    x ∈ extended d count ↔ preserves d x.1 x.2 :=
  (equations d count x.1 x.2).symm

def identify (count : C) : extended d count ≃* G where
  toFun x := ⟨(x.val.1,allComponents count x.val.2),x.property⟩
  invFun y := ⟨(y.val.1,(allComponents count).symm y.val.2),by
    change (y.val.1,allComponents count ((allComponents count).symm y.val.2)) ∈ points a d K
    rw [MulEquiv.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (Prod.ext rfl ((allComponents count).symm_apply_apply x.val.2))
  right_inv y := Subtype.ext (Prod.ext rfl ((allComponents count).apply_symm_apply y.val.2))
  map_mul' x y := Subtype.ext (Prod.ext rfl (map_mul (allComponents count) x.val.2 y.val.2))

def changeField (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (γ : Gal(K/ℚ)) :
    K ⊗[ℚ] (QuadraticAlgebra F a 0) →ₐ[ℚ] K ⊗[ℚ] (QuadraticAlgebra F a 0) :=
  Algebra.TensorProduct.map γ.toAlgHom (AlgHom.id ℚ _)

theorem evaluation_transport (γ : Gal(K/ℚ)) (τ : T) (x : R) :
    component τ (changeField a γ x) = γ (component (γ.symm.toAlgHom.comp τ) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul z x =>
    rw [changeField,Algebra.TensorProduct.map_tmul,component,AlgHom.liftEquiv_tmul,component,
      AlgHom.liftEquiv_tmul,smul_eq_mul,smul_eq_mul,map_mul]
    change γ z * τ x = γ z * γ (γ.symm (τ x))
    rw [AlgEquiv.apply_symm_apply]

theorem entry (count : C) (X : B) (τ : T) (i j : Fin 3) :
    (allComponents count X τ).val i j = component τ (X.val i j) := rfl

theorem mapped_entry {U V : Type} [CommRing U] [CommRing V] (f : U →+* V)
    (X : GL (Fin 3) U) (i j : Fin 3) :
    (GeneralLinearGroup.map f X).val i j = f (X.val i j) := rfl

theorem transport_snd (γ : Gal(K/ℚ)) (x : G) (τ : T) :
    (transport d γ x).val.2 τ =
      GeneralLinearGroup.map γ.toAlgHom.toRingHom (x.val.2 (γ.symm.toAlgHom.comp τ)) := rfl

theorem identify_snd (count : C) (x : extended d count) :
    (identify d count x).val.2 = allComponents count x.val.2 := rfl

theorem change_coordinates (count : C) (γ : Gal(K/ℚ)) (x : extended d count) (τ : T)
    (i j : Fin 3) :
    ((transport d γ (identify d count x)).val.2 τ).val i j =
      component τ (changeField a γ (x.val.2.val i j)) := by
  rw [transport_snd,identify_snd,mapped_entry,entry]
  exact (evaluation_transport γ τ (x.val.2.val i j)).symm

theorem change_multiplier (count : C) (γ : Gal(K/ℚ)) (x : extended d count) :
    (transport d γ (identify d count x)).val.1.val = γ x.val.1.val := rfl

end
end ACSP.Picard.Sim.Geometric
