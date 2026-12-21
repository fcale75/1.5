import ACSP.GaloisSimple

/-! # Scalar extension of the similitude equation to a split field -/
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

def component (τ : T) : (R) →ₐ[K] K := AlgHom.liftEquiv ℚ K E K τ

def involution (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (K : Type)
    [Field K] [CharZero K] : K ⊗[ℚ] (QuadraticAlgebra F a 0) →ₐ[K] K ⊗[ℚ] (QuadraticAlgebra F a 0) :=
  Algebra.TensorProduct.map (AlgHom.id K K) starRingAut.toRatAlgEquiv.toAlgHom

theorem component_star (τ : T) (x : R) :
    component τ (involution a K x) = component (bar τ) x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul x y => rw [involution,Algebra.TensorProduct.map_tmul,component,
      AlgHom.liftEquiv_tmul,component,AlgHom.liftEquiv_tmul]; rfl

def formOver (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ) (K : Type)
    [Field K] [CharZero K] : Matrix (Fin 3) (Fin 3) (K ⊗[ℚ] (QuadraticAlgebra F a 0)) :=
  (Algebra.TensorProduct.includeRight : QuadraticAlgebra F a 0 →ₐ[ℚ] K ⊗[ℚ] (QuadraticAlgebra F a 0)).toRingHom.mapMatrix
    (diagonalForm a d)

theorem component_form (τ : T) :
    (component τ).toRingHom.mapMatrix (formOver a d K) = (gramAt d (below τ)).val := by
  apply Matrix.ext
  intro i j
  change component τ ((1:K) ⊗ₜ[ℚ] (diagonalForm a d i j)) = _
  rw [component,AlgHom.liftEquiv_tmul,one_smul]
  rfl

def matrices (count : Fintype.card (T) = Module.finrank ℚ E) : (M) ≃+* ((T) → Matrix (Fin 3) (Fin 3) K) :=
  let e := AlgEquiv.ofBijective (evaluation ℚ E K) (evaluation_bijective ℚ E K count)
  e.toRingEquiv.mapMatrix.trans Matrix.piRingEquiv

def allComponents (count : Fintype.card (T) = Module.finrank ℚ E) : (B) ≃* ((T) → (L)) :=
  (Units.mapEquiv (matrices count).toMulEquiv).trans MulEquiv.piUnits

theorem value (count : Fintype.card (T) = Module.finrank ℚ E) (X : B) (τ : T) :
    (allComponents count X τ).val = (component τ).toRingHom.mapMatrix X.val := rfl

def preserves (d : Fin 3 → Fˣ) (m : Kˣ) (X : B) : Prop :=
  X.valᵀ * formOver a d K * (involution a K).toRingHom.mapMatrix X.val =
    (m.val ⊗ₜ[ℚ] (1:E)) • formOver a d K

theorem equations (count : Fintype.card (T) = Module.finrank ℚ E) (m : Kˣ) (X : B) :
    preserves d m X ↔ eqn d (m,allComponents count X) := by
  rw [preserves,← (matrices count).injective.eq_iff,funext_iff]
  apply forall_congr'
  intro τ
  let f := (component τ).toRingHom
  have c : f.mapMatrix ((involution a K).toRingHom.mapMatrix X.val) =
      (component (bar τ)).toRingHom.mapMatrix X.val := by
    apply Matrix.ext
    intro i j
    exact component_star τ _
  have t : f.mapMatrix X.valᵀ = (f.mapMatrix X.val)ᵀ := rfl
  have sm : f.mapMatrix ((m.val ⊗ₜ[ℚ] (1:E)) • formOver a d K) =
      m.val • f.mapMatrix (formOver a d K) := by
    apply Matrix.ext
    intro i j
    change f ((m.val ⊗ₜ[ℚ] (1:E)) * formOver a d K i j) = m.val * f (formOver a d K i j)
    rw [map_mul]
    have h : f (m.val ⊗ₜ[ℚ] (1:E)) = m.val := by
      change component τ _ = _
      rw [component,AlgHom.liftEquiv_tmul,map_one,smul_eq_mul,mul_one]
    rw [h]
  change f.mapMatrix (X.valᵀ * formOver a d K * (involution a K).toRingHom.mapMatrix X.val) =
    f.mapMatrix ((m.val ⊗ₜ[ℚ] (1:E)) • formOver a d K) ↔
    (allComponents count X τ).valᵀ * (gramAt d (below τ)).val *
      (allComponents count X (bar τ)).val = m.val • (gramAt d (below τ)).val
  rw [map_mul,map_mul,c,t,sm,value,value]
  dsimp only [f]
  rw [component_form]

end
end ACSP.Picard.Sim.Geometric
