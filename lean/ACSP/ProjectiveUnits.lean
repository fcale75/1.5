import ACSP.SplitSurfaceGroup

/-! # Conjugation on the matrix units detects projective classes -/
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
local notation "Q" => (G) ⧸ Subgroup.center (G)
local notation "π" => QuotientGroup.mk' (Subgroup.center (G))

abbrev Entry := (Fin 3 × Fin 3) × (Fin 3 × Fin 3)

def onUnits (X : L) (p : Entry) : K :=
  (X.val * single p.1.1 p.1.2 (1:K) * (X⁻¹).val : Matrix (Fin 3) (Fin 3) K) p.2.1 p.2.2

omit [CharZero K] in
theorem same_action (X Y : L) :
    (∀ p, onUnits X p = onUnits Y p) ↔ X⁻¹ * Y ∈ Subgroup.center (L) := by
  rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar,
    Matrix.mem_range_scalar_iff_commute_single',Units.val_mul]
  constructor
  · intro h i j
    have eq : X.val * single i j 1 * (X⁻¹).val = Y.val * single i j 1 * (Y⁻¹).val :=
      Matrix.ext fun l m => h ((i,j),(l,m))
    have e := congrArg (fun Z => (X⁻¹).val * Z * Y.val) eq
    rw [← mul_assoc,← mul_assoc,Units.inv_mul,one_mul,mul_assoc,
      mul_assoc (X⁻¹).val,mul_assoc (Y.val * _),Units.inv_mul,mul_one,← mul_assoc (X⁻¹).val] at e
    exact e
  rintro h ⟨⟨i,j⟩,l,m⟩
  have e := congrArg (fun Z => X.val * Z * (Y⁻¹).val) (h i j).eq
  rw [← mul_assoc,← mul_assoc,mul_assoc _ Y.val,Units.mul_inv,mul_one,
    ← mul_assoc,← mul_assoc,Units.mul_inv,one_mul] at e
  exact congrArg (fun Z => Z l m) e

theorem onUnits_map (γ : Gal(K/ℚ)) (X : L) (p : Entry) :
    onUnits (GeneralLinearGroup.map γ.toAlgHom.toRingHom X) p = γ (onUnits X p) := by
  let f := γ.toAlgHom.toRingHom
  have eq : f.mapMatrix (single p.1.1 p.1.2 1) = single p.1.1 p.1.2 1 := by
    apply Matrix.ext
    intro i j
    change f (single p.1.1 p.1.2 1 i j) = _
    simp [Matrix.single_apply]
  unfold onUnits
  rw [← map_inv]
  change _ = f.mapMatrix (X.val * single p.1.1 p.1.2 (1:K) * (X⁻¹).val : Matrix (Fin 3) (Fin 3) K) p.2.1 p.2.2
  rw [map_mul,map_mul,eq]
  rfl

variable [IsAlgClosed K]

theorem quotient_iff (x y : G) :
    π x = π y ↔ ∀ τ p, onUnits (x.val.2 τ) p = onUnits (y.val.2 τ) p := by
  rw [show (π x = π y) ↔ x⁻¹ * y ∈ Subgroup.center (G) from QuotientGroup.eq]
  obtain ⟨s,hs⟩ := exists_section (a := a) (K := K)
  constructor
  · intro h τ
    classical
    let r := fun i => if i = below τ then τ else s i
    have hr : Section r := by
      intro i
      unfold r
      split
      · exact (by assumption : i = below τ).symm
      exact hs _
    apply (same_action _ _).mpr
    have e := (center_iff d r hr _).mp h (below τ)
    simpa [r] using e
  intro h
  rw [center_iff d s hs]
  intro i
  exact (same_action _ _).mp (h (s i))

end
end ACSP.Picard.Sim.Geometric
