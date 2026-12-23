import ACSP.KirillovSupport

/-! # K₁-invariance in terms of the two Kirillov functions -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

def radial (τ : G →* Y ≃ₗ[ℂ] Y) (y : Y) : Prop :=
  ∀ u : Pˣ, ‖u.val‖ = 1 → τ (torus u 1) y = y

def stabilizer (τ : G →* Y ≃ₗ[ℂ] Y) (y : Y) : Subgroup (G) where
  carrier := {g | τ g y = y}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh => by
    change τ (g*h) y = y
    rw [map_mul,LinearEquiv.mul_apply,show τ h y = y from hh]
    exact hg
  inv_mem' := fun {g} hg => by
    change τ g⁻¹ y = y
    apply (τ g).injective
    rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]
    exact (show τ g y = y from hg).symm

namespace Model
variable (M : Model τ p)

def direct (y : Y) (i : ℤ) : ℂ := M.f y (p^i)
def dual (y : Y) (i : ℤ) : ℂ := ((M.ω (p^i))⁻¹).val * M.f (τ (swap P) y) (p^i)

theorem direct_units {y : Y} (h : radial τ y) (i : ℤ) (u : Pˣ) (hu : ‖u.val‖ = 1) :
    M.f y (p^i*u) = M.direct y i := by
  rw [← M.diag,h u hu]
  rfl

theorem dual_units {y : Y} (h : radial τ y) (i : ℤ) (u : Pˣ) (hu : ‖u.val‖ = 1) :
    M.f (τ (swap P) y) (p^i*u) = (M.ω u).val * M.f (τ (swap P) y) (p^i) := by
  have e : torus u 1 * swap P = torus u u * swap P * torus u⁻¹ 1 := by
    apply Units.ext
    simp only [Units.val_mul,torus_val]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [swap,Matrix.mul_apply,Fin.sum_univ_two]
  rw [← M.diag,← LinearEquiv.mul_apply,← map_mul,e,map_mul,LinearEquiv.mul_apply,
    h u⁻¹ (by rw [Units.val_inv_eq_inv_val,norm_inv,hu,inv_one]),map_mul,LinearEquiv.mul_apply,
    M.center,map_smul,Pi.smul_apply,smul_eq_mul]

theorem direct_ne {y : Y} (h : radial τ y) (ne : y ≠ 0) :
    ∃ i, M.direct y i ≠ 0 := by
  by_contra! z
  apply ne
  apply M.inj
  rw [map_zero]
  ext t
  obtain ⟨i,u,hu,rfl⟩ := M.decompose t
  exact (M.direct_units h i u hu).trans (z i)

theorem lower_iff {y : Y} (h : radial τ y) (b : ℕ) :
    (∀ z, ‖z‖ ≤ ‖p.val‖^b → τ (lower z) y = y) ↔
      ∀ i : ℤ, i < -(b:ℤ) → M.dual y i = 0 := by
  have e (z : P) : τ (lower z) y = y ↔ τ (upper z) (τ (swap P) y) = τ (swap P) y := by
    rw [← (τ (swap P)).injective.eq_iff,← LinearEquiv.mul_apply,← map_mul,swap_lower,
      map_mul,LinearEquiv.mul_apply]
  simp only [e,M.upper_iff]
  constructor
  · intro van i hi
    have a := van i hi 1 (by simp)
    rw [mul_one] at a
    rw [dual,a,mul_zero]
  intro van i hi u hu
  have z := (mul_eq_zero.mp (van i hi)).resolve_left (Units.ne_zero _)
  rw [M.dual_units h i u hu,z,mul_zero]

variable [IsUltrametricDist P]

theorem level_iff (y : Y) (b : ℕ) :
    (∀ g, newLevel ‖p.val‖ b g → τ g y = y) ↔
    radial τ y ∧ (∀ i : ℤ, i < 0 → M.direct y i = 0) ∧
      (∀ i : ℤ, i < -(b:ℤ) → M.dual y i = 0) := by
  change (∀ g, newLevel ‖p.val‖ b g → g ∈ stabilizer τ y) ↔ _
  rw [newLevel_iff (norm_nonneg _) M.small.le]
  have upperEq := M.upper_iff y 0
  simp only [pow_zero,Nat.cast_zero,neg_zero] at upperEq
  constructor
  · rintro ⟨a,c,d⟩
    refine ⟨d,fun i hi => ?_,(M.lower_iff d b).mp c⟩
    simpa only [mul_one,direct] using upperEq.mp a i hi 1 (by simp)
  rintro ⟨d,a,c⟩
  refine ⟨upperEq.mpr ?_,(M.lower_iff d b).mpr c,d⟩
  intro i hi u hu
  exact (M.direct_units d i u hu).trans (a i hi)

end Model
end
end ACSP.ClassSet.Kirillov
