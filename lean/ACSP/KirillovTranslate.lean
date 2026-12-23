import ACSP.KirillovEulerIdeal

/-! # The two lower support bounds move in opposite directions -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Topology Filter
namespace Model
variable (M : Model τ p)

def move (τ : G →* Y ≃ₗ[ℂ] Y) (p : Pˣ) (n : ℤ) (x : Y) : Y :=
  τ (torus (p^(-n)) 1) x

theorem move_ne {x : Y} (ne : x ≠ 0) (n : ℤ) : move τ p n x ≠ 0 :=
  (map_ne_zero_iff _ (τ _).injective).mpr ne

theorem move_radial {x : Y} (h : radial τ x) (n : ℤ) : radial τ (move τ p n x) := by
  simpa only [move,one_smul] using radial_translate (p := p) h 1 (-n)

theorem direct_move (x : Y) (n i : ℤ) :
    M.direct (move τ p n x) i = M.direct x (i-n) := by
  rw [direct,move,M.diag,direct,sub_eq_add_neg,zpow_add]

theorem dual_move (x : Y) (n i : ℤ) :
    M.dual (move τ p n x) i = M.dual x (i+n) := by
  have e (t : Pˣ) : swap P * torus t⁻¹ 1 = torus t⁻¹ t⁻¹ * torus t 1 * swap P := by
    apply Units.ext
    simp only [Units.val_mul,torus_val]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [swap,Matrix.mul_apply,Fin.sum_univ_two]
  rw [dual,move,zpow_neg,← LinearEquiv.mul_apply,← map_mul,e,mul_assoc,map_mul,
    LinearEquiv.mul_apply,M.center,map_mul,LinearEquiv.mul_apply,map_smul,Pi.smul_apply,
    smul_eq_mul,M.diag,dual,zpow_add,map_mul,map_inv,mul_inv,Units.val_mul,mul_assoc]

def bounds (x : Y) (l u : ℤ) : Prop :=
  radial τ x ∧ vanishesBelow (M.direct x) l ∧ vanishesBelow (M.dual x) (-u)

variable {M} {x y : Y} {l u : ℤ}

theorem bounds.translate (h : M.bounds x l u) (n : ℤ) :
    M.bounds (move τ p n x) (l+n) (u+n) := by
  refine ⟨move_radial h.1 n,fun i hi => ?_,fun i hi => ?_⟩
  · rw [direct_move,h.2.1 _ (by omega)]
  rw [dual_move,h.2.2 _ (by omega)]

theorem direct_sub (M : Model τ p) (x y : Y) (c : ℂ) (i : ℤ) :
    M.direct (x-c • y) i = M.direct x i - c * M.direct y i := by
  simp [direct]

theorem dual_sub (M : Model τ p) (x y : Y) (c : ℂ) (i : ℤ) :
    M.dual (x-c • y) i = M.dual x i - c * M.dual y i := by
  simp only [dual,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem bounds.sub (h : M.bounds x l u) (k : M.bounds y l u) (c : ℂ) :
    M.bounds (x-c • y) l u := by
  refine ⟨fun t ht => by rw [map_sub,map_smul,h.1 t ht,k.1 t ht],fun i hi => ?_,fun i hi => ?_⟩
  · rw [direct_sub,h.2.1 i hi,k.2.1 i hi,mul_zero,sub_zero]
  rw [dual_sub,h.2.2 i hi,k.2.2 i hi,mul_zero,sub_zero]

theorem bounds.weaken (h : M.bounds x l u) {l' u' : ℤ} (hl : l' ≤ l) (hu : u ≤ u') :
    M.bounds x l' u' :=
  ⟨h.1,fun i hi => h.2.1 i (by omega),fun i hi => h.2.2 i (by omega)⟩

end Model
end
end ACSP.ClassSet.Kirillov
