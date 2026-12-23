import ACSP.KirillovFunctionalEquation

/-! # The exponent of the normalized Whittaker functional equation

The definition makes no reference to levels. The two zeta integrals
after normalization are Laurent polynomials and both attain one. -/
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

variable {M} {x y : Y} {l u : ℤ} {m : ℕ}

open Polynomial

def eulerFactor (τ : G →* Y ≃ₗ[ℂ] Y) (f : Y → ℤ → ℂ) (A : Polynomial ℂ) : Prop :=
  A.coeff 0 = 1 ∧
  (∀ x, radial τ x → (Function.support (normalized A (f x))).Finite) ∧
  ∃ x, radial τ x ∧ ∀ i : ℤ, normalized A (f x) i = if i = 0 then 1 else 0

def exponent (M : Model τ p) (a : ℕ) : Prop :=
  ∃ (A B : Polynomial ℂ) (c : ℂˣ), eulerFactor τ M.direct A ∧ eulerFactor τ M.dual B ∧
    ∀ x : Y, radial τ x → ∀ i : ℤ,
      normalized B (M.dual x) i = c.val * normalized A (M.direct x) (-(a:ℤ)-i)

theorem exponent.zeta (h : M.exponent m) : M.zeta m := by
  obtain ⟨A,B,c,⟨ua,_,hit⟩,⟨ub,_⟩,eq⟩ := h
  exact ⟨A,B,c,ua,ub,hit,eq⟩

theorem zeta.exponent (sm : Smooth τ) (h : M.zeta m) : M.exponent m := by
  obtain ⟨A,B,c,ua,ub,⟨y,r,test⟩,eq⟩ := h
  have finite (x : Y) (hx : radial τ x) :
      (Function.support (normalized A (M.direct x))).Finite ∧
      (Function.support (normalized B (M.dual x))).Finite := by
    obtain ⟨b,bd⟩ := M.direct_bound sm x
    obtain ⟨d,dd⟩ := M.dual_bound sm x
    have lo := (normalized_iff A (M.direct_bound sm x) b).mpr bd
    have hi := (normalized_iff B (M.dual_bound sm x) d).mpr dd
    constructor
    · refine (Set.finite_Icc b (-(m:ℤ)-d)).subset ?_
      intro i ne
      refine ⟨le_of_not_gt fun lt => ne (lo _ lt),le_of_not_gt fun gt => ?_⟩
      have z := hi (- (m:ℤ)-i) (by omega)
      rw [eq _ hx,show -(m:ℤ)-(-(m:ℤ)-i) = i by omega] at z
      exact ne ((mul_eq_zero.mp z).resolve_left c.ne_zero)
    refine (Set.finite_Icc d (-(m:ℤ)-b)).subset ?_
    intro i ne
    refine ⟨le_of_not_gt fun lt => ne (hi _ lt),le_of_not_gt fun gt => ?_⟩
    apply ne
    rw [eq _ hx,lo _ (by omega),mul_zero]
  refine ⟨A,B,c,⟨ua,fun x hx => (finite x hx).1,y,r,test⟩,
    ⟨ub,fun x hx => (finite x hx).2,0+c.val⁻¹ • move τ p (-(m:ℤ)) y,?_,?_⟩,eq⟩
  · intro u hu
    rw [map_add,map_zero,map_smul,move_radial r (-(m:ℤ)) u hu]
  intro i
  rw [normalized_step ub (M.dual_step 0 y c.val⁻¹ (-(m:ℤ))),eq y r,test]
  have z : normalized B (M.dual 0) i = 0 := by simp [normalized,dual]
  rw [z,zero_add,inv_mul_cancel_left₀ c.ne_zero]
  simp only [show -(m:ℤ)-(i+ -m) = 0 ↔ i = 0 by omega]

end Model
end
end ACSP.ClassSet.Kirillov
