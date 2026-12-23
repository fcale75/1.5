import ACSP.KirillovLaurent

/-! # The newvector theorem from the Whittaker functional equation

With X = q^(1/2-s), the normalized dual integral at X⁻¹ is
a constant times X^a times the normalized direct integral at X.
Thus the two lower bounds cut out degrees 0 through b-a. -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard

namespace Model
variable (M : Model τ p)

/-- The inverse Euler polynomials have constant coefficient one.
The first condition on the integrals says that L itself is attained.
The second records the functional equation coefficient by coefficient. -/
def zeta (a : ℕ) : Prop :=
  ∃ (A B : Polynomial ℂ) (c : ℂˣ),
    A.coeff 0 = 1 ∧ B.coeff 0 = 1 ∧
    (∃ y : Y, radial τ y ∧
      ∀ i : ℤ, normalized A (M.direct y) i = if i = 0 then 1 else 0) ∧
    ∀ y : Y, radial τ y → ∀ i : ℤ,
      normalized B (M.dual y) i = c.val * normalized A (M.direct y) (-(a:ℤ)-i)

variable [IsUltrametricDist P]

theorem interval (sm : Smooth τ) (A B : Polynomial ℂ) (c : ℂˣ) {a b : ℕ}
    {y : Y} (h : radial τ y)
    (eq : ∀ i : ℤ, normalized B (M.dual y) i =
      c.val * normalized A (M.direct y) (-(a:ℤ)-i)) :
    (∀ g, newLevel ‖p.val‖ b g → τ g y = y) ↔
    (∀ i : ℤ, i < 0 ∨ (b:ℤ)-a < i → normalized A (M.direct y) i = 0) := by
  rw [M.level_iff,and_iff_right h]
  change vanishesBelow (M.direct y) 0 ∧ vanishesBelow (M.dual y) (-(b:ℤ)) ↔ _
  rw [← normalized_iff A (M.direct_bound sm y),← normalized_iff B (M.dual_bound sm y)]
  constructor
  · rintro ⟨lo,hi⟩ i (l|u)
    · exact lo i l
    have z := hi (-(a:ℤ)-i) (by omega)
    rw [eq,show -(a:ℤ)-(-(a:ℤ)-i) = i by omega] at z
    exact (mul_eq_zero.mp z).resolve_left c.ne_zero
  intro vanish
  refine ⟨fun i hi => vanish i (Or.inl hi),fun i hi => ?_⟩
  rw [eq,vanish _ (Or.inr (by omega)),mul_zero]

theorem newvector (sm : Smooth τ) {a : ℕ} (law : M.zeta a) :
    newvectorConductor τ a := by
  obtain ⟨A,B,c,_,_,⟨y,rad,test⟩,eq⟩ := law
  refine ⟨p.val,norm_pos_iff.mpr p.ne_zero,M.small,M.greatest,?_,?_⟩
  · refine ⟨y,?_,(M.interval sm A B c rad (eq y rad)).mpr ?_⟩
    · intro z
      have atZero := test 0
      rw [z] at atZero
      simp [normalized,direct] at atZero
    intro i hi
    simp [test,show i ≠ 0 by omega]
  rintro b ⟨x,ne,fix⟩
  have r := ((M.level_iff x b).mp fix).1
  have bound := (M.interval sm A B c r (eq x r)).mp fix
  by_contra! lt
  obtain ⟨j,hj⟩ := M.direct_ne r ne
  apply hj
  exact ((normalized_iff A (M.direct_bound sm x) (j+1)).mp
    (fun i _ => bound i (by omega))) j (by omega)

end Model
end
end ACSP.ClassSet.Kirillov
