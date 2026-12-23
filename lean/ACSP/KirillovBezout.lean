import ACSP.KirillovEulerIdeal
import ACSP.WhittakerLevels

/-! # Attainment of the Euler factor using only two compact tests

Multiplying the first test integral by the direct inverse Euler
polynomial gives A. The functional equation and the other compact
test give the reverse of B after a shift and rescaling. -/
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

open Polynomial

/-- The functional equation with the two Euler factors in lowest terms. -/
def equation (a : ℕ) : Prop :=
  ∃ (A B : Polynomial ℂ) (c : ℂˣ),
    A.coeff 0 = 1 ∧ B.coeff 0 = 1 ∧ IsCoprime A B.reverse ∧
    ∀ y : Y, radial τ y → ∀ i : ℤ,
      normalized B (M.dual y) i = c.val * normalized A (M.direct y) (-(a:ℤ)-i)

variable [IsUltrametricDist P] [ProperSpace P] [Nontrivial Y]

theorem realizes_direct (sm : Smooth τ) {A : Polynomial ℂ} (unit : A.coeff 0 = 1) :
    M.realizes A A := by
  obtain ⟨x,hx,test⟩ := M.direct_test sm
  exact ⟨x,hx,normalized_delta unit test⟩

theorem realizes_reverse (sm : Smooth τ) {A B : Polynomial ℂ} {c : ℂˣ} {a : ℕ}
    (unit : B.coeff 0 = 1)
    (eq : ∀ y : Y, radial τ y → ∀ i : ℤ,
      normalized B (M.dual y) i = c.val * normalized A (M.direct y) (-(a:ℤ)-i)) :
    M.realizes A B.reverse := by
  obtain ⟨y,hy,test⟩ := M.dual_test sm
  let n := -(a:ℤ)-B.natDegree
  refine ⟨_,radial_translate (p := p) hy c.val n,fun i => ?_⟩
  rw [translate_coeff,coeffAt_reverse,← normalized_delta unit test,eq y hy,
    show -(a:ℤ)-(B.natDegree-i) = i+n by unfold n; omega]

theorem bezout (sm : Smooth τ) {a : ℕ} (h : M.equation a) : M.zeta a := by
  obtain ⟨A,B,c,ua,ub,⟨s,t,e⟩,eq⟩ := h
  have one := ((M.realizes_direct sm ua).mul s).add ((M.realizes_reverse sm ub eq).mul t)
  rw [e] at one
  obtain ⟨x,hx,test⟩ := one
  exact ⟨A,B,c,ua,ub,⟨x,hx,fun i => (test i).trans (coeffAt_one i)⟩,eq⟩

theorem conductor (sm : Smooth τ) {a : ℕ} (h : M.equation a) :
    newvectorConductor τ a := M.newvector sm (M.bezout sm h)

end Model
end
end ACSP.ClassSet.Kirillov
