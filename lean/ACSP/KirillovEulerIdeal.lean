import ACSP.KirillovCompactTests
import ACSP.KirillovEulerCoefficients

/-! # Translating a vector by the diagonal multiplies its integral by a monomial -/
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

def realizes (A R : Polynomial ℂ) : Prop :=
  ∃ y : Y, radial τ y ∧ ∀ i, normalized A (M.direct y) i = coeffAt R i

theorem radial_translate {x : Y} (h : radial τ x) (a : ℂ) (n : ℤ) :
    radial τ (a • τ (torus (p^n) 1) x) := by
  intro u hu
  have e : torus u 1 * torus (p^n) 1 = torus (p^n) 1 * torus u 1 := by
    rw [torus_mul,torus_mul,mul_comm u]
  rw [map_smul,← LinearEquiv.mul_apply,← map_mul,e,map_mul,LinearEquiv.mul_apply,h u hu]

theorem translate_coeff (A : Polynomial ℂ) (x : Y) (a : ℂ) (n i : ℤ) :
    normalized A (M.direct (a • τ (torus (p^n) 1) x)) i =
      a * normalized A (M.direct x) (i+n) := by
  have eq (j : ℤ) : M.direct (a • τ (torus (p^n) 1) x) j = a * M.direct x (j+n) := by
    rw [direct,direct,map_smul,Pi.smul_apply,smul_eq_mul,M.diag,zpow_add]
  rw [normalized,normalized,eq,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [eq,show i-(j:ℤ)-1+n = i+n-j-1 by omega,mul_left_comm]

variable {M} {A R T : Polynomial ℂ}

theorem realizes.add (r : M.realizes A R) (t : M.realizes A T) : M.realizes A (R+T) := by
  obtain ⟨x,hx,ex⟩ := r
  obtain ⟨y,hy,ey⟩ := t
  refine ⟨x+y,fun u hu => by rw [map_add,hx u hu,hy u hu],fun i => ?_⟩
  have add (j : ℤ) : M.direct (x+y) j = M.direct x j + M.direct y j := by
    simp [direct]
  rw [coeffAt_add,← ex,← ey]
  simp only [normalized,add,mul_add,Finset.sum_add_distrib]
  abel

theorem realizes.mul (r : M.realizes A R) (P₁ : Polynomial ℂ) :
    M.realizes A (P₁ * R) := by
  induction P₁ using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [add_mul]
    exact hf.add hg
  | monomial n a =>
    obtain ⟨x,hx,ex⟩ := r
    refine ⟨_,radial_translate (p := p) hx a (-(n:ℤ)),fun i => ?_⟩
    rw [translate_coeff,ex,coeffAt_mul,sub_eq_add_neg]

end Model
end
end ACSP.ClassSet.Kirillov
