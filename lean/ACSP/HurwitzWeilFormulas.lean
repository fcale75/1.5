import ACSP.HurwitzFourierGenerators
import ACSP.HurwitzLevels

/-!
# The finite Weil operators on the linear group

The sign convention for exchange is the negative Fourier kernel.
The opposite exchange has the positive kernel in the manuscript.
Only even functions are later passed to the projective quotient.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

def quadratic (B : M₃) (x : Space F) := (x ⬝ᵥ B *ᵥ x) / 2

omit [Fintype F] in
theorem quadratic_scale (c : F) (B : M₃) (x : Space F) :
    quadratic B (c • x) = c^2 * quadratic B x := by
  rw [quadratic,quadratic,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  ring

structure Formulas (F k : Type) [Field F] [Fintype F] [Field k] where
  ψ : F → kˣ
  add : ∀ a b, ψ (a+b) = ψ a * ψ b
  nt : ∃ a, ψ a ≠ 1
  Ω : GroupSp (Fin 3) F →* Functions F k ≃ₗ[k] Functions F k
  shear : ∀ (B : Matrix (Fin 3) (Fin 3) F) (h : B.IsSymm) (u : Functions F k) (x : Space F),
    Ω (upper B h) u x = (ψ (quadratic B x) : k) * u x
  fourier : ∀ i u, Ω (exchange F i) u = partialFourier ψ i u

namespace Formulas
variable (D : Formulas F k)

theorem at_zero : D.ψ 0 = 1 := mul_left_cancel (a := D.ψ 0)
  (by rw [← D.add,zero_add,mul_one])

theorem fixes_mass (B : M₃) (h : B.IsSymm) :
    D.Ω (upper B h) (delta F k) = delta F k := by
  funext x
  rw [D.shear]
  by_cases e : x = 0
  · rw [e]
    simp [quadratic,D.at_zero]
  simp [delta,e]

variable [CharP k 2] (odd : Odd (Fintype.card F)) (two : (2 : F) ≠ 0)

include odd in
theorem sign (u : Functions F k) (x : Space F) : D.Ω negation u x = u (-x) :=
  center_action D.add D.nt odd D.fourier u x

include odd in
theorem norm (g : J₃) (u : Functions F k) :
    symmetrize F k (D.Ω g u) = D.Ω g (symmetrize F k u) :=
  commute_norm (D.sign odd) g u

include odd two in
theorem mass_difference (g : J₃) : D.Ω g (delta F k) - delta F k ∈ S F k :=
  delta_difference (D.sign odd) two D.fixes_mass g

include odd two in
theorem origin (g : J₃) (u : Functions F k) (hu : symmetrize F k u = 0) :
    D.Ω g u 0 = u 0 := by
  have a : D.Ω g (delta F k) 0 - delta F k 0 = 0 := (D.mass_difference odd two g).1
  rw [scale_origin (D.sign odd) two g u hu,sub_eq_zero.mp a,delta_zero,mul_one]

end Formulas

end
end ACSP.Hurwitz.FiniteModel
