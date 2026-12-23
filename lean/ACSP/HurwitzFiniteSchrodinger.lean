import ACSP.HurwitzThreeFromFirst

/-! # Schrödinger operators on the finite space

In the paired coordinates the momentum comes first. An upper
shear therefore adds Bv to u, leaving the translation v fixed.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F


local notation "W₃" => Vec (Fin 3) F
variable (D : Formulas F k)

def phaseAt (u v x : Space F) := u ⬝ᵥ x - (u ⬝ᵥ v)/2

def translateBy (w : W₃) (f : Functions F k) (x : Space F) : k :=
  let u := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  (D.ψ (phaseAt u v x) : k) * f (x-v)

theorem translate_pair (u v : Space F) (f : Functions F k) (x : Space F) :
    translateBy D (Sum.elim u v) f x = (D.ψ (phaseAt u v x) : k) * f (x-v) := rfl

def intertwinesAt (g : J₃) : Prop :=
  ∀ w : W₃, ∀ f : Functions F k, D.Ω g (translateBy D w f) = translateBy D (act g w) (D.Ω g f)

omit [Fintype F] in
theorem phase_shear (two : (2 : F) ≠ 0) (B : M₃) (h : B.IsSymm) (u v x : Space F) :
    quadratic B x + phaseAt u v x = phaseAt (u+B *ᵥ v) v x + quadratic B (x-v) := by
  have sym : v ⬝ᵥ B *ᵥ x = x ⬝ᵥ B *ᵥ v := by
    rw [dotProduct_mulVec,← mulVec_transpose,h.eq,dotProduct_comm]
  simp only [quadratic,phaseAt,mulVec_sub,sub_dotProduct,dotProduct_sub,add_dotProduct,
    dotProduct_comm (B *ᵥ v),sym]
  field_simp
  ring

theorem shear_intertwines (two : (2 : F) ≠ 0) (B : M₃) (h : B.IsSymm) :
    intertwinesAt D (upper B h) := by
  intro w f
  have pair : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext (i|i) <;> rfl
  rw [pair,upper_act]
  funext x
  rw [D.shear,translate_pair,translate_pair,D.shear,← mul_assoc,← mul_assoc,← Units.val_mul,
    ← Units.val_mul,← D.add,← D.add,phase_shear two B h]

end
end ACSP.Hurwitz.FiniteModel
