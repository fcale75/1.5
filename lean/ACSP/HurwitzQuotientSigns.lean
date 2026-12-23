import ACSP.HurwitzPrimeWeil

/-! # The quotient of the finite symplectic group by its two signs -/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]

variable (F)

def signGroup : Subgroup (GroupSp (Fin 3) F) where
  carrier := {g | g = 1 ∨ g = negation}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [negation_sq]
  inv_mem' := by
    rintro x (rfl | rfl)
    · exact Or.inl (inv_one)
    · exact Or.inr (inv_eq_of_mul_eq_one_right negation_sq)

instance sign_normal : (signGroup F).Normal where
  conj_mem := by
    intro x hx g
    change x = 1 ∨ x = negation at hx
    change g*x*g⁻¹ = 1 ∨ g*x*g⁻¹ = negation
    rcases hx with rfl | rfl
    · simp
    · rw [negation_central, mul_assoc, mul_inv_cancel, mul_one]
      exact Or.inr rfl

abbrev ProjectiveSp := GroupSp (Fin 3) F ⧸ signGroup F

def signedQuotient (two : (2:F) ≠ 0) (odd : Odd (Fintype.card F)) :
    CentralQuotient F (ProjectiveSp F) where
  two := two
  odd := odd
  π := QuotientGroup.mk' _
  onto := QuotientGroup.mk_surjective
  ker g := QuotientGroup.eq_one_iff g

def quotientThree : CentralQuotient (ZMod 3) (ProjectiveSp (ZMod 3)) :=
  signedQuotient _ (by decide) (by rw [ZMod.card]; exact ⟨1,rfl⟩)

def quotientFive : CentralQuotient (ZMod 5) (ProjectiveSp (ZMod 5)) :=
  signedQuotient _ (by decide) (by rw [ZMod.card]; exact ⟨2,rfl⟩)

end
end ACSP.Hurwitz.FiniteModel
