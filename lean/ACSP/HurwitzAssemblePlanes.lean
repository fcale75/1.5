import ACSP.HurwitzIndexParity

/-! # All plane hypotheses from the order formula and the outer lifts -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F
local notation "Triple" => L × L × L
open ProductCohomology Inflation
open scoped Matrix

variable [Fintype F] [CharP k 2] (D : Formulas F k)
    (two : (2:F) ≠ 0) (odd : Odd (Fintype.card F))
    {P : Type} [Group P] (q : P →* (SpecialLinearGroup (Fin 2) F ×
      SpecialLinearGroup (Fin 2) F × SpecialLinearGroup (Fin 2) F))
    (z : P) (image : q z = firstSign * lastSign) (central : ∀ g, z*g = g*z)
    (lift : ∀ a, ∃ u, q u = (a,1,1))

def planes (count : OrderFormula F) : Planes D.Ω L L L L L P where
  ι := inclusion
  inj := inclusion_injective
  first := by
    change Plane (D.Ω.comp (inclusion.comp left)) 0
    rw [left_eq]
    exact plane D two 0
  second := by
    change Plane (D.Ω.comp ((inclusion.comp right).comp left)) 1
    rw [middle_eq]
    exact plane D two 1
  third := by
    change Plane (D.Ω.comp ((inclusion.comp right).comp right)) 2
    rw [right_eq]
    exact plane D two 2
  no := triple_no two
  z₁ := firstSign
  z₂ := lastSign
  swap := swap D odd two
  outer := outer D two odd q z image central lift
  axis := axisTest D odd two
  U := enlarged
  cover := cover
  odd := odd_index odd count
  norm := D.norm odd
  origin := D.origin odd two

open Sp.Parameter
variable {G X : Type} [Group G] [Group X]

include image central lift in
theorem inflation_lifts (C : CentralQuotient F G) (count : OrderFormula F)
    (p : X →* G) (j : P →* X) (comm : ∀ u, p (j u) = C.π (inclusion (q u))) :
    InjectiveTwo (simpleAction C D) p := by
  let T := planes D C.two C.odd q z image central lift count
  apply inflation_two T _ C.π C.onto (simple_apply C D) C.two _ p j comm
  intro a ha g
  rcases (C.ker a).mp ha with rfl|rfl
  · rw [one_mul,mul_one]
  exact (negation_central g).symm

end
end ACSP.Hurwitz.FiniteModel.Blocks
