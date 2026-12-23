import ACSP.HurwitzSplitFive

/-! # The cusp rotation reverses the order of the coordinates

It exchanges position and momentum with a sign and reverses
the three entries in each half. Squaring gives minus one.
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F

open Sp.Parameter

variable {G : Type} [Group G] [CharP k 2]

open Words Presentation LevelSpace
open scoped commutatorElement
variable (F)

def reverseThree : M₃ := !![0,0,1; 0,1,0; 1,0,0]

omit [Fintype F] in
theorem reverse_squared : reverseThree F * reverseThree F = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reverseThree,Matrix.mul_apply,Fin.sum_univ_succ]

omit [Fintype F] in
theorem reverse_symmetric : (reverseThree F)ᵀ = reverseThree F := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def reversedExchange : J₃ :=
  ⟨fromBlocks 0 (-(reverseThree F)) (reverseThree F) 0,
    SymplecticGroup.fromBlocks_mem_iff.mpr (by simp [reverse_symmetric,reverse_squared])⟩

omit [Fintype F] in
theorem reversed_squared : reversedExchange F ^ 2 = negation := by
  apply Subtype.ext
  rw [sq,negation_val]
  change fromBlocks 0 (-(reverseThree F)) (reverseThree F) 0 *
    fromBlocks 0 (-(reverseThree F)) (reverseThree F) 0 = -1
  conv_rhs => rw [← fromBlocks_one (l := Fin 3) (m := Fin 3),Matrix.fromBlocks_neg]
  simp [fromBlocks_multiply,reverse_squared]

variable {F} {N : Subgroup H} [N.Normal] (R : Reduction N G) (C : CentralQuotient F G)

omit [N.Normal] in
theorem sign_of_exchange (s : Gen → J₃)
    (eq : s false ^ 4 * s true ^ 3 = reversedExchange F * (s true ^ 3 * s false ^ 4))
    (lift : ∀ w, R.p (PresentedGroup.of w) = C.π (s w)) : SignSquare R C := by
  refine ⟨reversedExchange F,?_,reversed_squared F⟩
  rw [rotation,inv_pow,inv_inv,map_commutatorElement,map_pow,map_pow,A,B,lift,lift,
    ← map_pow,← map_pow,← map_commutatorElement,commutatorElement_def,eq]
  simp [← mul_assoc]

end
end ACSP.Hurwitz.FiniteModel
