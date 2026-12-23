import ACSP.HurwitzVerticalShear

/-! # Direct joint surjectivity at the two primes

The proof uses the six conjugating words and one determinant-one
translation. It does not require the horoball cover.
-/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)
open Module groupCohomology FiniteModel LevelSpace
variable {G : Type} [Group G]
open Sp

variable (C₃ : CentralQuotient (ZMod 3) G) (C₅ : CentralQuotient (ZMod 5) G)

abbrev projective3 := residue3.onProjective split3 reduce_three C₃
abbrev projective5 := residue5.onProjective split5 reduce_five C₅
abbrev words3 := residue3.onWords split3 reduce_three C₃
abbrev words5 := residue5.onWords split5 reduce_five C₅

abbrev level3 := (cubic.prod (words3 C₃)).ker
abbrev level5 := (cubic.prod (words5 C₅)).ker

include z root in
theorem joint_three : Function.Surjective (cubic.prod (words3 C₃)) := by
  refine joint_generation _ C₃ split3
    (residue3.on_words_generator split3 reduce_three C₃) exchange3 ?_ reach3
  change initialShear (ZMod 3) ∈ _
  rw [← vertical3_image]
  exact in_kernel_image z root _ _ _ C₃ (u := i+j+k+k) rfl

include z root in
theorem joint_five : Function.Surjective (cubic.prod (words5 C₅)) := by
  refine joint_generation _ C₅ split5
    (residue5.on_words_generator split5 reduce_five C₅) exchange5 ?_ reach5
  change initialShear (ZMod 5) ∈ _
  rw [← vertical5_image]
  exact in_kernel_image z root _ _ _ C₅ (u := i+i+k) rfl

def reduction3 : Reduction (level3 C₃) G := ⟨words3 C₃,joint_three z root C₃,rfl⟩
def reduction5 : Reduction (level5 C₅) G := ⟨words5 C₅,joint_five z root C₅,rfl⟩

theorem reduction3_on (w : Gen) :
    (reduction3 z root C₃).p (PresentedGroup.of w) = C₃.π (split3 w) :=
  residue3.on_words_generator split3 reduce_three C₃ w

theorem reduction5_on (w : Gen) :
    (reduction5 z root C₅).p (PresentedGroup.of w) = C₅.π (split5 w) :=
  residue5.on_words_generator split5 reduce_five C₅ w

end
end ACSP.Hurwitz.Arithmetic
