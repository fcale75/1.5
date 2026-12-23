import ACSP.HurwitzCanonicalDigit

/-! # The lower bounds from the two split reductions

These bounds use neither inflation in degree two nor any
comparison on the cohomology of the level subgroup.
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
open groupCohomology Inflation
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient F G) (D : Formulas F k)
local notation "hN" => finrank (ZMod 2) (H1 (Rep.trivial (ZMod 2) N (ZMod 2)))

theorem lower_of_tables [Finite G] (small : Fintype.card F = 3 ∨ Fintype.card F = 5)
    {t : k} {root : t^2+t+1 = 0} (tab : Tables R C D t root) :
    2 * finrank k (Y F k) ≤ hN := by
  have d := generated_of_plain R C D (other_table _ small tab.plain)
  obtain ⟨dim,test⟩ := first_table _ small _ tab.first
  exact R.even_lower t root (evenData C D d) dim (twisted_simple R C D t root test)
    (full C D)

theorem lower_three (C₃ : CentralQuotient (ZMod 3) G) (D₃ : Formulas (ZMod 3) k)
    (lift : ∀ w, R.p (PresentedGroup.of w) = C₃.π (split3 w)) :
    28 ≤ hN := by
  have : Finite G := Finite.of_surjective C₃.π C₃.onto
  have cols := verified_three R C₃ D₃ (third_root D₃) rfl split3 matches_split3 lift
  have h := lower_of_tables R C₃ D₃ (.inl (ZMod.card 3))
    (three_tables R C₃ D₃ (third_root D₃) cols)
  rw [rankThree C₃] at h
  exact h

theorem lower_five (C₅ : CentralQuotient (ZMod 5) G) (D₅ : Formulas (ZMod 5) k)
    (lift : ∀ w, R.p (PresentedGroup.of w) = C₅.π (split5 w)) :
    126 ≤ hN := by
  have : Finite G := Finite.of_surjective C₅.π C₅.onto
  obtain ⟨poly,psi⟩ := fifth_generator D₅
  have cols := verified_five R (fifth_twist D₅) C₅ D₅ _ poly rfl psi split5 matches_split5 lift
  have h := lower_of_tables R C₅ D₅ (.inr (ZMod.card 5))
    (five_tables R C₅ D₅ (fifth_twist D₅) _ poly rfl cols)
  rw [rankFive C₅] at h
  exact h

end
end ACSP.Hurwitz.FiniteModel
