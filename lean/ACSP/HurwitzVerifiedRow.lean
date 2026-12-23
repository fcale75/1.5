import ACSP.HurwitzInverseColumn

/-!
# The extra row follows from the projected columns

Evaluation at the orbit representative gives the four bits
of the inverse column. Evaluation on the line reads the last
four bits of the proposed extension. These agree after the
fourth power and twist computed above.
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


open LevelSpace Words Presentation Machine
local notation "K" => ZMod 5
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient K G) (D : Formulas K k) {t : k} (root : t^2+t+1 = 0)

variable (a : k) (x : ℕ → Space K)

omit [CharP k 2] in
theorem line_column (h : Labels x) (g : Gen) (i : ℕ) :
    lineEntry (readColumn (bitsFive a x) g i) =
      readFour a (chunk (largeColumn g i) 63) := by
  unfold readColumn
  exact read_site a (bitsFive a x) lineEntry 256 63 (by decide)
    (line_bits a x h) (largeColumn g i)

omit [N.Normal] in
theorem verified_row (labels : Labels x) (poly : a^4 = 1+a) (tw : t = a^5)
    (cols : ProjectedColumns R C D root (bitsFive a x)) :
    RowFive R C D root a x := by
  intro i hi lo g
  have e : x (i/4) = x (i/4%63) := by
    by_cases small : i/4 < 63
    · rw [Nat.mod_eq_of_lt small]
    rw [show i/4 = 63 by omega,Nat.mod_self,labels.last,labels.zero]
  have m : character t root (PresentedGroup.of g) = a^5 := by
    change t^(cubic (PresentedGroup.of g)).toAdd.val = _
    rw [cubic_generator,show unit.toAdd.val = 1 from rfl,pow_one,tw]
  rw [line_column a x labels,high_value a poly g i hi lo,m,e,
    inverse_site R C D root a x labels cols g _ (by omega)]


end
end ACSP.Hurwitz.FiniteModel
