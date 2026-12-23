import ACSP.HurwitzThreeSites

/-! # Level three from two generator matrices on the even functions -/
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
local notation "K" => ZMod 3
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    (C : CentralQuotient K G) (D : Formulas K k) {t : k} (root : t^2+t+1 = 0)


def ThreeColumns : Prop :=
  ColumnIdentity (R.coefficients (evenAction C D) (character t root))
    (bitsThree t) 28 (Formula.column 3)

omit [N.Normal] in
theorem three_tables (cols : ThreeColumns R C D root) : Tables R C D t root := by
  have poly : t^2 = 1+t := by
    have h : t^2 + (1+t) = 0 := by rw [add_comm 1,← add_assoc,root]
    exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero (1+t)).symm)
  exact tables_at_sites R C D root (ZMod.card 3) (.inl rfl) (n := 14) rfl (by decide)
    (rankThree C) t poly (pow_one t).symm atThree atThree_zero (bitsThree t)
    (orbit_sites t atThree 14 2 three_labels) cols

open groupCohomology Inflation

theorem three_from_first [Finite G] [PerfectRing k 2]
    (sign : SignSquare R C)
    (multiplier : Subsingleton (H2 (Rep.trivial k (GroupSp (Fin 3) K) k)))
    (inj : InjectiveTwo (simpleAction C D) R.p)
    (coords : Coordinates C D (other D) (onLevel R k))
    (cols : ThreeColumns R C D root) :
    finrank (ZMod 2) (H1 (Rep.trivial (ZMod 2) N (ZMod 2))) = 28 ∧
      finrank k (R.piece t) = 14 ∧ finrank k (R.piece (t^2)) = 14 :=
  three_of_tables R C D sign multiplier inj coords (three_tables R C D root cols)

end
end ACSP.Hurwitz.FiniteModel
