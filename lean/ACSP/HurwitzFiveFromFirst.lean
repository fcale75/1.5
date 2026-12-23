import ACSP.HurwitzTablesAtSites

/-! # Level five from two generator matrices on the even functions -/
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


omit [N.Normal] in
theorem five_tables (a : k) (poly : a^4 = 1+a) (tw : t = a^5)
    (cols : ProjectedColumns R C D root (bitsFive a atFive)) : Tables R C D t root :=
  tables_at_sites R C D root (ZMod.card 5) (.inr rfl) (n := 63) rfl (by decide)
    (rankFive C) a poly tw atFive five_labels.zero (fun i => projectEven (bitsFive a atFive i))
    (projected_site a atFive five_labels) cols

open groupCohomology Inflation

theorem five_from_first [Finite G] [PerfectRing k 2]
    (sign : SignSquare R C)
    (multiplier : Subsingleton (H2 (Rep.trivial k (GroupSp (Fin 3) K) k)))
    (inj : InjectiveTwo (simpleAction C D) R.p)
    (coords : Coordinates C D (other D) (onLevel R k))
    (a : k) (poly : a^4 = 1+a) (tw : t = a^5)
    (cols : ProjectedColumns R C D root (bitsFive a atFive)) :
    finrank (ZMod 2) (H1 (Rep.trivial (ZMod 2) N (ZMod 2))) = 128 ∧
      finrank k (R.piece t) = 64 ∧ finrank k (R.piece (t^2)) = 64 :=
  five_from_even R C D root sign multiplier inj coords (five_tables R C D root a poly tw cols)
    a poly tw cols

end
end ACSP.Hurwitz.FiniteModel
