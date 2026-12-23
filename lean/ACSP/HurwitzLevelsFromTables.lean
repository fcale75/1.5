import ACSP.HurwitzExtensionBasis

/-!
# Dimensions at three and five from the even column comparisons

One finite action and its Frobenius conjugate suffice. The
linear multiplier theorem enters the invariant calculation
and, at five, the construction of the extension.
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


open LevelSpace Words Inflation groupCohomology
variable {N : Subgroup H} [N.Normal] (R : Reduction N G)
    [Finite G] [PerfectRing k 2] {t : k} {root : t^2+t+1 = 0}

theorem three_of_tables (C : CentralQuotient (ZMod 3) G) (D : Formulas (ZMod 3) k)
    (sign : SignSquare R C)
    (multiplier : Subsingleton (H2 (Rep.trivial k (GroupSp (Fin 3) (ZMod 3)) k)))
    (inj : InjectiveTwo (simpleAction C D) R.p)
    (coords : Coordinates C D (other D) (onLevel R k))
    (tables : Tables R C D t root) :
    finrank (ZMod 2) (H1 (Rep.trivial (ZMod 2) N (ZMod 2))) = 28 ∧
      finrank k (R.piece t) = 14 ∧ finrank k (R.piece (t^2)) = 14 := by
  obtain ⟨⟨cmp⟩,s₁,s₂⟩ := of_tables R C D (other D) (.inl (ZMod.card 3))
    (conjugate_other D) tables inj coords (no_characters R C sign multiplier)
  exact three R C D (other D) (opposite_three D (other D) (conjugate_other D)) cmp s₁ s₂

local notation "K" => ZMod 5

theorem five_of_tables (C : CentralQuotient K G) (D : Formulas K k)
    (sign : SignSquare R C)
    (multiplier : Subsingleton (H2 (Rep.trivial k (GroupSp (Fin 3) K) k)))
    (inj : InjectiveTwo (simpleAction C D) R.p)
    (coords : Coordinates C D (other D) (onLevel R k))
    (tables : Tables R C D t root)
    (a : k) (x : ℕ → Space K) (poly : a^4 = 1+a) (z : x 63 = 0)
    (cols : ProjectedColumns R C D root (bitsFive a x)) (row : RowFive R C D root a x) :
    finrank (ZMod 2) (H1 (Rep.trivial (ZMod 2) N (ZMod 2))) = 128 ∧
      finrank k (R.piece t) = 64 ∧ finrank k (R.piece (t^2)) = 64 := by
  obtain ⟨⟨cmp⟩,_,_⟩ := of_tables R C D (other D) (.inr (ZMod.card 5))
    (conjugate_other D) tables inj coords (no_characters R C sign multiplier)
  exact five_blocks R C D root (other D) cmp (vanishing_two multiplier) _
    (tested_blocks R C D root a x poly z cols row)


end
end ACSP.Hurwitz.FiniteModel
