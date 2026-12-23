import ACSP.HurwitzSplitLower

/-! # Sharp dimensions from the arithmetic and cohomological inputs

The multiplier suffices for the improved lower bound at five.
For equality at both primes we also use inflation for the simple
module and the coordinate maps on the level subgroup.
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

local notation "K₅" => ZMod 5
local notation "K₃" => ZMod 3

theorem stronger_five [PerfectRing k 2] (C₅ : CentralQuotient K₅ G) (D₅ : Formulas K₅ k)
    (lift : ∀ w, R.p (PresentedGroup.of w) = C₅.π (split5 w))
    (multiplier : Subsingleton (H2 (Rep.trivial k (GroupSp (Fin 3) K₅) k))) :
    128 ≤ hN := by
  have : Finite G := Finite.of_surjective C₅.π C₅.onto
  obtain ⟨poly,psi⟩ := fifth_generator D₅
  have root := fifth_twist D₅
  have cols := verified_five R root C₅ D₅ _ poly rfl psi split5 matches_split5 lift
  have row := verified_row R C₅ D₅ root _ atFive five_labels poly rfl cols
  have blocks := tested_blocks R C₅ D₅ root _ atFive poly five_labels.last cols row
  obtain ⟨L,central⟩ := lifts_five C₅ D₅ (vanishing_two multiplier)
  exact R.extension_lower _ root (extraAction C₅ D₅ L central) _
    (columns R C₅ D₅ root L central _ blocks) (topMap K₅ k) (top_fixed C₅ D₅ L central)
    blocks.unit (fun i hi => blocks.away i (by omega)) extra_size (extra_full C₅ D₅ L central)

variable [PerfectRing k 2]

theorem dimensions_three (C₃ : CentralQuotient K₃ G) (D₃ : Formulas K₃ k)
    (lift : ∀ w, R.p (PresentedGroup.of w) = C₃.π (split3 w))
    (multiplier : Subsingleton (H2 (Rep.trivial k (GroupSp (Fin 3) K₃) k)))
    (inj : InjectiveTwo (simpleAction C₃ D₃) R.p)
    (coords : Coordinates C₃ D₃ (other D₃) (onLevel R k)) :
    hN = 28 ∧ finrank k (R.piece (D₃.ψ 1 : k)) = 14 ∧
      finrank k (R.piece ((D₃.ψ 1 : k)^2)) = 14 := by
  have : Finite G := Finite.of_surjective C₃.π C₃.onto
  exact three_from_first R C₃ D₃ (third_root D₃) (sign_of_exchange R C₃ split3 exchange3 lift)
    multiplier inj coords (verified_three R C₃ D₃ (third_root D₃) rfl split3 matches_split3 lift)

theorem dimensions_five (C₅ : CentralQuotient K₅ G) (D₅ : Formulas K₅ k)
    (lift : ∀ w, R.p (PresentedGroup.of w) = C₅.π (split5 w))
    (multiplier : Subsingleton (H2 (Rep.trivial k (GroupSp (Fin 3) K₅) k)))
    (inj : InjectiveTwo (simpleAction C₅ D₅) R.p)
    (coords : Coordinates C₅ D₅ (other D₅) (onLevel R k)) :
    hN = 128 ∧ finrank k (R.piece (fifth_digit D₅^5)) = 64 ∧
      finrank k (R.piece ((fifth_digit D₅^5)^2)) = 64 := by
  have : Finite G := Finite.of_surjective C₅.π C₅.onto
  obtain ⟨poly,psi⟩ := fifth_generator D₅
  exact five_from_first R C₅ D₅ (fifth_twist D₅) (sign_of_exchange R C₅ split5 exchange5 lift)
    multiplier inj coords _ poly rfl
    (verified_five R (fifth_twist D₅) C₅ D₅ _ poly rfl psi split5 matches_split5 lift)

end
end ACSP.Hurwitz.FiniteModel
