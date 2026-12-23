import ACSP.HurwitzExtraBlocks

/-!
# The lower bound at five without an assumed extension

Vanishing of the second cohomology of the linear symplectic group
produces the lift. Only the two known blocks of the matrices enter
the remaining column comparison.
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

open groupCohomology

theorem five_blocks [Finite G] [PerfectRing k 2] (E : Formulas K k)
    (A : Comparisons R C D E t root)
    (h : VanishingTwo (GroupSp (Fin 3) K) k)
    (b : ℕ → Extra K k) (blocks : Blocks R C D root b) :
    finrank (ZMod 2) (H1 (Rep.trivial (ZMod 2) N (ZMod 2))) = 128 ∧
      finrank k (R.piece t) = 64 ∧ finrank k (R.piece (t^2)) = 64 := by
  obtain ⟨L,central⟩ := lifts_five C D h
  exact five R C D E A (extraAction C D L central) b (columns R C D root L central b blocks)
    (topMap K k) (top_fixed C D L central) blocks.unit
    (fun i hi => blocks.away i (by omega)) extra_size (extra_full C D L central)


end
end ACSP.Hurwitz.FiniteModel
