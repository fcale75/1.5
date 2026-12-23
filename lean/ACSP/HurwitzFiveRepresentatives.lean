import ACSP.HurwitzVerifiedRow

/-!
# The labels in the numerical matrices at five

For each of the 63 representatives check its index, its sign,
and the sign of its negative. This verifies the pair conditions
without a pairwise comparison of all vectors.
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

def vectorOfPoint (p : ℕ) (v : Formula.Point) : Space (ZMod p) :=
  ![(v.x : ZMod p),v.y,v.z]

def pointOfVector {p : ℕ} (v : Space (ZMod p)) : Formula.Point :=
  ⟨(v 0).val,(v 1).val,(v 2).val⟩

def atFive (i : ℕ) : Space K := vectorOfPoint 5 (Formula.point 5 (i%63))

def labelTest (i : ℕ) : Bool :=
  let v := atFive i
  decide (Formula.index 5 (pointOfVector v) = i ∧
    Formula.rep 5 (pointOfVector v) = true ∧
    (i = 0 ∨ Formula.rep 5 (pointOfVector (-v)) = false))

set_option maxHeartbeats 1600000 in
theorem checked_labels : (List.range 63).all labelTest = true := by decide +kernel

theorem label_data (i : ℕ) (hi : i < 63) :
    Formula.index 5 (pointOfVector (atFive i)) = i ∧
    Formula.rep 5 (pointOfVector (atFive i)) = true ∧
    (i = 0 ∨ Formula.rep 5 (pointOfVector (-atFive i)) = false) :=
  of_decide_eq_true (List.all_eq_true.mp checked_labels i (List.mem_range.mpr hi))

theorem five_labels : Labels atFive := by
  have z : atFive 0 = 0 := by
    funext i
    fin_cases i <;> decide
  refine ⟨z,z,?_,?_⟩
  · intro i hi j hj eq
    exact (label_data i hi).1.symm.trans
      ((congrArg (fun v : Space K => Formula.index 5 (pointOfVector v)) eq).trans
        (label_data j hj).1)
  intro i hi j hj nz eq
  have e := (label_data i hi).2.1
  rw [eq,(label_data j hj).2.2.resolve_left nz] at e
  contradiction

open groupCohomology Inflation

theorem five_from_even [Finite G] [PerfectRing k 2]
    (sign : SignSquare R C)
    (multiplier : Subsingleton (H2 (Rep.trivial k (GroupSp (Fin 3) K) k)))
    (inj : InjectiveTwo (simpleAction C D) R.p)
    (coords : Coordinates C D (other D) (onLevel R k))
    (tables : Tables R C D t root)
    (a : k) (poly : a^4 = 1+a) (tw : t = a^5)
    (cols : ProjectedColumns R C D root (bitsFive a atFive)) :
    finrank (ZMod 2) (H1 (Rep.trivial (ZMod 2) N (ZMod 2))) = 128 ∧
      finrank k (R.piece t) = 64 ∧ finrank k (R.piece (t^2)) = 64 :=
  five_of_tables R C D sign multiplier inj coords tables a atFive poly five_labels.last cols
    (verified_row R C D root a atFive five_labels poly tw cols)


end
end ACSP.Hurwitz.FiniteModel
