import ACSP.HurwitzExtraLine
import ACSP.HurwitzCornerQuotient

/-!
# Checking the columns without knowing the lifted cocycle

The tests use the action on even functions for the first column
and the action on functions modulo S for the lower submodule.
The relations of the Hurwitz presentation then fix the missing
entries on the line.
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

abbrev evenTwist := R.coefficients (evenAction C D) (character t root)

variable (L : Lift D.Ω) (central : L.u negation ∈ S K k)

abbrev extraTwist := R.coefficients (extraAction C D L central) (character t root)

structure Blocks (b : ℕ → Extra K k) : Prop where
  powers : ∃ a : k, ∀ i < 256, a • b i =
    if i%4 = 3 then b (i-3) + b (i-2) else b (i+1)
  unit : topMap K k (b 0) = 1
  away : ∀ i < 256, 4 ≤ i → topMap K k (b i) = 0
  kill : ∀ i < 256, 252 ≤ i → projectEven (b i) = 0
  mass : ∀ g : Gen, (evenTwist R C D root).ρ (PresentedGroup.of g) (projectEven (b 0)) =
    Formula.decode (V := evenTwist R C D root) 5 (fun i => projectEven (b i)) (Formula.column 5 g 0)
  lower : ∀ (g : Gen) i, i < 256 → 4 ≤ i →
    ∃ (a : GroupSp (Fin 3) K) (u : Functions K k),
      C.π a = R.p (PresentedGroup.of g) ∧ lowerMap K k u = b i ∧
      character t root (PresentedGroup.of g) • lowerMap K k (D.Ω a u) =
        ∑ j ∈ Finset.range 256, if (largeColumn g i).testBit j then b j else 0

omit [N.Normal] in
theorem columns (b : ℕ → Extra K k) (h : Blocks R C D root b) :
    Large.Columns64 (W := extraTwist R C D root L central) b := by
  obtain ⟨a,pow⟩ := h.powers
  let χ (g : H) := Units.mk0 (character t root g)
    (show t^(cubic g).toAdd.val ≠ 0 from pow_ne_zero _ (Reduction.nz t root))
  refine Corner.from_blocks (W := extraTwist R C D root L central) (V := evenTwist R C D root)
    b projectEven a pow (topMap K k) (extraLine K k) line_ne rfl h.unit h.away χ
    ?_ ?_ (project_kernel C D L) ?_ h.kill h.mass ?_
  · intro g x
    change Extra K k at x
    change topMap K k (character t root g • extraAction C D L central (R.p g) x) = _
    rw [map_smul,top_fixed]
    rfl
  · intro g
    change character t root g • extraAction C D L central (R.p g) (extraLine K k) = _
    rw [fixed_line]
    rfl
  · intro g x
    change Extra K k at x
    change projectEven (character t root g • extraAction C D L central (R.p g) x) = _
    rw [map_smul,project_equivariant]
    rfl
  intro g i hi lo
  obtain ⟨r,u,eq,m,e⟩ := h.lower g i hi lo
  change character t root (PresentedGroup.of g) •
    extraAction C D L central (R.p (PresentedGroup.of g)) (b i) = _
  rw [← eq,← m,lower_action]
  exact e


end
end ACSP.Hurwitz.FiniteModel
