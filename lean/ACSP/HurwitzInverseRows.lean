import ACSP.HurwitzExtraEntry

/-!
# Checking the extra row with the opposite even model

For a column supported on a pair of opposite points, choose
a single point as its lift. The extra coefficient is obtained
by applying the inverse matrix of the opposite model to the
point mass at zero and reading the chosen component.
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

def readColumn (b : ℕ → Extra K k) (g : Gen) (i : ℕ) :=
  ∑ j ∈ Finset.range 256, if (largeColumn g i).testBit j then b j else 0

variable (E : Formulas K k) (opp : ∀ a, D.ψ a = E.ψ (-a))

structure RowTests (b : ℕ → Extra K k) : Prop where
  powers : ∃ a : k, ∀ i < 256, a • b i =
    if i%4 = 3 then b (i-3) + b (i-2) else b (i+1)
  unit : topMap K k (b 0) = 1
  kill : ∀ i < 256, 252 ≤ i → projectEven (b i) = 0
  mass : ∀ g : Gen, (evenTwist R C D root).ρ (PresentedGroup.of g) (projectEven (b 0)) =
    Formula.decode (V := evenTwist R C D root) 5 (fun i => projectEven (b i))
      (Formula.column 5 g 0)
  even : ∀ (g : Gen) i, i < 256 → 4 ≤ i →
    (evenTwist R C D root).ρ (PresentedGroup.of g) (projectEven (b i)) =
      projectEven (readColumn b g i)
  row : ∀ i < 256, 4 ≤ i → ∃ (x : Hurwitz.Space K) (s : k),
    b i = lowerMap K k (s • Pi.single x 1) ∧ ∀ g : Gen,
    lineEntry (readColumn b g i) = character t root (PresentedGroup.of g) *
      (s * (evenAction C E (R.p (PresentedGroup.of g))⁻¹ (point K k)).val x)

omit [N.Normal] in
include opp in
theorem blocks_of_rows (b : ℕ → Extra K k) (h : RowTests R C D root E b) :
    Blocks R C D root b := by
  refine ⟨h.powers,h.unit,?_,h.kill,h.mass,?_⟩
  · intro i hi lo
    obtain ⟨x,s,e,_⟩ := h.row i hi lo
    rw [e]
    rfl
  intro g i hi lo
  obtain ⟨x,s,e,row⟩ := h.row i hi lo
  obtain ⟨a,ha⟩ := C.onto (R.p (PresentedGroup.of g))
  refine ⟨a,_,ha,e.symm,?_⟩
  change _ = readColumn b g i
  apply extra_ext
  · rw [map_smul,← h.even g i hi lo]
    change _ = character t root (PresentedGroup.of g) •
      evenAction C D (R.p (PresentedGroup.of g)) (projectEven (b i))
    rw [← ha,e]
    apply congrArg (fun u : Y K k => character t root (PresentedGroup.of g) • u)
    apply Subtype.ext
    rw [project_lower,even_apply,project_lower,D.norm C.odd]
  rw [row,map_smul,map_smul,map_smul,map_smul,inverse_single C D E opp,ha]
  rfl


end
end ACSP.Hurwitz.FiniteModel
